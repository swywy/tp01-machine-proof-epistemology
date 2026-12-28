/- A list of separately supported answers need not resolve the
further question of real-liminf positivity without taking a limit.
One pointwise binary limit always suffices, and can be necessary. -/
import Directory
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {Z : Type}
variable {G : Cell U T F n → Z}

theorem aggregation (d : Cell.divided U T F n) (B : Cell U T F n) :
    ∀ᶠ k : ℕ in atTop, (¬target (k:ℝ) B) ↔ Cell.readout B := by
  have a : ample B.obj.1 root := ⟨1,one_pos,small d le_rfl B⟩
  have e : Cell.readout B ↔ ¬escapes B.obj.1 := by
    change finitePos B.obj.1 root ↔ ¬escapes B.obj.1
    rw [fixed_iff,and_iff_right a]
    rfl
  by_cases v : escapes B.obj.1
  · exact Eventually.of_forall fun _ => iff_of_false
      (fun t => t (v.eventually_ge_atTop _)) (fun t => (e.mp t) v)
  obtain ⟨m,q⟩ := exists_nat_gt (value B.obj.1)
  filter_upwards [eventually_ge_atTop m] with k u
  exact iff_of_true (fun t => (q.trans_le (Nat.cast_le.mpr u)).not_ge (at_most v t)) (e.mpr v)

theorem one_more (d : Cell.divided U T F n) (h : each G) :
    Height (access G) 1 Cell.readout := by
  rw [Height]
  refine ⟨fun k A => ¬target (k:ℝ) A,?_,aggregation d⟩
  intro k
  rw [Height]
  intro A
  obtain ⟨m,t⟩ := h (k:ℝ) A
  exact ⟨m,fun B e w => not_congr (t B e w)⟩

theorem at_zero :
    Height (access G) 0 Cell.readout ↔ reads G (fun B => escapes B.obj.1) := by
  rw [Height]
  constructor
  · intro h A
    obtain ⟨m,t⟩ := h A
    exact ⟨m,fun B e w =>
      (exchange (A.recorded.trans B.recorded.symm)).mp (t B e w)⟩
  · intro h A
    obtain ⟨m,t⟩ := h A
    exact ⟨m,fun B e w =>
      (exchange (A.recorded.trans B.recorded.symm)).mpr (t B e w)⟩

theorem fan_one {A : Cell U T F n} {s : ℕ → ℕ} (w : Fan U T F n A s)
    (d : Cell.divided U T F n) :
    exact_cost (access w.tag) Cell.readout 1 := by
  refine combine ?_ (one_more d (fixed_each w.works))
  intro z
  obtain ⟨m,t⟩ := at_zero.mp z A
  have l := t _ (w.tag_center m) (restrict_pre (w.pre m) (Nat.le_add_right _ _))
  exact w.finite m (Eq.mp l w.esc)

theorem closure_gap (d : Cell.divided U T F n) :
    ∃ H : Cell U T F n → Ticket, fixed_supports H ∧ ¬reads H brief ∧
      exact_cost (access H) Cell.readout 1 := by
  obtain ⟨A,c,e⟩ := Cell.alternative.mp d
  obtain ⟨w⟩ := make_fan c e (fun _ => 0)
  exact ⟨w.tag,w.works,w.cannot_decode,fan_one w d⟩

theorem dichotomy (d : Cell.divided U T F n) (h : each G) :
    exact_cost (access G) Cell.readout
      (if reads G (fun B => escapes B.obj.1) then 0 else 1) := by
  by_cases l : reads G (fun B => escapes B.obj.1)
  · rw [if_pos l]
    exact fun k => ⟨fun _ => Nat.zero_le k,fun t => higher t (at_zero.mpr l)⟩
  · rw [if_neg l]
    exact combine (mt at_zero.mp l) (one_more d h)

#print axioms aggregation
#print axioms one_more
#print axioms at_zero
#print axioms fan_one
#print axioms closure_gap
#print axioms dichotomy

end
end TP01.Size.Edge
