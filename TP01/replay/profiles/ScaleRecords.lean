/-
All altered objects even have the same profile of N, L, and G.
Knowing these statuses and the existential proof does not support a valid
single-step readout, despite positive capacity with one further bit.
-/
import Records
import ScaleCost
set_option autoImplicit false
open Set Filter
open scoped Pointwise Topology
namespace TP01.Witness
open Common Scales
variable {n : ℕ}

theorem full_up {X Y : Set ℕ} (s : X ⊆ Y) (h : Full X) : Full Y := by
  intro K
  obtain ⟨N,t⟩ := h K
  refine ⟨N,fun p r => le_trans (Nat.mul_le_mul_left _ ?_) (t p r)⟩
  have z : hit X p ≤ hit Y p :=
    Set.ncard_le_ncard (fun _ u => ⟨s u.1,u.2⟩) ((finite_Iio _).inter_of_right Y)
  unfold miss
  omega

theorem paint_altered (d : Option (Fin n)) (c : Bool) :
    Tendsto (ratio (hue (altered d) c + hue (altered d) c)) atTop (𝓝 1) := by
  refine (full_iff _).mp (full_up ?_ (zone_full c))
  intro z u
  obtain ⟨a,x,b,y,e⟩ := Set.mem_add.mp u
  exact Set.mem_add.mpr ⟨a,⟨.inl x.1,x.2⟩,b,⟨.inl y.1,y.2⟩,e⟩

abbrev alteredSet (d : Option (Fin n)) := {x | altered d x}
theorem same_profile (d : Option (Fin n)) : profile (alteredSet d) False False True := by
  have k : ¬N (alteredSet d) := by
    obtain ⟨e,t⟩ := hue_split (altered d)
    intro h
    exact h _ _ e t ⟨⟨1,one_pos,paint_altered d true⟩,⟨1,one_pos,paint_altered d false⟩⟩
  exact ⟨exact_double (basis_unchanged d),iff_false_intro k,
         iff_false_intro (fun g => k (must g).1),iff_true_intro (blocked (obstruction_unchanged d))⟩

def packet (d : Option (Fin n)) : Subtype Required :=
  ⟨alteredSet d,exact_double (basis_unchanged d),blocked (obstruction_unchanged d)⟩

theorem equal_values (d e : Option (Fin n)) :
    Erasure.erase (packet d) = Erasure.erase (packet e) := rfl

theorem no_named_step (i : Fin n) :
    ¬∃ f : (∃ A, Required A) → Prop, ∀ d : Option (Fin n),
      f (Erasure.erase (packet d)) ↔ step (altered d) i.val := by
  rintro ⟨f,h⟩
  have p := (h none).mpr ((step_iff none i).mpr (by simp))
  exact (step_iff _ i).mp ((h (some i)).mp p) rfl

theorem no_unsigned_shortcut {r : ℕ} (hr : 2 ≤ r) (rn : r≤n) :
    ¬∃ f : (∃ A, Required A) → Fin 1, Good r
      (fun d : Option (Fin n) => f (Erasure.erase (packet d))) := by
  rintro ⟨f,g⟩
  have h := Scales.limit _ hr g
  omega

theorem no_menu_from_value {r : ℕ} (hr : 2 ≤ r) (rn : r≤n) {V : Type}
    (f : (∃ A, Required A) → V) :
    ¬Good r (fun d : Option (Fin n) => f (Erasure.erase (packet d))) := by
  intro g
  apply no_unsigned_shortcut hr rn
  refine ⟨fun _ => 0,?_⟩
  intro d Q h
  obtain ⟨i,u,v⟩ := g d Q h
  exact ⟨i,u,fun e _ => v e rfl⟩

#print axioms full_up
#print axioms paint_altered
#print axioms same_profile
#print axioms equal_values
#print axioms no_named_step
#print axioms no_unsigned_shortcut
#print axioms no_menu_from_value
end TP01.Witness
