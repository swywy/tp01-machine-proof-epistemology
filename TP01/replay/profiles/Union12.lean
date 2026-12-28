/- Finitely many replies can be pooled. Their union still has exactly
the best closed threshold present, but the specified countable union
recovers the original witness on every input. -/
import Panel12
import Mathlib.Data.Finset.Max
set_option autoImplicit false
open Set Filter
namespace TP01.Range
open Thin Cubic
noncomputable section

def panel (A : Set ℕ) (S : Finset ℝ) := {k | ∃ c ∈ S, k ∈ reply A c}

theorem panel_bound (A : Set ℕ) (S : Finset ℝ) (q : ℝ) (n : ℕ)
    (h : ∀ c ∈ S, q ≤ clamp c) :
    cnt (panel A S) n ≤ S.card * cnt (slice A q) n := by
  induction S using Finset.induction_on with
  | empty =>
    have t : panel A ∅ = ∅ := by ext; simp [panel]
    simp [t,cnt]
  | @insert a S na ih =>
    have s := ih (fun c g => h c (Finset.mem_insert_of_mem g))
    have t : panel A (insert a S) = panel A S ∪ reply A a := by
      ext k
      simp only [panel,mem_setOf_eq,Finset.mem_insert,mem_union]
      constructor
      · rintro ⟨c,(rfl|u),v⟩
        · exact .inr v
        · exact .inl ⟨_,u,v⟩
      · rintro (⟨c,u,v⟩|v)
        · exact ⟨_,.inr u,v⟩
        · exact ⟨_,.inl rfl,v⟩
    have l := ordered_counts A (h a (Finset.mem_insert_self _ _)) (clamp_lt a) n
    rw [t,Finset.card_insert_of_notMem na,add_mul,one_mul]
    refine le_trans ?_ (Nat.add_le_add s l)
    unfold cnt
    rw [union_inter_distrib_right]
    exact Set.ncard_union_le _ _

theorem panel_cut {A : Set ℕ} (a : P A) (v : allExponents A) (S : Finset ℝ)
    (e : S.Nonempty) (h : ∀ c ∈ S, 0<c) :
    panel A S ⊆ A ∧ P (panel A S) ∧
      ∃ c ∈ S, (∀ x ∈ S, clamp c ≤ clamp x) ∧
      (∀ b : ℝ, largeFor b (panel A S) ↔ clamp c ≤ b) := by
  obtain ⟨c,r,t⟩ := S.exists_min_image clamp e
  obtain ⟨_,g,_,f⟩ := reply_ok a v (h c r)
  have s : panel A S ⊆ A := by
    rintro k ⟨d,_,u⟩
    exact (subset _ _ : reply A d ⊆ A) u
  have w : reply A c ⊆ panel A S := fun _ j => ⟨c,r,j⟩
  refine ⟨s,hereditary a s (g.1.mono w),c,r,t,fun b => ⟨?_,?_⟩⟩
  · intro u
    by_contra no
    have d := dominates (lt_of_not_ge no) u
    have l := often_low (weight_grows (clamp_lt c)) (weight_mono (clamp_lt c))
      (by norm_num : (0:ℝ)<2) A
    obtain ⟨n,x,y,z⟩ := (l.and_eventually
      ((d.eventually_gt_atTop ((S.card:ℝ)*2)).and (weight_pos (q:=clamp c)))).exists
    have m : (cnt (panel A S) n:ℝ) ≤ (S.card:ℝ) * (cnt (slice A (clamp c)) n:ℝ) := by
      exact_mod_cast panel_bound A S (clamp c) n t
    apply y.not_ge
    refine (div_le_div_of_nonneg_right m z.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left x (Nat.cast_nonneg _)
  · intro r
    have l := (f b).mpr r
    exact Filter.Eventually.mono l fun n u => u.trans (Nat.cast_le.mpr (cnt_mono w n))

theorem finite_fails {A : Set ℕ} (a : P A) (v : allExponents A) (S : Finset ℝ)
    (e : S.Nonempty) (h : ∀ c ∈ S, 0<c) :
    ∀ B ⊆ panel A S, ¬allExponents B := by
  obtain ⟨_,_,c,t,_,f⟩ := panel_cut a v S e h
  have b := clamp_pos (h c t)
  intro B s
  apply hereditary_nonuniform s
  intro u
  exact (half_lt_self b).not_ge ((f _).mp (u _ (half_pos b)))

theorem reconstruct (A : Set ℕ) :
    (⋃ n : ℕ, reply A ((n:ℝ)+1)⁻¹) = A := by
  ext k
  constructor
  · intro g
    obtain ⟨n,u⟩ := mem_iUnion.mp g
    exact u.1
  · intro t
    exact mem_iUnion_of_mem k ((agrees A le_rfl k le_rfl).mpr t)

#print axioms panel_bound
#print axioms panel_cut
#print axioms finite_fails
#print axioms reconstruct
end
end TP01.Range
