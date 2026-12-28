/- Even pooling finitely many such parameter-dependent constructions,
and taking any subset of the result, cannot meet the uniform claim. -/
import Envelope
set_option autoImplicit false
open Set Filter
namespace TP01.Quadratic
open Thin Cubic Range
noncomputable section

def deficit (A : Set ℕ) := ∃ q : ℝ, 0<q ∧ ∀ᶠ n in atTop, (cnt A n:ℝ) < weight q n

theorem extend_deficit {A : Set ℕ} {q d : ℝ} (v : d < q)
    (h : ∀ᶠ n in atTop, (cnt A n:ℝ) < weight q n) :
    ∀ᶠ n in atTop, 2*(cnt A n:ℝ) < weight d n := by
  have r : Tendsto (fun n : ℕ => (n:ℝ)^(q-d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr v)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h,r.eventually_ge_atTop 2,weight_pos (q:=q),
                  eventually_gt_atTop (0:ℕ)] with n g u t l
  have z := mul_le_mul_of_nonneg_right u t.le
  rw [weight,←Real.rpow_add (show (0:ℝ)<n by exact_mod_cast l),
      show q-d+(1-q) = 1-d by ring] at z
  exact (mul_lt_mul_of_pos_left g (by norm_num : (0:ℝ)<2)).trans_le z

theorem deficit.merge {A B : Set ℕ} (a : deficit A) (b : deficit B) : deficit (A ∪ B) := by
  obtain ⟨q,p,v⟩ := a
  obtain ⟨d,u,w⟩ := b
  have t := lt_min p u
  have r := half_lt_self t
  refine ⟨min q d/2,half_pos t,?_⟩
  filter_upwards [extend_deficit (r.trans_le (min_le_left _ _)) v,
    extend_deficit (r.trans_le (min_le_right _ _)) w] with n g l
  have f : cnt (A∪B) n ≤ cnt A n + cnt B n := by
    unfold cnt
    rw [union_inter_distrib_right]
    exact Set.ncard_union_le _ _
  have z := (Nat.cast_le (α:=ℝ)).mpr f
  rw [Nat.cast_add] at z
  linarith only [z,g,l]

theorem deficit.finite {S : Finset (Set ℕ)} (h : ∀ A ∈ S, deficit A) :
    deficit (⋃ A ∈ S, A) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show (⋃ A ∈ (∅ : Finset (Set ℕ)), A) = ∅ by ext; simp]
    refine ⟨1,one_pos,?_⟩
    simpa only [cnt,Set.empty_inter,Set.ncard_empty,Nat.cast_zero] using weight_pos (q:=1)
  | @insert A S r ih =>
    rw [Finset.set_biUnion_insert]
    exact (h A (Finset.mem_insert_self _ _)).merge (ih fun B g => h B (Finset.mem_insert_of_mem g))

theorem deficit.denies {A : Set ℕ} (z : deficit A) {B : Set ℕ} (w : B ⊆ A) :
    ¬allExponents B := by
  refine hereditary_nonuniform w ?_
  obtain ⟨c,u,v⟩ := z
  intro k
  obtain ⟨_,e,g⟩ := (v.and (k c u)).exists
  exact e.not_ge g

def as_in_release (A : Set ℕ) :=
  ∃ a : ℕ, ∃ p C : ℕ → ℕ, 2 ≤ a ∧ Dyadic p ∧ A=total a p C

theorem no_pool (S : Finset (Set ℕ)) (h : ∀ A ∈ S, as_in_release A) :
    ∀ B ⊆ (⋃ A ∈ S, A), ¬allExponents B := by
  have t : ∀ A ∈ S, deficit A := by
    intro A u
    obtain ⟨a,p,C,v,e,rfl⟩ := h A u
    exact ⟨_,half_pos (cut_pos v),under v e C (half_lt_self (cut_pos v))⟩
  exact fun _ u => (deficit.finite t).denies u

#print axioms extend_deficit
#print axioms deficit.merge
#print axioms deficit.finite
#print axioms deficit.denies
#print axioms no_pool
end
end TP01.Quadratic
