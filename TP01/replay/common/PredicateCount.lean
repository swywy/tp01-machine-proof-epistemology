/- TP01. Matching the Std predicate counter to the Mathlib cardinality. -/
import Gap
import BaseCount
set_option autoImplicit false
open Set
namespace TP01.Common
open TP01.Gap

theorem count_hit (Y : ℕ → Prop) (n : ℕ) : count Y n = hit {x | Y x} n := by
  classical
  induction n with
  | zero =>
    have e : {x | Y x} ∩ Iio 0 = (∅ : Set ℕ) := by ext; simp
    rw [count,hit,e,Set.ncard_empty]
  | succ n ih =>
    rw [count,ih,hit_split _ (Nat.le_succ n)]
    by_cases a : Y n
    · have e : {x | Y x} ∩ Ico n (n+1) = {n} := by
        ext x
        simp only [Set.mem_inter_iff,Set.mem_Ico,Set.mem_singleton_iff,Set.mem_setOf_eq]
        constructor
        · rintro ⟨_,lo,hi⟩
          omega
        · rintro rfl
          exact ⟨a,le_rfl,by omega⟩
      rw [if_pos a,e,Set.ncard_singleton]
    · have e : {x | Y x} ∩ Ico n (n+1) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨h,lo,hi⟩
        have : x=n := by omega
        exact a (this ▸ (show Y x from h))
      rw [if_neg a,e,Set.ncard_empty]

#print axioms count_hit
end TP01.Common
