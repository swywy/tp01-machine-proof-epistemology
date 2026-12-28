/- Same named witness in APN #12 (i).  No replacement of the set.
The source says "distinct".  Its two exclusion arguments also cover
the repeated-summand case. -/
import APNOriginalA
import Repeat
import Cuts
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedA
open Reading
noncomputable section

theorem positive : ∀ a ∈ MyGoodSet, 0 < a := by
  rintro a ⟨m,h,_⟩
  exact ((Nat.zero_le m).trans_lt (M_gt_m m)).trans_le h

theorem equal_summands : repeated MyGoodSet := by
  rintro a ⟨i,ai,ia,_,ua,va⟩ b ⟨j,bj,jb,_,ub,_⟩ l t
  rcases (m_le_of_lt ai ia bj jb l).lt_or_eq with h|h
  · have e := Nat.mod_eq_zero_of_dvd (dvd_trans (q_div_a va) t)
    rw [Nat.add_mod,mod_q_of_lt ub h,
        Nat.mod_eq_of_lt (show 1+1<q i by have := q_ge_5 i; omega)] at e
    omega
  · subst j
    obtain ⟨k,d⟩ := t
    have w : 3 ≤ k := by
      by_contra! e
      have := Nat.mul_le_mul_left a (show k ≤ 2 by omega)
      omega
    have z : k ≤ 4 := by
      by_contra! e
      have := Nat.mul_le_mul_left a (show 5 ≤ k by omega)
      omega
    have y := congrArg (· % 3) d
    simp only [Nat.add_mod b b 3,Nat.mul_mod a k 3,mod_3_eq_1 ua,mod_3_eq_1 ub] at y
    omega

theorem stronger : strict MyGoodSet :=
  (condition my_good_set_is_good).mpr equal_summands

#print axioms Erdos12.target_theorem_0
#print axioms positive
#print axioms equal_summands
#print axioms stronger
end
end TP01.NamedA
