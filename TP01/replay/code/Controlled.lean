/- The source has a power margin at 3/8. Keep a subpower multiple of
the square root. The resulting high endpoint is both critical and
escaping, and the selector has a finite horizon. -/
import Slow
import FiniteSearch
set_option autoImplicit false
open Set Filter
namespace TP01.Effective
open Thin Cubic Range Inquiry Size
noncomputable section

def high (A : Set ℕ) := select A target
variable {A : Set ℕ}

theorem excess (h : allExponents A) :
    ∀ᶠ n in atTop, Nat.sqrt n ≤ held A target n ∧ target n ≤ cnt A n := by
  have t := dominates (show (1/4:ℝ)<3/8 by norm_num) (h _ (by norm_num))
  filter_upwards [t.eventually_ge_atTop 2,weight_pos (q:=3/8),
    small (show (3/8:ℝ)<1/2 by norm_num),step_large.eventually_ge_atTop 1] with n v g u s
  have k := (le_div_iff₀ g).mp v
  have d : 2*target n ≤ cnt A n := by
    exact_mod_cast (show (2:ℝ)*(target n:ℝ) ≤ (cnt A n:ℝ) by linarith only [k,u])
  have l : Nat.sqrt n ≤ target n := Nat.le_mul_of_pos_left _ s
  unfold held
  omega

theorem high_pr (a : PrimrecPred fun k => k∈A) (h : allExponents A) :
    PrimrecPred fun k => k∈high A :=
  select_pr a target_pr ((excess h).mono fun _ e => e.1)

theorem high_escape (h : allExponents A) : escapes (high A) := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [excess h,large x,root_grows.eventually_gt_atTop 0] with n v t u
  have k := quota A target_mono n
  rw [min_eq_right v.2] at k
  exact (le_div_iff₀ u).mpr (t.trans (Nat.cast_le.mpr k))

theorem high_critical (h : allExponents A) : critical (high A) := by
  have y : largeFor (1/2) (high A) := lower_test.mpr
    (by rw [←root_eq]; exact (high_escape h).eventually_ge_atTop _)
  intro c
  refine ⟨fun e => le_of_not_gt fun l => ?_,fun u => up u y⟩
  obtain ⟨K,g⟩ := eventually_atTop.mp (e.and (small l))
  obtain ⟨n,w,v⟩ := touches A target_mono K
  obtain ⟨a,r⟩ := g n w
  have t : cnt (high A) n ≤ target n := v.trans_le (min_le_right _ _)
  exact r.not_ge (a.trans (Nat.cast_le.mpr t))

theorem high_good (p : P A) (h : allExponents A) : P (high A) :=
  hereditary p (subset A _) (infinite root_grows (unbounded_ampleness (high_escape h)).1)

#print axioms excess
#print axioms high_pr
#print axioms high_escape
#print axioms high_critical
#print axioms high_good
end
end TP01.Effective
