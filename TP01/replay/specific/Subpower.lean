/- Slow primes have a product below every positive power of a fixed
quadratic exponential radius. The proof uses explicit integer bounds. -/
import Interface
import Ordinals
set_option autoImplicit false
open Set Filter
namespace TP01.Selector
open Quadratic
noncomputable section

theorem product_bound (n : ℕ) : lengthN slow n ≤ slow n ^ (n+1) := by
  rw [lengthN,pow_succ']
  apply Nat.mul_le_mul_left
  have b : ∏ i ∈ Finset.range n, slow i ≤ ∏ _i ∈ Finset.range n, slow n :=
    Finset.prod_le_prod' fun i h => increasing.monotone (Finset.mem_range.mp h).le
  simpa using b

theorem stretched (n : ℕ) : slow n ≤ 2^(1+8*(Nat.sqrt (n+2)+1)) := by
  let s := Nat.sqrt (n+2)+1
  have t : n+2 ≤ 2^(s*2) := by
    rw [pow_mul,pow_two]
    exact (Nat.lt_succ_sqrt (n+2)).le.trans
      (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  refine (polynomial n).trans ?_
  rw [pow_add,pow_one,show 8*(Nat.sqrt (n+2)+1) = s*2*4 by unfold s;ring,
      pow_mul 2 (s*2) 4]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t _)

theorem room_for_power {a n k : ℕ} (h : 2≤a) (v : (17*k)^2 ≤ n+2) :
    ((1+8*(Nat.sqrt (n+2)+1))*(n+1))*k ≤ expN a n := by
  let s := Nat.sqrt (n+2)
  have hs : 17*k ≤ s := Nat.le_sqrt.mpr (by simpa [pow_two] using v)
  have os : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have l : (1+8*(s+1))*k ≤ n+2 := calc
    _ ≤ 17*s*k := Nat.mul_le_mul_right _ (by omega)
    _ = (17*k)*s := by ring
    _ ≤ s*s := Nat.mul_le_mul_right _ hs
    _ ≤ _ := Nat.sqrt_le _
  rw [mul_right_comm]
  have u : n+2 ≤ n+2*a := by omega
  have b := Nat.mul_le_mul (l.trans u) (show n+1 ≤ n+2*a by omega)
  exact b.trans (by rw [expN,pow_two];exact Nat.le_mul_of_pos_left _ (by omega))

theorem power_fit {a : ℕ} (h : 2≤a) (k : ℕ) :
    ∀ᶠ n in atTop, lengthN slow n ^ k ≤ radius a n := by
  filter_upwards [eventually_ge_atTop ((17*k)^2)] with n b
  refine (Nat.pow_le_pow_left (product_bound n) _).trans ?_
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (stretched n) _) _).trans ?_
  rw [←pow_mul (2:ℕ) _ (n+1),←pow_mul,radius]
  exact Nat.pow_le_pow_right (by decide) (room_for_power (n:=n) (k:=k) h (by omega))

theorem slow_cheap {a : ℕ} (h : 2≤a) : cheap a slow := by
  intro d t
  obtain ⟨k,u⟩ := exists_nat_gt (1/d)
  filter_upwards [power_fit h k] with n l
  have y : 1 ≤ (k:ℝ)*d := ((div_lt_iff₀ t).mp u).le
  have r : (lengthN slow n:ℝ)^k ≤ (radius a n:ℝ) := by exact_mod_cast l
  have p : (1:ℝ) ≤ (lengthN slow n:ℝ) := by
    exact_mod_cast ((show Limits slow from ⟨odd,slow_bound⟩).mod_pos n)
  have w := Real.rpow_le_rpow (by positivity) r t.le
  rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _)] at w
  exact (Real.rpow_one _).symm.trans_le ((Real.rpow_le_rpow_of_exponent_le p y).trans w)

#print axioms product_bound
#print axioms stretched
#print axioms room_for_power
#print axioms power_fit
#print axioms slow_cheap
end
end TP01.Selector
