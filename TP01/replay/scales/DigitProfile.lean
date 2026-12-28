/- Uniform upper bound and fixed-parameter obstruction. Neither
the particular fourth powers nor the sphere condition are required. -/
import DigitTotals
set_option autoImplicit false
open Set Filter
namespace TP01.Printed
open Thin Cubic Quadratic Range
noncomputable section
variable {m : ℕ} {p D : ℕ → ℕ} {R : ℕ → ℤ} {A : Set ℕ}

def theta (m : ℕ) : ℝ := Real.log (m:ℝ) / Real.log (radix m:ℝ)

theorem theta_range (a : 2 ≤ m) : 0 < theta m ∧ theta m < 1 := by
  have l : 1 < (m:ℝ) := by exact_mod_cast a
  have b : (m:ℝ)<radix m := by exact_mod_cast (show m < radix m by unfold radix; omega)
  have z := Real.log_pos (l.trans b)
  exact ⟨div_pos (Real.log_pos l) z,(div_lt_one z).mpr (Real.log_lt_log (one_pos.trans l) b)⟩

theorem radix_power (a : 2 ≤ m) (r : ℕ) : ((radix m:ℝ)^r)^theta m = (m:ℝ)^r := by
  have b : (1:ℝ)<radix m := by exact_mod_cast (show 1 < radix m by unfold radix; omega)
  have f : (radix m:ℝ)^theta m = m :=
    (Real.mul_log_eq_log_iff (one_pos.trans b) (by positivity : (0:ℝ)<m)).mp
      (div_mul_cancel₀ _ (Real.log_pos b).ne')
  rw [←Real.rpow_natCast_mul (one_pos.trans b).le,mul_comm,
      Real.rpow_mul_natCast (one_pos.trans b).le,f]

theorem power_bound (a : 2 ≤ m) (v : Shifts p R) (s : A ⊆ future m p D R 0)
    {N : ℕ} (u : 1 ≤ N) :
    (cnt A N:ℝ) ≤ (2 * radix m * m:ℝ) * (N:ℝ)^theta m := by
  have b : 1 < radix m := by unfold radix; omega
  have y : StrictMono (fun n : ℕ => (radix m)^n) := pow_right_strictMono₀ b
  obtain ⟨r,_,l,g⟩ := bracket _ y (j:=0) (by simpa using u : (radix m)^0 ≤ N)
  have t : cnt A N ≤ 2 * radix m * m^(r+1) :=
    (cnt_mono s _).trans (total_bound a v (by simpa [prior] using g))
  have w := Real.rpow_le_rpow (by positivity)
    (show (radix m:ℝ)^r ≤ N by exact_mod_cast l) (theta_range a).1.le
  rw [radix_power a] at w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
  rw [mul_assoc (2 * (radix m:ℝ)),←pow_succ']
  exact_mod_cast t

theorem loses (a : 2≤m) (v : Shifts p R) (s : A ⊆ future m p D R 0)
    {d : ℝ} (q : d < 1-theta m) :
    ∀ᶠ N in atTop, (cnt A N:ℝ) < weight d N := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)^(1-theta m-d)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr q)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),z.eventually_gt_atTop (2 * radix m * m)] with n u t
  have b : (0:ℝ)<n := by exact_mod_cast u
  have r := mul_lt_mul_of_pos_right t (Real.rpow_pos_of_pos b (theta m))
  rw [←Real.rpow_add b,show 1-theta m-d+theta m=1-d by ring] at r
  exact (power_bound a v s u).trans_lt r

def as_in_paper (A : Set ℕ) :=
  ∃ m p D R, 2≤m ∧ Shifts p R ∧ A ⊆ future m p D R 0

theorem fixed_digits (u : as_in_paper A) : deficit A := by
  obtain ⟨m,p,D,R,a,v,s⟩ := u
  have y := sub_pos.mpr (theta_range a).2
  exact ⟨_,half_pos y,loses a v s (half_lt_self y)⟩

theorem mixed (S : Finset (Set ℕ)) (v : ∀ A ∈ S, as_in_paper A ∨ as_in_release A) :
    ∀ B ⊆ (⋃ A ∈ S, A), ¬ allExponents B := by
  have t : ∀ A ∈ S, deficit A := by
    intro A u
    rcases v A u with g|⟨a,p,C,h,b,rfl⟩
    · exact fixed_digits g
    · exact ⟨_,half_pos (cut_pos h),under h b C (half_lt_self (cut_pos h))⟩
  exact fun _ u => (deficit.finite t).denies u

#print axioms theta_range
#print axioms radix_power
#print axioms power_bound
#print axioms loses
#print axioms fixed_digits
#print axioms mixed
end
end TP01.Printed
