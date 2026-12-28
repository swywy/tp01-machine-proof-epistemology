/- An integer factor tending to infinity, but eventually smaller
than any positive real power. No computability of real logs required. -/
import BasePR
set_option autoImplicit false
open Filter Set
namespace TP01.Effective
open Thin Range Inquiry Size
open scoped Classical
noncomputable section

def step (n : ℕ) := Nat.findGreatest (fun k => k^k ≤ n) n
def target (n : ℕ) := step n * Nat.sqrt n

theorem step_pr : Primrec step := by
  open Primrec in
  exact nat_findGreatest (p:=fun n k => k^k ≤ n) Primrec.id
    (nat_le.comp (pow_pr.comp snd snd) fst)

theorem target_pr : Primrec target := Primrec.nat_mul.comp step_pr Primrec.nat_sqrt

theorem step_mono : Monotone step :=
  fun _ _ u => Nat.findGreatest_mono (fun _ v => v.trans u) u

theorem target_mono : Monotone target :=
  fun _ _ u => Nat.mul_le_mul (step_mono u) (Nat.sqrt_le_sqrt u)

theorem step_large : Tendsto step atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (k^k)] with n v u
  exact Nat.le_findGreatest v u

theorem step_small {q : ℝ} (v : 0<q) :
    ∀ᶠ n : ℕ in atTop, (step n:ℝ) < (n:ℝ)^q := by
  have z : Tendsto (fun n => (step n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp step_large
  filter_upwards [z.eventually_gt_atTop (1/q), eventually_gt_atTop (1:ℕ)] with n g u
  have y : 1 < (step n:ℝ)*q := (div_lt_iff₀ v).mp g
  have l : 0 < (step n:ℝ) := (by positivity : (0:ℝ)<1/q).trans g
  have t : 0 < step n := by exact_mod_cast l
  have r : step n ^ step n ≤ n :=
    Nat.findGreatest_of_ne_zero (P:=fun k => k^k≤n) rfl t.ne'
  have a : (step n:ℝ)^(step n) ≤ n := by exact_mod_cast r
  have b : (1:ℝ)/(step n:ℝ) < q := (div_lt_iff₀ l).mpr (by linarith only [y])
  have j := Real.rpow_le_rpow (by positivity) a (by positivity : (0:ℝ) ≤ 1/step n)
  rw [←Real.rpow_natCast_mul l.le,show (step n:ℝ) * (1/step n) = 1 by field_simp, Real.rpow_one] at j
  exact j.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast u) b)

theorem small {q : ℝ} (v : q<1/2) :
    ∀ᶠ n in atTop, (target n:ℝ) < weight q n := by
  filter_upwards [step_small (sub_pos.mpr v),eventually_gt_atTop (0:ℕ)] with n g u
  have r : (0:ℝ)<n := by exact_mod_cast u
  have t := Real.nat_sqrt_le_real_sqrt (a:=n)
  rw [Real.sqrt_eq_rpow] at t
  have w := mul_lt_mul_of_pos_right g (Real.rpow_pos_of_pos r (1/2:ℝ))
  rw [←Real.rpow_add r,show 1/2-q+(1/2:ℝ)=1-q by ring] at w
  rw [target,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ step n)).trans_lt w

theorem large (x : ℝ) : ∀ᶠ n in atTop, x * root n ≤ (target n:ℝ) := by
  have z : Tendsto (fun n => (step n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp step_large
  filter_upwards [z.eventually_ge_atTop (2*x),root_grows.eventually_ge_atTop 2] with n g u
  have w : root n ≤ (Nat.sqrt n:ℝ)+1 := Real.real_sqrt_le_nat_sqrt_succ
  have t : 0≤root n := (Real.sqrt_nonneg _)
  have s : root n ≤ 2*(Nat.sqrt n:ℝ) := by linarith only [u,w]
  rw [target,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α:=ℝ) (step n)),
    mul_le_mul_of_nonneg_right g t]

#print axioms step_pr
#print axioms target_pr
#print axioms step_mono
#print axioms target_mono
#print axioms step_large
#print axioms step_small
#print axioms small
#print axioms large
end
end TP01.Effective
