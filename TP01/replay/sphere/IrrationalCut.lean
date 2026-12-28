/- The ratio log(m) / log(2m+1) gives no rational exponent.
Only positive-denominator integer equations are needed here. -/
import DigitProfile
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false
namespace TP01.Sphere
open Printed Quadratic
noncomputable section
variable {m a : ℕ} {c : ℝ}

def loss (m : ℕ) := 1 - theta m

theorem base_large (h : 2≤m) : 1 < (radix m:ℝ) := by
  exact_mod_cast (show 1<radix m by unfold radix;omega)

theorem irrational (h : 2≤m) {s : ℕ} (u : 0<s) (r : ℕ) :
    (s:ℝ)*theta m ≠ (r:ℝ) := by
  intro eq
  have g := radix_power h s
  rw [←Real.rpow_natCast_mul (one_pos.trans (base_large h)).le,eq,Real.rpow_natCast] at g
  have e : (radix m)^r = m^s := by exact_mod_cast g
  have t : radix m ≡ 1 [MOD m] := by simp [radix]
  have l := t.pow r
  rw [e,one_pow] at l
  have v : m^s % m = 1 % m := l
  rw [Nat.mod_eq_zero_of_dvd (dvd_pow_self _ u.ne'),
    Nat.mod_eq_of_lt (show 1<m from h)] at v
  omega

theorem unequal (h : 2≤m) (u : 2≤a) : loss m ≠ cut a := by
  intro e
  unfold loss cut at e
  have y := (eq_div_iff (by positivity : (2:ℝ)*a ≠ 0)).mp e
  apply irrational h (s:=2*a) (by positivity) (2*a-1)
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith only [y]

def allowed (m : ℕ) (c : ℝ) := 2≤m ∧ (radix m:ℝ)^(1-c/2) < (m:ℝ)

theorem freedom (h : 2≤m) : allowed m c ↔ loss m < c/2 := by
  have b := base_large h
  have t : (radix m:ℝ)^theta m = (m:ℝ) := by simpa using radix_power h 1
  unfold allowed loss
  rw [and_iff_right h,←t,Real.rpow_lt_rpow_left_iff b]
  constructor <;> intro z <;> linarith

theorem logarithm (n : ℕ) :
    (n+1:ℝ)*Real.log 2 < Real.log (radix (2^n):ℝ) ∧
    Real.log (radix (2^n):ℝ) < (n+2:ℝ)*Real.log 2 := by
  have h : 2^(n+1) < radix (2^n) ∧ radix (2^n) < 2^(n+2) := by
    unfold radix
    have : 0 < 2^n := by positivity
    rw [pow_succ' 2 n,show n+2=n+1+1 from rfl,pow_succ',pow_succ']
    omega
  have l := Real.log_lt_log (by positivity : (0:ℝ)<2^(n+1))
    (by exact_mod_cast h.1 : (2:ℝ)^(n+1)<radix (2^n))
  have g := Real.log_lt_log (by unfold radix;positivity : (0:ℝ)<radix (2^n))
    (by exact_mod_cast h.2 : (radix (2^n):ℝ)<2^(n+2))
  rw [Real.log_pow] at l g
  push_cast at l g
  exact ⟨l,g⟩

#print axioms irrational
#print axioms unequal
#print axioms freedom
#print axioms logarithm
end
end TP01.Sphere
