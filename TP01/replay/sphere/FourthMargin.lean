/- Quantitative comparison over entire intervals. No claim about a
minimum of the normalized count within a partially filled block. -/
import SpherePieces
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed
noncomputable section
variable {m : ℕ} {p R K : ℕ → ℕ}

def toll (i : ℕ) := (i+10)*4+3
def nextExp (i : ℕ) := 1+(i+1+2)^2+dim (i+1)

theorem dim_eq (i : ℕ) : dim i + 1 = (i+10)^4 := by
  unfold dim
  exact Nat.sub_add_cancel (by exact Nat.pow_pos (by omega : 0 < i+10))

theorem Plan.toll (t : Plan m p R K) (i : ℕ) :
    den m (dim i) ≤ (radix m)^Sphere.toll i := by
  have b : 2 ≤ radix m := le_trans (by decide) t.base
  have x : i+10 ≤ (radix m)^(i+10) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left b _)
  have y : (i+10)^4 * m^2 ≤ (radix m)^((i+10)*4+2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left x _)
      (Nat.pow_le_pow_left (by unfold radix;omega) _)
  have u := Nat.mul_le_mul_left ((radix m)^((i+10)*4+2)) b
  have r : 0 < (radix m)^((i+10)*4+2) := by positivity
  rw [←pow_succ,show (i+10)*4+2+1 = (i+10)*4+3 from rfl] at u
  rw [den,dim_eq]
  unfold Sphere.toll
  omega

theorem bounds (i : ℕ) :
    toll i+1 ≤ (i+10)^3 ∧ nextExp i ≤ (i+10)^4+6*(i+10)^3 := by
  unfold toll nextExp
  have y := dim_eq (i+1)
  constructor <;> nlinarith only [y,Nat.zero_le (i^3),Nat.zero_le (i^2),Nat.zero_le i]

theorem margin {e z : ℝ} (h : e<z) (q : 0≤e) (r : z<1) :
    ∀ᶠ i : ℕ in atTop, (toll i:ℝ)+(nextExp i:ℝ)*e ≤ (dim i:ℝ)*z := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (7/(z-e))] with i hi
  let x := (i:ℝ)+10
  have xp : 0<x := by unfold x;positivity
  have y : 7 ≤ x*(z-e) :=
    (div_le_iff₀ (sub_pos.mpr h)).mp (hi.trans (show (i:ℝ) ≤ x by unfold x;linarith))
  have a : (toll i:ℝ)+1 ≤ x^3 := by unfold x;exact_mod_cast (bounds i).1
  have b : (nextExp i:ℝ) ≤ x^4+6*x^3 := by unfold x;exact_mod_cast (bounds i).2
  have c : (dim i:ℝ)+1 = x^4 := by unfold x;exact_mod_cast dim_eq i
  have l : 0≤x^3 := by positivity
  linarith only [a,mul_le_mul_of_nonneg_right b q,congrArg (· * z) c,
    mul_le_mul_of_nonneg_left y l,mul_le_mul_of_nonneg_left (h.trans r).le l,r]

#print axioms dim_eq
#print axioms Plan.toll
#print axioms bounds
#print axioms margin
end
end TP01.Sphere
