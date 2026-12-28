/- Every second scale in the cubic construction still gives every
exponent. Extra space will carry one switch at each intervening step. -/
import Probes12
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range
noncomputable section
variable {i j : ℕ}

def heightN (i : ℕ) := 2*i+2
def base (i : ℕ) := M (heightN i)
def volume (i : ℕ) : ℕ := 2^(E (heightN i)-Q (heightN i))

theorem bpos (i : ℕ) : 0<base i := posM _
theorem exp_at (i : ℕ) : E (heightN i) = (2*i+4)^3 := by simp [E,heightN,add_assoc]
theorem loss_at (i : ℕ) : Q (heightN i) = (2*i+4)^2 := by simp [Q,heightN,add_assoc]

theorem capacity (i : ℕ) : 44 * base i ≤ (volume i)^2 := by
  have s : 6 + E (heightN i) ≤ (E (heightN i)-Q (heightN i))*2 := by
    have t : 6 + 2 * Q (heightN i) ≤ E (heightN i) := by
      rw [exp_at,loss_at]
      have r := Nat.zero_le (i^3)
      have u := Nat.zero_le (i^2)
      linarith only [r,u,Nat.zero_le i]
    omega
  have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) s
  rw [pow_add, pow_mul] at v
  exact (Nat.mul_le_mul_right _ (by decide : 44≤(2:ℕ)^6)).trans v

theorem spread (u : i<j) : 200 * base i < 10 * base j := by
  have t : E (heightN i) + 5 ≤ E (heightN (i+1)) := by
    rw [exp_at,exp_at]
    linarith only [Nat.zero_le (i^2),Nat.zero_le i]
  have w : E (heightN (i+1)) ≤ E (heightN j) := by
    rw [exp_at,exp_at]
    exact Nat.pow_le_pow_left (by omega) _
  have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (t.trans w)
  rw [pow_add] at v
  change base i * 32 ≤ base j at v
  have b := bpos i
  omega

theorem base_increases : StrictMono base := fun i j t => by have := spread t; omega

theorem second_margin {k d : ℝ} (u : 1≤k) (z : 0<d) (v : 32≤k*d) :
    ((k+2)^3 + 4)*(1-d) ≤ k^3-k^2 := by
  have a := mul_le_mul_of_nonneg_left v (sq_nonneg k)
  have b : k≤k^2 := by nlinarith only [u]
  have w : 0 ≤ (6*k^2+12*k+12)*d := by positivity
  linarith only [a,b,w,u]

theorem ranges {d : ℝ} (q : 0<d) (u : d≤1)
    (t : 32 ≤ ((2:ℝ)*i+4)*d) :
    (14 * (base (i+1):ℝ)) ^ (1-d) ≤ (volume i:ℝ) := by
  have b : 14 * (base (i+1):ℝ) ≤ (2:ℝ)^(E (heightN (i+1))+4) := by
    rw [base,M,pow_add]
    push_cast
    linarith only [show 0≤(2:ℝ)^E (heightN (i+1)) by positivity]
  have l : ((E (heightN (i+1))+4:ℕ):ℝ)*(1-d) ≤ ((E (heightN i)-Q (heightN i):ℕ):ℝ) := by
    rw [Nat.cast_sub (QE _),exp_at,exp_at,loss_at]
    push_cast
    linarith only [second_margin (by linarith only [Nat.cast_nonneg (α:=ℝ) i] : 1≤2*(i:ℝ)+4) q t]
  refine (Real.rpow_le_rpow (by positivity) b (sub_nonneg.mpr u)).trans ?_
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),volume]
  push_cast
  simpa only [Nat.cast_add,Nat.cast_ofNat,Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) l

#print axioms capacity
#print axioms spread
#print axioms base_increases
#print axioms second_margin
#print axioms ranges
end
end TP01.Reading
