/-
The new scale M_n = 2^((n+2)^3) is independent of c.
The exponent used to absorb the modulus and the next-block gap is
  ((k+1)^3+4)(1-c) ≤ k^3-k^2   if k c ≥ 12 and k ≥ 1.
No number-theoretic premise is used in these arithmetic lemmas.
-/
import Power12
set_option autoImplicit false
open Set Filter
namespace TP01.Cubic
noncomputable section

def E (n : ℕ) := (n+2)^3
def Q (n : ℕ) := (n+2)^2
def M (n : ℕ) := 2^(E n)

theorem posM (n : ℕ) : 0 < M n := Nat.pow_pos (by decide)
theorem QE (n : ℕ) : Q n ≤ E n := Nat.pow_le_pow_right (by omega) (by decide)
theorem small (n : ℕ) : 2 ^ Q n ≤ M n := Nat.pow_le_pow_right (by decide) (QE n)

theorem gap {n m : ℕ} (u : n<m) : 14 * M n < 10 * M m := by
  have a : E n + 1 ≤ E m := Nat.pow_lt_pow_left (show n+2<m+2 by omega) (by decide)
  have b : M n * 2 ≤ M m := by
    unfold M
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) a
  have t := posM n
  omega

theorem increasing : StrictMono (fun n => 14*M n) := by
  intro n m h
  have t := gap h
  dsimp
  omega

theorem bracket {N j : ℕ} (h : 14*M j ≤ N) :
    ∃ n ≥ j, 14*M n ≤ N ∧ N < 14*M (n+1) := by
  have hh : ∃ m, N < 14*M m := ⟨N+1, increasing.id_le (N+1)⟩
  have t := Nat.find_spec hh
  have u : j < Nat.find hh := increasing.lt_iff_lt.mp (h.trans_lt t)
  let n := Nat.find hh - 1
  have b : n+1=Nat.find hh := by unfold n; omega
  refine ⟨n, by omega, le_of_not_gt (Nat.find_min hh (show n<Nat.find hh by omega)), ?_⟩
  rw [b]
  exact t

theorem count_bound {n p : ℕ} (hp : 0 < p) (b : p ≤ 2 ^ Q n) :
    (2:ℝ)^(E n-Q n) ≤ 4 * (M n:ℝ) / p - 1 := by
  have l : 1 ≤ (2:ℝ) ^ (E n-Q n) := one_le_pow₀ (by norm_num)
  have t : (2:ℝ) ^ (E n-Q n) * p ≤ (M n:ℝ) := by
    have u : (p:ℝ) ≤ (2:ℝ) ^ Q n := by exact_mod_cast b
    refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (2:ℝ)^(E n-Q n))).trans ?_
    rw [←pow_add, Nat.sub_add_cancel (QE n), M]
    push_cast
    exact le_rfl
  have m := (le_div_iff₀ (show 0 < (p:ℝ) by exact_mod_cast hp)).mpr t
  rw [mul_div_assoc]
  linarith only [l,m]

theorem exponent {c k : ℝ} (h : 1 ≤ k) (g : 12 ≤ k*c) (p : 0 < c) :
    ((k+1)^3+4)*(1-c) ≤ k^3-k^2 := by
  have t := mul_le_mul_of_nonneg_left g (sq_nonneg k)
  have u : k ≤ k^2 := by nlinarith only [h]
  have z : 0 ≤ (3*k^2+3*k+5)*c := by positivity
  linarith only [t,u,h,z]

theorem fits {n : ℕ} {c : ℝ} (hc : 0<c) (hc' : c≤1)
    (g : 12 ≤ (n+2:ℝ)*c) :
    (14*(M (n+1):ℝ))^(1-c) ≤ (2:ℝ)^(E n-Q n) := by
  have b : 14*(M (n+1):ℝ) ≤ (2:ℝ)^(E (n+1)+4) := by
    rw [M,pow_add]
    push_cast
    linarith only [show 0 ≤ (2:ℝ)^E (n+1) by positivity]
  have v : ((E (n+1)+4:ℕ):ℝ) * (1-c) ≤ ((E n-Q n:ℕ):ℝ) := by
    rw [Nat.cast_sub (QE n)]
    unfold E Q
    push_cast
    have u := exponent (show (1:ℝ) ≤ (n:ℝ)+2 by linarith only [Nat.cast_nonneg (α:=ℝ) n]) g hc
    linarith only [u]
  refine (Real.rpow_le_rpow (by positivity) b (sub_nonneg.mpr hc')).trans ?_
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) v).trans_eq
    (Real.rpow_natCast _ _)

#print axioms posM
#print axioms QE
#print axioms small
#print axioms gap
#print axioms increasing
#print axioms bracket
#print axioms count_bound
#print axioms exponent
#print axioms fits
end
end TP01.Cubic
