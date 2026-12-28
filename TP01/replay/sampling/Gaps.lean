/- If the multiplicative covering property fails, arbitrarily late
windows [x,x^54] have no sampled exponent with an intermediate
coefficient. The constants have slack for the selector's look-ahead. -/
import Coverage
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section

def gap (S : Set ℝ) (p : ℝ) (x : ℕ) := ∀ c∈S,
  (∀ n : ℕ, x≤n → n≤x^54 → 1/2 ≤ Real.exp (-((c-1/2)*Real.log n))) ∨
  (∀ n : ℕ, x≤n → Real.exp (-((c-1/2)*Real.log n)) ≤ p/2)

theorem avoid {S : Set ℝ} (g : ¬covers S) {K r : ℝ} (a : 0<K) (b : 0<r) :
    ∃ x : ℝ, 0<x ∧ x≤r ∧ ∀ c∈S, c-1/2<x ∨ K*x<c-1/2 := by
  by_contra! y
  exact g ⟨K,a,r,b,y⟩

theorem rounding {a h : ℝ} {N : ℕ} (n : 2≤N) (g : 0<h)
    (w : Real.log N ≤ a/h) :
    ∃ x : ℕ, N≤x ∧ a≤h*Real.log x ∧ h*Real.log x≤2*a := by
  let x := Nat.ceil (Real.exp (a/h))
  have v : (N:ℝ) ≤ Real.exp (a/h) :=
    (Real.exp_log (by positivity : (0:ℝ)<N)).symm.trans_le (Real.exp_le_exp.mpr w)
  have t : Real.exp (a/h) ≤ (x:ℝ) := Nat.le_ceil _
  have l : N≤x := Nat.cast_le.mp (v.trans t)
  have z : (x:ℝ) ≤ Real.exp (a/h) * Real.exp (a/h) := by
    have m : (x:ℝ) < Real.exp (a/h)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have u : (2:ℝ) ≤ Real.exp (a/h) := (by exact_mod_cast n : (2:ℝ)≤N).trans v
    nlinarith only [m,u]
  rw [←Real.exp_add] at z
  have b : 0<(x:ℝ) := by positivity
  have d : a/h ≤ Real.log x := (Real.le_log_iff_exp_le b).mpr t
  have e := (Real.log_le_iff_le_exp b).mpr z
  refine ⟨x,l,(div_le_iff₀' g).mp d,?_⟩
  rw [show a/h+a/h=2*a/h by ring] at e
  exact (le_div_iff₀' g).mp e

theorem gaps {S : Set ℝ} (g : ¬covers S) {p : ℝ} (u : 0<p) (M : ℕ) :
    ∃ x : ℕ, M≤x ∧ gap S p x := by
  let a := Real.log 2/108
  let N := max M 2
  have v : 2≤N := le_max_right _ _
  have a' : 0<a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have lp : 0<Real.log N :=
    Real.log_pos (by exact_mod_cast (show 1<N by omega))
  let b := |Real.log (p/2)|+1
  have b' : 0<b := by unfold b; positivity
  obtain ⟨h,t,z,d⟩ := avoid g (div_pos b' a') (div_pos a' lp)
  obtain ⟨x,n,l,r⟩ := rounding (a:=a) v t ((le_div_iff₀ t).mpr
    (by linarith only [(le_div_iff₀ lp).mp z]))
  refine ⟨x,(le_max_left _ _).trans n,fun c j => ?_⟩
  rcases d c j with e|e
  · left
    intro k m f
    have y : 1≤k := by omega
    have s : Real.log k≤54*Real.log x := by
      have q := Real.log_le_log (by positivity : (0:ℝ)<k) (Nat.cast_le.mpr f)
      rw [Nat.cast_pow, Real.log_pow] at q
      norm_num at q
      exact q
    have L := Real.log_nonneg (by exact_mod_cast y : (1:ℝ)≤k)
    have bound : (c-1/2)*Real.log k ≤ Real.log 2 := by
      have i := (mul_le_mul_of_nonneg_right e.le L).trans (mul_le_mul_of_nonneg_left s t.le)
      unfold a at r
      linarith only [i,r]
    exact (show (1:ℝ)/2=Real.exp (-(Real.log 2)) by
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]).trans_le
        (Real.exp_le_exp.mpr (neg_le_neg bound))
  · right
    intro k m
    have q : 0<(x:ℝ) := by exact_mod_cast (show 0<x by omega)
    have w := Real.log_le_log q (Nat.cast_le.mpr m)
    have y := mul_le_mul_of_nonneg_left l (div_pos b' a').le
    rw [div_mul_cancel₀ _ a'.ne',←mul_assoc] at y
    have t' := mul_le_mul e.le w
      (Real.log_nonneg (by exact_mod_cast (show 1≤x by omega))) ((mul_pos (div_pos b' a') t).le.trans e.le)
    have bound : -( (c-1/2)*Real.log k) ≤ Real.log (p/2) := by
      unfold b at y
      linarith only [t',y,neg_le_abs (Real.log (p/2))]
    exact (Real.exp_le_exp.mpr bound).trans_eq (Real.exp_log (half_pos u))

#print axioms avoid
#print axioms rounding
#print axioms gaps
end
end TP01.Sampling
