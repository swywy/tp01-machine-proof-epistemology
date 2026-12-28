/- Actual input rule for public #12(ii). Parameter c is clamped to 1/2
in the final proof; the proof for 0<c<1 then sets a = ceil(3/c)+1. -/
import SharpEdge
import FinitePool
set_option autoImplicit false
open Set Filter
namespace TP01.Quadratic
open Thin Cubic Range
noncomputable section

def parameter (c : ℝ) := Nat.ceil (3 / min c (1/2)) + 1

theorem integer_size {c : ℝ} (q : 0<c) :
    4 ≤ parameter c ∧ cut (parameter c) < c := by
  let d := min c (1/2)
  have u : 0 < d := lt_min q (by norm_num)
  have w : d ≤ 1/2 := min_le_right _ _
  have h : 3 ≤ (Nat.ceil (3/d):ℝ) * d := (div_le_iff₀ u).mp (Nat.le_ceil _)
  have p : 3 ≤ (Nat.ceil (3/d):ℝ) := by
    nlinarith only [h,w,Nat.cast_nonneg (α:=ℝ) (Nat.ceil (3/d))]
  have b : 4 ≤ parameter c := Nat.succ_le_succ (by exact_mod_cast p)
  refine ⟨b,lt_of_lt_of_le ?_ (min_le_left c (1/2))⟩
  change 1/(2*(parameter c:ℝ)) < d
  apply (div_lt_iff₀ (by positivity : 0<2*(parameter c:ℝ))).mpr
  change 1< d * (2*((Nat.ceil (3/d)+1:ℕ):ℝ))
  push_cast
  linarith only [h,u]

theorem separation {a : ℕ} (h : 2 ≤ a) {n m : ℕ} (v : n<m) :
    14*radius a n < 10*radius a m := by
  have b : 2*radius a n ≤ radius a m := by
    rw [radius,radius,←pow_succ']
    have t := grows h n
    have y : expN a n + 1 ≤ expN a (n+1) := by omega
    have r : expN a (n+1) ≤ expN a m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.succ_le_of_lt v) _) 2)
    exact Nat.pow_le_pow_right (by decide) (y.trans r)
  have g := rad_pos a n
  omega

def exactClaims (c : ℝ) (A : Set ℕ) :=
   largeFor c A ∧ ¬allExponents A ∧ ample A root ∧ ¬finitePos A root ∧
   ∀ d : ℝ, (largeFor d A ↔ cut (parameter c) < d) ∧
     (ample A (weight d) ↔ cut (parameter c) < d) ∧ ¬finitePos A (weight d)

theorem specified {c : ℝ} {p C : ℕ → ℕ} (q : 0<c) (v : Dyadic p)
    (s : SizeFact (parameter c) p C) : exactClaims c (total (parameter c) p C) := by
  have b := integer_size q
  have h : 2≤parameter c := by omega
  have z := exact_profile h v s
  have w := unbounded_ampleness (quarter (over h v s (by
    unfold cut; exact one_div_lt_one_div_of_lt (by norm_num)
      (by exact_mod_cast (show 4 < 2*parameter c by omega)))))
  exact ⟨(z c).1.mpr b.2,fun g => fails h v C le_rfl (g _ (cut_pos h)),w.1,w.2,z⟩

#print axioms integer_size
#print axioms separation
#print axioms specified
end
end TP01.Quadratic
