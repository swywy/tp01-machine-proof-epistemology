/-
This file freezes *the choices allowed by the proof bodies* of the
public #12(ii) release. In the statement of its prime existence lemma
the lower bound is not exposed. In its body Bertrand is applied to
2^(n+1). No source identity is inferred from proof irrelevance.
-/
import Probes12
set_option autoImplicit false
open Filter Set
namespace TP01.Quadratic
noncomputable section

def expN (a n : ℕ) := a * (n+2*a)^2
def radius (a n : ℕ) : ℕ := 2 ^ expN a n
def cut (a : ℕ) : ℝ := 1/(2*(a:ℝ))
def lengthN (p : ℕ → ℕ) (n : ℕ) := p n * ∏ m ∈ Finset.range n, p m
def block (a : ℕ) (p C : ℕ → ℕ) (n : ℕ) :=
  {x ∈ Icc (10*radius a n) (14*radius a n) | x % lengthN p n = C n % lengthN p n}
def total (a : ℕ) (p C : ℕ → ℕ) := ⋃ n, block a p C n
def lo (n : ℕ) : ℝ := ((n:ℝ)+1)*(n+2)/2
def hi (n : ℕ) : ℝ := ((n:ℝ)+1)*(n+4)/2
def ratio (a : ℕ) (p : ℕ → ℕ) (n : ℕ) : ℝ := radius a n / (lengthN p n : ℝ)
structure Dyadic (p : ℕ → ℕ) : Prop where
  left : ∀ n, 2^(n+1) < p n
  right : ∀ n, p n ≤ 2^(n+2)

variable {a n : ℕ} {p : ℕ → ℕ}

theorem mod_succ (p : ℕ → ℕ) (n : ℕ) : lengthN p (n+1) = lengthN p n * p (n+1) := by
  simp only [lengthN, Finset.prod_range_succ]
  ac_rfl

theorem Dyadic.pos (v : Dyadic p) (n : ℕ) : 0<p n := lt_trans (by positivity) (v.left n)

theorem Dyadic.mod_pos (v : Dyadic p) (n : ℕ) : 0 < lengthN p n := by
  exact Nat.mul_pos (v.pos _) (Finset.prod_pos fun i _ => v.pos i)

theorem Dyadic.bounds (v : Dyadic p) (n : ℕ) :
    (2:ℝ)^(lo n) ≤ lengthN p n ∧ (lengthN p n:ℝ) ≤ (2:ℝ)^(hi n) := by
  induction n with
  | zero =>
    have u : 2 < p 0 := by simpa using v.left 0
    have t : p 0 ≤ 4 := by simpa using v.right 0
    norm_num [lengthN,lo,hi]
    exact ⟨by exact_mod_cast u.le,by exact_mod_cast t⟩
  | succ n ih =>
    have u : lo (n+1) = lo n + ((n+1+1:ℕ):ℝ) := by unfold lo; push_cast; ring
    have t : hi (n+1) = hi n + ((n+1+2:ℕ):ℝ) := by unfold hi; push_cast; ring
    rw [mod_succ,Nat.cast_mul,u,t,Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_natCast]
    refine ⟨mul_le_mul ih.1 ?_ (by positivity) (by positivity),
      mul_le_mul ih.2 ?_ (by positivity) (by positivity)⟩
    · exact_mod_cast (v.left (n+1)).le
    · exact_mod_cast v.right (n+1)

theorem rad_pos (a n : ℕ) : 0 < radius a n := Nat.pow_pos (by decide)

theorem grows (h : 2 ≤ a) (n : ℕ) : expN a n + (n+4) ≤ expN a (n+1) := by
  unfold expN
  nlinarith [Nat.mul_le_mul_right n h]

theorem doubling (h : 2 ≤ a) (v : Dyadic p) (n : ℕ) :
    2 * ratio a p n ≤ ratio a p (n+1) := by
  have t : radius a n * 2^(n+4) ≤ radius a (n+1) := by
    unfold radius
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (grows h n)
  have u : 2 * p (n+1) ≤ 2^(n+4) :=
    (Nat.mul_le_mul_left 2 (v.right _)).trans_eq (pow_succ' 2 (n+1+2)).symm
  have b : 2 * radius a n * p (n+1) ≤ radius a (n+1) := by
    rw [show 2 * radius a n * p (n+1) = radius a n * (2 * p (n+1)) by ring]
    exact (Nat.mul_le_mul_left _ u).trans t
  rw [ratio,ratio,mod_succ,Nat.cast_mul,div_mul_eq_div_div,←mul_div_assoc]
  have l : 0 < (lengthN p n:ℝ) := by exact_mod_cast v.mod_pos n
  have g : 0 < (p (n+1):ℝ) := by exact_mod_cast v.pos _
  rw [le_div_iff₀ g,div_mul_eq_mul_div,div_le_div_iff_of_pos_right l]
  exact_mod_cast b

#print axioms mod_succ
#print axioms Dyadic.pos
#print axioms Dyadic.mod_pos
#print axioms Dyadic.bounds
#print axioms rad_pos
#print axioms grows
#print axioms doubling
end
end TP01.Quadratic
