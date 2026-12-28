/- Retain just the two numerical bounds visible in the prime interface.
All exponents at one fixed quadratic radius will be decided by the
growth of the product, not by an invisible lower bound on each prime. -/
import Release
set_option autoImplicit false
open Set Filter
namespace TP01.Selector
open Quadratic Thin Cubic
noncomputable section
variable {a : ℕ} {p C : ℕ → ℕ}

structure Limits (p : ℕ → ℕ) : Prop where
  gt : ∀ n, 2 < p n
  bound : ∀ n, p n ≤ 2^(n+2)

def cheap (a : ℕ) (p : ℕ → ℕ) :=
  ∀ d : ℝ, 0<d → ∀ᶠ n in atTop, (lengthN p n:ℝ) ≤ (radius a n:ℝ)^d

theorem Limits.mod_pos (v : Limits p) (n : ℕ) : 0 < lengthN p n := by
  have r : ∀ i, 0 < p i := fun i => lt_trans (by decide) (v.gt i)
  exact Nat.mul_pos (r _) (Finset.prod_pos fun i _ => r i)

theorem Limits.double (v : Limits p) (h : 2≤a) (n : ℕ) :
    2*ratio a p n ≤ ratio a p (n+1) := by
  have l : 2*p (n+1) ≤ 2^(n+4) := (Nat.mul_le_mul_left _ (v.bound _)).trans_eq
    (pow_succ' 2 (n+1+2)).symm
  have t : 2 * radius a n * p (n+1) ≤ radius a (n+1) := by
    rw [mul_comm 2,mul_assoc]
    refine (Nat.mul_le_mul_left _ l).trans ?_
    rw [radius,radius,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (grows h n)
  have b : (0:ℝ) < lengthN p n := by exact_mod_cast v.mod_pos n
  have g : (0:ℝ) < p (n+1) := by exact_mod_cast (show 0<p (n+1) from lt_trans (by decide) (v.gt _))
  rw [ratio,ratio,mod_succ,Nat.cast_mul,div_mul_eq_div_div,←mul_div_assoc,
    le_div_iff₀ g,div_mul_eq_mul_div,div_le_div_iff_of_pos_right b]
  exact_mod_cast t

theorem Limits.unit (v : Limits p) (h : 2≤a) (n : ℕ) : 1 ≤ ratio a p n := by
  induction n with
  | zero =>
    have b : 2 ≤ expN a 0 := h.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have y : p 0 ≤ radius a 0 := (v.bound _).trans (Nat.pow_le_pow_right (by decide) b)
    rw [ratio,one_le_div (by exact_mod_cast v.mod_pos _ : (0:ℝ)<lengthN p 0)]
    exact_mod_cast (show lengthN p 0 ≤ radius a 0 by simpa [lengthN] using y)
  | succ n ih => linarith only [v.double h n,ih]

theorem Limits.fits (v : Limits p) (h : 2≤a) (n : ℕ) : lengthN p n ≤ radius a n := by
  have b := v.unit h n
  rw [ratio,one_le_div (by exact_mod_cast v.mod_pos _ : (0:ℝ)<lengthN p n)] at b
  exact_mod_cast b

theorem high (h : 2≤a) (v : Limits p) (C : ℕ → ℕ) (n : ℕ) :
    ((through a p C n).ncard:ℝ) ≤ 30*ratio a p n := by
  have b (i : ℕ) : ((block a p C i).ncard:ℝ) ≤ 15*ratio a p i := by
    have r : ((14*radius a i / lengthN p i:ℕ):ℝ) ≤ 14*ratio a p i := by
      rw [ratio,←mul_div_assoc,le_div_iff₀
        (by exact_mod_cast v.mod_pos _ : (0:ℝ)<lengthN p i)]
      exact_mod_cast Nat.div_mul_le_self (14*radius a i) (lengthN p i)
    have t := (Nat.cast_le (α:=ℝ)).mpr (capacity a p C i)
    rw [Nat.cast_add,Nat.cast_one] at t
    linarith only [t,r,v.unit h i]
  induction n with
  | zero =>
    rw [through_zero]
    linarith only [b 0,v.unit h 0]
  | succ n ih =>
    rw [through_step]
    have t := (Nat.cast_le (α:=ℝ)).mpr
      (Set.ncard_union_le (through a p C n) (block a p C (n+1)))
    rw [Nat.cast_add] at t
    linarith only [b (n+1),v.double h n,t,ih]

theorem lower (h : 2≤a) (v : Limits p) (s : SizeFact a p C)
    {n N : ℕ} (t : 14*radius a n ≤ N) :
    ratio a p n ≤ (cnt (total a p C) N:ℝ) := by
  have inc : block a p C n ⊆ total a p C ∩ Icc 1 N := by
    intro x b
    refine ⟨mem_iUnion_of_mem n b,?_,b.1.2.trans t⟩
    have l := b.1.1
    have r := rad_pos a n
    omega
  have d : (block a p C n).ncard ≤ cnt (total a p C) N :=
    Set.ncard_le_ncard inc ((Set.finite_Icc _ _).inter_of_right _)
  have y : 4*ratio a p n -1 ≤ ((block a p C n).ncard:ℝ) := by
    rw [ratio,←mul_div_assoc]
    exact s n
  refine le_trans ?_ (Nat.cast_le.mpr d)
  linarith only [y,v.unit h n]

theorem upper (h : 2≤a) (v : Limits p) (C : ℕ → ℕ) (n : ℕ) :
    (cnt (total a p C) (radius a n):ℝ) ≤ 30*ratio a p n := by
  have inc : total a p C ∩ Icc 1 (radius a n) ⊆ through a p C n := by
    rintro x ⟨y,_,t⟩
    obtain ⟨i,z⟩ := mem_iUnion.mp y
    refine ⟨i,le_of_not_gt fun e => ?_,z⟩
    have r := strict_radius h e
    have u := z.1.1
    omega
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard inc (through_finite _ _ _ _))).trans (high h v C n)

#print axioms Limits.mod_pos
#print axioms Limits.double
#print axioms Limits.unit
#print axioms Limits.fits
#print axioms high
#print axioms lower
#print axioms upper
end
end TP01.Selector
