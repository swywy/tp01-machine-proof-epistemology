/- Same family of blocks, with the public scale and the public
conditions on the prime and residue sequences left explicit. -/
import APNOriginalB
import Repeat
import Price
import Subpower
import Canonical
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedB
open Quadratic Reading Selector
open Thin (root largeFor ample finitePos)
open Cubic (allExponents uniform_implies_good_size)
noncomputable section

theorem no_repeat {B : ℕ → Set ℕ} {p : ℕ → ℕ} {c : ℝ}
    (h : IsGoodSarkozySeq B p c) : strict (⋃ i, B i) := by
  refine (condition (sarkozy_implies_good h)).mpr ?_
  obtain ⟨z,r,u,w,s,_⟩ := h
  intro a l b g t f
  obtain ⟨i,ai⟩ := mem_iUnion.mp l
  obtain ⟨j,bj⟩ := mem_iUnion.mp g
  rcases lt_trichotomy i j with d|d|d
  · exact sarkozy_case_diff2 a b b (p i) (r i) (z i a ai) (u i j d b bj) (u i j d b bj) f
  · subst j
    exact sarkozy_case_same a b b (w i a ai b bj b bj t t) t t f
  · exact t.not_ge (s j i d b bj a ai).le

theorem public_seq {c : ℝ} (t : 0<c) (l : c<1) :
    ∃ B p, IsGoodSarkozySeq B p c ∧ strict (⋃ i, B i) ∧ largeFor c (⋃ i, B i) := by
  obtain ⟨B,p,g⟩ := exists_sarkozy_seq c t l
  exact ⟨B,p,g,no_repeat g,g.2.2.2.2.2.2⟩

def primeSpec (p : ℕ → ℕ) :=
  (∀ n, p n > 2) ∧ (∀ n m, n < m → p n ≠ p m) ∧
  (∀ n, Nat.Prime (p n)) ∧ (∀ n, p n ≤ 2^(n+2))

def congruent (p C : ℕ → ℕ) :=
  ∀ n, C n % p n = 0 ∧ ∀ i, i<n → C n % p i = 1

theorem interface_check : ∃ p : ℕ → ℕ, primeSpec p := sarkozy_primes

theorem slow_spec : primeSpec slow :=
  ⟨odd,fun _ _ t => (increasing t).ne,slow_prime,slow_bound⟩

theorem primeSpec.limits {p} (v : primeSpec p) : Limits p := ⟨v.1,v.2.2.2⟩

theorem have_prime : Effective.available := by
  intro i
  have u := Nat.exists_prime_lt_and_le_two_mul (2^(i+1)) (by norm_num)
  simpa only [_root_.pow_succ' 2 (i+1)] using u

theorem top_spec : primeSpec Effective.topPrime := Effective.primes have_prime

theorem rich : Dyadic Effective.topPrime :=
  ⟨fun n => (Effective.dyadic have_prime n).2.1,top_spec.2.2.2⟩

theorem measured {a} (h : 2≤a) {p} (v : Limits p) (C : ℕ → ℕ) : SizeFact a p C := by
  intro n
  have b : 4*radius a n ≥ P_n_def p n := by
    change lengthN p n ≤ _
    have := v.fits h n
    omega
  exact B_seq_ncard (radius a) p C n b (v.mod_pos n)

theorem assemble {a} (h : 2≤a) {p C} (v : Limits p) (w : congruent p C)
    {c : ℝ} (g : largeFor c (total a p C)) (f : (total a p C).Infinite) :
    IsGoodSarkozySeq (block a p C) p c ∧ strict (total a p C) ∧
      (∀ x∈total a p C, 0<x) := by
  have props := fun n => B_n_props p C (radius a) n (w n).1 (w n).2
  have b := sarkozy_seq_of_aux (block a p C) p (radius a) c
    (fun n => (props n).1) v.gt (fun n m t => (props m).2.1 n t)
    (fun n => (props n).2.2.1) (fun n => (props n).2.2.2)
    (fun _ _ t => separation h t) f g
  refine ⟨b,no_repeat b,?_⟩
  intro x z
  obtain ⟨i,y⟩ := mem_iUnion.mp z
  have r := (props i).2.2.1 x y
  have s := rad_pos a i
  omega

theorem dyadic_case {c : ℝ} (q : 0<c) {p C} (v : primeSpec p) (d : Dyadic p)
    (w : congruent p C) :
    let A := total (parameter c) p C
    strict A ∧ (∀ x∈A, 0<x) ∧ exactClaims c A := by
  have h : 2≤parameter c := (le_trans (by decide : 2≤4) (integer_size q).1)
  have r := specified q d (measured h v.limits C)
  have b := assemble h v.limits w r.1 (Thin.infinite Thin.root_grows r.2.2.1)
  exact ⟨b.2.1,b.2.2,r⟩

theorem odd_case {a} (h : 2≤a) {C} (w : congruent slow C) :
    let A := total a slow C
    strict A ∧ (∀ x∈A, 0<x) ∧ allExponents A ∧ ample A root ∧ ¬finitePos A root := by
  have r := paid h slow_spec.limits (measured h slow_spec.limits C) (slow_cheap h)
  have f := uniform_implies_good_size r
  have b := assemble h slow_spec.limits w (r 1 one_pos) f.1
  exact ⟨b.2.1,b.2.2,r,f.2⟩

theorem cubic_strong : strict Effective.source ∧ (∀ x∈Effective.source, 0<x) ∧
    allExponents Effective.source := by
  open Effective Cubic in
    obtain ⟨gt,dist,pr,smallp⟩ := Effective.primes have_prime
    obtain ⟨C,cc⟩ := sarkozy_CRT topPrime pr dist
    let p := topPrime
    let B := fun n => { x ∈ Icc (10*M n) (14*M n) | x % P_n_def p n = C n % P_n_def p n }
    have props := fun n => B_n_props p C M n (cc n).1 (cc n).2
    have inc : ∀ n, B n ⊆ portion n := by
      intro n x b
      exact ⟨b.1.1,b.1.2,(props n).1 x b,fun i v => (props n).2.1 i v x b⟩
    have bound := P_n_bound p smallp
    have ppos := P_n_def_pos p gt
    have w : allExponents source := by
      apply from_residues ppos bound inc
      intro n
      have l : 4*M n ≥ P_n_def p n := by
        have b := (bound n).trans (Cubic.small n)
        omega
      exact B_seq_ncard M p C n l (ppos n)
    have y := sarkozy_seq_of_aux portion p M (1/4)
      (fun _ _ z => z.2.2.1) gt (fun i _ b _ z => z.2.2.2 i b)
      (fun _ _ z => z.1) (fun _ _ z => z.2.1)
      (fun _ _ t => gap t) (uniform_implies_good_size w).1 (w _ (by norm_num))
    exact ⟨no_repeat y,positive_source,w⟩

#print axioms Erdos12.target_theorem_0
#print axioms no_repeat
#print axioms public_seq
#print axioms interface_check
#print axioms slow_spec
#print axioms primeSpec.limits
#print axioms have_prime
#print axioms top_spec
#print axioms rich
#print axioms measured
#print axioms assemble
#print axioms dyadic_case
#print axioms odd_case
#print axioms cubic_strong
end
end TP01.NamedB
