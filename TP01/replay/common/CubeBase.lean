/-
TP-01 W. Deterministic expansion of half sets by a very thin set of shifts.
Lean 4.27, mathlib a3a10db. No randomness or analytic concentration theorem.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
set_option autoImplicit false

namespace TP01.Cube
open Finset

/-- Hamming distance of the low n bits; only inputs below 2^n will matter. -/
def ham : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y => ham n (x%2^n) (y%2^n) + if x / 2^n = y / 2^n then 0 else 1

theorem self (n x : ℕ) : ham n x x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [ham,ih,if_true,Nat.add_zero]

theorem triangle (n x y z : ℕ) : ham n x z ≤ ham n x y + ham n y z := by
  induction n generalizing x y z with
  | zero => simp [ham]
  | succ n ih =>
    simp only [ham]
    have h := ih (x%2^n) (y%2^n) (z%2^n)
    split_ifs <;> omega

theorem symm (n x y : ℕ) : ham n x y = ham n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [ham,ham,ih]
    split_ifs <;> omega

theorem block {n x y : ℕ} (hx : x<2^n) (hy : y<2^n) :
    ham (n+1) x y = ham n x y ∧
    ham (n+1) (2^n+x) (2^n+y) = ham n x y ∧
    ham (n+1) (2^n+x) y = ham n x y + 1 ∧
    ham (n+1) x (2^n+y) = ham n x y + 1 := by
  have pos : 0<(2:ℕ)^n := by positivity
  have dx : (2^n+x)/2^n=1 := by
    rw [add_comm, Nat.add_div_right _ pos, Nat.div_eq_of_lt hx]
  have dy : (2^n+y)/2^n=1 := by
    rw [add_comm, Nat.add_div_right _ pos, Nat.div_eq_of_lt hy]
  have mx : (2^n+x)%2^n=x := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt hx]
  have my : (2^n+y)%2^n=y := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt hy]
  simp only [ham,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,mx,my,dx,dy,
             Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy]
  simp

/-- Unnormalized integer form of the bounded-differences variance estimate. -/
def Lip (n : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ x<2^n, ∀ y<2^n, f x-f y≤(ham n x y:ℤ)

private theorem avg {N : ℕ} {f g : ℕ → ℤ} (h : ∀ i<N, f i-g i≤1) :
    ∑ x ∈ range N, f x - ∑ x ∈ range N, g x ≤ (N:ℤ) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _x ∈ range N, (1:ℤ) := sum_le_sum fun x hx => h x (mem_range.mp hx)
    _ = _ := by simp

theorem variance (n : ℕ) (f : ℕ → ℤ) (hf : Lip n f) :
    4 * ((2:ℤ)^n * ∑ x ∈ range (2^n), f x ^ 2 -
         (∑ x ∈ range (2^n), f x)^2) ≤ (n:ℤ) * ((2:ℤ)^n)^2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have size : (2:ℕ)^(n+1)=2^n+2^n := by rw [pow_succ]; omega
    unfold Lip at hf
    rw [size] at hf ⊢
    let g := fun i : ℕ => f (2^n+i)
    have hf0 : Lip n f := by
      intro x hx y hy
      have h := hf x (by omega) y (by omega)
      rw [(block hx hy).1] at h
      exact h
    have hg : Lip n g := by
      intro x hx y hy
      have h := hf (2^n+x) (by omega) (2^n+y) (by omega)
      rw [(block hx hy).2.1] at h
      exact h
    have d : (∑ x ∈ range (2^n), f x - ∑ x ∈ range (2^n), g x)^2
        ≤ ((2:ℤ)^n)^2 := by
      have a : ∑ x ∈ range (2^n), f x - ∑ x ∈ range (2^n), g x ≤ ((2:ℕ)^n:ℤ) := by
        apply avg
        intro i hi
        have h := hf i (by omega) (2^n+i) (by omega)
        rw [(block hi hi).2.2.2,self] at h
        simpa [g] using h
      have b : ∑ x ∈ range (2^n), g x - ∑ x ∈ range (2^n), f x ≤ ((2:ℕ)^n:ℤ) := by
        apply avg
        intro i hi
        have h := hf (2^n+i) (by omega) i (by omega)
        rw [(block hi hi).2.2.1,self] at h
        simpa [g] using h
      push_cast at a b
      exact sq_le_sq' (by linarith) a
    rw [sum_range_add,sum_range_add, pow_succ (2:ℤ)]
    push_cast
    dsimp [g] at hg d
    have a := ih f hf0
    have b := ih _ hg
    linarith only [a,b,d]

#print axioms triangle
#print axioms block
#print axioms variance
end TP01.Cube
