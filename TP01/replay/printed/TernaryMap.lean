/- Direct reading of the paper's #12(i) recoding map. We need no
no-three-term-progression hypothesis for the divisibility condition. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
namespace TP01.PaperA

def code (n : ℕ) : ℕ :=
  if n=0 then 0 else 3*code (n/2)+n%2
termination_by n
decreasing_by omega

theorem nil : code 0 = 0 := by rw [code];simp

theorem split (n : ℕ) : code n=3*code (n/2)+n%2 := by
  by_cases z : n=0
  · subst n; simp [nil]
  · rw [code,if_neg z]

theorem inc : StrictMono code := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [split n,split (n+1)]
    by_cases u : (n+1)/2=n/2
    · rw [u];omega
    · rw [show (n+1)/2=n/2+1 by omega]
      have := ih (n/2) (by omega)
      omega

theorem bound {k n : ℕ} (h : n<2^k) : code n<3^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n=0 by omega,nil];decide
  | succ k ih =>
    rw [pow_succ] at h
    have := ih (n:=n/2) (by omega)
    rw [split n,pow_succ]
    omega

theorem small (n : ℕ) : code n^3 ≤ n^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · simp [z,nil]
    let d := n/2
    have r := ih d (by unfold d;omega)
    by_cases t : d=0
    · have u : n=1 := by unfold d at t;omega
      subst n
      rw [split 1];simp [nil]
    have l : d ≤ code d := inc.id_le d
    have f : n=2*d ∨ n=2*d+1 := by unfold d;omega
    rw [split n]
    change (3*code d+n%2)^3 ≤ n^5
    rcases f with f|f
    · rw [show n%2=0 by omega,add_zero,f]
      nlinarith only [r,Nat.zero_le (d^5)]
    · have y : (3*code d+1)*d ≤ (3*d+1)*code d := by linarith only [l]
      have b := (Nat.pow_le_pow_left y 3).trans
        (by rw [mul_pow]; exact Nat.mul_le_mul_left _ r :
          ((3*d+1)*code d)^3 ≤ (3*d+1)^3*d^5)
      have g : (3*d+1)^3*d^5 ≤ (2*d+1)^5*d^3 := by
        linarith only [Nat.zero_le (d^8),Nat.zero_le (d^7),Nat.zero_le (d^6),
          Nat.zero_le (d^5),Nat.zero_le (d^4),Nat.zero_le (d^3)]
      rw [show n%2=1 by omega,f]
      rw [mul_pow] at b
      exact Nat.le_of_mul_le_mul_right (b.trans g) (Nat.pow_pos (Nat.pos_of_ne_zero t))

#print axioms nil
#print axioms split
#print axioms inc
#print axioms bound
#print axioms small
end TP01.PaperA
