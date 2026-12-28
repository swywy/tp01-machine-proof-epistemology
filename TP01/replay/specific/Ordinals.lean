/- The nth odd prime obeys all the bounds *stated* in sarkozy_primes.
An elementary polynomial upper bound suffices. No use of PNT. -/
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace TP01.Selector
noncomputable section

def slow (n : ℕ) := Nat.nth Nat.Prime (n+1)

theorem odd (n : ℕ) : 2 < slow n := by
  unfold slow
  have := Nat.add_two_le_nth_prime (n+1)
  omega

theorem increasing : StrictMono slow :=
  fun _ _ h => Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_lt_succ h)

theorem slow_prime (n : ℕ) : Nat.Prime (slow n) := Nat.prime_nth_prime _

theorem bertrand_upper (n : ℕ) : Nat.nth Nat.Prime n ≤ 2^(n+1) := by
  induction n with
  | zero => rw [Nat.nth_prime_zero_eq_two]; exact le_rfl
  | succ n ih =>
    obtain ⟨p,hp,h,t⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(n+1)) (by simp)
    have b : n < Nat.count Nat.Prime p := by
      apply (Nat.nth_lt_nth Nat.infinite_setOf_prime).mp
      rw [Nat.nth_count hp]
      exact ih.trans_lt h
    have g := (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr (Nat.succ_le_of_lt b)
    rw [Nat.nth_count hp] at g
    simpa only [pow_succ' 2 (n+1)] using g.trans t

theorem slow_bound (n : ℕ) : slow n ≤ 2^(n+2) := bertrand_upper (n+1)

theorem central_bound {n : ℕ} (h : 0<n) :
    n.centralBinom ≤ (2*n)^(Nat.primeCounting (2*n)) := by
  let S := n.centralBinom.primeFactors
  have r : S.card ≤ Nat.primeCounting (2*n) := by
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
    refine Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨?_,(Nat.mem_primeFactors.mp hp).1⟩
    apply Finset.mem_range.mpr
    exact Nat.succ_le_succ (Nat.le_two_mul_of_factorization_centralBinom_pos
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)))
  calc
    _ = ∏ p ∈ S, p ^ n.centralBinom.factorization p :=
      (Nat.factorization_prod_pow_eq_self (Nat.centralBinom_ne_zero n)).symm
    _ ≤ ∏ _p ∈ S, 2*n :=
      Finset.prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le (by omega : 0<2*n)
    _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right (by omega) r

theorem polynomial (i : ℕ) : slow i ≤ 2*(i+2)^4 := by
  let x := i+2
  let n := x^4
  have u : 2 ≤ x := Nat.le_add_left _ _
  have l : 4 ≤ n := by have := Nat.pow_le_pow_left u 4; unfold n;omega
  have r : (4*x+1)*x ≤ 2*n := by
    have h := Nat.mul_le_mul_right (x*x) (Nat.pow_le_pow_left u 2)
    unfold n
    nlinarith
  have t : 2*n ≤ 2^(4*x+1) := by
    rw [pow_succ',mul_comm 4 x,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _)
  have z : i+1 < Nat.primeCounting (2*n) := by
    by_contra! no
    have bad := calc
      4^n < n*n.centralBinom := Nat.four_pow_lt_mul_centralBinom n l
      _ ≤ 2*n * (2*n)^(Nat.primeCounting (2*n)) :=
        Nat.mul_le_mul (by omega) (central_bound (by omega))
      _ = (2*n)^(Nat.primeCounting (2*n)+1) := (pow_succ' _ _).symm
      _ ≤ (2*n)^x := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ no)
      _ ≤ (2^(4*x+1))^x := Nat.pow_le_pow_left t _
      _ = 2^((4*x+1)*x) := (pow_mul _ _ _).symm
      _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) r
      _ = 4^n := by rw [pow_mul]; rfl
    exact bad.false
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=2*n+1) z)

#print axioms odd
#print axioms increasing
#print axioms slow_prime
#print axioms bertrand_upper
#print axioms slow_bound
#print axioms central_bound
#print axioms polynomial
end
end TP01.Selector
