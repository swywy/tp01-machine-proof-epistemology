/- The printed CRT convention is fixed to 0 ≤ R i < L i here.
The upper bound Fading.vanishes works for arbitrary integer shifts. -/
import Numerals
import Shell
import PaperBlocks
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed
noncomputable section
variable {m i j : ℕ} {p R K : ℕ → ℕ}

def run (p : ℕ → ℕ) (i : ℕ) := prior p (i+1)

structure Plan (m : ℕ) (p R K : ℕ → ℕ) : Prop where
  digits : 2 ≤ m
  high : ∀ i, 3 ≤ p i
  low : ∀ i, p i ≤ 4^(i+2)
  pair : ∀ i j, i≠j → (p i).Coprime (p j)
  small : ∀ i, R i < run p i
  own : ∀ i, R i % p i = 0
  prev : ∀ i j, i<j → R j % p i = 1
  wide : Wide m K

theorem possible (a : 2≤m) : ∃ p R K, Plan m p R K := by
  obtain ⟨K,k⟩ := exists_wide a
  refine ⟨Selector.slow,PaperA.offset,K,a,Selector.odd,?_,?_,?_,?_,?_,k⟩
  · intro i
    exact (Selector.slow_bound i).trans (Nat.pow_le_pow_left (by decide) _)
  · intro i j d
    exact (Nat.coprime_primes (Selector.slow_prime _) (Selector.slow_prime _)).mpr
      (Selector.increasing.injective.ne d)
  · intro i
    change PaperA.offset i < PaperA.prev (i+1)
    rw [PaperA.prev_step]
    exact PaperA.offset_lt i
  · intro i
    have u : PaperA.offset i ≡ 0 [MOD Selector.slow i] :=
      (Nat.chineseRemainder (PaperA.coprime i) 0 1).property.1
    exact Eq.trans u (Nat.zero_mod _)
  · intro i j d
    have v : Selector.slow i ∣ PaperA.prev j :=
      Finset.dvd_prod_of_mem Selector.slow (Finset.mem_range.mpr d)
    have u : PaperA.offset j ≡ 1 [MOD PaperA.prev j] :=
      (Nat.chineseRemainder (PaperA.coprime j) 0 1).property.2
    exact Eq.trans (u.of_dvd v) (Nat.mod_eq_of_lt (Selector.slow_prime i).one_lt)

theorem Plan.shifts (t : Plan m p R K) : Shifts p (fun i => (R i:ℤ)) := by
  refine ⟨fun i => le_trans (by decide) (t.high i),t.pair,?_,?_⟩
  · intro i
    exact_mod_cast Nat.dvd_of_mod_eq_zero (t.own i)
  · intro i j d
    have u : R j ≡ 1 [MOD p i] := (t.prev i j d).trans
      (Nat.mod_eq_of_lt (by have := t.high i;omega)).symm
    exact (Nat.modEq_iff_dvd.mp u.symm)

theorem Plan.run_pos (t : Plan m p R K) (i : ℕ) : 0 < run p i :=
  (Nat.zero_le _).trans_lt (t.small i)

theorem Plan.run_mono (t : Plan m p R K) : Monotone (run p) :=
  fun _ _ h => scale_mono t.shifts (Nat.succ_le_succ h)

theorem Plan.bound (t : Plan m p R K) (i : ℕ) : run p i ≤ 4^((i+2)^2) := by
  calc
    _ ≤ ∏ _j ∈ Finset.range (i+1), 4^(i+2) := by
      unfold run prior
      apply Finset.prod_le_prod'
      intro j h
      exact (t.low j).trans (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp h)) _))
    _ = (4^(i+2))^(i+1) := by simp
    _ ≤ _ := by
      rw [←pow_mul,pow_two]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem inc_dim : StrictMono dim := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h : 0<(i+10)^4 := by positivity
  have g : (i+10)^4<(i+1+10)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
  unfold dim
  omega

theorem Plan.base (t : Plan m p R K) : 4 ≤ radix m := by
  unfold radix
  have := t.digits
  omega

#print axioms possible
#print axioms Plan.shifts
#print axioms Plan.run_pos
#print axioms Plan.run_mono
#print axioms Plan.bound
#print axioms inc_dim
#print axioms Plan.base
end
end TP01.Sphere
