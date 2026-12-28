/- Eliminate the dependence on an unspecified prime or an unspecified
solution to the congruences. The large set is determined entirely by
a finite check of residues for each candidate. -/
import BasePR
set_option autoImplicit false
open Set Filter
namespace TP01.Effective
open Thin Cubic
noncomputable section

def available := ∀ i : ℕ, ∃ p : ℕ, Nat.Prime p ∧ 2^(i+1)<p ∧ p≤2^(i+2)

theorem dyadic (r : available) (i : ℕ) :
    Nat.Prime (topPrime i) ∧ 2^(i+1)<topPrime i ∧ topPrime i≤2^(i+2) := by
  obtain ⟨p,g,t,u⟩ := r i
  exact ⟨Nat.findGreatest_spec u g,t.trans_le (Nat.le_findGreatest u g),Nat.findGreatest_le _⟩

theorem primes (r : available) :
    (∀ n, topPrime n > 2) ∧ (∀ n m, n<m → topPrime n≠topPrime m) ∧
    (∀ n, Nat.Prime (topPrime n)) ∧ (∀ n, topPrime n ≤ 2^(n+2)) := by
  refine ⟨fun n => ?_,fun n m h => ?_,fun n => (dyadic r n).1,fun n => (dyadic r n).2.2⟩
  · exact lt_of_le_of_lt (show 2 ≤ 2^(n+1) by
      simpa using (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 1 ≤ n+1 by omega))) (dyadic r n).2.1
  · exact ((dyadic r n).2.2.trans_lt
      ((Nat.pow_le_pow_right (by decide) (show n+2≤m+1 by omega)).trans_lt (dyadic r m).2.1)).ne

theorem positive_source : ∀ x∈source, 0<x := by
  intro x y
  obtain ⟨n,b⟩ := mem_iUnion.mp y
  have g := b.1
  have w := posM n
  omega

theorem from_residues {u : ℕ → ℕ} {F : ℕ → Set ℕ}
    (l : ∀ n, 0<u n) (b : ∀ n, u n ≤ 2^Q n)
    (w : ∀ n, F n ⊆ portion n)
    (q : ∀ n, 4 * (M n:ℝ) / u n - 1 ≤ ((F n).ncard : ℝ)) : allExponents source := by
  apply from_counts l b
  intro n
  have v : F n ⊆ source ∩ Icc 1 (14*M n) := by
    intro x hx
    have t := w n hx
    have r : x∈source := mem_iUnion_of_mem n t
    exact ⟨r,positive_source _ r,t.2.1⟩
  have c := Set.ncard_le_ncard v ((finite_Icc _ _).inter_of_right _)
  exact (q n).trans (Nat.cast_le.mpr c)

#print axioms dyadic
#print axioms primes
#print axioms positive_source
#print axioms from_residues
end
end TP01.Effective
