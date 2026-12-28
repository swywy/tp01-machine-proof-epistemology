/- A lower bound on positive entries follows from the congruences
alone, even if a negative representative is used in every block. -/
import Printed
import Mathlib.RingTheory.Coprime.Lemmas
set_option autoImplicit false
open Set Filter
namespace TP01.Printed
open Thin
noncomputable section
variable {p D : ℕ → ℕ} {R : ℕ → ℤ} {m x i j k : ℕ}

def prior (p : ℕ → ℕ) (k : ℕ) := ∏ j ∈ Finset.range k, p j

structure Shifts (p : ℕ → ℕ) (R : ℕ → ℤ) : Prop where
  step : ∀ k, 2 ≤ p k
  pair : ∀ i j, i≠j → (p i).Coprime (p j)
  zero : ∀ k, (p k:ℤ) ∣ R k
  one : ∀ i k, i < k → (p i:ℤ) ∣ R k - 1

def family (m : ℕ) (p D : ℕ → ℕ) (R : ℕ → ℤ) (k : ℕ) :=
  slice m (D k) (prior p (k+1)) (R k)

theorem step_eq (p : ℕ → ℕ) (i : ℕ) : prior p (i+1) = prior p i * p i :=
  Finset.prod_range_succ _ _

theorem grows (h : Shifts p R) (i : ℕ) : 2 * prior p i ≤ prior p (i+1) := by
  rw [step_eq,mul_comm]
  exact Nat.mul_le_mul_left _ (h.step i)

theorem scale_mono (h : Shifts p R) : Monotone (prior p) := by
  apply monotone_nat_of_le_succ
  intro i
  have u := grows h i
  omega

theorem gain (h : Shifts p R) (i j : ℕ) : (j+1)*prior p i ≤ prior p (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have g := grows h (i+j)
    have w := scale_mono h (Nat.le_add_right i j)
    rw [Nat.succ_mul,←Nat.add_assoc i j]
    omega

theorem prior_dvd (i : ℕ) (v : i ≤ k) : (p i:ℤ) ∣ (prior p (k+1):ℤ) := by
  exact_mod_cast (Finset.dvd_prod_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le v)))

theorem from_crt (h : Shifts p R) (u : x ∈ family m p D R k) (a : 1 ≤ x) :
    prior p k < x := by
  obtain ⟨v,e⟩ := u
  have l : (p k:ℤ) ∣ (x:ℤ) := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (prior_dvd k le_rfl) _) (h.zero k)
  have t : p k ≤ x := Nat.le_of_dvd a (by exact_mod_cast l)
  have z : 0 < (x:ℤ)-1 := by have := h.step k; omega
  have g : (prior p k:ℤ) ∣ (x:ℤ)-1 := by
    rw [prior,Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · exact fun i _ j _ ne => (h.pair i j ne).isCoprime
    · intro i e'
      have b := Finset.mem_range.mp e'
      rw [e,add_sub_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (prior_dvd i b.le) _) (h.one i k b)
  have r := Int.le_of_dvd z g
  omega

#print axioms grows
#print axioms scale_mono
#print axioms gain
#print axioms prior_dvd
#print axioms from_crt
end
end TP01.Printed
