/- For every sequence satisfying the public numerical size bounds,
uniform re-use is equivalent to density zero of the large entries
at *each* fixed positive exponential rate. -/
import Roots
set_option autoImplicit false
open Filter
namespace TP01.Selector
open Quadratic
noncomputable section
open scoped Classical
variable {a : ℕ} {p : ℕ → ℕ}

def mass (p : ℕ → ℕ) (n : ℕ) := ∏ j ∈ Finset.range n, p j

theorem add_entry (p : ℕ → ℕ) (n : ℕ) : mass p (n+1) = mass p n * p n :=
  Finset.prod_range_succ _ _

theorem mass_eq (p : ℕ → ℕ) (n : ℕ) : mass p (n+1) = lengthN p n := by
  rw [add_entry,mul_comm]
  rfl

theorem min_cost (v : Limits p) (k n : ℕ) :
    2^(hits (heavy p k) n ^2) ≤ mass p n ^ (k*2) := by
  induction n with
  | zero => simp [first,mass]
  | succ n ih =>
    rw [tick,add_entry,mul_pow]
    by_cases t : heavy p k n
    · rw [if_pos t]
      have b : (hits (heavy p k) n+1)^2 ≤ hits (heavy p k) n^2+(n+2)*2 := by
        nlinarith only [no_overrun (heavy p k) n]
      refine (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) b).trans ?_
      rw [pow_add,pow_mul 2,pow_mul (p n)]
      exact Nat.mul_le_mul ih (Nat.pow_le_pow_left (le_of_lt t) _)
    · rw [if_neg t,add_zero]
      exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos ((show 0<2 by decide).trans (v.gt n))))

theorem max_cost (v : Limits p) (k n : ℕ) :
    mass p n ^ k ≤ 2^(n*(n+1)+k*hits (heavy p k) n*(n+1)) := by
  induction n with
  | zero => simp [mass,first]
  | succ n ih =>
    rw [add_entry,mul_pow,tick]
    by_cases t : heavy p k n
    · rw [if_pos t]
      refine (Nat.mul_le_mul ih (Nat.pow_le_pow_left (v.bound n) k)).trans ?_
      rw [←pow_mul,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [Nat.zero_le (k*hits (heavy p k) n),Nat.zero_le n]
    · rw [if_neg t,add_zero]
      refine (Nat.mul_le_mul ih (le_of_not_gt t)).trans ?_
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [Nat.zero_le (k*hits (heavy p k) n),Nat.zero_le n]

theorem frequencies (h : 2≤a) (v : Limits p) (b : powers a p) (k : ℕ) :
    rare (heavy p k) := by
  intro q
  let t := 4*a*q^2
  obtain ⟨j,u⟩ := eventually_atTop.mp (b (k*2*t))
  filter_upwards [eventually_ge_atTop (j+2*a+1)] with n l
  obtain _|n := n
  · omega
  have r := Nat.pow_le_pow_left (min_cost v k (n+1)) t
  rw [mass_eq,←pow_mul,←pow_mul] at r
  have y : hits (heavy p k) (n+1)^2*t ≤ expN a n := by
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (r.trans (u _ (by omega)))
  have d : n+2*a ≤ 2*(n+1) := by omega
  have z := y.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left d 2))
  have s : 4*a*(q*hits (heavy p k) (n+1))^2 ≤ 4*a*(n+1)^2 := by
    unfold t at z
    linarith only [z]
  have o : 0<4*a := by omega
  have x := Nat.le_of_mul_le_mul_left s o
  nlinarith only [x]

theorem inverse (h : 2≤a) (v : Limits p) (b : ∀ k, rare (heavy p k)) : powers a p := by
  intro k
  obtain ⟨N,t⟩ := eventually_atTop.mp (b k k)
  filter_upwards [eventually_ge_atTop N] with n l
  rw [←mass_eq,radius]
  refine (max_cost v k (n+1)).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  have r := Nat.mul_le_mul_right (n+1+1) (t (n+1) (by omega))
  have e : n+2 ≤ n+2*a := by omega
  have g := Nat.mul_le_mul h (Nat.pow_le_pow_left e 2)
  unfold expN
  nlinarith only [r,g,Nat.zero_le n]

theorem by_frequency (h : 2≤a) (v : Limits p) : cheap a p ↔ ∀ k, rare (heavy p k) :=
  (integral v).trans ⟨frequencies h v,inverse h v⟩

#print axioms add_entry
#print axioms mass_eq
#print axioms min_cost
#print axioms max_cost
#print axioms frequencies
#print axioms inverse
#print axioms by_frequency
end
end TP01.Selector
