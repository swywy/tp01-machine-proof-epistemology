/- Fast locations can be chosen arbitrarily, even with a fixed
admissible prefix. The criterion reduces to their exact sparsity. -/
import Supply
set_option autoImplicit false
open Filter
namespace TP01.Selector
open Quadratic Effective
noncomputable section
open scoped Classical
variable {a m : ℕ} {p : ℕ → ℕ} {b : Bits}

theorem small_after (k : ℕ) : ∀ᶠ i in atTop, slow i^k ≤ 2^(i+2) := by
  filter_upwards [eventually_ge_atTop ((17*k)^2)] with i g
  let s := Nat.sqrt (i+2)
  have v : (17*k)^2 ≤ i+2 := by omega
  have hs : 17*k ≤ s := Nat.le_sqrt.mpr (by simpa [pow_two] using v)
  have os : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  refine (Nat.pow_le_pow_left (stretched i) k).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    (1+8*(s+1))*k ≤ 17*s*k := Nat.mul_le_mul_right _ (by omega)
    _ = (17*k)*s := by ring
    _ ≤ s*s := Nat.mul_le_mul_right _ hs
    _ ≤ _ := Nat.sqrt_le _

theorem forced (e : available) (p : ℕ → ℕ) (m : ℕ) (b : Bits) :
    ∀ᶠ i in atTop, b i → heavy (extend p m b) 2 i := by
  filter_upwards [eventually_ge_atTop m] with i h t
  rw [heavy,extend,pick,if_neg (not_lt_of_ge h),if_pos t]
  have r : 2^(i+2) ≤ (2^(i+1))^2 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact r.trans_lt (Nat.pow_lt_pow_left (dyadic e i).2.1 (by decide))

theorem allowed (p : ℕ → ℕ) (m : ℕ) (b : Bits) (k : ℕ) :
    ∀ᶠ i in atTop, heavy (extend p m b) k i → b i := by
  filter_upwards [eventually_ge_atTop m,small_after k] with i h v t
  by_contra w
  rw [heavy,extend,pick,if_neg (not_lt_of_ge h),if_neg w] at t
  exact t.not_ge ((Nat.pow_le_pow_left (supply (history_size p m b i)).2 _).trans v)

theorem rule (e : available) (h : 2≤a) (v : Legal p) (m : ℕ) (b : Bits) :
    cheap a (extend p m b) ↔ rare b := by
  have r := admissible b v e m
  have l : Limits (extend p m b) := ⟨r.1,r.2.2.2⟩
  rw [by_frequency h l]
  exact ⟨fun g => inherit_rare (forced e p m b) (g 2),
    fun g k => inherit_rare (allowed p m b k) g⟩

theorem sparse_zero : rare (fun _ => False) := by
  intro k
  have h (n : ℕ) : hits (fun _ => False) n=0 := by
    induction n with
    | zero => exact first _
    | succ n ih => simp [tick,ih]
  exact Eventually.of_forall fun n => by simp [h n]

theorem dense_one : ¬rare (fun _ => True) := by
  intro g
  obtain ⟨n,y,w⟩ := ((g 2).and (eventually_ge_atTop 1)).exists
  have h (j : ℕ) : hits (fun _ => True) j=j := by
    induction j with
    | zero => exact first _
    | succ j ih => simp [tick,ih]
  rw [h] at y
  omega

#print axioms small_after
#print axioms forced
#print axioms allowed
#print axioms rule
#print axioms sparse_zero
#print axioms dense_one
end
end TP01.Selector
