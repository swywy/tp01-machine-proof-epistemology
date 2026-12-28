/- Section B.4 #12(i), Tsoukalas et al. v2 pp. 31-32.
Zero-based i and y, with the first odd prime equal to 3. -/
import TernaryMap
import Ordinals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
namespace TP01.PaperA
open Selector (slow odd slow_prime slow_bound increasing)
noncomputable section

def prev (i : ℕ) := ∏ j ∈ Finset.range i, slow j
def mult (i : ℕ) := slow i * prev i
theorem coprime (i : ℕ) : Nat.Coprime (slow i) (prev i) := by
  apply Nat.Coprime.prod_right
  intro j h
  exact (Nat.coprime_primes (slow_prime _) (slow_prime _)).mpr
    (increasing (Finset.mem_range.mp h)).ne'

def offset (i : ℕ) := (Nat.chineseRemainder (coprime i) 0 1).val
def power (i : ℕ) := (i+20)^3
def span (i : ℕ) : ℕ := 3^power i
def unit (i : ℕ) := mult i * span i
def start (i : ℕ) := 10*unit i + offset i
def amount (i : ℕ) := Nat.sqrt (start i)
def point (i y : ℕ) := start i + mult i * code y
def strip (i : ℕ) : Set ℕ := point i '' Set.Iio (amount (i+1))
def paper : Set ℕ := ⋃ i, strip i

theorem prev_step (i : ℕ) : prev (i+1) = mult i := by
  rw [prev,Finset.prod_range_succ,mult,mul_comm]
  rfl

theorem prev_pos (i : ℕ) : 0 < prev i :=
  Finset.prod_pos fun j _ => (slow_prime j).pos

theorem mult_pos (i : ℕ) : 0 < mult i :=
  Nat.mul_pos (slow_prime i).pos (prev_pos i)

theorem unit_pos (i : ℕ) : 0 < unit i :=
  Nat.mul_pos (mult_pos i) (by unfold span; positivity)

theorem start_pos (i : ℕ) : 0 < start i :=
  (Nat.mul_pos (by decide) (unit_pos i)).trans_le (Nat.le_add_right _ _)

theorem offset_lt (i : ℕ) : offset i < mult i :=
  Nat.chineseRemainder_lt_mul (coprime i) 0 1 (slow_prime i).ne_zero (prev_pos i).ne'

theorem start_bounds (i : ℕ) : 10*unit i ≤ start i ∧ start i < 11*unit i := by
  have v : mult i ≤ unit i := Nat.le_mul_of_pos_right _ (by unfold span; positivity)
  have e := offset_lt i
  unfold start
  omega

theorem eqmod (i y : ℕ) : point i y ≡ offset i [MOD mult i] := by
  rw [point,start]
  rw [show 10*unit i+offset i+mult i*code y = offset i+mult i*(10*span i+code y) by
    unfold unit; ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem own (i y : ℕ) : point i y % slow i = 0 := by
  have h := (eqmod i y).of_dvd (show slow i ∣ mult i from dvd_mul_right _ _)
  have u : offset i ≡ 0 [MOD slow i] := (Nat.chineseRemainder (coprime i) 0 1).property.1
  exact Eq.trans (h.trans u) (Nat.zero_mod _)

theorem earlier {i j : ℕ} (d : i<j) (y : ℕ) : point j y % slow i = 1 := by
  have v : slow i ∣ prev j := Finset.dvd_prod_of_mem slow (Finset.mem_range.mpr d)
  have h := (eqmod j y).of_dvd (v.trans (show prev j ∣ mult j from dvd_mul_left _ _))
  have u : offset j ≡ 1 [MOD prev j] := (Nat.chineseRemainder (coprime j) 0 1).property.2
  exact Eq.trans (h.trans (u.of_dvd v)) (Nat.mod_eq_of_lt (slow_prime i).one_lt)

theorem point_inc (i : ℕ) : StrictMono (point i) :=
  fun _ _ e => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (inc e) (mult_pos i)) _

#print axioms coprime
#print axioms prev_step
#print axioms prev_pos
#print axioms mult_pos
#print axioms unit_pos
#print axioms start_pos
#print axioms offset_lt
#print axioms start_bounds
#print axioms eqmod
#print axioms own
#print axioms earlier
#print axioms point_inc
end
end TP01.PaperA
