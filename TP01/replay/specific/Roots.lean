/- Change between real and integer formulations of subpower growth.
Use direct proportions of indices, so no partial-density convention
in a third-party library is needed. -/
import Price
import Subpower
set_option autoImplicit false
open Filter
namespace TP01.Selector
open Quadratic
noncomputable section
open scoped Classical
variable {a : ℕ} {p : ℕ → ℕ}

def powers (a : ℕ) (p : ℕ → ℕ) :=
  ∀ k : ℕ, ∀ᶠ n in atTop, lengthN p n ^ k ≤ radius a n

theorem integral (v : Limits p) : cheap a p ↔ powers a p := by
  constructor
  · intro b k
    by_cases h : k=0
    · subst k
      exact Eventually.of_forall fun n => by rw [pow_zero]; exact rad_pos _ _
    have hk : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero h
    filter_upwards [b (1/k) (by positivity)] with n t
    have s := pow_le_pow_left₀ (Nat.cast_nonneg _) t k
    have y : (0:ℝ)≤radius a n := Nat.cast_nonneg _
    rw [←Real.rpow_mul_natCast y,one_div,inv_mul_cancel₀ hk.ne',Real.rpow_one] at s
    exact_mod_cast s
  · intro b d t
    obtain ⟨k,u⟩ := exists_nat_gt (1/d)
    filter_upwards [b k] with n l
    have y : 1 ≤ (k:ℝ)*d := ((div_lt_iff₀ t).mp u).le
    have r : (lengthN p n:ℝ)^k ≤ (radius a n:ℝ) := by exact_mod_cast l
    have z : (1:ℝ) ≤ (lengthN p n:ℝ) := by exact_mod_cast v.mod_pos n
    have w := Real.rpow_le_rpow (by positivity) r t.le
    rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _)] at w
    exact (Real.rpow_one _).symm.trans_le ((Real.rpow_le_rpow_of_exponent_le z y).trans w)

abbrev Bits := ℕ → Prop
def hits (b : Bits) (n : ℕ) := Nat.count b n
def rare (b : Bits) := ∀ k : ℕ, ∀ᶠ n in atTop, k*hits b n ≤ n
def heavy (p : ℕ → ℕ) (k i : ℕ) := 2^(i+2) < p i^k

theorem first (b : Bits) : hits b 0 = 0 := rfl
theorem tick (b : Bits) (n : ℕ) : hits b (n+1) = hits b n + if b n then 1 else 0 :=
  Nat.count_succ _ _

theorem no_overrun (b : Bits) (n : ℕ) : hits b n ≤ n := by
  induction n with
  | zero => rw [first]
  | succ n ih => rw [tick];split <;> omega

theorem follow {b c : Bits} {m n : ℕ} (h : ∀ i ≥ m, b i → c i) :
    hits b n ≤ hits c n + m := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rcases lt_or_ge n m with e|e
    · exact (no_overrun b _).trans (by omega)
    · rw [tick,tick]
      by_cases a : b n
      · rw [if_pos a,if_pos (h _ e a)];omega
      · rw [if_neg a];split <;> omega

theorem inherit_rare {b c : Bits} (s : ∀ᶠ n in atTop,b n → c n) (u : rare c) : rare b := by
  obtain ⟨m,h⟩ := eventually_atTop.mp s
  intro k
  filter_upwards [u (2*k),eventually_ge_atTop (2*k*m)] with n t l
  have g := Nat.mul_le_mul_left k (follow h (n:=n))
  rw [mul_add] at g
  rw [mul_assoc] at t l
  omega

#print axioms integral
#print axioms first
#print axioms tick
#print axioms no_overrun
#print axioms follow
#print axioms inherit_rare
end
end TP01.Selector
