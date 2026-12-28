/- Countably many binary streams, one per row. An output is uniform
exactly when each row has only finitely many active entries. -/
import Events
import Limits
set_option autoImplicit false
open Nat Filter Set
namespace TP01.Inquiry
open Thin Cubic Range
noncomputable section

def row (t : ℕ) : ℕ := (unpair t).1
def col (t : ℕ) : ℕ := (unpair t).2

theorem index_eq (t : ℕ) : pair (row t) (col t) = t := pair_unpair _
theorem row_pair (i j : ℕ) : row (pair i j) = i := by simp only [row,unpair_pair]
theorem col_pair (i j : ℕ) : col (pair i j) = j := by simp only [col,unpair_pair]

theorem first_bound {i j t : ℕ} (u : row t=i) (v : pair i j ≤ t) : j ≤ col t := by
  by_contra h
  have b := pair_lt_pair_right i (lt_of_not_ge h)
  rw [←u,index_eq] at b
  exact b.not_ge (u.symm ▸ v)

theorem from_row {x : ℕ → Prop} {i : ℕ} (h : ∀ᶠ j in atTop, ¬x (pair i j)) :
    ∀ᶠ t in atTop, row t=i → ¬x t := by
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (pair i N)] with t v u
  have b := g _ (first_bound u v)
  rw [←u,index_eq] at b
  exact b

theorem to_row {x : ℕ → Prop} {i : ℕ} (h : ∀ᶠ t in atTop, row t=i → ¬x t) :
    ∀ᶠ j in atTop, ¬x (pair i j) := by
  obtain ⟨N,g⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with j b
  have v : j ≤ pair i j := by simpa only [unpair_pair] using unpair_right_le (pair i j)
  exact g _ (b.trans v) (row_pair _ _)

theorem many {H : ℕ → ℕ → Prop} (n : ℕ) (g : ∀ i<n, ∀ᶠ t in atTop, H i t) :
    ∀ᶠ t in atTop, ∀ i<n, H i t := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    filter_upwards [ih fun i h => g i (Nat.lt_succ_of_lt h),g n (Nat.lt_succ_self n)]
        with t a b i c
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ c) with e|rfl
    · exact a i e
    · exact b

theorem Plan.rows {U : Set ℕ} (p : Plan U row) (x : ℕ → Prop) :
    allExponents (p.out x) ↔ ∀ i, ∀ᶠ j in atTop, ¬x (pair i j) := by
  rw [p.exact_events x]
  constructor
  · intro h i
    apply to_row
    filter_upwards [h i] with t u e v
    exact (u v).ne e.symm
  · intro h k
    have y := many (H:=fun i t => row t=i → ¬x t) (k+1) (fun i _ => from_row (h i))
    filter_upwards [y] with t u v
    exact lt_of_not_ge fun g => u _ (Nat.lt_succ_of_le g) rfl v

#print axioms index_eq
#print axioms row_pair
#print axioms col_pair
#print axioms first_bound
#print axioms from_row
#print axioms to_row
#print axioms many
#print axioms Plan.rows
end
end TP01.Inquiry
