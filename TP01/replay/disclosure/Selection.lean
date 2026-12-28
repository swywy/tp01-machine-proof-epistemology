/-
A record keeper knows the hidden state. Each publicly selected message must
contain true entries. We limit how many states its entries alone can leave
open if reliance on the selection policy is later withdrawn.
-/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace TP01.Disclose
open Finset
open scoped Classical
noncomputable section
variable {W M : Type} [Fintype W] [Fintype M]
variable (R : W → M → Prop)

def deg (m : M) := Fintype.card {x // R x m}
def localCost (x : W) (m : M) : ℚ :=
  if R x m then (deg R m : ℚ)⁻¹ else 0

def transitiveLeft := ∀ x y, ∃ f : W ≃ W, ∃ g : M ≃ M,
  f x = y ∧ ∀ z m, R z m ↔ R (f z) (g m)

omit [Fintype M] in
theorem deg_eq {f : W ≃ W} {g : M ≃ M}
    (pres : ∀ z m, R z m ↔ R (f z) (g m)) (m : M) :
    deg R m = deg R (g m) :=
  Fintype.card_congr (f.subtypeEquiv (fun z => pres z m))

omit [Fintype M] in
theorem nonneg (x : W) (m : M) : 0 ≤ localCost R x m := by
  unfold localCost
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

omit [Fintype M] in
theorem column (provided : ∀ m, ∃ x, R x m) (m : M) :
    ∑ x, localCost R x m = 1 := by
  have pos : 0 < (deg R m : ℚ) := by
    obtain ⟨x,hx⟩ := provided m
    unfold deg
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨x,hx⟩
  unfold localCost
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  exact mul_inv_cancel₀ pos.ne'

theorem sameRow (mov : transitiveLeft R) (x y : W) :
    ∑ m, localCost R x m = ∑ m, localCost R y m := by
  obtain ⟨f,g,rfl,h⟩ := mov x y
  apply Fintype.sum_equiv g
  intro m
  unfold localCost
  simp only [h x m, deg_eq R h m]

theorem rowBound (mov : transitiveLeft R) (provided : ∀ m, ∃ x, R x m)
    (space : Fintype.card W ≤ Fintype.card M) (x : W) :
    (1 : ℚ) ≤ ∑ m, localCost R x m := by
  letI : Nonempty W := ⟨x⟩
  have positive : 0 < (Fintype.card W : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ positive
  calc
    _ = (Fintype.card W : ℚ) := mul_one _
    _ ≤ (Fintype.card M : ℚ) := Nat.cast_le.mpr space
    _ = ∑ m, ∑ z, localCost R z m := by simp [column R provided]
    _ = ∑ z, ∑ m, localCost R z m := sum_comm
    _ = ∑ _z : W, ∑ m, localCost R x m :=
      sum_congr rfl fun z _ => sameRow R mov z x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

def adjacent (x : W) := univ.filter fun m => R x m

theorem rowsFit (s : Finset W) (provided : ∀ m, ∃ x, R x m) :
    (∑ z ∈ s, ∑ m, localCost R z m) ≤ ((s.biUnion (adjacent R)).card : ℚ) := by
  let t := s.biUnion (adjacent R)
  have restrict (z : W) (hz : z ∈ s) :
      ∑ m, localCost R z m = ∑ m ∈ t, localCost R z m := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro m _ hm
    have h : ¬ R z m := fun a => hm
      (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
    simp [localCost,h]
  calc
    _ = ∑ z ∈ s, ∑ m ∈ t, localCost R z m := sum_congr rfl restrict
    _ = ∑ m ∈ t, ∑ z ∈ s, localCost R z m := sum_comm
    _ ≤ ∑ m ∈ t, ∑ z, localCost R z m := sum_le_sum fun m _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => nonneg R z m)
    _ = _ := by simp [column R provided,t]

theorem code_iff (mov : transitiveLeft R) (provided : ∀ m, ∃ x, R x m) :
    (∃ f : W → M, Function.Injective f ∧ ∀ x, R x (f x)) ↔
    Fintype.card W ≤ Fintype.card M := by
  constructor
  · rintro ⟨f,h,_⟩
    exact Fintype.card_le_of_injective f h
  intro space
  have hall : ∀ s : Finset W, s.card ≤ (s.biUnion (adjacent R)).card := by
    intro s
    apply (Nat.cast_le (α := ℚ)).mp
    calc
      _ = ∑ _z ∈ s, (1 : ℚ) := by simp
      _ ≤ ∑ z ∈ s, ∑ m, localCost R z m :=
        sum_le_sum fun z _ => rowBound R mov provided space z
      _ ≤ _ := rowsFit R s provided
  obtain ⟨f,hf,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  exact ⟨f,hf,fun x => (mem_filter.mp (ok x)).2⟩

#print axioms deg_eq
#print axioms nonneg
#print axioms column
#print axioms sameRow
#print axioms rowBound
#print axioms rowsFit
#print axioms code_iff
end
end TP01.Disclose
