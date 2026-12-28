import Pair741

/-!
# TP01. A loss in a graph of names, without changing project or declaration name
Index false selects the named public example, true selects the changed basis.
Ask about proper inclusion of the two actual sumsets, in the specified order.
-/
open Set
open scoped Pointwise
namespace TP01.Citation
open TP01.Pair741 TP01.Interfaces

def witness : Bool → Set ℕ
  | false => A₀
  | true => X

def sums (i : Bool) : Set ℕ := witness i + witness i
def smaller (i j : Bool) : Prop := sums i ⊆ sums j ∧ ¬ sums j ⊆ sums i

theorem strict : smaller false true := by
  change A₀ + A₀ ⊆ X+X ∧ ¬ X+X ⊆ A₀ + A₀
  rw [X_selfsum]
  exact ⟨Set.subset_univ _, fun h => Original.not_all (Set.Subset.antisymm (Set.subset_univ _) h)⟩

theorem reversed : ¬ smaller true false := fun h => strict.2 h.1

theorem self (i : Bool) : ¬ smaller i i := fun h => h.2 h.1

def verdict (i j : Bool) : Prop := ((!i) && j) = true

theorem comparison (i j : Bool) : verdict i j ↔ smaller i j := by
  cases i <;> cases j
  · exact iff_of_false (by unfold verdict; decide) (self false)
  · exact iff_of_true rfl strict
  · exact iff_of_false (by unfold verdict; decide) reversed
  · exact iff_of_false (by unfold verdict; decide) (self true)

theorem no_readout {I : Type} (id₁ id₂ : I) (same : id₁ = id₂) :
    ¬ ∃ read : I → Prop, (read id₁ ↔ smaller false true) ∧
        (read id₂ ↔ smaller true false) := by
  rintro ⟨read,h,k⟩
  have y := h.mpr strict
  rw [same] at y
  exact reversed (k.mp y)

#print axioms strict
#print axioms reversed
#print axioms comparison
#print axioms no_readout
end TP01.Citation
