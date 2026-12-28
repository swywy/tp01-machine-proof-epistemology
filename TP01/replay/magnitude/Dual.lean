/- On the SAME domain the value of a datum is task-relative.
In particular, neither oracle is a general substitute for the other.
The target-positive-liminf column concerns the literal real-valued
predicate, distinct from an eventual positive lower bound. -/
import Unchanged
import Reverse
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def contrast (X : Set ℕ) :=
  ladder X ∧ preserved X ∧
  Height (more table 0) 0 (task (U:=X)) ∧
  (∀ b, exact_cost (test b) (second (U:=X)) 3) ∧
  exact_cost (more table 0) (second (U:=X)) 3 ∧
  Height (more number 0) 0 (second (U:=X))

theorem contrast_of {U V : Set ℕ} (a : P U) (v : allExponents U) (s : U ⊆ V) :
    contrast V := by
  obtain ⟨e,h⟩ := no_help a v s
  refine ⟨exact_heights a v s,no_help_reverse a v s,table_decides,h,e,?_⟩
  rw [Height]
  intro A
  refine ⟨∅,fun B u _ => ?_⟩
  have t : value A.1=value B.1 := congrArg Prod.fst u
  change 0<value A.1 ↔ 0<value B.1
  rw [t]

theorem global_contrast {U : Set ℕ} (a : P U) (v : allExponents U) :
    contrast Set.univ ∧ contrast U ∧ reduction U :=
  ⟨contrast_of a v (subset_univ U),contrast_of a v Subset.rfl,constant_table a v⟩

#print axioms contrast_of
#print axioms global_contrast
end
end TP01.Size
