/-
TP01. In Lean, the truth of this existential claim can be transported
without the reader being able to tell which of two explicit bases was used.
-/
import Roles
import Erasure
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Witness
open Erasure

def Required (A : Set ℕ) := A+A=univ ∧ G A
def zRecord : Subtype Required := ⟨Z,roleZ.1,roleZ.2.2.2.mpr trivial⟩
def xRecord : Subtype Required :=
  ⟨Exact.CounterexampleA,roleX.1,roleX.2.2.2.mpr trivial⟩

theorem hZ : ∃ A, Required A := ⟨Z,zRecord.property⟩
theorem hX : ∃ A, Required A := ⟨Exact.CounterexampleA,xRecord.property⟩

theorem checked_equality : hZ=hX := rfl

theorem any_readout {V : Type} (f : (∃ A, Required A) → V) :
    f hZ=f hX := rfl

theorem records_differ : (¬ N zRecord.val) ∧ N xRecord.val :=
  ⟨roleZ.2.1.mp,roleX.2.1.mpr trivial⟩

theorem unequal_sets : zRecord.val ≠ xRecord.val := by
  intro e
  exact records_differ.1 (e.symm ▸ records_differ.2)

theorem no_recovery :
    ¬∃ f : (∃ A, Required A) → Set ℕ,
      ∀ x : Subtype Required, f (erase x) = x.val := by
  intro h
  exact unequal_sets (recover_iff.mp h _ _ zRecord.property xRecord.property)

theorem no_N :
    ¬∃ f : (∃ A, Required A) → Prop,
      ∀ x : Subtype Required, f (erase x) ↔ N x.val := by
  rintro ⟨f,h⟩
  exact records_differ.1 ((h zRecord).mp ((h xRecord).mpr records_differ.2))

theorem keeping_data :
    (∃ f : Subtype Required → Set ℕ, ∀ x, f x=x.val) ∧
    (∃ f : Subtype Required → Prop, ∀ x, f x ↔ N x.val) :=
  ⟨projection,⟨fun x => N x.val,fun _ => Iff.rfl⟩⟩

#print hZ
#print hX
#print axioms hZ
#print axioms hX
#check checked_equality
#print axioms checked_equality
#print axioms any_readout
#print axioms records_differ
#print axioms unequal_sets
#print axioms no_recovery
#check no_N
#print axioms no_N
#print axioms keeping_data
end TP01.Witness
