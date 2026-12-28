/-
TP01. The distinction between "get some valid choice" and "recover
the recorded choice" at an ordinary Lean function interface.
This concerns values of propositions, not reflective access to syntax.
-/
import Std
set_option autoImplicit false
namespace TP01.Erasure
universe u v
variable {A : Type u} {P : A → Prop} {B : Type v}

def erase (x : Subtype P) : ∃ a, P a := ⟨x.val,x.property⟩

theorem same (x y : Subtype P) : erase x = erase y := rfl

theorem same_output (f : (∃ a, P a) → B) (x y : Subtype P) :
    f (erase x) = f (erase y) := rfl

noncomputable def some_valid (h : ∃ a, P a) : Subtype P :=
  ⟨Classical.choose h,Classical.choose_spec h⟩

theorem choice_ok (h : ∃ a, P a) : P (some_valid h).val := (some_valid h).property

theorem accessible_iff (q : Subtype P → B) :
    (∃ f : (∃ a, P a) → B, ∀ x : Subtype P, f (erase x)=q x) ↔
    ∀ x y : Subtype P, q x=q y := by
  constructor
  · rintro ⟨f,h⟩ x y
    exact (h x).symm.trans ((same_output f x y).trans (h y))
  · intro h
    exact ⟨fun g => q (some_valid g),fun x => h _ x⟩

theorem recover_iff :
    (∃ f : (∃ a, P a) → A, ∀ x : Subtype P, f (erase x)=x.val) ↔
    ∀ a b, P a → P b → a=b := by
  rw [accessible_iff (fun x : Subtype P => x.val)]
  exact ⟨fun h a b p q => h ⟨a,p⟩ ⟨b,q⟩,fun h x y => h x.val y.val x.property y.property⟩

theorem usable_iff (r : Subtype P → B → Prop) :
    (∃ f : (∃ a, P a) → B, ∀ x : Subtype P, r x (f (erase x))) ↔
    ((∃ a, P a) → ∃ b, ∀ x : Subtype P, r x b) := by
  constructor
  · rintro ⟨f,h⟩ g
    exact ⟨f g,fun x => h x⟩
  · intro h
    exact ⟨fun g => (h g).choose,fun x => (h (erase x)).choose_spec x⟩

/-- Keeping the object in Type always permits its ordinary projection. -/
theorem projection :
    ∃ f : Subtype P → A, ∀ x : Subtype P, f x=x.val := ⟨Subtype.val,fun _ => rfl⟩

#print axioms same
#print axioms same_output
#print axioms choice_ok
#print axioms accessible_iff
#print axioms recover_iff
#print axioms usable_iff
#print axioms projection
end TP01.Erasure
