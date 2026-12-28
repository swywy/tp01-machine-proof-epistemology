/-
For separate handling of N and G no agreement on an object is needed.
A requirement to name the very same basis is different. Menus are
assigned by the two offices, not by the cited upstream proof authors.
-/
import Joint
import Classification
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open scoped Pointwise
namespace TP01.Shared
open Witness Joint
abbrev Menu := Option Bool

noncomputable def basis : Bool → Set ℕ
  | false => Padded
  | true => Exact.CounterexampleA

theorem facts (b : Bool) :
    basis b + basis b = Set.univ ∧ N (basis b) ∧ G (basis b) ∧ (L (basis b) ↔ b = true) := by
  obtain ⟨b0,bn,bl,bg⟩ := roleB
  obtain ⟨x0,xn,xl,xg⟩ := roleX
  cases b <;> simp [basis,b0,bn,bl,bg,x0,xn,xl,xg]

theorem different : basis false ≠ basis true := by
  intro h
  have e := (facts true).2.2.2.mpr rfl
  rw [← h] at e
  exact Bool.false_ne_true ((facts false).2.2.2.mp e)

def allows (d : Menu) (b : Bool) := d = none ∨ d = some b
def demand (d : Menu) := d == some true
def pick (x y : Menu) := demand x || demand y
def available (d : Menu) (A : Set ℕ) := ∃ b, allows d b ∧ A = basis b
def sound (A : Set ℕ) := A + A = Set.univ ∧ N A ∧ G A
def compatible (x y : Menu) := ∃ b, allows x b ∧ allows y b
abbrev Case := {p : Menu × Menu // compatible p.1 p.2}
def left (c : Case) := c.val.1
def right (c : Case) := c.val.2
def ok (c : Case) (A : Set ℕ) := available (left c) A ∧ available (right c) A ∧ sound A

theorem local_use : ∃ f : Menu → Set ℕ, ∀ d, available d (f d) ∧ sound (f d) := by
  refine ⟨fun d => basis (demand d),fun d => ⟨⟨demand d,?_,rfl⟩,?_⟩⟩
  · cases d with
    | none => exact Or.inl rfl
    | some b => cases b <;> exact Or.inr rfl
  · exact ⟨(facts _).1,(facts _).2.1,(facts _).2.2.1⟩

theorem choose_ok (c : Case) : ok c (basis (pick (left c) (right c))) := by
  have u : ∀ x y : Menu, compatible x y → allows x (pick x y) ∧ allows y (pick x y) := by
    rintro x y ⟨b,p|p,q|q⟩ <;> subst x <;> subst y <;> cases b <;> simp [allows,pick,demand]
  obtain ⟨s,t⟩ := u _ _ c.property
  exact ⟨⟨_,s,rfl⟩,⟨_,t,rfl⟩,(facts _).1,(facts _).2.1,(facts _).2.2.1⟩

theorem pooled : ∀ c, ∃ A, ok c A := fun c => ⟨_,choose_ok c⟩

theorem outputs : ∀ c A, ok c A → ∀ D, ok c D →
    (A = D ↔ (L A ↔ L D)) := by
  rintro c _ ⟨⟨b,_,rfl⟩,_⟩ _ ⟨⟨d,_,rfl⟩,_⟩
  constructor
  · exact fun h => Iff.of_eq (congrArg L h)
  · rw [(facts b).2.2.2,(facts d).2.2.2]
    cases b <;> cases d <;> simp

def onlyL (b : Bool) : Case := ⟨(some b,none),b,Or.inr rfl,Or.inl rfl⟩
def onlyR (b : Bool) : Case := ⟨(none,some b),b,Or.inl rfl,Or.inr rfl⟩

theorem forced {b : Bool} {A : Set ℕ} (h : available (some b) A) : A = basis b := by
  rcases h with ⟨j,hj|hj,e⟩
  · contradiction
  · cases hj
    exact e

theorem no_left_rule : ¬ ∃ f : Menu → Set ℕ, ∀ c, ok c (f (left c)) := by
  rintro ⟨f,h⟩
  exact different ((forced (h (onlyR false)).2.1).symm.trans (forced (h (onlyR true)).2.1))

theorem no_right_rule : ¬ ∃ f : Menu → Set ℕ, ∀ c, ok c (f (right c)) := by
  rintro ⟨f,h⟩
  exact different ((forced (h (onlyL false)).1).symm.trans (forced (h (onlyL true)).1))

theorem silent : ¬ agree left right ok := by
  rintro ⟨f,g,h⟩
  exact no_left_rule ⟨f,fun c => (h c).2⟩

theorem no_left_msg {M : Type} (m : Menu → M) :
    ¬ agree (paired left (fun c => m (left c))) (paired right (fun c => m (left c))) ok := by
  rintro ⟨f,g,h⟩
  exact no_left_rule ⟨fun x => f (x,m x),fun c => (h c).2⟩

theorem no_right_msg {M : Type} (m : Menu → M) :
    ¬ agree (paired left (fun c => m (right c))) (paired right (fun c => m (right c))) ok := by
  rintro ⟨f,g,h⟩
  apply no_right_rule
  refine ⟨fun y => g (y,m y),fun c => ?_⟩
  have k := (h c).2
  rw [(h c).1] at k
  exact k

theorem editor : ∃ m : Case → Bool, agree (paired left m) (paired right m) ok := by
  exact ⟨fun c => pick (left c) (right c),fun t => basis t.2,fun t => basis t.2,
          fun c => ⟨rfl,choose_ok c⟩⟩

theorem exchange :
    agree (paired left (fun c => demand (right c))) (paired right (fun c => demand (left c))) ok := by
  exact ⟨fun t => basis (demand t.1 || t.2),fun t => basis (t.2 || demand t.1),
          fun c => ⟨rfl,choose_ok c⟩⟩

#print axioms facts
#print axioms different
#print axioms local_use
#print axioms choose_ok
#print axioms pooled
#print axioms outputs
#print axioms forced
#print axioms no_left_rule
#print axioms no_right_rule
#print axioms silent
#print axioms no_left_msg
#print axioms no_right_msg
#print axioms editor
#print axioms exchange
end TP01.Shared
