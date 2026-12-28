/-
TP01. These routing conventions are counterfactual thought experiments.
Their two distinct denotations are the checked B+ and X from Joint741.
-/
import Joint741
import Naming
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open scoped Pointwise
namespace TP01.Commands
open Shared Joint Naming Witness

abbrev Duo := {A : Set ℕ // ∃ b, basis b = A}
noncomputable def item (b : Bool) : Duo := ⟨basis b,b,rfl⟩
instance : Nonempty Duo := ⟨item false⟩

theorem onto (a : Duo) : ∃ b, item b = a := by
  obtain ⟨b,h⟩ := a.property
  exact ⟨b,Subtype.ext h⟩

theorem faithful {i j : Bool} : item i = item j ↔ i = j := by
  constructor
  · intro e
    have h : basis i = basis j := congrArg Subtype.val e
    cases i <;> cases j
    · rfl
    · exact False.elim (different h)
    · exact False.elim (different h.symm)
    · rfl
  · exact congrArg item

theorem eligible (a : Duo) : sound a.val := by
  obtain ⟨b,rfl⟩ := onto a
  exact ⟨(facts b).1,(facts b).2.1,(facts b).2.2.1⟩

theorem distinguish (a b : Duo) : a = b ↔ (L a.val ↔ L b.val) := by
  obtain ⟨i,rfl⟩ := onto a
  obtain ⟨j,rfl⟩ := onto b
  change item i = item j ↔ (L (basis i) ↔ L (basis j))
  rw [faithful,(facts i).2.2.2,(facts j).2.2.2]
  cases i <;> cases j <;> simp

/- Two independent visible bits, no repeated observation pair. -/
abbrev Row := Bool × Bool
def idx (s : Row) (b : Bool) := if s.1 && s.2 then !b else b
noncomputable def leftSlot (_ : Row) (i : Bool) := some (item i)
noncomputable def rightSlot (s : Row) (j : Bool) := some (item (idx s j))
def license (_ : Row) (a : Duo) := sound a.val

theorem involution (s i) : idx s (idx s i) = i := by
  rcases s with ⟨u,v⟩
  cases u <;> cases v <;> cases i <;> rfl

theorem full_menu (s : Row) (a : Duo) :
    (∃ i, leftSlot s i = some a) ∧ (∃ j, rightSlot s j = some a) ∧ license s a := by
  obtain ⟨b,rfl⟩ := onto a
  exact ⟨⟨b,rfl⟩,⟨idx s b,by simp only [rightSlot,involution]⟩,eligible _⟩

theorem distinct_slots : unaliased leftSlot ∧ unaliased rightSlot := by
  constructor
  · intro s i j a hi hj
    exact faithful.mp (Option.some.inj (hi.trans hj.symm))
  · intro s i j a hi hj
    have h : idx s i = idx s j := faithful.mp (Option.some.inj (hi.trans hj.symm))
    have eq := congrArg (idx s) h
    rwa [involution,involution] at eq

theorem same_object : agree Prod.fst Prod.snd license :=
  ⟨fun _ => item true,fun _ => item true,fun _ => ⟨rfl,eligible _⟩⟩

theorem no_slots : ¬ fits (names Prod.fst Prod.snd leftSlot rightSlot) license := by
  rintro ⟨t,⟨u,v,w⟩,_⟩
  have test (i j : Bool) : u i = idx (i,j) (v j) :=
    faithful.mp (Option.some.inj ((w (i,j)).1.trans (w (i,j)).2.symm))
  have a : u false = v false := test false false
  have b : u false = v true := test false true
  have c : u true = v false := test true false
  have d : u true = !v true := test true true
  have e : v true = !v true := b.symm.trans (a.trans (c.symm.trans d))
  cases h : v true <;> rw [h] at e <;> contradiction

theorem hint (a : Duo) : names Prod.fst (fun s : Row => (s.2,s.1)) leftSlot rightSlot (fun _ => a) := by
  obtain ⟨b,rfl⟩ := onto a
  exact ⟨fun _ => b,fun r => idx (r.2,r.1) b,fun s => ⟨rfl,by simp only [rightSlot,involution]⟩⟩

/- One hidden bit, uninformative displays. The alias "current" is addressed
as none. A failed lookup would instead have none as its result. -/
def blank (_ : Bool) : Unit := ()
noncomputable def current (s : Bool) (b : Option Bool) := some (item (b.getD s))
noncomputable def direct (_ : Bool) (b : Bool) := some (item b)
def attached (s : Bool) (a : Duo) := a = item s ∧ sound a.val

theorem stable_names : coverage blank blank current current := by
  intro a
  obtain ⟨b,rfl⟩ := onto a
  exact ⟨fun _ => some b,fun _ => some b,fun _ => ⟨rfl,rfl⟩⟩

theorem use_current : fits (names blank blank current current) attached :=
  ⟨item,⟨fun _ => none,fun _ => none,fun _ => ⟨rfl,rfl⟩⟩,fun _ => ⟨rfl,eligible _⟩⟩

theorem cannot_select : ¬ agree blank blank attached := by
  rintro ⟨u,_,h⟩
  have e : item false = item true := (h false).2.1.symm.trans (h true).2.1
  exact Bool.false_ne_true (faithful.mp e)

theorem varying : current false none ≠ current true none :=
  fun h => Bool.false_ne_true (faithful.mp (Option.some.inj h))

theorem one_alias_enough_to_keep :
    ∀ J, agree blank blank J ↔ fits (names blank blank current direct) J := by
  apply (Naming.replacement _ _ _ _).mpr
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := onto a
    exact ⟨fun _ => some b,fun _ => b,fun _ => ⟨rfl,rfl⟩⟩
  · rintro t ⟨_,v,h⟩ i j _
    exact Option.some.inj ((h i).2.symm.trans (h j).2)

#print axioms onto
#print axioms faithful
#print axioms eligible
#print axioms distinguish
#print axioms involution
#print axioms full_menu
#print axioms distinct_slots
#print axioms same_object
#print axioms no_slots
#print axioms hint
#print axioms stable_names
#print axioms use_current
#print axioms cannot_select
#print axioms varying
#print axioms one_alias_enough_to_keep
end TP01.Commands
