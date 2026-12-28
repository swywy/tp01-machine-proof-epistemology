/- TP01. Instantiate the review task using three actual, complete bases.
The stipulation that one reviewer can fail is a model, not an allegation.
The user requests one of three positive claims or *all* their truth values.
A letter indexes the claim missing from that row, not the name of the basis. -/
import Crosscheck
import Classification
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open scoped Pointwise
namespace TP01.Review741
open Witness Crosscheck
inductive Query where
  | n | g | p
  deriving DecidableEq, Repr
open Query

def claim (A : Set ℕ) : Query → Prop
  | n => N A
  | g => G A
  | p => ¬L A

noncomputable def basis : Query → Set ℕ
  | n => Z
  | g => Erdos741.SandorA
  | p => TP01.Exact.CounterexampleA

theorem complete (x : Query) : basis x + basis x = Set.univ := by
  cases x
  · exact roleZ.1
  · exact roleS.1
  · exact roleX.1

theorem table (x i : Query) : claim (basis x) i ↔ i ≠ x := by
  obtain ⟨_,zn,zl,zg⟩ := roleZ
  obtain ⟨_,sn,sl,sg⟩ := roleS
  obtain ⟨_,xn,xl,xg⟩ := roleX
  cases x <;> cases i <;> simp [basis,claim,zn,zl,zg,sn,sl,sg,xn,xl,xg]

theorem enough : three Query := by
  intro i j
  cases i <;> cases j <;>
    first | exact ⟨n,by decide,by decide⟩
          | exact ⟨g,by decide,by decide⟩
          | exact ⟨p,by decide,by decide⟩

theorem pairs (x z : Query) : ∃ i, claim (basis x) i ∧ claim (basis z) i := by
  obtain ⟨i,s,t⟩ := enough x z
  exact ⟨i,(table _ _).mpr s,(table _ _).mpr t⟩

theorem collective : ¬ ∃ i, ∀ x, claim (basis x) i := by
  rintro ⟨i,c⟩
  exact (table i i).mp (c i) rfl

variable (Q : Query → Query → Prop)
def consistent (y : Query → Query → Prop) (A : Set ℕ) :=
  ∃ f, ∀ d i, Q d i → d ≠ f → (y d i ↔ claim A i)

theorem fits (y : Query → Query → Prop) (x : Query) :
    consistent Q y (basis x) ↔ live Q y x := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun d i k u => (h d i k u).trans (table _ _)⟩
  · rintro ⟨f,h⟩
    exact ⟨f,fun d i k u => (h d i k u).trans (table _ _).symm⟩

theorem answer_one (h : ∀ i, Q i i) :
    (∀ y, ∃ i, ∀ x, consistent Q y (basis x) → claim (basis x) i) ↔
    ∃ d i, d ≠ i ∧ Q d i := by
  simp only [fits,table]
  exact one_iff h enough

theorem identify (h : ∀ i, Q i i) :
    (∀ y x z, consistent Q y (basis x) → consistent Q y (basis z) →
        ∀ i, claim (basis x) i ↔ claim (basis z) i) ↔ covers Q := by
  rw [← full_iff h]
  simp only [fits,table]
  constructor
  · intro t y x z a b
    apply Classical.byContradiction
    intro m
    exact ((t y x z a b x).mpr m) rfl
  · intro t y x z a b i
    rw [t y x z a b]

theorem all_sources :
    covers Q ↔ ∀ d, ∃ i, d ≠ i ∧ Q d i := by
  have two : ∀ (d i x z : Query), d ≠ i → x ≠ z → d ≠ x → d ≠ z → i=x ∨ i=z := by
    intro d i x z
    cases d <;> cases i <;> cases x <;> cases z <;> decide
  constructor
  · intro c d
    obtain ⟨x,s,_⟩ := enough d d
    obtain ⟨z,r,t⟩ := enough d x
    obtain ⟨u,a,b,w⟩ := c x z t.symm
    have eq : u=d := by
      apply Classical.byContradiction
      intro he
      rcases two u d x z he t.symm a b with m|m
      · exact s m.symm
      · exact r m.symm
    subst u
    rcases w with l|l
    · exact ⟨x,a,l⟩
    exact ⟨z,b,l⟩
  · intro c x z u
    obtain ⟨d,a,b⟩ := enough x z
    obtain ⟨i,e,f⟩ := c d
    rcases two d i x z e u a b with rfl|rfl
    · exact ⟨d,a,b,.inl f⟩
    exact ⟨d,a,b,.inr f⟩
#print axioms complete
#print axioms table
#print axioms enough
#print axioms pairs
#print axioms collective
#print axioms fits
#print axioms answer_one
#print axioms identify
#print axioms all_sources
end TP01.Review741

