/-
A source can err as often as it likes. At most one source in the transcript
is unreliable. Each row is true at every index except its own index.
The unknown is which *one fixed object* the questions concern.
-/
import Std
set_option autoImplicit false
namespace TP01.Crosscheck
variable {W : Type} {Q : W → W → Prop} {y : W → W → Prop}
variable {x z d f g i : W}

def speaks (Q : W → W → Prop) (y : W → W → Prop) (x f : W) :=
  ∀ d i, Q d i → d ≠ f → (y d i ↔ i ≠ x)

def live (Q : W → W → Prop) (y : W → W → Prop) (x : W) :=
  ∃ f, speaks Q y x f

def subsetSafe (Q : W → W → Prop) :=
  ∀ y, ∃ i, ∀ x, live Q y x → i ≠ x

def uniqueSafe (Q : W → W → Prop) :=
  ∀ y x z, live Q y x → live Q y z → x=z

def three (W : Type) :=
  ∀ i j : W, ∃ t, t ≠ i ∧ t ≠ j

theorem diagnostic (h : ∀ i, Q i i) (u : x ≠ z)
    (a : speaks Q y x f) (b : speaks Q y z g) :
    (x=f ∧ z=g) ∨ (x=g ∧ z=f) := by
  have cut : ∀ t, (t=x ∨ t=z) → t=f ∨ t=g := by
    intro t p
    by_cases m : t=f
    · exact Or.inl m
    apply Or.inr
    apply Classical.byContradiction
    intro n
    have s := (a t t (h t) m).symm.trans (b t t (h t) n)
    rcases p with rfl|rfl
    · exact (s.mpr u) rfl
    · exact (s.mp u.symm) rfl
  rcases cut x (.inl rfl) with l|l <;> rcases cut z (.inr rfl) with r|r
  · exact (u (l.trans r.symm)).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  · exact (u (l.trans r.symm)).elim

theorem forced (h : ∀ i, Q i i) (enough : three W)
    (all : ∀ x, live Q y x) (a : speaks Q y x f) : x=f := by
  obtain ⟨z,m,n⟩ := enough x f
  obtain ⟨g,b⟩ := all z
  rcases diagnostic h (Ne.symm m) a b with p|p
  · exact p.1
  · exact (n p.2).elim

theorem one_iff (h : ∀ i, Q i i) (enough : three W) :
    subsetSafe Q ↔ ∃ d i, d ≠ i ∧ Q d i := by
  constructor
  · intro a
    obtain ⟨i,b⟩ := a (fun _ _ => True)
    apply Classical.byContradiction
    intro c
    apply b i _ rfl
    refine ⟨i,?_⟩
    intro d j q n
    refine ⟨fun _ e => c ⟨d,j,?_,q⟩,fun _ => trivial⟩
    exact fun r => n (r.trans e)
  · rintro ⟨d,i,n,q⟩ y
    apply Classical.byContradiction
    intro no
    have all : ∀ x, live Q y x := by
      intro x
      apply Classical.byContradiction
      intro t
      exact no ⟨x,fun z a b => t (b.symm ▸ a)⟩
    obtain ⟨z,r,s⟩ := enough d i
    obtain ⟨f,a⟩ := all i
    obtain ⟨g,b⟩ := all z
    have hi := forced h enough all a
    have hz := forced h enough all b
    subst f
    subst g
    exact (a d i q n).mp ((b d i q r.symm).mpr s.symm) rfl

def covers (Q : W → W → Prop) :=
  ∀ x z : W, x ≠ z → ∃ d, d ≠ x ∧ d ≠ z ∧ (Q d x ∨ Q d z)

theorem full_iff (h : ∀ i, Q i i) : uniqueSafe Q ↔ covers Q := by
  classical
  constructor
  · intro a x z u
    apply Classical.byContradiction
    intro n
    let v := fun (d i : W) => if d=x then i≠z else i≠x
    have p : live Q v x := by
      refine ⟨x,?_⟩
      intro t j _ m
      exact iff_of_eq (if_neg m)
    have r : live Q v z := by
      refine ⟨z,?_⟩
      intro t j w m
      by_cases e : t=x
      · exact iff_of_eq (if_pos e)
      have s : j ≠ x := fun c => n ⟨t,e,m,.inl (c ▸ w)⟩
      have l : j ≠ z := fun c => n ⟨t,e,m,.inr (c ▸ w)⟩
      exact ⟨fun _ => l,fun _ => (iff_of_eq (if_neg e)).mpr s⟩
    exact u (a v x z p r)
  · rintro c v x z ⟨f,a⟩ ⟨g,b⟩
    apply Classical.byContradiction
    intro u
    obtain ⟨t,l,r,p⟩ := c x z u
    have both : t ≠ f ∧ t ≠ g := by
      rcases diagnostic h u a b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨l,r⟩
      · exact ⟨r,l⟩
    rcases p with q|q
    · exact (a t x q both.1).mp ((b t x q both.2).mpr u) rfl
    · exact (b t z q both.2).mp ((a t z q both.1).mpr (Ne.symm u)) rfl

#print axioms diagnostic
#print axioms forced
#print axioms one_iff
#print axioms full_iff
end TP01.Crosscheck

