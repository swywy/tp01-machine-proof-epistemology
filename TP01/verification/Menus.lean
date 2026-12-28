/-
TP01. A reader may prohibit a set of uses after the record has been
written, and ask for any surviving use or an accurate report of none.
The permitted prohibitions may be any downward-closed family.
-/
import Decision
set_option autoImplicit false
namespace TP01.Menus
variable {W K : Type}
def Down (p : (K → Prop) → Prop) : Prop :=
  ∀ U V, p U → (∀ k, V k → U k) → p V
def Same (a : W → K → Prop) (s : W → Prop) : Prop :=
  ∀ x y, s x → s y → ∀ k, (a x k ↔ a y k)
def common (a : W → K → Prop) (s : W → Prop) (k : K) : Prop :=
  ∀ x, s x → a x k
def admits (a : W → K → Prop) (d : K → Prop) (x : W) : Option K → Prop
  | some k => a x k ∧ ¬d k
  | none => ∀ k, a x k → d k
def Works (a : W → K → Prop) (p : (K → Prop) → Prop) (s : W → Prop) : Prop :=
  ∀ d, p d → ∃ o, ∀ x, s x → admits a d x o

variable {a : W → K → Prop} {p : (K → Prop) → Prop}
theorem identical {s : W → Prop} (h : Same a s) : Works a p s := by
  intro d _
  by_cases g : ∃ x k, s x ∧ a x k ∧ ¬d k
  · obtain ⟨x,k,m,n,v⟩ := g
    exact ⟨some k,fun y u => ⟨(h x y m u k).mp n,v⟩⟩
  · exact ⟨none,fun x t k u => Classical.byContradiction fun v => g ⟨x,k,t,u,v⟩⟩

theorem criterion (hp : Down p) (s : W → Prop) :
    Works a p s ↔ Same a s ∨ ¬p (common a s) := by
  constructor
  · intro h
    by_cases v : p (common a s)
    · obtain ⟨o,u⟩ := h _ v
      cases o with
      | some k =>
        have q : common a s k := fun x t => (u x t).1
        exact .inl fun x _ tx => False.elim ((u x tx).2 q)
      | none =>
        exact .inl fun x y tx ty k => ⟨fun t => u x tx k t y ty,fun t => u y ty k t x tx⟩
    exact .inr v
  · rintro (h|h)
    · exact identical h
    · intro d hd
      have pick : ∃ k, common a s k ∧ ¬d k := by
        apply Classical.byContradiction
        exact fun no => h (hp _ _ hd fun k g => Classical.byContradiction fun nd => no ⟨k,g,nd⟩)
      obtain ⟨k,g,v⟩ := pick
      exact ⟨some k,fun x u => ⟨g x u,v⟩⟩

theorem restrict {s t : W → Prop} (h : Works a p t) (m : ∀ x, s x → t x) :
    Works a p s := by
  intro d v
  obtain ⟨o,u⟩ := h d v
  exact ⟨o,fun x g => u x (m x g)⟩

def Pair (a : W → K → Prop) (p : (K → Prop) → Prop) (x y : W) :=
  Works a p (fun z => z=x ∨ z=y)
def Enough (a : W → K → Prop) (p : (K → Prop) → Prop) (r : W → W → Prop) :=
  Equivalence r ∧ ∀ x, Works a p (r x)
def Coarsest (a : W → K → Prop) (p : (K → Prop) → Prop) (r : W → W → Prop) :=
  Enough a p r ∧ ∀ t, Enough a p t → ∀ x y, t x y → r x y

theorem pair_of {r : W → W → Prop} (h : Enough a p r) {x y : W} (e : r x y) :
    Pair a p x y := by
  apply restrict (h.2 x)
  intro z l
  rcases l with rfl|rfl
  · exact h.1.refl _
  · exact e

theorem flip {x y : W} (h : Pair a p x y) : Pair a p y x :=
  restrict h fun _ g => g.symm

theorem single (x : W) : Pair a p x x := by
  apply identical
  intro y z v u k
  have h := v.elim id id
  have g := u.elim id id
  rw [h,g]

def merged (x y z w : W) := z=w ∨ ((z=x ∨ z=y) ∧ (w=x ∨ w=y))

theorem together {x y : W} (h : Pair a p x y) : Enough a p (merged x y) := by
  refine ⟨?_,?_⟩
  · refine ⟨fun _ => .inl rfl,fun e => e.imp Eq.symm And.symm,?_⟩
    intro z u w e g
    rcases e with rfl|e
    · exact g
    rcases g with rfl|g
    · exact .inr e
    exact .inr ⟨e.1,g.2⟩
  · intro z
    by_cases v : z=x ∨ z=y
    · apply restrict h
      intro w e
      rcases e with rfl|e
      · exact v
      exact e.2
    · apply restrict (single (a:=a) (p:=p) z)
      intro w e
      rcases e with rfl|e
      · exact .inl rfl
      exact False.elim (v e.1)

theorem canonical {r : W → W → Prop} (h : Coarsest a p r) (x y : W) :
    r x y ↔ Pair a p x y :=
  ⟨pair_of h.1,fun g => h.2 _ (together g) x y (.inr ⟨.inl rfl,.inr rfl⟩)⟩

theorem coarsest_iff : (∃ r, Coarsest a p r) ↔ ∀ x, Works a p (Pair a p x) := by
  constructor
  · rintro ⟨r,h⟩ x
    exact restrict (h.1.2 x) fun y => (canonical h x y).mpr
  · intro h
    refine ⟨Pair a p,⟨⟨single,fun g => flip g,?_⟩,h⟩,fun _ e _ _ g => pair_of e g⟩
    intro x y z u v
    apply restrict (h y)
    intro t e
    rcases e with rfl|rfl
    · exact flip u
    exact v

#print axioms identical
#print axioms criterion
#print axioms restrict
#print axioms pair_of
#print axioms single
#print axioms together
#print axioms canonical
#print axioms coarsest_iff
end TP01.Menus
