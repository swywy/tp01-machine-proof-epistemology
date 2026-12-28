/-
Two holders simultaneously send deterministic messages and then each
must output the same licensed item, assuming their menus intersect.
On pairs with empty intersection there is no constraint.
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Basic
set_option autoImplicit false
namespace TP01.Exchange
open Set
variable {I P Q : Type}

def works (f : Set I → P) (g : Set I → Q)
    (l : Set I → Q → I) (r : Set I → P → I) :=
  ∀ X Y, (X ∩ Y).Nonempty →
    l X (g Y) = r Y (f X) ∧ l X (g Y) ∈ X ∩ Y

variable {f : Set I → P} {g : Set I → Q} {l : Set I → Q → I} {r : Set I → P → I}
variable {X Y U V : Set I}

theorem swap (h : works f g l r) : works g f r l := by
  rintro X Y ⟨i,u,v⟩
  obtain ⟨e,p,q⟩ := h Y X ⟨i,v,u⟩
  exact ⟨e.symm,e ▸ q,e ▸ p⟩

theorem nested (h : works f g l r) (e : f X = f U) :
    X ⊆ U ∨ U ⊆ X := by
  classical
  by_cases s : X ⊆ U
  · exact Or.inl s
  right
  intro b hb
  by_contra bn
  obtain ⟨a,ha,an⟩ := Set.not_subset.mp s
  let D := {z | (z ∈ X ∧ z ∉ U) ∨ (z ∈ U ∧ z ∉ X)}
  obtain ⟨p,x,d⟩ := h X D ⟨a,ha,Or.inl ⟨ha,an⟩⟩
  obtain ⟨q,u,_⟩ := h U D ⟨b,hb,Or.inr ⟨hb,bn⟩⟩
  rw [e,← q] at p
  rw [← p] at u
  exact d.elim (fun t => t.2 u) (fun t => t.2 x)

theorem collision (h : works f g l r) (e : f X = f U) (d : g Y = g V)
    (dis : ∀ z, z ∈ X → z ∈ Y → False) (a : (U ∩ Y).Nonempty)
    (b : (X ∩ V).Nonempty) : False := by
  have s : X ⊆ U := (nested h e).resolve_right (by
    intro sub
    obtain ⟨i,m,n⟩ := a
    exact dis i (sub m) n)
  obtain ⟨j,hj,kj⟩ := b
  obtain ⟨p,x,_⟩ := h X V ⟨j,hj,kj⟩
  obtain ⟨_,_,y⟩ := h U Y a
  have eq := (h U V ⟨j,s hj,kj⟩).1
  rw [d,eq,← e,← p] at y
  exact dis _ x y

def greatest (f : Set I → P) (X : Set I) := ∀ U, f U = f X → U ⊆ X

theorem complementary (h : works f g l r) (X : Set I) :
    greatest f X ∨ greatest g Xᶜ := by
  classical
  by_cases w : greatest f X
  · exact Or.inl w
  right
  unfold greatest at w
  obtain ⟨U,e,bad⟩ := not_forall.mp w |>.imp fun _ v => Classical.not_imp.mp v
  obtain ⟨u,t,b⟩ := Set.not_subset.mp bad
  intro V d x hx
  exact fun a => collision h e.symm d.symm (fun _ s n => n s) ⟨u,t,b⟩ ⟨x,a,hx⟩

theorem unique_end (a : greatest f X) (b : greatest f U) (e : f X = f U) : X = U :=
  Subset.antisymm (b X e) (a U e.symm)

theorem injection (h : works f g l r) : ∃ F : Set I → P ⊕ Q, Function.Injective F := by
  classical
  let F (x : Set I) : P ⊕ Q :=
    if greatest f x then Sum.inl (f x) else Sum.inr (g xᶜ)
  refine ⟨F,?_⟩
  intro x y e
  by_cases a : greatest f x
  · by_cases b : greatest f y
    · simp only [F,if_pos a,if_pos b,Sum.inl.injEq] at e
      exact unique_end a b e
    · simp [F,a,b] at e
  · by_cases b : greatest f y
    · simp [F,a,b] at e
    · simp only [F,if_neg a,if_neg b,Sum.inr.injEq] at e
      have w := unique_end ((complementary h x).resolve_left a)
        ((complementary h y).resolve_left b) e
      simpa using congrArg (fun t : Set I => tᶜ) w

theorem total [Fintype I] [Fintype P] [Fintype Q] (h : works f g l r) :
    2 ^ Fintype.card I ≤ Fintype.card P + Fintype.card Q := by
  classical
  obtain ⟨F,inj⟩ := injection h
  simpa only [Fintype.card_set,Fintype.card_sum] using Fintype.card_le_of_injective F inj

/-- Announce the whole menu except for the same predetermined item. -/
abbrev Rest (a : I) := {i : I // ¬ i = a}
def remove (a : I) (X : Set I) : Set (Rest a) := fun i => i.val ∈ X
noncomputable def select (a : I) (T : Set (Rest a)) : I := by
  classical
  exact if h : T.Nonempty then (Classical.choose h).val else a
noncomputable def read (a : I) (X : Set I) (Y : Set (Rest a)) : I :=
  select a (remove a X ∩ Y)

theorem omitted (a : I) : works (remove a) (remove a) (read a) (read a) := by
  classical
  rintro X Y ⟨i,m,n⟩
  constructor
  · exact congrArg (select a) (inter_comm _ _)
  · unfold read select
    split
    next e => exact Classical.choose_spec e
    next e =>
      by_cases j : i = a
      · exact j ▸ And.intro m n
      · exact (e ⟨⟨i,j⟩,m,n⟩).elim

theorem symbols [Fintype I] (a : I) [Fintype (Rest a)] :
    Fintype.card (Set (Rest a)) = 2 ^ (Fintype.card I - 1) := by
  classical
  rw [Fintype.card_set]
  congr 1
  unfold Rest
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

#print axioms swap
#print axioms nested
#print axioms collision
#print axioms complementary
#print axioms unique_end
#print axioms injection
#print axioms total
#print axioms omitted
#print axioms symbols
end TP01.Exchange
