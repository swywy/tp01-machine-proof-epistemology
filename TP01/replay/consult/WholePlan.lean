/- Under a single hidden bad source any ambiguity of the complete
transcript can be reproduced on an all-yes initial answer, possibly
by changing some later answers. Restore the general domain labels. -/
import Crosscheck
import Diverse
import Mathlib.Data.Fintype.EquivFin
set_option autoImplicit false
open Fintype
namespace TP01.Consult
open Crosscheck
variable {I W A : Type} {src : I → W} {truth : W → I → Bool}
variable {r b : ℕ}

def initial (v : W → Prop) (x f : W) := ∀ d, d ≠ f → (v d ↔ d ≠ x)

def compatible (src : I → W) (truth : W → I → Bool) (v : W → Prop) (y : I → Bool) (x : W) :=
  ∃ f, initial v x f ∧ ∀ j, src j ≠ f → y j = truth x j

def entire (src : I → W) (r : ℕ) :=
  ∃ (t : W → I → Bool) (read : (W → Prop) → (I → Bool) → Fin r → W),
    ∀ v y x, compatible src t v y x → ∃ j, read v y j=x

theorem affirmative (src : I → W) (t : W → I → Bool) (y : I → Bool) (x : W) :
    compatible src t (fun _ => True) y x ↔ same src t x y := by
  constructor
  · rintro ⟨f,h,a⟩
    have eq : x=f := by
      apply Classical.byContradiction
      intro n
      exact (h x n).mp trivial rfl
    subst f
    exact a
  exact fun h => ⟨x,fun _ m => ⟨fun _ => m,fun _ => trivial⟩,h⟩

theorem fixed {v : W → Prop} {y : I → Bool} {x z : W}
    (a : compatible src truth v y x) (b : compatible src truth v y z)
    (i : I) (u : src i≠x) (p : src i≠z) : truth x i=truth z i := by
  by_cases e : x=z
  · rw [e]
  obtain ⟨f,h,s⟩ := a
  obtain ⟨g,k,t⟩ := b
  have aa : speaks Eq (fun d _ => v d) x f := fun d j l m => l ▸ h d m
  have bb : speaks Eq (fun d _ => v d) z g := fun d j l m => l ▸ k d m
  have both : src i ≠ f ∧ src i ≠ g := by
    rcases diagnostic (fun _ => rfl) e aa bb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,p⟩
    · exact ⟨p,u⟩
  exact (s i both.1).symm.trans (t i both.2)

theorem enlarge (src : I → W) (truth : W → I → Bool) (v : W → Prop) (y : I → Bool) :
    ∃ u, ∀ x, compatible src truth v y x → same src truth x u := by
  have assign : ∀ j, ∃ b : Bool, ∀ x, compatible src truth v y x → src j ≠ x →
      b = truth x j := by
    intro j
    by_cases h : ∃ a, compatible src truth v y a ∧ src j ≠ a
    · obtain ⟨a,p,s⟩ := h
      exact ⟨truth a j,fun x b u => fixed p b j s u⟩
    exact ⟨false,fun z k m => (h ⟨z,k,m⟩).elim⟩
  exact ⟨fun j => (assign j).choose,fun z a j => (assign j).choose_spec z a⟩

theorem all_iff : entire src r ↔ plan src r := by
  constructor
  · rintro ⟨t,d,k⟩
    exact ⟨t,d (fun _ => True),fun x y h => k _ y x ((affirmative _ _ _ _).mpr h)⟩
  · rintro ⟨t,d,k⟩
    exact ⟨t,fun v y => d (enlarge src t v y).choose,
      fun v y x g => k x _ ((enlarge src t v y).choose_spec x g)⟩

theorem relabel (e : W ≃ A) (p : plan src r) : plan (e ∘ src) r := by
  obtain ⟨t,d,k⟩ := p
  refine ⟨fun a => t (e.symm a),fun y j => e (d y j),?_⟩
  intro a y h
  have m : same src t (e.symm a) y := by
    intro j w
    exact h j (fun l => w (e.eq_symm_apply.mpr l))
  obtain ⟨j,u⟩ := k _ _ m
  exact ⟨j,(congrArg e u).trans (e.apply_symm_apply a)⟩

theorem exact_cost [Fintype W] (h : 3≤card W) (s : 0<r)
    (v : r<card W) (p : b≤card W) :
    (∃ src : Fin b → W, entire src r) ↔ card W + b ≤ 2^b*r := by
  constructor
  · rintro ⟨src,k⟩
    simpa only [card_fin] using lower (all_iff.mp k)
  intro a
  have c : b+card (Fin (card W-b))=card W := by rw [card_fin];omega
  have e : (Fin b ⊕ Fin (card W-b)) ≃ W :=
    Fintype.equivOfCardEq (by rw [card_sum,card_fin];exact c)
  have o := (capacity_iff (A:=Fin (card W-b)) (b:=b)
    (c.symm ▸ h) s (by rw [c];exact v)).mpr (by rw [c];exact a)
  exact ⟨_, all_iff.mpr (relabel e o)⟩

#print axioms affirmative
#print axioms fixed
#print axioms enlarge
#print axioms all_iff
#print axioms relabel
#print axioms exact_cost
end TP01.Consult

