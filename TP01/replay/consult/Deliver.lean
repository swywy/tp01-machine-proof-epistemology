/- A list bound has exactly the delivery interpretation used in the text.
All n statements except the one naming the unknown state are true. -/
import Adaptive
set_option autoImplicit false
namespace TP01.Consult
open Finset
variable {W I : Type} {r k b : ℕ}

def offer (C : W → Prop) (k : ℕ) :=
  ∃ s : Finset W, s.card = k ∧ ∀ x, C x → x ∉ s

def retain (C : W → Prop) (r : ℕ) :=
  ∃ t : Finset W, t.card ≤ r ∧ ∀ x, C x → x∈t

theorem delivery [Fintype W] {C : W → Prop} (h : k+r=Fintype.card W) :
    offer C k ↔ retain C r := by
  classical
  constructor
  · rintro ⟨s,u,p⟩
    refine ⟨univ\s,?_,fun x v => mem_sdiff.mpr ⟨mem_univ _,p x v⟩⟩
    rw [card_sdiff_of_subset (subset_univ _),card_univ,u];omega
  · rintro ⟨t,g,p⟩
    have a : k ≤ (univ\t).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ];omega
    obtain ⟨s,z,q⟩ := Finset.exists_subset_card_eq a
    exact ⟨s,q,fun x v m => (mem_sdiff.mp (z m)).2 (p x v)⟩

theorem as_list [Nonempty W] (C : W → Prop) :
    retain C r ↔ ∃ read : Fin r → W, ∀ x, C x → ∃ j, read j=x := by
  classical
  constructor
  · rintro ⟨t,u,l⟩
    have h : Fintype.card {w // w∈t} ≤ Fintype.card (Fin r) := by simpa using u
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    obtain ⟨read,p⟩ := restore e e.injective Subtype.val
    exact ⟨read,fun x m => ⟨e ⟨x,l x m⟩,p _⟩⟩
  · rintro ⟨read,p⟩
    refine ⟨univ.image read,card_image_le.trans (by simp),?_⟩
    intro x m
    obtain ⟨j,u⟩ := p x m
    exact mem_image.mpr ⟨j,mem_univ _,u⟩

def fixedOffer (W I : Type) (k : ℕ) :=
  ∃ (src : I → W) (t : W → I → Bool),
    ∀ v y, offer (compatible src t v y) k

theorem named [Fintype W] (n : 3≤Fintype.card W) (s : 0<r) (g : 0<k)
    (p : b≤Fintype.card W) (u : k+r=Fintype.card W) :
    fixedOffer W (Fin b) k ↔ Fintype.card W+b ≤ 2^b*r := by
  letI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  rw [← exact_cost n s (by omega) p]
  constructor
  · rintro ⟨src,t,h⟩
    have a := fun v y => (as_list _).mp ((delivery u).mp (h v y))
    exact ⟨src,t,fun v y => (a v y).choose,fun v y x => (a v y).choose_spec x⟩
  · rintro ⟨src,t,d,h⟩
    exact ⟨src,t,fun v y => (delivery u).mpr ((as_list _).mpr ⟨d v y,h v y⟩)⟩

theorem none [Fintype W] (v : r < Fintype.card W) : ¬active W r 0 := by
  classical
  intro h
  obtain ⟨t,z⟩ := h (fun _ => True)
  have u : t.outcomes=univ := eq_univ_of_forall fun x =>
    Tree.seen (z x x (fun _ m => ⟨fun _ => m,fun _ => trivial⟩))
  have a := t.budget
  rw [u,card_univ,pow_zero,one_mul] at a
  exact v.not_ge a

theorem adaptive_cost [Fintype W] (n : 3≤Fintype.card W) (s : 0<r)
    (v : r<Fintype.card W) : active W r b ↔ Fintype.card W+1 ≤ 2^b*r := by
  cases b with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨fun a => (none v a).elim,fun h => False.elim (by omega)⟩
  | succ i => exact active_iff n s

#print axioms delivery
#print axioms as_list
#print axioms named
#print axioms none
#print axioms adaptive_cost
end TP01.Consult

