/- Disjoint reservations for two possible replies from each questioned source. -/
import Capacity
set_option autoImplicit false
open Fintype
namespace TP01.Consult
variable {I A W U V : Type} {r : ℕ}

theorem reserve [Fintype U] [Fintype V] [Fintype A] (f : U → V)
    (g : Function.Injective f) (bound : card A + card U ≤ card V) :
    ∃ p : A → V, Function.Injective p ∧ ∀ u a, f u ≠ p a := by
  classical
  have c : card A ≤ card {v | v ∉ Set.range f} := by
    change card A ≤ card {v // ¬ (v ∈ Set.range f)}
    rw [card_subtype_compl]
    have h : card {v // v ∈ Set.range f}=card U :=
      (card_congr (Equiv.ofInjective _ g)).symm
    rw [h]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  refine ⟨fun a => (e a).val, fun _ _ h => e.injective (Subtype.ext h), ?_⟩
  exact fun u a h => (e a).property ⟨u,h⟩

theorem restore [Nonempty W] (f : U → V) (g : Function.Injective f) (key : U → W) :
    ∃ d : V → W, ∀ u, d (f u) = key u := by
  classical
  have p : ∀ v, ∃ w, ∀ u, f u=v → w=key u := by
    intro v
    by_cases m : v ∈ Set.range f
    · obtain ⟨u,rfl⟩ := m
      exact ⟨key u,fun t h => congrArg key (g h).symm⟩
    exact ⟨Classical.ofNonempty, fun u h => (m ⟨u,h⟩).elim⟩
  exact ⟨fun v => (p v).choose,fun u => (p (f u)).choose_spec u rfl⟩

theorem build [Fintype I] [Fintype A] [Nonempty (I ⊕ A)]
    (b : card (I ⊕ A) + card I ≤ 2^card I * r)
    (f : (I × Bool) → (I → Bool) × Fin r) (g : Function.Injective f)
    (on : ∀ i u, (f (i,u)).1 i = u)
    (off : ∀ i u j, j≠i → (f (i,u)).1 j = (f (i,false)).1 j) :
    plan (Sum.inl : I → I ⊕ A) r := by
  classical
  have h : card A + card (I × Bool) ≤ card ((I → Bool) × Fin r) := by
    rw [card_sum] at b
    simp only [card_prod,card_fun,card_bool,card_fin]
    omega
  obtain ⟨p,l,w⟩ := reserve f g h
  let pack : ((I × Bool) ⊕ A) → (I → Bool) × Fin r := Sum.elim f p
  have inj : Function.Injective pack := by
    rintro (u|a) (v|z) e
    · exact congrArg Sum.inl (g e)
    · exact (w u z e).elim
    · exact (w v a e.symm).elim
    · exact congrArg Sum.inr (l e)
  let key : (I × Bool) ⊕ A → I ⊕ A := Sum.elim (fun v => .inl v.1) Sum.inr
  obtain ⟨dec,hdec⟩ := restore pack inj key
  let t : I ⊕ A → I → Bool :=
    Sum.elim (fun i => (f (i,false)).1) (fun a => (p a).1)
  refine ⟨t,fun y j => dec (y,j),?_⟩
  rintro (i|a) y m
  · have eq : y = (f (i,y i)).1 := by
      funext j
      by_cases e : j=i
      · subst j;exact (on i _).symm
      exact (m j (fun eq => e (Sum.inl.inj eq))).trans (off i (y i) j e).symm
    refine ⟨(f (i,y i)).2,?_⟩
    have hh : (y,(f (i,y i)).2) = f (i,y i) := Prod.ext eq rfl
    exact (congrArg dec hh).trans (hdec (.inl (i,y i)))
  · have eq : y = (p a).1 := funext fun j => m j (by simp)
    refine ⟨(p a).2,?_⟩
    have hh : (y,(p a).2) = p a := Prod.ext eq rfl
    exact (congrArg dec hh).trans (hdec (.inr a))

#print axioms reserve
#print axioms restore
#print axioms build
end TP01.Consult

