/- Exact list capacity before and after a reason for trusting selection is lost. -/
import Selection
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
set_option autoImplicit false
namespace TP01.Disclose
open Finset
open scoped Classical
noncomputable section
variable {W M : Type} [Fintype W] [Fintype M]
variable (R : W → M → Prop)

def chosen (f : W → M) (x : W) (m : M) := f x = m

def plan (r k : ℕ) :=
  ∃ f : W → M, (∀ x, R x (f x)) ∧
    (∀ m, deg (chosen f) m ≤ r) ∧ (∀ x, deg R (f x) ≤ k)

abbrev allowed (k : ℕ) := {m : M // deg R m ≤ k}

omit [Fintype M] in
theorem list_plan (r k : ℕ) :
    plan R r k ↔ ∃ a : W → allowed R k × Fin r,
      Function.Injective a ∧ ∀ x, R x (a x).1.val := by
  constructor
  · rintro ⟨f,valid,during,after⟩
    let label (m : M) : {x // chosen f x m} → Fin r :=
      fun z => Fin.castLE (during m) (Fintype.equivFin _ z)
    let a (x : W) : allowed R k × Fin r :=
      (⟨f x,after x⟩,label (f x) ⟨x,rfl⟩)
    refine ⟨a,?_,fun x => valid x⟩
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have eq : f x = f y := congrArg Subtype.val h₁
    have pin : ∀ (m t : M) (u : {z // chosen f z m}) (v : {z // chosen f z t}),
        m = t → label m u = label t v → u.val = v.val := by
      intro m t u v he hj
      subst t
      have hu : Fintype.equivFin _ u = Fintype.equivFin _ v :=
        Fin.ext (congrArg (fun i : Fin r => i.val) hj)
      exact congrArg Subtype.val ((Fintype.equivFin _).injective hu)
    exact pin _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ eq h₂
  · rintro ⟨a,inj,valid⟩
    let f (x : W) := (a x).1.val
    refine ⟨f,valid,?_,fun x => (a x).1.property⟩
    intro m
    let idx : {x // chosen f x m} → Fin r := fun x => (a x.val).2
    have hinj : Function.Injective idx := by
      intro x y h
      apply Subtype.ext
      apply inj
      exact Prod.ext (Subtype.ext (x.property.trans y.property.symm)) h
    simpa [deg] using Fintype.card_le_of_injective idx hinj

omit [Fintype M] in
theorem cloneMov (h : transitiveLeft R) (r k : ℕ) :
    transitiveLeft (fun x (d : allowed R k × Fin r) => R x d.1.val) := by
  intro x y
  obtain ⟨f,g,e,hg⟩ := h x y
  let g' : allowed R k ≃ allowed R k :=
    g.subtypeEquiv (fun m => by rw [deg_eq R hg m])
  exact ⟨f,g'.prodCongr (Equiv.refl _),e,fun z m => hg z m.1.val⟩

theorem plan_iff (h : transitiveLeft R) (support : ∀ m, ∃ x, R x m) (r k : ℕ) :
    plan R r k ↔ Fintype.card W ≤ Fintype.card (allowed R k) * r := by
  rw [list_plan,code_iff _ (cloneMov R h r k) (fun m => support m.1.val),
    Fintype.card_prod, Fintype.card_fin]

/- The stabilizer of a given public message acts transitively on the states
compatible with its bare contents. In an anonymous policy an observed
message possible for one such state is possible for all of them. -/
def respects (S : W → M → Prop) :=
  ∀ x y m, R x m → R y m → S x m → S y m

def anonymous (r : ℕ) :=
  ∃ S : W → M → Prop, (∀ x, ∃ m, S x m) ∧
    (∀ x m, S x m → R x m) ∧ respects R S ∧ ∀ m, deg S m ≤ r

omit [Fintype M] in
theorem anonymous_iff (r : ℕ) :
    anonymous R r ↔ ∀ x, ∃ m, R x m ∧ deg R m ≤ r := by
  constructor
  · rintro ⟨S,available,trueAt,stable,short⟩ x
    obtain ⟨m,s⟩ := available x
    have eq : deg S m = deg R m := Fintype.card_congr
      ((Equiv.refl W).subtypeEquiv
        (fun y => ⟨trueAt y m,fun c => stable x y m (trueAt x m s) c s⟩))
    exact ⟨m,trueAt x m s,eq ▸ short m⟩
  · intro h
    let S := fun x m => R x m ∧ deg R m ≤ r
    refine ⟨S,h,fun _ _ p => p.1,fun _ _ _ _ a b => ⟨a,b.2⟩,?_⟩
    intro m
    by_cases good : deg R m ≤ r
    · have eq : (fun x => S x m) = (fun x => R x m) := by
        funext x
        simp [S,good]
      have same (F G : W → Prop) (e : F = G) :
          Fintype.card {x // F x} = Fintype.card {x // G x} := by rw [e]
      exact (same _ _ eq).le.trans good
    · unfold deg
      rw [Fintype.card_subtype]
      have h' : (univ.filter fun x => S x m) = ∅ := by
        ext x
        simp [S,good]
      rw [h',card_empty]
      exact Nat.zero_le _

#print axioms list_plan
#print axioms cloneMov
#print axioms plan_iff
#print axioms anonymous_iff
end
end TP01.Disclose
