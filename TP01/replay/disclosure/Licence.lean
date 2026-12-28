/- Anonymous selection has no tied codebook or visible seed.
Invariance applies to the support of possible messages, not only their truth. -/
import Profiles35
set_option autoImplicit false
namespace TP01.Disclose
open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I] {s : C → ℕ} {b : ℕ}

def invariant (S : Rows I s → Messages I s b → Prop) :=
  ∀ (p : Equiv.Perm I) x m, S x m → S (rowPerm p x) (msgPerm p m)

theorem stable {S : Rows I s → Messages I s b → Prop} (h : invariant S) :
    respects entry S := by
  intro x y m hx hy hm
  obtain ⟨p,r,t⟩ := stabilize m hx hy
  rw [← r,← t]
  exact h p x m hm

variable [Fintype C]
def protocol (I : Type) [Fintype I] (s : C → ℕ) (b r : ℕ) :=
  ∃ S : Rows I s → Messages I s b → Prop, (∀ x, ∃ m, S x m) ∧
    (∀ x m, S x m → entry x m) ∧ invariant S ∧ (∀ m, deg S m ≤ r)

theorem neutral (r : ℕ) :
    protocol I s b r ↔ ∀ x : Rows I s, ∃ m : Messages I s b,
      entry x m ∧ deg entry m ≤ r := by
  constructor
  · rintro ⟨S,openAt,valid,inv,cap⟩
    exact (anonymous_iff _ r).mp ⟨S,openAt,valid,stable inv,cap⟩
  intro h
  let S := fun (x : Rows I s) (m : Messages I s b) => entry x m ∧ deg entry m ≤ r
  refine ⟨S,h,fun _ _ z => z.1,?_,?_⟩
  · intro p x m a
    have pres : ∀ z : Rows I s, ∀ u : Messages I s b,
        entry z u ↔ entry (rowPerm p z) (msgPerm p u) :=
      fun z u => agreesRotate _ _ p
    exact ⟨(pres x m).mp a.1,(deg_eq entry pres m).symm.le.trans a.2⟩
  intro m
  by_cases good : deg entry m ≤ r
  · have eq : (fun x => S x m) = (fun x => entry x m) := by
      funext x
      simp [S,good]
    have same (F G : Rows I s → Prop) (e : F = G) :
        Fintype.card {x // F x} = Fintype.card {x // G x} := by rw [e]
    exact (same _ _ eq).le.trans good
  · have null : IsEmpty {x // S x m} := ⟨fun z => good z.property.2⟩
    have empty (F : Rows I s → Prop) (h : IsEmpty {x // F x}) :
        Fintype.card {x // F x} = 0 := Fintype.card_eq_zero_iff.mpr h
    exact (empty _ null).le.trans (Nat.zero_le _)

theorem threshold (r k : ℕ) :
    plan (entry (I := I) (s := s) (b := b)) r k ↔
      Fintype.card (Rows I s) ≤
      Fintype.card (allowed (entry (I := I) (s := s) (b := b)) k) * r :=
  plan_iff _ move (fun m => m.property.2) r k

#print axioms stable
#print axioms neutral
#print axioms threshold
end
end TP01.Disclose
