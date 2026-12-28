/- Adaptive queries. A faulty reviewer can return an arbitrary bit
each time it is consulted. Leaves retain at most r possible worlds. -/
import WholePlan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sets
set_option autoImplicit false
namespace TP01.Consult
open Finset
variable {W : Type} {r b : ℕ}

inductive Tree (W : Type) (r : ℕ) : ℕ → Type
 | leaf (S : Finset W) (bound : S.card ≤ r) : Tree W r 0
 | ask {k : ℕ} (d : W) (p : W → Bool) (yes no : Tree W r k) : Tree W r (k+1)

namespace Tree
def keeps {k : ℕ} : Tree W r k → W → W → Prop
  | .leaf s _, x, _ => x∈s
  | .ask d t a c, x, f =>
    ((d=f ∨ t x=true) → a.keeps x f) ∧ ((d=f ∨ t x=false) → c.keeps x f)

def outcomes [DecidableEq W] {k : ℕ} : Tree W r k → Finset W
  | .leaf s _ => s
  | .ask _ _ a c => a.outcomes ∪ c.outcomes

variable [DecidableEq W]
theorem seen {q : Tree W r b} {x f : W} (h : q.keeps x f) : x ∈ q.outcomes := by
  induction q with
  | leaf => exact h
  | ask d p a c ha hc =>
    rw [outcomes,mem_union]
    rw [keeps] at h
    cases e : p x
    · exact .inr (hc (h.2 (.inr e)))
    · exact .inl (ha (h.1 (.inr e)))

theorem budget (q : Tree W r b) : q.outcomes.card ≤ 2^b*r := by
  induction q with
  | leaf _ h => simpa only [outcomes,pow_zero,one_mul] using h
  | ask d p a c ha hc =>
    rw [outcomes,pow_succ,Nat.mul_right_comm _ 2 r]
    have h := card_union_le a.outcomes c.outcomes
    omega

theorem split [Fintype W] (d : W) (p : W → Bool) (a c : Tree W r b)
    (t : ∀ x, (ask d p a c).keeps x x) : Fintype.card W+1 ≤ 2^(b+1)*r := by
  have both : d ∈ a.outcomes ∩ c.outcomes := by
    have u := t d
    rw [keeps] at u
    exact mem_inter.mpr ⟨seen (u.1 (.inl rfl)),seen (u.2 (.inl rfl))⟩
  have full : a.outcomes ∪ c.outcomes = univ :=
    eq_univ_of_forall fun x => seen (t x)
  have h := card_union_add_card_inter a.outcomes c.outcomes
  rw [full,card_univ] at h
  have u := card_pos.mpr (show (a.outcomes ∩ c.outcomes).Nonempty from ⟨d,both⟩)
  have v := a.budget
  have w := c.budget
  rw [pow_succ,Nat.mul_right_comm _ 2 r]
  omega

omit [DecidableEq W] in
theorem always (d : W) (S : Finset W) (h : S.card ≤ r) (k : ℕ) :
    ∃ t : Tree W r k, ∀ x ∈ S, ∀ f, t.keeps x f := by
  induction k with
  | zero => exact ⟨leaf S h,fun _ g _ => g⟩
  | succ k ih =>
    obtain ⟨q,u⟩ := ih
    exact ⟨ask d (fun _ => true) q q,fun x p f => ⟨fun _ => u x p f,fun _ => u x p f⟩⟩

theorem trusted (d : W) (S : Finset W) (h : S.card ≤ 2^b*r) :
    ∃ t : Tree W r b, ∀ x ∈ S, ∀ f, d≠f → t.keeps x f := by
  induction b generalizing S with
  | zero =>
    simp only [pow_zero,one_mul] at h
    exact ⟨leaf S h,fun _ g _ _ => g⟩
  | succ b ih =>
    obtain ⟨T,u,v⟩ := Finset.exists_subset_card_eq (min_le_right (2^b*r) S.card)
    obtain ⟨a,w⟩ := ih T (v.le.trans (min_le_left _ _))
    have bound : (S\T).card ≤ 2^b*r := by
      rw [pow_succ,Nat.mul_right_comm _ 2 r] at h
      rw [card_sdiff_of_subset u,v]
      omega
    obtain ⟨c,l⟩ := ih (S\T) bound
    refine ⟨ask d (fun x => decide (x∈T)) a c,?_⟩
    intro x m f g
    rw [keeps]
    constructor
    · intro e
      exact w x (of_decide_eq_true (e.resolve_left g)) f g
    · intro e
      exact l x (mem_sdiff.mpr ⟨m,of_decide_eq_false (e.resolve_left g)⟩) f g

#print axioms seen
#print axioms budget
#print axioms split
#print axioms always
#print axioms trusted
end Tree
end TP01.Consult

