/- A single extra role: can the two larger summands be equal?
P permits equality. Under P, banning all such divisibility reduces
to checking a divisor against a repeated larger term. -/
import Congruences
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range
noncomputable section

def repeated (A : Set ℕ) := ∀ a∈A, ∀ b∈A, a<b → ¬a∣b+b
def strict (A : Set ℕ) := A.Infinite ∧ ∀ a∈A, ∀ b∈A, ∀ d∈A, a<b → a<d → ¬a∣b+d

theorem condition {A : Set ℕ} (u : P A) : strict A ↔ repeated A := by
  constructor
  · exact fun w a z b h t => w.2 a z b h b h t t
  · refine fun h => ⟨u.1,fun a z b g d t v y f => ?_⟩
    have l := u.2 a z b g d t f v y
    subst d
    exact h a z b g v f

private theorem narrow {a b d : ℕ} (l : a<b) (g : a<d) (v : b+d<3*a) : ¬a∣b+d := by
  rintro ⟨n,e⟩
  by_cases h : 3≤n
  · have := Nat.mul_le_mul_left a h
    omega
  · have := Nat.mul_le_mul_left a (by omega : n≤2)
    omega

namespace Layout
variable (T : Layout) (H : Bits)

theorem legal : P (T.assembly H) := by
  refine ⟨(uniform_implies_good_size (T.at_all H)).1,?_⟩
  intro a p b q d r z l g
  obtain ⟨i,f,u⟩ := (T.inputs H).mp p
  obtain ⟨j,h,v⟩ := (T.inputs H).mp q
  obtain ⟨k,m,w⟩ := (T.inputs H).mp r
  obtain ⟨a1,a2⟩ := T.stay H u v w l g z
  cases f
  · have t1 := T.box i _ u
    have t2 := T.box i _ a1
    have t3 := T.box i _ a2
    exact (narrow l g (by omega) z).elim
  · simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff] at u a1 a2
    omega

theorem exact_repeat : repeated (T.assembly H) ↔ ∀ i, ¬H i := by
  constructor
  · intro h i g
    have r : T.x i ∈ T.assembly H := .inl ⟨i,.inr rfl⟩
    have t : T.y H i ∈ T.assembly H := .inr ⟨i,rfl⟩
    apply h _ r _ t (T.ybounds H i).1
    unfold y
    rw [if_pos g]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_left _ _)
  · intro h a p b q l z
    obtain ⟨i,f,u⟩ := (T.inputs H).mp p
    obtain ⟨j,h',v⟩ := (T.inputs H).mp q
    have t := (T.stay H u v v l l z).1
    cases f
    · have t1 := T.box i _ u
      have t2 := T.box i _ t
      exact narrow l l (by omega) z
    · simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff,y,if_neg (h i)] at u t
      have e := T.place i
      have d := T.step i
      exact narrow l l (by omega) z

theorem strong_iff : strict (T.assembly H) ↔ ∀ i, ¬H i :=
  (condition (T.legal H)).trans (T.exact_repeat H)

#print axioms condition
#print axioms legal
#print axioms exact_repeat
#print axioms strong_iff
end Layout
end
end TP01.Reading
