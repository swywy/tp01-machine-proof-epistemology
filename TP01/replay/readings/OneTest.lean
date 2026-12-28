/- Height one has a direct meaning here. A single forbidden pair
refutes the label in finite time. Under P, failure to find any such
pair stabilizes to the truth. -/
import Repeat
import Registers
import Access
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range Inquiry TP01.Size TP01.Test
noncomputable section
variable {C : Set (Set ℕ)}

abbrev Subjects (C : Set (Set ℕ)) := {A : Set ℕ // P A ∧ A ∈ C}
def ask : Pred (Subjects C) := fun A => strict A.1
def look : Method (Subjects C) := fun s =>
  ∀ A, ∃ n : ℕ, ∀ B : Subjects C, (∀ k≤n, k∈A.1 ↔ k∈B.1) → (s A ↔ s B)

def trial (n : ℕ) : Pred (Subjects C) :=
  fun A => ∀ b≤n, b∈A.1 → ∀ a<b, a∈A.1 → ¬ a ∣ b+b

theorem finite_trial (n : ℕ) : Height look 0 (trial (C:=C) n) := by
  rw [Height]
  intro A
  refine ⟨n,fun B g => ?_⟩
  constructor
  · exact fun h b q t a u v => h b q ((g _ q).mpr t) a u ((g _ (u.le.trans q)).mpr v)
  · exact fun h b q t a u v => h b q ((g _ q).mp t) a u ((g _ (u.le.trans q)).mp v)

theorem limit_strict : Height look 1 (ask (C:=C)) := by
  change Height look (0+1) (ask (C:=C))
  rw [Height]
  refine ⟨trial,finite_trial,fun A => ?_⟩
  by_cases h : strict A.1
  · exact Eventually.of_forall fun _ =>
      iff_of_true (fun b _ g a l t => (condition A.2.1).mp h a t b g l) h
  · have w := (condition A.2.1).not.mp h
    unfold repeated at w
    push Not at w
    obtain ⟨a,u,b,v,q,d⟩ := w
    filter_upwards [eventually_ge_atTop b] with n t
    exact iff_of_false (fun r => r b t v a q u d) h

theorem low {A : Set ℕ} (a : P A) (w : A∈C) (v : strict A)
    (late : ∀ n, ∃ B∈C, P B ∧ ¬strict B ∧ ∀ k≤n, k∈A ↔ k∈B) :
    exact_cost look (ask (C:=C)) 1 := by
  refine combine (n:=0) ?_ limit_strict
  rw [Height]
  intro h
  obtain ⟨n,u⟩ := h ⟨A,a,w⟩
  obtain ⟨B,g,p,e,r⟩ := late n
  exact e ((u ⟨B,p,g⟩ r).mp v)

namespace Layout
variable (T : Layout) (H : Bits)

theorem coordinate (i : ℕ) : 2*T.x i∈T.assembly H ↔ H i := by
  constructor
  · rintro (z|⟨j,e⟩)
    · have r : T.y (fun _ => True) i = 2*T.x i := by simp [y]
      exact (T.y_free (fun _ => True) i (r.symm ▸ z)).elim
    · have u := T.place i
      have w := T.ybounds H j
      have t : j=i := by
        rcases lt_trichotomy j i with g|g|g
        · have := spread g
          omega
        · exact g
        · have := spread g
          omega
      subst j
      by_contra q
      rw [y,if_neg q] at e
      have := T.step i
      omega
  · intro h
    exact .inr ⟨i,by rw [y,if_pos h]⟩

theorem injective : Function.Injective T.assembly := by
  intro H H' e
  funext i
  apply propext
  rw [←T.coordinate H i,←T.coordinate H' i,e]

#print axioms finite_trial
#print axioms limit_strict
#print axioms low
#print axioms coordinate
#print axioms injective
end Layout
end
end TP01.Reading
