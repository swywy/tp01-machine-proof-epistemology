/- The signed conclusions survive all of these choices. The
differences arise when the very same object is reused. -/
import OneTest
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range Inquiry TP01.Size
noncomputable section
variable {A : Set ℕ}

theorem strict_thinning (p : P A) (a : strict A) (h : allExponents A) (d : ℝ) (t : 0<d) :
    ∃ B ⊆ A, B ≠ A ∧ P B ∧ strict B ∧ value B=d := by
  obtain ⟨B,s,v,b⟩ := exact_infinite p (quarter (h _ (by norm_num))) _ t
  have u := (distinct (quarter (h _ (by norm_num))) (show finitePos B root from t.trans_eq b.symm)).symm
  exact ⟨_,s,u,v,⟨v.1,fun i x j y k z => a.2 _ (s x) _ (s y) _ (s z)⟩,b⟩

def failsOften (A : Set ℕ) (c : ℝ) :=
  ∃ᶠ x : ℝ in atTop, ((before A x).ncard:ℝ) < x^(1-c)
def input (A : Set ℕ) := P A ∧ strict A ∧ ∀ a∈A, 0<a

theorem answers (u : input A) (t : allReal A) :
    (¬ ∃ c : ℝ, 0<c ∧ ∀ B, input B → failsOften B c) ∧
    (¬ ∀ B, input B → ∃ c : ℝ, 0<c ∧ failsOften B c) ∧
    ∀ d : ℝ, 0<d → ∃ B ⊆ A, B ≠ A ∧ input B ∧ value B=d := by
  have e : ∀ c, 0<c → ¬failsOften A c :=
    fun c b m => m ((t c b).mono fun _ y => y.not_gt)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨c,l,z⟩
    exact e c l (z A u)
  · intro g
    obtain ⟨c,l,z⟩ := g _ u
    exact e c l z
  · intro d g
    obtain ⟨B,s,w,p,h,j⟩ := strict_thinning u.1 u.2.1 (equivalent.mp t) d g
    exact ⟨_,s,w,⟨p,h,fun _ f => u.2.2 _ (s f)⟩,j⟩

#print axioms strict_thinning
#print axioms answers
end
end TP01.Reading
