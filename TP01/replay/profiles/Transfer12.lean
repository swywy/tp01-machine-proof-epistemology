/-
Witness transfer for hereditary predicates and the actual normalization
in the first two parts of #12. The divergence premise can be obtained
from one fixed exponent, without a single set for all exponents.
-/
import CountLimit
set_option autoImplicit false
open Filter Set
namespace TP01.Thin

def P (A : Set ℕ) := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b+c → a<b → a<c → b=c

theorem hereditary {A B : Set ℕ} (p : P A) (s : B ⊆ A) (g : B.Infinite) :
    P B := ⟨g,fun a u b v c t => p.2 a (s u) b (s v) c (s t)⟩

theorem exact_infinite {A : Set ℕ} (p : P A)
    (h : Tendsto (rel A root) atTop atTop) (d : ℝ) (pos : 0 < d) :
    ∃ B ⊆ A, P B ∧ liminf (rel B root) atTop = d := by
  have t := exact_liminf root_grows root_mono pos (h.eventually_ge_atTop d)
  have z : 0 < liminf (rel (select A (demand root d)) root) atTop := pos.trans_eq t.symm
  exact ⟨_,subset A _,hereditary p (subset A _) (infinite root_grows (eventual_of_real z)),t⟩

theorem distinct {A B : Set ℕ} (h : Tendsto (rel A root) atTop atTop)
    (p : finitePos B root) : A ≠ B := by
  rintro rfl
  exact (unbounded_ampleness h).2 p

theorem existential :
    (∃ A, P A ∧ ample A root) ↔ (∃ A, P A ∧ finitePos A root) := by
  constructor
  · rintro ⟨A,p,h⟩
    obtain ⟨B,s,v,w⟩ := root_transfer.mp h
    exact ⟨B,hereditary p s v,w⟩
  · rintro ⟨A,p,h⟩
    exact ⟨A,p,eventual_of_real h⟩

theorem divergence_of_growth {A : Set ℕ} {b : ℕ → ℝ}
    (bh : Tendsto b atTop atTop)
    (h : ∀ᶠ n in atTop, b n * root n ≤ (cnt A n : ℝ)) :
    Tendsto (rel A root) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [h,bh.eventually_ge_atTop k,root_grows.eventually_gt_atTop 0] with n u v t
  exact (le_div_iff₀ t).mpr ((mul_le_mul_of_nonneg_right v t.le).trans u)

theorem same_or_changed {A : Set ℕ} (p : P A) (h : Tendsto (rel A root) atTop atTop) :
    ample A root ∧ ¬finitePos A root ∧
      ∀ d > (0:ℝ), ∃ B ⊆ A, B≠A ∧ P B ∧ liminf (rel B root) atTop=d := by
  obtain ⟨u,v⟩ := unbounded_ampleness h
  refine ⟨u,v,fun d g => ?_⟩
  obtain ⟨B,s,w,e⟩ := exact_infinite p h d g
  have f : finitePos B root := g.trans_eq e.symm
  exact ⟨B,s,(distinct h f).symm,w,e⟩

#print axioms hereditary
#print axioms exact_infinite
#print axioms distinct
#print axioms existential
#print axioms divergence_of_growth
#print axioms same_or_changed
end TP01.Thin
