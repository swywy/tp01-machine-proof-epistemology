/-
In Mathlib's conditionally complete real order, positivity of liminf
has an additional cofinal upper test, even for positive sequences.
-/
import CountLimit
set_option autoImplicit false
open Set Filter
namespace TP01.Thin

theorem positive_real_iff {g : ℕ → ℝ} :
    (0 < liminf g atTop) ↔
    (∃ p > (0 : ℝ), ∀ᶠ n in atTop, p ≤ g n) ∧
    (∃ C : ℝ, ∃ᶠ n in atTop, g n ≤ C) := by
  let S := {p : ℝ | ∀ᶠ n in atTop, p ≤ g n}
  constructor
  · intro h
    refine ⟨eventual_of_real h,?_⟩
    have b : BddAbove S := by
      by_contra no
      rw [liminf_eq, Real.sSup_of_not_bddAbove no] at h
      exact (lt_irrefl _ h)
    obtain ⟨C,u⟩ := b
    refine ⟨C+1,fun v => ?_⟩
    have t : C+1∈S := v.mono fun n w => (lt_of_not_ge w).le
    exact (lt_add_one _).not_ge (u t)
  · rintro ⟨⟨p,hp,h⟩,C,u⟩
    have t : BddAbove S := by
      refine ⟨C, fun c hc => ?_⟩
      obtain ⟨_,v,w⟩ := (u.and_eventually hc).exists
      exact w.trans v
    rw [liminf_eq]
    exact hp.trans_le (le_csSup t h)

theorem bounded_returns {g : ℕ → ℝ} :
    (∃ C : ℝ, ∃ᶠ n in atTop, g n ≤ C) ↔ ¬ Tendsto g atTop atTop := by
  constructor
  · rintro ⟨C,h⟩ t
    exact h (t.eventually_gt_atTop C |>.mono fun _ h => h.not_ge)
  · intro h
    by_contra v
    apply h
    apply tendsto_atTop.mpr
    intro k
    have w : ¬∃ᶠ n in atTop, g n ≤ k := fun u => v ⟨k,u⟩
    have e := not_frequently.mp w
    exact e.mono fun _ u => (lt_of_not_ge u).le

theorem fixed_iff {A : Set ℕ} {w : ℕ → ℝ} :
    finitePos A w ↔ ample A w ∧ ¬ Tendsto (rel A w) atTop atTop := by
  unfold finitePos ample
  rw [positive_real_iff, bounded_returns]

#print axioms positive_real_iff
#print axioms bounded_returns
#print axioms fixed_iff
end TP01.Thin
