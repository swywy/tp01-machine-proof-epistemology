/- The numerical liminf is fixed. Whether this very bound eventually
holds is equivalent to the stream being eventually silent. -/
import Window
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

namespace Window
variable {A : Set ℕ} {p : ℝ} {m : ℕ} (w : Window A p m)

theorem cap (b : Stream) (q : ℝ) (u : answer (w.B b) q) : q ≤ p := by
  apply cap_target (A:=A) (one_pos.trans w.pos) w.R
  filter_upwards [u, root_grows.eventually_gt_atTop 0] with n t r
  exact (le_div_iff₀ r).mpr (((le_div_iff₀ r).mp t).trans (w.whole b n).1)

theorem approach (b : Stream) (q : ℝ) (u : q<p) : answer (w.B b) q := by
  filter_upwards [eventually_ge_atTop w.R,root_grows.eventually_gt_atTop
    (((w.R+2:ℕ):ℝ)/(p-q))] with n t a
  apply (le_div_iff₀ (Strip.root_positive (show 0<n by have := w.posR; omega))).mpr
  have r := (div_lt_iff₀ (sub_pos.mpr u)).mp a
  have y := w.partial_count b t
  have d : (w.grid.loss b n:ℝ) ≤ ((w.R+2:ℕ):ℝ) := Nat.cast_le.mpr (w.grid.bounds b n).2.1
  linarith only [y,r,d]

theorem fixed (b : Stream) : ¬escapes (w.B b) ∧ value (w.B b)=p :=
  specify (w.cap b) (w.approach b)

theorem other (b : Stream) {q : ℝ} (h : q ≠ p) : answer (w.B b) q ↔ q<p :=
  ⟨fun a => lt_of_le_of_ne (w.cap b q a) h,w.approach b q⟩

theorem fail_at (b : Stream) (i : ℕ) (s : b i) :
    ¬p ≤ rel (w.B b) root (w.grid.J i) := by
  intro e
  have u := w.grid.late i
  have a := (le_div_iff₀ (Strip.root_positive (show 0 < w.grid.J i by omega))).mp e
  have t := w.grid.budget b (w.grid.J i)
  rw [w.grid.active b s] at t
  have t' : (cnt (w.B b) (w.grid.J i):ℝ)+((w.R+2:ℕ):ℝ)=
      (cnt (patched A p w.R) (w.grid.J i):ℝ) := by rw [←Nat.cast_add,t]
  linarith only [a,w.closeAt i,t']

theorem endpoint (b : Stream) :
    answer (w.B b) p ↔ ∀ᶠ i in atTop, ¬b i := by
  constructor
  · intro a
    obtain ⟨N,t⟩ := eventually_atTop.mp a
    filter_upwards [eventually_ge_atTop N] with i v
    have h := w.grid.late i
    exact fun s => (w.fail_at b i s) (t _ (by omega))
  · intro a
    filter_upwards [w.grid.settles b a,eventually_ge_atTop w.R] with n u t
    have h := w.grid.budget b n
    rw [u,Nat.add_zero] at h
    unfold rel
    rw [h]
    exact w.lower _ t

#print axioms cap
#print axioms approach
#print axioms fixed
#print axioms other
#print axioms fail_at
#print axioms endpoint
end Window

end
end TP01.Size.Edge
