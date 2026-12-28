/- A sharp improvement a(N) = o(N^theta), independent of any
registration of the translated blocks. -/
import SmallTail
set_option autoImplicit false
open Set Filter
namespace TP01.Printed
open Thin Cubic Range
noncomputable section
variable {m : ℕ} {p D : ℕ → ℕ} {R : ℕ → ℤ} {A : Set ℕ}

theorem fading (a : 2≤m) (v : Shifts p R) (u : A ⊆ future m p D R 0)
    {w : ℝ} (q : 0<w) :
    ∀ᶠ N in atTop, (cnt A N:ℝ) < w*(N:ℝ)^theta m := by
  have t : 1<(m:ℝ) := by exact_mod_cast a
  let C : ℝ := 2 * radix m * m
  have y := half_pos q
  obtain ⟨s,g⟩ := pow_unbounded_of_one_lt (C/(w/2)) t
  obtain ⟨B,b⟩ := separate u (radix m^s)
  have z : Tendsto (fun n : ℕ => (n:ℝ)^(theta m)) atTop atTop :=
    (tendsto_rpow_atTop (theta_range a).1).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (radix m^s),z.eventually_gt_atTop ((B:ℝ)/(w/2))] with n l e
  let E := future m p D R (radix m^s)
  have r : (cnt E n:ℝ) ≤ w/2 * (n:ℝ)^theta m := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(m:ℝ)^s by positivity)
    rw [←mul_assoc]
    exact (small_tail a v D s l).trans
      (mul_le_mul_of_nonneg_right ((div_lt_iff₀ y).mp g).le (by positivity))
  have h : (cnt A n:ℝ) ≤ B+(cnt E n:ℝ) := by exact_mod_cast b n
  linarith only [(div_lt_iff₀ y).mp e,r,h]

theorem vanishes (a : 2≤m) (v : Shifts p R) (u : A ⊆ future m p D R 0)
    {d : ℝ} (g : d ≤ 1-theta m) : Tendsto (rel A (weight d)) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l e
    exact Eventually.of_forall fun n => e.trans_le (by unfold rel weight; positivity)
  · intro w q
    filter_upwards [fading a v u q,eventually_ge_atTop (1:ℕ)] with n y b
    have l : (1:ℝ)≤n := by exact_mod_cast b
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos (one_pos.trans_le l) (1-d))).mpr
    exact y.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le l (by linarith only [g])) q.le)

theorem at_edge (a : 2≤m) (v : Shifts p R) (u : A ⊆ future m p D R 0)
    {d : ℝ} (g : d ≤ 1-theta m) :
    ¬largeFor d A ∧ ¬ample A (weight d) ∧ ¬finitePos A (weight d) := by
  have y : ¬ample A (weight d) := by
    rintro ⟨w,q,t⟩
    obtain ⟨_,f,l⟩ := (t.and ((vanishes a v u g).eventually (gt_mem_nhds q))).exists
    exact l.not_ge f
  exact ⟨fun h => y ⟨1,one_pos,lower_test.mp h⟩,y,fun b => y (eventual_of_real b)⟩

#print axioms fading
#print axioms vanishes
#print axioms at_edge
end
end TP01.Printed
