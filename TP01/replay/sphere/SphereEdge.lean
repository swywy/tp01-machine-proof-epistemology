/- Exact exponent cut of the actual sphere recipe. The same proof
covers every sufficiently full radius on every block. -/
import FourthMargin
import SphereLegal
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed Thin Range
noncomputable section
variable {m : ℕ} {p R K : ℕ → ℕ} {d : ℝ}

theorem Plan.pay (t : Plan m p R K) {i N : ℕ} (e : 0≤1-d)
    (h : (Sphere.toll i:ℝ)+(nextExp i:ℝ)*(1-d) ≤ (dim i:ℝ)*theta m)
    (l : top m p i ≤ N) (u : N < top m p (i+1)) :
    (N:ℝ)^(1-d) ≤ (cnt (body m p R K) N:ℝ) := by
  have b : (1:ℝ) ≤ radix m := by exact_mod_cast le_trans (by decide : 1≤4) t.base
  have g : (0:ℝ) < radix m := one_pos.trans_le b
  have w : (N:ℝ) ≤ (radix m:ℝ)^nextExp i := by
    exact_mod_cast u.le.trans (t.upper _)
  have k : (den m (dim i):ℝ) ≤ (radix m:ℝ)^Sphere.toll i := by exact_mod_cast t.toll i
  have y : (den m (dim i):ℝ)*(N:ℝ)^(1-d) ≤ (m:ℝ)^dim i := by
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) w e
    have a := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) (1-d)
    have bb := pow_nonneg g.le (Sphere.toll i)
    refine (mul_le_mul k hh a bb).trans ?_
    rw [←Real.rpow_natCast_mul g.le,←Real.rpow_natCast,
        ←Real.rpow_add g,←radix_power t.digits,←Real.rpow_natCast_mul g.le]
    exact Real.rpow_le_rpow_of_exponent_le b h
  have z : 0 < den m (dim i) := by unfold den;omega
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<den m (dim i) by exact_mod_cast z)
  exact y.trans (by exact_mod_cast t.count l)

theorem Plan.large (t : Plan m p R K) (h : 1-theta m < d) (s : d≤1) :
    largeFor d (body m p R K) := by
  have v := sub_nonneg.mpr s
  have q : 1-d < theta m := by linarith
  obtain ⟨j,k⟩ := eventually_atTop.mp (margin q v (theta_range t.digits).2)
  filter_upwards [eventually_ge_atTop (top m p j)] with N w
  obtain ⟨i,g,l,u⟩ := Quadratic.bracket _ t.rising w
  exact t.pay v (k i g) l u

theorem Plan.wins (t : Plan m p R K) (h : 1-theta m < d) :
    largeFor d (body m p R K) ∧ Tendsto (rel (body m p R K) (weight d)) atTop atTop := by
  obtain ⟨c,r,g⟩ := exists_between (lt_min h
    (show 1-theta m < 1 by linarith only [(theta_range t.digits).1]))
  have u := t.large r (lt_of_lt_of_le g (min_le_right _ _)).le
  have v := lt_of_lt_of_le g (min_le_left _ _)
  exact ⟨up v.le u,dominates v u⟩

theorem Plan.loses (t : Plan m p R K) (h : d ≤ 1-theta m) :
    ¬largeFor d (body m p R K) ∧
    Tendsto (rel (body m p R K) (weight d)) atTop (nhds 0) :=
  ⟨(at_edge t.digits t.shifts (subset m p R K) h).1,
   vanishes t.digits t.shifts (subset m p R K) h⟩

theorem Plan.exact (t : Plan m p R K) (d : ℝ) :
    largeFor d (body m p R K) ↔ 1-theta m < d :=
  ⟨fun u => lt_of_not_ge fun w => (t.loses w).1 u, fun h => (t.wins h).1⟩

theorem Plan.unified (t : Plan m p R K) :
    Reading.strict (body m p R K) ∧
    (∀ x∈body m p R K,0<x) ∧
    (∀ d, largeFor d (body m p R K) ↔ 1-theta m < d) ∧
    ¬Cubic.allExponents (body m p R K) := by
  refine ⟨t.legal,fun _ => t.pos,t.exact,fun w => ?_⟩
  exact (t.loses (d:=1-theta m) le_rfl).1 (w _ (sub_pos.mpr (theta_range t.digits).2))

#print axioms Plan.pay
#print axioms Plan.large
#print axioms Plan.wins
#print axioms Plan.loses
#print axioms Plan.exact
#print axioms Plan.unified
end
end TP01.Sphere
