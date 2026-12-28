/- Periodic approximation from below, with a quantitative enclosure. -/
import PeriodRate
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace TP01.Shift
open Common
noncomputable section
variable {S T : Set ℕ} {P : ℕ} {a e : ℝ}

def value (S : Set ℕ) := liminf (ratio S) atTop

structure Near (S T : Set ℕ) (P : ℕ) (e : ℝ) : Prop where
  pos : 0<P
  cycle : repeats T P
  incl : T ⊆ S
  spill : ∀ n : ℕ, (hit S n:ℝ) ≤ hit T n + n*e + 1

theorem lower (S : Set ℕ) (v : a<value S) : ∀ᶠ n in atTop, a<ratio S n :=
  eventually_lt_of_lt_liminf v
    ⟨0,eventually_map.mpr (Eventually.of_forall (ratio_nn S))⟩

theorem Near.floor (t : Near S T P e) : ratio T P ≤ value S := by
  by_contra! h
  obtain ⟨x,l,g⟩ := exists_between h
  apply l.not_ge
  apply floor_ratio
  filter_upwards [(period_rate t.cycle t.pos).eventually (lt_mem_nhds g)] with n b
  have w : hit T n ≤ hit S n := ncard_le_ncard (inter_subset_inter_left _ t.incl)
    ((finite_Iio n).inter_of_right S)
  exact b.le.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr w) (Nat.cast_nonneg _))

theorem Near.upper (t : Near S T P e) (h : ratio T P + e < a) :
    ∀ᶠ n in atTop, ratio S n < a := by
  obtain ⟨x,l,g⟩ := exists_between (show ratio T P < a-e by linarith)
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / (a-e-x))
  filter_upwards [eventually_ge_atTop j,
    (period_rate t.cycle t.pos).eventually (gt_mem_nhds l)] with n u v
  have y := hj.trans_le (Nat.cast_le.mpr u)
  have p : 0<a-e-x := sub_pos.mpr g
  have z : (0:ℝ)<n := (by positivity : (0:ℝ)<1/(a-e-x)).trans y
  have b := (div_lt_iff₀ z).mp v
  rw [ratio,div_lt_iff₀ z]
  linarith only [t.spill n,(div_lt_iff₀ p).mp y,b]

theorem Near.encloses (t : Near S T P e) :
    ratio T P ≤ value S ∧ value S ≤ ratio T P+e := by
  refine ⟨t.floor,?_⟩
  by_contra! h
  obtain ⟨x,l,g⟩ := exists_between h
  obtain ⟨n,v,w⟩ := ((lower S g).and (t.upper l)).exists
  exact w.not_ge v.le

theorem approximate (h : ∀ a : ℝ, 0<a → ∃ T P e, Near S T P e ∧ e<a) :
    Tendsto (ratio S) atTop (𝓝 (value S)) := by
  apply tendsto_order.mpr
  refine ⟨fun _ => lower S,?_⟩
  intro a y
  obtain ⟨T,P,e,t,u⟩ := h _ (sub_pos.mpr y)
  exact t.upper (by linarith only [t.floor,u])

#print axioms lower
#print axioms Near.floor
#print axioms Near.upper
#print axioms Near.encloses
#print axioms approximate
end
end TP01.Shift
