/-
TP-01 W. Bridge the integer certificates to explicit real limits.
This file uses Mathlib only. The named FormalConjectures API is matched
in a separate final module after importing its locked definitions.
-/
import BaseCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Order.LiminfLimsup
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace TP01.Common
noncomputable section

def ratio (Y : Set ℕ) (n : ℕ) : ℝ := (hit Y n : ℝ) / n

theorem ratio_le (Y : Set ℕ) (n : ℕ) : ratio Y n ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact_mod_cast hit_le Y n

theorem ratio_nn (Y : Set ℕ) (n : ℕ) : 0 ≤ ratio Y n := by
  unfold ratio
  positivity

theorem dist_miss (Y : Set ℕ) {n : ℕ} (hn : 0<n) :
    dist (ratio Y n) 1 = (miss Y n : ℝ) / n := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (ratio_le Y n)),neg_sub,
    ratio,miss,Nat.cast_sub (hit_le Y n),sub_div,div_self np.ne']

theorem recip {ε : ℝ} (h : 0 < ε) : ∃ K : ℕ, 0 < (K : ℝ) ∧ 1/(K : ℝ)<ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  have kp := lt_trans (by positivity : (0:ℝ)<1/ε) hK
  refine ⟨K,kp,?_⟩
  rw [div_lt_iff₀ kp,mul_comm]
  exact (div_lt_iff₀ h).mp hK

theorem full_iff (Y : Set ℕ) :
    Full Y ↔ Tendsto (ratio Y) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro f ε hp
    obtain ⟨K,kp,small⟩ := recip hp
    obtain ⟨N,h⟩ := f K
    refine eventually_atTop.mpr ⟨max N 1,fun n hn => ?_⟩
    have np : 0<n := by omega
    rw [dist_miss Y np]
    apply lt_of_le_of_lt _ small
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr np) kp,one_mul,mul_comm]
    exact_mod_cast h n (le_of_max_le_left hn)
  · intro f K
    by_cases z : K=0
    · exact ⟨0,fun n _ => by simp [z]⟩
    have kp : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    obtain ⟨N,h⟩ := eventually_atTop.mp (f (1/K) (by positivity))
    refine ⟨max N 1,fun n hn => ?_⟩
    have np : 0<n := by omega
    have b := (h n (le_of_max_le_left hn)).le
    rw [dist_miss Y np,div_le_div_iff₀ (Nat.cast_pos.mpr np) kp,one_mul,mul_comm] at b
    exact_mod_cast b

theorem floor_ratio (Y : Set ℕ) {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ ratio Y n) : c ≤ liminf (ratio Y) atTop := by
  rw [liminf_eq]
  refine le_csSup ?_ ?_
  swap
  · exact h
  exact ⟨1,fun _ hx => hx.exists.choose_spec.trans (ratio_le _ _)⟩

theorem positive_iff (Y : Set ℕ) : Positive Y ↔ 0 < liminf (ratio Y) atTop := by
  constructor
  · rintro ⟨K,N,h⟩
    have kp : 0 < (K : ℝ) := by
      have hh := h (N+1) (by omega)
      have : K ≠ 0 := by intro ez;rw [ez,zero_mul] at hh;omega
      exact_mod_cast Nat.pos_of_ne_zero this
    apply (show (0:ℝ)<1/K by positivity).trans_le
    refine floor_ratio _ (eventually_atTop.mpr ⟨max N 1,fun n hn => ?_⟩)
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [ratio,div_le_div_iff₀ kp np,one_mul,mul_comm]
    exact_mod_cast h n (le_of_max_le_left hn)
  · intro pos
    obtain ⟨K,kp,small⟩ := recip pos
    have below : IsBoundedUnder (· ≥ ·) atTop (ratio Y) :=
      ⟨0,eventually_map.mpr (Eventually.of_forall (ratio_nn Y))⟩
    obtain ⟨N,h⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf small below)
    refine ⟨K,max N 1,fun n hn => ?_⟩
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have b := (h n (le_of_max_le_left hn)).le
    rw [ratio,div_le_div_iff₀ kp np,one_mul,mul_comm] at b
    exact_mod_cast b

theorem zero_iff (Y : Set ℕ) : Sparse Y ↔ liminf (ratio Y) atTop = 0 := by
  have : 0 ≤ liminf (ratio Y) atTop := floor_ratio Y (Eventually.of_forall (ratio_nn Y))
  rw [sparse_iff,positive_iff,not_lt]
  exact ⟨fun a => le_antisymm a this, fun e => e.le⟩

theorem pos_limit {Y : Set ℕ} {a : ℝ} (ha : 0 < a)
    (h : Tendsto (ratio Y) atTop (𝓝 a)) : 0 < liminf (ratio Y) atTop := by
  apply (half_pos ha).trans_le
  apply floor_ratio
  apply ((Metric.tendsto_nhds.mp h) (a/2) (half_pos ha)).mono
  intro n hn
  rw [Real.dist_eq,abs_lt] at hn
  linarith only [hn.1]

#print axioms dist_miss
#print axioms full_iff
#print axioms positive_iff
#print axioms zero_iff
#print axioms pos_limit
end
end TP01.Common
