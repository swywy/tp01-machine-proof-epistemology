/-
TP-01 125. A second route to the natural-density answer, independent
of the lower-density contraction. Only count_hit is used from Powers125.
-/
import Powers125
import Frequency
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace TP01.Powers125
open Gap Common

theorem pos_band {X : ℕ → Prop} {a : ℝ} (ha : 0<a)
    (h : Tendsto (ratio {x | X x}) atTop (𝓝 a)) : TightBand X := by
  obtain ⟨D,hd⟩ := exists_nat_gt (100/a)
  have dp : 0 < (D:ℝ) := (show (0:ℝ)<100/a by positivity).trans hd
  have big := (div_lt_iff₀ ha).mp hd
  let i := ⌊(D:ℝ)*a⌋₊
  have up : (D:ℝ)*a < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have down : (i:ℝ) ≤ (D:ℝ)*a := Nat.floor_le (by positivity)
  have lb : 99 < i := by
    have : (99:ℝ) < (i:ℝ) := by linarith only [big,up]
    exact_mod_cast this
  obtain ⟨N,hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (1/D) (by positivity))
  refine ⟨i-1,i+2,D,max N 1,Nat.cast_pos.mp dp,by omega,fun n g => ?_⟩
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have c := hn n (le_of_max_le_left g)
  rw [Real.dist_eq,abs_lt] at c
  have l := mul_lt_mul_of_pos_left c.1 dp
  have u := mul_lt_mul_of_pos_left c.2 dp
  have eq : (D:ℝ)*(1/D) = 1 := by rw [← mul_div_assoc,mul_one,div_self dp.ne']
  have l1 : ((i-1:ℕ):ℝ) < D*ratio {x | X x} n := by
    rw [Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one]
    linarith only [l,eq,down]
  have h1 : (D:ℝ)*ratio {x | X x} n < ((i+2:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [u,eq,up]
  rw [ratio,←mul_div_assoc,lt_div_iff₀ np] at l1
  rw [ratio,←mul_div_assoc,div_lt_iff₀ np] at h1
  rw [count_hit]
  exact ⟨by exact_mod_cast l1.le,by exact_mod_cast h1.le⟩

theorem no_natural_from_gaps {X : ℕ → Prop} (g : HasGaps X) :
    ¬ ∃ a : ℝ, 0 < a ∧ Tendsto (ratio {x | X x}) atTop (𝓝 a) := by
  rintro ⟨a,ha,h⟩
  exact band_impossible g (pos_band ha h)

theorem natural_answer (s : ℕ) :
    ¬ ∃ a : ℝ, 0 < a ∧ Tendsto (ratio {x | Gap.sums s x}) atTop (𝓝 a) :=
  no_natural_from_gaps (all_gaps s)

#print axioms pos_band
#print axioms no_natural_from_gaps
#print axioms natural_answer
end TP01.Powers125
