/- The 1975 statement counts strictly below X. Compare real X with
the natural closed intervals of the formal release. Slack in the
exponent matters, and is available when all positive exponents pass. -/
import Probes12
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range
noncomputable section
variable {A : Set ℕ} {x c d : ℝ} {n : ℕ}

def before (A : Set ℕ) (x : ℝ) := {j ∈ A | 1≤j ∧ (j:ℝ)<x}
def realTest (A : Set ℕ) (c : ℝ) :=
  ∀ᶠ x : ℝ in atTop, x^(1-c) ≤ ((before A x).ncard:ℝ)
def allReal (A : Set ℕ) := ∀ c : ℝ, 0<c → realTest A c

theorem before_finite (A : Set ℕ) (x : ℝ) : (before A x).Finite := by
  obtain ⟨j,h⟩ := exists_nat_gt x
  exact (finite_Icc 1 j).subset (fun _ y => ⟨y.2.1,by exact_mod_cast (y.2.2.trans h).le⟩)

theorem right (h : realTest A c) : largeFor c A := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with j t
  refine t.trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((finite_Icc 1 j).inter_of_right A)))
  exact fun _ g => ⟨g.1,g.2.1,by exact_mod_cast g.2.2.le⟩

theorem comparison (h : 1≤n) (g : x≤2*n) (r : (n:ℝ)<x) (u : 0<c) (s : c≤1) :
    x^(1-c) ≤ 2 * (n:ℝ)^(1-c) := by
  have b : (1:ℝ)≤n := by exact_mod_cast h
  have t : (2:ℝ)^(1-c) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show 1-c≤1 by linarith only [u])
  refine (Real.rpow_le_rpow (by linarith only [b,r]) g (sub_nonneg.mpr s)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right t (by positivity)

theorem left (h : largeFor d A) (u : 0<c) (s : c≤1) (l : d<c) : realTest A c := by
  obtain ⟨K,v⟩ := eventually_atTop.mp ((dominates l h).eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop ((K:ℝ)+4)] with x t
  let n := ⌊x⌋₊-1
  have f : 2 ≤ ⌊x⌋₊ :=
    Nat.le_floor (by push_cast; linarith only [t,Nat.cast_nonneg (α:=ℝ) K])
  have j : (n:ℝ) + 1 = ⌊x⌋₊ := by
    exact_mod_cast (show n+1=⌊x⌋₊ by unfold n; omega)
  have r := Nat.floor_le (show 0≤x by linarith only [t,Nat.cast_nonneg (α:=ℝ) K])
  have g := Nat.lt_floor_add_one x
  have y : (n:ℝ) < x := by linarith only [r,j]
  have z : K ≤ n := by exact_mod_cast (show (K:ℝ)≤n by linarith only [t,g,j])
  have a : 1≤n := by unfold n; omega
  have w : x ≤ 2*n := by linarith only [t,g,j,Nat.cast_nonneg (α:=ℝ) K]
  have k : A ∩ Icc 1 n ⊆ before A x :=
    fun _ e => ⟨e.1,e.2.1,(Nat.cast_le.mpr e.2.2).trans_lt y⟩
  have p : 0<weight c n := Real.rpow_pos_of_pos (by exact_mod_cast a) _
  exact (comparison a w y u s).trans (((le_div_iff₀ p).mp (v _ z)).trans
    (Nat.cast_le.mpr (Set.ncard_le_ncard k (before_finite A x))))

theorem equivalent : allReal A ↔ allExponents A := by
  refine ⟨fun h c g => right (h _ g),fun u c v => ?_⟩
  let d := min c 1
  have q : 0<d := lt_min v one_pos
  have t := left (u (d/2) (half_pos q)) q (min_le_right _ _) (half_lt_self q)
  filter_upwards [t,eventually_ge_atTop (1:ℝ)] with x b w
  exact (Real.rpow_le_rpow_of_exponent_le w (sub_le_sub_left (min_le_left c 1) 1)).trans b

#print axioms before_finite
#print axioms right
#print axioms comparison
#print axioms left
#print axioms equivalent
end
end TP01.Reading
