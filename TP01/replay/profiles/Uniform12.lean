/- Passage from lower bounds at the cubic block endpoints to
a single counting function which works for all exponents. -/
import Cubic12
set_option autoImplicit false
open Filter Set
namespace TP01.Cubic
open Thin
noncomputable section

def allExponents (A : Set ℕ) := ∀ c : ℝ, 0 < c → largeFor c A

theorem prefix_mono (A : Set ℕ) {n m : ℕ} (h : n ≤ m) : cnt A n ≤ cnt A m :=
  Set.ncard_le_ncard (fun _ v => ⟨v.1,v.2.1,v.2.2.trans h⟩) ((finite_Icc 1 m).inter_of_right A)

theorem uniform {A : Set ℕ}
    (u : ∀ n, (2:ℝ)^(E n-Q n) ≤ (cnt A (14*M n) : ℝ)) :
    allExponents A := by
  intro c hc
  let d := min c 1
  have hd : 0 < d := lt_min hc one_pos
  have hd' : d ≤ 1 := min_le_right _ _
  obtain ⟨j,hj⟩ := exists_nat_gt (12/d)
  unfold largeFor
  apply eventually_atTop.mpr
  refine ⟨14*M j,fun N t => ?_⟩
  obtain ⟨n,r,hn,hN⟩ := bracket t
  have x : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := posM j; omega)
  have k : 12 ≤ (n+2:ℝ)*d := by
    apply (div_le_iff₀ hd).mp
    have y : (j:ℝ) ≤ n := by exact_mod_cast r
    linarith only [y,hj]
  have a : (N:ℝ) ≤ 14*(M (n+1):ℝ) := by exact_mod_cast hN.le
  refine (Real.rpow_le_rpow_of_exponent_le x (sub_le_sub_left (min_le_left c 1) 1)).trans ?_
  refine (Real.rpow_le_rpow (Nat.cast_nonneg N) a (sub_nonneg.mpr hd')).trans ?_
  exact (fits hd hd' k).trans ((u n).trans (Nat.cast_le.mpr (prefix_mono A hn)))

theorem from_counts {A : Set ℕ} {p : ℕ → ℕ}
    (l : ∀ n, 0<p n) (b : ∀ n, p n ≤ 2 ^ Q n)
    (q : ∀ n, 4 * (M n:ℝ) / p n - 1 ≤ (cnt A (14*M n) : ℝ)) :
    allExponents A :=
  uniform fun n => (count_bound (l n) (b n)).trans (q n)

theorem uniform_implies_good_size {A : Set ℕ} (u : allExponents A) :
    A.Infinite ∧ ample A root ∧ ¬finitePos A root := by
  have p := unbounded_ampleness (quarter (u _ (by norm_num)))
  exact ⟨infinite root_grows p.1,p⟩

#print axioms prefix_mono
#print axioms uniform
#print axioms from_counts
#print axioms uniform_implies_good_size
end
end TP01.Cubic
