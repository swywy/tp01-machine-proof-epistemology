/- Positive-count certificates and the [0,n) convention. -/
import ByPeriods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
open Set Filter
open scoped Topology Classical
namespace TP01.Shift
open Common
noncomputable section
variable {S T E : Set ℕ} {P : ℕ} {a e : ℝ}

def mass (S : Set ℕ) (n : ℕ) := (((Finset.Icc 1 n).filter (· ∈ S)).card : ℝ)

theorem add_error (h : S ⊆ T ∪ E) (n : ℕ) :
    (hit S n:ℝ) ≤ hit T n + mass E n + 1 := by
  let F := (Finset.Icc 1 n).filter (·∈E)
  have u : S ∩ Iio n ⊆ insert 0 ((T ∩ Iio n) ∪ (F : Set ℕ)) := by
    rintro x ⟨v,w⟩
    by_cases g : x=0
    · exact .inl g
    refine .inr ?_
    rcases h v with z|z
    · exact .inl ⟨z,w⟩
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,w.le⟩,z⟩)
  have f := ((finite_Iio n).inter_of_right T).union F.finite_toSet
  have y := (ncard_le_ncard u (f.insert 0)).trans (ncard_insert_le _ _)
  have g := y.trans (Nat.add_le_add_right (ncard_union_le _ _) _)
  rw [ncard_coe_finset] at g
  unfold mass hit
  exact_mod_cast g

theorem from_tail (p : 0<P) (u : repeats T P) (t : T ⊆ S) (h : S ⊆ T ∪ E)
    (w : ∀ n : ℕ, mass E n ≤ n*e) : Near S T P e := by
  refine ⟨p,u,t,?_⟩
  intro n
  exact (add_error h n).trans (by linarith only [w n])

def residual (j : ℕ) : ℝ := 1/(9*10^j)

theorem telescopes (j : ℕ) :
    residual (j+1) + 1/10^(j+1) = residual j := by
  unfold residual
  rw [pow_succ]
  field_simp
  ring

theorem beyond {j n : ℕ} (v : j≤n) :
    (∑ i ∈ Finset.Icc (j+1) n, (1:ℝ)/10^i)+residual n = residual j := by
  induction n, v using Nat.le_induction with
  | base => simp
  | succ n g ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ g),add_assoc,add_comm _ (residual (n+1)),
        telescopes]
    exact ih

theorem summation (j n : ℕ) :
    ∑ i ∈ Finset.Icc (j+1) n, (1:ℝ)/10^i ≤ residual j := by
  rcases lt_or_ge n j with t|t
  · rw [Finset.Icc_eq_empty (by omega),Finset.sum_empty]
    unfold residual
    positivity
  · exact le_trans (le_add_of_nonneg_right (by unfold residual;positivity : 0≤residual n))
      (beyond t).le

theorem decays {e : ℝ} (v : 0<e) : ∃ j, ∀ n ≥ j, residual n < e := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (1/e) (by norm_num : (1:ℝ)<10)
  refine ⟨j,fun n b => ?_⟩
  unfold residual
  rw [div_lt_iff₀ (by positivity)]
  have w := (div_lt_iff₀ v).mp (h.trans_le
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) b))
  linarith only [w]

#print axioms add_error
#print axioms from_tail
#print axioms telescopes
#print axioms beyond
#print axioms summation
#print axioms decays
end
end TP01.Shift
