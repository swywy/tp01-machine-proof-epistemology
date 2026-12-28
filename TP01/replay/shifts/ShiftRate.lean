/- All shifts of this specific construction have a natural density.
Every prefix ending after the shift is controlled has an error interval. -/
import ShiftedBlocks
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical Topology
namespace TP01.Shift
open Common
noncomputable section

theorem jumps : StrictMono K_j := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (step_valid (i+1) (by omega)).2.2.2.2.2.2.1

theorem tail_mass {k i : ℕ} (h : k ≤ K_j i) (n : ℕ) :
    mass (rest k i) n ≤ (n:ℝ)*residual i := by
  refine (filter_Union_ge_le_sum n (i+1) k (by omega)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (summation i (max (i+1) n))
    (Nat.cast_nonneg n))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j y
  have l := (Finset.mem_Icc.mp y).1
  have t := h.trans (K_j_mono (show i ≤ j-1 by omega))
  exact (card_future_blocks_bound k j n (by omega) t).trans_eq (by ring)

theorem close {k i : ℕ} (h : k ≤ K_j i) :
    Near (mult seqA k) (first k i) (cycle k i) (residual i) :=
  from_tail (nonzero k i) (periodic k i) (included k i) (covered k i) (tail_mass h)

def density (k : ℕ) := value (mult seqA k)
def prefixRate (k i : ℕ) := ratio (first k i) (cycle k i)

theorem interval {k i : ℕ} (h : k ≤ K_j i) :
    prefixRate k i ≤ density k ∧ density k ≤ prefixRate k i + 1/(9*10^i) :=
  (close h).encloses

theorem converges (k : ℕ) :
    Tendsto (ratio (mult seqA k)) atTop (𝓝 (density k)) := by
  apply approximate
  intro e y
  obtain ⟨i,w⟩ := decays y
  have t := le_trans (le_max_left k i) (jumps.id_le (max k i))
  exact ⟨_,_,_,close t,w _ (le_max_right _ _)⟩

theorem natural (k : ℕ) : (mult seqA k).HasDensity (density k) := by
  simpa only [Set.HasDensity,Set.partialDensity,Set.inter_univ,Set.univ_inter,
     Nat.ncard_Iio,ratio,hit] using converges k

theorem extremes (k : ℕ) :
    (mult seqA k).lowerDensity = density k ∧ (mult seqA k).upperDensity = density k :=
  ⟨Tendsto.liminf_eq (natural k),Tendsto.limsup_eq (natural k)⟩

#print axioms jumps
#print axioms tail_mass
#print axioms close
#print axioms interval
#print axioms converges
#print axioms natural
#print axioms extremes
end
end TP01.Shift
