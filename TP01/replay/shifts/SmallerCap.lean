/- A tighter prefix bound from the actual jump inequality.
The divisor at shift zero is handled separately. -/
import ShiftRate
import Bound26
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical
namespace TP01.Shift
open Common
noncomputable section

theorem mass_mono {A B : Set ℕ} (g : A ⊆ B) (n : ℕ) : mass A n ≤ mass B n := by
  unfold mass
  exact Nat.cast_le.mpr (Finset.card_le_card (by
    intro x t
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp t).1,g (Finset.mem_filter.mp t).2⟩))

theorem mass_pair {A B C : Set ℕ} (g : A ⊆ B ∪ C) (n : ℕ) :
    mass A n ≤ mass B n + mass C n := by
  refine (mass_mono g n).trans ?_
  let f := fun D : Set ℕ => (Finset.Icc 1 n).filter (·∈D)
  have q : f (B ∪ C) = f B ∪ f C := by
    ext x
    simp only [f,Finset.mem_filter,Set.mem_union,Finset.mem_union,and_or_left]
  change ((f (B ∪ C)).card:ℝ) ≤ ((f B).card:ℝ)+((f C).card:ℝ)
  rw [q,←Nat.cast_add]
  exact Nat.cast_le.mpr (Finset.card_union_le _ _)

theorem old {j k : ℕ} (h : K_j j < k) (n : ℕ) :
    mass (first k j) n ≤ (n:ℝ)*(S_j j/k) := by
  unfold first mass
  rw [bUnion_block_multiples_A_eq_sigma]
  have u := filter_bUnion_le_sum_card ((Finset.Icc 1 j).sigma A_j) (fun p => M_val (p.snd+k)) n
  refine (u.trans (sum_filter_M_val_le k j n h)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,sigma_A_j_card]
  ring

theorem cost {j k : ℕ} (h : K_j j < k) :
    (S_j j:ℝ)/k + residual (j+1) ≤ residual j := by
  have u : 10^(j+1) * S_j j ≤ K_j j := by
    rcases eq_zero_or_pos j with rfl|g
    · have w : S_j 0 = 0 := rfl
      rw [w,mul_zero];omega
    · exact (step_valid j g).2.2.2.2.2.1
  have v : (10:ℝ)^(j+1) * (S_j j:ℝ) ≤ k := by exact_mod_cast u.trans h.le
  have x : (0:ℝ)<k := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have z : (S_j j:ℝ)/k ≤ 1/10^(j+1) := by
    rw [div_le_div_iff₀ x (by positivity)]
    linarith only [v]
  rw [add_comm]
  exact (add_le_add (le_refl _) z).trans_eq (telescopes j)

theorem split_mass {j k : ℕ} (h : K_j j < k) (q : k ≤ K_j (j+1)) (n : ℕ) :
    mass (mult seqA k) n ≤ (n:ℝ)*(1/5+((S_j j:ℝ)/k + residual (j+1))) := by
  have r := (Finset.card_le_card (union_split n k j)).trans (card_union_three_le _ _ _)
  have s : mass (⋃ i ≥ 1, block_multiples_A i k) n ≤
      mass (first k j) n + mass (block_multiples_A (j+1) k) n + mass (rest k (j+1)) n := by
    unfold mass first rest
    exact_mod_cast r
  refine ((mass_mono (seqA_multiples_subset k) n).trans s).trans ?_
  have g : mass (block_multiples_A (j+1) k) n ≤ (n:ℝ)*(1/5) :=
    card_current_block_bound k (j+1) n (by omega)
  linarith only [old h n,g,tail_mass q n]

theorem cap (k n : ℕ) :
    mass (mult seqA k) n ≤ (n:ℝ)*(19/90) := by
  rcases eq_zero_or_pos k with rfl|u
  · refine ((mass_mono (seqA_multiples_subset 0) n).trans (card_all_blocks_zero n)).trans ?_
    exact mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)
  obtain ⟨j,h,q⟩ := exists_j1 k u
  refine (split_mass h q n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rcases eq_zero_or_pos j with rfl|g
  · have w : S_j 0 = 0 := rfl
    rw [w,residual]
    norm_num
  · have v : residual j ≤ 1/90 := by
      unfold residual
      have t : (10:ℝ) ≤ 10^j := le_trans (by norm_num : (10:ℝ)≤10^1)
        (pow_le_pow_right₀ (by norm_num) g)
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith only [cost h,v]

theorem superior {S : Set ℕ} {c : ℝ} (t : ∀ n : ℕ, mass S n ≤ n*c) :
    S.upperDensity ≤ c := by
  simpa only [Set.upperDensity,Set.partialDensity,Set.inter_univ,Set.univ_inter,Nat.ncard_Iio]
    using TP01.Replay.from_all_counts S c t

theorem strong (k : ℕ) : density k ≤ 19/90 := by
  rw [←(extremes k).2]
  exact superior (cap k)

#print axioms mass_mono
#print axioms mass_pair
#print axioms old
#print axioms cost
#print axioms split_mass
#print axioms cap
#print axioms superior
#print axioms strong
end
end TP01.Shift
