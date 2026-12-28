/- Exact separation at zero, with a common strict bound on positive
shifts. Convergence has been added so that all three senses of density
coincide for both examples. -/
import SmallerCap
import ShiftWhen
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical Topology
namespace TP01.Shift
open Common
noncomputable section

theorem joined {S : Set ℕ} {P : ℕ} (h : repeats S P) (d : ℕ) :
    repeats (S ∪ M_val d) (d*P) := by
  have step (x r : ℕ) : (x+r*P∈S ↔ x∈S) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.succ_mul,←Nat.add_assoc,h _,ih]
  intro n
  rw [mem_union,mem_union,step,mem_val,mem_val,Nat.dvd_add_left (dvd_mul_right d P)]

theorem aug_natural (k : ℕ) :
    (mult augmented k).HasDensity (value (mult augmented k)) := by
  rw [aug_union]
  have u : Tendsto (ratio (mult seqA k ∪ M_val (1+k))) atTop
      (𝓝 (value (mult seqA k ∪ M_val (1+k)))) := by
    apply approximate
    intro e g
    obtain ⟨j,w⟩ := decays g
    let i := max k j
    have l : k ≤ K_j i := le_trans (le_max_left _ _) (jumps.id_le i)
    refine ⟨_,_,_,from_tail (Nat.mul_pos (by omega : 0<1+k) (nonzero k i))
      (joined (periodic k i) (1+k)) (union_subset_union (included k i) (Subset.refl _))
      ?_ (tail_mass l),w i (le_max_right _ _)⟩
    rintro n (y|y)
    · rcases covered k i y with v|v
      · exact .inl (.inl v)
      · exact .inr v
    · exact .inl (.inr y)
  simpa only [Set.HasDensity,Set.partialDensity,Set.inter_univ,Set.univ_inter,
     Nat.ncard_Iio,ratio,hit] using u

theorem aug_positive {k : ℕ} (h : 1≤k) :
    (mult augmented k).upperDensity ≤ 32/45 := by
  rw [aug_union]
  apply superior
  intro n
  have g : mass (M_val (1+k)) n ≤ (n:ℝ)/2 := by
    refine (M_val_card_bound _ _ (by omega : 0<1+k)).trans ?_
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num)
    exact_mod_cast (show 2≤1+k by omega)
  exact (mass_pair (Subset.refl _) n).trans (by linarith only [cap k n,g])

def passes (j : ℕ) (A : ℕ → ℕ) :=
  legal A ∧ ∀ k ≥ j, (mult A k).upperDensity < 3/4

theorem positive_and_zero : passes 0 seqA := by
  refine ⟨seq_legal,fun k _ => ?_⟩
  rw [(extremes k).2]
  exact (strong k).trans_lt (by norm_num)

theorem one_only : passes 1 augmented ∧ ¬passes 0 augmented := by
  refine ⟨⟨aug_legal,fun _ v => (aug_positive v).trans_lt (by norm_num)⟩,fun w => ?_⟩
  have v := w.2 0 le_rfl
  have f : (Set.univ : Set ℕ).upperDensity = 1 :=
    Tendsto.limsup_eq Set.HasDensity.univ_nat_hasDensity_one
  rw [aug_zero,f] at v
  norm_num at v

theorem claims : (∃ A, passes 1 A) ↔ (∃ A, passes 0 A) := by
  refine (retime (fun S => S.upperDensity < 3/4) 1).trans ?_
  exact ⟨fun ⟨A,l,h⟩ => ⟨A,l,fun i _ => h i⟩,fun ⟨A,l,h⟩ => ⟨A,l,fun i => h i (Nat.zero_le _)⟩⟩

theorem hidden :
    ¬∃ F : (∃ A, passes 1 A) → Prop, ∀ A (u : passes 1 A), F ⟨A,u⟩ ↔ passes 0 A := by
  rintro ⟨F,x⟩
  have g : passes 1 seqA :=
    ⟨seq_legal,fun k _ => positive_and_zero.2 k (Nat.zero_le _)⟩
  exact one_only.2 ((x _ one_only.1).mp ((x _ g).mpr positive_and_zero))

#print axioms joined
#print axioms aug_natural
#print axioms aug_positive
#print axioms positive_and_zero
#print axioms one_only
#print axioms claims
#print axioms hidden
#print axioms Erdos26.target_theorem_0
#print axioms Erdos26.step_valid
#print axioms Erdos26.seqA_thick
#print axioms Erdos26.seqA_range
#print axioms Erdos26.card_future_blocks_bound
#print axioms Erdos26.filter_Union_ge_le_sum
#print axioms Erdos26.card_current_block_bound
end
end TP01.Shift
