/-
TP-01 W. The same counterexample works for all properties between
density one and positive lower density, here in integer-count form.
-/
import CoverW
import DonorThin
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Common

theorem alternative {k K N : ℕ} {T O : Set ℕ}
    (scale : 4*K ≤ k) (early : N ≤ k) (sub : T ⊆ CounterexampleA)
    (disj : Disjoint T O) (pos : ∀ n : ℕ, N≤n → n≤K*hit (T+T) n)
    (r : Fin (RParam k)) (sel : hubSet k (getCfg k r) ⊆ O) : False := by
  let X := NScale k (r.val+1)
  let c := hit (T+T) X
  have low : X≤K*c := pos X (early.trans (stage_le_scale _ _))
  have high : (k+1)*c≤4*X := target_sumset_ncard_bound sub disj k r sel
  have w := (Nat.mul_le_mul_right c (show 4*K+1≤k+1 by omega)).trans high
  rw [add_mul,one_mul,mul_assoc] at w
  have sc := scale_chain k
  have m := M_end_ge_16 k
  have b : N0 k ≤ X := start_le _ _
  have : c ≠ 0 := by
    intro z
    rw [z,mul_zero] at low
    omega
  omega

theorem cannot_split {T O : Set ℕ} (cov : CounterexampleA = T ∪ O)
    (disj : Disjoint T O) : ¬ (Positive (T+T) ∧ Positive (O+O)) := by
  rintro ⟨⟨K,N,pos⟩,⟨L,M,oth⟩⟩
  let k := 4*(K+L) + N + M
  have subT : T ⊆ CounterexampleA := cov.symm ▸ Set.subset_union_left
  have subO : O ⊆ CounterexampleA := cov.symm ▸ Set.subset_union_right
  rcases exists_cfg_of_partition cov k with ⟨r,s⟩ | ⟨r,s⟩
  · exact alternative (by unfold k;omega) (by unfold k;omega) subO disj.symm oth r s
  · exact alternative (by unfold k;omega) (by unfold k;omega) subT disj pos r s

theorem common_witness :
    ∃ A : Set ℕ, Full (A+A) ∧ ∀ T O : Set ℕ,
      A=T ∪ O → Disjoint T O → Sparse (T+T) ∨ Sparse (O+O) := by
  refine ⟨CounterexampleA,full_sums,fun T O cov disj => ?_⟩
  rw [sparse_iff,sparse_iff]
  exact not_and_or.mp (cannot_split cov disj)

theorem same_witness_all :
    ∃ A : Set ℕ, ∀ P : Set ℕ → Prop,
      (∀ Y, Full Y → P Y) → (∀ Y, P Y → Positive Y) →
      P (A+A) ∧ ¬ ∃ T O, A=T ∪ O ∧ Disjoint T O ∧ P (T+T) ∧ P (O+O) := by
  refine ⟨CounterexampleA,fun P sufficient necessary => ⟨sufficient _ full_sums,?_⟩⟩
  rintro ⟨T,O,cov,disj,hT,hO⟩
  exact cannot_split cov disj ⟨necessary _ hT,necessary _ hO⟩

#print axioms alternative
#print axioms cannot_split
#print axioms common_witness
#print axioms same_witness_all
end TP01.Common
