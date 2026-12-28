/- TP01. The exact basis itself must also have lower density zero. -/
import OscillateX
import RankAPI
import ConsequencesX
set_option autoImplicit false
open Set Filter
open scoped Pointwise Topology
namespace TP01.Exact
open TP01.Common

theorem basis_osc : Osc CounterexampleA := by
  constructor
  · apply (zero_iff _).mp
    rw [sparse_iff]
    intro p
    obtain ⟨T,O,e,d,t,o⟩ := split_pos p
    exact incompatible (show T ⊆ CounterexampleA from e.symm ▸ Set.subset_union_left)
      (show O ⊆ CounterexampleA from e.symm ▸ Set.subset_union_right) d ⟨t,o⟩
  · apply peak_one
    intro K N
    let k := K+N
    have v := scale_chain k
    have all : ∀ x, M_end k ≤ x → x < L0 k → x ∈ CounterexampleA :=
      fun _ a b => I_mem (k:=k) ⟨a,b⟩
    have low : miss CounterexampleA (L0 k) ≤ 2*M_end k :=
      (complete_step (by omega) all).trans (by unfold miss;omega)
    exact ⟨L0 k,beyond (by unfold k;omega),
      (Nat.mul_le_mul (show K≤k+1 by unfold k;omega) low).trans (bridge_long k).le⟩

theorem controlled_example :
    ∃ A T O : Set ℕ, A+A=Set.univ ∧ Osc A ∧
      A=T ∪ O ∧ Disjoint T O ∧ Osc (T+T) ∧ Osc (O+O) ∧
      ∀ U V : Set ℕ, U ⊆ A → V ⊆ A → Disjoint U V →
        liminf (ratio (U+U)) atTop=0 ∨ liminf (ratio (V+V)) atTop=0 := by
  obtain ⟨e,d,t,o⟩ := explicit_split
  refine ⟨CounterexampleA,red,blue,whole,basis_osc,e,d,t,o,fun _ _ u v h => ?_⟩
  exact (fixed_colour u v h).imp (zero_iff _).mp (zero_iff _).mp

#check controlled_example
#print axioms basis_osc
#print axioms controlled_example
end TP01.Exact
