/-
TP01 W*. A single exact basis. Even for two disjoint subcollections
that do not exhaust the basis, at least one doubled set has lower density 0.
-/
import AllX
import EstimateX
import Frequency
set_option autoImplicit false
open Set Filter
open scoped Pointwise Topology
namespace TP01.Exact
open TP01.Common

theorem contradict_pos {k K N : ℕ} {E : Set ℕ}
    (scale : 7*K ≤ k) (earlyN : N ≤ k) (sub : E ⊆ CounterexampleA)
    (pos : ∀ n : ℕ, N≤n → n≤K*hit (E+E) n)
    (r : Fin (RParam k)) (absent : Disjoint E (hubSet k (getCfg k r))) : False := by
  let X := limitX k r.val
  let c := hit (E+E) X
  have lg : k < X := stage_le_limit _ _
  have low : X≤K*c := pos X (by omega)
  have high : (k+1)*c≤7*X := opposite r sub absent
  have w := (Nat.mul_le_mul_right c (show 7*K+1≤k+1 by omega)).trans high
  rw [add_mul,one_mul,mul_assoc] at w
  have : c ≠ 0 := by
    intro z
    rw [z,mul_zero] at low
    omega
  omega

theorem incompatible {T O : Set ℕ} (t : T ⊆ CounterexampleA) (o : O ⊆ CounterexampleA)
    (d : Disjoint T O) : ¬ (Positive (T+T) ∧ Positive (O+O)) := by
  rintro ⟨⟨K,N,pos⟩,⟨L,M,oth⟩⟩
  let k := 7*(K+L)+N+M
  have cov : CounterexampleA = O ∪ (CounterexampleA \ O) := by
    ext x
    constructor
    · intro h
      exact (em (x ∈ O)).imp_right (fun no => ⟨h,no⟩)
    · rintro (a|a)
      · exact o a
      · exact a.1
  rcases exists_cfg_of_partition cov k with ⟨r,s⟩ | ⟨r,s⟩
  · exact contradict_pos (by unfold k;omega) (by unfold k;omega) t pos r (d.mono_right s)
  · have absent : Disjoint O (hubSet k (getCfg k r)) :=
      Set.disjoint_left.mpr (fun _ a h => (s h).2 a)
    exact contradict_pos (by unfold k;omega) (by unfold k;omega) o oth r absent

theorem fixed_colour {T O : Set ℕ} (t : T ⊆ CounterexampleA) (o : O ⊆ CounterexampleA)
    (d : Disjoint T O) : Sparse (T+T) ∨ Sparse (O+O) := by
  rw [sparse_iff,sparse_iff]
  exact not_and_or.mp (incompatible t o d)

theorem exact_witness :
    ∃ A : Set ℕ, A+A=Set.univ ∧ ∀ T O : Set ℕ,
      T ⊆ A → O ⊆ A → Disjoint T O →
      liminf (ratio (T+T)) atTop = 0 ∨ liminf (ratio (O+O)) atTop = 0 := by
  refine ⟨CounterexampleA,whole,fun _ _ t o d => ?_⟩
  exact (fixed_colour t o d).imp (zero_iff _).mp (zero_iff _).mp

theorem one_object_all :
    ∃ A : Set ℕ, A+A=Set.univ ∧ ∀ P : Set ℕ → Prop, P Set.univ →
      (∀ Y, P Y → 0 < liminf (ratio Y) atTop) →
      P (A+A) ∧ ¬ ∃ T O : Set ℕ, A=T ∪ O ∧ Disjoint T O ∧ P (T+T) ∧ P (O+O) := by
  refine ⟨CounterexampleA,whole,fun P u h => ⟨by rwa [whole],?_⟩⟩
  rintro ⟨T,O,e,d,p,q⟩
  have t : T ⊆ CounterexampleA := e.symm ▸ Set.subset_union_left
  have o : O ⊆ CounterexampleA := e.symm ▸ Set.subset_union_right
  exact incompatible t o d ⟨(positive_iff _).mpr (h _ p),(positive_iff _).mpr (h _ q)⟩

#print axioms contradict_pos
#print axioms incompatible
#print axioms fixed_colour
#print axioms exact_witness
#print axioms one_object_all
end TP01.Exact
