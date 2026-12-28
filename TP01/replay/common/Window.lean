/- TP-01 W. Basic membership and scale comparisons. -/
import BaseCount
import DonorW
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Common
noncomputable section

def sums : Set ℕ := CounterexampleA + CounterexampleA

theorem base_mem : 0 ∈ CounterexampleA := Or.inl (by decide : 0 < 16)
theorem hub_mem (k : ℕ) (j : Fin (mParam k)) (v : Fin (2*mParam k)) :
    hub k j v ∈ CounterexampleA :=
  Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inl (Or.inr ⟨j,v,rfl⟩)⟩)

theorem W_mem {k w : ℕ} {r : Fin (RParam k)} (h : w ∈ Wk k r) :
    w ∈ CounterexampleA :=
  Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inr (Set.mem_iUnion.mpr ⟨r,h⟩)⟩)

theorem m_pos (k : ℕ) : 0 < mParam k := lt_of_lt_of_le (by decide) (mParam_ge_four k)
theorem stage_le_m (k : ℕ) : k+1 ≤ mParam k := by
  rw [m_eq]
  have := Nat.lt_two_pow_self (n:=32*(k+1))
  omega
theorem stage_le_Q (k : ℕ) : k+1 ≤ QParam k :=
  (stage_le_m k).trans ((mParam_lt_BParam k).le.trans
    (Nat.le_of_dvd (pow_pos (BParam_pos k) _) (BParam_dvd_QParam k)))
theorem q_pos (k : ℕ) : 0 < QParam k := pow_pos (BParam_pos k) _
theorem p_pos (k : ℕ) : 0 < PParam k := by
  have := M_end_ge_16 k
  have := scale_chain k
  omega
theorem d_pos (k : ℕ) : 0 < D0 k := by
  have := M_end_ge_16 k
  have := scale_chain k
  omega
theorem q_dvd_P (k : ℕ) : QParam k ∣ PParam k :=
  dvd_mul_of_dvd_right (QParam_dvd_D0 k) (mParam k)

theorem d_eq (k : ℕ) : D0 k=16 * mParam k * M_end k * QParam k := by
  unfold D0 DHalf L0
  ring

theorem start_le (k r : ℕ) : N0 k ≤ NScale k r := le_stepScale k (N0 k) r
theorem stage_le_scale (k r : ℕ) : k ≤ NScale k r := by
  have h : k ≤ M_end k := M_end_strictMono.id_le k
  have a := scale_chain k
  have b := start_le k r
  omega

#print axioms stage_le_scale
end
end TP01.Common
