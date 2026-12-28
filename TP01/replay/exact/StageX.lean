/-
TP01 W*. Halfway points leave room for the next configuration to extend
backwards by two periods. All earlier stages end before the next bridge.
-/
import Design
import BaseCount
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Exact
noncomputable section

theorem m_pos (k : ℕ) : 0 < mParam k := lt_of_lt_of_le (by decide) (mParam_ge_four k)
theorem q_pos (k : ℕ) : 0 < QParam k := pow_pos (BParam_pos k) _
theorem d_pos (k : ℕ) : 0 < D0 k := by have := scale_chain k; omega
theorem p_pos (k : ℕ) : 0 < PParam k := by have := scale_chain k; omega

theorem stage_le_m (k : ℕ) : k+1 ≤ mParam k := by
  have h := Nat.lt_two_pow_self (n:=k+1)
  apply h.le.trans
  unfold mParam level
  exact (Nat.pow_le_pow_left (by decide : 2≤7) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem start_le (k r : ℕ) : N0 k ≤ NScale k r := le_stepScale k (N0 k) r

def limitX (k r : ℕ) := 2 * mParam k * NScale k r

theorem half (k r : ℕ) : NScale k (r+1) = 2 * limitX k r := by
  rw [NScale_succ,limitX]
  ring

theorem large (k r : ℕ) : NScale k r ≤ limitX k r := by
  exact Nat.le_mul_of_pos_left _ (by have := m_pos k;omega)

theorem stage_le_limit (k r : ℕ) : k < limitX k r := by
  have h : k ≤ M_end k := M_end_strictMono.id_le k
  have := scale_chain k
  have := M_end_ge_16 k
  have := (start_le k r).trans (large k r)
  omega

theorem early (k r : ℕ) : limitX k r + 2*PParam k ≤ NScale k (r+1) := by
  have := scale_chain k
  have := (start_le k r).trans (large k r)
  rw [half]
  omega

theorem divisible (k r : ℕ) : PParam k ∣ limitX k r :=
  dvd_mul_of_dvd_right (PParam_dvd_NScale k r) _

theorem full_blocks (k r : ℕ) : QParam k ∣ limitX k r :=
  dvd_trans (dvd_mul_of_dvd_right (QParam_dvd_D0 k) _) (divisible k r)

theorem small_slot {k x : ℕ} (hx : x < L0 k) : Slot k x := by
  have := scale_chain k
  exact ⟨0,Seven.empty_word _,0,x,d_pos _,by omega,
    by rw [Nat.add_zero,zero_mul,zero_add,Nat.mod_eq_of_lt (by omega)]⟩

theorem base_mem : 0 ∈ CounterexampleA := Or.inl (by decide : 0 < 16)
theorem hub_mem (k : ℕ) (j : Fin (mParam k)) (v : Fin (2*mParam k)) :
    hub k j v ∈ CounterexampleA :=
  Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inl (Or.inr ⟨j,v,rfl⟩)⟩)
theorem W_mem {k w : ℕ} {r : Fin (RParam k)} (h : w ∈ Wk k r) :
    w ∈ CounterexampleA :=
  Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inr (Set.mem_iUnion.mpr ⟨r,h⟩)⟩)
theorem I_mem {k x : ℕ} (h : x ∈ Ik k) : x ∈ CounterexampleA :=
  Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inl (Or.inl (Or.inl h))⟩)
theorem J_mem {k x : ℕ} (h : x ∈ Jk k) : x ∈ CounterexampleA :=
  Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inl (Or.inl (Or.inr h))⟩)

theorem transition {k n : ℕ} (lo : M_end k ≤ n) (hi : n < N0 k) :
    n ∈ CounterexampleA + CounterexampleA := by
  by_cases e : n < L0 k
  · exact Set.mem_add.mpr ⟨0,base_mem,n,I_mem (k:=k) ⟨lo,e⟩,zero_add _⟩
  have M := M_end_ge_16 k
  have mp := q_pos k
  have sc := scale_chain k
  have b : 4*QParam k ≤ L0 k := by
    unfold L0
    exact Nat.mul_le_mul_right _ (by omega)
  let a := (n-M_end k) / QParam k
  let t := (n-M_end k) % QParam k
  have l : QParam k*a+t=n-M_end k := Nat.div_add_mod _ _
  have tlo : t<QParam k := Nat.mod_lt _ mp
  exact Set.mem_add.mpr ⟨QParam k*a,J_mem (k:=k) ⟨by omega,by omega,dvd_mul_right _ _⟩,
    M_end k+t,I_mem (k:=k) ⟨by omega,by omega⟩,by omega⟩

#print axioms stage_le_m
#print axioms early
#print axioms full_blocks
#print axioms small_slot
#print axioms transition
end
end TP01.Exact
