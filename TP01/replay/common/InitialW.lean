/- TP-01 W. The two transition regions 0+I and J+I. -/
import Window
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Common
noncomputable section

theorem interval_mem {k a x : ℕ} (ha : a < 40*mParam k^3)
    (lo : a * L0 k + M_end k ≤ x) (hi : x < (a+1)*L0 k) :
    x ∈ sums := by
  have h₁ : a * L0 k ∈ CounterexampleA := by
    by_cases az : a=0
    · simpa [az] using base_mem
    · exact Or.inr (Set.mem_iUnion.mpr
        ⟨k,Or.inl (Or.inl (Or.inr ⟨a,by omega,ha,rfl⟩))⟩)
  rw [add_mul,one_mul] at hi
  have h₂ : x - a * L0 k ∈ CounterexampleA := by
    have hx : x - a*L0 k ∈ Ik k := ⟨by omega,by omega⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨k,Or.inl (Or.inl (Or.inl hx))⟩)
  exact Set.mem_add.mpr ⟨_,h₁,_,h₂,by omega⟩

theorem initial {k n : ℕ} (lo : M_end k ≤ n) (hi : n ≤ L0 k) :
    miss sums n ≤ miss sums (M_end k) := by
  apply complete_step lo
  intro x hx hxn
  apply interval_mem (k:=k) (a:=0)
  · have := m_pos k
    positivity
  · simpa using hx
  · simpa using hxn.trans_le hi

theorem bridge_grid (k a : ℕ) (ha : a ≤ 40*mParam k^3) :
    miss sums (a*L0 k) ≤ a*M_end k := by
  induction a with
  | zero => simp [miss]
  | succ a ih =>
    have sc := scale_chain k
    have lo : a*L0 k + M_end k ≤ (a+1)*L0 k := by rw [add_mul,one_mul]; omega
    have h := complete_step (Y:=sums) lo (fun _ h1 h2 => interval_mem ha h1 h2)
    have t := miss_step sums (show a*L0 k ≤ a*L0 k + M_end k by omega)
    have b := ih (by omega)
    rw [Nat.succ_mul a (M_end k)]
    omega

theorem bridge {k n : ℕ} (lo : L0 k ≤ n) (hi : n ≤ N0 k) :
    (k+1)*miss sums n ≤ 2*n := by
  have hM := M_end_ge_16 k
  have sc := scale_chain k
  have lp : 0<L0 k := by omega
  let a := (n-1)/L0 k
  have ha : a < 40*mParam k^3 := by
    apply (Nat.div_lt_iff_lt_mul lp).mpr
    rw [← N0_eq_mul_L0]
    omega
  have left : a*L0 k≤n := (Nat.div_mul_le_self _ _).trans (by omega)
  have right : n ≤ (a+1)*L0 k := by
    have h : n-1 < (a+1)*L0 k :=
      (Nat.div_lt_iff_lt_mul lp).mp (show a<a+1 by omega)
    omega
  have bound : (k+1)*M_end k≤L0 k := by
    have s := Nat.mul_le_mul_right (M_end k) (stage_le_Q k)
    unfold L0
    linarith only [s,Nat.zero_le (M_end k * QParam k)]
  have step := (miss_mono sums right).trans (bridge_grid k (a+1) ha)
  calc
    _ ≤ (k+1)*((a+1)*M_end k) := Nat.mul_le_mul_left _ step
    _ = (a+1)*((k+1)*M_end k) := by ring
    _ ≤ (a+1)*L0 k := Nat.mul_le_mul_left _ bound
    _ ≤ 2*n := by rw [add_mul,one_mul]; omega

#print axioms interval_mem
#print axioms initial
#print axioms bridge_grid
#print axioms bridge
end
end TP01.Common
