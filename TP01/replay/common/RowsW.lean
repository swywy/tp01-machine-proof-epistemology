/-
TP-01 W. Good output slots, the exact digit-block size, and the loss
inside one period. Bounds are written without integer division.
-/
import Window
set_option autoImplicit false
open Set
namespace TP01.Common
noncomputable section

def rowOffsets {k : ℕ} (c : Cfg k) : Finset ℕ :=
  Finset.univ.image (fun i : Fin (qParam k) => ((c.1 i).val+1)%mParam k)

def slots {k : ℕ} (c : Cfg k) := Cube.cover (mParam k) (rowOffsets c) (shiftsW k)

theorem rows_sub {k : ℕ} (c : Cfg k) : rowOffsets c ⊆ Finset.range (mParam k) := by
  intro x h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_range.mpr (Nat.mod_lt _ (m_pos k))

theorem rows_card {k : ℕ} (c : Cfg k) : (rowOffsets c).card=qParam k := by
  have inj : Function.Injective (fun i : Fin (qParam k) => ((c.1 i).val+1)%mParam k) := by
    intro i j h
    have e : (c.1 i).val + 1 ≡ (c.1 j).val + 1 [MOD mParam k] := h
    have t := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e
    exact c.1.injective (Fin.ext (t.eq_of_lt_of_lt (c.1 i).isLt (c.1 j).isLt))
  rw [rowOffsets, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

theorem slots_sub {k : ℕ} (c : Cfg k) : slots c ⊆ Finset.range (mParam k) :=
  Finset.filter_subset _ _

theorem slots_le {k : ℕ} (c : Cfg k) : (slots c).card≤mParam k := by
  simpa only [Finset.card_range] using Finset.card_le_card (slots_sub c)

theorem slots_cover {k : ℕ} (c : Cfg k) :
    (k+1)*mParam k ≤ (k+1)*(slots c).card + 16*mParam k := by
  have s : (k+1)*(mParam k-(slots c).card)≤16*mParam k :=
    Cube.majority (k+1) (mParam k) (by omega) (m_eq k) _ (rows_sub c)
      (by rw [rows_card,mParam])
  rw [Nat.mul_sub] at s
  omega

theorem slot_data {k z : ℕ} {c : Cfg k} (hz : z ∈ slots c) :
    ∃ i : Fin (qParam k), ∃ u ∈ shiftsW k,
       ((c.1 i).val+1+u = z ∨ (c.1 i).val+1+u = mParam k + z) := by
  obtain ⟨az,y,hy,u,hu,e⟩ := Finset.mem_filter.mp hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨i,u,hu,?_⟩
  rw [Nat.mod_add_mod] at e
  have a : u<mParam k :=
    Finset.mem_range.mp (Cube.shift_lt (m_pos k) (32*(k+1)) (k+1) hu)
  have t := (c.1 i).isLt
  by_cases lt : (c.1 i).val+1+u<mParam k
  · exact Or.inl ((Nat.mod_eq_of_lt lt).symm.trans e)
  · right
    have ex : (c.1 i).val+1+u=mParam k+((c.1 i).val+1+u-mParam k) := by omega
    rw [ex,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at e
    omega

theorem small_power_error {K B d : ℕ} (hp : 1≤B) (hd : 1≤d) (ok : K*d≤B) :
    K * B^d ≤ K * (B-1)^d + B^d := by
  have t := Nat.mul_le_mul_left K (pow_le_pred_pow_add hp d)
  have a : K*d*B^(d-1)≤B^d := by
    calc
      _ ≤ B*B^(d-1) := Nat.mul_le_mul_right _ ok
      _ = B^d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  linarith only [t,a]

theorem digit_loss {k : ℕ} (c : Cfg k) :
    (k+1)*QParam k ≤ (k+1)*(mParam k * (baseWFinset k c).card) + QParam k := by
  have b := BParam_pos k
  have e : (k+1)*d0Param k≤BParam k := by
    apply (Nat.mul_le_mul_right _ (stage_le_m k)).trans
    unfold BParam d0Param
    nlinarith [Nat.zero_le (mParam k^3)]
  have d : 1≤d0Param k := by
    have m := m_pos k
    unfold d0Param
    exact Nat.succ_le_of_lt (by positivity)
  have t := Nat.mul_le_mul_right (BParam k) (small_power_error b d e)
  have w : mParam k * (baseWFinset k c).card =
      (BParam k-1)^(d0Param k)*BParam k := by
    rw [baseW_size]
    conv_rhs => rhs; unfold BParam
    ring
  rw [w,QParam,dParam,pow_succ]
  linarith only [t]

/-- Number of whole Q-blocks admitted in an active slot. -/
def bins (k : ℕ) := 16 * mParam k * M_end k - 1

theorem bins_eq (k : ℕ) : (bins k+1)*QParam k=D0 k := by
  rw [d_eq]
  have hp : 1≤16*mParam k*M_end k := by
    have : 0<M_end k := lt_of_lt_of_le (by decide) (M_end_ge_16 k)
    have := m_pos k
    exact Nat.succ_le_of_lt (by positivity)
  rw [bins,Nat.sub_add_cancel hp]

def perSlot {k : ℕ} (c : Cfg k) := mParam k * (bins k * (baseWFinset k c).card)

theorem slot_loss {k : ℕ} (c : Cfg k) :
    (k+1)*D0 k ≤ (k+1)*perSlot c + 2*D0 k := by
  have a := Nat.mul_le_mul_left (bins k) (digit_loss c)
  have b : k+1≤bins k+1 := by
    have h := stage_le_m k
    have e := M_end_ge_16 k
    unfold bins
    have t := Nat.mul_le_mul_right (16*mParam k) e
    have p : k+1 ≤ 16*mParam k*M_end k := by linarith only [h,t,Nat.zero_le (mParam k)]
    omega
  have u := Nat.mul_le_mul_right (QParam k) b
  rw [← bins_eq]
  unfold perSlot
  linarith only [a,u,Nat.zero_le (QParam k)]

theorem period_loss {k : ℕ} (c : Cfg k) :
    (k+1)*PParam k ≤ (k+1)*((slots c).card * perSlot c) + 18*PParam k := by
  have a := Nat.mul_le_mul_right (D0 k) (slots_cover c)
  have b := Nat.mul_le_mul_left (slots c).card (slot_loss c)
  have h := Nat.mul_le_mul_right (D0 k) (slots_le c)
  unfold PParam
  linarith only [a,b,h]

#print axioms rows_card
#print axioms slots_cover
#print axioms slot_data
#print axioms digit_loss
#print axioms slot_loss
#print axioms period_loss
end
end TP01.Common
