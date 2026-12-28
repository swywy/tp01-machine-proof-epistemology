/-
TP-01 W. A uniform bound on missing sums, including the bridge and every
incomplete final period. Stage k is numbered k+1 in the paper.
-/
import InitialW
import EmitW
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Common
noncomputable section

theorem grid {k : ℕ} (r : Fin (RParam k)) (j : ℕ)
    (hi : NScale k r.val + j*PParam k ≤ NScale k (r.val+1)) :
    (k+1)*miss sums (NScale k r.val + j*PParam k) ≤
      (k+1)*miss sums (NScale k r.val) + 18*(j*PParam k) + (k+1)*PParam k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul j (PParam k)] at hi ⊢
    by_cases z : j = 0
    · rw [z,zero_mul,zero_add]
      have t : miss sums (NScale k r.val + PParam k) ≤
          miss sums (NScale k r.val) + PParam k := by
        have h := miss_step sums (Nat.le_add_right (NScale k r.val) (PParam k))
        omega
      have e := Nat.mul_le_mul_left (k+1) t
      rw [mul_add] at e
      omega
    have prev := ih (by omega)
    obtain ⟨v,hv⟩ := PParam_dvd_NScale k r.val
    have eq : (v+j)*PParam k = NScale k r.val + j*PParam k := by
      rw [hv,add_mul,mul_comm v]
    have eq' : (v+j+1)*PParam k = NScale k r.val + (j*PParam k + PParam k) := by
      rw [add_mul (v+j),one_mul,eq,add_assoc]
    have first : NScale k r.val + PParam k ≤ (v+j)*PParam k := by
      rw [eq]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
    have next := fill_period (r:=r) first (by rw [eq'];exact hi)
    rw [eq',eq] at next
    omega

theorem config {k n : ℕ} (r : Fin (RParam k))
    (lo : NScale k r.val ≤ n) (hi : n ≤ NScale k (r.val+1)) :
    (k+1)*miss sums n ≤ (k+1)*miss sums (NScale k r.val) +
      18*(n - NScale k r.val) + NScale k r.val := by
  let j := (n - NScale k r.val)/PParam k
  have left : j*PParam k ≤ n - NScale k r.val := Nat.div_mul_le_self _ _
  have right : n - NScale k r.val < (j+1)*PParam k :=
    (Nat.div_lt_iff_lt_mul (p_pos k)).mp (show j<j+1 by omega)
  rw [add_mul,one_mul] at right
  have t := grid r j (by omega)
  have h := miss_step sums (show NScale k r.val + j*PParam k ≤ n by omega)
  have h' := Nat.mul_le_mul_left (k+1)
    (show miss sums n ≤ miss sums (NScale k r.val + j*PParam k) + PParam k by omega)
  rw [mul_add] at h'
  have a := Nat.mul_le_mul_right (PParam k) (stage_le_m k)
  have b := start_le k r.val
  unfold N0 at b
  rw [mul_assoc] at b
  omega

theorem endpoint (k r : ℕ) (hr : r ≤ RParam k) :
    (k+1) * miss sums (NScale k r) ≤ 20*NScale k r := by
  induction r with
  | zero =>
    have sc := scale_chain k
    change _ * miss sums (N0 k) ≤ 20*N0 k
    have := bridge (k:=k) (n:=N0 k) (by omega) le_rfl
    omega
  | succ r ih =>
    have prev := ih (by omega)
    have le : NScale k r ≤ NScale k (r+1) := (NScale_strictMono k).monotone (by omega)
    have t : (k+1)*miss sums (NScale k (r+1)) ≤ (k+1)*miss sums (NScale k r) +
        18*(NScale k (r+1) - NScale k r) + NScale k r :=
      config ⟨r,hr⟩ le le_rfl
    have bd : 2*NScale k r ≤ NScale k (r+1) := by
      rw [NScale_succ]
      exact Nat.mul_le_mul_right _ (by have := m_pos k; omega)
    omega

theorem entrance (k : ℕ) : k*miss sums (M_end k) ≤ 20*M_end k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [M_end_succ]
    exact endpoint k (RParam k) le_rfl

theorem stage {k n : ℕ} (lo : M_end k ≤ n) (hi : n < M_end (k+1)) :
    k*miss sums n ≤ 21*n := by
  by_cases a : n ≤ L0 k
  · have := (Nat.mul_le_mul_left k (initial lo a)).trans (entrance k)
    omega
  have b : (k+1)*miss sums n ≤ 21*n := by
    by_cases c : n ≤ N0 k
    · have := bridge (by omega) c
      omega
    rw [M_end_succ] at hi
    obtain ⟨r,hr,left,right⟩ := exists_step_interval (f:=NScale k) (RParam k)
      (show NScale k 0 ≤ n from (show N0 k ≤ n by omega)) hi
    have u : (k+1)*miss sums n ≤ (k+1)*miss sums (NScale k r) +
        18*(n - NScale k r) + NScale k r := config ⟨r,hr⟩ left right.le
    have v := endpoint k r hr.le
    omega
  exact (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans b

theorem full_sums : Full (CounterexampleA + CounterexampleA) := by
  intro K
  refine ⟨M_end (21*K),fun n hn => ?_⟩
  obtain ⟨k,_,left,right⟩ := exists_step_interval (f:=M_end) (n+1)
    ((M_end_strictMono.monotone (Nat.zero_le _)).trans hn)
    (M_end_strictMono.id_le (n+1))
  have hk : 21*K ≤ k := by
    by_contra! h
    have := M_end_strictMono.monotone (show k+1≤21*K from h)
    omega
  have a := (Nat.mul_le_mul_right _ hk).trans (stage left right)
  rw [mul_assoc] at a
  change K * miss sums n ≤ n
  omega

#print axioms grid
#print axioms config
#print axioms endpoint
#print axioms entrance
#print axioms stage
#print axioms full_sums
end
end TP01.Common
