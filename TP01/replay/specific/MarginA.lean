/- A growing surplus at coefficient 1/2 for the named set.
Use the previous block for the principal term and earlier blocks to
pay for rounding errors, uniformly in the position within the block. -/
import CountA
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedA
noncomputable section
open Thin (root cnt)

theorem past (m : ℕ) : m ≤ cnt MyGoodSet (M m) := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [step,quota]
    have z : 2 ≤ P (m+1) := by
      have y := q_ge_5 (m+1)
      have t := K_ge_3 (m+1)
      rw [P]
      nlinarith
    have b := Nat.pow_le_pow_left z 4
    omega

theorem cushion {m k : ℕ} (h : k+3 ≤ m) :
    P m^4+2*k+2 ≤ 2*cnt MyGoodSet (M m) := by
  obtain _|m := m
  · omega
  rw [step,quota]
  have b := past m
  omega

theorem square (m : ℕ) : M m = (P m ^ 4)^2 := by rw [M,←pow_mul]

theorem room {N m t : ℕ} (b : N < M m+(t+1)*P m) : N ≤ (P m^4+t+1)^2 := by
  have l : P m ≤ P m ^ 4 := Nat.le_self_pow (by decide) _
  have u := Nat.mul_le_mul_left (t+1) l
  rw [square] at b
  nlinarith only [b,u, Nat.zero_le (P m ^ 4),Nat.zero_le (P m ^ 4*t),
      Nat.zero_le (t^2),Nat.zero_le t]

theorem surplus_aux {N m k : ℕ} (u : M m ≤ N) (v : N < M (m+1)) (h : k+3 ≤ m) :
    ∃ x : ℕ, N ≤ x^2 ∧ x+2*k ≤ 2*cnt MyGoodSet N := by
  let t := (N - M m) / P m
  have lt : N < M m+(t+1)*P m := by
    have r := (Nat.div_lt_iff_lt_mul (P_pos m)).mp (show (N-M m)/P m<t+1 from Nat.lt_succ_self _)
    omega
  have gt : M m+t*P m ≤ N := by
    have r := Nat.div_mul_le_self (N-M m) (P m)
    unfold t
    omega
  rcases le_or_gt t (quota m) with y|y
  · have c := cushion h
    have a := step_lower m N _ y gt
    have tl : 0 ≤ t := Nat.zero_le _
    exact ⟨_,room lt,by omega⟩
  · have g := Nat.mul_le_mul_right (P m) y.le
    have a := step_lower m N _ le_rfl (by omega)
    have c := cushion (show k+3 ≤ m+1 by omega)
    rw [step] at c
    exact ⟨P (m+1)^4,v.le.trans_eq (square _),by omega⟩

theorem margin (k : ℕ) {N : ℕ} (g : M (k+7) ≤ N) :
    root N+2*(k:ℝ) ≤ 2*(cnt MyGoodSet N : ℝ) := by
  obtain ⟨m,_,u,v⟩ := exists_M_interval N
    ((M_monotone (show 7≤k+7 by omega)).trans g)
  have y : k+3 ≤ m := by
    by_contra! h
    exact v.not_ge ((M_monotone (show m+1≤k+7 by omega)).trans g)
  obtain ⟨x,b,d⟩ := surplus_aux u v y
  have w : root N ≤ (x:ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _,by exact_mod_cast b⟩
  exact (add_le_add_left w _).trans (by exact_mod_cast d)

theorem margin_grows :
    Tendsto (fun n => (cnt MyGoodSet n:ℝ) - root n/2) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  obtain ⟨k,t⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop (M (k+7))] with n h
  linarith only [margin k h,t]

#print axioms past
#print axioms cushion
#print axioms square
#print axioms room
#print axioms surplus_aux
#print axioms margin
#print axioms margin_grows
end
end TP01.NamedA
