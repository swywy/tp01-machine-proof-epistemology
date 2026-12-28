/- Scale down the bound by m^s on deleting a suitable finite
initial collection. All signed translates remain allowed. -/
import DigitProfile
set_option autoImplicit false
open Set Filter
namespace TP01.Printed
open Thin Cubic Quadratic
noncomputable section
variable {m : ℕ} {p D : ℕ → ℕ} {R : ℕ → ℤ} {A : Set ℕ}

theorem finite_piece (m : ℕ) (p D : ℕ → ℕ) (R : ℕ → ℤ) (k : ℕ) :
    (family m p D R k).Finite := by
  let f := fun v : Digits m (D k) => (((prior p (k+1):ℤ)*word v+R k)).toNat
  apply (Set.finite_range f).subset
  rintro x ⟨v,e⟩
  exact ⟨v,by unfold f; rw [←e,Int.toNat_natCast]⟩

theorem separate (s : A ⊆ future m p D R 0) (j : ℕ) :
    ∃ B : ℕ, ∀ N, cnt A N ≤ B + cnt (future m p D R j) N := by
  induction j with
  | zero => exact ⟨0,fun N => by simpa using cnt_mono s N⟩
  | succ j ih =>
    obtain ⟨B,b⟩ := ih
    refine ⟨B+(family m p D R j).ncard,fun N => ?_⟩
    have t : cnt (future m p D R j) N ≤
        (family m p D R j).ncard + cnt (future m p D R (j+1)) N := by
      unfold cnt
      rw [split_at m p D R j,union_inter_distrib_right]
      exact (Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_le_ncard inter_subset_left (finite_piece m p D R j)) _)
    exact (b _).trans ((Nat.add_le_add_left t _).trans_eq (Nat.add_assoc _ _ _).symm)

theorem small_tail (a : 2≤m) (v : Shifts p R) (D : ℕ → ℕ) (s : ℕ)
    {N : ℕ} (u : radix m^s ≤ N) :
    (m:ℝ)^s * cnt (future m p D R (radix m^s)) N ≤
      (2 * radix m * m:ℝ) * (N:ℝ)^theta m := by
  have b : 1 < radix m := by unfold radix; omega
  have y : StrictMono (fun n : ℕ => (radix m)^n) := pow_right_strictMono₀ b
  obtain ⟨r,e,l,g⟩ := bracket _ y u
  have f : (radix m)^s ≤ prior p (radix m^s) :=
    le_trans (Nat.le_succ _) (by simpa [prior] using gain v 0 (radix m^s))
  let h := r+1-s
  have k : s+h=r+1 := by unfold h; omega
  have q : N < prior p (radix m^s) * radix m^h := by
    rw [←k,pow_add] at g
    exact g.trans_le (Nat.mul_le_mul_right _ f)
  have t := total_bound (D:=D) a v q
  have w := Real.rpow_le_rpow (by positivity)
    (show (radix m:ℝ)^r ≤ N by exact_mod_cast l) (theta_range a).1.le
  rw [radix_power a] at w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (by positivity))
  have x : m^s*cnt (future m p D R (radix m^s)) N ≤ 2 * radix m * m * m^r := by
    refine (Nat.mul_le_mul_left _ t).trans_eq ?_
    rw [mul_left_comm,←pow_add,k,pow_succ]
    ac_rfl
  exact_mod_cast x

#print axioms finite_piece
#print axioms separate
#print axioms small_tail
end
end TP01.Printed
