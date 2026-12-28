/- Exact asymptotic estimates. The boundary calculation uses N = R_(n+1),
well after every previous interval and before the next interval. -/
import Quadratic
set_option autoImplicit false
open Filter Set
namespace TP01.Quadratic
noncomputable section
variable {a : ℕ} {c : ℝ}

theorem cut_pos (h : 2 ≤ a) : 0 < cut a := by unfold cut; positivity

theorem cut_le (h : 2 ≤ a) : cut a ≤ 1/4 := by
  unfold cut
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ 2*a by omega))

theorem line {δ b k : ℝ} (q : 0<δ) :
    ∀ᶠ n : ℕ in atTop, b*(n:ℝ)+k ≤ δ*(n:ℝ)^2 := by
  obtain ⟨m,u⟩ := exists_nat_gt ((b+|k|)/δ)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with n v w
  have b' := (div_le_iff₀ q).mp (u.le.trans (Nat.cast_le.mpr v))
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast w
  have z := mul_le_mul_of_nonneg_right b' (Nat.cast_nonneg (α:=ℝ) n)
  have g := mul_le_mul_of_nonneg_left one (abs_nonneg k)
  linarith only [z,g,le_abs_self k]

theorem right_margin (h : 2 ≤ a) (v : cut a < c) :
    ∀ᶠ n : ℕ in atTop,
      ((expN a (n+1):ℝ)+4)*(1-c) + hi n ≤ expN a n := by
  have b : 0 < 2*(a:ℝ) := by positivity
  have g : 0 < 2*(a:ℝ)*c-1 := sub_pos.mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ b).mp v)
  filter_upwards [line (b:=3) (k:=4*(a:ℝ)^2-2*a+11) g] with n u
  have q := (cut_pos h).trans v
  have w : (n:ℝ)^2 ≤ ((n:ℝ)+1+2*a)^2 := by gcongr; linarith only [Nat.cast_nonneg (α:=ℝ) a]
  have r := mul_le_mul_of_nonneg_left w g.le
  unfold expN hi
  push_cast
  linarith only [u,q,r]

theorem edge_margin (h : 2 ≤ a) {n : ℕ} (v : 10 ≤ n) :
    (expN a n:ℝ) - lo n + 5 ≤ (expN a (n+1):ℝ)*(1-cut a) := by
  have b : (a:ℝ) ≠ 0 := by positivity
  have m : (expN a (n+1):ℝ) * cut a = ((n:ℝ)+1+2*a)^2/2 := by
    unfold expN cut
    push_cast
    field_simp
  rw [mul_sub,m]
  have w : 10 ≤ (n:ℝ) := by exact_mod_cast v
  have y : 2 ≤ (a:ℝ) := by exact_mod_cast h
  unfold expN lo
  push_cast
  nlinarith only [w,y]

theorem left_margin (h : 2 ≤ a) (v : c < cut a) :
    ∀ᶠ n : ℕ in atTop, (expN a n:ℝ) - lo n + 5 ≤ (expN a n:ℝ)*(1-c) := by
  have b : 0 < 2*(a:ℝ) := by positivity
  have g : 0 < 1-2*(a:ℝ)*c := sub_pos.mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ b).mp v)
  filter_upwards [line (b:=4*(a:ℝ)-3) (k:=4*(a:ℝ)^2+8) g] with n u
  have w : (n:ℝ)^2 ≤ ((n:ℝ)+2*a)^2 := by gcongr; linarith only [Nat.cast_nonneg (α:=ℝ) a]
  have r := mul_le_mul_of_nonneg_left w g.le
  unfold expN lo
  push_cast
  linarith only [u,r]

#print axioms cut_pos
#print axioms cut_le
#print axioms line
#print axioms right_margin
#print axioms edge_margin
#print axioms left_margin
end
end TP01.Quadratic
