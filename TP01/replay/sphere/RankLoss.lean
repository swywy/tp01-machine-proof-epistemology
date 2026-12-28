/- With c fixed, two allowed choices in the prose bracket
the cut of the dyadic choice in the released proof. -/
import IrrationalCut
import Release
set_option autoImplicit false
namespace TP01.Sphere
open Printed Quadratic
noncomputable section
variable {n a m : ℕ} {c : ℝ}

theorem two (h : 1≤n) : 2 ≤ 2^n :=
  le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) h)

theorem twin (h : 1≤n) :
    1/((n:ℝ)+1) < loss (2^n) ∧ loss (2^n) < 2/((n:ℝ)+2) := by
  obtain ⟨l,r⟩ := logarithm n
  have t : 0 < Real.log (radix (2^n):ℝ) := Real.log_pos (base_large (two h))
  have p : 0 < (n:ℝ) := by exact_mod_cast h
  unfold loss theta
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have y : (n:ℝ)*Real.log 2/Real.log (radix (2^n):ℝ) < n/((n:ℝ)+1) := by
    apply (div_lt_div_iff₀ t (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_left l p]
  have z : (n:ℝ)/((n:ℝ)+2) < n*Real.log 2/Real.log (radix (2^n):ℝ) := by
    apply (div_lt_div_iff₀ (by positivity) t).mpr
    linarith only [mul_lt_mul_of_pos_left r p]
  have u : 1/((n:ℝ)+1) + n/((n:ℝ)+1) = 1 := by
    rw [←add_div,add_comm,div_self (by positivity)]
  have w : 2/((n:ℝ)+2) + n/((n:ℝ)+2) = 1 := by
    rw [←add_div,add_comm,div_self (by positivity)]
  constructor <;> linarith only [y,z,u,w]

theorem tiny (h : 0<c) : 1/(parameter c:ℝ) < c/2 := by
  have p : 0<min c (1/2) := lt_min h (by norm_num)
  have g : 3 ≤ (Nat.ceil (3/min c (1/2)):ℝ) * min c (1/2) :=
    (div_le_iff₀ p).mp (Nat.le_ceil _)
  have b : 0<(parameter c:ℝ) := by unfold parameter;positivity
  apply (div_lt_iff₀ b).mpr
  have y := mul_le_mul_of_nonneg_left (min_le_left c (1/2))
    (Nat.cast_nonneg (α:=ℝ) (Nat.ceil (3/min c (1/2))))
  unfold parameter
  push_cast
  linarith only [h,g,y]

def few (c : ℝ) := 2^(2*parameter c-1)
def many (c : ℝ) := 2^(4*parameter c)

theorem ranks (h : 0<c) :
    allowed (few c) c ∧ allowed (many c) c ∧
    loss (many c) < cut (parameter c) ∧ cut (parameter c) < loss (few c) := by
  have a := (integer_size h).1
  have ap : 0 < (parameter c:ℝ) := by positivity
  have p : 1 ≤ 2*parameter c-1 := by omega
  have q : 1 ≤ 4*parameter c := by omega
  have x := twin p
  have y := twin q
  rw [Nat.cast_sub (by omega)] at x
  push_cast at x y
  have l : loss (many c) < cut (parameter c) := by
    refine y.2.trans ?_
    unfold cut
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have g : cut (parameter c) < loss (few c) := by
    simpa only [sub_add_cancel,cut,few] using x.1
  have u : loss (few c) < c/2 := by
    refine x.2.trans (lt_trans ?_ (tiny h))
    apply (div_lt_div_iff₀ (by linarith) ap).mpr
    linarith
  exact ⟨(freedom (two p)).mpr u,(freedom (two q)).mpr (l.trans (g.trans u)),l,g⟩

#print axioms two
#print axioms twin
#print axioms tiny
#print axioms ranks
end
end TP01.Sphere
