/- Check the scale inequality even at i=0. The map need only be
increasing and small. All bounds use integers. -/
import PaperBlocks
set_option autoImplicit false
namespace TP01.PaperA
open Selector (slow odd slow_bound)
noncomputable section

theorem mult_up (i : ℕ) : mult (i+1)=slow (i+1)*mult i := by rw [mult,prev_step]

theorem mult_upper (i : ℕ) : mult i ≤ 2^((i+2)^2) := by
  induction i with
  | zero =>
    rw [mult,prev,Finset.range_zero,Finset.prod_empty,mul_one]
    exact (slow_bound 0).trans (Nat.pow_le_pow_right (by decide) (by decide))
  | succ i ih =>
    rw [mult_up]
    refine (Nat.mul_le_mul (slow_bound _) ih).trans ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem sixth (i : ℕ) : mult i ^ 6 ≤ start i := by
  have b : 2^((i+2)^2*6) ≤ span i := by
    unfold span power
    refine (Nat.pow_le_pow_left (by decide : 2≤3) _).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.zero_le (i^3),Nat.zero_le (i^2),Nat.zero_le i]
  have v := Nat.pow_le_pow_left (mult_upper i) 6
  rw [←pow_mul] at v
  have e : span i ≤ unit i := Nat.le_mul_of_pos_left _ (mult_pos i)
  exact ((v.trans b).trans e).trans ((Nat.le_mul_of_pos_left _ (by decide)).trans (start_bounds i).1)

theorem numeric (i : ℕ) :
    11*2^((i+4)^2)*3^power (i+1) ≤ 4^power i := by
  refine (Nat.mul_le_mul_right (3^power (i+1)) (Nat.mul_le_mul_right _ (by decide : 11≤2^4))).trans ?_
  rw [←pow_add]
  apply (Nat.pow_le_pow_iff_left (by decide : (5:ℕ)≠0)).mp
  rw [mul_pow,←pow_mul,←pow_mul 3,mul_comm (power (i+1)),pow_mul 3]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3^5≤2^8) _)).trans ?_
  rw [←pow_mul,←pow_add,show (4:ℕ)=2^2 from rfl,←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold power
  nlinarith only [Nat.zero_le (i^3),Nat.zero_le (i^2),Nat.zero_le i]

theorem capacity (i : ℕ) : amount (i+1) < 2^power i := by
  have y : mult (i+1) ≤ 2^((i+4)^2) := (mult_upper _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) _))
  rw [amount,Nat.sqrt_lt',←pow_mul,mul_comm (power i),pow_mul]
  have b : unit (i+1) ≤ 2^((i+4)^2)*3^power (i+1) := Nat.mul_le_mul_right _ y
  exact (start_bounds _).2.trans_le ((Nat.mul_le_mul_left 11 b).trans
    (by rw [←mul_assoc]; exact numeric i))

theorem shape (i : ℕ) {x : ℕ} (g : x∈strip i) :
    start i ≤ x ∧ x < start i + unit i := by
  obtain ⟨y,z,rfl⟩ := g
  have u : code y < span i := bound (lt_trans z (capacity i))
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left u (mult_pos i)) _⟩

theorem growth (i : ℕ) : (i+2)^4*start i ≤ start (i+1) := by
  have r : 2*(i+2)^4 * span i ≤ span (i+1) := by
    have y : 2*(i+2)^4 ≤ 3^(1+(i+2)*4) := by
      rw [pow_add,pow_one,pow_mul]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left (by decide) _)) _)
    refine (Nat.mul_le_mul_right _ y).trans ?_
    rw [span,span,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold power
    nlinarith only [Nat.zero_le (i^2),Nat.zero_le i]
  have s : mult i ≤ mult (i+1) := by
    rw [mult_up]; exact Nat.le_mul_of_pos_left _ (by have := odd (i+1);omega)
  have t : 2*(i+2)^4*unit i ≤ unit (i+1) := by
    rw [unit,unit,mul_left_comm (2*(i+2)^4) (mult i) (span i)]
    exact Nat.mul_le_mul s r
  refine (Nat.mul_le_mul_left _ (start_bounds i).2.le).trans
    (le_trans ?_ (start_bounds (i+1)).1)
  linarith only [t,Nat.zero_le ((i+2)^4*unit i)]

theorem gap (i : ℕ) : start i + unit i < start (i+1) := by
  have b : 3 ≤ (i+2)^4 := (show 3 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  have g := (Nat.mul_le_mul_right _ b).trans (growth i)
  have e := (start_bounds i).1
  have r := unit_pos i
  omega

theorem order : StrictMono start := strictMono_nat_of_lt_succ fun i =>
  (Nat.le_add_right _ _).trans_lt (gap i)

theorem amount_pos (i : ℕ) : 1 ≤ amount i :=
  Nat.le_sqrt.mpr (start_pos i)

theorem rapid (i : ℕ) : (i+2)^2 * amount i ≤ amount (i+1) := by
  apply Nat.le_sqrt'.mpr
  rw [mul_pow,←pow_mul]
  exact (Nat.mul_le_mul_left _ (Nat.sqrt_le' _)).trans (growth _)

#print axioms mult_up
#print axioms mult_upper
#print axioms sixth
#print axioms numeric
#print axioms capacity
#print axioms shape
#print axioms growth
#print axioms gap
#print axioms order
#print axioms amount_pos
#print axioms rapid
end
end TP01.PaperA
