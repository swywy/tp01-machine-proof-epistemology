/- A uniform lower bound over a partially filled block. The total
deficit from rounding never consumes the surplus from older blocks. -/
import PaperCount
import Release
set_option autoImplicit false
open Set Filter
namespace TP01.PaperA
open Thin (cnt root)
noncomputable section

theorem ceiling (i : ℕ) : start i ≤ (amount i + 1)^2 :=
  (Nat.lt_succ_sqrt (start i)).le.trans_eq (pow_two _).symm

theorem early {i y : ℕ} (h : y ≤ amount i) : mult i * code y ≤ (amount i+1)*y := by
  have u : mult i^3 ≤ amount i + 1 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    rw [←pow_mul]
    exact (sixth i).trans (ceiling i)
  apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ)≠0)).mp
  rw [mul_pow,mul_pow]
  refine (Nat.mul_le_mul u (small y)).trans ?_
  have g := Nat.pow_le_pow_left (show y ≤ amount i + 1 by omega) 2
  have w := Nat.mul_le_mul_left (amount i+1) (Nat.mul_le_mul_right (y^3) g)
  linarith only [w]

theorem place {i y : ℕ} (g : y < amount (i+1)) :
    point i y ≤ (amount i+1+y)^2 := by
  rcases le_or_gt y (amount i) with h|h
  · rw [point]
    have l := Nat.mul_le_mul_left (amount i+1) (Nat.zero_le y)
    nlinarith only [early h,ceiling i,l,Nat.zero_le (y^2)]
  · have r := (shape i (x:=point i y) ⟨y,g,rfl⟩).2
    have u := (start_bounds i).1
    have e := Nat.pow_le_pow_left (show 2*(amount i+1) ≤ amount i+1+y by omega) 2
    linarith only [r,u,e,ceiling i,Nat.zero_le (start i)]

theorem reach {N i : ℕ} (a : start i ≤ N) (b : N < start (i+1)) :
    past i + (Nat.sqrt N - (amount i+1)) ≤ cnt paper N := by
  have h : Nat.sqrt N ≤ amount (i+1) := Nat.sqrt_le_sqrt b.le
  apply partial_count _ a (by omega)
  intro y t
  have g : y < amount (i+1) := by omega
  exact (place g).trans ((Nat.pow_le_pow_left
    (show amount i+1+y≤Nat.sqrt N by omega) 2).trans (Nat.sqrt_le' _))

theorem reserve (k : ℕ) {N : ℕ} (e : start (k+3) ≤ N) :
    Nat.sqrt N + (k+1) ≤ cnt paper N := by
  obtain ⟨i,u,a,b⟩ := Quadratic.bracket start order e
  obtain _|i := i
  · omega
  have r := reach a b
  rw [past_step] at r
  have g := paid i
  omega

theorem real_bound (N : ℕ) : root N ≤ (Nat.sqrt N:ℝ)+1 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  exact_mod_cast ((Nat.lt_succ_sqrt N).le.trans_eq (pow_two _).symm)

theorem margin :
    Tendsto (fun N => (cnt paper N:ℝ) - root N) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  obtain ⟨k,u⟩ := exists_nat_gt r
  filter_upwards [eventually_ge_atTop (start (k+3))] with n l
  have y : (Nat.sqrt n:ℝ)+(k+1:ℝ) ≤ cnt paper n := by exact_mod_cast reserve k l
  linarith only [u,y,real_bound n]

#print axioms ceiling
#print axioms early
#print axioms place
#print axioms reach
#print axioms reserve
#print axioms real_bound
#print axioms margin
end
end TP01.PaperA
