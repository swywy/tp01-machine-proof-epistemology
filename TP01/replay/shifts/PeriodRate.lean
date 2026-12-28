/- A finite union of cylinders "d divides n" has one finite period.
Work with [0,n) throughout this module. -/
import Frequency
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace TP01.Shift
open Common
noncomputable section
variable {S : Set ℕ} {P : ℕ}

def repeats (S : Set ℕ) (P : ℕ) := ∀ n, n+P∈S ↔ n∈S

theorem translate (h : repeats S P) (n : ℕ) :
    (S ∩ Ico P (n+P)).ncard = hit S n := by
  let f := fun i : ℕ => i+P
  have eq : S ∩ Ico P (n+P) = f '' (S ∩ Iio n) := by
    ext j
    constructor
    · rintro ⟨v,x,y⟩
      have u : j-P+P=j := Nat.sub_add_cancel x
      have t : j-P+P∈S := u.symm ▸ v
      exact ⟨j-P,⟨(h _).mp t,by change j-P<n;omega⟩,u⟩
    · rintro ⟨i,⟨v,x⟩,rfl⟩
      exact ⟨(h _).mpr v,Nat.le_add_left _ _,Nat.add_lt_add_right x _⟩
  rw [eq,ncard_image_of_injective _ (show Function.Injective f from
    fun _ _ e => Nat.add_right_cancel e)]
  rfl

theorem period_sum (h : repeats S P) (n : ℕ) :
    hit S (n+P)=hit S P+hit S n := by
  rw [hit_split S (Nat.le_add_left P n),translate h]

theorem error (h : repeats S P) (p : 0<P) (n : ℕ) :
    |(hit S n:ℝ)-(n:ℝ)*ratio S P| ≤ P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n P with g|g
    · have a := Nat.cast_le (α:=ℝ) |>.mpr (hit_le S n)
      have b := Nat.cast_le (α:=ℝ) |>.mpr g.le
      have w := mul_le_mul_of_nonneg_left (ratio_le S P) (Nat.cast_nonneg (α:=ℝ) n)
      exact abs_le.mpr ⟨by linarith only [w,b,Nat.cast_nonneg (α:=ℝ) (hit S n)],
        by linarith only [a,b,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (ratio_nn S P)]⟩
    · have e := ih (n-P) (by omega)
      have x : (P:ℝ)*ratio S P = (hit S P:ℝ) :=
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.ne')
      have z : hit S n=hit S P+hit S (n-P) := by
        simpa only [Nat.sub_add_cancel g] using period_sum h (n-P)
      rw [Nat.cast_sub g] at e
      rw [z,Nat.cast_add,show (hit S P:ℝ)+(hit S (n-P):ℝ)-(n:ℝ)*ratio S P =
        (hit S (n-P):ℝ)-((n:ℝ)-P)*ratio S P by linarith only [x]]
      exact e

theorem period_rate (h : repeats S P) (p : 0<P) :
    Tendsto (ratio S) atTop (𝓝 (ratio S P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  obtain ⟨K,hk⟩ := exists_nat_gt ((P:ℝ)/ε)
  filter_upwards [eventually_ge_atTop K] with n u
  have g := hk.trans_le (Nat.cast_le.mpr u)
  have q : (0:ℝ)<n := (by positivity : (0:ℝ)<P/ε).trans g
  have e : ratio S n-ratio S P = ((hit S n:ℝ)-(n:ℝ)*ratio S P)/n := by
    rw [sub_div,mul_div_cancel_left₀ _ q.ne']
    rfl
  rw [Real.dist_eq,e,abs_div,abs_of_pos q,div_lt_iff₀ q]
  exact (error h p n).trans_lt (by simpa [mul_comm] using (div_lt_iff₀ hp).mp g)

#print axioms translate
#print axioms period_sum
#print axioms error
#print axioms period_rate
end
end TP01.Shift
