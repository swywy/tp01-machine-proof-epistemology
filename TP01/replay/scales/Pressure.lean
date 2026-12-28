/- Upper and lower estimates in the actual counting units. -/
import Capacity
import Edges
set_option autoImplicit false
open Filter Set
namespace TP01.Quadratic
open Thin
noncomputable section
variable {a : ℕ} {p : ℕ → ℕ}

theorem strict_radius (h : 2 ≤ a) : StrictMono (radius a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Nat.pow_lt_pow_right (by decide) (show expN a n < expN a (n+1) by
    have := grows h n; omega)

theorem bounds_ratio (a : ℕ) (v : Dyadic p) (n : ℕ) :
    (2:ℝ)^((expN a n:ℝ)-hi n) ≤ ratio a p n ∧
     ratio a p n ≤ (2:ℝ)^((expN a n:ℝ)-lo n) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_natCast,ratio,radius]
  push_cast
  have b : (0:ℝ)<lengthN p n := by exact_mod_cast v.mod_pos n
  exact ⟨div_le_div_of_nonneg_left (by positivity) b (v.bounds n).2,
    div_le_div_of_nonneg_left (by positivity) (by positivity) (v.bounds n).1⟩

theorem before (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) (n N : ℕ)
    (e : N<10*radius a (n+1)) :
    (cnt (total a p C) N:ℝ) < (2:ℝ)^((expN a n:ℝ)-lo n+5) := by
  have sub : total a p C ∩ Icc 1 N ⊆ through a p C n := by
    rintro x ⟨u,_,g⟩
    obtain ⟨j,t⟩ := mem_iUnion.mp u
    refine ⟨j,le_of_not_gt fun d => ?_,t⟩
    have y := (strict_radius h).monotone (Nat.succ_le_of_lt d)
    exact e.not_ge ((Nat.mul_le_mul_left 10 y).trans (t.1.1.trans g))
  have le : (cnt (total a p C) N:ℝ) ≤ 30 * ratio a p n :=
    (Nat.cast_le.mpr (Set.ncard_le_ncard sub (through_finite _ _ _ _))).trans (through_bound h v C n)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (2:ℝ)^(5:ℝ) = 32 by norm_num]
  linarith only [le,(bounds_ratio a v n).2,room h v n]

theorem at_end (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) {n : ℕ} (e : 10 ≤ n) :
    (cnt (total a p C) (radius a (n+1)):ℝ) < (radius a (n+1):ℝ)^(1-cut a) := by
  have u := before h v C n (radius a (n+1)) (by have := rad_pos a (n+1); omega)
  refine u.trans_le ?_
  rw [radius,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (edge_margin h e)

theorem fails (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) {c : ℝ} (q : c ≤ cut a) :
    ¬largeFor c (total a p C) := by
  intro t
  obtain ⟨m,w⟩ := eventually_atTop.mp t
  let n := m+10
  have y : m ≤ radius a (n+1) :=
    le_trans (by unfold n;omega : m ≤ n+1) ((strict_radius h).id_le _)
  have l : (1:ℝ) ≤ radius a (n+1) := by exact_mod_cast (rad_pos a (n+1))
  exact (at_end h v C (n:=n) (by unfold n;omega)).not_ge
    ((Real.rpow_le_rpow_of_exponent_le l (sub_le_sub_left q _)).trans (w _ y))

#print axioms strict_radius
#print axioms bounds_ratio
#print axioms before
#print axioms at_end
#print axioms fails
end
end TP01.Quadratic
