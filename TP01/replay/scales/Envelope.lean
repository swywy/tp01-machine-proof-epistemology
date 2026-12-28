/- Two estimates hold on entire ranges, not just at selected endpoints. -/
import Pressure
set_option autoImplicit false
open Filter Set
namespace TP01.Quadratic
open Thin Cubic
noncomputable section
variable {a : ℕ} {p : ℕ → ℕ} {c : ℝ}

theorem bracket (R : ℕ → ℕ) (h : StrictMono R) {j N : ℕ} (g : R j ≤ N) :
    ∃ n≥j, R n ≤ N ∧ N<R (n+1) := by
  have hh : ∃ m, N < R m := ⟨N+1,h.id_le _⟩
  have t := Nat.find_spec hh
  have u : j < Nat.find hh := h.lt_iff_lt.mp (g.trans_lt t)
  let n := Nat.find hh-1
  have b : n+1=Nat.find hh := by unfold n; omega
  exact ⟨n,by omega,le_of_not_gt (Nat.find_min hh (show n<Nat.find hh by omega)),(by rw [b];exact t)⟩

theorem under (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) (q : c < cut a) :
    ∀ᶠ N : ℕ in atTop, (cnt (total a p C) N:ℝ) < (N:ℝ) ^ (1-c) := by
  obtain ⟨j,w⟩ := eventually_atTop.mp (left_margin h q)
  filter_upwards [eventually_ge_atTop (radius a j)] with N g
  obtain ⟨n,m,l,u⟩ := bracket (radius a) (strict_radius h) g
  have b : (0:ℝ) ≤ 1-c := by linarith only [q,cut_le h]
  have r : N < 10*radius a (n+1) := by omega
  refine (before h v C n N r).trans_le ?_
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr l : (radius a n:ℝ) ≤ N) b)
  rw [radius,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (w _ m)

def SizeFact (a : ℕ) (p C : ℕ → ℕ) :=
  ∀ n, 4 * (radius a n:ℝ) / lengthN p n - 1 ≤ ((block a p C n).ncard:ℝ)

theorem after (h : 2 ≤ a) (v : Dyadic p) {C : ℕ → ℕ} (s : SizeFact a p C)
    {n N : ℕ} (e : 14*radius a n ≤ N) :
    (2:ℝ)^((expN a n:ℝ)-hi n) ≤ (cnt (total a p C) N:ℝ) := by
  have sub : block a p C n ⊆ total a p C ∩ Icc 1 N := by
    intro x b
    refine ⟨mem_iUnion_of_mem n b,?_,b.1.2.trans e⟩
    have g := b.1.1
    have y := rad_pos a n
    omega
  have y : (block a p C n).ncard ≤ cnt (total a p C) N :=
    Set.ncard_le_ncard sub ((Set.finite_Icc _ _).inter_of_right _)
  have u : 4*ratio a p n - 1 ≤ ((block a p C n).ncard:ℝ) := by
    rw [ratio,←mul_div_assoc]
    exact s n
  refine (bounds_ratio a v n).1.trans (le_trans ?_ (Nat.cast_le.mpr y))
  linarith only [u,room h v n]

theorem over (h : 2 ≤ a) (v : Dyadic p) {C : ℕ → ℕ} (s : SizeFact a p C) (q : cut a < c) :
    largeFor c (total a p C) := by
  let d := min c 1
  have i : cut a < d := lt_min q (by linarith only [cut_le h])
  have z : (0:ℝ) ≤ 1-d := sub_nonneg.mpr (min_le_right _ _)
  obtain ⟨j,w⟩ := eventually_atTop.mp (right_margin h i)
  have b : StrictMono (fun n => 14*radius a n) :=
    fun _ _ e => Nat.mul_lt_mul_of_pos_left (strict_radius h e) (by decide)
  unfold largeFor
  filter_upwards [eventually_ge_atTop (14*radius a j)] with N g
  obtain ⟨n,m,l,u⟩ := bracket _ b g
  have one : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := rad_pos a j; omega)
  have ub : (N:ℝ) ≤ (2:ℝ)^(expN a (n+1)+4) := by
    have y : N ≤ 14*radius a (n+1) := u.le
    rw [pow_add]
    exact_mod_cast (show N ≤ 2^expN a (n+1) * 2^4 by unfold radius at y;omega)
  refine (Real.rpow_le_rpow_of_exponent_le one (sub_le_sub_left (min_le_left c 1) 1)).trans ?_
  refine (Real.rpow_le_rpow (Nat.cast_nonneg N) ub z).trans (le_trans ?_ (after h v s l))
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [w _ m]

#print axioms bracket
#print axioms under
#print axioms after
#print axioms over
end
end TP01.Quadratic
