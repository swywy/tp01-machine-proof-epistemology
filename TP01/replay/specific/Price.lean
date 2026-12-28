/- Exact interface criterion for one set to work for all exponents.
No prime lower bound of dyadic size is imposed. -/
import Interface
set_option autoImplicit false
open Set Filter
namespace TP01.Selector
open Quadratic Thin Cubic
noncomputable section
variable {a : ℕ} {p C : ℕ → ℕ} {d : ℝ}

theorem close (h : 2≤a) (b : 0<d) :
    ∀ᶠ n in atTop, (14*radius a (n+1):ℝ) ≤ (radius a n:ℝ)^(1+d) := by
  obtain ⟨k,r⟩ := exists_nat_gt (4/d)
  filter_upwards [eventually_ge_atTop k] with n u
  have ah : (2:ℝ)≤a := by exact_mod_cast h
  let x := (n:ℝ)+2*a
  have z : 4 ≤ x*d :=
    ((div_lt_iff₀ b).mp (r.trans_le (show (k:ℝ)≤x by
      have y : (k:ℝ) ≤ n := by exact_mod_cast u
      unfold x;linarith only [y,ah]))).le
  have f : 4 ≤ x := by unfold x;linarith only [ah,Nat.cast_nonneg (α:=ℝ) n]
  have y : (a:ℝ)*(x+1)^2+4 ≤ a*x^2*(1+d) := by
    have e := mul_le_mul_of_nonneg_left z (by positivity : 0≤(a:ℝ)*x)
    have g := mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) a)
    linarith only [e,g,ah]
  have w : (expN a (n+1):ℝ)+4 ≤ expN a n*(1+d) := by
    unfold expN
    push_cast
    unfold x at y
    linarith only [y]
  have low : (14*radius a (n+1):ℝ) ≤ (2:ℝ)^(expN a (n+1)+4) := by
    rw [pow_add,radius,Nat.cast_pow,Nat.cast_ofNat,mul_comm 14]
    gcongr
    norm_num
  refine low.trans ?_
  rw [radius,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
      ←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  exact w

theorem paid (h : 2≤a) (v : Limits p) (s : SizeFact a p C) (g : cheap a p) :
    allExponents (total a p C) := by
  intro c t
  let d := min c 1/2
  have z : 0<d := half_pos (lt_min t one_pos)
  have ly : 0≤1-2*d := by unfold d;linarith only [min_le_right c 1]
  have le : 2*d≤c := by unfold d;linarith only [min_le_left c 1]
  obtain ⟨j,u⟩ := eventually_atTop.mp ((close h z).and (g d z))
  have r : StrictMono (fun n => 14*radius a n) :=
    fun _ _ e => Nat.mul_lt_mul_of_pos_left (strict_radius h e) (by decide)
  unfold largeFor
  filter_upwards [eventually_ge_atTop (14*radius a j)] with N e
  obtain ⟨n,m,l,w⟩ := Quadratic.bracket _ r e
  obtain ⟨y,b⟩ := u n m
  have a1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := rad_pos a j;omega)
  have a2 : (1:ℝ) ≤ radius a n := by exact_mod_cast rad_pos a n
  have a3 := one_pos.trans_le a2
  have mul : (N:ℝ) ≤ 14*radius a (n+1) := by exact_mod_cast w.le
  refine (Real.rpow_le_rpow_of_exponent_le a1 (sub_le_sub_left le 1)).trans ?_
  refine (Real.rpow_le_rpow (Nat.cast_nonneg N) (mul.trans y) ly).trans ?_
  rw [←Real.rpow_mul a3.le]
  refine (Real.rpow_le_rpow_of_exponent_le a2
    (show (1+d)*(1-2*d) ≤ 1-d by nlinarith only [sq_nonneg d])).trans ?_
  rw [Real.rpow_sub a3,Real.rpow_one]
  refine le_trans ?_ (lower h v s l)
  exact div_le_div_of_nonneg_left a3.le (by exact_mod_cast v.mod_pos n) b

theorem required (h : 2≤a) (v : Limits p) (g : allExponents (total a p C)) :
    cheap a p := by
  intro d t
  let z := d/2
  have b : 0 < z := half_pos t
  obtain ⟨j,l⟩ := eventually_atTop.mp (g z b)
  have grows : Tendsto (fun n => (radius a n:ℝ)^z) atTop atTop :=
    (tendsto_rpow_atTop b).comp (tendsto_natCast_atTop_atTop.comp
      (strict_radius h).tendsto_atTop)
  filter_upwards [grows.eventually_ge_atTop 30,eventually_ge_atTop j] with n y i
  have o := (l (radius a n) (i.trans ((strict_radius h).id_le n))).trans (upper h v C n)
  have u : (0:ℝ) < radius a n := by exact_mod_cast rad_pos a n
  have m : (0:ℝ) < lengthN p n := by exact_mod_cast v.mod_pos n
  rw [Real.rpow_sub u,Real.rpow_one,ratio,←mul_div_assoc,
      div_le_div_iff₀ (Real.rpow_pos_of_pos u z) m] at o
  have r : (lengthN p n:ℝ) ≤ 30*(radius a n:ℝ)^z := by
    apply le_of_mul_le_mul_left _ u
    linarith only [o]
  refine r.trans ((mul_le_mul_of_nonneg_right y (Real.rpow_pos_of_pos u z).le).trans_eq ?_)
  rw [←Real.rpow_add u,show z+z=d by exact add_halves d]

theorem criterion (h : 2≤a) (v : Limits p) (s : SizeFact a p C) :
    allExponents (total a p C) ↔ cheap a p :=
  ⟨required h v,paid h v s⟩

#print axioms close
#print axioms paid
#print axioms required
#print axioms criterion
end
end TP01.Selector
