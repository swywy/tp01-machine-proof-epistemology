/- The threshold is an open cut, and there is no positive eventual
coefficient even at the threshold. Thus the real-valued lower limit
is not positive at *any* exponent of this particular family. -/
import Envelope
set_option autoImplicit false
open Set Filter
namespace TP01.Quadratic
open Thin Cubic Range
noncomputable section
variable {a : ℕ} {p C : ℕ → ℕ} {c : ℝ}

theorem sharp_margin (h : 2 ≤ a) {n : ℕ} {m : ℝ} (v : 10+2*m ≤ (n:ℝ)) :
    (expN a n:ℝ) - lo n + 5 + m ≤ (expN a (n+1):ℝ)*(1-cut a) := by
  have b : (a:ℝ) ≠ 0 := by positivity
  have z : (expN a (n+1):ℝ) * cut a = ((n:ℝ)+1+2*a)^2/2 := by
    unfold expN cut
    push_cast
    field_simp
  rw [mul_sub,z]
  have y : 2 ≤ (a:ℝ) := by exact_mod_cast h
  unfold expN lo
  push_cast
  nlinarith only [v,y]

theorem sharp_end (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) {n : ℕ}
    {m : ℝ} (e : 10+2*m ≤ (n:ℝ)) :
    (cnt (total a p C) (radius a (n+1)):ℝ) * (2:ℝ)^m <
      (radius a (n+1):ℝ)^(1-cut a) := by
  have u := before h v C n (radius a (n+1)) (by have := rad_pos a (n+1); omega)
  refine (mul_lt_mul_of_pos_right u (by positivity : 0<(2:ℝ)^m)).trans_le ?_
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),radius,Nat.cast_pow,Nat.cast_ofNat,
      ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sharp_margin h e)

theorem no_amplitude (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) (q : c ≤ cut a) :
    ¬ample (total a p C) (weight c) := by
  rintro ⟨d,t,u⟩
  obtain ⟨k,f⟩ := eventually_atTop.mp u
  obtain ⟨m,g⟩ := pow_unbounded_of_one_lt (1/d) (by norm_num : (1:ℝ)<2)
  obtain ⟨i,j⟩ := exists_nat_gt (10+2*(m:ℝ))
  let n := i+k
  have a0 : 10+2*(m:ℝ) ≤ (n:ℝ) := j.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  let N := radius a (n+1)
  have l : k ≤ N := le_trans (by unfold n;omega : k ≤ n+1) ((strict_radius h).id_le _)
  have w : (1:ℝ) ≤ N := by exact_mod_cast (rad_pos a (n+1))
  have r : (0:ℝ) < N := by linarith only [w]
  have pos := Real.rpow_pos_of_pos r (1-c)
  have t' : d*(N:ℝ)^(1-c) ≤ (cnt (total a p C) N:ℝ) := (le_div_iff₀ pos).mp (f _ l)
  have b : (1:ℝ) ≤ (2:ℝ)^(m:ℝ)*d := by
    rw [Real.rpow_natCast]
    exact ((div_lt_iff₀ t).mp g).le
  have g' := (Real.rpow_le_rpow_of_exponent_le w (sub_le_sub_left q 1))
  have z := mul_le_mul_of_nonneg_right b pos.le
  have x := mul_le_mul_of_nonneg_right t' (by positivity : 0 ≤ (2:ℝ)^(m:ℝ))
  have y : (cnt (total a p C) N:ℝ)*(2:ℝ)^(m:ℝ) < (N:ℝ)^(1-cut a) := sharp_end h v C a0
  linarith only [z,g',x,y]

theorem exact_profile (h : 2 ≤ a) (v : Dyadic p) (s : SizeFact a p C) (c : ℝ) :
    (largeFor c (total a p C) ↔ cut a<c) ∧
    (ample (total a p C) (weight c) ↔ cut a<c) ∧
    ¬finitePos (total a p C) (weight c) := by
  have z : largeFor c (total a p C) ↔ cut a<c :=
    ⟨fun e => lt_of_not_ge fun q => fails h v C q e,over h v s⟩
  refine ⟨z,?_⟩
  rcases lt_or_ge (cut a) c with q|q
  · obtain ⟨d,r,g⟩ := exists_between q
    have y := dominates g (over h v s r)
    exact ⟨iff_of_true (unbounded_ampleness y).1 q,(unbounded_ampleness y).2⟩
  · have x := no_amplitude h v C q
    exact ⟨iff_of_false x q.not_gt,fun e => x (eventual_of_real e)⟩

#print axioms sharp_margin
#print axioms sharp_end
#print axioms no_amplitude
#print axioms exact_profile
end
end TP01.Quadratic
