/- The same existential output permits sharply different profiles
of re-use by exponent. For any 0<q<1 we can realize a closed or an
open threshold at q inside any sufficiently dense good set. -/
import Uniform12
set_option autoImplicit false
open Filter Set
namespace TP01.Range
open Thin
noncomputable section
variable {A : Set ℕ} {q b c : ℝ}

def weight (q : ℝ) (n : ℕ) := (n:ℝ)^(1-q)

theorem weight_pos : ∀ᶠ n in atTop, 0 < weight q n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  exact Real.rpow_pos_of_pos (by exact_mod_cast h) _

theorem weight_mono (h : q<1) : Monotone (weight q) :=
  fun _ _ u => Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr u) (sub_nonneg.mpr h.le)

theorem weight_grows (h : q<1) : Tendsto (weight q) atTop atTop :=
  (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop

theorem up (u : b ≤ c) (h : largeFor b A) : largeFor c A := by
  unfold largeFor at *
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n g t
  exact (Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ)≤n by exact_mod_cast t) (sub_le_sub_left u 1)).trans g

theorem dominates (u : b<q) (h : largeFor b A) :
    Tendsto (rel A (weight q)) atTop atTop := by
  have r : Tendsto (fun n : ℕ => (n:ℝ)^(q-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr u)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro k
  unfold largeFor at h
  filter_upwards [h,r.eventually_ge_atTop k,weight_pos (q:=q),
                  eventually_gt_atTop (0:ℕ)] with n v e t l
  apply (le_div_iff₀ t).mpr
  apply (mul_le_mul_of_nonneg_right e t.le).trans
  rw [weight,←Real.rpow_add (show (0:ℝ)<n by exact_mod_cast l),
      show q-b+(1-q) = 1-b by ring]
  exact v

theorem above (u : q<c) (h : ample A (weight q)) : largeFor c A := by
  obtain ⟨p,hp,g⟩ := h
  have r : Tendsto (fun n : ℕ => (n:ℝ)^(c-q)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr u)).comp tendsto_natCast_atTop_atTop
  unfold largeFor
  filter_upwards [g,r.eventually_ge_atTop (1/p),weight_pos (q:=q),
                  weight_pos (q:=c),eventually_gt_atTop (0:ℕ)] with n v e t l np
  have a : 1 ≤ p * (n:ℝ)^(c-q) := (div_le_iff₀' hp).mp e
  have d := mul_le_mul_of_nonneg_right a l.le
  rw [one_mul,mul_assoc,weight,←Real.rpow_add (show (0:ℝ)<n by exact_mod_cast np),
      show c-q+(1-c) = 1-q by ring] at d
  exact d.trans ((le_div_iff₀ t).mp v)

theorem below (u : b<q) (h : finitePos A (weight q)) : ¬largeFor b A :=
  fun v => (fixed_iff.mp h).2 (dominates u v)

theorem lower_test : largeFor q A ↔ ∀ᶠ n in atTop, 1 ≤ rel A (weight q) n := by
  unfold largeFor
  constructor
  · intro h
    filter_upwards [h,weight_pos (q:=q)] with n g t
    exact (le_div_iff₀ t).mpr ((one_mul _).trans_le g)
  · intro h
    filter_upwards [h,weight_pos (q:=q)] with n g t
    simpa only [one_mul] using (le_div_iff₀ t).mp g

theorem closed_cut (h : liminf (rel A (weight q)) atTop = 2) :
    ∀ c, largeFor c A ↔ q ≤ c := by
  have pos : finitePos A (weight q) := (by norm_num : (0:ℝ)<2).trans_eq h.symm
  have high : largeFor q A := by
    have g : 1 < liminf (rel A (weight q)) atTop := by rw [h]; norm_num
    rw [liminf_eq] at g
    apply lower_test.mpr
    by_contra e
    have t : sSup {p : ℝ | ∀ᶠ n in atTop, p ≤ rel A (weight q) n} ≤ 1 := by
      apply Real.sSup_le _ zero_le_one
      intro p hp
      exact le_of_not_gt fun r => e (Filter.Eventually.mono hp (fun _ v => r.le.trans v))
    exact g.not_ge t
  exact fun _ => ⟨fun t => le_of_not_gt (fun u => below u pos t),fun u => up u high⟩

theorem open_cut (h : liminf (rel A (weight q)) atTop = 1/2) :
    ∀ c, largeFor c A ↔ q < c := by
  have pos : finitePos A (weight q) := (by norm_num : (0:ℝ)<1/2).trans_eq h.symm
  have low : ¬largeFor q A := by
    intro s
    obtain ⟨_,C,u⟩ := positive_real_iff.mp (show 0 < liminf (rel A (weight q)) atTop from pos)
    let S := {p : ℝ | ∀ᶠ n in atTop, p ≤ rel A (weight q) n}
    have t : BddAbove S := by
      refine ⟨C, fun c hc => ?_⟩
      obtain ⟨_,v,w⟩ := (u.and_eventually hc).exists
      exact w.trans v
    have l : 1 ≤ liminf (rel A (weight q)) atTop := by
      rw [liminf_eq]
      exact le_csSup t (lower_test.mp s)
    rw [h] at l
    norm_num at l
  exact fun _ => ⟨fun t => lt_of_not_ge (fun u => low (up u t)),
                  fun u => above u (fixed_iff.mp pos).1⟩

#print axioms weight_pos
#print axioms weight_mono
#print axioms weight_grows
#print axioms up
#print axioms dominates
#print axioms above
#print axioms below
#print axioms lower_test
#print axioms closed_cut
#print axioms open_cut
end
end TP01.Range
