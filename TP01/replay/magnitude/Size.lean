/- A second task on the same domain of sets. Keep the power profile
fixed, while the normalized counting function may or may not escape
to infinity. All quantities here are real-valued. -/
import Complete
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry
noncomputable section

def factor (i : ℕ) := (i:ℝ)+3
def thinAt (U : Set ℕ) (i : ℕ) := select U (demand root (factor i))
def eps (t : ℕ) := (1/2:ℝ)-d (t+1)

theorem root_eq : root = weight (1/2) := by
  funext n
  rw [root,weight,Real.sqrt_eq_rpow,show (1:ℝ)-1/2=1/2 by norm_num]

theorem positive (i : ℕ) : 0 < factor i := by unfold factor; positivity

theorem eventually_large {U : Set ℕ} (v : Tendsto (rel U root) atTop atTop) (i r : ℕ) :
    ∀ᶠ n in atTop, factor i * root n + r ≤ (cnt U n:ℝ) := by
  have a := v
  filter_upwards [a.eventually_ge_atTop (factor i+r),root_grows.eventually_ge_atTop 1] with n q w
  have g := (le_div_iff₀ (by linarith only [w] : 0<root n)).mp q
  have t := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [g,t]

theorem near {U : Set ℕ} (v : Tendsto (rel U root) atTop atTop) (i t : ℕ) :
    ∀ᶠ n in atTop, (factor i-d t) * root n ≤ (cnt (thinAt U i) n:ℝ) := by
  have m := v
  have y : factor i-d t < factor i := sub_lt_self _ (dpos _)
  have u := eventually_high root_grows root_mono (positive i) (m.eventually_ge_atTop _) y
  filter_upwards [u,root_grows.eventually_gt_atTop 0] with n l h
  exact (le_div_iff₀ h).mp l

theorem return_often (U : Set ℕ) (i : ℕ) :
    ∃ᶠ n in atTop, (cnt (thinAt U i) n:ℝ) ≤ factor i * root n := by
  have y := often_low root_grows root_mono (positive i) U
  exact (y.and_eventually (root_grows.eventually_gt_atTop 0)).mono
    (fun _ g => (div_le_iff₀ g.2).mp g.1)

theorem escape (t i : ℕ) :
    ∀ᶠ n in atTop, ((i:ℝ)+4) * root n < weight (eps t) n := by
  have g : Tendsto (fun n : ℕ => (n:ℝ)^d (t+1)) atTop atTop :=
    (tendsto_rpow_atTop (dpos _)).comp tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually_gt_atTop ((i:ℝ)+4),root_grows.eventually_gt_atTop 0,
                  eventually_gt_atTop (0:ℕ)] with n h l b
  refine (mul_lt_mul_of_pos_right h l).trans_eq ?_
  rw [root_eq,weight,weight,←Real.rpow_add (show (0:ℝ)<n by exact_mod_cast b),eps,
      show d (t+1) + (1-1/2) = 1-(1/2-d (t+1)) by ring]

theorem eps_hit {c : ℝ} (h : c<1/2) : ∀ᶠ t in atTop, c ≤ eps t := by
  obtain ⟨i,g⟩ := cofinal (sub_pos.mpr h)
  filter_upwards [eventually_ge_atTop i] with t b
  unfold eps
  linarith only [g,danti.antitone (b.trans (Nat.le_succ t))]

structure Stage (U : Set ℕ) (i t r l s : ℕ) : Prop where
  first : r<l
  last : l<s
  off : ∀ n≥l, ((t:ℝ)+2) * root n + r ≤ (cnt U n:ℝ)
  on : ∀ n≥l, (factor i-d t) * root n ≤ (cnt (thinAt U i) n:ℝ)
  buffer : cnt (thinAt U i) l + r ≤ cnt U l
  low : (cnt (thinAt U i) s:ℝ)+l < (factor i+d t) * root s
  deficient : (factor i+d t) * root s < weight (eps t) s

theorem next_stage {U : Set ℕ} (v : Tendsto (rel U root) atTop atTop) (i t r : ℕ) :
    ∃ l s, Stage U i t r l s := by
  have q : ∀ᶠ n in atTop, ((t:ℝ)+2) * root n + r ≤ (cnt U n:ℝ) := by
    filter_upwards [eventually_large v t r,root_grows.eventually_gt_atTop 0] with n a h
    unfold factor at a
    linarith only [a,h]
  have zz : ∀ᶠ n in atTop, (factor i+d t) * root n < weight (eps t) n := by
    filter_upwards [escape t i,root_grows.eventually_gt_atTop 0] with n u b
    have e : factor i+d t ≤ (i:ℝ)+4 := by unfold factor; linarith only [dsmall t]
    exact (mul_le_mul_of_nonneg_right e b.le).trans_lt u
  obtain ⟨N,u⟩ := eventually_atTop.mp q
  obtain ⟨K,w⟩ := eventually_atTop.mp (near v i t)
  obtain ⟨l,m,a,y,x,z⟩ := ((return_often U i).and_eventually
    ((eventually_large v i r).and ((eventually_gt_atTop r).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop K))))).exists
  obtain ⟨s,o,g,b,j⟩ := ((return_often U i).and_eventually
    (zz.and ((root_grows.eventually_gt_atTop ((l:ℝ)/d t)).and
    (eventually_gt_atTop l)))).exists
  refine ⟨l,s,y,j,fun _ h => u _ (x.trans h),fun _ h => w _ (z.trans h),?_,?_,g⟩
  · exact_mod_cast ((add_le_add_left m (r:ℝ)).trans a)
  · have g := (div_lt_iff₀ (dpos t)).mp b
    linarith only [o,g]

#print axioms root_eq
#print axioms positive
#print axioms eventually_large
#print axioms near
#print axioms return_often
#print axioms escape
#print axioms eps_hit
#print axioms next_stage
end
end TP01.Size
