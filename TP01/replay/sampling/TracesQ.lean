/- The eventual exponent profile is strictly open at 1/2. Positive
amplitude is exactly eventual silence. All outputs are admissible. -/
import ReadingsQ
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size
noncomputable section

def openAt (A : Set ℕ) := ∀ c, largeFor c A ↔ 1/2<c

theorem open_value {A : Set ℕ} (u : openAt A) : finitePos A root ↔ ample A root := by
  have d : ¬escapes A := by
    intro g
    have e : largeFor (1/2) A := lower_test.mpr (by rw [←root_eq];exact g.eventually_ge_atTop _)
    exact (lt_irrefl (1/2:ℝ)) ((u _).mp e)
  rw [fixed_iff]
  exact ⟨And.left,fun h => ⟨h,d⟩⟩

namespace Supply.Calendar
variable {U : Set ℕ} {m : ℕ} {S : Set ℝ} {p : Supply U m}
variable (r : p.Calendar S) (b : ℕ → Prop)

theorem ample_iff :
    ample (r.out b) root ↔ ∀ᶠ t in atTop, ¬b t := by
  constructor
  · rintro ⟨y,h,u⟩
    obtain ⟨N,z⟩ := eventually_atTop.mp u
    filter_upwards [eventually_ge_atTop N,p.tiny h] with i v w e
    obtain ⟨j,l,g⟩ := r.dip b e
    exact w.not_ge ((z _ (v.trans ((r.grows.id_le i).trans l))).trans g)
  · intro h
    obtain ⟨N,u⟩ := eventually_atTop.mp h
    refine ⟨p.a/2,half_pos p.pos,?_⟩
    filter_upwards [eventually_ge_atTop (r.x N)] with n v
    refine r.normal b ((r.grows.monotone (Nat.zero_le N)).trans v) ?_
    by_contra w
    obtain ⟨i,t,z,l,_⟩ := r.change b w
    exact u i (r.later ⟨(r.cube i).trans z.le,l⟩ v) t

theorem safe {c : ℝ} {i : ℕ} (h : d i≤ c-1/2) :
    tail (r.out b) c (r.x i) := by
  intro n u
  have t : 0<n := (r.positive i).trans_le u
  have g : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n from t))
  rw [Sampling.test t]
  by_cases y : r.quotaAt b n=p.base n
  · have w := (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right h g))).trans ((r.ready i).future n u)
    exact w.trans ((div_le_div_of_nonneg_right (p.cs _) (by norm_num : (0:ℝ)≤2)).trans
      (r.normal b ((r.grows.monotone (Nat.zero_le _)).trans u) y))
  · obtain ⟨j,_,z,v,_⟩ := r.change b y
    have k : r.span j n := ⟨(r.cube j).trans z.le,v⟩
    have a := (danti.antitone (r.later k u)).trans h
    exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right a g))).trans
      (((r.ready j).future n k.1).trans (r.lower_span b k))

theorem profile : openAt (r.out b) := by
  intro c
  constructor
  · intro h
    by_contra! z
    have g := lower_test.mp (up z h)
    rw [←root_eq] at g
    obtain ⟨N,u⟩ := eventually_atTop.mp g
    obtain ⟨j,l,_,w⟩ := r.later_low b (le_max_left p.K N)
    exact (by norm_num : (1/4:ℝ)<1).not_ge
      ((u j (le_of_max_le_right l)).trans (w.trans p.small))
  · intro e
    obtain ⟨i,h⟩ := cofinal (sub_pos.mpr e)
    exact eventually_atTop.mpr ⟨_,r.safe b h.le⟩

theorem good (a : P U) : P (r.out b) := by
  have g := (r.profile b (3/4)).mpr (by norm_num)
  exact hereditary a (r.sub b) (infinite (weight_grows (by norm_num : (3/4:ℝ)<1))
    ⟨1,one_pos,lower_test.mp g⟩)

#print axioms ample_iff
#print axioms safe
#print axioms profile
#print axioms good
end Supply.Calendar
#print axioms open_value
end
end TP01.Sampling
