/- The same row events that encode failure of the uniform exponent test
can encode success of the positive real liminf test on a different family.
All these new sets share a uniform lower bound of two square roots. -/
import Bands
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
namespace Strip
variable {U : Set ℕ} (p : Strip U row) (x : ℕ → Prop)

theorem root_positive {n : ℕ} (g : 0<n) : 0 < root n :=
  Real.sqrt_pos.mpr (by exact_mod_cast g)

theorem on_lower {n t : ℕ} (u : p.start t≤n) (v : n≤p.start (t+1)) :
    factor (row t)-d t ≤ rel (p.out x) root n := by
  have e : 0<n := by have := (p.ok t).first; omega
  exact (le_div_iff₀ (root_positive e)).mpr (p.lower_keep x u v)

theorem off_lower {n t : ℕ} (h : ¬x t) (u : p.start t≤n) (v : n≤p.start (t+1)) :
    (t:ℝ)+2 ≤ rel (p.out x) root n := by
  have e : 0<n := by have := (p.ok t).first; omega
  exact (le_div_iff₀ (root_positive e)).mpr (p.lower_free x h u v)

theorem at_edge {t : ℕ} (h : x t) :
    rel (p.out x) root (p.edge (t+1)) < factor (row t)+d t := by
  have e : 0<p.edge (t+1) := by have := (p.ok t).last; omega
  exact (div_lt_iff₀ (root_positive e)).mpr (p.spoil x h)

theorem minimum {n : ℕ} (h : p.start 0≤n) :
    2 ≤ rel (p.out x) root n := by
  obtain ⟨t,_,u,v⟩ := p.locate h
  have l := p.on_lower x u v.le
  unfold factor at l
  linarith only [l,dsmall t,Nat.cast_nonneg (α:=ℝ) (row t)]

theorem plenty : ample (p.out x) root :=
  ⟨2,by norm_num,eventually_atTop.mpr ⟨_,fun _ h => p.minimum x h⟩⟩

theorem admissible (a : P U) : P (p.out x) :=
  hereditary a (p.sub _) (infinite root_grows (p.plenty _))

theorem half_tail {c : ℝ} (g : 1/2≤c) : tail (p.out x) c (p.start 0) := by
  intro n h
  have m : 1≤n := by have := (p.ok 0).first; omega
  have low := (le_div_iff₀ (root_positive m)).mp
    ((by norm_num : (1:ℝ)≤2).trans (p.minimum x h))
  rw [one_mul,root_eq] at low
  exact (weaker g m).trans low

theorem escape_iff : Tendsto (rel (p.out x) root) atTop atTop ↔
    ∀ k, ∀ᶠ t in atTop, x t → k < row t := by
  constructor
  · intro h k
    obtain ⟨N,u⟩ := eventually_atTop.mp (h.eventually_ge_atTop ((k:ℝ)+4))
    filter_upwards [eventually_ge_atTop N] with t v w
    have l := u _ ((v.trans (Nat.le_succ t)).trans (p.edges.id_le (t+1)))
    have y := p.at_edge x w
    unfold factor at y
    exact_mod_cast (show (k:ℝ) < (row t:ℝ) by linarith only [l,y,dsmall t])
  · intro h
    apply tendsto_atTop.mpr
    intro z
    obtain ⟨k,b⟩ := exists_nat_gt z
    obtain ⟨N,u⟩ := eventually_atTop.mp (h k)
    filter_upwards [eventually_ge_atTop (p.start (max N k))] with n g
    obtain ⟨t,w,l,r⟩ := p.locate g
    by_cases y : x t
    · have v : (k:ℝ) < row t := by exact_mod_cast u t (le_of_max_le_left w) y
      have m := p.on_lower x l r.le
      unfold factor at m
      linarith only [b,v,m,dsmall t]
    · have v : (k:ℝ) ≤ t := by exact_mod_cast le_of_max_le_right w
      linarith only [b,v,p.off_lower x y l r.le]

theorem polarity (l : Plan U row) :
    finitePos (p.out x) root ↔ ¬ allExponents (l.out x) := by
  rw [fixed_iff,and_iff_right (p.plenty x),p.escape_iff x,l.exact_events x]

theorem no_small {c : ℝ} (g : c<1/2) (h : ∃ᶠ t in atTop, x t) :
    ¬largeFor c (p.out x) := by
  intro y
  obtain ⟨N,u⟩ := eventually_atTop.mp y
  obtain ⟨t,z,b,v⟩ := (h.and_eventually ((eps_hit g).and (eventually_ge_atTop N))).exists
  have m := u _ ((v.trans (Nat.le_succ t)).trans (p.edges.id_le _))
  have d : 1 ≤ p.edge (t+1) := by have := (p.ok t).last; omega
  exact ((p.spoil x z).trans (p.ok t).deficient).not_ge ((weaker b d).trans m)

theorem same_profile (h : ∃ᶠ t in atTop, x t) (c : ℝ) :
    largeFor c (p.out x) ↔ 1/2≤c :=
  ⟨fun y => le_of_not_gt fun g => p.no_small x g h y,
    fun g => eventually_atTop.mpr ⟨_,p.half_tail x g⟩⟩

#print axioms root_positive
#print axioms on_lower
#print axioms off_lower
#print axioms at_edge
#print axioms minimum
#print axioms plenty
#print axioms admissible
#print axioms half_tail
#print axioms escape_iff
#print axioms polarity
#print axioms no_small
#print axioms same_profile
end Strip
end
end TP01.Size
