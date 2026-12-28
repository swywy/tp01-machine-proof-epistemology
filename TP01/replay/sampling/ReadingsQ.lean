/- From target quotas to estimates on the actual sets. The comparison
with a sampled power is safe throughout a window or fails again
at a later time, regardless of how other windows are set. -/
import Quotas
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling.Supply.Calendar
open Thin Range Inquiry Size
noncomputable section
variable {U : Set ℕ} {m : ℕ} {S : Set ℝ} {p : Supply U m}
variable (r : p.Calendar S) (b : ℕ → Prop)

def out := select U (r.quotaAt b)
theorem sub : r.out b ⊆ U := subset _ _

theorem front {k : ℕ} (h : k≤m) : k∈r.out b ↔ k∈U := by
  have e : ∀ n≤m, drop U (r.quotaAt b) n=0 := by
    intro n y
    have w := low U (r.quotaAt b) (le_refl n)
    rw [held,Nat.sub_eq_zero_of_le ((cnt_upper _ _).trans (y.trans (r.keep b n)))] at w
    exact Nat.eq_zero_of_le_zero w
  exact ⟨fun g => g.1,fun u => ⟨u,(e _ (by omega : k-1≤m)).trans (e _ h).symm⟩⟩

theorem hits {n : ℕ} (h : p.K ≤ n) : r.quotaAt b n ≤ cnt (r.out b) n := by
  have y := quota U (r.monotone b) n
  rw [min_eq_right (p.fits (r.light_quota b) h)] at y
  exact y

theorem lower {q : ℝ} {n : ℕ} (h : p.K≤n) (s : 2≤q*root n)
    (e : demand root q n ≤ r.quotaAt b n) : q/2 ≤ rel (r.out b) root n := by
  have z := (Nat.cast_le (α:=ℝ)).mpr (e.trans (r.hits b h))
  have t : 0<n := by have := p.first;omega
  apply (le_div_iff₀ (Strip.root_positive t)).mpr
  unfold demand at z
  linarith only [z,s,Nat.lt_floor_add_one (q*root n)]

theorem lower_span {i n : ℕ} (a : r.span i n) : p.coeff i/2 ≤ rel (r.out b) root n :=
  r.lower b ((r.ready i).first.trans a.1) ((r.ready i).floor _ a.1) (r.at_span b a)

theorem normal {n : ℕ} (u : r.x 0≤n) (e : r.quotaAt b n=p.base n) :
    p.a/2 ≤ rel (r.out b) root n := by
  have t := (r.ready 0).floor _ u
  have v := t.trans (mul_le_mul_of_nonneg_right (p.cs 0)
    (by exact Real.sqrt_nonneg _ : 0≤root n))
  exact r.lower b ((r.ready _).first.trans u) v ((le_max_right _ _).trans_eq e.symm)

theorem later_low {n : ℕ} (u : p.K≤n) :
    ∃ j≥n, j≤n^3 ∧ rel (r.out b) root j ≤ p.a := by
  obtain ⟨j,l,w,v⟩ := p.near (r.light_quota b) (r.monotone b) u
  have z : 0<j := by have := p.first;omega
  refine ⟨j,l,w,(div_le_iff₀ (Strip.root_positive z)).mpr ?_⟩
  rw [out,v]
  exact r.light_quota b _ (u.trans l)

theorem sq_root (n : ℕ) : root (n^2)=root n*root n := by
  rw [root,root,Nat.cast_pow,Real.sqrt_sq (by positivity),Real.mul_self_sqrt (by positivity)]

theorem dip {i : ℕ} (z : b i) :
    ∃ j≥r.x i, rel (r.out b) root j ≤ p.coeff i := by
  let x := r.x i
  have xp : 0<x := r.positive i
  have up : x ≤ x^6 := Nat.le_self_pow (by decide) _
  have k : p.K ≤ x^6 := (r.ready _).first.trans up
  obtain ⟨j,l,w,v⟩ := p.near (r.light_quota b) (r.monotone b) k
  have e : j≤x^18 := by rw [←pow_mul] at w; exact w
  refine ⟨j,up.trans l,(div_le_iff₀ (Strip.root_positive (xp.trans_le (up.trans l)))).mpr ?_⟩
  rw [out,v]
  apply (Nat.cast_le.mpr (r.cap b z e)).trans
  rw [alt,Nat.cast_max]
  refine max_le ?_ (Nat.floor_le (mul_nonneg (p.cp _).le (Real.sqrt_nonneg _)))
  refine (p.base_light _ ((r.ready i).first.trans (r.cube i))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (root_mono l) (p.cp _).le)
  have y : p.a ≤ p.coeff i*root (x^3) :=
    p.small.trans ((by norm_num : (1/4:ℝ)≤2).trans ((r.ready i).floor _ (r.cube i)))
  rw [show x^6=(x^3)^2 by rw [←pow_mul],sq_root,←mul_assoc]
  exact mul_le_mul_of_nonneg_right y (Real.sqrt_nonneg _)

#print axioms sub
#print axioms front
#print axioms hits
#print axioms lower
#print axioms lower_span
#print axioms normal
#print axioms later_low
#print axioms sq_root
#print axioms dip
end
end TP01.Sampling.Supply.Calendar
