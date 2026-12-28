/- A family of disjoint windows that miss intermediate sampled powers.
All signals use exactly the same windows. -/
import Horizon
import Gaps
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section
variable {U : Set ℕ} {m : ℕ} {S : Set ℝ}

namespace Supply
variable (p : Supply U m)
def coeff (i : ℕ) := p.a * d i
theorem cp (i : ℕ) : 0 < p.coeff i := mul_pos p.pos (dpos _)
theorem cs (i : ℕ) : p.coeff i ≤ p.a := mul_le_of_le_one_right p.pos.le (dsmall i).le
theorem tiny {r : ℝ} (g : 0<r) : ∀ᶠ i in atTop, p.coeff i < r := by
  obtain ⟨j,v⟩ := cofinal (div_pos g p.pos)
  filter_upwards [eventually_ge_atTop j] with i l
  exact (lt_div_iff₀' p.pos).mp ((danti.antitone l).trans_lt v)

structure Ready (i x : ℕ) : Prop where
  first : p.K≤x
  floor : ∀ n≥x, 2≤p.coeff i*root n
  future : ∀ n : ℕ, x≤n → Real.exp (-(d i * Real.log n)) ≤ p.coeff i/2

theorem pick (h : ¬covers S) (i prev : ℕ) :
    ∃ x>prev, p.Ready i x ∧ gap S (p.coeff i) x := by
  have b := p.cp i
  have l : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,u⟩ := eventually_atTop.mp ((root_grows.eventually_ge_atTop (2/p.coeff i)).and
    (l.eventually_ge_atTop (-Real.log (p.coeff i/2) / d i)))
  obtain ⟨x,q,v⟩ := gaps h b (max (prev+1) (max K p.K))
  refine ⟨x,by omega,⟨by omega,fun n e => (div_le_iff₀' b).mp (u n (by omega)).1,?_⟩,v⟩
  intro n e
  have t := (div_le_iff₀' (dpos i)).mp (u n (by omega)).2
  exact (Real.exp_le_exp.mpr (by linarith only [t])).trans_eq (Real.exp_log (half_pos b))

structure Calendar (S : Set ℝ) where
  x : ℕ → ℕ
  ready : ∀ i, p.Ready i (x i)
  holes : ∀ i, gap S (p.coeff i) (x i)
  sep : ∀ i, x i ^ 18 < x (i+1)

def arrange (h : ¬covers S) : p.Calendar S := by
  choose k good using p.pick h
  let x := Nat.rec (motive:=fun _ => ℕ) (k 0 0) fun i z => k (i+1) (z^18)
  have a : ∀ i, p.Ready i (x i) ∧ gap S (p.coeff i) (x i) := by
    rintro (_|n)
    · exact (good 0 0).2
    · exact (good (n+1) (x n ^ 18)).2
  exact ⟨x,fun i => (a i).1,fun i => (a i).2,fun i => (good (i+1) (x i ^ 18)).1⟩

namespace Calendar
variable {p : Supply U m} (r : p.Calendar S)

theorem grows : StrictMono r.x := strictMono_nat_of_lt_succ fun i =>
  lt_of_le_of_lt (Nat.le_self_pow (by decide : (18:ℕ)≠0) _) (r.sep i)

theorem start (i : ℕ) : 2≤r.x i := p.first.trans (r.ready i).first
theorem positive (i : ℕ) : 0<r.x i := lt_of_lt_of_le (by decide) (r.start i)

def span (i n : ℕ) := r.x i ≤ n ∧ n≤(r.x i)^18

theorem unique {i j n : ℕ} (u : r.span i n) (v : r.span j n) : i=j := by
  rcases lt_trichotomy i j with q|q|q
  · exact (u.2.not_gt ((r.sep i).trans_le ((r.grows.monotone q).trans v.1))).elim
  · exact q
  · exact (v.2.not_gt ((r.sep j).trans_le ((r.grows.monotone q).trans u.1))).elim

theorem later {i j n : ℕ} (u : r.span i n) (v : r.x j≤n) : j ≤ i :=
  le_of_not_gt fun w => u.2.not_gt ((r.sep i).trans_le ((r.grows.monotone w).trans v))

theorem cube (i : ℕ) : r.x i ≤ (r.x i)^3 := Nat.le_self_pow (by decide) _

theorem width (i : ℕ) : (r.x i)^3 ≤ (r.x i)^18 :=
  Nat.pow_le_pow_right (r.positive _) (by decide)

end Calendar
#print axioms cp
#print axioms cs
#print axioms tiny
#print axioms pick
#print axioms arrange
#print axioms Calendar.grows
#print axioms Calendar.start
#print axioms Calendar.positive
#print axioms Calendar.unique
#print axioms Calendar.later
#print axioms Calendar.width
end Supply
end
end TP01.Sampling
