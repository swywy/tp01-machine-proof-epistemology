/- Start with the target max(m, floor(a sqrt n)). During a marked
stage cap this target by a flat part followed by a smaller multiple of
sqrt n. The least allowed value is nondecreasing in n. -/
import Schedules
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling.Supply
open Thin Range Inquiry Size
noncomputable section
open scoped Classical
variable {U : Set ℕ} {m : ℕ} {S : Set ℝ}
variable (p : Supply U m)

def base (n : ℕ) := max m (demand root p.a n)
theorem monotone_base : Monotone p.base := fun _ _ h =>
  max_le_max le_rfl (mono_demand root_mono p.pos h)

theorem base_light : p.light p.base := by
  intro n t
  have w := p.buffer _ t
  have e : 0≤p.a*root n := by linarith only [w,Nat.cast_nonneg (α:=ℝ) m]
  rw [base,Nat.cast_max]
  exact max_le (by linarith only [w]) (Nat.floor_le e)

namespace Calendar
variable {p : Supply U m} (r : p.Calendar S) (b : ℕ → Prop)

def alt (i n : ℕ) := max (p.base (r.x i^3)) (demand root (p.coeff i) n)

def allowed (n k : ℕ) := k=p.base n ∨
  ∃ i, b i ∧ n≤r.x i^18 ∧ k=r.alt i n

theorem exists_allowed (n : ℕ) : ∃ k, r.allowed b n k := ⟨_,.inl rfl⟩
def quotaAt (n : ℕ) := Nat.find (r.exists_allowed b n)

theorem is_allowed (n : ℕ) : r.allowed b n (r.quotaAt b n) := Nat.find_spec _
theorem basic (n : ℕ) : r.quotaAt b n ≤ p.base n :=
  Nat.find_min' (r.exists_allowed b n) (.inl rfl)

theorem cap {i n : ℕ} (t : b i) (l : n≤r.x i^18) :
    r.quotaAt b n ≤ r.alt i n :=
  Nat.find_min' (r.exists_allowed b n) (.inr ⟨i,t,l,rfl⟩)

theorem keep (n : ℕ) : m ≤ r.quotaAt b n := by
  rcases r.is_allowed b n with y|⟨i,_,_,y⟩
  · rw [y];exact le_max_left _ _
  · rw [y];exact (le_max_left _ _).trans (le_max_left _ _)

theorem monotone : Monotone (r.quotaAt b) := by
  intro n k h
  rcases r.is_allowed b k with y|⟨i,z,v,y⟩
  · exact (r.basic b n).trans ((p.monotone_base h).trans_eq y.symm)
  · rw [y]
    exact (r.cap b z (h.trans v)).trans
      (max_le_max le_rfl (mono_demand root_mono (p.cp _) h))

theorem light_quota : p.light (r.quotaAt b) := fun n h =>
  (Nat.cast_le.mpr (r.basic b n)).trans (p.base_light n h)

theorem change {n : ℕ} (h : r.quotaAt b n ≠ p.base n) :
    ∃ i, b i ∧ r.x i^3 < n ∧ n ≤ r.x i^18 ∧ r.quotaAt b n=r.alt i n := by
  obtain ⟨i,t,v,y⟩ := (r.is_allowed b n).resolve_left h
  have l : p.base (r.x i^3) ≤ r.quotaAt b n := (le_max_left _ _).trans_eq y.symm
  exact ⟨i,t,lt_of_not_ge fun z => h (le_antisymm (r.basic b n)
    ((p.monotone_base z).trans l)),v,y⟩

theorem at_span {i n : ℕ} (h : r.span i n) :
    demand root (p.coeff i) n ≤ r.quotaAt b n := by
  by_cases y : r.quotaAt b n = p.base n
  · rw [y]
    exact le_trans (Nat.floor_mono (mul_le_mul_of_nonneg_right (p.cs i)
      (Real.sqrt_nonneg _))) (le_max_right _ _)
  · obtain ⟨j,_,u,v,w⟩ := r.change b y
    have z := r.unique h (show r.span j n from ⟨(r.cube j).trans u.le,v⟩)
    subst j
    rw [w]
    exact le_max_right _ _

theorem quota_comp {y : ℕ → Prop} {n : ℕ} (w : ∀ i<n, b i → y i) :
    r.quotaAt y n ≤ r.quotaAt b n := by
  by_cases h : r.quotaAt b n=p.base n
  · exact (r.basic y n).trans_eq h.symm
  obtain ⟨i,t,u,v,e⟩ := r.change b h
  have j := (r.grows.id_le i).trans_lt ((r.cube i).trans_lt u)
  exact (r.cap y (w i j t) v).trans_eq e.symm

#print axioms is_allowed
#print axioms basic
#print axioms cap
#print axioms keep
#print axioms monotone
#print axioms light_quota
#print axioms change
#print axioms at_span
#print axioms quota_comp
end Calendar
#print axioms monotone_base
#print axioms base_light
end
end TP01.Sampling.Supply
