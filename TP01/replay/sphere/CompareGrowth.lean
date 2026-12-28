/- Compare only the task family L(d). Strict comparison forces
infinitely many differences in the direction of the stronger answer. -/
import Stable
set_option autoImplicit false
open Filter Set
namespace TP01.Sphere
open Thin Range
noncomputable section
variable {A B : Set ℕ} {x y : ℝ}

def tells (A : Set ℕ) (x : ℝ) := ∀ d, largeFor d A ↔ x<d

def outruns (A B : Set ℕ) :=
  (∀ d, largeFor d B → largeFor d A) ∧
  (∃ d, largeFor d A ∧ ¬largeFor d B) ∧ (A \ B).Infinite

theorem different (u : tells A x) (v : tells B y) (h : x<y) (k : y<1) :
    (A \ B).Infinite := by
  intro f
  obtain ⟨n,w⟩ := f.bddAbove
  have r : ∀ᶠ i in atTop, i∈A → i∈B :=
    (eventually_gt_atTop n).mono fun i b g =>
      Classical.byContradiction fun z => b.not_ge (w ⟨g,z⟩)
  obtain ⟨m,l⟩ := Scripts.difference r
  obtain ⟨d,g,q⟩ := exists_between h
  have z := dominates q ((u _).mpr g)
  apply (lt_irrefl y)
  apply (v _).mp
  filter_upwards [z.eventually_ge_atTop 2,(weight_grows k).eventually_ge_atTop (m:ℝ),
    weight_pos (q:=y)] with i a t e
  have b := (le_div_iff₀ e).mp a
  have c := (Nat.cast_le (α:=ℝ)).mpr (l i)
  rw [Nat.cast_add] at c
  change weight y i ≤ _
  linarith only [b,c,t]

theorem contrast (u : tells A x) (v : tells B y) (h : x<y) (k : y<1) :
    outruns A B :=
  ⟨fun _ z => (u _).mpr (h.trans ((v _).mp z)),⟨y,(u _).mpr h,
     mt (v _).mp (lt_irrefl _)⟩,different u v h k⟩

theorem compare_iff (u : tells A x) (v : tells B y) (k : y<1) :
    outruns A B ↔ x<y := by
  refine ⟨?_,fun h => contrast u v h k⟩
  rintro ⟨_,⟨d,g,h⟩,_⟩
  exact ((u d).mp g).trans_le (le_of_not_gt (mt (v d).mpr h))

#print axioms different
#print axioms contrast
#print axioms compare_iff
end
end TP01.Sphere
