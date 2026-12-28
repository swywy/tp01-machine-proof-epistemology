/- TP01. Transport the preceding Std comparison of actual witnesses. -/
import PredicateCount
import Frequency
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import FiniteTransfer
set_option autoImplicit false
open Set Filter
open scoped Pointwise
namespace TP01.Common

theorem pos (X : ℕ → Prop) : Rank.Pos X ↔ Positive {n | X n} := by
  simp only [Rank.Pos,Positive,count_hit]

theorem double_set (X : ℕ → Prop) :
    {n | Rank.pair X n} = {n | X n} + {n | X n} := by
  ext n
  rw [Set.mem_add]
  exact ⟨fun ⟨a,b,x,y,e⟩ => ⟨a,x,b,y,e⟩,fun ⟨a,x,b,y,e⟩ => ⟨a,b,x,y,e⟩⟩

theorem split_pos {Y : Set ℕ} (h : Positive Y) :
    ∃ T O : Set ℕ, Y=T ∪ O ∧ Disjoint T O ∧ Positive (T+T) ∧ Positive (O+O) := by
  let X := fun n => n ∈ Y
  obtain ⟨T,O,cov,d,t,o⟩ := Rank.two_colors ((pos X).mpr h)
  have ht := (pos _).mp t
  have ho := (pos _).mp o
  rw [double_set] at ht ho
  exact ⟨{n | T n},{n | O n},Set.ext cov,Set.disjoint_left.mpr (fun i => d i),ht,ho⟩

theorem literal_sets :
    (0 < liminf (ratio {n | Zone.A n}) atTop) ∧
    (0 < liminf (ratio {n | Bases.B n}) atTop) := by
  exact ⟨(positive_iff _).mp ((pos _).mp Bases.lower_A),
    (positive_iff _).mp ((pos _).mp Bases.lower_B)⟩

#print axioms pos
#print axioms double_set
#print axioms split_pos
#print axioms literal_sets
end TP01.Common
