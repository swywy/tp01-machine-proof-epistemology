/- During a changed count, a gap extends to at least four times the current
position. The test at the new point compensates for a difference of one. -/
import Registers
set_option autoImplicit false
open Set Filter
namespace TP01.Reading.Layout
open Thin Cubic Range
noncomputable section
variable (T : Layout) (H H' : Bits) {i n : ℕ}

theorem pause (l : T.x i ≤ n) (v : n < 44*base i) :
    cnt T.fixed (4*(n+1)) = cnt T.fixed n := by
  have e : T.fixed ∩ Icc 1 (4*(n+1)) = T.fixed ∩ Icc 1 n := by
    ext a
    refine ⟨fun w => ⟨w.1,w.2.1,?_⟩,fun w => ⟨w.1,w.2.1,by have := w.2.2;omega⟩⟩
    have f := w.2.2
    obtain ⟨j,g⟩ := w.1
    have z : 10*base j ≤ a ∧ a≤T.x j := by
      have q := T.place j
      rcases g with d|d
      · have := T.box j _ d
        omega
      · omega
    rcases lt_trichotomy j i with p|p|p
    · have := spread p
      have := T.place j
      have := T.place i
      omega
    · subst j;omega
    · have := spread p
      omega
  exact congrArg Set.ncard e

theorem step_once (l : T.x i ≤ n) (v : n < 44*base i) :
    cnt (T.assembly H) (4*(n+1)) ≤ cnt (T.assembly H') n + 1 := by
  have e : T.reached H (4*(n+1)) ⊆ insert i (T.reached H' n) := by
    intro j h
    change T.y H j ≤ 4*(n+1) at h
    rcases lt_trichotomy j i with p|p|p
    · have := spread p
      have := T.ybounds H' j
      have := T.place i
      exact .inr (show T.y H' j ≤ n by omega)
    · exact .inl p
    · have := spread p
      have := T.ybounds H j
      omega
  have d := Set.ncard_le_ncard e ((T.finite_reached H' n).insert i)
  have u := Set.ncard_insert_le i (T.reached H' n)
  rw [counts,counts,T.pause l v]
  omega

theorem deep (l : T.x i ≤ n) (v : n < 44*base i) :
    1≤n ∧ n+1 ≤ (cnt (T.assembly H) n)^2 := by
  have x := T.place i
  have y := bpos i
  have t : T.D i ⊆ T.assembly H ∩ Icc 1 n := by
    intro a g
    have := T.box i _ g
    exact ⟨.inl ⟨_,.inl g⟩,by omega,by omega⟩
  have g : volume i ≤ cnt (T.assembly H) n :=
    (T.dense i).trans (Set.ncard_le_ncard t ((finite_Icc _ _).inter_of_right _))
  exact ⟨by omega,(Nat.succ_le_of_lt v).trans ((capacity i).trans (Nat.pow_le_pow_left g _))⟩

theorem deficit_location (e : cnt (T.assembly H') n < cnt (T.assembly H) n) :
    ∃ i, T.x i ≤ n ∧ n < 44 * base i := by
  have q : ¬ T.reached H n ⊆ T.reached H' n := by
    intro s
    have t := Set.ncard_le_ncard s (T.finite_reached H' n)
    rw [counts,counts] at e
    omega
  obtain ⟨i,v,w⟩ := Set.not_subset.mp q
  change T.y H i ≤ n at v
  change ¬T.y H' i ≤ n at w
  have g := T.ybounds H i
  have g' := T.ybounds H' i
  exact ⟨i,by omega,by omega⟩

#print axioms pause
#print axioms step_once
#print axioms deep
#print axioms deficit_location
end
end TP01.Reading.Layout
