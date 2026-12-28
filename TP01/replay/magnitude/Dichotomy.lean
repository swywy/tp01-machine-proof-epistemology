/- The zero-or-three dichotomy for every fixed record, not merely
a worst case over different records. -/
import Within
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Cell
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical
variable {U F : Set ℕ} {T : Tables} {n : ℕ}

theorem every_split (h : divided U T F n) : rich U T F n := by
  obtain ⟨B,a,z⟩ := alternative.mp h
  exact reduction_at B a (arrange_from z row)

theorem three (h : divided U T F n) :
    exact_cost leaf (readout (U:=U) (T:=T) (F:=F) (n:=n)) 3 :=
  combine (lower (every_split h)) upper

theorem dichotomy :
    exact_cost leaf (readout (U:=U) (T:=T) (F:=F) (n:=n))
      (if divided U T F n then 3 else 0) := by
  by_cases h : divided U T F n
  · rw [if_pos h]
    exact three h
  · rw [if_neg h]
    exact trivial_read h

theorem nontrivial (a : P U) (v : allExponents U) :
    ∃ A : Domain U, ∀ m : ℕ,
       divided U (table A.1) A.1 m ∧
       exact_cost leaf (readout (U:=U) (T:=table A.1) (F:=A.1) (n:=m)) 3 ∧
       ∀ p : ℝ, (∃ B : Cell U (table A.1) A.1 m, value B.obj.1=p) ↔ p=0 ∨ 1≤p := by
  obtain ⟨A,g,_,h,_⟩ := one_table a v
  refine ⟨A,fun m => ?_⟩
  have b : divided U (table A.1) A.1 m :=
    alternative.mpr ⟨⟨A,rfl,fun _ _ => Iff.rfl⟩,h,g⟩
  exact ⟨b,three b,values b⟩

theorem threshold_sharp (a : P U) (v : allExponents U) (p : ℝ) (g : 1<p) :
    ∃ A B : Domain U, table A.1=table B.1 ∧
        (∃ N, lowerFrom A.1 p N) ∧ ¬(∃ N, lowerFrom B.1 p N) := by
  obtain ⟨A,h,_,t,_⟩ := one_table a v
  obtain ⟨B,s,u,e,r,_,_⟩ := fill_all t A.2.2 h (le_refl 1) 0
  refine ⟨A,⟨B,s.trans A.2.1,u⟩,e.symm,eventually_atTop.mp (h.eventually_ge_atTop p),?_⟩
  rintro ⟨N,k⟩
  have y : ∀ᶠ m in atTop,p ≤ rel B root m := eventually_atTop.mpr ⟨N,k⟩
  have z : finitePos B root := one_pos.trans_eq r.symm
  obtain ⟨_,C,l⟩ := positive_real_iff.mp (show 0 < liminf (rel B root) atTop from z)
  let S := {q : ℝ | ∀ᶠ n in atTop, q ≤ rel B root n}
  have w : BddAbove S := by
    refine ⟨C,fun _ b => ?_⟩
    obtain ⟨_,o,m⟩ := (l.and_eventually b).exists
    exact m.trans o
  have d : p ≤ value B := by
    unfold value
    rw [liminf_eq]
    exact le_csSup w y
  exact g.not_ge (d.trans_eq r)

#print axioms every_split
#print axioms three
#print axioms dichotomy
#print axioms nontrivial
#print axioms threshold_sharp
end
end TP01.Size.Cell
