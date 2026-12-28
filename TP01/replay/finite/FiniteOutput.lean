/- The whole membership procedure is uniformly primitive recursive
in the code and the queried position, not merely total on each slice. -/
import FiniteWindow
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {X : Type} [Primcodable X]
variable {A C : Set ℕ} {K D : ℕ} (w : Grid A C D K)
variable {b : X → Stream}

theorem out_pr (a : PrimrecPred fun k => k∈A) (c : PrimrecPred fun k => k∈C)
    (v : Primrec w.J) (u : PrimrecPred fun x : X × ℕ => b x.1 x.2) :
    PrimrecPred fun p : X × ℕ => p.2∈w.output (b p.1) := by
  have l := loss_pr w a c v (b:=b) u
  have z : Primrec fun p : X × ℕ => p.2-1 := nat_sub.comp snd (const 1)
  have zero : PrimrecPred fun p : X × ℕ => p.2=0 := Primrec.eq.comp snd (const 0)
  have g : PrimrecPred fun p : X × ℕ => cnt C (p.2-1)+w.loss (b p.1) p.2 <
      cnt C p.2 + w.loss (b p.1) (p.2-1) :=
    nat_lt.comp (nat_add.comp ((count_pr c).comp z) l)
      (nat_add.comp ((count_pr c).comp snd) (l.comp (fst.pair z)))
  refine ((a.comp snd).and ((zero.and (c.comp snd)).or (zero.not.and g))).of_eq ?_
  intro p
  by_cases t : p.2=0
  · simp [Grid.output,t]
  · simp [Grid.output,t]

theorem uniform {m : ℕ} (y : Window A 2 m)
    (a : PrimrecPred fun k => k∈A) (h : escapes A) (v : Primrec y.grid.J)
    (u : PrimrecPred fun x : X × ℕ => b x.1 x.2) :
    PrimrecPred fun p : X × ℕ => p.2∈y.B (b p.1) :=
  out_pr y.grid (b:=b) a (patch_two a h y.R) v u

#print axioms out_pr
#print axioms uniform

end
end TP01.Size.EndCode
