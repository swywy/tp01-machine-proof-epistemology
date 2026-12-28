/- Replace the choice of contacts in Window by a bounded search.
The constants may depend on the fixed source and disclosed prefix. -/
import Schedule
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {A C : Set ℕ} {m D K : ℕ}

theorem make (h : escapes A) (a : PrimrecPred fun k => k∈A) (m : ℕ) :
    ∃ w : Window A 2 m, Primrec w.grid.J := by
  obtain ⟨v⟩ := build_window h (show (1:ℝ)<2 by norm_num) m
  obtain ⟨J,y,l⟩ := schedule a h v.K v.R
  have u := fun i => spec (l i) v.lower
  let g : Grid A (patched A 2 v.R) (v.R+2) v.K :=
    ⟨v.grid.sub,J,fun i => (u i).1,fun i => (u i).2.1,v.grid.slack⟩
  exact ⟨⟨v.R,v.K,v.seed,v.posR,v.order,g,v.pos,v.lower,v.space,fun i => (u i).2.2⟩,y⟩

variable {X : Type} [Primcodable X] {b : X → Stream} (w : Grid A C D K)

theorem aux_pr (a : PrimrecPred fun k => k∈A) (c : PrimrecPred fun k => k∈C) :
    Primrec₂ (Grid.aux (A:=A) (C:=C) (D:=D)) := by
  have x := count_pr c
  have y : Primrec fun n => cnt A n-cnt C n := nat_sub.comp (count_pr a) x
  exact nat_sub.comp (const D)
    (nat_add.comp (nat_sub.comp (x.comp fst) (x.comp snd))
      (nat_sub.comp (y.comp snd) (y.comp fst)))

theorem pulse_pr (a : PrimrecPred fun k => k∈A) (c : PrimrecPred fun k => k∈C)
    (v : Primrec w.J) (u : PrimrecPred fun x : X × ℕ => b x.1 x.2) :
    Primrec fun t : (X × ℕ) × ℕ => w.pulse (b t.1.1) t.1.2 t.2 :=
  Primrec.ite (u.comp ((fst.comp fst).pair snd))
    ((aux_pr a c).comp (v.comp snd) (snd.comp fst)) (const 0)

theorem max_loss (b' : Stream) (n : ℕ) :
    w.loss b' n = Nat.findGreatest (fun j => ∃ i<n+1,w.pulse b' n i=j) D := by
  have y : ∃ i<n+1, w.pulse b' n i=w.loss b' n := by
    obtain ⟨i,z⟩ := (w.bounds b' n).2.2
    by_cases t : i<n+1
    · exact ⟨i,t,z⟩
    rw [w.early b' (by omega)] at z
    exact ⟨n,by omega,(w.early b' (by omega)).trans z⟩
  have l := (w.bounds b' n).2.1
  apply le_antisymm (Nat.le_findGreatest l y)
  obtain ⟨i,_,t⟩ := Nat.findGreatest_spec (P:=fun j => ∃ i<n+1,w.pulse b' n i=j) l y
  exact t.symm.trans_le ((w.bounds b' n).1 i)

theorem loss_pr (a : PrimrecPred fun k => k∈A) (c : PrimrecPred fun k => k∈C)
    (v : Primrec w.J) (u : PrimrecPred fun x : X × ℕ => b x.1 x.2) :
    Primrec fun t : X × ℕ => w.loss (b t.1) t.2 := by
  have j : PrimrecRel fun t : X × ℕ => fun z => ∃ i<t.2+1,w.pulse (b t.1) t.2 i=z :=
    bounded_ex (X:=(X × ℕ) × ℕ) (r:=fun r i => w.pulse (b r.1.1) r.1.2 i=r.2)
      (Primrec.eq.comp ((pulse_pr w a c v (b:=b) u).comp ((fst.comp fst).pair snd))
        (snd.comp fst)) (succ.comp (snd.comp fst))
  exact (nat_findGreatest (const D) j).of_eq fun _ => (max_loss w _ _).symm

#print axioms make
#print axioms aux_pr
#print axioms pulse_pr
#print axioms max_loss
#print axioms loss_pr

end
end TP01.Size.EndCode
