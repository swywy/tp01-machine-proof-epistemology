/- Both nonzero branches of the trichotomy are attained, even with
arbitrarily long fixed prefixes. -/
import ThreeCases
import Spacing
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling.Sheet
open Thin Cubic Range Inquiry Size TP01.Test
noncomputable section
open scoped Classical
variable {U A : Set ℕ}

def leftOpen (c : ℝ) := 1/2<c
def leftClosed (c : ℝ) := 1/2≤c

theorem split_open (h : P A) (a : ample A root) (s : A ⊆ U) (m : ℕ) :
    split U A m leftOpen := by
  obtain ⟨p⟩ := available a m
  have g : ¬covers (∅ : Set ℝ) := by
    rintro ⟨_,_,r,y,w⟩
    obtain ⟨_,z,_⟩ := w r y le_rfl
    exact z
  let r := p.arrange g
  let f := fun b => (⟨⟨r.out b,(r.sub b).trans s,r.good b h⟩,
    r.profile b,fun _ u => r.front b u.le⟩ : Sheet U A m leftOpen)
  refine ⟨f (fun _ => False),f (fun _ => True),?_,?_⟩
  · exact (open_value (r.profile _)).mpr ((r.ample_iff _).mpr (Eventually.of_forall (fun _ t => t)))
  · intro v
    have z := (r.ample_iff (fun _ => True)).mp ((open_value (r.profile _)).mp v)
    exact z.exists.choose_spec trivial

theorem split_closed (h : P A) (c : critical A) (e : escapes A) (s : A ⊆ U) (m : ℕ) :
    split U A m leftClosed := by
  have z : Cell.divided U (table A) A m :=
    Cell.alternative.mpr ⟨⟨⟨A,s,h⟩,rfl,fun _ _ => Iff.rfl⟩,c,e⟩
  let f := fun B : Cell U (table A) A m =>
    (⟨B.obj,fun x => (iff_of_eq (congrFun (congrArg Prod.fst B.recorded) x)).trans (c x),B.front⟩ :
        Sheet U A m leftClosed)
  obtain ⟨X,Y,t,u⟩ := z
  exact ⟨f X,f Y,t,u⟩

theorem open_cost (h : P A) (a : ample A root) (s : A ⊆ U)
    (m : ℕ) (S : Set ℝ) (b : ℕ) :
    exact_cost (inspect S b) (verdict (U:=U) (F:=A) (m:=m) (L:=leftOpen))
      (if covers S then 0 else 2) := by
  have z := trichotomy (U:=U) (F:=A) (m:=m) (L:=leftOpen) S b
  rw [if_pos (split_open h a s m),if_neg (show ¬ leftOpen (1/2) from lt_irrefl _)] at z
  exact z

theorem closed_cost (h : P A) (c : critical A) (e : escapes A) (s : A ⊆ U)
    (m : ℕ) (S : Set ℝ) (b : ℕ) :
    exact_cost (inspect S b) (verdict (U:=U) (F:=A) (m:=m) (L:=leftClosed)) 3 :=
  height_closed (le_refl _) (split_closed h c e s m) S b

#print axioms split_open
#print axioms split_closed
#print axioms open_cost
#print axioms closed_cost
end
end TP01.Sampling.Sheet
