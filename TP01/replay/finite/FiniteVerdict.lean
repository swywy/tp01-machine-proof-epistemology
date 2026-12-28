/- One and the same simple background record works for every prefix
length. The primitive recursive membership family is uniform in e,k
after that prefix has been fixed. -/
import TwoGuesses
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {A : Set ℕ}

def demand2 (A : Set ℕ) :=
  P A ∧ critical A ∧ escapes A ∧ (PrimrecPred fun k => k∈A) ∧
  short (table A) ∧ simple (table A) ∧
  (∀ (X : Type) [Primcodable X] (f : X → Prop) (m : ℕ),
      realized A m f ↔ two_block f) ∧
  (∀ m : ℕ, ∃ B : I → Cell A (table A) A m,
    (PrimrecPred fun p : I × ℕ => p.2∈(B p.1).obj.1) ∧
    (∀ x, ¬escapes (B x).obj.1 ∧ value (B x).obj.1=2 ∧
        ∀ q : ℝ, q ≠ 2 → (Edge.target q (B x) ↔ q<2)) ∧
    (∀ e, Edge.target 2 (B e) ↔ opposite e) ∧
    two_guesses (fun e => Edge.target 2 (B e)) ∧
    no_one (fun e => Edge.target 2 (B e)) ∧
    ¬REPred (fun e => Edge.target 2 (B e)) ∧
    ¬REPred (fun e => ¬Edge.target 2 (B e)))

theorem certificate (a : PrimrecPred fun k => k∈A) (e : escapes A)
    (u : P A) (t : critical A) : demand2 A := by
  refine ⟨u,t,e,a,description t,simple_table t a,
    fun _ _ f m => exact_class a e u t f m,fun m => ?_⟩
  obtain ⟨B,h,l,r⟩ := compile a e u t critical_code.1 m
  have v : (fun e => Edge.target 2 (B e)) = opposite :=
    funext fun x => propext (r x).symm
  have w : no_one (fun e => Edge.target 2 (B e)) := v.symm ▸ critical_code.2
  exact ⟨B,h,l,fun x => (r x).symm,v.symm ▸ two critical_code.1,w,neither w⟩

theorem application (a : PrimrecPred fun k => k∈A) (u : P A) (v : allExponents A) :
    demand2 (high A) :=
  certificate (high_pr a v) (high_escape v) (high_good u v) (high_critical v)

#print axioms certificate
#print axioms application

end
end TP01.Size.EndCode
