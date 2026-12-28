/- Compile any two-quantifier problem over a primitive recursive
relation into a primitive recursive pulse stream. Reuse the verified
finite-elimination argument without imposing an oracle on the input. -/
import DiagEnd
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {X : Type} [Primcodable X]
abbrev Matrix (X : Type) := X → ℕ → ℕ → Prop
def regular (Q : Matrix X) :=
  PrimrecPred fun p : X × ℕ × ℕ => Q p.1 p.2.1 p.2.2
def sigma (Q : Matrix X) (x : X) := ∃ i,∀ j,Q x i j

def defeated (Q : Matrix X) (x : X) (j s : ℕ) :=
  j≤s ∧ ∀ i<j+1,∃ k<s+1,¬Q x i k

def alert (Q : Matrix X) (x : X) (s : ℕ) :=
  ∃ j<s+1, defeated Q x j s ∧ ∀ b<s, ¬defeated Q x j b

omit [Primcodable X] in
theorem alerts_iff (Q : Matrix X) (x : X) :
    (∀ᶠ s in atTop, ¬alert Q x s) ↔ sigma Q x :=
  quiet (fun _ i j _ => Q x i j) 0 (fun _ => 0)

variable {Q : Matrix X}
theorem loss_pr' (a : regular Q) :
    PrimrecPred fun p : X × ℕ × ℕ => defeated Q p.1 p.2.1 p.2.2 := by
  have g : PrimrecRel fun (r : (X × ℕ × ℕ) × ℕ) k => ¬Q r.1.1 r.2 k :=
    (a.comp ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))).not
  have f : PrimrecRel fun (p : X × ℕ × ℕ) i => ∃ k<p.2.2+1, ¬Q p.1 i k :=
    bounded_ex (X:=(X × ℕ × ℕ) × ℕ) g (succ.comp (snd.comp (snd.comp fst)))
  exact (nat_le.comp (fst.comp snd) (snd.comp snd)).and
    (bounded_all (X:=X × ℕ × ℕ) f (succ.comp (fst.comp snd)))

theorem alert_pr (a : regular Q) : PrimrecPred fun p : X × ℕ => alert Q p.1 p.2 := by
  have g : PrimrecRel fun (r : (X × ℕ) × ℕ) k => ¬defeated Q r.1.1 r.2 k :=
    ((loss_pr' a).comp ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))).not
  have f : PrimrecRel fun (p : X × ℕ) j => defeated Q p.1 j p.2 ∧ ∀ b<p.2,¬defeated Q p.1 j b :=
    ((loss_pr' a).comp ((fst.comp fst).pair (snd.pair (snd.comp fst)))).and
      (bounded_all (X:=(X × ℕ) × ℕ) g (snd.comp fst))
  exact bounded_ex (X:=X × ℕ) f (succ.comp snd)

#print axioms alerts_iff
#print axioms loss_pr'
#print axioms alert_pr

end
end TP01.Size.EndCode
