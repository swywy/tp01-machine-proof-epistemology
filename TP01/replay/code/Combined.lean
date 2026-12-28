/- Put the two polarities in a single finite language. A one-change
limit method exists even though neither verdict class is r.e. -/
import Judgement
set_option autoImplicit false
open Filter Set Nat.Partrec
namespace TP01.Scripts
open Thin Range Inquiry Size
noncomputable section

abbrev Index := Bool × Code
def phase (i : Index) (k : ℕ) := gate i.2 k = i.1
def guess (i : Index) (k : ℕ) := ¬phase i k

theorem phase_primitive : PrimrecPred fun p : Index × ℕ => phase p.1 p.2 :=
  Primrec.eq.comp (gate_primitive.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    (Primrec.fst.comp Primrec.fst)

theorem guess_primitive : PrimrecPred fun p : Index × ℕ => guess p.1 p.2 :=
  phase_primitive.not

theorem one_flip (i : Index) (a b c : ℕ) (u : a ≤ b) (v : b ≤ c) :
    (guess i a ↔ guess i b) ∨ (guess i b ↔ guess i c) := by
  by_cases t : gate i.2 b
  · right
    have g := gate_stable v t
    unfold guess phase
    rw [t,g]
  · left
    have g : ¬gate i.2 a := fun k => t (gate_stable u k)
    unfold guess phase
    rw [Bool.eq_false_iff.mpr t,Bool.eq_false_iff.mpr g]

theorem preimage {p : Index → Prop} (h : REPred p) (b : Bool) :
    REPred fun e : Code => p (b,e) :=
  Partrec.comp h ((Computable.const b).pair Computable.id)

namespace Frame
variable {U F : Set ℕ} {T : Tables} {n : ℕ} (f : Frame U T F n)

def script (i : Index) := f.mix (phase i)
def answer (i : Index) := (f.script i).readout

theorem yes_side (e : Code) : f.answer (true,e) ↔ f.yesF e := Iff.rfl

theorem no_side (e : Code) : ¬f.answer (false,e) ↔ f.noB e := by
  have z : phase (false,e)=(fun k => ¬gate e k) :=
    funext fun _ => propext Bool.eq_false_iff
  unfold answer script noB backward
  rw [z]

theorem two_sides :
    (¬REPred f.answer) ∧ (¬REPred fun i => ¬f.answer i) :=
  ⟨fun h => f.no_enumeration.1 ((preimage h true).of_eq f.yes_side),
    fun h => f.no_enumeration.2 ((preimage h false).of_eq f.no_side)⟩

theorem correct_guess (i : Index) :
    ∀ᶠ k in atTop, guess i k ↔ f.answer i := by
  rcases i with ⟨b,e⟩
  cases b
  · filter_upwards [gate_limit e] with k g
    have z : ¬f.answer (false,e) ↔ ¬stops e := (f.no_side e).trans (f.correctB e)
    change (¬gate e k = false) ↔ _
    have y : (gate e k = false) ↔ ¬f.answer (false,e) :=
      Bool.eq_false_iff.trans ((not_congr g).trans z.symm)
    exact (not_congr y).trans not_not
  · filter_upwards [gate_limit e] with k g
    exact (not_congr g).trans ((f.correctF e).symm.trans (f.yes_side e).symm)

def effective := PrimrecPred (fun k => k ∈ f.low.obj.1) ∧
  PrimrecPred (fun k => k ∈ f.high.obj.1)

theorem membership_primitive (h : f.effective) :
    PrimrecPred fun p : Index × ℕ => p.2 ∈ (f.script p.1).obj.1 :=
  (h.1.comp Primrec.snd).or (phase_primitive.and (h.2.comp Primrec.snd))

end Frame
#print axioms phase_primitive
#print axioms guess_primitive
#print axioms one_flip
#print axioms preimage
#print axioms Frame.yes_side
#print axioms Frame.no_side
#print axioms Frame.two_sides
#print axioms Frame.correct_guess
#print axioms Frame.membership_primitive
end
end TP01.Scripts
