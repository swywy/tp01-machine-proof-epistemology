/- The nonenumerability claim concerns finite code indices in a fixed
context, with no noncomputable oracle as input. Nothing in it implies
that validation of an individual proof is undecidable. -/
import Frame
import Gate
set_option autoImplicit false
open Filter Set Nat.Partrec
namespace TP01.Scripts
open Thin Range Inquiry Size
noncomputable section

namespace Frame
variable {U F : Set ℕ} {T : Tables} {n : ℕ} (f : Frame U T F n)

def forward (e : Code) : Cell U T F n := f.mix (fun k => gate e k)
def backward (e : Code) : Cell U T F n := f.mix (fun k => ¬gate e k)
def yesF (e : Code) := (f.forward e).readout
def noB (e : Code) := ¬(f.backward e).readout

theorem correctF (e : Code) : f.yesF e ↔ ¬stops e := by
  refine ⟨fun v w => f.active _ (gate_complete w) v,fun t => f.inactive _ ?_⟩
  exact Eventually.of_forall fun _ g => t (gate_sound g)

theorem correctB (e : Code) : f.noB e ↔ ¬stops e := by
  constructor
  · intro v w
    exact v (f.inactive (fun k => ¬gate e k)
      ((gate_complete w).mono fun _ g h => h g))
  · intro t
    exact f.active (fun k => ¬gate e k) (Eventually.of_forall fun _ g => t (gate_sound g))

theorem no_enumeration : ¬REPred f.yesF ∧ ¬REPred f.noB := by
  have a : f.yesF=(fun e => ¬stops e) := funext fun e => propext (f.correctF e)
  have b : f.noB=(fun e => ¬stops e) := funext fun e => propext (f.correctB e)
  rw [a,b]
  exact ⟨no_complete_list,no_complete_list⟩

theorem no_algorithm : ¬ComputablePred f.yesF ∧ ¬ComputablePred f.noB :=
  ⟨fun t => f.no_enumeration.1 t.to_re,fun t => f.no_enumeration.2 t.to_re⟩

theorem one_change (e : Code) :
    (∀ᶠ k in atTop, (¬gate e k ↔ f.yesF e)) ∧ (∀ i j, i≤j → gate e i → gate e j) :=
  ⟨(gate_limit e).mono fun _ h => (not_congr h).trans (f.correctF _).symm,
    fun _ _ h => gate_stable h⟩

theorem missed_cases (listF listB : Code → Prop)
    (r : REPred listF) (s : REPred listB)
    (g : ∀ e, listF e → f.yesF e) (h : ∀ e, listB e → f.noB e) :
    (∃ e, f.yesF e ∧ ¬listF e) ∧ (∃ e, f.noB e ∧ ¬listB e) := by
  constructor
  · by_contra! z
    have eq : listF=f.yesF := funext fun e => propext ⟨g e,z e⟩
    exact f.no_enumeration.1 (eq ▸ r)
  · by_contra! z
    have eq : listB=f.noB := funext fun e => propext ⟨h e,z e⟩
    exact f.no_enumeration.2 (eq ▸ s)

end Frame

theorem any_record {U F : Set ℕ} {T : Tables} {n : ℕ} (h : Cell.divided U T F n) :
    ∃ f : Frame U T F n, (¬REPred f.yesF ∧ ¬REPred f.noB) ∧
      ∀ e : Code, (f.yesF e ↔ ¬stops e) ∧ (f.noB e ↔ ¬stops e) := by
  obtain ⟨f⟩ := frame_iff.mpr h
  exact ⟨f,f.no_enumeration,fun e => ⟨f.correctF e,f.correctB e⟩⟩

#print axioms Frame.correctF
#print axioms Frame.correctB
#print axioms Frame.no_enumeration
#print axioms Frame.no_algorithm
#print axioms Frame.one_change
#print axioms Frame.missed_cases
#print axioms any_record
end
end TP01.Scripts
