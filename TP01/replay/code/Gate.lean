/- A finite program selects a bit by bounded evaluation.
The evaluation budget is a natural number. A script need not wait
for the unbounded computation to terminate. -/
import Mathlib.Computability.Halting
import Mathlib.Order.Filter.AtTopBot.Basic
set_option autoImplicit false
open Filter Nat.Partrec
namespace TP01.Scripts

def gate (e : Code) (k : ℕ) := (Code.evaln k e 0).isSome
def stops (e : Code) := (e.eval 0).Dom

theorem gate_primitive : Primrec fun p : Code × ℕ => gate p.1 p.2 :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem gate_sound {e : Code} {k : ℕ} (t : gate e k) : stops e := by
  obtain ⟨m,g⟩ := Option.isSome_iff_exists.mp t
  exact Part.dom_iff_mem.mpr ⟨m,Code.evaln_sound g⟩

theorem gate_stable {e : Code} {k l : ℕ} (v : k≤l) (t : gate e k) : gate e l := by
  obtain ⟨m,g⟩ := Option.isSome_iff_exists.mp t
  exact Option.isSome_iff_exists.mpr ⟨m,Code.evaln_mono v g⟩

theorem gate_complete {e : Code} (t : stops e) : ∀ᶠ k in atTop, gate e k := by
  obtain ⟨m,g⟩ := Part.dom_iff_mem.mp t
  obtain ⟨k,u⟩ := Code.evaln_complete.mp g
  exact (eventually_ge_atTop k).mono fun _ v =>
    gate_stable v (Option.isSome_iff_exists.mpr ⟨m,u⟩)

theorem gate_limit (e : Code) : ∀ᶠ k in atTop, (gate e k ↔ stops e) := by
  by_cases t : stops e
  · exact (gate_complete t).mono fun _ g => iff_of_true g t
  · exact Eventually.of_forall fun _ => ⟨gate_sound,fun u => (t u).elim⟩

theorem no_complete_list : ¬REPred fun e => ¬stops e := ComputablePred.halting_problem_not_re 0

#print axioms gate_primitive
#print axioms gate_sound
#print axioms gate_stable
#print axioms gate_complete
#print axioms gate_limit
#print axioms no_complete_list
end TP01.Scripts
