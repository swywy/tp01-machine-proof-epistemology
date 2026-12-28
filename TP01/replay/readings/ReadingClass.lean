/- Even fixing the whole received numerical record, the answer
about the supplied object's admissibility still has exact cost one.
This costs nothing for the corresponding existential conclusion. -/
import Rounding
import OneTest
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range Inquiry TP01.Size TP01.Test
noncomputable section

def panel (A : Set ℕ) := (table A,value A,fun ρ : {ρ // rounding ρ} => continuousTail A ρ.1)
def evidence (A : Set ℕ) := P A ∧ (∀ a∈A, 0<a) ∧ allExponents A ∧ allReal A ∧
    ample A root ∧ ¬finitePos A root ∧ value A=0
def classOf (A : Set ℕ) (n : ℕ) : Set (Set ℕ) :=
   {B | evidence B ∧ panel B = panel A ∧ ∀ k≤n, k∈A ↔ k∈B}
def clear : Bits := fun _ => False
def single (n : ℕ) : Bits := fun i => i=n

namespace Layout
variable (T : Layout) (H H' : Bits)

theorem report : evidence (T.assembly H) := by
  have h := T.at_all H
  have y := (uniform_implies_good_size h).2
  exact ⟨T.legal H,fun _ t => T.positive H t,h,equivalent.mpr h,y.1,y.2,T.value_0 H⟩

theorem same : panel (T.assembly H)=panel (T.assembly H') := by
  unfold panel
  rw [T.same_table H H', T.value_0, T.value_0]
  exact congrArg (fun f => (table (T.assembly H'),(0:ℝ),f))
    (funext fun ρ => T.any_rounding H H' ρ.2)

theorem late (n : ℕ) : ∃ B, evidence B ∧ panel B=panel (T.assembly clear) ∧
    ¬strict B ∧ ∀ k≤n, k ∈ T.assembly clear ↔ k∈B := by
  refine ⟨_,T.report (single n),T.same _ _,?_,?_⟩
  · exact fun v => ((T.strong_iff _).mp v n) rfl
  · have u : ∀ i<n, clear i ↔ single n i :=
      fun _ h => iff_of_false id h.ne
    exact fun _ v => T.initial _ u v

theorem class_cost (m : ℕ) :
    exact_cost look (ask (C:=classOf (T.assembly clear) m)) 1 := by
  have q : strict (T.assembly clear) := (T.strong_iff _).mpr (fun _ => id)
  refine low (T.legal clear) ⟨T.report _,rfl,fun _ _ => Iff.rfl⟩ q ?_
  intro n
  obtain ⟨B,w,t,l,z⟩ := T.late (max n m)
  exact ⟨B,⟨w,t,fun k h => z _ (le_max_of_le_right h)⟩,w.1,l,
    fun k h => z _ (le_max_of_le_left h)⟩

include T in
theorem full_strength : ∃ A, evidence A ∧ strict A ∧
    (∀ n, ∃ B, evidence B ∧ panel B=panel A ∧ ¬strict B ∧ ∀ k≤n, k∈A ↔ k∈B) ∧
    ∀ n, exact_cost look (ask (C:=classOf A n)) 1 :=
  ⟨_,T.report clear,(T.strong_iff _).mpr (fun _ => id),T.late,T.class_cost⟩

#print axioms report
#print axioms same
#print axioms late
#print axioms class_cost
#print axioms full_strength
end Layout
end
end TP01.Reading
