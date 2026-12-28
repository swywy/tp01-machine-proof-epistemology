/- Every ambiguous cell contains nested endpoints. Any input sequence
can be turned into a set in the same cell by choosing its bitwise
membership value from either endpoint. -/
import Stable
set_option autoImplicit false
open Set Filter
namespace TP01.Scripts
open Thin Range Inquiry Size
noncomputable section

structure Frame (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ) where
  low : Cell U T F n
  high : Cell U T F n
  incl : low.obj.1 ⊆ high.obj.1
  yes : low.readout
  no : ¬high.readout

variable {U F : Set ℕ} {T : Tables} {n : ℕ}

theorem frame_iff : Nonempty (Frame U T F n) ↔ Cell.divided U T F n := by
  constructor
  · exact fun ⟨d⟩ => ⟨d.low,d.high,d.yes,d.no⟩
  · intro h
    obtain ⟨A,c,e⟩ := Cell.alternative.mp h
    obtain ⟨B,s,u,g,l,z,_⟩ := fill_all c A.obj.2.2 e (le_refl 1) n
    have v : ∀ k<n, k∈B ↔ k∈F := fun k r => (z k r.le).trans (A.front k r)
    have r : finitePos B root := one_pos.trans_eq l.symm
    exact ⟨⟨⟨⟨B,s.trans A.obj.2.1,u⟩,g.trans A.recorded,v⟩,A,s,r,(unbounded_ampleness e).2⟩⟩

namespace Frame
variable (f : Frame U T F n) (b : ℕ → Prop)

def mixSet : Set ℕ := {k | k ∈ f.low.obj.1 ∨ (b k ∧ k∈f.high.obj.1)}

theorem inside : f.low.obj.1 ⊆ f.mixSet b ∧ f.mixSet b ⊆ f.high.obj.1 :=
  ⟨fun _ u => .inl u,fun _ v => v.elim (fun z => f.incl z) And.right⟩

def mix : Cell U T F n := by
  have l := (f.inside b).1
  have u := (f.inside b).2
  have p := hereditary f.high.obj.2.2 u (f.low.obj.2.2.1.mono l)
  have t := between l u (f.low.recorded.trans f.high.recorded.symm)
  exact ⟨⟨f.mixSet b,u.trans f.high.obj.2.1,p⟩,t.trans f.high.recorded,
    fun k v => ⟨fun w => (f.high.front k v).mp (u w),fun w => l ((f.low.front k v).mpr w)⟩⟩

theorem membership (k : ℕ) :
    k ∈ (f.mix b).obj.1 ↔ k∈f.low.obj.1 ∨ b k ∧ k∈f.high.obj.1 := Iff.rfl

theorem inactive (h : ∀ᶠ k in atTop, ¬b k) : (f.mix b).readout := by
  have u : ∀ᶠ k in atTop, k∈f.low.obj.1 ↔ k∈(f.mix b).obj.1 := by
    filter_upwards [h] with k v
    simp only [membership,v,false_and,or_false]
  exact (stable u (f.low.recorded.trans (f.mix b).recorded.symm)).mp f.yes

theorem active (h : ∀ᶠ k in atTop, b k) : ¬(f.mix b).readout := by
  have u : ∀ᶠ k in atTop, k∈(f.mix b).obj.1 ↔ k∈f.high.obj.1 := by
    filter_upwards [h] with k v
    exact ⟨fun z => (f.inside b).2 z,fun z => .inr ⟨v,z⟩⟩
  exact fun t => f.no ((stable u ((f.mix b).recorded.trans f.high.recorded.symm)).mp t)

end Frame
#print axioms frame_iff
#print axioms Frame.inside
#print axioms Frame.mix
#print axioms Frame.membership
#print axioms Frame.inactive
#print axioms Frame.active
end
end TP01.Scripts
