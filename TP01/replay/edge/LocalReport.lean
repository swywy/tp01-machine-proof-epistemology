/- Compare pre-query reports by local decoding with fresh membership
evidence. Full prefixes are equivalent to arbitrary finite supports. -/
import Certificates
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {Z Y : Type}
variable {A B C : Cell U T F n} {m k : ℕ}

def frontEq (m : ℕ) (A B : Cell U T F n) :=
  ∀ i<m, i∈A.obj.1 ↔ i∈B.obj.1

theorem restrict_pre (h : frontEq m A B) (u : k≤m) : frontEq k A B :=
  fun i l => h i (l.trans_le u)
theorem chain_pre (h : frontEq m A B) (u : frontEq m B C) : frontEq m A C :=
  fun i t => (h i t).trans (u i t)
theorem reverse_pre (h : frontEq m A B) : frontEq m B A := fun i t => (h i t).symm

theorem separate (t : A≠B) : ∃ m, ¬frontEq m A B := by
  by_contra d
  apply t
  apply object_inj
  apply Set.ext
  exact fun k => (Classical.byContradiction (fun s => d ⟨k+1,s⟩) : frontEq (k+1) A B)
      k (Nat.lt_succ_self _)

def record (m : ℕ) (A : Cell U T F n) : Finset ℕ :=
  (Finset.range m).filter (fun i => i∈A.obj.1)

theorem record_iff : record m A=record m B ↔ frontEq m A B := by
  constructor
  · intro e i t
    have w : i ∈ record m A ↔ i∈record m B := by rw [e]
    simpa [record,t] using w
  · intro u
    ext i
    by_cases t : i<m
    · simp [record,t,u i t]
    · simp [record,t]

def access (G : Cell U T F n → Z) : Method (Cell U T F n) := fun P =>
    ∀ A, ∃ m, ∀ B, G A=G B → frontEq m A B → (P A ↔ P B)

def each (G : Cell U T F n → Z) := ∀ p : ℝ,access G (target p)

def reads (G : Cell U T F n → Z) (H : Cell U T F n → Y) :=
  ∀ A, ∃ m, ∀ B, G A=G B → frontEq m A B → H A=H B

def brief (A : Cell U T F n) := summary A.obj.1

variable {G : Cell U T F n → Z}
theorem uniform_iff :
    reads G brief ↔ ∀ A, ∃ m, ∀ B, G A=G B → frontEq m A B →
      ∀ p, target p A ↔ target p B := by
  constructor
  · intro h A
    obtain ⟨m,u⟩ := h A
    exact ⟨m,fun B e w => sufficient (u B e w)⟩
  · intro h A
    obtain ⟨m,u⟩ := h A
    exact ⟨m,fun B e w => necessary (u B e w)⟩

theorem each_if (h : reads G brief) : each G := by
  intro p A
  obtain ⟨m,u⟩ := uniform_iff.mp h A
  exact ⟨m,fun B e w => u B e w p⟩

theorem each_brief : each (brief (U:=U) (T:=T) (F:=F) (n:=n)) :=
  each_if fun _ => ⟨0,fun _ h _ => h⟩

theorem cert_each (h : each G) (side : ℝ → Prop) :
    certifies G (fun r : ℕ × Finset ℕ => fun A => r.2=record r.1 A) side := by
  intro p _ A u
  obtain ⟨m,t⟩ := h p A
  exact ⟨(m,record m A),rfl,fun B e w => (t B e (record_iff.mp w)).symm.trans u⟩

open Cardinal in
theorem size (h : Cell.divided U T F n) (d : each G) :
    #(Set.range G)=𝔠 := cardinal h (cert_each d (fun _ => True))

#print axioms restrict_pre
#print axioms chain_pre
#print axioms reverse_pre
#print axioms separate
#print axioms record_iff
#print axioms uniform_iff
#print axioms each_if
#print axioms each_brief
#print axioms cert_each
#print axioms size

end
end TP01.Size.Edge
