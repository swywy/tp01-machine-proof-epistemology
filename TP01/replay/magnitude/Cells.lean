/- Restrict the investigation to ONE exact table and ONE prescribed
finite prefix of membership facts. The prefix can also be empty.
All formulae compare only admissible subsets of the chosen universe. -/
import Fibre
import Coding
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

structure Cell (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ) where
  obj : Domain U
  recorded : table obj.1=T
  front : ∀ k<n, k ∈ obj.1 ↔ k∈F

namespace Cell
variable {U : Set ℕ} {T : Tables} {F : Set ℕ} {n : ℕ}

def readout : Pred (Cell U T F n) := fun A => second A.obj

def leaf : Method (Cell U T F n) := fun f =>
  ∀ A, ∃ S : Finset Probe, ∀ B, agreesOn S A.obj.1 B.obj.1 → (f A ↔ f B)

def divided (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ) :=
    ∃ A B : Cell U T F n, readout A ∧ ¬readout B

def possible (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ) :=
    ∃ B : Cell U T F n, critical B.obj.1 ∧ escapes B.obj.1

theorem alternative : divided U T F n ↔ possible U T F n := by
  constructor
  · rintro ⟨A,B,v,w⟩
    exact ⟨B,critical_of_split (A.recorded.trans B.recorded.symm) v w⟩
  · rintro ⟨A,c,e⟩
    obtain ⟨B,s,u,g,l,z,_⟩ := fill_all c A.obj.2.2 e (le_refl 1) n
    have h : ∀ k<n, k∈B ↔ k∈F := fun k r => (z k r.le).trans (A.front k r)
    have v : finitePos B root := one_pos.trans_eq l.symm
    exact ⟨⟨⟨B,s.trans A.obj.2.1,u⟩,g.trans A.recorded,h⟩,A,v,(unbounded_ampleness e).2⟩

theorem values (h : divided U T F n) (p : ℝ) :
    (∃ A : Cell U T F n, value A.obj.1=p) ↔ p=0 ∨ 1≤p := by
  obtain ⟨A,c,e⟩ := alternative.mp h
  constructor
  · rintro ⟨B,rfl⟩
    have u := (c _).mpr (le_refl (1/2:ℝ))
    exact value_range (Eq.mp (congrFun (congrArg Prod.fst
      (A.recorded.trans B.recorded.symm)) (1/2:ℝ)) u)
  · rintro (rfl|b)
    · exact ⟨A,unbounded_zero e⟩
    · obtain ⟨B,s,u,g,l,z,_⟩ := fill_all c A.obj.2.2 e b n
      have v : ∀ k<n, k∈B ↔ k∈F := fun k r => (z k r.le).trans (A.front k r)
      exact ⟨⟨⟨B,s.trans A.obj.2.1,u⟩,g.trans A.recorded,v⟩,l⟩

theorem upper :
    Height leaf 3 (readout (U:=U) (T:=T) (F:=F) (n:=n)) := by
  refine compose leaf (test 0) obj ?_ 3 second size_upper
  intro f h A
  obtain ⟨S,t⟩ := h A.obj
  exact ⟨S,fun B u => t B.obj u⟩

theorem trivial_read (h : ¬divided U T F n) :
    exact_cost leaf (readout (U:=U) (T:=T) (F:=F) (n:=n)) 0 := by
  have z : Height leaf 0 (readout (U:=U) (T:=T) (F:=F) (n:=n)) := by
    rw [Height]
    intro A
    refine ⟨∅,fun B _ => ⟨?_,?_⟩⟩
    · exact fun a => Classical.byContradiction fun b => h ⟨A,B,a,b⟩
    · exact fun b => Classical.byContradiction fun a => h ⟨B,A,b,a⟩
  exact fun _ => ⟨fun _ => Nat.zero_le _,fun t => higher t z⟩

theorem pullback (f : Data → Cell U T F n)
    (a : ∀ m, seen (fun x => m∈(f x).obj.1))
    {k : ℕ} (g : Height leaf k (readout (U:=U) (T:=T) (F:=F) (n:=n))) :
    Height seen k (readout ∘ f) := by
  have l : ∀ q : Probe, q.level ≤ 0 → seen (fun x => Probe.ask (f x).obj.1 q) := by
    intro q u
    cases q with
    | mem m => exact a m
    | after | eventually => simp [Probe.level] at u
  refine compose seen leaf f ?_ k readout g
  intro r v x
  obtain ⟨S,t⟩ := v (f x)
  obtain ⟨m,u⟩ := seen_queries (fun y => (f y).obj) 0 l x S
  exact ⟨m,fun y z => t _ (u y z)⟩

#print axioms alternative
#print axioms values
#print axioms upper
#print axioms trivial_read
#print axioms pullback
end Cell
end
end TP01.Size
