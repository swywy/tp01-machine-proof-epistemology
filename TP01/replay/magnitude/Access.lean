/- Add unrestricted access to an exact datum at a leaf. The datum can
be the complete power table over all real c and all natural cutoffs, or
the real numerical value of the normalized liminf. -/
import Complete
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical
variable {U V : Set ℕ} {Z : Type} {b k : ℕ} {G : Pred (Domain U)}

abbrev Tables := (ℝ → Prop) × (ℝ → ℕ → Prop)
def table (A : Set ℕ) : Tables := (fun c => largeFor c A,fun c N => tail A c N)
def value (A : Set ℕ) : ℝ := liminf (rel A root) atTop
def second : Pred (Domain U) := fun A => finitePos A.1 root

def more (datum : Set ℕ → Z) (b : ℕ) : Method (Domain U) := fun H =>
  ∀ A, ∃ S : Finset Probe, ∀ B : Domain U, datum A.1 = datum B.1 →
    (∀ q∈S, q.level ≤ b → (Probe.ask A.1 q ↔ Probe.ask B.1 q)) → (H A ↔ H B)

theorem gains (datum : Set ℕ → Z) (h : Height (test b) k G) :
    Height (more datum b) k G := by
  refine compose (more datum b) (test b) id ?_ k G h
  intro f s A
  obtain ⟨S,l⟩ := s A
  exact ⟨S,fun B _ => l B⟩

theorem pull (datum : Set ℕ → Z) (f : Data → Domain U)
    (i : ∀ x y, datum (f x).1=datum (f y).1)
    (h : ∀ q : Probe, q.level ≤ b → seen (fun x => Probe.ask (f x).1 q))
    (g : Height (more datum b) k G) :
    Height seen k (G ∘ f) := by
  refine compose seen (more datum b) f ?_ k G g
  intro r t x
  obtain ⟨S,v⟩ := t (f x)
  obtain ⟨m,u⟩ := seen_queries f b h x S
  exact ⟨m,fun y z => v _ (i x y) (u y z)⟩

theorem transfer_more (datum : Set ℕ → Z) (s : U ⊆ V)
    {H : Pred (Domain V)} (g : Height (more datum b) k H) :
    Height (more datum b) k (H ∘ includeSet s) := by
  refine compose (more datum b) (more datum b) (includeSet s) ?_ k H g
  intro r t x
  obtain ⟨S,v⟩ := t (includeSet s x)
  exact ⟨S,fun y => v (includeSet s y)⟩

theorem table_decides : Height (more table (U:=U) b) 0 task := by
  rw [Height]
  intro A
  refine ⟨∅,fun B u _ => ?_⟩
  have e := congrArg Prod.fst u
  exact ⟨fun h c p => Eq.mp (congrFun e c) (h c p),
         fun h c p => Eq.mpr (congrFun e c) (h c p)⟩

theorem value_decides : Height (more value (U:=U) b) 0 second := by
  rw [Height]
  intro A
  refine ⟨∅,fun B u _ => ?_⟩
  change 0<value A.1 ↔ 0<value B.1
  rw [u]

theorem whole_table (G' : Pred (Domain U)) (h : Height (test b) k G') :
    Height (more table 0) k G' := by
  refine compose (more table 0) (test b) id ?_ k G' h
  intro H l A
  obtain ⟨S,r⟩ := l A
  refine ⟨S,fun B w t => r _ ?_⟩
  intro q a _
  cases q with
  | mem n => exact t _ a le_rfl
  | after c N => exact iff_of_eq (congrFun (congrFun (congrArg Prod.snd w) c) N)
  | eventually c => exact iff_of_eq (congrFun (congrArg Prod.fst w) c)

theorem higher {X : Type} {base : Method X} {F : Pred X} {j n : ℕ}
    (u : j≤n) (g : Height base j F) : Height base n F := by
  induction n,u using Nat.le_induction with
  | base => exact g
  | succ _ _ ih => exact lift_height ih

def exact_cost {X : Type} (base : Method X) (H : Pred X) (n : ℕ) :=
  ∀ k, Height base k H ↔ n≤k

theorem combine {X : Type} {base : Method X} {H : Pred X} {n : ℕ}
    (low : ¬Height base n H) (high : Height base (n+1) H) :
    exact_cost base H (n+1) :=
  fun _ => ⟨fun t => lt_of_not_ge fun y => low (higher y t),fun y => higher y high⟩

#print axioms gains
#print axioms pull
#print axioms transfer_more
#print axioms table_decides
#print axioms value_decides
#print axioms whole_table
#print axioms higher
#print axioms combine
end
end TP01.Size
