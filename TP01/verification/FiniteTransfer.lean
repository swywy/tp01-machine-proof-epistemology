/-
TP01. How to move between the eventual, zero-augmented and exact
basis versions without silently changing the partition conclusion.
-/
import Bases
set_option autoImplicit false
namespace TP01.FiniteTransfer
open Rank Zone

def exactBasis (A : Nat → Prop) := ∀ n, pair A n
def eventualBasis (A : Nat → Prop) := ∃ N, ∀ n, N ≤ n → pair A n
def forbids (A : Nat → Prop) :=
  ∀ X Y : Nat → Prop, (∀ n, X n → A n) → (∀ n, Y n → A n) →
    (∀ n, X n → Y n → False) → ¬ (bounded X ∧ bounded Y)
def pad (A : Nat → Prop) (N n : Nat) := A n ∨ n≤N
def zero (A : Nat → Prop) (n : Nat) := A n ∨ n=0

theorem transfer {X T : Nat → Prop} {N : Nat} (s : ∀ n, N<n → X n → T n)
    (b : bounded X) : bounded T := by
  obtain ⟨p,h⟩ := b
  have someT : ∃ e, T e := by
    obtain ⟨a,c,u,v,l,_⟩ := h (2*N+1)
    by_cases g : N<a
    · exact ⟨a,s a g u⟩
    · exact ⟨c,s c (by omega) v⟩
  obtain ⟨e,t⟩ := someT
  refine ⟨2*N+1+p+e,fun n => ?_⟩
  obtain ⟨a,c,u,v,l,w⟩ := h (n+2*N+1)
  by_cases g : N<a
  · by_cases f : N<c
    · exact ⟨a,c,s a g u,s c f v,by omega,by omega⟩
    · exact ⟨a,e,s a g u,t,by omega,by omega⟩
  · exact ⟨e,c,t,s c (by omega) v,by omega,by omega⟩

theorem extend_gap {A B : Nat → Prop} {N : Nat} (h : forbids A)
    (s : ∀ n, N<n → B n → A n) : forbids B := by
  rintro X Y x y d ⟨g,f⟩
  let T := fun n => X n ∧ A n
  let O := fun n => Y n ∧ A n
  have u : bounded T := transfer (N:=N) (fun n l a => ⟨a,s n l (x n a)⟩) g
  have v : bounded O := transfer (N:=N) (fun n l a => ⟨a,s n l (y n a)⟩) f
  exact h T O (fun _ a => a.2) (fun _ b => b.2)
    (fun n a b => d n a.1 b.1) ⟨u,v⟩

theorem pad_gap {A : Nat → Prop} (h : forbids A) (N : Nat) : forbids (pad A N) := by
  apply extend_gap (N:=N) h
  intro n l g
  exact g.resolve_right (by omega)

theorem pad_exact {A : Nat → Prop} {N : Nat}
    (h : ∀ n, N ≤ n → pair A n) : exactBasis (pad A N) := by
  intro n
  by_cases e : N≤n
  · obtain ⟨a,b,x,y,u⟩ := h n e
    exact ⟨a,b,.inl x,.inl y,u⟩
  · exact ⟨0,n,.inr (by omega),.inr (by omega),Nat.zero_add _⟩

theorem eventual_iff : (∃ A, eventualBasis A ∧ forbids A) ↔
    (∃ A, exactBasis A ∧ forbids A) := by
  constructor
  · rintro ⟨A,⟨N,h⟩,g⟩
    exact ⟨pad A N,pad_exact h,pad_gap g N⟩
  · rintro ⟨A,h,g⟩
    exact ⟨A,⟨0,fun n _ => h n⟩,g⟩

theorem zero_iff : (∃ A, exactBasis (zero A) ∧ forbids A) ↔
    (∃ A, exactBasis A ∧ forbids A) := by
  constructor
  · rintro ⟨A,h,g⟩
    refine ⟨zero A,h,extend_gap (N:=0) g ?_⟩
    exact fun n l a => a.resolve_right (by omega)
  · rintro ⟨A,h,g⟩
    refine ⟨A,fun n => ?_,g⟩
    obtain ⟨a,b,x,y,e⟩ := h n
    exact ⟨a,b,.inl x,.inl y,e⟩

theorem two_examples :
    (exactBasis A ∧ forbids A ∧ Split A) ∧
    (exactBasis (pad Bases.B 4) ∧ forbids (pad Bases.B 4) ∧ Split (pad Bases.B 4)) := by
  have h : forbids A := fun _ _ x y => obstruction x y
  have g : forbids Bases.B := fun _ _ x y => Bases.obstruction x y
  have positive : Pos (pad Bases.B 4) := by
    apply block_pos 5 5 (by decide)
    exact fun i _ a b => .inl (.inr ⟨i,.inr (.inl ⟨a,b⟩)⟩)
  exact ⟨⟨basis,h,Bases.contrast.1⟩,⟨pad_exact (fun _ l => Bases.basis l),pad_gap g 4,
    two_colors positive⟩⟩

#print axioms transfer
#print axioms extend_gap
#print axioms pad_gap
#print axioms pad_exact
#print axioms eventual_iff
#print axioms zero_iff
#print axioms two_examples
end TP01.FiniteTransfer
