/- The exact cost of a post-handoff amplitude query in a divided
cell, even if the real liminf and an arbitrary panel are given. -/
import EndpointFamily
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {p : ℝ} {S : Set ℝ}

theorem twice (p : ℝ) :
    Height (test 0) 2 (fun a : Domain U => answer a.1 p) := by
  have h : (fun a : Domain U => answer a.1 p) =
      fun a => ∃ N, ∀ j : ℕ,p≤rel a.1 root (N+j) := by
    funext a
    apply propext
    rw [answer,eventually_atTop]
    constructor
    · exact fun ⟨N,u⟩ => ⟨N,fun j => u _ (Nat.le_add_right _ _)⟩
    · rintro ⟨N,t⟩
      refine ⟨N,fun j u => ?_⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
      exact t i
  rw [h]
  refine height_ex (f:=fun N a => ∀ j : ℕ,p≤rel a.1 root (N+j)) (fun N =>
    height_all (f:=fun j a => p≤rel a.1 root (N+j)) (fun j => ?_))
  rw [Height]
  intro A
  refine ⟨(Finset.range (N+j+1)).image Probe.mem,fun B u => ?_⟩
  have t : ∀ k≤N+j, k∈A.1 ↔ k∈B.1 :=
    fun k v => u (.mem k) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le v))) le_rfl
  dsimp only [rel]
  rw [cnt_agrees t]

theorem ceiling (S : Set ℝ) (p : ℝ) :
    Height (aware S) 2 (target p (U:=U) (T:=T) (F:=F) (n:=n)) := by
  refine compose (aware S) (test 0) Cell.obj ?_ 2 _ (twice p)
  intro f h A
  obtain ⟨L,t⟩ := h A.obj
  exact ⟨L,fun B _ l => t B.obj l⟩

theorem small (h : Cell.divided U T F n) (v : p≤1) (B : Cell U T F n) : target p B := by
  obtain ⟨A,c,_⟩ := Cell.alternative.mp h
  have g : largeFor (1/2) B.obj.1 :=
    Eq.mp (congrFun (congrArg Prod.fst (A.recorded.trans B.recorded.symm)) (1/2:ℝ))
      ((c _).mpr le_rfl)
  have d := lower_test.mp g
  rw [←root_eq] at d
  exact above d v

theorem free (h : Cell.divided U T F n) (u : p≤1 ∨ p∈S) :
    Height (aware S) 0 (target p (U:=U) (T:=T) (F:=F) (n:=n)) := by
  rw [Height]
  intro A
  refine ⟨∅,fun B g _ => ?_⟩
  rcases u with t|t
  · exact iff_of_true (small h t A) (small h t B)
  · exact iff_of_eq (congrFun (congrArg (fun x => x.2.2) g) ⟨p,t⟩)

theorem cost (h : Cell.divided U T F n) (S : Set ℝ) (p : ℝ) :
    exact_cost (aware S) (target p (U:=U) (T:=T) (F:=F) (n:=n))
      (if p≤1 ∨ p∈S then 0 else 2) := by
  by_cases u : p≤1 ∨ p∈S
  · rw [if_pos u]
    exact fun k => ⟨fun _ => Nat.zero_le k,fun t => higher t (free h u)⟩
  · rw [if_neg u]
    exact combine (hard (carry h (lt_of_not_ge (fun g => u (.inl g))))
      (fun g => u (.inr g))) (ceiling S p)

theorem pair (h : Cell.divided U T F n) (v : 1<p) :
    ∃ A B : Cell U T F n,
      ¬escapes A.obj.1 ∧ ¬escapes B.obj.1 ∧ value A.obj.1=p ∧ value B.obj.1=p ∧
      target p A ∧ ¬target p B ∧
      ∀ q, q≠p → (target q A ↔ target q B) := by
  let Q : DoubleTest := fun _ _ x => x 0=0
  have g : ∀ i j,seen (Q i j) := fun _ _ _ => ⟨1,fun _ r => by
    simp only [Q,r 0 (by decide)]⟩
  obtain ⟨f,r,_,l⟩ := carry h v Q g
  let a : Data := fun _ => 0
  let b : Data := fun _ => 1
  refine ⟨f a,f b,(l a).1,(l b).1,(l a).2.1,(l b).2.1,
      (r a).mpr ⟨0,fun _ => rfl⟩,?_,?_⟩
  · intro w
    obtain ⟨i,t⟩ := (r b).mp w
    exact Nat.one_ne_zero (t 0)
  · exact fun q u => ((l a).2.2 q u).trans ((l b).2.2 q u).symm

#print axioms twice
#print axioms ceiling
#print axioms small
#print axioms free
#print axioms cost
#print axioms pair

end
end TP01.Size.Edge
