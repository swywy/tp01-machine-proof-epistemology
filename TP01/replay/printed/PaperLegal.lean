/- The proof works with repeated larger summands. The only
properties needed within a block are its location and width. -/
import PrintedRadius
import Repeat
set_option autoImplicit false
open Set
namespace TP01.PaperA
noncomputable section

theorem positive : ∀ x∈paper, 0<x := by
  intro x g
  obtain ⟨i,t⟩ := mem_iUnion.mp g
  exact (start_pos i).trans_le (shape i t).1

theorem separated {i j x y : ℕ} (h : i<j) (u : x∈strip i) (v : y∈strip j) : x<y :=
  (((shape i u).2.trans (gap i)).trans_le (order.monotone (Nat.succ_le_of_lt h))).trans_le (shape j v).1

theorem begins (i : ℕ) : start i ∈ strip i :=
  ⟨0,amount_pos (i+1),by simp [point,nil]⟩

theorem infinite : paper.Infinite :=
  Set.infinite_of_injective_forall_mem order.injective fun i => mem_iUnion_of_mem i (begins i)

theorem source_mod {i x : ℕ} (h : x∈strip i) : x%Selector.slow i=0 := by
  obtain ⟨y,_,rfl⟩ := h
  exact own _ _

theorem later_mod {i j x : ℕ} (u : i<j) (h : x∈strip j) : x%Selector.slow i=1 := by
  obtain ⟨y,_,rfl⟩ := h
  exact earlier u _

theorem rival {i j a b : ℕ} (x : a∈strip i) (y : b∈strip j) (h : a<b) :
    b%Selector.slow i = if i=j then 0 else 1 := by
  rcases lt_trichotomy i j with g|rfl|g
  · rw [if_neg g.ne]; exact later_mod g y
  · rw [if_pos rfl];exact source_mod y
  · exact (h.not_ge (separated g y x).le).elim

theorem legal : Reading.strict paper := by
  refine ⟨infinite,?_⟩
  intro a x b y c z h l d
  obtain ⟨i,u⟩ := mem_iUnion.mp x
  obtain ⟨j,v⟩ := mem_iUnion.mp y
  obtain ⟨k,w⟩ := mem_iUnion.mp z
  have t := Selector.odd i
  have m := Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero (source_mod u)) d)
  rw [Nat.add_mod,rival u v h,rival u w l] at m
  have s : (if i=j then 0 else 1) + (if i=k then 0 else 1) < Selector.slow i := by
    split_ifs <;> omega
  rw [Nat.mod_eq_of_lt s] at m
  have ij : i=j := by split_ifs at m <;> omega
  have ik : i=k := by split_ifs at m; omega
  subst j
  subst k
  have r := (shape i u).1
  have e := (shape i v).2
  have f := (shape i w).2
  have g := (start_bounds i).1
  obtain ⟨q,bq⟩ := d
  rcases lt_or_ge q 3 with n|n
  · have := Nat.mul_le_mul_left a (show q ≤ 2 by omega)
    omega
  · have := Nat.mul_le_mul_left a n
    omega

#print axioms positive
#print axioms separated
#print axioms begins
#print axioms infinite
#print axioms source_mod
#print axioms later_mod
#print axioms rival
#print axioms legal
end
end TP01.PaperA
