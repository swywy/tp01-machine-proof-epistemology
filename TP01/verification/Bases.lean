/-
TP01. Separate analytic roles of two bounded-gap bases.
The set B and the interval construction below are due to Alexeev,
Putterman, Sawhney, Sellke and Valiant, arXiv:2603.29961v2, §3.
This implementation checks the displayed witness, not its origin.
The second set is the P=100^k construction in the written APN proof.
-/
import Rank
import ZoneRatio
set_option autoImplicit false
namespace TP01.Bases
open Rank

def q (i : Nat) := 5^i
def B (n : Nat) := (2 ≤ n ∧ n ≤ 3) ∨ ∃ i, n=4*q i ∨
  (5*q i ≤ n ∧ n < 6*q i) ∨ (10*q i-1 ≤ n ∧ n ≤ 15*q i)

theorem qp (i : Nat) : i < q i := Nat.lt_pow_self (by decide : 1 < 5)
theorem qs (i : Nat) : q (i+1) = 5*q i := Nat.pow_succ'
theorem climb {i j : Nat} (lt : i<j) : 5*q i ≤ q j := by
  rw [←qs]
  exact Nat.pow_le_pow_right (by decide) lt

theorem region {x : Nat} (h : B x) (i : Nat) :
    2≤x ∧ (x ≤ 3*q i ∨ x=4*q i ∨ (5*q i ≤ x ∧ x < 6*q i) ∨ 10*q i-1 ≤ x) := by
  have := qp i
  rcases h with base|⟨j,hj⟩
  · omega
  have := qp j
  by_cases a : j<i
  · have := climb a
    omega
  by_cases b : i<j
  · have := climb b
    omega
  rw [show j=i by omega] at hj
  omega

theorem excludes_one : ¬ pair (fun n => B n ∨ n=0) 1 := by
  rintro ⟨a,b,h,g,e⟩
  rcases h with first|first <;> rcases g with second|second
  · have := (region first 0).1;omega
  · have := (region first 0).1;omega
  · have := (region second 0).1;omega
  · omega

theorem forced {x y i : Nat} (hx : B x) (hy : B y)
    (lo : 9*q i ≤ x+y) (hi : x+y < 10*q i) : x=4*q i ∨ y=4*q i := by
  have a := region hx i
  have b := region hy i
  omega

theorem touch {X : Nat → Prop} {p : Nat} (s : ∀ a, X a → B a)
    (h : ∀ n : Nat, ∃ a b, X a ∧ X b ∧ n ≤ a+b ∧ a+b ≤ n+p)
    {i : Nat} (large : p ≤ i) : X (4*q i) := by
  obtain ⟨a,b,ha,hb,l,u⟩ := h (9*q i)
  have := qp i
  rcases forced (s a ha) (s b hb) l (by omega) with e|e
  · exact e ▸ ha
  · exact e ▸ hb

theorem obstruction {X Y : Nat → Prop} (x : ∀ a, X a → B a) (y : ∀ a, Y a → B a)
    (d : ∀ n, X n → Y n → False) : ¬ (Zone.bounded X ∧ Zone.bounded Y) := by
  rintro ⟨⟨p,h⟩,⟨r,g⟩⟩
  exact d (4*q (p+r)) (touch x h (by omega)) (touch y g (by omega))

def interval (l r : Nat) := ∀ n, l ≤ n → n ≤ r → B n

theorem add {l r a b n : Nat} (p : interval l r) (s : interval a b)
    (e : l≤r) (f : a≤b) (u : l+a≤n) (v : n≤r+b) : pair B n := by
  let x := max l (n-b)
  exact ⟨x,n-x,p x (by omega) (by omega),s _ (by omega) (by omega),by omega⟩

theorem I (i : Nat) : interval (2*q i) (3*q i) := by
  intro n a b
  cases i with
  | zero => exact .inl ⟨a,b⟩
  | succ i =>
    rw [qs] at a b
    exact .inr ⟨i,.inr (.inr ⟨by omega,by omega⟩)⟩

theorem C (i : Nat) : interval (4*q i) (4*q i) :=
  fun _ l h => .inr ⟨i,.inl (by omega)⟩

theorem J (i : Nat) : interval (5*q i) (6*q i-1) := by
  have := qp i
  exact fun _ l h => .inr ⟨i,.inr (.inl ⟨l,by omega⟩)⟩

theorem F (i : Nat) : interval (10*q i-1) (15*q i) :=
  fun _ l h => .inr ⟨i,.inr (.inr ⟨l,h⟩)⟩

theorem cover {i n : Nat} (lo : 4*q i≤n) (hi : n≤30*q i) : pair B n := by
  have := qp i
  by_cases a : n≤6*q i
  · apply add (I i) (I i) <;> omega
  by_cases b : n≤7*q i
  · apply add (I i) (C i) <;> omega
  by_cases c : n<9*q i
  · apply add (I i) (J i) <;> omega
  by_cases d : n<10*q i
  · apply add (C i) (J i) <;> omega
  by_cases e : n≤12*q i-2
  · apply add (J i) (J i) <;> omega
  by_cases f : n≤18*q i
  · apply add (I i) (F i) <;> omega
  by_cases g : n<21*q i
  · apply add (J i) (F i) <;> omega
  apply add (F i) (F i) <;> omega

theorem basis {n : Nat} (lo : 4≤n) : pair B n := by
  have := qp n
  obtain ⟨i,a,b⟩ := before_cross 4 5 n lo n (by change n<4*q n;omega)
  change n<4*q (i+1) at b
  rw [qs] at b
  exact cover (i:=i) a (by omega)

theorem lower_B : Pos B := by
  apply block_pos 5 5 (by decide)
  intro i x a b
  exact .inr ⟨i,.inr (.inl ⟨a,b⟩)⟩

theorem lower_A : Pos Zone.A := by
  apply block_pos 1 100 (by decide)
  intro i x a b
  change 1*Zone.t i ≤ x at a
  change x < 2*Zone.t i at b
  cases i with
  | zero =>
    apply Zone.clear (i:=0) (by rw [Zone.next];omega)
    unfold Zone.lo
    omega
  | succ i =>
    rw [Zone.scale] at a b
    have := Zone.safety i
    exact Zone.clear (i:=i) (by omega) (by unfold Zone.lo;omega)

theorem contrast : Split Zone.A ∧ Split B :=
  ⟨two_colors lower_A,two_colors lower_B⟩

#print axioms region
#print axioms excludes_one
#print axioms obstruction
#print axioms basis
#print axioms lower_B
#print axioms lower_A
#print axioms contrast
end TP01.Bases
