/-
A positive lower density of A itself rules out its serving as the strong
counterexample. Alternate the ranks in A and retain just the doubled elements.
-/
import Gap
set_option autoImplicit false
namespace TP01.Rank
open Gap

def Pos (X : Nat → Prop) := ∃ K N : Nat, ∀ n, N≤n → n ≤ K*count X n
def pair (X : Nat → Prop) (n : Nat) := ∃ a b, X a ∧ X b ∧ a+b=n

def color (X : Nat → Prop) (v : Nat) (n : Nat) := X n ∧ count X n % 2=v

def Split (X : Nat → Prop) := ∃ T O : Nat → Prop, (∀ n, X n ↔ T n ∨ O n) ∧
  (∀ n, T n → O n → False) ∧ Pos (pair T) ∧ Pos (pair O)

theorem counts (X : Nat → Prop) (n : Nat) :
    2*count (color X 0) n=count X n + count X n%2 ∧
    2*count (color X 1) n + count X n%2=count X n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count]
    by_cases h : X n
    · rw [if_pos h]
      by_cases e : count X n % 2=0
      · have a : color X 0 n := ⟨h,e⟩
        have b : ¬color X 1 n := fun g => by have := g.2;omega
        rw [if_pos a,if_neg b]
        omega
      · have a : ¬color X 0 n := fun g => e g.2
        have b : color X 1 n := ⟨h,by omega⟩
        rw [if_neg a,if_pos b]
        omega
    · rw [if_neg h,if_neg (show ¬color X 0 n from fun g => h g.1),
        if_neg (show ¬color X 1 n from fun g => h g.1)]
      omega

theorem halved {X Y : Nat → Prop} (pos : Pos X)
    (bound : ∀ n, count X n ≤ 2*count Y n+1) : Pos Y := by
  obtain ⟨K,N,h⟩ := pos
  refine ⟨4*K,N+2*K,fun n hn => ?_⟩
  have a := Nat.le_trans (h n (by omega)) (Nat.mul_le_mul_left K (bound n))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at a
  rw [Nat.mul_assoc]
  omega

theorem prefix_mono (Y : Nat → Prop) {n m : Nat} (le : n≤m) : count Y n≤count Y m := by
  induction le with
  | refl => omega
  | step _ ih => rw [count];omega

theorem diagonal (Y : Nat → Prop) (n : Nat) : count Y n ≤ count (pair Y) (2*n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.mul_succ,count]
    have z := prefix_mono (pair Y) (show 2*n+1≤2*n+2 by omega)
    apply Nat.le_trans _ z
    rw [count]
    by_cases h : Y n
    · have p : pair Y (2*n) := ⟨n,n,h,h,by omega⟩
      rw [if_pos h,if_pos p]
      omega
    · rw [if_neg h];omega

theorem pair_pos {Y : Nat → Prop} (pos : Pos Y) : Pos (pair Y) := by
  obtain ⟨K,N,h⟩ := pos
  refine ⟨3*K,2*N+2,fun n hn => ?_⟩
  have w := Nat.le_trans (diagonal Y (n/2)) (prefix_mono _ (show 2*(n/2)≤n by omega))
  have t := Nat.le_trans (h (n/2) (by omega)) (Nat.mul_le_mul_left K w)
  rw [Nat.mul_assoc]
  omega

theorem two_colors {X : Nat → Prop} (pos : Pos X) : Split X := by
  refine ⟨color X 0,color X 1,?_,?_,?_,?_⟩
  · intro n
    unfold color
    constructor
    · intro h
      by_cases e : count X n%2=0
      · exact .inl ⟨h,e⟩
      · exact .inr ⟨h,by omega⟩
    · rintro (g|g) <;> exact g.1
  · intro n a b
    have t := a.2
    have w := b.2
    omega
  · exact pair_pos (halved pos (fun n => by have := counts X n;omega))
  · exact pair_pos (halved pos (fun n => by have := counts X n;omega))

theorem run_count {X : Nat → Prop} (a n : Nat)
    (h : ∀ x, a≤x → x<a+n → X x) : n ≤ count X (a+n) := by
  induction n with
  | zero => omega
  | succ i ih =>
    rw [←Nat.add_assoc,count,if_pos (h _ (by omega) (by omega))]
    have := ih (fun x hx q => h x hx (by omega))
    omega

theorem before_cross (b g n : Nat) (lo : b≤n) (K : Nat) (hi : n<b*g^K) :
    ∃ i, b*g^i≤n ∧ n<b*g^(i+1) := by
  induction K with
  | zero => simp at hi;omega
  | succ j ih =>
    by_cases e : b*g^j≤n
    · exact ⟨j,e,hi⟩
    · exact ih (by omega)

theorem block_pos {X : Nat → Prop} (a g : Nat) (bg : 1<g)
    (h : ∀ i x, a*g^i ≤ x → x < (a+1)*g^i → X x) : Pos X := by
  refine ⟨(a+1)*g,a+1,fun n hn => ?_⟩
  have u : n < g^n := Nat.lt_pow_self bg
  have v : g^n ≤ (a+1)*g^n := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨i,l,r⟩ := before_cross (a+1) g n hn n (Nat.lt_of_lt_of_le u v)
  have c : g^i ≤ count X ((a+1)*g^i) := by
    rw [Nat.succ_mul]
    apply run_count
    intro x a1 b1
    exact h i x a1 (by rw [Nat.succ_mul];exact b1)
  have t := Nat.le_trans c (prefix_mono _ l)
  rw [Nat.pow_succ',←Nat.mul_assoc] at r
  exact Nat.le_trans (Nat.le_of_lt r) (Nat.mul_le_mul_left _ t)

#print axioms counts
#print axioms diagonal
#print axioms two_colors
#print axioms run_count
#print axioms block_pos
end TP01.Rank
