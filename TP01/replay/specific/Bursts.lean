/- Density zero is exactly row-finiteness on this continuous family of
sets of indices. The long gaps bound all old contributions. -/
import Blend
import Signals
set_option autoImplicit false
open Filter
namespace TP01.Selector
open Inquiry
noncomputable section
open scoped Classical

def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+3)*scale n

theorem pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => rw [scale];exact Nat.mul_pos (by omega) ih

theorem space (n : ℕ) : 2*scale n < scale (n+1) := by
  rw [scale]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pos n)

theorem growing : StrictMono scale :=
  strictMono_nat_of_lt_succ fun i => lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) (space i)

def width (x : Bits) (t : ℕ) := if x t then scale t / (row t+1) else 0
def burst (x : Bits) (i : ℕ) := ∃ t, scale t ≤ i ∧ i < scale t + width x t

theorem size (x : Bits) (t : ℕ) : width x t ≤ scale t := by
  rw [width];split
  · exact Nat.div_le_self _ _
  · exact Nat.zero_le _

theorem local_burst {x y : Bits} {n : ℕ} (h : ∀ i<n, x i ↔ y i) :
    ∀ i<n, burst x i ↔ burst y i := by
  intro i g
  apply exists_congr
  intro t
  by_cases e : t<n
  · rw [width,width,propext (h t e)]
  · have r : i<scale t := g.trans_le ((le_of_not_gt e).trans (growing.id_le _))
    exact iff_of_false (fun b => r.not_ge b.1) (fun b => r.not_ge b.1)

theorem covers (x : Bits) (t : ℕ) : width x t ≤ hits (burst x) (2*scale t) := by
  have e : Finset.Ico (scale t) (scale t + width x t) ⊆
      {i ∈ Finset.range (2*scale t) | burst x i} := by
    intro i g
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp g
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := size x t; omega),t,u,v⟩
  rw [hits,Nat.count_eq_card_filter_range]
  exact le_trans (by rw [Nat.card_Ico]; omega) (Finset.card_le_card e)

theorem charged (x : Bits) {t n : ℕ} (u : n < scale (t+1+1)) :
    hits (burst x) n ≤ 2*scale t + width x (t+1) := by
  let a := scale (t+1)
  let b := a+width x (t+1)
  have e : {i ∈ Finset.range n | burst x i} ⊆
      Finset.range (2*scale t) ∪ Finset.Ico a b := by
    intro i y
    obtain ⟨z,j,l,r⟩ := Finset.mem_filter.mp y
    have c := (Finset.mem_range.mp z).trans u
    have g := growing.lt_iff_lt.mp (l.trans_lt c)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ g) with h|rfl
    · have w := size x j
      have v := growing.monotone (Nat.le_of_lt_succ h)
      exact Finset.mem_union.mpr (.inl (Finset.mem_range.mpr (by omega)))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_Ico.mpr ⟨l,r⟩))
  rw [hits,Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card e).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range,Nat.card_Ico]
  unfold b;omega

theorem sound {x : Bits} (v : rare (burst x)) (i : ℕ) :
    ∀ᶠ j in atTop, ¬x (Nat.pair i j) := by
  apply to_row
  obtain ⟨N,u⟩ := eventually_atTop.mp (v (4*(i+1)))
  filter_upwards [eventually_ge_atTop (N+2*(i+1))] with t g e b
  have r : t ≤ scale t := growing.id_le t
  have y := u (2*scale t) (by omega)
  have w := covers x t
  rw [width,if_pos b,e] at w
  have q := Nat.mul_le_mul_left (4*(i+1)) w
  have d := (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1)).mp (Nat.lt_succ_self (scale t/(i+1)))
  linarith only [d,q,r,g,y]

theorem realize {x : Bits} (v : ∀ i, ∀ᶠ j in atTop, ¬x (Nat.pair i j)) :
    rare (burst x) := by
  intro k
  have z := many (H:=fun i t => row t=i → ¬x t) (2*k)
    (fun i _ => from_row (v i))
  obtain ⟨j,g⟩ := eventually_atTop.mp z
  filter_upwards [eventually_ge_atTop (scale (j+4*k+1))] with n w
  obtain ⟨t,l,u,e⟩ := Quadratic.bracket scale growing w
  obtain _|t := t
  · omega
  have small : 2*k*width x (t+1) ≤ scale (t+1) := by
    rw [width]
    split
    next h =>
      have r : 2*k ≤ row (t+1) := le_of_not_gt fun a => g _ (by omega) _ a rfl h
      refine (Nat.mul_le_mul_right _ (show 2*k≤row (t+1)+1 by omega)).trans ?_
      exact Nat.mul_div_le _ _
    next => rw [mul_zero]; omega
  have old : 2*k*(2*scale t) ≤ scale (t+1) := by
    rw [scale,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have f := Nat.mul_le_mul_left (2*k) (charged x e)
  rw [mul_add] at f
  linarith only [old,small,u,f]

theorem bursts (x : Bits) :
    rare (burst x) ↔ ∀ i, ∀ᶠ j in atTop, ¬x (Nat.pair i j) := ⟨sound,realize⟩

#print axioms pos
#print axioms space
#print axioms growing
#print axioms size
#print axioms local_burst
#print axioms covers
#print axioms charged
#print axioms sound
#print axioms realize
#print axioms bursts
end
end TP01.Selector
