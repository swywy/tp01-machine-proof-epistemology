/- Assemble infinite successive blocks from a local choice.
The stride is the exact positive-index product of the text. -/
import Triple26
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
set_option autoImplicit false
open Set Filter
namespace TP01.Text26
noncomputable section
variable {q : ℕ → ℕ}

def weight (R P L : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 L, (1:ℝ)/((R+j*P:ℕ):ℝ)

structure Piece (q : ℕ → ℕ) (j t : ℕ) where
  r : ℕ
  l : ℕ
  positive : 0<l
  next : t<r
  crt : ∀ i, 1≤i → i ≤ 10*j → q i ∣ r+i
  amount : 1/10 ≤ weight r (stride q j) l
  cost : weight r (stride q j) l ≤ 2/10

structure Ready (q : ℕ → ℕ) where
  first : 29≤q 1
  rise : ∀ i, 1≤i → q i<q (i+1)
  prime : ∀ i, 1≤i → Nat.Prime (q i)
  pick : ∀ j t : ℕ, Piece q j t

namespace Ready
variable (v : Ready q)

def walk : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let b := walk i
    let s := v.pick b.1 b.2
    (b.1+s.l,s.r+s.l*stride q b.1)

def J (i : ℕ) := (v.walk i).1
def last (i : ℕ) := (v.walk i).2
def part (i : ℕ) := v.pick (v.J i) (v.last i)
def R (i : ℕ) := (v.part i).r
def L (i : ℕ) := (v.part i).l
def P (i : ℕ) := stride q (v.J i)

theorem start : v.J 0 = 0 := rfl
theorem next (i : ℕ) : v.J (i+1)=v.J i+v.L i := rfl
theorem end_eq (i : ℕ) : v.last (i+1)=v.R i+v.L i*v.P i := rfl
theorem pos (i : ℕ) : 0 < v.P i := by
  unfold P stride
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j t => (v.prime j (Finset.mem_Icc.mp t).1).ne_zero)

theorem advance (i : ℕ) : v.last i < v.R i := (v.part i).next

theorem goes : StrictMono v.J := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [v.next]
  exact Nat.lt_add_of_pos_right (v.part i).positive

theorem slot (n : ℕ) : ∃ i, v.J i ≤ n ∧ n < v.J (i+1) := by
  have u : ∃ j, n < v.J j := ⟨n+1,v.goes.id_le _⟩
  have b := Nat.find_spec u
  have e : 0 < Nat.find u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,v.start] at b
    omega
  refine ⟨Nat.find u-1,le_of_not_gt (Nat.find_min u (by omega)),?_⟩
  rw [Nat.sub_add_cancel e]
  exact b

def term (n : ℕ) :=
  let i := Classical.choose (v.slot n)
  v.R i + (n-v.J i+1)*v.P i

theorem formula {i n : ℕ} (a : v.J i ≤ n) (b : n < v.J (i+1)) :
    v.term n=v.R i+(n-v.J i+1)*v.P i := by
  obtain ⟨u,t⟩ := Classical.choose_spec (v.slot n)
  have h := v.goes.lt_iff_lt.mp (u.trans_lt b)
  have g := v.goes.lt_iff_lt.mp (a.trans_lt t)
  unfold term
  rw [show Classical.choose (v.slot n)=i by omega]

#print axioms start
#print axioms next
#print axioms end_eq
#print axioms pos
#print axioms advance
#print axioms goes
#print axioms slot
#print axioms formula
end Ready
end
end TP01.Text26
