/- A range property of the printed formula, independent of the proof
repositories. The first indexed prime is q 1. There is no q 0 factor. -/
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open Set Filter
namespace TP01.Text26
noncomputable section
variable {A J R q : ℕ → ℕ} {x y z m i : ℕ}

def stride (q : ℕ → ℕ) (j : ℕ) := ∏ k ∈ Finset.Icc 1 (10*j), q k

structure Formula (A J R q : ℕ → ℕ) : Prop where
  seq : StrictMono A
  start : J 0=0
  jumps : StrictMono J
  first : 29≤q 1
  rise : ∀ i, 1≤i → q i<q (i+1)
  prime : ∀ i, 1≤i → Nat.Prime (q i)
  crt : ∀ m i, 1≤i → i ≤ 10*J m → q i ∣ R m+i
  base : ∀ m, 0<R m
  last : ∀ m, 0<J m → A (J m-1)<R m
  rule : ∀ m i, J m ≤ i → i<J (m+1) →
    A i=R m+(i-J m+1)*stride q (J m)
  amount : ∀ m, (1/10:ℝ) ≤ ∑ i ∈ Finset.Ico (J m) (J (m+1)), (1:ℝ)/A i
  cost : ∀ m, (∑ i ∈ Finset.Ico (J m) (J (m+1)), (1:ℝ)/A i) ≤ 2/10

def consecutive (S : Set ℕ) (x y z : ℕ) :=
  x∈S ∧ y∈S ∧ z∈S ∧ x<y ∧ y<z ∧ ∀ w∈S, x<w → w<z → w=y

def breaks (S : Set ℕ) := ∀ x y z, consecutive S x y z →
  ¬(x.Coprime y ∧ y.Coprime z)

theorem Formula.index (h : Formula A J R q) (g : 1≤i) : i < q i := by
  induction i,g using Nat.le_induction with
  | base => exact lt_of_lt_of_le (by decide) h.first
  | succ i u ih => have := h.rise i u;omega

theorem Formula.unit (h : Formula A J R q) (m : ℕ) : (R m).Coprime (stride q (J m)) := by
  apply Nat.Coprime.prod_right
  intro k u
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp u
  apply Nat.Coprime.symm
  apply (h.prime k l).coprime_iff_not_dvd.mpr
  intro g
  have b := (Nat.dvd_add_right g).mp (h.crt m k l r)
  exact (h.index l).not_ge (Nat.le_of_dvd l b)

theorem Formula.adjacent (h : Formula A J R q) (l : J m ≤ i) (u : i+1<J (m+1)) :
    (A i).Coprime (A (i+1)) := by
  rw [h.rule m i l (by omega),h.rule m (i+1) (by omega) u,
    show i+1-J m+1 = i-J m+1+1 by omega,Nat.succ_mul (i-J m+1),←Nat.add_assoc,
    Nat.coprime_self_add_right,Nat.coprime_add_mul_right_left]
  exact h.unit m

theorem Formula.width (h : Formula A J R q) (l : 21 ≤ m) : J m+2 < J (m+1) := by
  by_contra! u
  have b : (∑ k ∈ Finset.Ico (J m) (J (m+1)), (1:ℝ)/A k) ≤
      ∑ _k ∈ Finset.Ico (J m) (J (m+1)), (1:ℝ)/21 := by
    apply Finset.sum_le_sum
    intro k hk
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast (((l.trans (h.jumps.id_le m)).trans (Finset.mem_Ico.mp hk).1).trans
      (h.seq.id_le k))
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ico] at b
  have y : (((J (m+1)-J m:ℕ):ℝ)) ≤ 2 := by exact_mod_cast (show J (m+1)-J m ≤ 2 by omega)
  linarith only [h.amount m,b,y]

theorem three (h : StrictMono A) (i : ℕ) :
    consecutive (range A) (A i) (A (i+1)) (A (i+2)) := by
  refine ⟨mem_range_self _,mem_range_self _,mem_range_self _,h (by omega),h (by omega),?_⟩
  rintro _ ⟨j,rfl⟩ u v
  have y := h.lt_iff_lt.mp u
  have z := h.lt_iff_lt.mp v
  rw [show j=i+1 by omega]

#print axioms Formula.index
#print axioms Formula.unit
#print axioms Formula.adjacent
#print axioms Formula.width
#print axioms three
end
end TP01.Text26
