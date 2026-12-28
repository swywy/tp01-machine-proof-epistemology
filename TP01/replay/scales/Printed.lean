/- The digit blocks in the printed #12(ii). Signed shifts are allowed.
Only the h lowest digits are needed on [1,N] when N < L*b^h. -/
import FinitePool
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
set_option autoImplicit false
open Filter Set
namespace TP01.Printed
open Thin
noncomputable section
variable {m D h L N : ℕ} {R : ℤ}

def radix (m : ℕ) := 2*m+1
abbrev Digits (m D : ℕ) := Fin D → Fin m

def word (v : Digits m D) : ℤ :=
  (m:ℤ) * (radix m:ℤ)^D +
    ∑ i : Fin D, ((v i).val+1:ℤ) * (radix m:ℤ)^i.val

def slice (m D L : ℕ) (R : ℤ) : Set ℕ :=
  {x | ∃ v : Digits m D, (x:ℤ) = (L:ℤ) * word v + R}

def short (h : ℕ) (a : 0<m) (v : Digits m D) : Digits m h :=
  fun i => if q : i.val < D then v ⟨i.val,q⟩ else ⟨0,a⟩

def pad (D : ℕ) (a : 0<m) (v : Digits m h) : Digits m D :=
  fun i => if q : i.val < h then v ⟨i.val,q⟩ else ⟨0,a⟩

theorem agree (h : ℕ) (a : 0<m) (v : Digits m D) :
    (radix m:ℤ)^h ∣ word v - word (pad D a (short h a v)) := by
  unfold word
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  by_cases t : i.val < h
  · simp [pad,short,t,i.isLt]
  · rw [←sub_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (le_of_not_gt t)) _

def decode (D L : ℕ) (R : ℤ) (a : 0<m) (v : Digits m h) : ℕ :=
  (((L:ℤ)*word (pad D a v)+R) % ((L:ℤ)*(radix m:ℤ)^h)).toNat

theorem lower_digits (a : 0<m) (t : N < L * (radix m)^h) :
    cnt (slice m D L R) N ≤ m^h := by
  let f := decode (m:=m) (h:=h) D L R a
  have s : slice m D L R ∩ Icc 1 N ⊆ f '' univ := by
    rintro x ⟨⟨v,e⟩,_,le⟩
    refine ⟨short h a v,mem_univ _,?_⟩
    have c : (L:ℤ)*word (pad D a (short h a v)) + R ≡
        (x:ℤ) [ZMOD (L:ℤ)*(radix m:ℤ)^h] := by
      apply Int.modEq_iff_dvd.mpr
      rw [e,add_sub_add_right_eq_sub,←mul_sub]
      exact mul_dvd_mul_left _ (agree h a v)
    have z : (x:ℤ) < (L:ℤ)*(radix m:ℤ)^h := by exact_mod_cast le.trans_lt t
    unfold f decode
    rw [c.eq,Int.emod_eq_of_lt (by positivity) z,Int.toNat_natCast]
  refine (Set.ncard_le_ncard s ((finite_univ).image f)).trans
    ((Set.ncard_image_le (finite_univ)).trans ?_)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin]

#print axioms agree
#print axioms lower_digits
end
end TP01.Printed
