/- Natural-number evaluation of the printed vectors, including
the leading digit. The old implementation used ℤ for free offsets. -/
import Fading
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed
noncomputable section
variable {m D : ℕ}

def low (v : Digits m D) : ℕ :=
  ∑ i : Fin D, ((v i).val+1) * (radix m)^i.val

def num (v : Digits m D) := m*(radix m)^D+low v

theorem written (v : Digits m D) : (num v : ℤ) = word v := by
  unfold num low word
  push_cast
  rfl

theorem shift (v : Digits m (D+1)) :
    low v = (v 0).val+1 + radix m * low (fun i : Fin D => v i.succ) := by
  unfold low
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem below (v : Digits m D) : low v < (radix m)^D := by
  induction D with
  | zero => simp [low]
  | succ D ih =>
    rw [shift,pow_succ']
    have h : (v 0).val+1 < radix m := by
      unfold radix
      have := (v 0).isLt
      omega
    have u := Nat.mul_le_mul_left (radix m) (ih (fun i => v i.succ))
    rw [Nat.mul_succ] at u
    omega

theorem covers (v : Digits m D) :
    m*(radix m)^D ≤ num v ∧ num v < (m+1)*(radix m)^D := by
  unfold num
  rw [Nat.succ_mul]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (below v) _⟩

theorem low_one : Function.Injective (low (m:=m) (D:=D)) := by
  induction D with
  | zero =>
    intro v w _
    funext i
    exact Fin.elim0 i
  | succ D ih =>
    intro v w h
    rw [shift,shift] at h
    have t (u : Digits m (D+1)) : (u 0).val+1 < radix m := by
      unfold radix
      have := (u 0).isLt
      omega
    have y := congrArg (· % radix m) h
    dsimp only at y
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (t v),Nat.mod_eq_of_lt (t w)] at y
    have z : v 0 = w 0 := Fin.ext (Nat.succ.inj y)
    rw [z] at h
    have g := Nat.eq_of_mul_eq_mul_left (show 0<radix m by unfold radix;omega)
      (Nat.add_left_cancel h)
    have b := ih g
    funext i
    refine Fin.cases z (fun j => ?_) i
    exact congrFun b j

theorem injective : Function.Injective (num (m:=m) (D:=D)) := by
  intro v w h
  exact low_one (Nat.add_left_cancel h)

#print axioms written
#print axioms shift
#print axioms below
#print axioms covers
#print axioms low_one
#print axioms injective
end
end TP01.Sphere
