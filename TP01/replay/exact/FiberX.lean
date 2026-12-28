/-
TP01 W*. Once the quotient by m is known, the higher digits are fixed;
the zero condition then recovers the residue modulo m.
-/
import StageX
set_option autoImplicit false
open Set
namespace TP01.Exact
noncomputable section

def fiber {k : ℕ} (c : Cfg k) (N : ℕ) :=
  (Finset.range N).filter (fun n => linForm k c n % mParam k=0)

theorem fiber_inj {k : ℕ} (c : Cfg k) {x y : ℕ}
    (hx : linForm k c x % mParam k=0) (hy : linForm k c y % mParam k=0)
    (q : x/mParam k=y/mParam k) : x=y := by
  have e : BParam k = mParam k*(8*mParam k^2) := by unfold BParam; ring
  have d : mParam k ∣ BParam k := ⟨_,e⟩
  have high : x/BParam k=y/BParam k := by
    rw [e,←Nat.div_div_eq_div_mul x,←Nat.div_div_eq_div_mul y,q]
  unfold linForm at hx hy
  rw [high] at hx
  have z : x%BParam k + hiForm k c (y/BParam k) ≡
      y%BParam k + hiForm k c (y/BParam k) [MOD mParam k] := hx.trans hy.symm
  have rem := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) z
  unfold Nat.ModEq at rem
  rw [Nat.mod_mod_of_dvd x d,Nat.mod_mod_of_dvd y d] at rem
  have a := Nat.div_add_mod x (mParam k)
  rw [rem,q,Nat.div_add_mod] at a
  exact a.symm

theorem fiber_bound {k N : ℕ} (c : Cfg k) (dn : QParam k ∣ N) :
    (k+1)*(fiber c N).card ≤ N := by
  have d : mParam k ∣ BParam k := ⟨8*mParam k^2,by unfold BParam;ring⟩
  have dn' := d.trans ((BParam_dvd_QParam k).trans dn)
  have h : (fiber c N).card ≤ (Finset.range (N/mParam k)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n/mParam k)
    · intro x hx
      apply Finset.mem_range.mpr
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_div_cancel' dn']
      exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    · intro x hx y hy e
      have fx := Finset.mem_filter.mp (show x ∈ fiber c N from hx)
      have fy := Finset.mem_filter.mp (show y ∈ fiber c N from hy)
      exact fiber_inj c fx.2 fy.2 e
  rw [Finset.card_range] at h
  exact (Nat.mul_le_mul (stage_le_m k) h).trans_eq (Nat.mul_div_cancel' dn')

#print axioms fiber_inj
#print axioms fiber_bound
end
end TP01.Exact
