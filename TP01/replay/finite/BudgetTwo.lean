/- Stay with a fixed rational endpoint, 2. Convert every arithmetic
test for the patched reference set into a primitive recursive one. -/
import Closure
import FiniteFrame
import Compact
import Canonical
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {A : Set ℕ} {X : Type} [Primcodable X]

theorem bounded_all {r : X → ℕ → Prop} {b : X → ℕ}
    (u : PrimrecRel r) (v : Primrec b) : PrimrecPred (fun x => ∀ i<b x,r x i) := by
  have t : PrimrecRel (fun i x => r x i) := u.comp snd fst
  exact ((PrimrecRel.forall_mem_list t).comp (list_range.comp v) Primrec.id).of_eq
    (fun _ => by simp only [List.mem_range,id_eq])

theorem bounded_ex {r : X → ℕ → Prop} {b : X → ℕ}
    (u : PrimrecRel r) (v : Primrec b) : PrimrecPred (fun x => ∃ i<b x,r x i) := by
  have t : PrimrecRel (fun i x => r x i) := u.comp snd fst
  exact ((PrimrecRel.exists_mem_list t).comp (list_range.comp v) Primrec.id).of_eq
    (fun _ => by simp only [List.mem_range,id_eq])

theorem formula (n : ℕ) : want 2 n=Nat.sqrt (4*n)+1 := by
  have v : 2*root n=Real.sqrt ((4*n:ℕ):ℝ) := by
    rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
    have four : ((4:ℕ):ℝ) = (2:ℝ)^2 := by norm_num
    rw [four,Real.sqrt_sq (by norm_num)]
    rfl
  simp only [want,demand,v,Real.nat_floor_real_sqrt_eq_nat_sqrt]

theorem want_two : Primrec (want 2) :=
  (succ.comp (nat_sqrt.comp (nat_mul.comp (const 4) Primrec.id))).of_eq (fun n => (formula n).symm)

theorem excess (h : escapes A) :
    ∀ᶠ n in atTop, Nat.sqrt n ≤ held A (want 2) n := by
  filter_upwards [h.eventually_ge_atTop 4,root_grows.eventually_ge_atTop 1] with n u v
  have z : 0<root n := one_pos.trans_le v
  have b := (le_div_iff₀ z).mp u
  have t : (Nat.sqrt n:ℝ) ≤ root n := Real.nat_sqrt_le_real_sqrt
  have r : (demand root 2 n:ℝ) ≤ 2*root n :=
    Nat.floor_le (mul_nonneg (by norm_num) z.le)
  have q : demand root 2 n+1+Nat.sqrt n ≤ cnt A n := by
    exact_mod_cast (show (demand root 2 n:ℝ)+1+Nat.sqrt n ≤ (cnt A n:ℝ) by
      linarith only [b,v,t,r])
  rw [held,want]
  omega

theorem patch_two (a : PrimrecPred fun k => k∈A) (h : escapes A) (R : ℕ) :
    PrimrecPred fun k => k∈patched A 2 R :=
  a.and ((nat_le.comp Primrec.id (const R)).or (select_pr a want_two (excess h)))

#print axioms bounded_all
#print axioms bounded_ex
#print axioms formula
#print axioms want_two
#print axioms excess
#print axioms patch_two

end
end TP01.Size.EndCode
