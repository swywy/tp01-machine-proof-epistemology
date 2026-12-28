/- TP01 W*. A union bound over the d=2m² possible bad digits. -/
import DigitX
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option autoImplicit false
open Set Finset
namespace TP01.Exact
noncomputable section

def column (B N t : ℕ) : Finset ℕ :=
  (Finset.range (N/B^(t+1)) ×ˢ (({0,B-1} : Finset ℕ) ×ˢ Finset.range (B^t))).image
    (fun p => (p.1*B+p.2.1)*B^t+p.2.2)

theorem col_mem {B N t x : ℕ} (b : 0<B) (d : B^(t+1) ∣ N)
    (h : x<N) (edge : Edge B x t) : x ∈ column B N t := by
  let q := x / B^t
  have bound : q/B < N/B^(t+1) := by
    unfold q
    rw [Nat.div_div_eq_div_mul,← pow_succ]
    apply Nat.div_lt_of_lt_mul
    rwa [Nat.mul_div_cancel' d]
  refine Finset.mem_image.mpr ⟨(q/B,q%B,x%B^t),?_,?_⟩
  · simp only [Finset.mem_product,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨bound,edge,Nat.mod_lt _ (pow_pos b _)⟩
  · change (q/B*B+q%B)*B^t+x%B^t=x
    rw [mul_comm (q/B),Nat.div_add_mod,mul_comm]
    exact Nat.div_add_mod _ _

theorem col_bound {B : ℕ} (bp : 0<B) (N t : ℕ) :
    (column B N t).card ≤ 2*N/B := by
  have h : (column B N t).card ≤ N/B^(t+1)*(2*B^t) := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range]
    have e : ({0,B-1} : Finset ℕ).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans_eq (by rw [Finset.card_singleton])
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e)
  apply h.trans
  apply (Nat.le_div_iff_mul_le bp).mpr
  rw [show (N/B^(t+1)*(2*B^t))*B=2*((N/B^(t+1))*B^(t+1)) by ring]
  exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

def marked (k N : ℕ) :=
  (Finset.range (d0Param k)).biUnion (fun s => column (BParam k) N (s+1))

theorem marked_mem {k N x : ℕ} (dn : QParam k ∣ N) (lt : x<N) (h : Mark k x) :
    x ∈ marked k N := by
  obtain ⟨s,hs,e⟩ := h
  have ds : BParam k^(s+1+1) ∣ QParam k := Nat.pow_dvd_pow _ (Nat.succ_le_succ hs)
  exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_range.mpr hs,
    col_mem (BParam_pos k) (ds.trans dn) lt e⟩

theorem mark_bound (k N : ℕ) : (k+1)*(marked k N).card ≤ N := by
  let c := 2*N/BParam k
  have h : (marked k N).card ≤ d0Param k*c := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (g:=fun _ => c)
      (fun i _ => col_bound (BParam_pos k) N (i+1))).trans_eq
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  have bound : 2*((k+1)*d0Param k) ≤ BParam k := by
    apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (d0Param k) (stage_le_m k))).trans
    unfold BParam d0Param
    rw [show 2*(mParam k*(mParam k*(2*mParam k)))=4*(mParam k)^3 by ring]
    omega
  have b : 2*((k+1)*(d0Param k*c)) ≤ 2*N := by
    rw [←mul_assoc (k+1) (d0Param k) c,←mul_assoc]
    exact (Nat.mul_le_mul_right c bound).trans
      (by rw [mul_comm (BParam k) c];exact Nat.div_mul_le_self (2*N) (BParam k))
  exact (Nat.mul_le_mul_left _ h).trans (by omega)

#print axioms col_mem
#print axioms col_bound
#print axioms marked_mem
#print axioms mark_bound
end
end TP01.Exact
