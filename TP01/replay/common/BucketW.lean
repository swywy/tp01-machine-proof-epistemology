/- TP-01 W. Sums of two occupied slots, with one possible carry. -/
import RowsW
set_option autoImplicit false
open Set
namespace TP01.Common
noncomputable section

theorem small_slot {k x : ℕ} (hx : x < L0 k) : Slot k x := by
  have := scale_chain k
  refine ⟨0, Cube.zero_mem _ _ _, x, by omega, ?_⟩
  rw [Nat.mod_eq_of_lt (show x < PParam k by omega),zero_mul,zero_add]

def buckets (k N : ℕ) : Finset ℕ :=
  ((Finset.range (N / PParam k)) ×ˢ
    (shiftsW k ×ˢ (shiftsW k ×ˢ (Finset.range 2 ×ˢ Finset.range (D0 k))))).image
    (fun p => p.1*PParam k + (((p.2.1+p.2.2.1+p.2.2.2.1)*D0 k+p.2.2.2.2)%PParam k))

theorem bucket_mem {k N x y : ℕ} (dn : PParam k ∣ N)
    (lt : x+y<N) (hx : Slot k x) (hy : Slot k y) : x+y ∈ buckets k N := by
  obtain ⟨u,hu,s,hs,eu⟩ := hx
  obtain ⟨v,hv,t,ht,ev⟩ := hy
  have h : ∃ e j : ℕ, e<2 ∧ j<D0 k ∧ s+t=e*D0 k+j := by
    by_cases h : s+t < D0 k
    · exact ⟨0,s+t,by omega,h,by simp⟩
    · exact ⟨1,s+t-D0 k,by omega,by omega,by rw [one_mul];omega⟩
  obtain ⟨e,j,he,hj,ec⟩ := h
  have quot : (x+y)/PParam k < N/PParam k := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_div_cancel' dn]
    exact lt
  have ee : (x+y)%PParam k = ((u+v+e)*D0 k+j)%PParam k := by
    rw [Nat.add_mod,eu,ev]
    congr 1
    rw [add_mul,add_mul]
    omega
  refine Finset.mem_image.mpr ⟨((x+y)/PParam k,u,v,e,j),?_,?_⟩
  · simp only [Finset.mem_product,Finset.mem_range]
    exact ⟨quot,hu,hv,he,hj⟩
  · change ((x+y)/PParam k)*PParam k + ((u+v+e)*D0 k+j)%PParam k = x+y
    rw [← ee,mul_comm,Nat.div_add_mod]

theorem sparse_shift (k : ℕ) : (shiftsW k).card^2*(k+1) ≤ mParam k := by
  have h := Cube.thin (k+1) (mParam k) (m_eq k)
  have a := Nat.lt_two_pow_self (n:=8*(k+1))
  exact (Nat.mul_le_mul_left _ (show k+1≤2^(8*(k+1)) by omega)).trans h

theorem bucket_bound (k N : ℕ) : (k+1)*(buckets k N).card ≤ 2*N := by
  let u := (shiftsW k).card
  have h : (buckets k N).card ≤ (N/PParam k)*(u*(u*(2*D0 k))) := by
    apply Finset.card_image_le.trans_eq
    simp only [Finset.card_product,Finset.card_range,u]
  calc
    _ ≤ (k+1)*((N/PParam k)*(u*(u*(2*D0 k)))) := Nat.mul_le_mul_left _ h
    _ = 2*((N/PParam k)*((u^2*(k+1))*D0 k)) := by ring
    _ ≤ 2*((N/PParam k)*(mParam k*D0 k)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (sparse_shift k)))
    _ ≤ 2*N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N (PParam k))

#print axioms small_slot
#print axioms bucket_mem
#print axioms sparse_shift
#print axioms bucket_bound
end
end TP01.Common
