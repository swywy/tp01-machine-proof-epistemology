/-
TP01 W*. There are at most 6^r ordinary sums of the seven-adic slots.
Each extends by less than D to the left, so a sum costs at most 4D values.
-/
import StageX
set_option autoImplicit false
open Set
namespace TP01.Exact
noncomputable section

def buckets (k N : ℕ) : Finset ℕ :=
  ((Finset.range (N / PParam k)) ×ˢ
    (Seven.twice (level k) ×ˢ Finset.range (4*D0 k))).image
    (fun p => p.1*PParam k + (((p.2.1+(mParam k-2))*D0 k+p.2.2)%PParam k))

theorem shifted_sum {k w z : ℕ} (hw : Slot k w) (hz : Slot k z) :
    ∃ s ∈ Seven.twice (level k), ∃ t < 4*D0 k,
      w+z ≡ (s+(mParam k-2))*D0 k+t [MOD PParam k] := by
  obtain ⟨u,hu,b,x,hb,hx,e⟩ := hw
  obtain ⟨v,hv,c,y,hc,hy,f⟩ := hz
  have e' : w+b ≡ u*D0 k+x [MOD PParam k] := e.trans (by rw [←e,Nat.mod_mod])
  have f' : z+c ≡ v*D0 k+y [MOD PParam k] := f.trans (by rw [←f,Nat.mod_mod])
  let t := 2*D0 k+x+y-(b+c)
  have tt : t+(b+c)=2*D0 k+x+y := Nat.sub_add_cancel (by omega)
  refine ⟨u+v,Seven.sums hu hv,t,by omega,?_⟩
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (b+c))
  have mm : (mParam k-2)*D0 k+2*D0 k = PParam k := by
    rw [← add_mul, Nat.sub_add_cancel (by have := mParam_ge_four k;omega)]
    rfl
  have eq : (u+v+(mParam k-2))*D0 k+t+(b+c) = u*D0 k+x+(v*D0 k+y)+PParam k := by
    rw [add_mul,add_mul]
    omega
  rw [eq,show w+z+(b+c)=w+b+(z+c) by omega]
  exact Eq.trans (e'.add f') (Nat.add_mod_right _ _).symm

theorem bucket_mem {k N x y : ℕ} (dn : PParam k ∣ N)
    (lt : x+y<N) (hx : Slot k x) (hy : Slot k y) : x+y ∈ buckets k N := by
  obtain ⟨s,hs,t,ht,e⟩ := shifted_sum hx hy
  have quot : (x+y)/PParam k < N/PParam k := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_div_cancel' dn]
    exact lt
  refine Finset.mem_image.mpr ⟨((x+y)/PParam k,s,t),?_,?_⟩
  · simp only [Finset.mem_product,Finset.mem_range]
    exact ⟨quot,hs,ht⟩
  · change ((x+y)/PParam k)*PParam k + ((s+(mParam k-2))*D0 k+t)%PParam k = x+y
    unfold Nat.ModEq at e
    rw [←e,mul_comm,Nat.div_add_mod]

theorem bucket_bound (k N : ℕ) : (k+1)*(buckets k N).card ≤ 4*N := by
  let u := (Seven.twice (level k)).card
  have small : u*(k+1)≤mParam k := by unfold u mParam level;exact Seven.light k
  have h : (buckets k N).card ≤ (N/PParam k)*(u*(4*D0 k)) := by
    apply Finset.card_image_le.trans_eq
    simp only [Finset.card_product,Finset.card_range,u]
  calc
    _ ≤ (k+1)*((N/PParam k)*(u*(4*D0 k))) := Nat.mul_le_mul_left _ h
    _ = 4*((N/PParam k)*((u*(k+1))*D0 k)) := by ring
    _ ≤ 4*((N/PParam k)*(mParam k*D0 k)) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small))
    _ ≤ 4*N := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self N (PParam k))

#print axioms shifted_sum
#print axioms bucket_mem
#print axioms bucket_bound
end
end TP01.Exact
