/-
TP01 W*. Exceptions are observable in the output itself.
Any saturated digit in w stays saturated or becomes zero after adding a
single power of the base, even if a long chain of carries occurs.
-/
import StageX
set_option autoImplicit false
open Set
namespace TP01.Exact

def Edge (B x i : ℕ) := digit B x i=0 ∨ digit B x i=B-1

def Mark (k x : ℕ) : Prop := ∃ s < d0Param k, Edge (BParam k) x (s+1)

theorem saturated {B w a i : ℕ} (bp : 0<B) (h : digit B w i=B-1) :
    Edge B (B^a+w) i := by
  by_cases lo : i<a
  · right
    rw [digit_add_mul_pow bp (dvd_refl (B^a)) lo,h]
  have p : 0 < B^i := pow_pos bp _
  have b : B^a ≤ B^i := Nat.pow_le_pow_right bp (by omega)
  have x : w/B^i ≤ (B^a+w)/B^i := Nat.div_le_div_right (by omega)
  have y : (B^a+w)/B^i ≤ w/B^i+1 := by
    rw [←Nat.add_div_right w p]
    exact Nat.div_le_div_right (by omega)
  unfold Edge digit
  unfold digit at h
  rcases eq_or_ne ((B^a+w)/B^i) (w/B^i) with e|e
  · right
    rwa [e]
  · left
    rw [show (B^a+w)/B^i=w/B^i+1 by omega,
      ←Nat.mod_add_mod,h,Nat.sub_add_cancel bp,Nat.mod_self]

theorem dirty {k w : ℕ} (bad : ¬ Clean k w) :
    ∃ s < d0Param k, digit (BParam k) w (s+1)=BParam k-1 := by
  unfold Clean at bad
  push Not at bad
  obtain ⟨s,hs,h⟩ := bad
  refine ⟨s,hs,?_⟩
  unfold digit at h ⊢
  rw [pow_succ',←Nat.div_div_eq_div_mul]
  have := Nat.mod_lt (w/BParam k / BParam k ^ s) (BParam_pos k)
  omega

theorem dirty_add {k w x : ℕ} (bad : ¬ Clean k w) (old : x ∈ Jk k ∨ x ∈ Hk k) :
    Mark k (x+w) := by
  obtain ⟨s,hs,h⟩ := dirty bad
  have lt : s+1 < dParam k := Nat.succ_lt_succ hs
  refine ⟨s,hs,?_⟩
  rcases old with j | ⟨j,u,rfl⟩
  · right
    rw [digit_add_mul_pow (BParam_pos k) j.2.2 lt,h]
  · have d : QParam k ∣ (mParam k+j.val)*D0 k :=
      dvd_mul_of_dvd_right (QParam_dvd_D0 k) _
    unfold hub Edge
    rw [add_assoc,digit_add_mul_pow (BParam_pos k) d lt]
    exact saturated (BParam_pos k) h

theorem other_zero {k : ℕ} {c : Cfg k} {j : Fin (mParam k)} {u : Fin (2*mParam k)}
    (other : hub k j u ∉ hubSet k c) : coeffPair k c (j,u)=0 := by
  classical
  have h : ¬ ∃ v, j ∈ c.1.val ∧ c.2 j v = u := by
    rintro ⟨v,hj,e⟩
    exact other ⟨j,hj,v,by rw [e]⟩
  rw [coeffPair,dif_neg h]

theorem control {k x w : ℕ} {r : Fin (RParam k)}
    (old : x ∈ Jk k ∨ x ∈ Hk k \ hubSet k (getCfg k r))
    (new : w ∈ Wk k r) :
    linForm k (getCfg k r) (x+w)%mParam k=0 ∨ Mark k (x+w) := by
  by_cases ok : Clean k w
  · left
    have z := new.2.2.2 ok
    rcases old with j | ⟨⟨j,u,rfl⟩,other⟩
    · rwa [linForm_add_mul_QParam _ j.2.2]
    · rwa [linForm_hub_add _ _ _ ok,other_zero other,add_zero]
  · exact .inr (dirty_add ok (old.imp_right (fun g => g.1)))

#print axioms saturated
#print axioms dirty
#print axioms dirty_add
#print axioms other_zero
#print axioms control
end TP01.Exact
