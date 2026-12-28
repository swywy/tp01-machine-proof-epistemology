/-
TP-01 W*. A cyclic difference cover with small ordinary pairwise sums.
The seed {0,1,3} modulo 7 is classical. See the note for references.
Differences use actual carries; the sums have no digit carries.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic
set_option autoImplicit false
namespace TP01.Seven
open Finset

def seed : Finset ℕ := {0,1,3}
def added : Finset ℕ := {0,1,2,3,4,6}

def language (F : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | r+1 => (F ×ˢ language F r).image (fun p => p.1+7*p.2)

abbrev shift := language seed
abbrev twice := language added

theorem step {F : Finset ℕ} {r x i : ℕ} (hi : i ∈ F) (hx : x ∈ language F r) :
    i+7*x ∈ language F (r+1) := by
  rw [language]
  exact mem_image.mpr ⟨(i,x),mem_product.mpr ⟨hi,hx⟩,rfl⟩

theorem unstep {F : Finset ℕ} {r z : ℕ} (h : z ∈ language F (r+1)) :
    ∃ i ∈ F, ∃ x ∈ language F r, z=i+7*x := by
  rw [language] at h
  obtain ⟨⟨i,x⟩,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,(mem_product.mp hi).1,x,(mem_product.mp hi).2,rfl⟩

theorem empty_word (r : ℕ) : 0 ∈ shift r := by
  induction r with
  | zero => simp [shift,language]
  | succ r ih =>
    simpa using step (by decide : 0 ∈ seed) ih

theorem inside {r x : ℕ} (h : x ∈ shift r) : x < 7^r := by
  induction r generalizing x with
  | zero => simp [shift,language] at h;omega
  | succ r ih =>
    obtain ⟨i,hi,t,ht,rfl⟩ := unstep h
    have := ih ht
    simp [seed] at hi
    rw [pow_succ]
    omega

theorem sums {r x y : ℕ} (h : x ∈ shift r) (g : y ∈ shift r) : x+y ∈ twice r := by
  induction r generalizing x y with
  | zero => simp [shift,language,twice] at h g ⊢;omega
  | succ r ih =>
    obtain ⟨i,hi,t,ht,rfl⟩ := unstep h
    obtain ⟨j,hj,s,hs,rfl⟩ := unstep g
    have good : i+j ∈ added := by
      simp [seed,added] at hi hj ⊢
      omega
    rw [show i+7*t+(j+7*s)=i+j+7*(t+s) by omega]
    exact step good (ih ht hs)

theorem twice_card (r : ℕ) : (twice r).card ≤ 6^r := by
  induction r with
  | zero => simp [twice,language]
  | succ r ih =>
    unfold twice
    rw [language,pow_succ']
    apply card_image_le.trans
    rw [card_product,show added.card=6 by decide]
    exact Nat.mul_le_mul_left 6 ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem seed_balance : ∀ a b : Fin 7, ∃ i ∈ seed, ∃ j ∈ seed,
    (a.val+i)%7=(b.val+j)%7 := by decide

theorem balance (a b : ℕ) : ∃ i ∈ seed, ∃ j ∈ seed, (a+i)%7=(b+j)%7 := by
  obtain ⟨i,hi,j,hj,h⟩ := seed_balance
    ⟨a%7,Nat.mod_lt a (by decide)⟩ ⟨b%7,Nat.mod_lt b (by decide)⟩
  refine ⟨i,hi,j,hj,?_⟩
  change (a%7+i)%7=(b%7+j)%7 at h
  rwa [Nat.mod_add_mod,Nat.mod_add_mod] at h

theorem difference (r a b : ℕ) :
    ∃ u ∈ shift r, ∃ v ∈ shift r, a+u ≡ b+v [MOD 7^r] := by
  induction r generalizing a b with
  | zero => exact ⟨0,empty_word _,0,empty_word _,by simp [Nat.ModEq]; omega⟩
  | succ r ih =>
    obtain ⟨i,hi,j,hj,e⟩ := balance a b
    obtain ⟨u,hu,v,hv,w⟩ := ih ((a+i)/7) ((b+j)/7)
    refine ⟨_,step hi hu,_,step hj hv,?_⟩
    have t := (w.mul_left' 7).add_left ((a+i)%7)
    have l := Nat.mod_add_div (a+i) 7
    have g := Nat.mod_add_div (b+j) 7
    rw [pow_succ',
      show a+(i+7*u)=(a+i)%7 + 7*((a+i)/7+u) by omega,
      show b+(j+7*v)=(a+i)%7 + 7*((b+j)/7+v) by omega]
    exact t

theorem meet (r : ℕ) (a b : Fin (7^r)) :
    ∃ t : Fin (7^r), (∃ v ∈ shift r, (t.val+v)%7^r=a.val) ∧
      (∃ u ∈ shift r, (t.val+u)%7^r=b.val) := by
  let m := 7^r
  have mp : 0<m := by unfold m;positivity
  obtain ⟨u,hu,v,hv,z⟩ := difference r a.val b.val
  have vm : v<m := inside hv
  let t : Fin (7^r) := ⟨(a.val+m-v)%m,Nat.mod_lt _ mp⟩
  have e : (t.val+v)%m=a.val := by
    change ((a.val+m-v)%m+v)%m=_
    rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
  have e' : t.val+v ≡ a.val [MOD m] := e.trans (Nat.mod_eq_of_lt a.isLt).symm
  have q := (e'.add_right u).trans z
  rw [show t.val+v+u=t.val+u+v by omega] at q
  have g := Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) q
  exact ⟨t,⟨v,hv,e⟩,⟨u,hu,Eq.trans g (Nat.mod_eq_of_lt b.isLt)⟩⟩

def Good (r : ℕ) (J : Finset (Fin (7^r))) : Prop :=
  ∀ a : Fin (7^r), ∃ j ∈ J, ∃ u ∈ shift r, (j.val+u)%7^r=a.val

theorem good_univ (r : ℕ) : Good r univ := by
  intro a
  exact ⟨a,mem_univ _,0,empty_word _,by rw [add_zero,Nat.mod_eq_of_lt a.isLt]⟩

theorem one_good {r : ℕ} {J K : Finset (Fin (7^r))}
    (cover : ∀ i : Fin (7^r), i ∈ J ∨ i ∈ K) : Good r J ∨ Good r K := by
  by_cases h : Good r J
  · exact .inl h
  · right
    obtain ⟨a,fail⟩ := not_forall.mp h
    intro b
    obtain ⟨i,⟨v,hv,e⟩,u,hu,g⟩ := meet r a b
    exact ⟨i,(cover i).resolve_left (fun ij => fail ⟨i,ij,v,hv,e⟩),u,hu,g⟩

theorem light (k : ℕ) :
    (twice (6*(k+1))).card * (k+1) ≤ 7^(6*(k+1)) := by
  apply (Nat.mul_le_mul (twice_card _) (Nat.lt_two_pow_self (n:=k+1)).le).trans
  rw [pow_mul,← mul_pow,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

#print axioms sums
#print axioms twice_card
#print axioms seed_balance
#print axioms difference
#print axioms meet
#print axioms one_good
#print axioms light
end TP01.Seven
