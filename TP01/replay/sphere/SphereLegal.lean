/- Repeated summands allowed. No use of a progression-free certificate. -/
import SpherePieces
import Repeat
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed
noncomputable section
variable {m i j x y a b : ℕ} {p R K : ℕ → ℕ}

theorem Plan.separated (t : Plan m p R K) (h : i<j) (u : x∈block m p R K i)
    (v : y∈block m p R K j) : x<y :=
  ((t.shape u).2.trans_le (t.step h)).trans_le (t.shape v).1

theorem Plan.filled (t : Plan m p R K) (i : ℕ) : ∃ x, x ∈ block m p R K i := by
  have a := t.digits
  have g := t.wide i
  have u : 0 < (shell m (dim i) (K i)).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at g
    exact g.not_gt (by positivity)
  obtain ⟨v,h⟩ := Finset.card_pos.mp u
  exact ⟨_,v,h,rfl⟩

theorem Plan.infinite (t : Plan m p R K) : (body m p R K).Infinite := by
  choose f h using t.filled
  have u : StrictMono f := fun i j g => t.separated g (h i) (h j)
  exact Set.infinite_of_injective_forall_mem u.injective fun i => mem_iUnion_of_mem i (h i)

theorem residue (g : i≤j) (u : x∈block m p R K j) :
    x%p i = R j%p i := by
  obtain ⟨v,_,rfl⟩ := u
  have d : p i ∣ run p j := Finset.dvd_prod_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le g))
  have h : run p j * num v + R j ≡ R j [MOD run p j] := by
    rw [add_comm];exact Nat.add_mul_mod_self_left _ _ _
  exact h.of_dvd d

theorem Plan.rival (t : Plan m p R K) (u : a∈block m p R K i)
    (v : b∈block m p R K j) (h : a<b) :
    b%p i = if i=j then 0 else 1 := by
  rcases lt_trichotomy i j with g|rfl|g
  · rw [if_neg g.ne,residue g.le v,t.prev i j g]
  · rw [if_pos rfl,residue le_rfl v,t.own _]
  · exact (h.not_ge (t.separated g v u).le).elim

theorem Plan.legal (t : Plan m p R K) : Reading.strict (body m p R K) := by
  refine ⟨t.infinite,?_⟩
  intro a x b y c z h l d
  obtain ⟨i,u⟩ := mem_iUnion.mp x
  obtain ⟨j,v⟩ := mem_iUnion.mp y
  obtain ⟨k,w⟩ := mem_iUnion.mp z
  have hp := t.high i
  have r := Nat.mod_eq_zero_of_dvd (dvd_trans
    (Nat.dvd_of_mod_eq_zero ((residue le_rfl u).trans (t.own _))) d)
  rw [Nat.add_mod,t.rival u v h,t.rival u w l] at r
  have s : (if i=j then 0 else 1) + (if i=k then 0 else 1) < p i := by
    split_ifs <;> omega
  rw [Nat.mod_eq_of_lt s] at r
  have ij : i=j := by split_ifs at r <;> omega
  have ik : i=k := by split_ifs at r;omega
  subst j
  subst k
  have e := (t.shape u).1
  have f := (t.shape v).2
  have g := (t.shape w).2
  unfold top at f g
  rw [Nat.succ_mul] at f g
  have z := Nat.mul_le_mul_right (unit m p i) t.digits
  obtain ⟨q,bq⟩ := d
  rcases lt_or_ge q 3 with n|n
  · have := Nat.mul_le_mul_left a (show q ≤ 2 by omega)
    omega
  · have := Nat.mul_le_mul_left a n
    omega

#print axioms Plan.separated
#print axioms Plan.filled
#print axioms Plan.infinite
#print axioms residue
#print axioms Plan.rival
#print axioms Plan.legal
end
end TP01.Sphere
