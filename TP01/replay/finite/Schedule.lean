/- A finite search for each contact. Once the ambient source and the
prefix are fixed, the remaining constants no longer depend on the input. -/
import BudgetTwo
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {A : Set ℕ} {R K : ℕ}

def beginAt (K R i : ℕ) := (K+i+R+3)*(K+i+R+3)
def testAt (A : Set ℕ) (K R i j : ℕ) :=
  beginAt K R i ≤ j ∧ cnt (patched A 2 R) j ≤ want 2 j + R

theorem first_pr (K R : ℕ) : Primrec (beginAt K R) := by
  have v : Primrec fun i : ℕ => K+i+R+3 :=
    nat_add.comp (nat_add.comp (nat_add.comp (const K) Primrec.id) (const R)) (const 3)
  exact nat_mul.comp v v

theorem test_pr (a : PrimrecPred fun k => k∈A) (h : escapes A) (K R : ℕ) :
    PrimrecRel (testAt A K R) :=
  (nat_le.comp ((first_pr K R).comp fst) snd).and
    (nat_le.comp ((count_pr (patch_two a h R)).comp snd)
      (nat_add.comp (want_two.comp snd) (const R)))

theorem begin_ge (K R i : ℕ) : K+i+R+3 ≤ beginAt K R i :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem contact_bounded (h : escapes A) (K R : ℕ) :
    ∃ L : ℕ, ∀ i : ℕ, ∃ j≤H L (beginAt K R i),testAt A K R i j := by
  obtain ⟨L,t⟩ := eventually_atTop.mp (excess h)
  refine ⟨L,fun i => ?_⟩
  let n := beginAt K R i
  have l : drop A (want 2) n ≤ n :=
    (low A _ (le_refl n)).trans ((Nat.sub_le _ _).trans (cnt_upper _ _))
  obtain ⟨j,u,v⟩ := attains A (want 2) n
  have g : j ≤ H L n := by
    by_contra! y
    have a := t j (le_trans (le_max_left _ _) y.le)
    have b : n+1≤Nat.sqrt j := Nat.le_sqrt.mpr (le_trans (le_max_right _ _) y.le)
    omega
  have k : K+i+R+3 ≤ n := begin_ge K R i
  have z := patch_bound A 2 (R:=R) (n:=j) (by omega)
  have ht : Monotone (want 2) := want_mono (by norm_num)
  have s := budget A ht j
  have r := increasing A (want 2) u
  have o := low A (want 2) (le_refl j)
  unfold held at o v
  exact ⟨j,g,u,by omega⟩

theorem schedule (a : PrimrecPred fun k => k∈A) (h : escapes A) (K R : ℕ) :
    ∃ J, Primrec J ∧ ∀ i, testAt A K R i (J i) := by
  obtain ⟨L,t⟩ := contact_bounded h K R
  have u : Primrec (H L) := nat_max.comp (const L) (nat_mul.comp succ succ)
  refine ⟨fun i => Nat.findGreatest (testAt A K R i) (H L (beginAt K R i)),
    nat_findGreatest (u.comp (first_pr K R)) (test_pr a h K R),fun i => ?_⟩
  obtain ⟨j,b,v⟩ := t i
  exact Nat.findGreatest_spec b v

theorem spec {i j : ℕ} (t : testAt A K R i j)
    (u : lowerFrom (patched A 2 R) 2 R) :
    K+i < j ∧ cnt (patched A 2 R) (K+i) + (R+2) ≤ cnt (patched A 2 R) j ∧
    (cnt (patched A 2 R) j:ℝ)<2*root j+((R+2:ℕ):ℝ) := by
  have l := (begin_ge K R i).trans t.1
  have v : K+i+R+3≤Nat.sqrt j := Nat.le_sqrt.mpr t.1
  have b := Strip.root_positive (show 0<j by omega)
  have w := (le_div_iff₀ b).mp (u j (by omega))
  have y : (Nat.sqrt j:ℝ) ≤ root j := Real.nat_sqrt_le_real_sqrt
  have z : Nat.sqrt j ≤ cnt (patched A 2 R) j := Nat.cast_le.mp (by linarith only [y,b,w] :
    (Nat.sqrt j:ℝ) ≤ (cnt (patched A 2 R) j:ℝ))
  have g := cnt_upper (patched A 2 R) (K+i)
  refine ⟨by omega, by omega,?_⟩
  have a : (cnt (patched A 2 R) j:ℝ) ≤ (demand root 2 j:ℝ)+1+R := by
    exact_mod_cast (show cnt (patched A 2 R) j ≤ demand root 2 j + 1 + R from t.2)
  have d : (demand root 2 j:ℝ) ≤ 2*root j := Nat.floor_le (mul_nonneg (by norm_num) b.le)
  push_cast
  linarith only [a,d]

#print axioms first_pr
#print axioms test_pr
#print axioms begin_ge
#print axioms contact_bounded
#print axioms schedule
#print axioms spec

end
end TP01.Size.EndCode
