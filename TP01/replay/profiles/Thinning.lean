/-
A canonical change of witness, with pointwise least prefix counts.
For t nondecreasing, retain at least min(t(n), a(n)) at each n, and
attain that bound at arbitrarily large n. The minimum over the future
need not be locally computable. All counts use the interval [1,n].
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Find
set_option autoImplicit false
open Set
open scoped Classical
namespace TP01.Thin
noncomputable section

def cnt (A : Set ℕ) (n : ℕ) := (A ∩ Icc 1 n).ncard

theorem cnt_zero (A : Set ℕ) : cnt A 0 = 0 := by simp [cnt]

theorem cnt_step (A : Set ℕ) (n : ℕ) :
    cnt A (n+1) = if n+1∈A then cnt A n+1 else cnt A n := by
  have step : ∀ x, x ∈ A ∩ Icc 1 (n+1) ↔ (x=n+1 ∧ n+1∈A) ∨ x∈A ∩ Icc 1 n := by
    intro x
    constructor
    · rintro ⟨a,l,h⟩
      by_cases p : x=n+1
      · exact .inl ⟨p,p ▸ a⟩
      · exact .inr ⟨a,l,by omega⟩
    · rintro (⟨rfl,u⟩|⟨u,l,h⟩)
      · exact ⟨u,by omega,le_rfl⟩
      · exact ⟨u,l,by omega⟩
  unfold cnt
  by_cases p : n+1∈A
  · have e : A ∩ Icc 1 (n+1) = insert (n+1) (A ∩ Icc 1 n) := by
      ext x
      simp only [step,p,and_true,mem_insert_iff]
    rw [if_pos p,e,Set.ncard_insert_of_notMem _ ((finite_Icc 1 n).inter_of_right A)]
    exact fun h => (by have : n+1≤n := h.2.2; omega)
  · have e : A ∩ Icc 1 (n+1) = A ∩ Icc 1 n := by
      ext x
      simp only [step,p,and_false,false_or]
    rw [e,if_neg p]

theorem cnt_mono {A B : Set ℕ} (s : A ⊆ B) (n : ℕ) : cnt A n ≤ cnt B n :=
  Set.ncard_le_ncard (fun _ h => ⟨s h.1,h.2⟩) ((finite_Icc 1 n).inter_of_right B)

theorem diff_mono {A B : Set ℕ} (s : B ⊆ A) : Monotone (fun n => cnt A n-cnt B n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [cnt_step,cnt_step B]
  by_cases p : i+1∈B
  · rw [if_pos p,if_pos (s p)]
    omega
  · rw [if_neg p]
    split <;> omega

def held (A : Set ℕ) (t : ℕ → ℕ) (m : ℕ) := cnt A m - t m
theorem has_min (A : Set ℕ) (t : ℕ → ℕ) (n : ℕ) :
    ∃ b, ∃ m, n≤m ∧ held A t m=b := ⟨_,n,le_rfl,rfl⟩
def drop (A : Set ℕ) (t : ℕ → ℕ) (n : ℕ) := Nat.find (has_min A t n)
theorem attains (A : Set ℕ) (t : ℕ → ℕ) (n : ℕ) :
    ∃ m, n≤m ∧ held A t m=drop A t n := Nat.find_spec (has_min A t n)
theorem low (A : Set ℕ) (t : ℕ → ℕ) {n m : ℕ} (q : n ≤ m) :
    drop A t n ≤ held A t m := Nat.find_min' (has_min A t n) ⟨m,q,rfl⟩
theorem increasing (A : Set ℕ) (t : ℕ → ℕ) : Monotone (drop A t) := by
  intro n m hm
  obtain ⟨u,p,e⟩ := attains A t m
  exact (low A t (hm.trans p)).trans_eq e

theorem jump (A : Set ℕ) {t : ℕ → ℕ} (ht : Monotone t) (n : ℕ) :
    drop A t (n+1) ≤ drop A t n + if n+1∈A then 1 else 0 := by
  obtain ⟨m,h,e⟩ := attains A t n
  by_cases u : n+1≤m
  · exact (low A t u).trans (e.le.trans (Nat.le_add_right _ _))
  · have w : m=n := by omega
    subst m
    have b := low A t (le_rfl : n+1≤n+1)
    have r : t n ≤ t (n+1) := ht (Nat.le_succ n)
    unfold held at b e
    rw [cnt_step] at b
    by_cases p : n+1∈A
    · rw [if_pos p] at b ⊢
      omega
    · rw [if_neg p] at b ⊢
      omega

def select (A : Set ℕ) (t : ℕ → ℕ) :=
  {k | k∈A ∧ drop A t (k-1)=drop A t k}

theorem subset (A : Set ℕ) (t : ℕ → ℕ) : select A t ⊆ A := fun _ h => h.1

theorem budget (A : Set ℕ) {t : ℕ → ℕ} (ht : Monotone t) (n : ℕ) :
    cnt (select A t) n + drop A t n = cnt A n := by
  induction n with
  | zero =>
    have u := low A t (le_rfl : 0≤0)
    unfold held at u
    rw [cnt_zero] at u
    rw [cnt_zero,cnt_zero]
    omega
  | succ n h =>
    rw [cnt_step,cnt_step A]
    have d : drop A t n ≤ drop A t (n+1) := increasing A t (Nat.le_succ n)
    have r := jump A ht n
    have e : n+1∈select A t ↔ n+1∈A ∧ drop A t n=drop A t (n+1) := by
      simp only [select,mem_setOf_eq,Nat.add_sub_cancel]
    rw [e]
    by_cases p : n+1∈A
    · rw [if_pos p] at r
      rw [if_pos p, and_iff_right p]
      split <;> omega
    · rw [if_neg p] at r
      rw [if_neg p,if_neg (fun l => p l.1)]
      omega

theorem quota (A : Set ℕ) {t : ℕ → ℕ} (ht : Monotone t) (n : ℕ) :
    min (cnt A n) (t n) ≤ cnt (select A t) n := by
  have e := budget A ht n
  have b := low A t (le_rfl : n≤n)
  unfold held at b
  omega

theorem touches (A : Set ℕ) {t : ℕ → ℕ} (ht : Monotone t) (n : ℕ) :
    ∃ m≥n, cnt (select A t) m = min (cnt A m) (t m) := by
  obtain ⟨m,q,e⟩ := attains A t n
  refine ⟨m,q,?_⟩
  have g := increasing A t q
  have l := low A t (le_rfl : m≤m)
  have v := budget A ht m
  unfold held at l e
  omega

theorem least {A B : Set ℕ} {t : ℕ → ℕ} (ht : Monotone t) (s : B ⊆ A)
    (u : ∀ n, min (cnt A n) (t n) ≤ cnt B n) (n : ℕ) :
    cnt (select A t) n ≤ cnt B n := by
  obtain ⟨m,q,e⟩ := attains A t n
  have g : cnt A n - cnt B n ≤ cnt A m - cnt B m := diff_mono s q
  have h := u m
  have v := budget A ht n
  unfold held at e
  omega

#print axioms cnt_step
#print axioms cnt_mono
#print axioms diff_mono
#print axioms increasing
#print axioms jump
#print axioms subset
#print axioms budget
#print axioms quota
#print axioms touches
#print axioms least
end
end TP01.Thin
