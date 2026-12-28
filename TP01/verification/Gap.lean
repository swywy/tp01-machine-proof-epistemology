/-
TP-01 · The distinction between a theorem's headline and a usable lemma.
This file uses only Std. It gives a separate, elementary construction for
the parameters 3 and 4. The idea of proportional gaps and comparison of powers
also occurs in the earlier 125.lean, commit 300bf771bd. The constants and
encoding below are chosen here. The result concerns positive *natural* density,
not the separate result about positive *lower* density.
-/
import Std
set_option autoImplicit false

namespace TP01.Gap

/-- A finite sum of distinct powers of b, each exponent at least s.
The recursion forces strictly increasing exponents. -/
inductive Powers (b : Nat) : Nat → Nat → Prop where
  | nil (s : Nat) : Powers b s 0
  | put {i s x : Nat} : s ≤ i → Powers b (i+1) x → Powers b s (b^i+x)

def sums (s n : Nat) : Prop :=
  ∃ x y, Powers 3 s x ∧ Powers 4 s y ∧ x + y = n

theorem powers_weaken {b s t x : Nat} (h : Powers b s x) (ht : t ≤ s) :
    Powers b t x := by
  cases h with
  | nil => exact .nil _
  | put hi hw => exact .put (Nat.le_trans ht hi) hw

theorem included (s n : Nat) (h : sums s n) : sums 0 n := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  exact ⟨x,y,powers_weaken hx (Nat.zero_le _),powers_weaken hy (Nat.zero_le _),he⟩

/-- Exact finite geometric bound, without division. -/
theorem geom {b s x : Nat} (hb : 1 < b) (hx : Powers b s x) :
    ∀ k, s ≤ k → x < b^k → (b-1)*x + b^s ≤ b^k := by
  induction hx with
  | nil s =>
    intro k hsk _
    simpa using Nat.pow_le_pow_right (n:=b) (by omega) hsk
  | @put i s x hsi _ ih =>
    intro k _ h
    have hik : i+1 ≤ k := by
      apply Nat.le_of_not_lt
      intro hn
      have hki : k ≤ i := by omega
      have := Nat.pow_le_pow_right (n:=b) (by omega) hki
      omega
    have hx := ih k hik (by omega)
    have hs := Nat.pow_le_pow_right (n:=b) (by omega) hsi
    have he : (b-1)*b^i+b^i=b^(i+1) := by
      rw [← Nat.succ_mul, (show (b-1).succ = b by omega),
          Nat.pow_succ,Nat.mul_comm]
    rw [Nat.mul_add]
    omega

/-- A small-integer recurrence. When u ≤ v, multiply by (81,64),
    otherwise by (3,4). Both updates preserve 3v ≤ 4u and 15u ≤ 19v. -/
theorem near (N : Nat) :
    ∃ k m : Nat, N < 3^k ∧ N < 4^m ∧ 3*4^m ≤ 4*3^k ∧ 15*3^k ≤ 19*4^m := by
  induction N with
  | zero => exact ⟨0,0,by decide⟩
  | succ n ih =>
    obtain ⟨k,m,hk,hm,hl,hu⟩ := ih
    by_cases h : 3^k ≤ 4^m
    · refine ⟨k+4,m+3,?_⟩
      rw [Nat.pow_add,Nat.pow_add 4]
      change n+1 < 3^k * 81 ∧ n+1 < 4^m * 64 ∧
        3*(4^m * 64) ≤ 4*(3^k * 81) ∧ 15*(3^k * 81) ≤ 19*(4^m * 64)
      omega
    · refine ⟨k+1,m+1,?_⟩
      rw [Nat.pow_succ, Nat.pow_succ 4]
      omega

def HasGaps (X : Nat → Prop) : Prop :=
  ∀ N, ∃ a b : Nat, N < a ∧ a < b ∧ 30*a ≤ 29*b ∧
    ∀ x, a < x → x < b → ¬ X x

theorem gaps_zero : HasGaps (sums 0) := by
  intro N
  obtain ⟨k,m,hk,hm,hl,hu⟩ := near (2*N+3)
  let b := min (3^k) (4^m)
  have hb : 2*N+3 < b := by unfold b; omega
  refine ⟨29*b/30,b,by omega,by omega,by omega,?_⟩
  rintro n hn hn' ⟨x,y,hx,hy,hxy⟩
  have hb3 : b ≤ 3^k := Nat.min_le_left _ _
  have hb4 : b ≤ 4^m := Nat.min_le_right _ _
  have h3 : 2*x+1 ≤ 3^k := geom (by decide) hx k (Nat.zero_le _) (by omega)
  have h4 : 3*y+1 ≤ 4^m := geom (by decide) hy m (Nat.zero_le _) (by omega)
  have hlim : 30 * (x+y) ≤ 29*b := by unfold b; omega
  omega

theorem gaps_subset {X Y : Nat → Prop} (h : HasGaps X)
    (sub : ∀ n, Y n → X n) : HasGaps Y := by
  intro N
  obtain ⟨a,b,hN,hab,hr,hg⟩ := h N
  exact ⟨a,b,hN,hab,hr,fun n hi hj hy => hg n hi hj (sub n hy)⟩

theorem all_gaps (s : Nat) : HasGaps (sums s) :=
  gaps_subset gaps_zero (included s)

open Classical in
noncomputable def count (X : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n + 1 => count X n + if X n then 1 else 0

theorem count_eq {X : Nat → Prop} {a b : Nat} (h : a < b)
    (hg : ∀ n, a < n → n < b → ¬ X n) : count X b = count X (a+1) := by
  have hab : a+1 ≤ b := h
  clear h
  induction hab with
  | refl => rfl
  | @step m hm ih =>
    have hh := hg m hm (Nat.lt_succ_self _)
    rw [count, if_neg hh, Nat.add_zero]
    exact ih (fun n ha hn => hg n ha (Nat.lt_succ_of_lt hn))

/-- A necessary rational-band condition for convergence to a positive real.
    The argument outside this Std file connecting ordinary positive limits
    to this condition is given explicitly in the accompanying text. -/
def TightBand (X : Nat → Prop) : Prop :=
  ∃ l h d N : Nat, d > 0 ∧ 29*h < 30*l ∧
    ∀ n, N ≤ n → l*n ≤ d*count X n ∧ d*count X n ≤ h*n

private theorem ratio_impossible {l h a b : Nat}
    (hp : 29*h < 30*l) (hl : 30*h < b) (hr : 30*a ≤ 29*b)
    (hbound : l*b ≤ h*(a+1)) : False := by
  have h1 := Nat.mul_le_mul_right b (show 29*h+1 ≤ 30*l from hp)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc] at h1
  have h2 := Nat.mul_le_mul_left 30 hbound
  rw [Nat.mul_succ h a, Nat.mul_add, Nat.mul_left_comm 30 h a] at h2
  have h3 := Nat.mul_le_mul_left h hr
  rw [Nat.mul_left_comm h 29 b] at h3
  omega

theorem band_impossible {X : Nat → Prop} (g : HasGaps X) : ¬ TightBand X := by
  rintro ⟨l,h,d,N,_,hp,ht⟩
  obtain ⟨a,b,hN,hab,hr,hg⟩ := g (N+30*h)
  have hl := (ht b (by omega)).1
  have hu := (ht (a+1) (by omega)).2
  rw [count_eq hab hg] at hl
  exact ratio_impossible hp (by omega) hr (Nat.le_trans hl hu)

theorem no_band_for_any_start (s : Nat) : ¬ TightBand (sums s) :=
  band_impossible (all_gaps s)

#print axioms geom
#print axioms near
#print axioms gaps_zero
#print axioms gaps_subset
#print axioms all_gaps
#print axioms count_eq
#print axioms band_impossible
#print axioms no_band_for_any_start
end TP01.Gap
