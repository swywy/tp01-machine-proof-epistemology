/- A binary limit means pointwise eventual agreement, with no bound
on the last mind change. A finite test can examine an input-dependent
finite prefix. No effectiveness condition is used for lower bounds. -/
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.AtTopBot.Basic
set_option autoImplicit false
open Filter
namespace TP01.Test
noncomputable section
universe u v
abbrev Pred (X : Type u) := X → Prop
abbrev Method (X : Type u) := Pred X → Prop

def Height {X : Type u} (base : Method X) : ℕ → Pred X → Prop
  | 0, p => base p
  | n+1,p => ∃ f : ℕ → Pred X, (∀ j, Height base n (f j)) ∧
      ∀ x, ∀ᶠ m in atTop, f m x ↔ p x

theorem lift_height {X : Type u} {b : Method X} {p : Pred X} {n : ℕ}
    (h : Height b n p) : Height b (n+1) p := by
  rw [Height]
  exact ⟨fun _ => p,fun _ => h,fun _ => Eventually.of_forall fun _ => Iff.rfl⟩

theorem compose {X : Type u} {Y : Type v} (a : Method X) (b : Method Y)
    (f : X → Y) (h : ∀ p, b p → a (p ∘ f)) (n : ℕ) (p : Pred Y) :
    Height b n p → Height a n (p ∘ f) := by
  induction n generalizing p with
  | zero => exact h p
  | succ n ih =>
    rw [Height, Height]
    rintro ⟨g,l,t⟩
    exact ⟨fun j => g j ∘ f, fun j => ih _ (l j),fun x => t (f x)⟩

theorem eventually_true {p : ℕ → Prop} {q : Prop}
    (h : ∀ᶠ i in atTop, p i ↔ q) :
    q ↔ ∃ i, ∀ j, p (i+j) := by
  obtain ⟨m,t⟩ := eventually_atTop.mp h
  constructor
  · exact fun g => ⟨m,fun j => (t _ (Nat.le_add_right m j)).mpr g⟩
  · rintro ⟨i,u⟩
    exact (t (i+m) (Nat.le_add_left _ _)).mp (u m)

theorem often_true {p : ℕ → Prop} {q : Prop}
    (h : ∀ᶠ i in atTop, p i ↔ q) :
    q ↔ ∀ i, ∃ j, p (i+j) := by
  obtain ⟨m,t⟩ := eventually_atTop.mp h
  constructor
  · exact fun g i => ⟨m,(t (i+m) (Nat.le_add_left _ _)).mpr g⟩
  · intro a
    obtain ⟨k,u⟩ := a m
    exact (t _ (Nat.le_add_right m k)).mp u

abbrev Data := ℕ → ℕ
def same (n : ℕ) (x y : Data) := ∀ i<n, x i=y i
def seen (p : Pred Data) := ∀ x, ∃ n, ∀ y, same n x y → (p x ↔ p y)

theorem same.shrink {n m} {x y} (h : same n x y) (r : m ≤ n) : same m x y :=
  fun _ t => h _ (t.trans_le r)

theorem seen_neg {p} (h : seen p) : seen (fun x => ¬ p x) := by
  intro x
  obtain ⟨n,u⟩ := h x
  exact ⟨n,fun y t => not_congr (u y t)⟩

theorem uniform_finite {Q : ℕ → Pred Data} (h : ∀ i, seen (Q i)) (x : Data) (n : ℕ) :
    ∃ m, ∀ y, same m x y → ∀ i<n, Q i x ↔ Q i y := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ t => (Nat.not_lt_zero _ t).elim⟩
  | succ n ih =>
    obtain ⟨m,r⟩ := ih
    obtain ⟨k,l⟩ := h n x
    refine ⟨max m k,fun y u i t => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with b|rfl
    · exact r y (u.shrink (le_max_left _ _)) i b
    · exact l y (u.shrink (le_max_right _ _))

theorem seen_all {Q : ℕ → Pred Data} (h : ∀ i, seen (Q i)) (n : ℕ) :
    seen (fun x => ∀ i<n, Q i x) := by
  intro x
  obtain ⟨m,g⟩ := uniform_finite h x n
  exact ⟨m,fun y u => ⟨fun v i w => (g y u i w).mp (v i w),
    fun v i w => (g y u i w).mpr (v i w)⟩⟩

#print axioms lift_height
#print axioms compose
#print axioms eventually_true
#print axioms often_true
#print axioms same.shrink
#print axioms seen_neg
#print axioms uniform_finite
#print axioms seen_all
end
end TP01.Test
