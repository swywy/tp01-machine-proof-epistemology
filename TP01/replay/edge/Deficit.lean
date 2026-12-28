/- Count deficits are envelopes of pulses around chosen contact times.
The bound on increments is local and does not require disjoint pulses. -/
import Dichotomy
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

abbrev Stream := ℕ → Prop
structure Grid (A C : Set ℕ) (D K : ℕ) where
  sub : C ⊆ A
  J : ℕ → ℕ
  late : ∀ i, K+i < J i
  start : ∀ i, cnt C (K+i)+D ≤ cnt C (J i)
  slack : Tendsto (fun n => cnt A n-cnt C n) atTop atTop

namespace Grid
variable {A C : Set ℕ} {D K : ℕ} (w : Grid A C D K)
def aux (j n : ℕ) : ℕ :=
  D - ((cnt C j - cnt C n) + ((cnt A n-cnt C n)-(cnt A j-cnt C j)))
def pulse (b : Stream) (n i : ℕ) :=
  if b i then aux (A:=A) (C:=C) (D:=D) (w.J i) n else 0
def loss (b : Stream) (n : ℕ) := sSup (Set.range (w.pulse b n))

theorem bounds (b : Stream) (n : ℕ) :
    (∀ i,w.pulse b n i ≤ w.loss b n) ∧ w.loss b n ≤ D ∧
      ∃ i, w.pulse b n i=w.loss b n := by
  have h : ∀ u∈Set.range (w.pulse b n), u≤D := by
    rintro _ ⟨i,rfl⟩
    unfold pulse aux
    split <;> omega
  exact ⟨fun i => le_csSup ⟨D,h⟩ ⟨i,rfl⟩,
    csSup_le (Set.range_nonempty _) h,Nat.sSup_mem (Set.range_nonempty _) ⟨D,h⟩⟩

theorem early (b : Stream) {n i : ℕ} (h : n≤K+i) : w.pulse b n i=0 := by
  have a := prefix_mono C h
  have t := w.start i
  unfold pulse aux
  split <;> omega

theorem initial (b : Stream) {n : ℕ} (h : n≤K) : w.loss b n=0 := by
  obtain ⟨i,t⟩ := (w.bounds b n).2.2
  exact t.symm.trans (w.early b (by omega))

theorem active (b : Stream) {i : ℕ} (u : b i) : w.loss b (w.J i)=D := by
  obtain ⟨h,t,_⟩ := w.bounds b (w.J i)
  refine le_antisymm t ?_
  simpa [pulse,aux,u] using h i

theorem local_loss {b d : Stream} {n : ℕ} (q : ∀ i<n,b i ↔ d i) :
    w.loss b n=w.loss d n := by
  have z : w.pulse b n=w.pulse d n := by
    funext i
    by_cases h : i<n
    · simp only [pulse,q i h]
    · rw [w.early b (by omega),w.early d (by omega)]
  exact congrArg (fun f => sSup (Set.range f)) z

theorem settles (b : Stream) (u : ∀ᶠ i in atTop, ¬b i) :
    ∀ᶠ n in atTop, w.loss b n=0 := by
  obtain ⟨L,t⟩ := eventually_atTop.mp u
  have z : ∀ᶠ n in atTop, ∀ i ∈ Set.Iio L, w.pulse b n i=0 := by
    rw [Filter.eventually_all_finite (Set.finite_Iio L)]
    intro i _
    filter_upwards [w.slack.eventually_ge_atTop (D+(cnt A (w.J i)-cnt C (w.J i)))] with n f
    unfold pulse aux
    split <;> omega
  filter_upwards [z] with n h
  obtain ⟨i,v⟩ := (w.bounds b n).2.2
  rw [←v]
  rcases lt_or_ge i L with a|a
  · exact h i a
  · simp [pulse,t i a]

#print axioms bounds
#print axioms early
#print axioms initial
#print axioms active
#print axioms local_loss
#print axioms settles
end Grid

end
end TP01.Size.Edge
