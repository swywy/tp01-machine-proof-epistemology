/- A tag for which every real query admits a fixed finite support.
The support may depend on the query, but need not depend on the input. -/
import Sequence
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {Z : Type}
variable {A : Cell U T F n} {s : ℕ → ℕ}

def fixed_supports (G : Cell U T F n → Z) :=
  ∀ p, ∃ m, ∀ B C, G B=G C → frontEq m B C → (target p B ↔ target p C)

theorem fixed_each {G : Cell U T F n → Z} (h : fixed_supports G) : each G := by
  intro p B
  obtain ⟨m,u⟩ := h p
  exact ⟨m,u B⟩

namespace Fan
variable (w : Fan U T F n A s)
theorem separate_point (B : Cell U T F n) (t : B≠A) :
    ∃ m, ∀ C∈w.group, frontEq m B C → B=C := by
  obtain ⟨r,l⟩ := separate t
  have h : ∀ᶠ m in atTop, ∀ j<r, frontEq m B (w.point j) → B=w.point j := by
    apply many (H:=fun j m => frontEq m B (w.point j) → B=w.point j)
    intro j _
    by_cases q : B=w.point j
    · exact Eventually.of_forall fun _ _ => q
    obtain ⟨m,d⟩ := separate q
    exact (eventually_ge_atTop m).mono fun _ u e => (d (restrict_pre e u)).elim
  obtain ⟨m,u,v⟩ := (h.and (eventually_ge_atTop r)).exists
  refine ⟨m,fun C a b => ?_⟩
  rcases (show C=A ∨ C∈Set.range w.point from a) with rfl|⟨j,rfl⟩
  · exact (l (restrict_pre b v)).elim
  rcases lt_or_ge j r with f|f
  · exact u j f b
  · exact (l (chain_pre (restrict_pre b v)
        (reverse_pre (restrict_pre (w.pre j) (f.trans (Nat.le_add_right _ _)))))).elim

theorem isolate (p : ℝ) :
    ∃ m, ∀ B∈w.group, ¬target p B → ∀ C∈w.group, frontEq m B C → B=C := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (w.eventual p)
  have z : ∀ᶠ m in atTop, ∀ j<N,
      ∀ C∈w.group, frontEq m (w.point j) C → w.point j=C := by
    apply many (H:=fun j m => ∀ C∈w.group, frontEq m (w.point j) C → w.point j=C)
    intro j _
    obtain ⟨M,l⟩ := w.separate_point _ (w.differs j).symm
    exact (eventually_ge_atTop M).mono fun _ u C a b => l C a (restrict_pre b u)
  obtain ⟨m,w'⟩ := z.exists
  refine ⟨m,fun B g q => ?_⟩
  rcases (show B=A ∨ B∈Set.range w.point from g) with rfl|⟨j,rfl⟩
  · exact (q (w.esc.eventually_ge_atTop p)).elim
  · exact w' j (lt_of_not_ge fun e => q (t _ e))

theorem works : fixed_supports w.tag := by
  intro p
  obtain ⟨m,y⟩ := w.isolate p
  refine ⟨m,fun B C e u => ?_⟩
  unfold tag at e
  split at e <;> split at e
  next b c =>
    by_cases a : B=C
    · rw [a]
    exact iff_of_true (Classical.byContradiction fun l => a (y B b l C c u))
      (Classical.byContradiction fun l => a (y C c l B b (reverse_pre u)).symm)
  · contradiction
  · contradiction
  · exact sufficient (Option.some.inj e) p

theorem cannot_decode : ¬reads w.tag brief := by
  intro h
  obtain ⟨m,u⟩ := uniform_iff.mp h A
  have d := u (w.point m) (w.tag_center _) (restrict_pre (w.pre _) (Nat.le_add_right _ _))
  exact w.misses m ((d _).mp (w.esc.eventually_ge_atTop _))

#print axioms fixed_each
#print axioms separate_point
#print axioms isolate
#print axioms works
#print axioms cannot_decode
end Fan

end
end TP01.Size.Edge
