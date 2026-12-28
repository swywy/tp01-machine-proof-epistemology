/- A two-quantifier decision problem for which not even an r.e.
sequence of positive guesses stabilizes correctly on every input.
The diagonalization is on the program for the whole guess relation. -/
import BudgetTwo
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

open Nat.Partrec
abbrev I := Code
def reaches (e : I) (t k : ℕ) :=
  (Code.evaln k e (Encodable.encode (e,t))).isSome=true

def negative (e : I) (m k : ℕ) :=
  ∀ t<k, t<m ∨ ¬reaches e t k

def opposite (e : I) := ∃ m, ∀ k,negative e m k

theorem reaches_pr :
    PrimrecPred fun p : I × ℕ × ℕ => reaches p.1 p.2.1 p.2.2 := by
  have k : Primrec fun p : I × ℕ × ℕ =>
      (Code.evaln p.2.2 p.1 (Encodable.encode (p.1,p.2.1))).isSome :=
    option_isSome.comp (Code.primrec_evaln.comp
      (((snd.comp snd).pair fst).pair (Primrec.encode.comp (fst.pair (fst.comp snd)))))
  exact Primrec.eq.comp k (const true)

theorem negative_pr :
    PrimrecPred fun p : I × ℕ × ℕ => negative p.1 p.2.1 p.2.2 :=
  bounded_all (X:=I × ℕ × ℕ) (r:=fun p t => t<p.2.1 ∨ ¬reaches p.1 t p.2.2)
    ((nat_lt.comp snd (fst.comp (snd.comp fst))).or
      ((reaches_pr.comp ((fst.comp fst).pair (snd.pair (snd.comp (snd.comp fst))))).not))
    (snd.comp snd)

def halts (e : I) (t : ℕ) := (e.eval (Encodable.encode (e,t))).Dom

theorem eventually_absent (e : I) :
    opposite e ↔ ∀ᶠ t in atTop, ¬halts e t := by
  constructor
  · rintro ⟨m,q⟩
    filter_upwards [eventually_ge_atTop m] with t z
    intro h
    obtain ⟨b,r⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k,u⟩ := Code.evaln_complete.mp r
    have y : reaches e t (k+t+1) :=
      Option.isSome_iff_exists.mpr ⟨b,Code.evaln_mono (by omega : k ≤ k+t+1) u⟩
    exact ((q _ t (by omega : t<k+t+1)).resolve_left z.not_gt) y
  · intro h
    obtain ⟨m,u⟩ := eventually_atTop.mp h
    refine ⟨m,fun k t _ => or_iff_not_imp_left.mpr fun g r => ?_⟩
    obtain ⟨b,w⟩ := Option.isSome_iff_exists.mp r
    exact u _ (le_of_not_gt g) (Part.dom_iff_mem.mpr ⟨_,Code.evaln_sound w⟩)

theorem index {P : I × ℕ → Prop} (h : REPred P) :
    ∃ e, ∀ t, halts e t ↔ P (e,t) := by
  unfold REPred Partrec at h
  obtain ⟨e,q⟩ := Code.exists_code.mp h
  refine ⟨e,fun t => ?_⟩
  rw [halts,q]
  simp [Part.assert,Part.bind,Part.some]

def converges (P : I × ℕ → Prop) (f : I → Prop) :=
  ∀ e, ∀ᶠ t in atTop, P (e,t) ↔ f e

theorem no_approx {P : I × ℕ → Prop} (h : REPred P) : ¬converges P opposite := by
  intro u
  obtain ⟨e,w⟩ := index h
  have a : ∀ᶠ t in atTop, halts e t ↔ opposite e :=
    (u e).mono fun t l => (w t).trans l
  by_cases q : opposite e
  · obtain ⟨_,b,c⟩ := (a.and ((eventually_absent e).mp q)).exists
    exact c (b.mpr q)
  · exact q ((eventually_absent e).mpr (a.mono fun _ r => mt r.mp q))

#print axioms reaches_pr
#print axioms negative_pr
#print axioms eventually_absent
#print axioms index
#print axioms no_approx

end
end TP01.Size.EndCode
