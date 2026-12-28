/- Exact answers to arbitrary weak eventual lower bounds. The real
number alone does not say whether the endpoint is in the lower cut. -/
import Contact
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {A B : Set ℕ} {p q : ℝ}

theorem above (a : answer A q) (h : p ≤ q) : answer A p :=
  Filter.Eventually.mono a fun _ t => h.trans t

theorem base (A : Set ℕ) : answer A 0 :=
  Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

theorem bounded_iff : BddAbove {p : ℝ | answer A p} ↔ ¬escapes A := by
  constructor
  · rintro ⟨p,r⟩ v
    exact (lt_add_one p).not_ge (r (show answer A (p+1) from v.eventually_ge_atTop _))
  · intro e
    by_contra b
    apply e
    refine tendsto_atTop.2 fun p => ?_
    by_contra u
    apply b
    exact ⟨p,fun q a => le_of_not_gt fun h => u (above a h.le)⟩

theorem at_most (e : ¬escapes A) (t : answer A p) : p ≤ value A := by
  rw [value,liminf_eq]
  exact le_csSup (bounded_iff.mpr e) t

theorem below (h : p < value A) : answer A p := by
  by_cases v : escapes A
  · exact v.eventually_ge_atTop p
  · by_contra q
    apply h.not_ge
    rw [value,liminf_eq]
    exact csSup_le (show {x : ℝ | answer A x}.Nonempty from ⟨0,base A⟩)
      fun x t => le_of_not_gt fun y => q (above t y.le)

theorem criterion (A : Set ℕ) (p : ℝ) :
    answer A p ↔ escapes A ∨ p < value A ∨ (p=value A ∧ answer A (value A)) := by
  constructor
  · intro a
    by_cases e : escapes A
    · exact .inl e
    rcases (at_most e a).lt_or_eq with u|u
    · exact .inr (.inl u)
    · exact .inr (.inr ⟨u,u ▸ a⟩)
  · rintro (e|v|⟨rfl,h⟩)
    · exact e.eventually_ge_atTop p
    · exact below v
    · exact h

theorem specify (u : ∀ x, answer A x → x ≤ p) (l : ∀ x, x < p → answer A x) :
    ¬escapes A ∧ value A=p := by
  have b : BddAbove {x : ℝ | answer A x} := ⟨p,fun x a => u x a⟩
  have t := bounded_iff.mp b
  refine ⟨t,le_antisymm ?_ ?_⟩
  · rw [value,liminf_eq]
    exact csSup_le (show {x : ℝ | answer A x}.Nonempty from ⟨0,base A⟩) u
  · apply le_of_not_gt
    intro a
    obtain ⟨x,h,k⟩ := exists_between a
    exact h.not_ge (at_most t (l x k))

def summary (A : Set ℕ) := (escapes A,value A,answer A (value A))

theorem sufficient (h : summary A=summary B) (p : ℝ) : answer A p ↔ answer B p := by
  simp only [summary,Prod.mk.injEq] at h
  rw [criterion,criterion B,h.1,h.2.2,h.2.1]

theorem necessary (h : ∀ p, answer A p ↔ answer B p) : summary A=summary B := by
  have q : {t : ℝ|answer A t}={t : ℝ|answer B t} := Set.ext h
  have b : ¬escapes A ↔ ¬escapes B := by rw [←bounded_iff,←bounded_iff,q]
  have v : value A=value B := by
    rw [value,value,liminf_eq,liminf_eq]
    exact congrArg sSup q
  simp only [summary,Prod.mk.injEq]
  exact ⟨propext (not_iff_not.mp b),v,propext (v ▸ h (value A))⟩

#print axioms above
#print axioms base
#print axioms bounded_iff
#print axioms at_most
#print axioms below
#print axioms criterion
#print axioms specify
#print axioms sufficient
#print axioms necessary

end
end TP01.Size.Edge
