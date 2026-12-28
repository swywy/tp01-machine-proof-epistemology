/- On a critical table the infinite real-indexed record has a finite
description. Exact queries for nonnegative rational rates are primitive
recursive. The claim does not purport to decide equality of arbitrary
computably presented real numbers. -/
import RateCode
import FiniteSearch
set_option autoImplicit false
open Filter Set
namespace TP01.Effective
open Thin Range Inquiry Size Primrec
noncomputable section
variable {A : Set ℕ}

theorem finite_tail (c : critical A) :
    ∃ R : ℕ, ∀ x : ℝ, ∀ N : ℕ, tail A x N ↔
      1/2≤x ∧ ∀ k<R, k<N ∨ meets A x k := by
  obtain ⟨m,g⟩ := eventually_atTop.mp ((c _).mpr (le_refl (1/2:ℝ)))
  refine ⟨m+1,fun x N => ⟨fun t => ⟨(c x).mp (eventually_atTop.mpr ⟨N,t⟩),?_⟩,?_⟩⟩
  · exact fun k _ => or_iff_not_imp_left.mpr fun v => t k (le_of_not_gt v)
  · rintro ⟨u,v⟩ k w
    by_cases b : k<m+1
    · exact (v k b).resolve_left w.not_gt
    · exact (weaker u (by omega : 1 ≤ k)).trans (g _ (by omega))

def short (T : Tables) :=
  ∃ R : ℕ, ∃ L : Fin R → ℕ, (∀ x, T.1 x ↔ 1/2 ≤ x) ∧
    ∀ x N, T.2 x N ↔ 1/2 ≤ x ∧ ∀ j : Fin R, N ≤ j.val → weight x j.val ≤ (L j:ℝ)

theorem description (g : critical A) : short (table A) := by
  obtain ⟨R,r⟩ := finite_tail g
  refine ⟨R,fun i => cnt A i.val, g,fun x N => (r x N).trans ?_⟩
  exact and_congr_right fun _ =>
    ⟨fun y j u => (y _ j.isLt).resolve_left u.not_gt,
     fun y j v => or_iff_not_imp_left.mpr fun b => y ⟨j,v⟩ (le_of_not_gt b)⟩

def simple (T : Tables) :=
  (PrimrecPred fun i => T.1 (rate i)) ∧
  (PrimrecPred fun q : RatIndex × ℕ => T.2 (rate q.1) q.2)

theorem simple_table (g : critical A) (p : PrimrecPred fun k => k∈A) : simple (table A) := by
  refine ⟨cut_pr.of_eq (fun i => (g _).symm),?_⟩
  obtain ⟨R,r⟩ := finite_tail g
  have b : PrimrecRel fun (k : ℕ) (q : RatIndex × ℕ) =>
      k<q.2 ∨ pass q.1 k (cnt A k) :=
    (nat_lt.comp fst (snd.comp snd)).or
      (pass_pr.comp ((fst.comp snd).pair (fst.pair ((count_pr p).comp fst))))
  have t : PrimrecPred fun q : RatIndex × ℕ => ∀ k<R, k<q.2 ∨ pass q.1 k (cnt A k) :=
    ((PrimrecRel.forall_mem_list b).comp (const (List.range R)) Primrec.id).of_eq
      fun _ => by simp only [List.mem_range,id_eq]
  refine ((cut_pr.comp fst).and t).of_eq fun q => ?_
  change _ ↔ tail A (rate q.1) q.2
  simp only [r,pass_correct]

#print axioms finite_tail
#print axioms description
#print axioms simple_table
end
end TP01.Effective
