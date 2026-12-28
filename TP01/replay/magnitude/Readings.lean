/- One common, fully specified power table is compatible with a
divergent ratio, and with each finite real liminf 3,4,5,... . -/
import SameTable
import Peaks
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def oneRow (i t : ℕ) := row t=i

theorem recurring (i : ℕ) : recurs (force (oneRow i)) i := by
  apply frequently_atTop.mpr
  intro N
  have v : N ≤ Nat.pair i N := by simpa only [Nat.unpair_pair] using Nat.unpair_right_le (Nat.pair i N)
  exact ⟨_,v,.inr (row_pair i N),row_pair i N⟩

theorem other_rows (i : ℕ) : ∀ j < i, ¬recurs (force (oneRow i)) j := by
  intro j t h
  obtain ⟨n,⟨a,u⟩,z⟩ := (h.and_eventually (eventually_gt_atTop (Nat.pair j 0))).exists
  rcases a with e|e
  · have m := index_eq n
    rw [u,e] at m
    exact z.ne m
  · exact t.ne (u.symm.trans e)

variable {U : Set ℕ}

theorem silent_escape (p : Strip U row) (l : Plan U row) :
    Tendsto (rel (p.out (force (fun _ => False))) root) atTop atTop := by
  rw [p.escape_iff,←l.exact_events,force_inert,l.exact_events]
  exact fun _ => Eventually.of_forall fun _ h => h.elim

theorem one_table (a : P U) (v : allExponents U) :
    ∃ A : Domain U, Tendsto (rel A.1 root) atTop atTop ∧ value A.1=0 ∧
      (∀ c, largeFor c A.1 ↔ 1/2≤c) ∧
      ∀ i : ℕ, ∃ B : Domain U, table B.1=table A.1 ∧ value B.1=(i:ℝ)+3 := by
  let p := arrange v row
  have z := silent_escape p (build v row)
  refine ⟨⟨_,p.sub _,p.admissible _ a⟩,z,unbounded_zero z,p.same_profile _ (force_often _),?_⟩
  intro i
  exact ⟨⟨_,p.sub _,p.admissible _ a⟩,p.equal_tables (oneRow i) _,
         p.first_value _ (recurring i) (other_rows i)⟩

#print axioms recurring
#print axioms other_rows
#print axioms silent_escape
#print axioms one_table
end
end TP01.Size
