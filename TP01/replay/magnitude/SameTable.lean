/- All rows pulse once by default, an unbounded family of isolated
pulses. The ENTIRE table of power and tail answers is now constant,
not just each set's eventual power profile. -/
import Mass
import Access
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def force (x : ℕ → Prop) (t : ℕ) := col t=0 ∨ x t

theorem force_often (x : ℕ → Prop) : ∃ᶠ t in atTop, force x t := by
  apply frequently_atTop.mpr
  intro N
  have v : N≤Nat.pair N 0 := by simpa only [Nat.unpair_pair] using Nat.unpair_left_le (Nat.pair N 0)
  exact ⟨_,v,.inl (col_pair _ _)⟩

theorem force_inert {U : Set ℕ} (q : Plan U row) (x : ℕ → Prop) :
    allExponents (q.out (force x)) ↔ allExponents (q.out x) := by
  rw [q.rows,q.rows]
  apply forall_congr'
  intro i
  constructor
  · intro h
    exact h.mono fun _ t v => t (.inr v)
  · intro h
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with j b v
    rintro (w|w)
    · rw [col_pair] at w
      omega
    · exact b w

theorem force_seen (s : Data → ℕ → Prop) (g : ∀ t, seen (fun x => s x t)) (t : ℕ) :
    seen (fun x => force (s x) t) := by
  intro x
  obtain ⟨n,y⟩ := g t x
  exact ⟨n,fun w u => or_congr Iff.rfl (y w u)⟩

namespace Strip
variable {U : Set ℕ} (p : Strip U row)

theorem initial_same (x : ℕ → Prop) {n : ℕ} (l : n ≤ p.start 0) :
    cnt (p.out x) n = cnt U n := by
  apply cnt_agrees
  intro k b
  refine ⟨fun z => z.1, fun h => ⟨h,fun t w _ _ => ?_⟩⟩
  exact (w.not_ge ((b.trans l).trans (p.starts.monotone (Nat.zero_le _)))).elim

theorem change_tail (x y : ℕ → Prop) {c : ℝ} {N : ℕ}
    (h : tail (p.out (force x)) c N) : tail (p.out (force y)) c N := by
  have b : largeFor c (p.out (force x)) := eventually_atTop.mpr ⟨N,h⟩
  have v := (p.same_profile _ (force_often x) c).mp b
  intro n r
  rcases le_total (p.start 0) n with e|e
  · exact p.half_tail _ v n e
  · have eq := (p.initial_same (force x) e).trans (p.initial_same (force y) e).symm
    exact (h _ r).trans_eq (congrArg Nat.cast eq)

theorem equal_tables (x y : ℕ → Prop) :
    table (p.out (force x))=table (p.out (force y)) := by
  apply Prod.ext
  · exact funext fun c => propext ((p.same_profile _ (force_often x) c).trans
        (p.same_profile _ (force_often y) c).symm)
  · exact funext fun _ => funext fun _ => propext ⟨p.change_tail x y,p.change_tail y x⟩

theorem observe (s : Data → ℕ → Prop) (h : ∀ t, seen (fun x => s x t)) (n : ℕ) :
    seen (fun x => n ∈ p.out (force (s x))) := by
  intro x
  obtain ⟨m,u⟩ := uniform_finite (Q:=fun t x => force (s x) t) (force_seen s h) x n
  exact ⟨m,fun y z => p.local_bit _ (u y z)⟩

theorem two_readings (q : Plan U row) (x : ℕ → Prop) :
    finitePos (p.out (force x)) root ↔ ¬allExponents (q.out x) := by
  rw [p.polarity _ q,force_inert]

end Strip
#print axioms force_often
#print axioms force_inert
#print axioms force_seen
#print axioms Strip.initial_same
#print axioms Strip.change_tail
#print axioms Strip.equal_tables
#print axioms Strip.observe
#print axioms Strip.two_readings
end
end TP01.Size
