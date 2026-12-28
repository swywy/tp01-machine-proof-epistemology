/- Even queries at *additional* unobserved rates have answers fixed
by finite input data, one query at a time. -/
import Impact
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling.Supply.Calendar
open Thin Range Inquiry Size TP01.Test
noncomputable section
variable {U : Set ℕ} {m : ℕ} {S : Set ℝ} {p : Supply U m}
variable (r : p.Calendar S)
variable (b : Data → ℕ → Prop) (v : ∀ i, seen (fun x => b x i))

include v in
theorem member_seen (k : ℕ) : seen (fun x => k∈r.out (b x)) := by
  intro x
  obtain ⟨M,u⟩ := uniform_finite v x (p.bound k)
  exact ⟨M,fun y e => r.local_bit _ _ (u _ e)⟩

include v in
theorem tail_seen (c : ℝ) (N : ℕ) : seen (fun x => tail (r.out (b x)) c N) := by
  intro x
  by_cases e : 1/2<c
  · obtain ⟨j,g⟩ := cofinal (sub_pos.mpr e)
    obtain ⟨M,u⟩ := uniform_finite (r.member_seen b v) x (r.x j)
    refine ⟨M,fun y f => ?_⟩
    refine forall_congr' fun n => forall_congr' fun _ => ?_
    rcases lt_or_ge n (r.x j) with z|z
    · unfold meets
      rw [cnt_agrees (fun k h => u y f k (lt_of_le_of_lt h z))]
    · exact iff_of_true (r.safe _ g.le n z) (r.safe _ g.le n z)
  · have i : ∀ y, ¬tail (r.out (b y)) c N := fun y w =>
      e ((r.profile (b y) c).mp (eventually_atTop.mpr ⟨_,w⟩))
    exact ⟨0,fun y _ => iff_of_false (i _) (i y)⟩

include v in
theorem probes (q : Probe) : seen (fun x => Probe.ask (r.out (b x)) q) := by
  cases q with
  | mem n => exact r.member_seen b v n
  | after c N => exact r.tail_seen b v c N
  | eventually c =>
    exact fun _ => ⟨0,fun _ _ => (r.profile _ c).trans (r.profile _ c).symm⟩

#print axioms member_seen
#print axioms tail_seen
#print axioms probes
end
end TP01.Sampling.Supply.Calendar
