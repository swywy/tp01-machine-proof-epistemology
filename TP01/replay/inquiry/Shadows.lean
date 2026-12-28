/- Each shadow activates a single row forever, but starts only after
a specified stage. All fixed probes eventually give the same answers
as at U, although no shadow is uniform. -/
import Channels
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range TP01.Test
noncomputable section
open scoped Classical
variable {U : Set ℕ}

def disturb (m t : ℕ) := row t=m ∧ m≤t

namespace Plan
variable (p : Plan U row)

theorem fails (m : ℕ) : ¬ allExponents (p.out (disturb m)) := by
  intro h
  have v := (p.rows _).mp h m
  obtain ⟨j,g,q⟩ := (v.and (eventually_ge_atTop m)).exists
  have y : j≤Nat.pair m j := by
    simpa only [Nat.unpair_pair] using Nat.unpair_right_le (Nat.pair m j)
  exact g ⟨row_pair _ _,q.trans y⟩

theorem indist {n m : ℕ} (u : n≤p.start m) :
    n ∈ p.out (disturb m) ↔ n ∈ U := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun t l _ z => ?_⟩⟩
  exact (l.not_ge (u.trans (p.starts.monotone z.2))).elim

theorem safe (m : ℕ) : tail (p.out (disturb m)) (d m) (p.start m) := by
  apply p.tail_of_safe _ (danti.antitone (Nat.le_succ m))
  intro t _ q
  exact (congrArg d q.1).le

theorem protected_one {c : ℝ} {m N : ℕ} (u : d m ≤ c) (h : tail U c N) :
    tail (p.out (disturb m)) c N := by
  intro n v
  rcases le_total (p.start m) n with l|l
  · have g : 1≤n := by have := (p.ok m).before; omega
    exact (weaker u g).trans (p.safe m n l)
  · have q : cnt (p.out (disturb m)) n = cnt U n :=
      cnt_agrees fun _ t => p.indist (t.trans l)
    exact (h n v).trans_eq (congrArg Nat.cast q.symm)

theorem tail_probe (a : P U) (c : ℝ) (N : ℕ) :
    ∀ᶠ m in atTop, tail U c N ↔ tail (p.out (disturb m)) c N := by
  have r (m : ℕ) (t : tail (p.out (disturb m)) c N) : tail U c N :=
    fun n v => (t n v).trans (Nat.cast_le.mpr (cnt_mono (p.sub _) n))
  by_cases h : tail U c N
  · have z : 0<c := by
      by_contra no
      have g : largeFor c U := eventually_atTop.mpr ⟨_,h⟩
      exact not_zero a (up (le_of_not_gt no) g)
    obtain ⟨k,v⟩ := cofinal z
    exact (eventually_ge_atTop k).mono fun m u =>
      ⟨fun t => p.protected_one ((danti.antitone u).trans v.le) t,r m⟩
  · exact Eventually.of_forall fun m => ⟨fun t => (h t).elim,r m⟩

theorem growth_probe (a : P U) (c : ℝ) :
    ∀ᶠ m in atTop, largeFor c U ↔ largeFor c (p.out (disturb m)) := by
  have r (m : ℕ) (t : largeFor c (p.out (disturb m))) : largeFor c U :=
    Filter.Eventually.mono t fun n v => v.trans (Nat.cast_le.mpr (cnt_mono (p.sub _) n))
  by_cases h : largeFor c U
  · obtain ⟨N,y⟩ := eventually_atTop.mp h
    exact (p.tail_probe a c N).mono fun m u =>
      ⟨fun _ => eventually_atTop.mpr ⟨N,u.mp y⟩,r m⟩
  · exact Eventually.of_forall fun m => ⟨fun t => (h t).elim,r m⟩

theorem probes (a : P U) (q : Probe) :
    ∀ᶠ m in atTop, Probe.ask U q ↔ Probe.ask (p.out (disturb m)) q := by
  cases q with
  | mem n =>
    exact (eventually_ge_atTop n).mono fun m u => (p.indist (u.trans (p.starts.id_le m))).symm
  | after c N => exact p.tail_probe a c N
  | eventually c => exact p.growth_probe a c

theorem bundle (a : P U) (S : Finset Probe) :
    ∀ᶠ m in atTop, ∀ q∈S, Probe.ask U q ↔ Probe.ask (p.out (disturb m)) q := by
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim
  | @insert q S _ ih =>
    filter_upwards [ih,p.probes a q] with m h g r t
    rcases Finset.mem_insert.mp t with rfl|e
    · exact g
    · exact h r e

end Plan

theorem one_lower (a : P U) (v : allExponents U) (p : Plan U row) :
    ¬Height (test 2) 0 (task (U:=U)) := by
  rw [Height]
  intro l
  obtain ⟨S,t⟩ := l ⟨U,Subset.rfl,a⟩
  obtain ⟨m,w⟩ := (p.bundle a S).exists
  exact p.fails m ((t ⟨p.out (disturb m),p.sub _,p.good _ a⟩
    (fun q u _ => w q u)).mp v)

#print axioms Plan.fails
#print axioms Plan.indist
#print axioms Plan.safe
#print axioms Plan.protected_one
#print axioms Plan.tail_probe
#print axioms Plan.growth_probe
#print axioms Plan.probes
#print axioms Plan.bundle
#print axioms one_lower
end
end TP01.Inquiry
