/- For any forall-exists query about finite input prefixes, use row i
until a witness for i has been found. Membership AND every exact tail
query about the resulting set are locally settled by input prefixes. -/
import Channels
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range TP01.Test
noncomputable section
abbrev DoubleTest := ℕ → ℕ → Pred Data
variable {U : Set ℕ} (p : Plan U row) (R : DoubleTest)

def waitFor (x : Data) (t : ℕ) := ∀ j<col t+1, ¬R (row t) j x

theorem wait_seen (h : ∀ i j, seen (R i j)) (t : ℕ) :
    seen (fun x => waitFor R x t) :=
  seen_all (fun j => seen_neg (h (row t) j)) (col t+1)

theorem eventually_quiet (x : Data) (i : ℕ) :
    (∀ᶠ j in atTop, ¬ waitFor R x (Nat.pair i j)) ↔ ∃ j, R i j x := by
  simp only [waitFor,row_pair,col_pair]
  constructor
  · intro g
    obtain ⟨n,t⟩ := g.exists
    by_contra no
    exact t fun j _ u => no ⟨j,u⟩
  · rintro ⟨j,v⟩
    exact (eventually_ge_atTop j).mono fun _ h z => z j (Nat.lt_succ_of_le h) v

theorem pair_reduction (x : Data) :
    allExponents (p.out (waitFor R x)) ↔ ∀ i, ∃ j, R i j x := by
  rw [p.rows]
  exact forall_congr' (eventually_quiet R x)

theorem protected_tail (a : P U) (g : ∀ i j, seen (R i j))
    {c : ℝ} {N : ℕ} {x : Data} (h : tail (p.out (waitFor R x)) c N) :
    ∀ᶠ m in atTop, ∀ y, same m x y → tail (p.out (waitFor R y)) c (p.start m) := by
  have pos : 0<c := by
    by_contra no
    have u : largeFor c (p.out (waitFor R x)) := eventually_atTop.mpr ⟨_,h⟩
    exact not_zero (p.good _ a) (up (le_of_not_gt no) u)
  obtain ⟨K,b⟩ := cofinal pos
  let H := fun i m => ∀ y, same m x y → ∀ t≥m, row t=i →
                           waitFor R y t → d (row t) ≤ c
  have u : ∀ i<K, ∀ᶠ m in atTop, H i m := by
    intro i _
    by_cases s : c<d i
    · have e := to_row (p.each_bad_row (waitFor R x) s h)
      obtain ⟨j,w⟩ := (eventually_quiet R x i).mp e
      obtain ⟨r,z⟩ := g i j x
      filter_upwards [eventually_ge_atTop (max r (Nat.pair i j))] with m l y v t f q k
      have wy := (z y (v.shrink (le_of_max_le_left l))).mp w
      have lt : j<col t+1 := Nat.lt_succ_of_le
        (first_bound q ((le_of_max_le_right l).trans f))
      exact (k _ lt (q.symm ▸ wy)).elim
    · exact Eventually.of_forall fun m _ _ _ _ q _ => q.symm ▸ le_of_not_gt s
  filter_upwards [many K u,eventually_ge_atTop K] with m r z y v
  apply p.tail_of_safe _ ((danti.antitone (z.trans (Nat.le_succ m))).trans b.le)
  intro t l w
  rcases lt_or_ge (row t) K with q|q
  · exact r _ q y v t l rfl w
  · exact (danti.antitone q).trans b.le

theorem tail_seen (a : P U) (g : ∀ i j, seen (R i j)) (c : ℝ) (N : ℕ) :
    seen (fun x => tail (p.out (waitFor R x)) c N) := by
  intro x
  have counts := p.seen_counts (waitFor R) (wait_seen R g) x
  by_cases h : tail (p.out (waitFor R x)) c N
  · obtain ⟨m,u⟩ := (protected_tail p R a g h).exists
    obtain ⟨l,t⟩ := counts (p.start m)
    refine ⟨max m l,fun y v => ⟨?_,fun _ => h⟩⟩
    intro _ n z
    rcases le_total (p.start m) n with q|q
    · exact u y (v.shrink (le_max_left _ _)) _ q
    · have eq := t y (v.shrink (le_max_right _ _)) n q
      exact (h n z).trans_eq (congrArg Nat.cast eq)
  · obtain ⟨n,w⟩ := not_forall.mp h
    obtain ⟨z,u⟩ := not_forall.mp w
    obtain ⟨l,t⟩ := counts n
    refine ⟨l,fun y v => iff_of_false h (fun b => u ?_)⟩
    exact (b n z).trans_eq (congrArg Nat.cast (t y v n le_rfl).symm)

theorem two_lower (a : P U) (l : Plan U row) :
    ¬ Height (test 1) 1 (task (U:=U)) := by
  let R' : DoubleTest := fun i j x => check x x i j
  have g : ∀ i j, seen (R' i j) := check_seen
  let f := l.data a (waitFor R')
  have h : ∀ q : Probe, q.level ≤ 1 → seen (fun x => Probe.ask (f x).1 q) := by
    intro q s
    cases q with
    | mem n => exact l.seen_bits (waitFor R') (wait_seen _ g) n
    | after c N => exact tail_seen l R' a g c N
    | eventually => simp [Probe.level] at s
  have eq : task ∘ f = D2 := funext fun x => propext (pair_reduction l R' x)
  intro u
  exact diagonal_two (eq ▸ transport f 1 h 1 task u)

#print axioms wait_seen
#print axioms eventually_quiet
#print axioms pair_reduction
#print axioms protected_tail
#print axioms tail_seen
#print axioms two_lower
end
end TP01.Inquiry
