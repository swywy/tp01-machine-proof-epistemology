/- Each stage has a long free stretch and a window. An optional deletion
inside the window spoils the exponents below d i, with a margin whose
size tends to zero in t, and preserves every exponent at least d i. -/
import Levels
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range
noncomputable section

structure Step (U : Set ℕ) (i t r l s : ℕ) : Prop where
  before : r < l
  after : l < s
  free : ∀ n≥l, weight (d (t+1)) n + r ≤ (cnt U n:ℝ)
  keep : ∀ n≥l, meets (slice U (d i)) (d i) n
  surplus : cnt (slice U (d i)) l + r ≤ cnt U l
  loss : (cnt (slice U (d i)) s:ℝ) + l < weight (e i t) s

theorem build_step {U : Set ℕ} (v : allExponents U) (i t r : ℕ) :
    ∃ l s, Step U i t r l s := by
  have g : largeFor (d i) (slice U (d i)) :=
    (closed_cut (slice_value v (dpos i) (dsmall i)) _).mpr le_rfl
  have h : ∀ᶠ n in atTop, weight (d (t+1)) n + r ≤ (cnt U n:ℝ) := by
    filter_upwards [margin v (dpos (t+1)) (dsmall _) r,
       weight_pos (q:=d (t+1))] with n a b
    linarith only [a,b]
  have w : ∀ᶠ n in atTop, meets (slice U (d i)) (d i) n := g
  obtain ⟨N,b⟩ := eventually_atTop.mp h
  obtain ⟨K,z⟩ := eventually_atTop.mp w
  obtain ⟨l,m,a,y,x,p⟩ := ((small_often U i).and_eventually
    ((margin v (dpos i) (dsmall _) r).and ((eventually_gt_atTop r).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop K))))).exists
  obtain ⟨s,u,f,q⟩ := ((small_often U i).and_eventually
    ((absorb (elower i t) (dsmall i) l).and (eventually_gt_atTop l))).exists
  refine ⟨l,s,y,q,fun _ he => b _ (x.trans he),fun _ he => z _ (p.trans he),?_,?_⟩
  · have j := ((add_le_add_left m (r:ℝ)).trans a.le)
    exact_mod_cast j
  · exact (add_le_add_left u (l:ℝ)).trans_lt f

structure Plan (U : Set ℕ) (row : ℕ → ℕ) where
  edge : ℕ → ℕ
  start : ℕ → ℕ
  initial : edge 0 = 0
  ok : ∀ t, Step U (row t) t (edge t) (start t) (edge (t+1))

def build {U : Set ℕ} (v : allExponents U) (row : ℕ → ℕ) : Plan U row := by
  choose left right good using fun t r => build_step v (row t) t r
  let edge := Nat.rec (motive:=fun _ => ℕ) 0 right
  exact ⟨edge,fun t => left t (edge t),rfl,fun t => good t (edge t)⟩

variable {U : Set ℕ} {row : ℕ → ℕ}

theorem Plan.edges (p : Plan U row) : StrictMono p.edge :=
  strictMono_nat_of_lt_succ fun t => (p.ok t).before.trans (p.ok t).after

theorem Plan.starts (p : Plan U row) : StrictMono p.start :=
  strictMono_nat_of_lt_succ fun t => (p.ok t).after.trans (p.ok (t+1)).before

theorem Plan.locate (p : Plan U row) {N j : ℕ} (h : p.start j ≤ N) :
    ∃ n ≥ j, p.start n ≤ N ∧ N < p.start (n+1) := by
  have hh : ∃ m, N < p.start m := ⟨N+1,p.starts.id_le (N+1)⟩
  have t := Nat.find_spec hh
  have u : j < Nat.find hh := p.starts.lt_iff_lt.mp (h.trans_lt t)
  let n := Nat.find hh-1
  have b : n+1=Nat.find hh := by unfold n; omega
  refine ⟨n,by omega,le_of_not_gt (Nat.find_min hh (show n<Nat.find hh by omega)),?_⟩
  rw [b]
  exact t

#print axioms build_step
#print axioms build
#print axioms Plan.edges
#print axioms Plan.starts
#print axioms Plan.locate
end
end TP01.Inquiry
