/- Conversely, suppressing row zero forces escape on every simulated
input. Even the exact real liminf, or the tag saying that the ratio
diverges, leaves each of the first task's three heights unchanged. -/
import Access
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

variable {U V : Set ℕ}

def number (A : Set ℕ) := (value A, Tendsto (rel A root) atTop atTop)

theorem number_high {A : Set ℕ} (g : largeFor (d 1) A) : number A = (0,True) := by
  have t : d 1 < 1/2 := by unfold d; norm_num
  have r : Tendsto (rel A root) atTop atTop := by
    have e : root = weight (1/2) := by
      funext n
      rw [root,weight,Real.sqrt_eq_rpow,show (1:ℝ)-1/2=1/2 by norm_num]
    rw [e]
    exact dominates t g
  exact Prod.ext (unbounded_zero r) (propext (iff_true_intro r))

theorem no_first (p : Plan U row) (x : ℕ → Prop) (h : ∀ t, x t → 0 < row t) :
    number (p.out x) = (0,True) :=
  number_high ((p.exact_level x 0).mpr (Eventually.of_forall h))

def shift (x : ℕ → Prop) (t : ℕ) :=
    0 < row t ∧ x (Nat.pair (row t-1) (col t))

theorem shift_iff (p : Plan U row) (x : ℕ → Prop) :
    allExponents (p.out (shift x)) ↔ allExponents (p.out x) := by
  rw [p.rows,p.rows]
  constructor
  · intro h i
    simpa [shift,row_pair,col_pair] using h (i+1)
  · intro h i
    cases i with
    | zero => exact Eventually.of_forall fun _ t => t.1.ne (row_pair _ _).symm
    | succ i => simpa [shift,row_pair,col_pair] using h i

theorem three_still (a : P U) (p : Plan U row) :
    ¬Height (more number 0) 2 (task (U:=U)) := by
  let Q : Triple := fun i j k x => ¬check x x (Nat.pair i j) k
  have g : ∀ i j k, seen (Q i j k) := fun _ _ _ => seen_neg (check_seen _ _)
  let s := fun x => shift (signal Q x)
  have l : ∀ t, seen (fun x => s x t) := fun t => seen_both
    (seen_const _) (seen_pulse Q g _ _)
  let f := p.data a s
  have h : ∀ q : Probe, q.level ≤ 0 → seen (fun x => Probe.ask (f x).1 q) := by
    intro q w
    cases q with
    | mem n => exact p.seen_bits _ l n
    | after | eventually => simp [Probe.level] at w
  have u (x : Data) : number (f x).1 = (0,True) := no_first p (s x) (fun t e => e.1)
  have e : task ∘ f = D3 :=
    funext fun x => propext ((shift_iff p _).trans (Plan.triple Q p x))
  intro z
  exact diagonal_three (e ▸ pull number f (fun x y => (u x).trans (u y).symm) h z)

theorem two_still (a : P U) (p : Plan U row) :
    ¬Height (more number 1) 1 (task (U:=U)) := by
  let R : DoubleTest := fun i j x => i=0 ∨ check x x (i-1) j
  have g : ∀ i j, seen (R i j) := by
    intro i j x
    obtain ⟨m,v⟩ := check_seen (i-1) j x
    exact ⟨m,fun y t => or_congr Iff.rfl (v y t)⟩
  let f := p.data a (waitFor R)
  have h : ∀ q : Probe, q.level ≤ 1 → seen (fun x => Probe.ask (f x).1 q) := by
    intro q t
    cases q with
    | mem n => exact p.seen_bits _ (wait_seen R g) n
    | after c N => exact tail_seen p R a g c N
    | eventually => simp [Probe.level] at t
  have u (x : Data) : number (f x).1 = (0,True) := by
    apply no_first p (waitFor R x)
    exact fun t v => Nat.pos_of_ne_zero (fun w => v 0 (Nat.zero_lt_succ _) (.inl w))
  have e : task ∘ f = D2 := by
    funext x
    apply propext
    refine (pair_reduction p R x).trans ⟨?_,?_⟩
    · intro w i
      simpa [R] using w (i+1)
    · intro w i
      cases i with
      | zero => exact ⟨0,.inl rfl⟩
      | succ i => simpa [R] using w i
  intro z
  exact diagonal_two (e ▸ pull number f (fun x y => (u x).trans (u y).symm) h z)

theorem one_still (a : P U) (v : allExponents U) (p : Plan U row) :
    ¬Height (more number 2) 0 (task (U:=U)) := by
  rw [Height]
  intro l
  obtain ⟨S,t⟩ := l ⟨U,Subset.rfl,a⟩
  obtain ⟨m,w,g⟩ := ((p.bundle a S).and (eventually_gt_atTop 0)).exists
  have u := no_first p (disturb m) (fun t h => g.trans_eq h.1.symm)
  have e := (number_high (v _ (dpos _))).trans u.symm
  exact p.fails m ((t ⟨p.out (disturb m),p.sub _,p.good _ a⟩ e
    (fun q b _ => w q b)).mp v)

def preserved (X : Set ℕ) :=
  exact_cost (more number 0) (task (U:=X)) 3 ∧
  exact_cost (more number 1) (task (U:=X)) 2 ∧
  exact_cost (more number 2) (task (U:=X)) 1

theorem no_help_reverse (a : P U) (v : allExponents U) (s : U ⊆ V) : preserved V := by
  let p := build v row
  exact ⟨combine (fun t => three_still a p (transfer_more number s t)) (gains number three_upper),
     combine (fun t => two_still a p (transfer_more number s t)) (gains number two_upper),
     combine (fun t => one_still a v p (transfer_more number s t)) (gains number one_upper)⟩

#print axioms number_high
#print axioms no_first
#print axioms shift_iff
#print axioms three_still
#print axioms two_still
#print axioms one_still
#print axioms no_help_reverse
end
end TP01.Size
