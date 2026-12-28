/-
Exact heights for the three channels, both locally inside any good
uniform U and globally on all good sets. For a lower bound it suffices
to use the subsets of U. We also record the explicit continuous
reductions for arbitrary two- and three-alternation predicate tables.
-/
import Upper
import Tails
import Shadows
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range TP01.Test
noncomputable section

variable {U V : Set ℕ}

theorem mono_height {b j k : ℕ} (g : j≤k)
    (h : Height (test b) j (task (U:=U))) :
    Height (test b) k (task (U:=U)) := by
  induction k,g using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact lift_height ih

def includeSet (u : U ⊆ V) : Domain U → Domain V := fun A => ⟨A.1,A.2.1.trans u,A.2.2⟩

theorem restrict_domain (u : U ⊆ V) {b k : ℕ}
    (g : Height (test b) k (task (U:=V))) : Height (test b) k (task (U:=U)) := by
  refine compose (test b) (test b) (includeSet u) ?_ k task g
  intro G l A
  obtain ⟨S,t⟩ := l (includeSet u A)
  exact ⟨S,fun B => t (includeSet u B)⟩

def exactAt (U : Set ℕ) (b h : ℕ) := ∀ k, Height (test b) k (task (U:=U)) ↔ h≤k
def ladder (U : Set ℕ) := exactAt U 0 3 ∧ exactAt U 1 2 ∧ exactAt U 2 1

theorem threshold_of_step {b k : ℕ} (u : U ⊆ V)
    (low : ¬Height (test b) k (task (U:=U)))
    (high : Height (test b) (k+1) (task (U:=V))) : exactAt V b (k+1) := by
  intro i
  exact ⟨fun t => lt_of_not_ge fun s => low (mono_height s (restrict_domain u t)),
    fun v => mono_height v high⟩

theorem exact_heights (a : P U) (v : allExponents U) (u : U ⊆ V) : ladder V := by
  let p := build v row
  exact ⟨threshold_of_step u (three_lower p a) three_upper,
         threshold_of_step u (two_lower a p) two_upper,
         threshold_of_step u (one_lower a v p) one_upper⟩

theorem global_height (a : P U) (v : allExponents U) : ladder (Set.univ : Set ℕ) :=
  exact_heights a v (subset_univ U)

theorem inside_height (a : P U) (v : allExponents U) : ladder U :=
  exact_heights a v Subset.rfl

def simulation (U : Set ℕ) (b : ℕ) (G : Pred Data) :=
  ∃ f : Data → Domain U, (∀ x, task (f x) ↔ G x) ∧
    (∀ q : Probe, q.level ≤ b → seen (fun x => Probe.ask (f x).1 q))

theorem hard_three (a : P U) (v : allExponents U) (Q : Triple)
    (g : ∀ i j k, seen (Q i j k)) :
    simulation U 0 (fun x => ∀ i, ∃ j, ∀ k, Q i j k x) := by
  let p := build v row
  refine ⟨p.data a (signal Q), Plan.triple Q p, ?_⟩
  intro q h
  cases q with
  | mem n => exact p.seen_bits _ (fun t => seen_pulse Q g (row t) (col t)) n
  | after | eventually => simp [Probe.level] at h

theorem hard_two (a : P U) (v : allExponents U) (R : DoubleTest)
    (g : ∀ i j, seen (R i j)) :
    simulation U 1 (fun x => ∀ i, ∃ j, R i j x) := by
  let p := build v row
  refine ⟨p.data a (waitFor R),pair_reduction p R,?_⟩
  intro q h
  cases q with
  | mem n => exact p.seen_bits _ (wait_seen R g) n
  | after c N => exact tail_seen p R a g c N
  | eventually => simp [Probe.level] at h

#print axioms mono_height
#print axioms restrict_domain
#print axioms threshold_of_step
#print axioms exact_heights
#print axioms global_height
#print axioms inside_height
#print axioms hard_three
#print axioms hard_two
end
end TP01.Inquiry
