/- Height three survives even after every power and tail fact is
given to the reader as a single exact (and free) datum. -/
import Readings
import Bounded
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
variable {U V : Set ℕ}

theorem flip_seen {k : ℕ} {G : Pred Data} (h : Height seen k G) :
    Height seen k (fun x => ¬G x) := by
  induction k generalizing G with
  | zero => exact seen_neg h
  | succ n ih =>
    rw [Height] at h ⊢
    obtain ⟨f,g,w⟩ := h
    exact ⟨fun i x => ¬f i x,fun i => ih (g i),
      fun x => (w x).mono fun _ u => not_congr u⟩

def reduction (X : Set ℕ) := ∀ Q : Triple, (∀ i j k, seen (Q i j k)) →
  ∃ f : Data → Domain X,
    (∀ x, second (f x) ↔ ¬(∀ i, ∃ j, ∀ k, Q i j k x)) ∧
    (∀ x y, table (f x).1 = table (f y).1) ∧
    (∀ n, seen (fun x => n ∈ (f x).1)) ∧
    (∀ x c, largeFor c (f x).1 ↔ 1/2≤c) ∧
    (∃ N, ∀ x n, N≤n → 2≤rel (f x).1 root n)

theorem constant_table (a : P U) (v : allExponents U) : reduction U := by
  intro Q g
  let p := arrange v row
  let q := build v row
  let f := fun x => force (signal Q x)
  refine ⟨fun x => ⟨p.out (f x),p.sub _,p.admissible _ a⟩,?_,?_,?_,?_,?_⟩
  · intro x
    exact (p.two_readings q _).trans (not_congr (Plan.triple Q q x))
  · exact fun x y => p.equal_tables (signal Q x) (signal Q y)
  · exact fun n => p.observe (signal Q) (fun t => seen_pulse Q g _ _) n
  · exact fun x => p.same_profile _ (force_often (signal Q x))
  · exact ⟨_,fun _ _ b => p.minimum _ b⟩

theorem size_lower (a : P U) (v : allExponents U) :
    ¬Height (more table 0) 2 (second (U:=U)) := by
  let Q : Triple := fun i j k x => ¬check x x (Nat.pair i j) k
  have g : ∀ i j k, seen (Q i j k) := fun _ _ _ => seen_neg (check_seen _ _)
  obtain ⟨f,h,u,b,_,_⟩ := constant_table a v Q g
  have s : ∀ q : Probe, q.level ≤ 0 → seen (fun x => Probe.ask (f x).1 q) := by
    intro q y
    cases q with
    | mem n => exact b n
    | after | eventually => simp [Probe.level] at y
  intro l
  have t := flip_seen (pull table f u s l)
  have eq : (fun x => ¬(second ∘ f) x) = D3 := by
    funext x
    exact propext ((not_congr (h x)).trans not_not)
  exact diagonal_three (eq ▸ t)

theorem no_help (a : P U) (v : allExponents U) (s : U ⊆ V) :
    exact_cost (more table 0) (second (U:=V)) 3 ∧
    (∀ b, exact_cost (test b) (second (U:=V)) 3) := by
  have l : ¬Height (more table 0) 2 (second (U:=V)) :=
    fun g => size_lower a v (transfer_more table s g)
  exact ⟨combine l (gains table size_upper),
    fun _ => combine (fun h => l (whole_table _ h)) size_upper⟩

#print axioms flip_seen
#print axioms constant_table
#print axioms size_lower
#print axioms no_help
end
end TP01.Size
