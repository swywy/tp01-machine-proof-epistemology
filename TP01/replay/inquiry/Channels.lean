/- Nested evidence interfaces. Queries have exact Boolean answers.
A leaf may depend on a different finite family at each input. Lower
bounds for this liberal class also apply to finite sequential tests. -/
import Signals
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range TP01.Test
noncomputable section
open scoped Classical

inductive Probe where
  | mem (n : ℕ)
  | after (c : ℝ) (N : ℕ)
  | eventually (c : ℝ)

def Probe.level : Probe → ℕ
  | .mem _ => 0
  | .after _ _ => 1
  | .eventually _ => 2

def Probe.ask (A : Set ℕ) : Probe → Prop
  | .mem n => n∈A
  | .after c N => tail A c N
  | .eventually c => largeFor c A

abbrev Domain (U : Set ℕ) := {A : Set ℕ // A ⊆ U ∧ P A}
variable {U : Set ℕ}

def task : Pred (Domain U) := fun A => allExponents A.1
def test (b : ℕ) : Method (Domain U) := fun G =>
  ∀ A, ∃ S : Finset Probe, ∀ B : Domain U,
    (∀ q∈S, q.level ≤ b → (Probe.ask A.1 q ↔ Probe.ask B.1 q)) → (G A ↔ G B)

theorem ask_zero (q : Probe) {b : ℕ} (z : q.level ≤ b) :
    Height (test b) 0 (fun A : Domain U => Probe.ask A.1 q) := by
  rw [Height]
  exact fun _ => ⟨{q},fun _ u => u q (Finset.mem_singleton_self _) z⟩

theorem seen_queries (f : Data → Domain U) (b : ℕ)
    (h : ∀ q : Probe, q.level ≤ b → seen (fun x => Probe.ask (f x).1 q)) (x : Data)
    (S : Finset Probe) :
    ∃ n, ∀ y, same n x y → ∀ q ∈ S, q.level ≤ b →
        (Probe.ask (f x).1 q ↔ Probe.ask (f y).1 q) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert q S _ ih =>
    obtain ⟨n,t⟩ := ih
    by_cases w : q.level ≤ b
    · obtain ⟨m,u⟩ := h q w x
      refine ⟨max n m,fun y z p h l => ?_⟩
      rcases Finset.mem_insert.mp h with rfl|e
      · exact u y (z.shrink (le_max_right _ _))
      · exact t y (z.shrink (le_max_left _ _)) p e l
    · refine ⟨n, fun y z p h l => ?_⟩
      rcases Finset.mem_insert.mp h with rfl|e
      · exact (w l).elim
      · exact t y z p e l

theorem transport (f : Data → Domain U) (b : ℕ)
    (h : ∀ q : Probe, q.level ≤ b → seen (fun x => Probe.ask (f x).1 q))
    (n : ℕ) (G : Pred (Domain U)) (p : Height (test b) n G) :
    Height seen n (G ∘ f) := by
  refine compose seen (test b) f ?_ n G p
  intro r g x
  obtain ⟨S,v⟩ := g (f x)
  obtain ⟨m,u⟩ := seen_queries f b h x S
  exact ⟨m,fun y z => v _ (u y z)⟩

theorem cnt_agrees {A B : Set ℕ} {n : ℕ} (u : ∀ k ≤ n, k∈A ↔ k∈B) :
    cnt A n = cnt B n := by
  have e : A ∩ Icc 1 n = B ∩ Icc 1 n := by
    ext k
    exact ⟨fun t => ⟨(u k t.2.2).mp t.1,t.2⟩,fun t => ⟨(u k t.2.2).mpr t.1,t.2⟩⟩
  unfold cnt
  rw [e]

theorem count_test (c : ℝ) (n : ℕ) :
    Height (test 0) 0 (fun A : Domain U => meets A.1 c n) := by
  rw [Height]
  intro A
  refine ⟨(Finset.range (n+1)).image Probe.mem,fun B u => ?_⟩
  have t : ∀ k≤n, k∈A.1 ↔ k∈B.1 :=
    fun k v => u (.mem k) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le v))) le_rfl
  dsimp only [meets]
  rw [cnt_agrees t]

def Plan.data (p : Plan U row) (a : P U) (s : Data → ℕ → Prop) (x : Data) : Domain U :=
  ⟨p.out (s x), p.sub _, p.good _ a⟩

theorem Plan.seen_bits (p : Plan U row) (s : Data → ℕ → Prop)
    (h : ∀ t, seen (fun x => s x t)) (n : ℕ) :
    seen (fun x => n ∈ p.out (s x)) := by
  intro x
  obtain ⟨m,u⟩ := uniform_finite (Q:=fun t x => s x t) h x n
  exact ⟨m,fun y z => p.local_bit _ (u y z)⟩

theorem Plan.seen_counts (p : Plan U row) (s : Data → ℕ → Prop)
    (h : ∀ t, seen (fun x => s x t)) (x : Data) (n : ℕ) :
    ∃ m, ∀ y, same m x y → ∀ k ≤ n, cnt (p.out (s x)) k = cnt (p.out (s y)) k := by
  obtain ⟨m,u⟩ := uniform_finite (Q:=fun t z => t ∈ p.out (s z))
    (p.seen_bits s h) x (n+1)
  exact ⟨m,fun y z k a => cnt_agrees fun j b =>
     u y z j (Nat.lt_succ_of_le (b.trans a))⟩

theorem three_lower (p : Plan U row) (a : P U) :
    ¬Height (test 0) 2 (task (U:=U)) := by
  let Q : Triple := fun i j k x => ¬check x x (Nat.pair i j) k
  have g : ∀ i j k, seen (Q i j k) := fun _ _ _ => seen_neg (check_seen _ _)
  let f := p.data a (signal Q)
  have h : ∀ q : Probe, q.level ≤ 0 → seen (fun x => Probe.ask (f x).1 q) := by
    intro q l
    cases q with
    | mem n => exact p.seen_bits _ (fun t => seen_pulse Q g (row t) (col t)) n
    | after | eventually => simp [Probe.level] at l
  have eq : task ∘ f = D3 := funext fun x => propext (Plan.triple Q p x)
  intro u
  exact diagonal_three (eq ▸ transport f 0 h 2 task u)

#print axioms ask_zero
#print axioms seen_queries
#print axioms transport
#print axioms cnt_agrees
#print axioms count_test
#print axioms Plan.data
#print axioms Plan.seen_bits
#print axioms Plan.seen_counts
#print axioms three_lower
end
end TP01.Inquiry
