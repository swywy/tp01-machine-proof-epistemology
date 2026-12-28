/- The exact minimum number of nested stabilization limits even after
any feasible prefix of the prime choices has been given for free. -/
import Bursts
set_option autoImplicit false
open Filter
namespace TP01.Selector
open Quadratic Effective TP01.Test Inquiry
noncomputable section

abbrev Room (p : Data) (m : ℕ) := {q : Data // Legal q ∧ same m p q}
variable {p : Data} {m a : ℕ}

def read : Method (Room p m) := fun f =>
  ∀ x, ∃ n, ∀ y, same n x.val y.val → (f x ↔ f y)
def judge (a : ℕ) : Pred (Room p m) := fun x => cheap a x.1

theorem envelope (x : Room p m) : Limits x.1 := ⟨x.2.1.1,x.2.1.2.2.2⟩

theorem products {p q : Data} {n : ℕ} (s : same n p q) : mass p n=mass q n := by
  apply Finset.prod_congr rfl
  intro i b
  exact s i (Finset.mem_range.mp b)

theorem single_limit (a k N : ℕ) :
    Height (read (p:=p) (m:=m)) 1
      (fun x => ∀ i≥N, lengthN x.1 i ^ k ≤ radius a i) := by
  rw [Height]
  refine ⟨fun t x => ∀ i<t, N ≤ i → lengthN x.1 i ^ k ≤ radius a i,?_,?_⟩
  · intro t
    rw [Height]
    intro x
    refine ⟨t,fun y s => forall_congr' fun i => forall_congr' fun g => ?_⟩
    have d := products (s.shrink (Nat.succ_le_of_lt g))
    rw [mass_eq,mass_eq] at d
    simp only [d]
  · intro x
    by_cases h : ∀ i≥N, lengthN x.1 i ^ k ≤ radius a i
    · exact Eventually.of_forall fun _ => iff_of_true (fun i _ b => h i b) h
    · push_neg at h
      obtain ⟨i,g,r⟩ := h
      exact (eventually_gt_atTop i).mono fun _ t =>
        iff_of_false (fun w => r.not_ge (w i t g)) (fun w => r.not_ge (w i g))

theorem double_limit (a k : ℕ) :
    Height (read (p:=p) (m:=m)) 2
      (fun x => ∀ᶠ i in atTop,lengthN x.1 i^k ≤ radius a i) := by
  rw [Height]
  refine ⟨_,single_limit a k,?_⟩
  intro x
  by_cases h : ∀ᶠ i in atTop,lengthN x.1 i^k ≤ radius a i
  · obtain ⟨N,g⟩ := eventually_atTop.mp h
    exact (eventually_ge_atTop N).mono fun _ t =>
      iff_of_true (fun i u => g i (t.trans u)) h
  · exact Eventually.of_forall fun j => iff_of_false (fun g => h (eventually_atTop.mpr ⟨j,g⟩)) h

theorem triple_limit (a : ℕ) : Height (read (p:=p) (m:=m)) 3 (judge a) := by
  rw [Height]
  refine ⟨_,double_limit a,?_⟩
  intro x
  rw [judge,integral (envelope x)]
  by_cases g : powers a x.1
  · exact Eventually.of_forall fun k => iff_of_true (g k) g
  · have z := g
    unfold powers at z
    obtain ⟨k,h⟩ := not_forall.mp z
    filter_upwards [eventually_ge_atTop k] with j t
    refine iff_of_false (fun u => h (u.mono fun i b => ?_)) g
    exact (Nat.pow_le_pow_right ((envelope x).mod_pos i) t).trans b

def vary (v : Legal p) (e : available) (m : ℕ) (b : Bits) : Room p m :=
  ⟨extend p m b,admissible b v e m,fun _ g => (kept p m b g).symm⟩

theorem both (v : Legal p) (e : available) (h : 2≤a) (m : ℕ) :
    ∃ x y : Room p m, judge a x ∧ ¬judge a y :=
  ⟨vary v e m (fun _ => False),vary v e m (fun _ => True),
    (rule e h v m _).mpr sparse_zero,mt (rule e h v m _).mp dense_one⟩

theorem simulate (v : Legal p) (e : available) (h : 2≤a) (m : ℕ)
    (Q : Triple) (g : ∀ i j k, seen (Q i j k)) :
    ∃ f : Data → Room p m, (∀ u, read u → seen (u ∘ f)) ∧
      ∀ x, judge a (f x) ↔ ∀ i, ∃ j, ∀ k, Q i j k x := by
  refine ⟨fun x => vary v e m (burst (signal Q x)),?_,?_⟩
  · intro u b x
    obtain ⟨n,d⟩ := b (vary v e m (burst (signal Q x)))
    have y : ∀ i, seen (fun x => signal Q x i) :=
      fun i => seen_pulse Q g (row i) (col i)
    obtain ⟨l,w⟩ := uniform_finite y x n
    exact ⟨l,fun z t => d _ (initial _ p m (local_burst (w z t))).1⟩
  · intro x
    change cheap a (extend p m (burst (signal Q x))) ↔ _
    rw [rule e h v,bursts]
    apply forall_congr'
    intro i
    simp only [signal,row_pair,col_pair]
    exact quiet Q i x

theorem obstruction (v : Legal p) (e : available) (h : 2≤a) (m : ℕ) :
    ¬Height (read (p:=p) (m:=m)) 2 (judge a) := by
  let Q : Triple := fun i j k x => ¬TP01.Test.check x x (Nat.pair i j) k
  obtain ⟨f,r,b⟩ := simulate v e h m Q
    (fun _ _ _ => seen_neg (check_seen _ _))
  have eq : judge a ∘ f = D3 := funext fun x => propext (b x)
  intro s
  have w := compose seen read f r _ _ s
  rw [eq] at w
  exact diagonal_three w

#print axioms envelope
#print axioms products
#print axioms single_limit
#print axioms double_limit
#print axioms triple_limit
#print axioms both
#print axioms simulate
#print axioms obstruction
end
end TP01.Selector
