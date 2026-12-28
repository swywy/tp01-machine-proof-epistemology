/- Encode an arbitrary forall-exists-forall family of finite-prefix
tests into rows. A row pulses only finitely often exactly if it has a
permanently successful proposal. -/
import Rows
import Diagonal
set_option autoImplicit false
open Filter Nat
namespace TP01.Inquiry
open TP01.Test
noncomputable section

theorem seen_const (p : Prop) : seen (fun _ => p) :=
  fun _ => ⟨0,fun _ _ => Iff.rfl⟩

theorem seen_both {p q} (a : seen p) (b : seen q) : seen (fun x => p x ∧ q x) := by
  intro x
  obtain ⟨n,u⟩ := a x
  obtain ⟨m,v⟩ := b x
  exact ⟨max n m,fun y h => and_congr (u y (h.shrink (le_max_left _ _)))
    (v y (h.shrink (le_max_right _ _)))⟩

theorem seen_any {Q : ℕ → Pred Data} (h : ∀ i, seen (Q i)) (n : ℕ) :
    seen (fun x => ∃ i<n, Q i x) := by
  intro x
  obtain ⟨m,g⟩ := uniform_finite h x n
  refine ⟨m,fun y u => ⟨?_,?_⟩⟩
  · rintro ⟨i,t,w⟩
    exact ⟨i,t,(g y u i t).mp w⟩
  · rintro ⟨i,t,w⟩
    exact ⟨i,t,(g y u i t).mpr w⟩

abbrev Triple := ℕ → ℕ → ℕ → Pred Data
variable (Q : Triple)

def lost (i j s : ℕ) (x : Data) := j≤s ∧ ∀ m<j+1, ∃ k<s+1, ¬Q i m k x
def pulse (i s : ℕ) (x : Data) :=
  ∃ j<s+1, lost Q i j s x ∧ ∀ b<s, ¬lost Q i j b x

theorem seen_lost (g : ∀ i j l, seen (Q i j l)) (i j s : ℕ) :
    seen (lost Q i j s) := by
  apply seen_both (seen_const (j≤s))
  exact seen_all (fun m => seen_any (fun k => seen_neg (g i m k)) (s+1)) (j+1)

theorem seen_pulse (g : ∀ i j l, seen (Q i j l)) (i s : ℕ) :
    seen (pulse Q i s) :=
  seen_any (fun j => seen_both (seen_lost Q g i j s)
    (seen_all (fun b => seen_neg (seen_lost Q g i j b)) s)) (s+1)

theorem quiet (i : ℕ) (x : Data) :
    (∀ᶠ s in atTop, ¬pulse Q i s x) ↔ ∃ j, ∀ k, Q i j k x := by
  classical
  constructor
  · intro h
    obtain ⟨N,w⟩ := eventually_atTop.mp h
    by_contra no
    have v : ∀ j<N+1, ∀ᶠ s in atTop, ∃ k<s+1, ¬Q i j k x := by
      intro j _
      have a : ∃ k, ¬Q i j k x := by
        by_contra r
        exact no ⟨j,fun k => Classical.byContradiction fun t => r ⟨k,t⟩⟩
      obtain ⟨k,u⟩ := a
      exact (eventually_ge_atTop k).mono fun _ e => ⟨k,Nat.lt_succ_of_le e,u⟩
    have y : ∃ s, lost Q i N s x := by
      obtain ⟨s,a,b⟩ := ((eventually_ge_atTop N).and (many (N+1) v)).exists
      exact ⟨s,a,b⟩
    have m := Nat.find_spec y
    exact w _ m.1 ⟨N,Nat.lt_succ_of_le m.1,m,fun _ z => Nat.find_min y z⟩
  · rintro ⟨j,h⟩
    have t : ∀ m<j, ∀ᶠ s in atTop, lost Q i m s x → ∃ b<s, lost Q i m b x := by
      intro m _
      by_cases u : ∃ b, lost Q i m b x
      · obtain ⟨b,v⟩ := u
        exact (eventually_gt_atTop b).mono fun _ w _ => ⟨_,w,v⟩
      · exact Eventually.of_forall fun s l => (u ⟨s,l⟩).elim
    filter_upwards [many j t] with s g
    rintro ⟨m,_,u,v⟩
    have a : m<j := by
      by_contra r
      obtain ⟨k,_,l⟩ := u.2 j (Nat.lt_succ_of_le (le_of_not_gt r))
      exact l (h k)
    obtain ⟨b,w,e⟩ := g m a u
    exact v b w e

def signal (x : Data) (t : ℕ) := pulse Q (row t) (col t) x

theorem Plan.triple {U : Set ℕ} (p : Plan U row) (x : Data) :
    Cubic.allExponents (p.out (signal Q x)) ↔ ∀ i, ∃ j, ∀ k, Q i j k x := by
  rw [p.rows]
  apply forall_congr'
  intro i
  simp only [signal,row_pair,col_pair]
  exact quiet Q i x

#print axioms seen_const
#print axioms seen_both
#print axioms seen_any
#print axioms seen_lost
#print axioms seen_pulse
#print axioms quiet
#print axioms Plan.triple
end
end TP01.Inquiry
