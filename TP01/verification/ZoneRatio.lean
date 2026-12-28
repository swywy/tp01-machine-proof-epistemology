/-
TP01. Quantitative identifiability of the repair. The comparison p*n < q*t
corresponds to a cut at (q/(100*p))*P in the paper, with p>0.
Also give an elementary independent proof of the gap obstruction.
-/
import Zone
set_option autoImplicit false
namespace TP01.Zone

theorem worst_scales (i : Nat) :
    100*lastBad i ≤ 101101*t i ∧ 1099*t i ≤ firstBad i := by
  have h := power i
  constructor
  · cases i with
    | zero => decide
    | succ i =>
      have := power i
      rw [lastBad,center,previous,scale]
      omega
  · unfold firstBad lo
    omega

def test (p q i n : Nat) := p*n < q*t i

theorem initial_test (p q i : Nat) : Initial (test p q i) :=
  fun _ _ e h => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ e) h

theorem uniform_cut (p q : Nat) :
    (∀ i, Works i (test p q i)) ↔ 101101*p < q*100 ∧ q ≤ 1099*p := by
  constructor
  · intro h
    have a := ((exact_rule 1 (initial_test p q 1)).mp (h 1)).1
    have b := ((exact_rule 0 (initial_test p q 0)).mp (h 0)).2
    change p*101101 < q*100 at a
    change ¬ p*1099 < q*1 at b
    rw [Nat.mul_comm p 101101] at a
    rw [Nat.mul_comm p 1099,Nat.mul_one] at b
    exact ⟨a,Nat.le_of_not_gt b⟩
  · rintro ⟨l,u⟩ i
    apply (exact_rule i (initial_test p q i)).mpr
    obtain ⟨x,y⟩ := worst_scales i
    have e := Nat.mul_le_mul_left p x
    rw [Nat.mul_left_comm p 100,Nat.mul_left_comm p 101101] at e
    have f := Nat.mul_lt_mul_of_pos_right l (safety i).2
    rw [Nat.mul_assoc 101101,Nat.mul_comm q 100,Nat.mul_assoc 100] at f
    have g := Nat.mul_le_mul_right (t i) u
    rw [Nat.mul_assoc 1099, Nat.mul_left_comm] at g
    refine ⟨Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt e f),?_⟩
    exact Nat.not_lt.mpr (Nat.le_trans g (Nat.mul_le_mul_left p y))

theorem centered_counterexample : lo 0 ≤ 900 ∧ 900 ≤ hi 0 ∧
    lo 0 + hi 0 ≤ 2*900 ∧ ¬ special 0 900 ∧ halves 900 := by
  refine ⟨by decide,by decide,by decide,?_,halves_below (i:=0) (by decide) (by decide)⟩
  intro h
  have t := h.2.2
  change 1000 + (900-1000)=900 at t
  omega

theorem forced {a b i : Nat} (ha : A a) (hb : A b)
    (l : 1100*t i ≤ a+b) (u : a+b ≤ 1100*t i+i) :
    a=center i ∨ b=center i := by
  by_cases big : lo i ≤ a
  · exact Or.inl (ha i big (by unfold hi;omega))
  · unfold lo at big
    exact Or.inr (hb i (by unfold lo;omega) (by unfold hi;omega))

def bounded (X : Nat → Prop) :=
  ∃ p : Nat, ∀ n : Nat, ∃ a b, X a ∧ X b ∧ n ≤ a+b ∧ a+b ≤ n+p

theorem needs {X : Nat → Prop} {p i : Nat} (s : ∀ a, X a → A a)
    (h : ∀ n : Nat, ∃ a b, X a ∧ X b ∧ n ≤ a+b ∧ a+b ≤ n+p)
    (large : p≤i) : X (center i) := by
  obtain ⟨a,b,ha,hb,l,u⟩ := h (1100*t i)
  rcases forced (s a ha) (s b hb) l (by omega) with e|e
  · exact e ▸ ha
  · exact e ▸ hb

theorem obstruction {X Y : Nat → Prop} (x : ∀ a, X a → A a) (y : ∀ a, Y a → A a)
    (d : ∀ n, X n → Y n → False) : ¬ (bounded X ∧ bounded Y) := by
  rintro ⟨⟨p,h⟩,⟨q,g⟩⟩
  exact d (center (p+q)) (needs x h (by omega)) (needs y g (by omega))

#print axioms worst_scales
#print axioms uniform_cut
#print axioms centered_counterexample
#print axioms forced
#print axioms obstruction
end TP01.Zone
