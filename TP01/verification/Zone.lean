/-
TP01. The arithmetic in the written explanation of #741(ii).
The zones and the successful cut 10.5P are in the locked FC source,
486bc8afae, lines 1465–1470, 1508–1516, 1588–1612. We derive exactly
which monotone branch rules (and which rational cuts) are valid.
We use i=k-1 so that the first displayed zone has i=0, P=100.
This file uses only Std. All arithmetic remains over Nat.
-/
import Std
set_option autoImplicit false
namespace TP01.Zone

def t (i : Nat) := 100^i
def lo (i : Nat) := 550*t i
def hi (i : Nat) := 1100*t i+i+1
def center (i : Nat) := 1000*t i
def next : Nat → Nat
  | 0 => 0
  | i+1 => hi i+1

def A (n : Nat) := ∀ i, lo i ≤ n → n ≤ hi i → n = center i

def lastBad (i : Nat) := center i+next i-1
def firstBad (i : Nat) := 2*lo i-1

def halves (n : Nat) := A (n/2) ∧ A ((n+1)/2) ∧ n/2+(n+1)/2=n
def special (i n : Nat) := A (center i) ∧ A (n-center i) ∧ center i+(n-center i)=n

def Initial (G : Nat → Prop) := ∀ x y, x ≤ y → G y → G x
def Works (i : Nat) (G : Nat → Prop) := ∀ n, lo i ≤ n → n ≤ hi i →
  (G n → halves n) ∧ (¬ G n → special i n)

theorem power (i : Nat) : i < t i := Nat.lt_pow_self (by decide : 1 < 100)
theorem scale (i : Nat) : t (i+1) = 100*t i := Nat.pow_succ'
theorem mono {i j : Nat} (h : i ≤ j) : t i ≤ t j := Nat.pow_le_pow_right (by decide) h

theorem previous (i : Nat) : next (i+1)=11*t (i+1)+(i+1)+1 := by
  rw [next,hi,scale]
  omega

theorem safety (i : Nat) : next i ≤ 13*t i ∧ 0 < t i := by
  have := power i
  cases i with
  | zero => rw [next];omega
  | succ i => rw [previous];omega

theorem separation {j i : Nat} (h : j<i) : hi j < next i := by
  cases i with
  | zero => omega
  | succ i =>
    have := mono (show j ≤ i by omega)
    rw [next,hi,hi]
    omega

theorem clear {i n : Nat} (a : next i ≤ n) (b : n < lo i) : A n := by
  intro j l h
  by_cases u : j<i
  · have := separation u
    omega
  · have := mono (show i ≤ j by omega)
    unfold lo at l b
    omega

theorem at_center (i : Nat) : A (center i) := by
  intro j l h
  have s := safety i
  by_cases a : j<i
  · have := separation a
    unfold center at h
    omega
  by_cases b : i<j
  · have u := mono (show i+1≤j from b)
    rw [scale] at u
    unfold lo center at l
    omega
  rw [show i=j by omega]

theorem interval (i : Nat) :
    lo i ≤ lastBad i ∧ lastBad i ≤ hi i ∧
    lo i ≤ firstBad i ∧ firstBad i ≤ hi i := by
  have := safety i
  unfold lastBad firstBad center lo hi
  omega

theorem halves_below {i n : Nat} (a : lo i ≤ n) (b : n < firstBad i) : halves n := by
  have := safety i
  unfold firstBad lo at *
  exact ⟨clear (i:=i) (by omega) (by unfold lo;omega),
    clear (i:=i) (by omega) (by unfold lo;omega),by omega⟩

theorem halves_bad (i : Nat) : ¬ halves (firstBad i) := by
  intro h
  have e := h.2.1 i
  have := safety i
  unfold firstBad lo hi center at e
  have a := e (by omega) (by omega)
  omega

theorem special_above {i n : Nat} (a : lastBad i < n) (b : n ≤ hi i) : special i n := by
  have s := safety i
  have u := power i
  unfold lastBad center hi at *
  refine ⟨at_center i,clear (i:=i) ?_ ?_,?_⟩
  · unfold center;omega
  · unfold center lo;omega
  · unfold center;omega

theorem special_bad (i : Nat) : ¬ special i (lastBad i) := by
  intro h
  cases i with
  | zero =>
    have a := h.2.2
    change 1000 + (999-1000)=999 at a
    omega
  | succ i =>
    have e : lastBad (i+1)-center (i+1)=hi i := by
      rw [lastBad,next]
      omega
    have a := h.2.1
    rw [e] at a
    have := power i
    have z := a i (by unfold lo hi;omega) (Nat.le_refl _)
    unfold hi center at z
    omega

theorem exact_rule (i : Nat) {G : Nat → Prop} (init : Initial G) :
    Works i G ↔ G (lastBad i) ∧ ¬ G (firstBad i) := by
  constructor
  · intro h
    obtain ⟨a,b,d,e⟩ := interval i
    constructor
    · apply Classical.byContradiction
      intro g
      exact special_bad i ((h _ a b).2 g)
    · exact fun g => halves_bad i ((h _ d e).1 g)
  · rintro ⟨l,u⟩ n a b
    constructor
    · intro g
      apply halves_below a
      exact Nat.lt_of_not_le (fun h => u (init _ _ h g))
    · intro g
      exact special_above (Nat.lt_of_not_le (fun h => g (init _ _ h l))) b

theorem exact_cut (i C : Nat) :
    Works i (fun n => n < C) ↔ center i+next i ≤ C ∧ C ≤ 2*lo i-1 := by
  rw [exact_rule i (fun _ _ a b => Nat.lt_of_le_of_lt a b)]
  have := safety i
  unfold lastBad firstBad center
  omega

theorem recorded_cut (i : Nat) : Works i (fun n => n < 1050*t i) := by
  rw [exact_cut]
  have := safety i
  unfold center lo
  omega

theorem midpoint_fails (i : Nat) :
    ¬ Works i (fun n => 2*n < lo i + hi i) := by
  intro h
  have a := (exact_rule i (G:=fun n => 2*n < lo i + hi i)
    (fun _ _ b u => by omega)).mp h
  have := a.1
  have s := safety i
  have u := power i
  unfold lo hi lastBad center at this
  omega

theorem basis (n : Nat) : ∃ a b, A a ∧ A b ∧ a+b=n := by
  by_cases w : ∃ i, lo i ≤ n ∧ n ≤ hi i
  · obtain ⟨i,a,b⟩ := w
    have e := recorded_cut i n a b
    by_cases m : n < 1050*t i
    · exact ⟨_,_,e.1 m⟩
    · exact ⟨_,_,e.2 m⟩
  · have an : A n := fun i l u => False.elim (w ⟨i,l,u⟩)
    have az : A 0 := clear (i:=0) (by decide) (by decide)
    exact ⟨0,n,az,an,Nat.zero_add _⟩

#print axioms special_bad
#print axioms halves_bad
#print axioms exact_rule
#print axioms exact_cut
#print axioms recorded_cut
#print axioms midpoint_fails
#print axioms basis
end TP01.Zone
