/- Extend any admissible finite prefix. On a nominated set of
positions use a new large prime, elsewhere the least unused odd prime.
The source has an upper bound on primes; both choices respect it. -/
import Heavy
import Canonical
set_option autoImplicit false
open Filter
namespace TP01.Selector
open Quadratic Effective
noncomputable section
open scoped Classical

def Legal (p : ℕ → ℕ) :=
  (∀ n, p n > 2) ∧ (∀ n m, n<m → p n ≠ p m) ∧
  (∀ n, Nat.Prime (p n)) ∧ (∀ n, p n ≤ 2^(n+2))

def left (S : Finset ℕ) (k : ℕ) := 2<k ∧ Nat.Prime k ∧ k∉S
def fresh (S : Finset ℕ) := if h : ∃ k,left S k then Nat.find h else 3

theorem supply {S : Finset ℕ} {n : ℕ} (u : S.card ≤ n) :
    left S (fresh S) ∧ fresh S ≤ slow n := by
  have b : ∃ j≤n, slow j ∉ S := by
    by_contra! h
    have inc : (Finset.range (n+1)).image slow ⊆ S := by
      intro x y
      obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp y
      exact h i (Nat.le_of_lt_succ (Finset.mem_range.mp t))
    have r := (Finset.card_le_card inc).trans u
    rw [Finset.card_image_of_injective _ increasing.injective,Finset.card_range] at r
    omega
  obtain ⟨i,l,v⟩ := b
  have e : left S (slow i) := ⟨odd _,slow_prime _,v⟩
  have t : ∃ k,left S k := ⟨_,e⟩
  rw [fresh,dif_pos t]
  exact ⟨Nat.find_spec t,(Nat.find_min' t e).trans (increasing.monotone l)⟩

variable (p : ℕ → ℕ) (m : ℕ) (b : Bits)

def pick (i : ℕ) (S : Finset ℕ) :=
  if i<m then p i else if b i then topPrime i else fresh S

def history : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => insert (pick p m b i (history i)) (history i)

def extend (i : ℕ) := pick p m b i (history p m b i)

theorem memory (i : ℕ) :
    history p m b (i+1) = insert (extend p m b i) (history p m b i) := rfl

theorem history_size (i : ℕ) : (history p m b i).card ≤ i := by
  induction i with
  | zero => simp [history]
  | succ i ih =>
    rw [memory]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)

theorem kept {i : ℕ} (e : i<m) : extend p m b i=p i := by
  simp only [extend,pick,if_pos e]

theorem used {i j : ℕ} (l : i<j) : extend p m b i ∈ history p m b j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [memory,Finset.mem_insert]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with e|rfl
    · exact .inr (ih e)
    · exact .inl rfl

variable {p m}
theorem branch (v : Legal p) (e : available) (m i : ℕ) :
    2 < extend p m b i ∧ Nat.Prime (extend p m b i) ∧ extend p m b i ≤ 2^(i+2) := by
  by_cases l : i<m
  · rw [kept _ _ _ l]
    exact ⟨v.1 _,v.2.2.1 _,v.2.2.2 _⟩
  rw [extend,pick,if_neg l]
  by_cases t : b i
  · rw [if_pos t]
    exact ⟨(primes e).1 _,(dyadic e _).1,(dyadic e _).2.2⟩
  · rw [if_neg t]
    have z := supply (history_size p m b i)
    exact ⟨z.1.1,z.1.2.1,z.2.trans (slow_bound i)⟩

theorem admissible (v : Legal p) (e : available) (m : ℕ) : Legal (extend p m b) := by
  have r := branch b v e m
  refine ⟨fun i => (r i).1,?_,fun i => (r i).2.1,fun i => (r i).2.2⟩
  intro i j t
  by_cases l : j<m
  · rw [kept _ _ _ l,kept _ _ _ (t.trans l)]
    exact v.2.1 i j t
  change extend p m b i ≠ pick p m b j (history p m b j)
  rw [pick,if_neg l]
  by_cases z : b j
  · rw [if_pos z]
    exact ((r i).2.2.trans_lt
      ((Nat.pow_le_pow_right (by decide) (show i+2≤j+1 by omega)).trans_lt (dyadic e j).2.1)).ne
  · rw [if_neg z]
    intro y
    exact (supply (history_size p m b j)).1.2.2 (y ▸ used p m b t)

theorem initial (p : ℕ → ℕ) (m : ℕ) {c : Bits} {n : ℕ} (t : ∀ i<n,b i ↔ c i) :
    (∀ i<n, extend p m b i = extend p m c i) ∧ history p m b n = history p m c n := by
  induction n with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | succ n ih =>
    have r := ih (fun i h => t i (Nat.lt_succ_of_lt h))
    have g : extend p m b n = extend p m c n := by
      simp only [extend,pick,r.2,propext (t n (Nat.lt_succ_self _))]
    rw [memory,memory,g,r.2]
    refine ⟨?_,rfl⟩
    intro i h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with y|rfl
    · exact r.1 _ y
    · exact g

#print axioms supply
#print axioms memory
#print axioms history_size
#print axioms kept
#print axioms used
#print axioms branch
#print axioms admissible
#print axioms initial
end
end TP01.Selector
