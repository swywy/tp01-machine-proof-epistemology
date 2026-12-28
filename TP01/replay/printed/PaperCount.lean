/- Exact counts on the left of each block, and a lower bound from
any specified initial segment of the current block. -/
import PaperLegal
set_option autoImplicit false
open Set
namespace TP01.PaperA
open Thin (cnt)
noncomputable section

def before (i : ℕ) := paper ∩ Ico 1 (start i)
def past (i : ℕ) := (before i).ncard
def initial (i t : ℕ) := point i '' Iio t

theorem initial_subset {i t : ℕ} (h : t ≤ amount (i+1)) : initial i t ⊆ strip i :=
  Set.image_mono (Set.Iio_subset_Iio h)

theorem initial_card (i t : ℕ) : (initial i t).ncard = t := by
  rw [initial,Set.ncard_image_of_injective _ (point_inc i).injective]
  rw [show Iio t = (Finset.range t : Set ℕ) by ext; simp,Set.ncard_coe_finset,Finset.card_range]

theorem prior (i : ℕ) : (before i).Finite :=
  (finite_Ico 1 (start i)).inter_of_right _

theorem disjoint (i t : ℕ) : Disjoint (before i) (initial i t) := by
  rw [Set.disjoint_left]
  rintro _ u ⟨y,_,rfl⟩
  exact u.2.2.not_ge (Nat.le_add_right _ _)

theorem sum (i t : ℕ) : (before i ∪ initial i t).ncard = past i + t := by
  rw [Set.ncard_union_eq (disjoint i t) (prior i) ((finite_Iio t).image _),initial_card]
  rfl

theorem pre {i j x : ℕ} (h : x ∈ strip j) (e : x < start i) : j < i :=
  order.lt_iff_lt.mp ((shape j h).1.trans_lt e)

theorem on_left {i j x : ℕ} (h : x ∈ strip j) (l : j < i) : x ∈ before i := by
  have p : x∈paper := mem_iUnion_of_mem j h
  exact ⟨p,positive x p,((shape j h).2.trans (gap j)).trans_le
    (order.monotone (Nat.succ_le_of_lt l))⟩

theorem changed (i : ℕ) : before (i+1) = before i ∪ initial i (amount (i+1)) := by
  ext x
  constructor
  · intro h
    obtain ⟨j,y⟩ := mem_iUnion.mp h.1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (pre y h.2.2)) with e|rfl
    · exact .inl (on_left y e)
    · exact .inr y
  · rintro (p|q)
    · exact ⟨p.1,p.2.1,p.2.2.trans (order (Nat.lt_succ_self _))⟩
    · exact on_left q (Nat.lt_succ_self _)

theorem past_zero : past 0 = 0 := by
  have e : before 0 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x g
    obtain ⟨i,t⟩ := mem_iUnion.mp g.1
    exact Nat.not_lt_zero _ (pre t g.2.2)
  rw [past,e,ncard_empty]

theorem past_step (i : ℕ) : past (i+1) = past i + amount (i+1) := by
  rw [past,changed,sum]

theorem partial_count (i : ℕ) {N t : ℕ} (a : start i ≤ N) (b : t ≤ amount (i+1))
    (g : ∀ y<t, point i y ≤ N) : past i + t ≤ cnt paper N := by
  have inc : before i ∪ initial i t ⊆ paper ∩ Icc 1 N := by
    rintro x (v|w)
    · exact ⟨v.1,v.2.1,v.2.2.le.trans a⟩
    · have h : x∈paper := mem_iUnion_of_mem i (initial_subset b w)
      refine ⟨h,positive x h,?_⟩
      obtain ⟨y,u,rfl⟩ := w
      exact g y u
  rw [←sum]
  exact ncard_le_ncard inc ((finite_Icc _ _).inter_of_right _)

theorem cover (i : ℕ) : cnt paper (start i) ≤ past i + 1 := by
  have inc : paper ∩ Icc 1 (start i) ⊆ before i ∪ {start i} := by
    rintro x ⟨p,t,u⟩
    rcases u.lt_or_eq with l|rfl
    · exact .inl ⟨p,t,l⟩
    · exact .inr rfl
  have ub := ncard_le_ncard inc ((prior i).union (Set.finite_singleton _))
  exact ub.trans ((ncard_union_le _ _).trans_eq (by rw [ncard_singleton];rfl))

theorem paid (i : ℕ) : i ≤ past i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [past_step]
    have := amount_pos (i+1)
    omega

theorem small_past (i : ℕ) : past i ≤ 2*amount i := by
  induction i with
  | zero => rw [past_zero];omega
  | succ i ih =>
    rw [past_step]
    have h : 2 ≤ (i+2)^2 := (show 2≤2^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    have g := (Nat.mul_le_mul_right _ h).trans (rapid i)
    omega

#print axioms initial_subset
#print axioms initial_card
#print axioms prior
#print axioms disjoint
#print axioms sum
#print axioms pre
#print axioms on_left
#print axioms changed
#print axioms past_zero
#print axioms past_step
#print axioms partial_count
#print axioms cover
#print axioms paid
#print axioms small_past
end
end TP01.PaperA
