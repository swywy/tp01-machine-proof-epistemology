/- Fit one distinct axis-parallel pair of words for each queried owner.
The simple cyclic placement below works for every dimension at least three.
In small dimensions the output lists have enough room for a different slot. -/
import SlotPlan
set_option autoImplicit false
open Fintype
namespace TP01.Consult
variable {b r : ℕ} {A : Type} [Fintype A]

def next (i : Fin b) : Fin b :=
  if e : i.val+1<b then ⟨i.val+1,e⟩ else ⟨0,Nat.zero_lt_of_lt i.isLt⟩

theorem position (i : Fin b) :
    (next i).val=i.val+1 ∨ ((next i).val=0 ∧ i.val+1=b) := by
  unfold next
  split
  · exact .inl rfl
  · exact .inr ⟨rfl,by omega⟩

theorem step (h : 3≤b) (i : Fin b) :
    next i ≠ i ∧ next (next i) ≠ i := by
  have u := position i
  have v := position (next i)
  omega

theorem step_inj : Function.Injective (next : Fin b → Fin b) := by
  intro i j e
  have u := position i
  have v := position j
  omega

def line (i : Fin b) (u : Bool) (j : Fin b) : Bool :=
  if j=i then u else decide (j=next i)

theorem disjoint_lines (h : 3≤b) (i j : Fin b) (u v : Bool)
    (e : line i u = line j v) : i=j := by
  by_cases m : i=j
  · exact m
  have y : next i = j := by
    apply Classical.byContradiction
    intro a
    have g := congrFun e (next i)
    have s : next i ≠ next j := fun p => m (step_inj p)
    simp [line,(step h i).1,a,s] at g
  subst j
  have g := congrFun e (next (next i))
  simp [line,(step h i).2,(step h (next i)).1] at g

theorem high (h : 3≤b) (s : 0<r)
    (bound : card (Fin b ⊕ A) + card (Fin b) ≤ 2^card (Fin b) * r) :
    plan (Sum.inl : Fin b → Fin b ⊕ A) r := by
  letI : Nonempty (Fin b ⊕ A) := ⟨.inl ⟨0,by omega⟩⟩
  let f : Fin b × Bool → (Fin b → Bool) × Fin r :=
    fun p => (line p.1 p.2,⟨0,s⟩)
  apply build bound f
  · rintro ⟨i,u⟩ ⟨j,v⟩ e
    have g : line i u = line j v := congrArg Prod.fst e
    have y := disjoint_lines h i j u v g
    subst j
    have w := congrFun g i
    simp [line] at w
    exact Prod.ext rfl w
  · intro i u
    simp [f,line]
  · intro i u j a
    simp [f,line,a]

theorem slots (h : b≤r) (s : 0<b)
    (bound : card (Fin b ⊕ A) + card (Fin b) ≤ 2^card (Fin b) * r) :
    plan (Sum.inl : Fin b → Fin b ⊕ A) r := by
  letI : Nonempty (Fin b ⊕ A) := ⟨.inl ⟨0,s⟩⟩
  let f : Fin b × Bool → (Fin b → Bool) × Fin r :=
    fun p => (line p.1 p.2,⟨p.1.val,lt_of_lt_of_le p.1.isLt h⟩)
  apply build bound f
  · rintro ⟨i,u⟩ ⟨j,v⟩ e
    have g : line i u = line j v := congrArg Prod.fst e
    have k : i.val=j.val := congrArg (fun p => p.2.val) e
    have y := Fin.ext k
    subst j
    have w := congrFun g i
    simp [line] at w
    exact Prod.ext rfl w
  · intro i u
    simp [f,line]
  · intro i u j a
    simp [f,line,a]

theorem capacity_iff (h : 3≤b+card A) (s : 0<r) (v : r < b+card A) :
    plan (Sum.inl : Fin b → Fin b ⊕ A) r ↔
    (b+card A)+b ≤ 2^b*r := by
  constructor
  · intro p
    simpa only [card_sum,card_fin] using lower p
  intro k
  have u : card (Fin b ⊕ A) + card (Fin b) ≤ 2^card (Fin b) * r := by
    simpa only [card_sum,card_fin] using k
  by_cases a : 3≤b
  · exact high a s u
  have d : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases d with rfl|rfl|rfl
  · simp only [Nat.pow_zero,Nat.one_mul] at k;omega
  · exact slots s (by decide) u
  · have l : 2≤r := by
      change 2+card A+2 ≤ 4*r at k
      omega
    exact slots l (by decide) u

#print axioms position
#print axioms step
#print axioms step_inj
#print axioms disjoint_lines
#print axioms high
#print axioms slots
#print axioms capacity_iff
end TP01.Consult

