/- Prefix counts split into a fixed contribution and the number
of switched positions already reached. -/
import Sites
set_option autoImplicit false
open Set Filter
namespace TP01.Reading.Layout
open Thin Cubic Range
noncomputable section
variable (T : Layout) (H : Bits)

theorem y_mono : StrictMono (T.y H) := by
  intro i j v
  have g := spread v
  have l := T.ybounds H i
  have r := T.ybounds H j
  omega

theorem y_high (i : ℕ) : i < T.y H i := by
  have g : i ≤ base i := base_increases.id_le i
  have l := T.ybounds H i
  have b := bpos i
  omega

theorem y_free (i : ℕ) : T.y H i ∉ T.fixed := by
  rintro ⟨j,w⟩
  have z : 10*base j ≤ T.y H i ∧ T.y H i ≤ 22*base j := by
    rcases w with u|u
    · have := T.box j _ u
      omega
    · have := T.place j
      omega
  have q : i=j := by
    rcases lt_trichotomy i j with v|v|v
    · have := spread v
      have := T.ybounds H i
      omega
    · exact v
    · have := spread v
      have := T.ybounds H i
      omega
  subst j
  have l := T.ybounds H i
  have r := bpos i
  rcases w with u|u
  · have := T.box i _ u
    omega
  · omega

def reached (n : ℕ) := {i | T.y H i ≤ n}

theorem finite_reached (n : ℕ) : (T.reached H n).Finite :=
  (finite_Iic n).subset (fun i h => (T.y_high H i).le.trans h)

theorem counts (n : ℕ) :
    cnt (T.assembly H) n = cnt T.fixed n + (T.reached H n).ncard := by
  have e : T.assembly H ∩ Icc 1 n =
      (T.fixed ∩ Icc 1 n) ∪ T.y H '' T.reached H n := by
    ext a
    constructor
    · rintro ⟨w|⟨i,rfl⟩,l,r⟩
      · exact .inl ⟨w,l,r⟩
      · exact .inr ⟨_,r,rfl⟩
    · rintro (⟨w,l,r⟩|⟨i,r,rfl⟩)
      · exact ⟨.inl w,l,r⟩
      · exact ⟨.inr ⟨i,rfl⟩,(Nat.zero_le i).trans_lt (T.y_high H i),r⟩
  have d : Disjoint (T.fixed ∩ Icc 1 n) (T.y H '' T.reached H n) := by
    rw [Set.disjoint_left]
    rintro a w ⟨i,_,rfl⟩
    exact T.y_free H i w.1
  unfold cnt
  rw [e,Set.ncard_union_eq d ((finite_Icc _ _).inter_of_right _)
      ((T.finite_reached H n).image _),Set.ncard_image_of_injective _ (T.y_mono H).injective]

theorem initial {H' : Bits} {m : ℕ} (g : ∀ i<m, H i ↔ H' i)
    {k : ℕ} (v : k≤m) : k∈T.assembly H ↔ k∈T.assembly H' := by
  have f : ∀ i<m, T.y H i = T.y H' i := by
    intro i t
    by_cases z : H i
    · simp [y,z,(g _ t).mp z]
    · simp [y,z,(g _ t).not.mp z]
  constructor
  · rintro (h|⟨i,rfl⟩)
    · exact .inl h
    · exact .inr ⟨i,(f _ ((T.y_high H i).trans_le v)).symm⟩
  · rintro (h|⟨i,rfl⟩)
    · exact .inl h
    · exact .inr ⟨i,f _ ((T.y_high H' i).trans_le v)⟩

#print axioms y_mono
#print axioms y_high
#print axioms y_free
#print axioms counts
#print axioms initial
end
end TP01.Reading.Layout
