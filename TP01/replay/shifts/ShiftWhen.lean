/- A re-indexing changes the sequence, even when the existence
statement is equivalent for every test on sets of multiples. -/
import ShiftedBlocks
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical
namespace TP01.Shift
noncomputable section

def legal (A : ℕ → ℕ) := StrictMono A ∧ (∀ i, 0<A i) ∧ IsThick A
def later (A : ℕ → ℕ) (j i : ℕ) := A i+j

theorem seq_legal : legal seqA :=
  ⟨seqA_strict_mono,fun n => lt_trans (by decide) (first_positive n),seqA_thick⟩

theorem later_legal {A : ℕ → ℕ} (h : legal A) (j : ℕ) : legal (later A j) := by
  refine ⟨fun i l v => Nat.add_lt_add_right (h.1 v) _,
    fun i => Nat.add_pos_left (h.2.1 i) _,?_⟩
  intro s
  apply h.2.2
  have t := s.mul_left ((j:ℝ)+1)
  refine t.of_nonneg_of_le (fun i => by positivity) ?_
  intro i
  change (1:ℝ) / (A i:ℝ) ≤ ((j:ℝ)+1) * (1 / ((A i+j:ℕ):ℝ))
  have v : (1:ℝ) ≤ A i := by exact_mod_cast h.2.1 i
  have y : (0:ℝ)<A i := lt_of_lt_of_le one_pos v
  push_cast
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ y (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) j)]

theorem retime (F : Set ℕ → Prop) (j : ℕ) :
    (∃ A, legal A ∧ ∀ k ≥ j, F (mult A k)) ↔
    (∃ A, legal A ∧ ∀ k, F (mult A k)) := by
  constructor
  · rintro ⟨A,u,v⟩
    refine ⟨later A j,later_legal u j,fun k => ?_⟩
    simpa only [mult,later,Nat.add_assoc] using v (j+k) (Nat.le_add_right _ _)
  · rintro ⟨A,u,v⟩
    exact ⟨A,u,fun k _ => v k⟩

def augmented : ℕ → ℕ
  | 0 => 1
  | i+1 => seqA i

theorem aug_legal : legal augmented := by
  refine ⟨?_,?_,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    cases i with
    | zero => exact lt_trans (by decide : 1<10) (first_positive 0)
    | succ j => exact seqA_strict_mono (Nat.lt_succ_self j)
  · intro i
    cases i with
    | zero => exact one_pos
    | succ j => exact seq_legal.2.1 j
  · intro t
    exact seqA_thick ((summable_nat_add_iff 1).mpr t)

theorem aug_union (k : ℕ) :
    mult augmented k = mult seqA k ∪ M_val (1+k) := by
  ext n
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    cases j with
    | zero => exact .inr ⟨i,rfl⟩
    | succ j => exact .inl ⟨(i,j),rfl⟩
  · rintro (⟨⟨i,j⟩,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨(i,j+1),rfl⟩
    · exact ⟨(i,0),rfl⟩

theorem aug_zero : mult augmented 0 = Set.univ := by
  rw [aug_union]
  exact eq_univ_of_forall fun n => .inr ⟨n,mul_one n⟩

#print axioms seq_legal
#print axioms later_legal
#print axioms retime
#print axioms aug_legal
#print axioms aug_union
#print axioms aug_zero
end
end TP01.Shift
