/- Count an arbitrary one-residue selection, then sum using the
geometric growth of the ratios. No primality is needed in this step. -/
import Quadratic
set_option autoImplicit false
open Filter Set
namespace TP01.Quadratic
open Thin
noncomputable section
variable {a : ℕ} {p : ℕ → ℕ}

theorem room (h : 2 ≤ a) (v : Dyadic p) (n : ℕ) : 1 ≤ ratio a p n := by
  induction n with
  | zero =>
    have b : 2 ≤ expN a 0 := by
      exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have w : p 0 ≤ radius a 0 :=
      (v.right _).trans (Nat.pow_le_pow_right (by decide) b)
    rw [ratio,one_le_div (by exact_mod_cast v.mod_pos 0 : (0:ℝ) < lengthN p 0)]
    exact_mod_cast (show lengthN p 0 ≤ radius a 0 by simpa [lengthN] using w)
  | succ n ih =>
    have z := doubling h v n
    linarith only [ih,z]

theorem enough (h : 2 ≤ a) (v : Dyadic p) (n : ℕ) : lengthN p n ≤ radius a n := by
  have w := room h v n
  rw [ratio,one_le_div (by exact_mod_cast v.mod_pos n : (0:ℝ) < lengthN p n)] at w
  exact_mod_cast w

theorem capacity (a : ℕ) (p C : ℕ → ℕ) (n : ℕ) :
    (block a p C n).ncard ≤ 14*radius a n / lengthN p n + 1 := by
  let S := Finset.range (14*radius a n / lengthN p n + 1)
  suffices (block a p C n).ncard ≤ (S : Set ℕ).ncard by
    simpa only [Set.ncard_coe_finset,S,Finset.card_range] using this
  refine ncard_le_ncard_of_injOn (fun x => x / lengthN p n) ?b ?i (Finset.finite_toSet S)
  case i =>
    intro x hx y hy e
    change x / lengthN p n = y / lengthN p n at e
    have k : x % lengthN p n = y % lengthN p n := hx.2.trans hy.2.symm
    rw [←Nat.mod_add_div x (lengthN p n),k,e,Nat.mod_add_div]
  case b =>
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.2))

theorem single_bound (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) (n : ℕ) :
    ((block a p C n).ncard:ℝ) ≤ 15 * ratio a p n := by
  have b : ((14*radius a n / lengthN p n:ℕ):ℝ) ≤ 14 * ratio a p n := by
    rw [ratio,←mul_div_assoc,le_div_iff₀
      (by exact_mod_cast v.mod_pos n : (0:ℝ) < lengthN p n)]
    exact_mod_cast Nat.div_mul_le_self (14*radius a n) (lengthN p n)
  have g := (Nat.cast_le (α:=ℝ)).mpr (capacity a p C n)
  rw [Nat.cast_add,Nat.cast_one] at g
  linarith only [b,g,room h v n]

def through (a : ℕ) (p C : ℕ → ℕ) (n : ℕ) :=
  {x | ∃ j ≤ n, x ∈ block a p C j}

theorem finite_block (a : ℕ) (p C : ℕ → ℕ) (n : ℕ) : (block a p C n).Finite :=
  (finite_Icc _ _).subset (fun _ v => v.1)

theorem through_zero (a : ℕ) (p C : ℕ → ℕ) : through a p C 0 = block a p C 0 := by
  ext; simp [through]

theorem through_step (a : ℕ) (p C : ℕ → ℕ) (n : ℕ) :
    through a p C (n+1) = through a p C n ∪ block a p C (n+1) := by
  ext x
  constructor
  · rintro ⟨j,b,u⟩
    rcases lt_or_eq_of_le b with k|e
    · exact .inl ⟨j,Nat.le_of_lt_succ k,u⟩
    · exact .inr (e ▸ u)
  · rintro (⟨j,t,u⟩|v)
    · exact ⟨j,t.trans (Nat.le_succ _),u⟩
    · exact ⟨_,le_rfl,v⟩

theorem through_finite (a : ℕ) (p C : ℕ → ℕ) (n : ℕ) :
    (through a p C n).Finite := by
  induction n with
  | zero => rw [through_zero]; exact finite_block _ _ _ _
  | succ n ih => rw [through_step]; exact ih.union (finite_block _ _ _ _)

theorem through_bound (h : 2 ≤ a) (v : Dyadic p) (C : ℕ → ℕ) (n : ℕ) :
    ((through a p C n).ncard:ℝ) ≤ 30 * ratio a p n := by
  induction n with
  | zero =>
    rw [through_zero]
    linarith only [single_bound h v C 0,room h v 0]
  | succ n ih =>
    rw [through_step]
    have g := (Nat.cast_le (α:=ℝ)).mpr (Set.ncard_union_le (through a p C n) (block a p C (n+1)))
    rw [Nat.cast_add] at g
    linarith only [g,ih,single_bound h v C (n+1),doubling h v n]

#print axioms room
#print axioms enough
#print axioms capacity
#print axioms single_bound
#print axioms through_zero
#print axioms through_step
#print axioms through_finite
#print axioms through_bound
end
end TP01.Quadratic
