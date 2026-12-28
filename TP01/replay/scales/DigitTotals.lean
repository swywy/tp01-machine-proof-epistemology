/- Sum the block bounds by splitting at a factor b increase of
the running product. This gives a uniform power law with no log loss. -/
import Translations
set_option autoImplicit false
open Set Filter
namespace TP01.Printed
open Thin
noncomputable section
variable {p D : ℕ → ℕ} {R : ℕ → ℤ} {m i j h N : ℕ}

def future (m : ℕ) (p D : ℕ → ℕ) (R : ℕ → ℤ) (i : ℕ) : Set ℕ :=
  {x | ∃ k, i≤k ∧ x∈family m p D R k}

theorem split_at (m : ℕ) (p D : ℕ → ℕ) (R : ℕ → ℤ) (i : ℕ) :
    future m p D R i = family m p D R i ∪ future m p D R (i+1) := by
  ext x
  constructor
  · rintro ⟨k,u,v⟩
    rcases eq_or_lt_of_le u with rfl|t
    · exact .inl v
    · exact .inr ⟨k,t,v⟩
  · rintro (v|⟨k,u,v⟩)
    · exact ⟨_,le_rfl,v⟩
    · exact ⟨_,by omega,v⟩

theorem reduce (a : 0<m) (v : Shifts p R)
    (g : N < prior p i * (radix m)^h) (j : ℕ) :
    cnt (future m p D R i) N ≤ j*m^h + cnt (future m p D R (i+j)) N := by
  induction j with
  | zero => simp
  | succ j ih =>
    have z : N < prior p (i+j+1) * (radix m)^h :=
      g.trans_le (Nat.mul_le_mul_right _ (scale_mono v (by omega)))
    have w : cnt (family m p D R (i+j)) N ≤ m^h := lower_digits a z
    have b : cnt (future m p D R (i+j)) N ≤
        cnt (family m p D R (i+j)) N + cnt (future m p D R (i+j+1)) N := by
      unfold cnt
      rw [split_at m p D R (i+j),union_inter_distrib_right]
      exact Set.ncard_union_le _ _
    rw [Nat.succ_mul,←Nat.add_assoc i j]
    omega

theorem total_bound (a : 2≤m) (v : Shifts p R)
    (g : N < prior p i * (radix m)^h) :
    cnt (future m p D R i) N ≤ 2 * radix m * m^h := by
  induction h generalizing i with
  | zero =>
    rw [pow_zero,mul_one] at g
    have z : future m p D R i ∩ Icc 1 N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨k,u,w⟩,l,b⟩
      exact (scale_mono v u).not_gt ((from_crt v w l).trans_le (b.trans g.le))
    simp [cnt,z]
  | succ h ih =>
    have f : N < prior p (i+radix m) * (radix m)^h := by
      have e : radix m * prior p i ≤ prior p (i+radix m) :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (gain v i (radix m))
      rw [pow_succ',←mul_assoc,mul_comm (prior p i)] at g
      exact g.trans_le (Nat.mul_le_mul_right _ e)
    refine (reduce (D:=D) (by omega) v g (radix m)).trans ?_
    have t : 2 * radix m * m^h ≤ radix m * m^(h+1) := by
      rw [pow_succ,←mul_assoc,mul_assoc 2,mul_comm 2]
      exact Nat.mul_le_mul_left _ a
    have q := ih f
    rw [mul_assoc 2]
    omega

#print axioms split_at
#print axioms reduce
#print axioms total_bound
end
end TP01.Printed
