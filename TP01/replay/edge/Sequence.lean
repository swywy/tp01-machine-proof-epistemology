/- Along any required rate of prefix agreement there are witnesses
of value k+1 converging to one escaping witness, in the same cell. -/
import LocalReport
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ}

structure Fan (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ)
    (A : Cell U T F n) (s : ℕ → ℕ) where
  point : ℕ → Cell U T F n
  esc : escapes A.obj.1
  pre : ∀ k, frontEq (k+s k) A (point k)
  height : ∀ k, value (point k).obj.1=(k:ℝ)+1

variable {A : Cell U T F n} {s : ℕ → ℕ}
theorem make_fan (c : critical A.obj.1) (e : escapes A.obj.1) (s : ℕ → ℕ) :
    Nonempty (Fan U T F n A s) := by
  have h : ∀ k : ℕ, ∃ B : Cell U T F n,
      frontEq (k+s k) A B ∧ value B.obj.1=(k:ℝ)+1 := by
    intro k
    obtain ⟨B,b,u,t,l,z,_⟩ := fill_all c A.obj.2.2 e
      (show 1 ≤ (k:ℝ)+1 by simp) (n+k+s k)
    exact ⟨⟨⟨B,b.trans A.obj.2.1,u⟩,t.trans A.recorded,
      fun i p => (z i (by omega)).trans (A.front i p)⟩,
      fun i p => (z i (by omega)).symm,l⟩
  choose f r y using h
  exact ⟨⟨f,e,r,y⟩⟩

namespace Fan
variable (w : Fan U T F n A s)

theorem finite (k : ℕ) : ¬escapes (w.point k).obj.1 := by
  intro b
  have y : 0 < value (w.point k).obj.1 := by rw [w.height k]; positivity
  exact y.ne' (unbounded_zero b)

theorem differs (k : ℕ) : A≠w.point k := by
  intro t
  exact w.finite k (t ▸ w.esc)

theorem close (m : ℕ) : ∀ᶠ k in atTop,frontEq m A (w.point k) :=
  (eventually_ge_atTop m).mono fun _ t => restrict_pre (w.pre _) (t.trans (Nat.le_add_right _ _))

theorem eventual (p : ℝ) : ∀ᶠ k in atTop,target p (w.point k) := by
  obtain ⟨m,u⟩ := exists_nat_gt p
  filter_upwards [eventually_ge_atTop m] with k t
  apply below
  rw [w.height k]
  exact (u.trans_le (Nat.cast_le.mpr t)).trans (lt_add_one _)

theorem misses (k : ℕ) : ¬target ((k:ℝ)+2) (w.point k) := by
  intro t
  have q := (at_most (w.finite k) t).trans_eq (w.height k)
  linarith only [q]

def group : Set (Cell U T F n) := insert A (Set.range w.point)
def tag (B : Cell U T F n) : Option (Prop × ℝ × Prop) :=
  if B ∈ w.group then none else some (brief B)

theorem tag_center (k : ℕ) : w.tag A=w.tag (w.point k) := by
  simp [tag,group]

#print axioms make_fan
#print axioms finite
#print axioms differs
#print axioms close
#print axioms eventual
#print axioms misses
#print axioms tag_center
end Fan

end
end TP01.Size.Edge
