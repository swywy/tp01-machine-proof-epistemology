/- TP-01. Analytic answers, avoiding any claim settling the upper case. -/
import Band125
import Translate125
import SignTransfer
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Powers125
open Gap Common

theorem positivity_equiv (s : ℕ) :
    (0 < liminf (ratio (S 0)) atTop ↔ 0 < liminf (ratio (S s)) atTop) ∧
    (0 < limsup (ratio (S 0)) atTop ↔ 0 < limsup (ratio (S s)) atTop) := by
  have f := bound_transports (fun n => (sandwich s n).2)
  have z : ∀ n, hit (S s) n ≤ 1 * hit (S 0) n := by
    intro n
    rw [one_mul]
    exact (sandwich s n).1
  have g := bound_transports z
  exact ⟨⟨f.1,g.1⟩,⟨f.2,g.2⟩⟩

theorem zero_lower (s : ℕ) : liminf (ratio (S s)) atTop = 0 :=
  (zero_iff _).mp (sparse_every_start s)

theorem alternative_natural (s : ℕ) :
    ¬ ∃ a : ℝ, 0 < a ∧ Tendsto (ratio (S s)) atTop (𝓝 a) := by
  rintro ⟨a,ha,h⟩
  have low := pos_limit ha h
  rw [zero_lower] at low
  exact lt_irrefl _ low

theorem digit_zero :
    liminf (ratio ({x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0,1}} +
      {x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0,1}})) atTop = 0 := by
  rw [←digits_sum]
  exact zero_lower 0

#print axioms positivity_equiv
#print axioms zero_lower
#print axioms alternative_natural
#print axioms digit_zero
end TP01.Powers125
