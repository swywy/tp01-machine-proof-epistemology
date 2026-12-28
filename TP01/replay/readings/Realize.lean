/- Fill a layout from a CRT certificate and the same explicit
prefix-count estimate as in the public development. -/
import Sites
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range Quadratic
noncomputable section
variable {p C : ℕ → ℕ}

def leftBlock (p C : ℕ → ℕ) (i : ℕ) :=
  {x ∈ Icc (10*base i) (14*base i) | x%lengthN p (mark i)=C (mark i)%lengthN p (mark i)}

def shifted (w L c : ℕ) := L*(w/L+1)+c%L

theorem shifted_bds {L : ℕ} (u : 0<L) (w c : ℕ) :
    w ≤ shifted w L c ∧ shifted w L c ≤ w+2*L ∧ shifted w L c%L=c%L := by
  have a := Nat.mod_add_div w L
  have b := Nat.mod_lt w u
  have f := Nat.mod_lt c u
  refine ⟨?_,?_,?_⟩
  · rw [shifted,mul_add,mul_one]
    omega
  · rw [shifted,mul_add,mul_one]
    omega
  · rw [shifted,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod,Nat.mod_mod]

theorem earlier {i j : ℕ} (e : j≤ i) (p : ℕ → ℕ) : p j ∣ lengthN p i := by
  rcases lt_or_eq_of_le e with g|g
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p (Finset.mem_range.mpr g)) _
  · subst i
    exact dvd_mul_right _ _

theorem space (low : ∀ i, 0<lengthN p i) (up : ∀ i, lengthN p i ≤ 2^Q i)
    (i : ℕ) : 0<lengthN p (mark i) ∧ lengthN p (mark i) ≤ 2^Q (heightN i) ∧
      0<lengthN p (heightN i) ∧ lengthN p (heightN i) ≤ base i := by
  refine ⟨low _,(up _).trans ?_,low _,(up _).trans (Cubic.small _)⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by unfold mark heightN;omega) _)

theorem inhabited (big : ∀ i, 0< i → 4<p i)
    (q : ∀ n, C n % p n = 0 ∧ ∀ j<n, C n % p j=1)
    (low : ∀ i, 0<lengthN p i) (up : ∀ i, lengthN p i ≤ 2^Q i)
    (card : ∀ i, 4 * (base i:ℝ) / lengthN p (mark i) - 1 ≤ ((leftBlock p C i).ncard:ℝ)) :
    Nonempty Layout := by
  let l := fun i => lengthN p (heightN i)
  let x := fun i => shifted (20*base i) (l i) (C (heightN i))
  have e := space low up
  have r := fun i => shifted_bds (e i).2.2.1 (20*base i) (C (heightN i))
  have y : ∀ i j, j≤heightN i → x i % p j=C (heightN i)%p j :=
    fun i _ t => Nat.ModEq.of_dvd (earlier t p) (r i).2.2
  refine ⟨⟨p,leftBlock p C,x,l,big,?_,fun _ _ u => u.1,?_,?_,?_,
    fun i => ⟨(e i).2.2.1,(e i).2.2.2⟩,?_,?_,?_⟩⟩
  · intro i
    have t := (count_bound (e i).1 (e i).2.1).trans (card i)
    unfold volume
    exact_mod_cast t
  · intro i a u
    exact Eq.trans (Nat.ModEq.of_dvd (earlier le_rfl p) u.2) (q (mark i)).1
  · intro i a u j g
    exact Eq.trans (Nat.ModEq.of_dvd (earlier g.le p) u.2) ((q (mark i)).2 j g)
  · intro i
    have h : x i ≤ 20*base i+2*l i := (r i).2.1
    have t : l i ≤ base i := (e i).2.2.2
    exact ⟨(r i).1,by omega⟩
  · intro i
    exact (y i _ le_rfl).trans (q _).1
  · intro i j g
    exact (y i j g.le).trans ((q _).2 _ g)
  · intro i j g
    exact Nat.mod_eq_zero_of_dvd (earlier g p)

#print axioms shifted_bds
#print axioms earlier
#print axioms space
#print axioms inhabited
end
end TP01.Reading
