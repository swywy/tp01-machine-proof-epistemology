/- A layout has one populous interval then a pair of points.
Within each pair the second point is the only choice. -/
import Steps
import Quadratic
import Envelope
import Endpoints
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range Quadratic
noncomputable section
open scoped Classical

def mark (i : ℕ) := 2*i+1

structure Layout where
  p : ℕ → ℕ
  D : ℕ → Set ℕ
  x : ℕ → ℕ
  l : ℕ → ℕ
  gt : ∀ n, 0<n → 4<p n
  dense : ∀ i, volume i ≤ (D i).ncard
  box : ∀ i a, a∈D i → 10*base i≤a ∧ a≤14*base i
  at_D : ∀ i a, a∈D i → a % p (mark i)=0
  prior_D : ∀ i a, a∈D i → ∀ j<mark i, a % p j=1
  place : ∀ i, 20*base i ≤ x i ∧ x i ≤ 22*base i
  step : ∀ i, 1≤l i ∧ l i≤base i
  at_x : ∀ i, x i % p (heightN i)=0
  prior_x : ∀ i j, j<heightN i → x i % p j=1
  step_zero : ∀ i j, j≤heightN i → l i % p j=0

abbrev Bits := ℕ → Prop

namespace Layout
variable (T : Layout) (H : Bits)

def y (i : ℕ) : ℕ := if H i then 2*T.x i else T.x i + T.l i
def stub (i : ℕ) : Set ℕ := {T.x i,T.y H i}
def fixed : Set ℕ := {a | ∃ i, a∈T.D i ∨ a=T.x i}
def assembly : Set ℕ := T.fixed ∪ (Set.range (T.y H))
def branch (i : ℕ) (b : Bool) := if b then T.stub H i else T.D i
def key (i : ℕ) (b : Bool) := if b then heightN i else mark i

theorem inputs {a : ℕ} :
    a ∈ T.assembly H ↔ ∃ i b, a ∈ T.branch H i b := by
  constructor
  · rintro (⟨i,w|rfl⟩|⟨i,rfl⟩)
    · exact ⟨i,false,w⟩
    · exact ⟨i,true,by simp [branch,stub]⟩
    · exact ⟨i,true,by simp [branch,stub]⟩
  · rintro ⟨i,b,u⟩
    cases b
    · exact .inl ⟨i,.inl u⟩
    · simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff] at u
      rcases u with rfl|rfl
      · exact .inl ⟨i,.inr rfl⟩
      · exact .inr ⟨i,rfl⟩

theorem ybounds (i : ℕ) : T.x i < T.y H i ∧ 20*base i ≤ T.y H i ∧
    T.y H i ≤ 44*base i := by
  have w := T.place i
  have v := T.step i
  unfold y
  split <;> omega

theorem package (i : ℕ) (b : Bool) {a : ℕ} (u : a∈T.branch H i b) :
    10*base i ≤ a ∧ a ≤ 44*base i := by
  cases b
  · have t := T.box _ _ u
    omega
  · simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff] at u
    have w := T.ybounds H i
    have t := T.place i
    omega

theorem positive {a : ℕ} (u : a ∈ T.assembly H) : 0<a := by
  obtain ⟨i,b,t⟩ := (T.inputs H).mp u
  have w := T.package H _ _ t
  have g := bpos i
  omega

theorem at_all : allExponents (T.assembly H) := by
  intro c hc
  let d := min c 1
  have u : 0<d := lt_min hc one_pos
  obtain ⟨k,v⟩ := exists_nat_gt (32/d)
  have q : StrictMono (fun i => 14*base i) :=
    fun _ _ g => Nat.mul_lt_mul_of_pos_left (base_increases g) (by decide)
  apply eventually_atTop.mpr
  refine ⟨14*base k,fun n e => ?_⟩
  obtain ⟨i,j,r,t⟩ := Quadratic.bracket _ q e
  have a : 32 ≤ (2*(i:ℝ)+4)*d := by
    apply (div_le_iff₀ u).mp
    have w : (k:ℝ)≤ i := by exact_mod_cast j
    linarith only [w,v,Nat.cast_nonneg (α:=ℝ) i]
  have l : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by have := bpos i;omega)
  have z : T.D i ⊆ T.assembly H ∩ Icc 1 n := by
    intro m hm
    have b := T.box i m hm
    have o := bpos i
    exact ⟨.inl ⟨_,.inl hm⟩,by omega,by omega⟩
  have b : volume i ≤ cnt (T.assembly H) n :=
    (T.dense i).trans (Set.ncard_le_ncard z ((finite_Icc _ _).inter_of_right _))
  have f : (n:ℝ) ≤ 14 * (base (i+1):ℝ) := by exact_mod_cast t.le
  refine (Real.rpow_le_rpow_of_exponent_le l (sub_le_sub_left (min_le_left c 1) 1)).trans ?_
  refine (Real.rpow_le_rpow (by positivity) f (sub_nonneg.mpr (min_le_right c 1))).trans ?_
  exact (ranges u (min_le_right _ _) a).trans (Nat.cast_le.mpr b)

#print axioms inputs
#print axioms ybounds
#print axioms package
#print axioms positive
#print axioms at_all
end Layout
end
end TP01.Reading
