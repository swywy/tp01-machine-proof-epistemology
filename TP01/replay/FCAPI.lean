/-
TP01. Final signatures under the pinned FormalConjectures definitions.
This file imports the definitions and utilities, not the problem files.
-/
import FormalConjectures.Util.ProblemImports
import ProfileX
import AnalyticW
import Analytic125
-- Local bridge theorems are not entries in the Formal Conjectures catalogue.
set_option linter.style.copyright false
set_option linter.style.category_attribute false
set_option linter.style.ams_attribute false
set_option autoImplicit false
open Set Filter
open scoped Pointwise Topology
namespace TP01.Interfaces

theorem partial_eq (Y : Set ℕ) :
    (fun n : ℕ => Set.partialDensity Y Set.univ n) = Common.ratio Y := by
  funext n
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  rfl

theorem lower (Y : Set ℕ) : Y.lowerDensity = liminf (Common.ratio Y) atTop := by
  rw [Set.lowerDensity, partial_eq]

theorem upper (Y : Set ℕ) : Y.upperDensity = limsup (Common.ratio Y) atTop := by
  rw [Set.upperDensity, partial_eq]

theorem natural (Y : Set ℕ) (a : ℝ) :
    Y.HasDensity a ↔ Tendsto (Common.ratio Y) atTop (𝓝 a) := by
  rw [Set.HasDensity, partial_eq]

theorem positive (Y : Set ℕ) : Y.HasPosDensity ↔ Exact.natural_pos Y := by
  simp only [Set.HasPosDensity,Exact.natural_pos,natural]

theorem common_W :
    ∃ A : Set ℕ, (A+A).HasDensity 1 ∧ ∀ T O : Set ℕ, A=T∪O → Disjoint T O →
      (T+T).lowerDensity = 0 ∨ (O+O).lowerDensity = 0 := by
  obtain ⟨A,h,g⟩ := Common.common_limits
  refine ⟨A,(natural _ _).mpr h,fun T O e d => ?_⟩
  rw [lower,lower]
  exact g T O e d

def Both (Y : Set ℕ) : Prop := Y.lowerDensity=0 ∧ Y.upperDensity=1

theorem both (Y : Set ℕ) : Both Y ↔ Exact.Osc Y := by
  rw [Both,lower,upper]
  rfl

/-- A named set, defined in the TP01 namespace by the stage generator.
It is distinct in provenance and construction from Erdos741.CounterexampleA. -/
abbrev X : Set ℕ := TP01.Exact.CounterexampleA

theorem X_selfsum : X+X = (Set.univ : Set ℕ) := Exact.whole

theorem X_forces_zero (T O : Set ℕ) (t : T ⊆ X) (o : O ⊆ X) (d : Disjoint T O) :
    (T+T).lowerDensity=0 ∨ (O+O).lowerDensity=0 := by
  rw [lower,lower]
  exact (Exact.fixed_colour t o d).imp (Common.zero_iff _).mp (Common.zero_iff _).mp

theorem X_partition (T O : Set ℕ) (e : X = T ∪ O) (d : Disjoint T O) :
    (T+T).lowerDensity=0 ∨ (O+O).lowerDensity=0 := by
  exact X_forces_zero T O (e.symm ▸ Set.subset_union_left) (e.symm ▸ Set.subset_union_right) d

theorem X_oscillates : Both X := (both X).mpr Exact.basis_osc

#print X
#print axioms X
#check X_selfsum
#print axioms X_selfsum
#check X_forces_zero
#print axioms X_forces_zero
#check X_partition
#print axioms X_partition
#check X_oscillates
#print axioms X_oscillates

theorem common_X :
    ∃ A T O : Set ℕ, A+A=univ ∧ Both A ∧
      A=T ∪ O ∧ Disjoint T O ∧ Both (T+T) ∧ Both (O+O) ∧
      ∀ U V : Set ℕ, U ⊆ A → V ⊆ A → Disjoint U V →
        (U+U).lowerDensity=0 ∨ (V+V).lowerDensity=0 := by
  obtain ⟨A,T,O,a,p,u,d,t,o,g⟩ := Exact.controlled_example
  refine ⟨A,T,O,a,(both _).mpr p,u,d,(both _).mpr t,(both _).mpr o,fun U V su sv h => ?_⟩
  rw [lower,lower]
  exact g U V su sv h

theorem versions_X :
    ∃ A : Set ℕ, A+A=univ ∧ (A+A).HasPosDensity ∧
      0 < (A+A).lowerDensity ∧ IsAddBasisOfOrder (A ∪ {0}) 2 ∧
      ∀ T O : Set ℕ, A=T ∪ O → Disjoint T O →
        (¬ ((T+T).HasPosDensity ∧ (O+O).HasPosDensity)) ∧
        (¬ (0 < (T+T).lowerDensity ∧ 0 < (O+O).lowerDensity)) ∧
        (¬ (IsSyndetic (T+T) ∧ IsSyndetic (O+O))) := by
  obtain ⟨A,a,p,u,g⟩ := Exact.simultaneous
  refine ⟨A,a,(positive _).mpr p,by rwa [lower],?_,fun T O e d => ?_⟩
  · change ∀ n : ℕ, n ∈ 2 • (A ∪ {0})
    rw [two_smul]
    intro n
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp (show n ∈ A + A by rw [a]; exact Set.mem_univ n)
    exact Set.add_mem_add (Or.inl hx) (Or.inl hy)
  · rw [positive,positive,lower,lower]
    exact g T O e d

theorem lower_125 (s : ℕ) :
    ({x | Gap.Powers 3 s x} + {x | Gap.Powers 4 s x} : Set ℕ).lowerDensity = 0 := by
  rw [←Powers125.sums_eq,lower]
  exact Powers125.zero_lower s

theorem natural_125 (s : ℕ) :
    ¬ ({x | Gap.Powers 3 s x} + {x | Gap.Powers 4 s x} : Set ℕ).HasPosDensity := by
  rw [←Powers125.sums_eq,positive]
  exact Powers125.natural_answer s

theorem digits_125 :
    ({x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0,1}} +
     {x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0,1}} : Set ℕ).lowerDensity = 0 := by
  rw [lower]
  exact Powers125.digit_zero

theorem transfer_125 (s : ℕ) :
    (0 < (Powers125.S 0).lowerDensity ↔ 0 < (Powers125.S s).lowerDensity) ∧
    (0 < (Powers125.S 0).upperDensity ↔ 0 < (Powers125.S s).upperDensity) := by
  simp only [lower,upper]
  exact Powers125.positivity_equiv s

#print axioms partial_eq
#print axioms lower
#print axioms upper
#print axioms natural
#print axioms positive
#check common_W
#print axioms common_W
#check common_X
#print axioms common_X
#check versions_X
#print axioms versions_X
#check lower_125
#print axioms lower_125
#check natural_125
#print axioms natural_125
#check digits_125
#print axioms digits_125
#check transfer_125
#print axioms transfer_125
end TP01.Interfaces
