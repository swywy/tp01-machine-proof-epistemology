/- The quantifier order of APN #12(ii) suffices. Choose the one exponent
c = 1/4. The witness obtained then fails #12(i)'s real-valued test,
and its selected subset passes it with any prescribed positive value. -/
import Transfer12
import RealPos
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open Set Filter
namespace TP01.Thin

def largeFor (c : ℝ) (A : Set ℕ) :=
  ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1-c) ≤ (cnt A n : ℝ)

def answerB :=
  ¬∃ c > (0 : ℝ), ∀ A : Set ℕ, P A →
    {n : ℕ | (cnt A n : ℝ) < (n : ℝ) ^ (1-c)}.Infinite

theorem orderB : answerB ↔ ∀ c : ℝ, 0 < c → ∃ A, P A ∧ largeFor c A := by
  constructor
  · intro h c hc
    by_contra no
    apply h
    refine ⟨c,hc,fun A p e => no ⟨A,p,?_⟩⟩
    obtain ⟨m,t⟩ := e.bddAbove
    refine (eventually_gt_atTop m).mono fun n v => le_of_not_gt fun u => ?_
    exact v.not_ge (t u)
  · rintro h ⟨c,u,v⟩
    obtain ⟨A,p,g⟩ := h c u
    obtain ⟨N,t⟩ := eventually_atTop.mp g
    apply v A p
    exact (finite_Iio N).subset (fun n w => lt_of_not_ge fun y => (t n y).not_gt w)

theorem quarter {A : Set ℕ} (h : largeFor (1/4) A) :
    Tendsto (rel A root) atTop atTop := by
  have b : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (y := (1/4:ℝ)) (by norm_num)).comp tendsto_natCast_atTop_atTop
  apply divergence_of_growth b
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n u v
  have np : (0:ℝ) < n := by exact_mod_cast v
  rw [root, Real.sqrt_eq_rpow, ←Real.rpow_add np,
      show (1/4:ℝ)+1/2=1-1/4 by norm_num]
  exact u

theorem transform (h : answerB) :
    ∃ A, P A ∧ largeFor (1/4) A ∧ ample A root ∧ ¬finitePos A root ∧
      ∀ d > (0:ℝ), ∃ B ⊆ A, B ≠ A ∧ P B ∧ liminf (rel B root) atTop=d := by
  obtain ⟨A,p,g⟩ := orderB.mp h _ (by norm_num : (0 : ℝ)<1/4)
  exact ⟨A,p,g,same_or_changed p (quarter g)⟩

theorem transferB (h : answerB) : ∃ B, P B ∧ finitePos B root := by
  obtain ⟨A,_,_,_,_,t⟩ := transform h
  obtain ⟨B,_,_,p,g⟩ := t 1 one_pos
  exact ⟨B,p,one_pos.trans_eq g.symm⟩

#print axioms orderB
#print axioms quarter
#print axioms transform
#print axioms transferB
end TP01.Thin
