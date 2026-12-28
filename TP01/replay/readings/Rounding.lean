/- Robust to the choice of open/closed endpoint even at each
integer separately. This is additional information beyond the
natural-index power table. -/
import Hidden
set_option autoImplicit false
open Set Filter
namespace TP01.Reading
open Thin Cubic Range Inquiry TP01.Size
noncomputable section

def rounding (ρ : ℝ → ℕ) := ∀ x : ℝ, 0≤x → (ρ x:ℝ) ≤ x ∧ x ≤ (ρ x:ℝ)+1
def continuousTail (A : Set ℕ) (ρ : ℝ → ℕ) (c s : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → s ≤ x → x^(1-c) ≤ (cnt A (ρ x):ℝ)
def opened (x : ℝ) := ⌈x⌉₊-1
def closed (x : ℝ) := ⌊x⌋₊

theorem opened_bound : rounding opened := by
  intro x u
  have a := Nat.le_ceil x
  have b := Nat.ceil_lt_add_one u
  by_cases g : 1 ≤ ⌈x⌉₊
  · rw [opened,Nat.cast_sub g,Nat.cast_one]
    constructor <;> linarith only [a,b]
  · have z : ⌈x⌉₊=0 := by omega
    rw [z,Nat.cast_zero] at a
    simp only [opened,z,Nat.zero_sub,Nat.cast_zero]
    exact ⟨u,by linarith only [a]⟩

theorem closed_bound : rounding closed :=
  fun x v => ⟨Nat.floor_le v,(Nat.lt_floor_add_one x).le⟩

theorem endpoint_count (A : Set ℕ) (x : ℝ) :
    (before A x).ncard = cnt A (opened x) := by
  have e : before A x=A ∩ Icc 1 (opened x) := by
    ext i
    constructor
    · rintro ⟨t,g,h⟩
      have := Nat.lt_ceil.mpr h
      exact ⟨t,g,by unfold opened; omega⟩
    · rintro ⟨t,g,h⟩
      unfold opened at h
      exact ⟨t,g,Nat.lt_ceil.mp (by omega)⟩
  exact congrArg Set.ncard e

theorem exceed {x c : ℝ} {a : ℕ} (t : 1≤x) (w : x≤(a:ℝ)^2) (v : (a:ℝ)<x^(1-c)) :
    (a:ℝ)+1 < (4*x)^(1-c) := by
  have e : 1/2 < (1:ℝ)-c := by
    by_contra! u
    apply v.not_ge
    refine (Real.rpow_le_rpow_of_exponent_le t u).trans ?_
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by positivity : 0≤(a:ℝ))).mpr w
  have p : (2:ℝ) ≤ (4:ℝ)^(1-c) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) e.le)
    rw [←Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have r : (1:ℝ)≤a := by nlinarith [Nat.cast_nonneg (α:=ℝ) a]
  rw [Real.mul_rpow (by norm_num) (by linarith only [t])]
  have h := mul_le_mul_of_nonneg_right p (show 0≤x^(1-c) by positivity)
  linarith only [r,v,h]

namespace Layout
variable (T : Layout) (H H' : Bits)

theorem fine {ρ : ℝ → ℕ} (q : rounding ρ) {c s : ℝ}
    (h : continuousTail (T.assembly H) ρ c s) :
    continuousTail (T.assembly H') ρ c s := by
  intro x u l
  by_contra! t
  have w := t.trans_le (h _ u l)
  obtain ⟨i,r,v⟩ := T.deficit_location H H' (Nat.cast_lt.mp w)
  obtain ⟨a,b⟩ := T.deep H' r v
  have j := q x u
  have d : 1≤x := (show (1:ℝ)≤ρ x by exact_mod_cast a).trans j.1
  have f : x≤(cnt (T.assembly H') (ρ x):ℝ)^2 := j.2.trans (by exact_mod_cast b)
  have y : 0≤4*x := by positivity
  have g : ρ (4*x) ≤ 4*(ρ x+1) := by
    exact_mod_cast (show (ρ (4*x):ℝ) ≤ 4*((ρ x:ℝ)+1) by linarith only [(q (4*x) y).1,j.2])
  have k : (cnt (T.assembly H) (ρ (4*x)):ℝ) ≤ cnt (T.assembly H') (ρ x) + (1:ℝ) := by
    exact_mod_cast (prefix_mono (T.assembly H) g).trans (T.step_once H H' r v)
  exact (exceed d f t).not_ge ((h (4*x) y (by linarith only [u,l])).trans k)

theorem any_rounding {ρ : ℝ → ℕ} (q : rounding ρ) :
    continuousTail (T.assembly H) ρ = continuousTail (T.assembly H') ρ :=
  funext fun _ => funext fun _ => propext ⟨T.fine H H' q,T.fine H' H q⟩

#print axioms opened_bound
#print axioms closed_bound
#print axioms endpoint_count
#print axioms exceed
#print axioms fine
#print axioms any_rounding
end Layout
end
end TP01.Reading
