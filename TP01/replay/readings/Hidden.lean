/- Despite independent choices at infinitely many sites, every
tail query at every real exponent, including the boundary, agrees. -/
import Plateau
import Access
set_option autoImplicit false
open Set Filter
namespace TP01.Reading.Layout
open Thin Cubic Range Inquiry TP01.Size
noncomputable section
variable (T : Layout) (H H' : Bits) {n j : ℕ} {c : ℝ}

theorem grows_past {a : ℕ} (t : 1≤n) (w : n≤a^2) (v : (a:ℝ) < weight c n) :
    (a:ℝ)+1 < weight c (4*n) := by
  have l : (1:ℝ)≤n := by exact_mod_cast t
  have e : 1/2 < (1:ℝ)-c := by
    by_contra! u
    apply v.not_ge
    refine (Real.rpow_le_rpow_of_exponent_le l u).trans ?_
    rw [←Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_left (by positivity : 0≤(a:ℝ))).mpr (by exact_mod_cast w)
  have p : (2:ℝ) ≤ (4:ℝ)^(1-c) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) e.le)
    rw [←Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : 1 ≤ a := by
    by_contra! f
    have r : a=0 := by omega
    subst a
    simp at w
    omega
  have r : (1:ℝ) ≤ a := by exact_mod_cast b
  unfold weight at v ⊢
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  have h := mul_le_mul_of_nonneg_right p (show 0≤(n:ℝ)^(1-c) by positivity)
  linarith only [r,v,h]

theorem transmit_tail (g : tail (T.assembly H) c j) : tail (T.assembly H') c j := by
  intro n r
  by_contra! q
  have t : (cnt (T.assembly H') n:ℝ) < weight c n := lt_of_not_ge q
  have w := t.trans_le (g n r)
  obtain ⟨i,l,v⟩ := T.deficit_location H H' (Nat.cast_lt.mp w)
  obtain ⟨a,b⟩ := T.deep H' l v
  have f : (cnt (T.assembly H) (4*n):ℝ) ≤ cnt (T.assembly H') n + (1:ℝ) := by
    exact_mod_cast (prefix_mono (T.assembly H) (by omega : 4*n≤4*(n+1))).trans (T.step_once H H' l v)
  exact (grows_past a ((Nat.le_succ _).trans b) t).not_ge ((g (4*n) (by omega)).trans f)

theorem same_table : table (T.assembly H)=table (T.assembly H') := by
  apply Prod.ext
  · funext c
    change largeFor c (T.assembly H) = largeFor c (T.assembly H')
    apply propext
    rw [largeFor,largeFor,eventually_atTop,eventually_atTop]
    exact ⟨fun ⟨j,g⟩ => ⟨j,T.transmit_tail H H' g⟩,
           fun ⟨j,g⟩ => ⟨j,T.transmit_tail H' H g⟩⟩
  · funext c j
    exact propext ⟨T.transmit_tail H H',T.transmit_tail H' H⟩

theorem value_0 : value (T.assembly H)=0 := unbounded_zero (quarter (T.at_all H _ (by norm_num)))

#print axioms grows_past
#print axioms transmit_tail
#print axioms same_table
#print axioms value_0
end
end TP01.Reading.Layout
