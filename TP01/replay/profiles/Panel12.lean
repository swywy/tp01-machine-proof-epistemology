/- A common original witness yields coherent local examples. All local
examples are subsets of it, and their prefix counts are ordered.
A small enough parameter reproduces any prescribed finite input prefix. -/
import Profile12
set_option autoImplicit false
open Set Filter
namespace TP01.Range
open Thin Cubic
noncomputable section
variable {A : Set ℕ} {q b c : ℝ} {n : ℕ}

def slice (A : Set ℕ) (q : ℝ) := select A (demand (weight q) 2)
def clamp (c : ℝ) := min c (1/2)
def reply (A : Set ℕ) (c : ℝ) := slice A (clamp c)

theorem clamp_pos (p : 0<c) : 0<clamp c := lt_min p (by norm_num)
theorem clamp_lt (c : ℝ) : clamp c < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)

theorem slice_value (v : allExponents A) (p : 0<q) (t : q<1) :
    liminf (rel (slice A q) (weight q)) atTop = 2 :=
  exact_liminf (weight_grows t) (weight_mono t) (by norm_num)
    ((dominates (half_lt_self p) (v _ (half_pos p))).eventually_ge_atTop _)

theorem reply_ok (a : P A) (v : allExponents A) (p : 0<c) :
    reply A c ⊆ A ∧ P (reply A c) ∧ largeFor c (reply A c) ∧
      (∀ b, largeFor b (reply A c) ↔ clamp c ≤ b) := by
  have x := slice_value v (clamp_pos p) (clamp_lt c)
  have s : reply A c ⊆ A := subset _ _
  have l : 0 < liminf (rel (reply A c) (weight (clamp c))) atTop :=
    (by norm_num : (0:ℝ)<2).trans_eq x.symm
  have m := infinite (weight_grows (clamp_lt c)) (eventual_of_real l)
  exact ⟨s,hereditary a s m,(closed_cut x c).mpr (min_le_left _ _),closed_cut x⟩

theorem cnt_upper (A : Set ℕ) (n : ℕ) : cnt A n ≤ n := by
  induction n with
  | zero => rw [cnt_zero]
  | succ n ih => rw [cnt_step]; split <;> omega

theorem demand_order (h : b≤q) (n : ℕ) :
    demand (weight q) 2 n ≤ demand (weight b) 2 n ∨ n=0 := by
  by_cases e : n=0
  · exact .inr e
  have r : (1:ℝ)≤n := by exact_mod_cast (show 1 ≤ n by omega)
  exact .inl (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le r (sub_le_sub_left h _)) (by norm_num : (0:ℝ)≤2)))

theorem ordered_counts (A : Set ℕ) (h : b≤q) (t : q<1) (n : ℕ) :
    cnt (slice A q) n ≤ cnt (slice A b) n := by
  apply least (mono_demand (weight_mono t) (by norm_num)) (subset _ _)
  intro m
  rcases demand_order h m with u|rfl
  · exact (min_le_min le_rfl u).trans
      (quota A (mono_demand (weight_mono (h.trans_lt t)) (by norm_num)) m)
  · simp only [cnt_zero, min_eq_left (Nat.zero_le _), le_refl]

theorem power_self (k : ℕ) : k ≤ 2^(k+1) := by
  have : k+1 ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  rw [pow_succ]
  omega

theorem enough {k : ℕ} (p : 0<k) (h : q ≤ ((k:ℝ)+1)⁻¹) :
    k ≤ demand (weight q) 2 k := by
  have v : (1:ℝ) ≤ k := by exact_mod_cast p
  have z : (0:ℝ) < k := by exact_mod_cast p
  have d : (k:ℝ)^q ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le v h).trans ?_
    apply (Real.rpow_inv_le_iff_of_pos z.le (by norm_num : (0:ℝ)≤2) (by positivity)).mpr
    rw [←Nat.cast_add_one,Real.rpow_natCast]
    exact_mod_cast power_self k
  have r := mul_le_mul_of_nonneg_right d (Real.rpow_nonneg z.le (1-q))
  rw [←Real.rpow_add z, show q+(1-q) = 1 by ring, Real.rpow_one] at r
  exact Nat.le_floor r

theorem agrees (A : Set ℕ) (h : c ≤ ((n:ℝ)+1)⁻¹) :
    ∀ k ≤ n, k ∈ reply A c ↔ k ∈ A := by
  intro k hk
  have e : clamp c ≤ ((k:ℝ)+1)⁻¹ := by
    refine ((min_le_left c (1/2)).trans h).trans ?_
    have g : (k:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hk 1
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) g
  have z : drop A (demand (weight (clamp c)) 2) k = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (low A _ (le_refl k)).trans ?_
    unfold held
    rcases eq_zero_or_pos k with u|u
    · simp only [u,cnt_zero,Nat.zero_sub,le_refl]
    · exact Nat.sub_eq_zero_of_le ((cnt_upper _ _).trans (enough u e)) |>.le
  have g := Thin.increasing A (demand (weight (clamp c)) 2) (Nat.sub_le k 1)
  exact ⟨fun t => t.1,fun t => ⟨t,Nat.le_antisymm g (z.trans_le (Nat.zero_le _))⟩⟩

#print axioms clamp_pos
#print axioms clamp_lt
#print axioms slice_value
#print axioms reply_ok
#print axioms cnt_upper
#print axioms demand_order
#print axioms ordered_counts
#print axioms power_self
#print axioms enough
#print axioms agrees
end
end TP01.Range
