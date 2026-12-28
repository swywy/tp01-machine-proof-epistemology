/-
TP-01. Positivity of limsup and liminf each transports through a uniform
finite multiplicative count bound. This proof does not transfer convergence.
-/
import Frequency
set_option autoImplicit false
open Set Filter
namespace TP01.Common

def Often (Y : Set ℕ) : Prop := ∃ K : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ n < K * hit Y n

theorem ceiling_ratio (Y : Set ℕ) {c : ℝ}
    (h : ∀ᶠ n in atTop, ratio Y n ≤ c) : limsup (ratio Y) atTop ≤ c := by
  rw [limsup_eq]
  refine csInf_le ?_ ?_
  swap
  · exact h
  exact ⟨0,fun _ hx => (ratio_nn _ _).trans hx.exists.choose_spec⟩

theorem often_iff (Y : Set ℕ) : Often Y ↔ 0 < limsup (ratio Y) atTop := by
  constructor
  · rintro ⟨K,p⟩
    obtain ⟨x,_,hx⟩ := p 1
    have kp : 0 < (K:ℝ) := by
      have : K≠0 := by intro e;rw [e,zero_mul] at hx;omega
      exact_mod_cast Nat.pos_of_ne_zero this
    by_contra! le
    have bound : IsBoundedUnder (· ≤ ·) atTop (ratio Y) :=
      ⟨1,eventually_map.mpr (Eventually.of_forall (ratio_le Y))⟩
    have a : limsup (ratio Y) atTop < 1/K := le.trans_lt (by positivity)
    obtain ⟨N,h⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt a bound)
    obtain ⟨n,hn,large⟩ := p (max N 1)
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    have b := h n (le_of_max_le_left hn)
    rw [ratio,div_lt_div_iff₀ np kp,one_mul,mul_comm] at b
    have : K * hit Y n < n := by exact_mod_cast b
    omega
  · intro pos
    obtain ⟨K,kp,small⟩ := recip pos
    refine ⟨K,fun N => ?_⟩
    by_contra! h
    apply (not_le_of_gt small)
    apply ceiling_ratio
    refine eventually_atTop.mpr ⟨max N 1,fun n hn => ?_⟩
    have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [ratio,div_le_div_iff₀ np kp,one_mul,mul_comm]
    exact_mod_cast h n (le_of_max_le_left hn)

theorem bound_transports {X Y : Set ℕ} {c : ℕ}
    (h : ∀ n, hit X n ≤ c * hit Y n) :
    (0 < liminf (ratio X) atTop → 0 < liminf (ratio Y) atTop) ∧
    (0 < limsup (ratio X) atTop → 0 < limsup (ratio Y) atTop) := by
  rw [←positive_iff,←positive_iff,←often_iff,←often_iff]
  constructor
  · rintro ⟨K,N,p⟩
    refine ⟨K*c,N,fun n hn => ?_⟩
    rw [mul_assoc]
    exact (p n hn).trans (Nat.mul_le_mul_left _ (h n))
  · rintro ⟨K,p⟩
    refine ⟨K*c,fun N => ?_⟩
    obtain ⟨n,hn,q⟩ := p N
    exact ⟨n,hn,by rw [mul_assoc]; exact q.trans_le (Nat.mul_le_mul_left _ (h n))⟩

#print axioms ceiling_ratio
#print axioms often_iff
#print axioms bound_transports
end TP01.Common
