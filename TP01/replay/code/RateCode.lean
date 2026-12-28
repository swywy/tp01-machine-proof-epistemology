/- Exact comparison at any rational exponent c=a/(b+1) with c≥0.
Negative exponents c have no successful tail at a critical table.
Handle n=0 explicitly: Lean defines 0^0=1 and 0^r=0 if r≠0. -/
import BasePR
set_option autoImplicit false
open Set Filter
namespace TP01.Effective
open Thin Range Inquiry Size Primrec
noncomputable section

abbrev RatIndex := ℕ × ℕ
def rate (i : RatIndex) : ℝ := (i.1:ℝ) / (i.2+1:ℕ)
def pass (i : RatIndex) (n m : ℕ) :=
  (n=0 ∧ i.1≠i.2+1) ∨ (0<n ∧ n^(i.2+1-i.1) ≤ m^(i.2+1))

theorem at_zero (i : RatIndex) :
    weight (rate i) 0 ≤ (0:ℝ) ↔ i.1≠i.2+1 := by
  have t : (0:ℝ)<(i.2+1:ℕ) := by positivity
  have r : 1-rate i=0 ↔ i.1=i.2+1 := by
    rw [sub_eq_zero,eq_comm,rate,div_eq_iff t.ne',one_mul]
    exact_mod_cast Iff.rfl
  unfold weight
  rw [Nat.cast_zero]
  by_cases v : i.1=i.2+1
  · rw [r.mpr v,Real.rpow_zero]
    simp [v]
  · rw [Real.zero_rpow (mt r.mp v)]
    exact iff_of_true le_rfl v

theorem at_pos (i : RatIndex) {n : ℕ} (h : 0<n) (m : ℕ) :
    weight (rate i) n ≤ (m:ℝ) ↔ n^(i.2+1-i.1) ≤ m^(i.2+1) := by
  have t : (0:ℝ)<(i.2+1:ℕ) := by positivity
  have u : (0:ℝ)<n := by exact_mod_cast h
  have o : (1:ℝ)≤n := by exact_mod_cast h
  have p : (0:ℝ)<weight (rate i) n := Real.rpow_pos_of_pos u _
  rcases le_total i.1 (i.2+1) with v|v
  · have r : (1-rate i)*((i.2+1:ℕ):ℝ) = ((i.2+1-i.1:ℕ):ℝ) := by
      rw [Nat.cast_sub v,rate,sub_mul,one_mul,div_mul_cancel₀ _ t.ne']
    rw [←pow_le_pow_iff_left₀ p.le (Nat.cast_nonneg m) (Nat.succ_ne_zero i.2)]
    rw [weight,←Real.rpow_mul_natCast u.le,r,Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  · have r : 1 ≤ rate i := (one_le_div t).mpr (by exact_mod_cast v)
    have w : weight (rate i) n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos o (sub_nonpos.mpr r)
    rw [Nat.sub_eq_zero_of_le v,pow_zero]
    cases m with
    | zero => simp [p.not_ge]
    | succ m =>
      exact iff_of_true (w.trans (by exact_mod_cast (show 1≤m+1 by omega)))
        (Nat.pow_pos (by omega))

theorem pass_correct (A : Set ℕ) (i : RatIndex) (n : ℕ) :
    meets A (rate i) n ↔ pass i n (cnt A n) := by
  cases n with
  | zero => simp [meets,cnt_zero,pass,at_zero]
  | succ n => simp only [meets,pass,Nat.succ_ne_zero,false_and,false_or,
      Nat.succ_pos,and_iff_right,at_pos i (Nat.succ_pos n)]

theorem rate_cut (i : RatIndex) : 1/2 ≤ rate i ↔ i.2+1≤2*i.1 := by
  rw [rate,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
  exact_mod_cast Iff.rfl

theorem cut_pr : PrimrecPred fun i => 1/2 ≤ rate i :=
  (nat_le.comp (succ.comp snd) (nat_mul.comp (const 2) fst)).of_eq fun i => (rate_cut i).symm

theorem pass_pr : PrimrecPred fun p : RatIndex × ℕ × ℕ => pass p.1 p.2.1 p.2.2 := by
  have a : Primrec (fun p : RatIndex × ℕ × ℕ => p.1.1) := fst.comp fst
  have b : Primrec (fun p : RatIndex × ℕ × ℕ => p.1.2+1) := succ.comp (snd.comp fst)
  have n : Primrec (fun p : RatIndex × ℕ × ℕ => p.2.1) := fst.comp snd
  have m : Primrec (fun p : RatIndex × ℕ × ℕ => p.2.2) := snd.comp snd
  exact ((Primrec.eq.comp n (const 0)).and (Primrec.eq.comp a b).not).or
    ((nat_lt.comp (const 0) n).and (nat_le.comp (pow_pr.comp n (nat_sub.comp b a))
      (pow_pr.comp m b)))

#print axioms at_zero
#print axioms at_pos
#print axioms pass_correct
#print axioms rate_cut
#print axioms cut_pr
#print axioms pass_pr
end
end TP01.Effective
