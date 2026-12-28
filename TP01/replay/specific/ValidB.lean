/- The same public interface and even the same valid radii allow
opposite answers to re-use. Keep both paths external to Prop. -/
import RepeatedB
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedB
open Quadratic Reading Selector
open Thin (root largeFor ample finitePos)
open Cubic (allExponents uniform_implies_good_size)
noncomputable section
open scoped Classical

def phase (c : ℝ) := min c (1/2)
theorem phase_ok {c : ℝ} (h : 0<c) :
    0 < phase c ∧ phase c < 1 ∧ 3 ≤ (parameter c:ℝ)*phase c := by
  have y : 0 < phase c := lt_min h (by norm_num)
  have e : 3 ≤ ((Nat.ceil (3/phase c)):ℝ)*phase c := (div_le_iff₀ y).mp (Nat.le_ceil _)
  refine ⟨y,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  change 3 ≤ ((Nat.ceil (3/phase c)+1:ℕ):ℝ)*phase c
  push_cast
  linarith only [e,y]

theorem valid {c : ℝ} (h : 0<c) {p} (v : Limits p) :
    ValidMSeq (phase c) p (radius (parameter c)) := by
  let a := parameter c
  have g : 4≤a := (integer_size h).1
  have g2 : 2≤a := by omega
  refine ⟨?_,fun _ => separation g2 (Nat.lt_succ_self _),?_,?_⟩
  · have r : 7 ≤ expN a 0 := by
      have b : 2 ≤ 2*a := by omega
      have := Nat.mul_le_mul g (Nat.pow_le_pow_left b 2)
      rw [expN,zero_add]
      omega
    exact (show 100 ≤ (2:ℕ)^7 by decide).trans (Nat.pow_le_pow_right (by decide) r)
  · intro n
    change lengthN p n ≤ 4 * radius a n
    have := v.fits g2 n
    omega
  intro n
  let m := n+2*a
  obtain ⟨b,s,f⟩ := phase_ok h
  have w := exponent_bound (phase c) a m b s f (by
    unfold m;push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) n]) (by exact_mod_cast g)
  have x : ((expN a (n+1):ℝ)+4)*(1-phase c) ≤ (expN a n:ℝ) - ((m^2:ℕ):ℝ) := by
    unfold expN
    unfold m at *
    push_cast at w ⊢
    linarith only [w]
  have l : lengthN p n ≤ 2^(m^2) := by
    have r : n+2 ≤ m := by unfold m;omega
    exact (P_n_bound p v.bound n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left r _))
  have y : (14*radius a (n+1):ℝ) ≤ (2:ℝ)^(expN a (n+1)+4) := by
    rw [pow_add,radius,Nat.cast_pow,Nat.cast_ofNat,mul_comm 14]
    gcongr
    norm_num
  have d : (14*radius a (n+1):ℝ)^(1-phase c) ≤ ratio a p n := by
    refine (Real.rpow_le_rpow (by positivity) y (sub_nonneg.mpr s.le)).trans ?_
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    push_cast
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) x).trans ?_
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_natCast,
        ratio,radius,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast v.mod_pos n) (by exact_mod_cast l)
  refine d.trans ?_
  have r := v.unit g2 n
  change ratio a p n ≤ 4 * (radius a n:ℝ)/lengthN p n - 1
  rw [mul_div_assoc]
  unfold ratio at *
  linarith only [r]

def residues (p : ℕ → ℕ) (v : primeSpec p) (n : ℕ) : ℕ :=
  Nat.find (sarkozy_CRT_single p v.2.2.1 v.2.1 n)

theorem residues_fit (p) (v : primeSpec p) : congruent p (residues p v) :=
  fun n => Nat.find_spec (sarkozy_CRT_single p v.2.2.1 v.2.1 n)

def witness (c : ℝ) (p) (v : primeSpec p) :=
  total (parameter c) p (residues p v)

def stage (c : ℝ) (p) (v : primeSpec p) :=
  ValidMSeq (phase c) p (radius (parameter c)) ∧
  IsGoodSarkozySeq (block (parameter c) p (residues p v)) p (phase c) ∧
  strict (witness c p v) ∧ (∀ x∈witness c p v, 0<x) ∧ largeFor c (witness c p v)

theorem stage_valid {c} (h : 0<c) {p} (v : primeSpec p) : stage c p v := by
  have b := valid h v.limits
  have t : 2 ≤ parameter c := (show 2≤4 by decide).trans (integer_size h).1
  have r := measured t v.limits (residues p v)
  have d : largeFor (phase c) (witness c p v) := by
    have inc : StrictMono (fun n => 14*radius (parameter c) n) :=
      fun _ _ l => Nat.mul_lt_mul_of_pos_left (strict_radius t l) (by decide)
    unfold largeFor
    filter_upwards [eventually_ge_atTop (14*radius (parameter c) 0)] with N e
    obtain ⟨n,_,u,w⟩ := Quadratic.bracket _ inc e
    have lowerN := rad_pos (parameter c) n
    have incB : block (parameter c) p (residues p v) n ⊆ witness c p v ∩ Icc 1 N := by
      intro x a
      exact ⟨mem_iUnion_of_mem n a,by have := a.1.1;omega,a.1.2.trans u⟩
    have y := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) N)
      (show (N:ℝ) ≤ 14*radius (parameter c) (n+1) by exact_mod_cast w.le)
      (sub_nonneg.mpr (phase_ok h).2.1.le)
    exact y.trans ((b.2.2.2 n).trans ((r n).trans
      (Nat.cast_le.mpr (Set.ncard_le_ncard incB ((finite_Icc _ _).inter_of_right _)))))
  have f : (witness c p v).Infinite :=
    Thin.infinite (Range.weight_grows (phase_ok h).2.1)
      ⟨1,one_pos,Range.lower_test.mp d⟩
  have w := assemble t v.limits (residues_fit p v) d f
  exact ⟨b,w.1,w.2.1,w.2.2,Range.up (min_le_left _ _) d⟩

theorem two {c} (h : 0<c) :
    stage c slow slow_spec ∧ stage c Effective.topPrime top_spec ∧
    allExponents (witness c slow slow_spec) ∧ ¬allExponents (witness c Effective.topPrime top_spec) := by
  have t : 2 ≤ parameter c := (show 2≤4 by decide).trans (integer_size h).1
  exact ⟨stage_valid h _,stage_valid h _,(odd_case t (residues_fit _ slow_spec)).2.2.1,
    (dyadic_case h top_spec rich (residues_fit _ top_spec)).2.2.2.1⟩

theorem no_decoder {c} (h : 0<c) :
    ¬∃ F : (∃ p, primeSpec p) → Prop,
      ∀ p (v : primeSpec p), F ⟨p,v⟩ ↔ allExponents (witness c p v) := by
  obtain ⟨_,_,u,w⟩ := two h
  rintro ⟨F,q⟩
  exact w ((q _ top_spec).mp ((q _ slow_spec).mpr u))

#print axioms phase_ok
#print axioms valid
#print axioms residues_fit
#print axioms stage_valid
#print axioms two
#print axioms no_decoder
end
end TP01.NamedB
