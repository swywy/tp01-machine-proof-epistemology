/- When can a restricted set of power-tail queries recover the ordinary
positive eventual lower bound? Offsets are measured to the right of
the critical exponent 1/2, and the sampling condition is multiplicative. -/
import Dichotomy
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section
variable {A B : Set ℕ} {S : Set ℝ}

def covers (S : Set ℝ) :=
  ∃ K : ℝ, 0<K ∧ ∃ r : ℝ, 0<r ∧ ∀ x : ℝ, 0<x → x≤r →
     ∃ c ∈ S, x≤c-1/2 ∧ c-1/2≤K*x

def transcript (S : Set ℝ) (A : Set ℕ) :=
  ((fun c => largeFor c A),fun c : S => tail A c.val)

def same (S : Set ℝ) (A B : Set ℕ) :=
  ∀ c ∈ S, ∀ N, tail A c N ↔ tail B c N

theorem get {A B : Set ℕ} (h : transcript S A=transcript S B) : same S A B :=
  fun c v N => iff_of_eq (congrFun (congrFun (congrArg Prod.snd h) ⟨c,v⟩) N)

theorem ratio_test {n : ℕ} (l : 0<n) (c : ℝ) :
    weight c n=Real.exp (-((c-1/2)*Real.log n)) * root n := by
  have p : (0:ℝ)<n := by exact_mod_cast l
  rw [root_eq,weight,weight,Real.rpow_def_of_pos p,Real.rpow_def_of_pos p,←Real.exp_add]
  congr 1
  ring

theorem test {n : ℕ} (l : 0<n) (A : Set ℕ) (c : ℝ) :
    meets A c n ↔ Real.exp (-((c-1/2)*Real.log n)) ≤ rel A root n := by
  rw [meets,ratio_test l,rel,le_div_iff₀ (Strip.root_positive l)]

theorem transmit (g : covers S) (w : same S A B) (v : ample A root) : ample B root := by
  obtain ⟨K,_,r,p,f⟩ := g
  obtain ⟨q,u,l⟩ := v
  let a := |Real.log q|+1
  have t : 0<a := by unfold a;positivity
  have y : Real.exp (-a) ≤ q :=
    (Real.exp_le_exp.mpr (by unfold a; linarith only [neg_le_abs (Real.log q)])).trans_eq
      (Real.exp_log u)
  have j : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨Real.exp (-(K*a)),Real.exp_pos _,?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr l,j.eventually_ge_atTop (a/r),
    j.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n b h z m
  have d : a/Real.log n ≤ r := (div_le_iff₀ z).mpr (by linarith only [(div_le_iff₀ p).mp h])
  obtain ⟨c,i,u',v'⟩ := f _ (div_pos t z) d
  have k := (div_le_iff₀ z).mp u'
  have x := mul_le_mul_of_nonneg_right v' z.le
  rw [mul_assoc, div_mul_cancel₀ _ z.ne'] at x
  have H : tail A c n := by
    intro N e
    rw [test (m.trans_le e)]
    have s : Real.log n ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast m) (Nat.cast_le.mpr e)
    have cp : 0<c-1/2 := (div_pos t z).trans_le u'
    exact (Real.exp_le_exp.mpr
      (neg_le_neg (k.trans (mul_le_mul_of_nonneg_left s cp.le)))).trans (y.trans (b N e))
  exact (Real.exp_le_exp.mpr (neg_le_neg x)).trans ((test m B c).mp ((w c i n).mp H n le_rfl))

def label {U : Set ℕ} : Pred (Domain U) := fun A => ample A.1 root

theorem sufficient (g : covers S) {U : Set ℕ} (b : ℕ) :
    Height (more (transcript S) b) 0 (label (U:=U)) := by
  rw [Height]
  exact fun _ => ⟨∅,fun _ e _ => ⟨transmit g (get e),transmit g (get e.symm)⟩⟩

#print axioms get
#print axioms ratio_test
#print axioms test
#print axioms transmit
#print axioms sufficient
end
end TP01.Sampling
