/- The normalized lower limit for the printed construction is one.
The endpoint itself holds, even under arbitrary finite changes. -/
import PaperMargin
import Cuts
import Stable
set_option autoImplicit false
open Set Filter
namespace TP01.PaperA
open Thin (cnt root rel largeFor)
open Size Size.Edge
noncomputable section

theorem amount_cast (i : ℕ) : (amount i:ℝ) ≤ root (start i) := by
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' _)

theorem room (i : ℕ) : i+1 ≤ amount i := by
  induction i with
  | zero => exact amount_pos _
  | succ i ih =>
    have g : 2 ≤ (i+2)^2 := (show 2 ≤ 2^2 by decide).trans (Nat.pow_le_pow_left (by omega) _)
    have y := (Nat.mul_le_mul_right _ g).trans (rapid i)
    omega

theorem upper {B : Set ℕ} (g : ∀ᶠ n in atTop, n∈B → n∈paper)
    {p : ℝ} (h : answer B p) : p ≤ 1 := by
  by_contra! v
  have pr := one_pos.trans v
  have u : 0 < p-1 := sub_pos.mpr v
  obtain ⟨m,r⟩ := TP01.Scripts.difference g
  obtain ⟨N,w⟩ := eventually_atTop.mp h
  obtain ⟨k,z⟩ := exists_nat_gt (3/(p-1))
  let i := k+m+N
  have base : i+1 ≤ start (i+1) := order.id_le _
  have q : 3 < ((i:ℝ)+2)^2*(p-1) := by
    have y : (k:ℝ) ≤ ((i:ℝ)+2)^2 := by
      exact_mod_cast (show k ≤ (i+2)^2 from
        (show k ≤ i+2 by unfold i;omega).trans (Nat.le_self_pow (by decide) _))
    exact (div_lt_iff₀ u).mp (z.trans_le y)
  have l := w (start (i+1)) ((show N ≤ i+1 by unfold i;omega).trans base)
  have pt := (le_div_iff₀ (Size.Strip.root_positive (start_pos _))).mp l
  have b := mul_le_mul_of_nonneg_left (amount_cast (i+1)) pr.le
  have c : cnt B (start (i+1)) ≤ amount (i+1)+3*amount i := by
    have k1 := cover (i+1)
    rw [past_step] at k1
    have k2 : m+1 ≤ amount i := (show m+1 ≤ i+1 by unfold i;omega).trans (room _)
    have k3 := small_past i
    have k4 := r (start (i+1))
    omega
  have cr : (cnt B (start (i+1)):ℝ) ≤ (amount (i+1):ℝ)+3*amount i := by exact_mod_cast c
  have large : ((i:ℝ)+2)^2*amount i ≤ amount (i+1) := by exact_mod_cast rapid i
  have y := mul_le_mul_of_nonneg_right large u.le
  have z' := mul_lt_mul_of_pos_right q (by
    exact_mod_cast (show 0 < amount i from amount_pos i) : (0:ℝ)<amount i)
  linarith only [pt,b,cr,y,z']

theorem endpoint {B : Set ℕ} (g : ∀ᶠ n in atTop,n∈paper → n∈B) : answer B 1 := by
  obtain ⟨m,r⟩ := TP01.Scripts.difference g
  filter_upwards [margin.eventually_ge_atTop m,Thin.root_grows.eventually_gt_atTop 0] with n l t
  have y : (cnt paper n:ℝ) ≤ (cnt B n:ℝ)+m := by exact_mod_cast r n
  exact (le_div_iff₀ t).mpr (by linarith only [l,y])

def profile (B : Set ℕ) :=
  value B=1 ∧ (∀ p, answer B p ↔ p≤1) ∧ (∀ c, largeFor c B ↔ 1/2≤c)

theorem robust {B : Set ℕ} (g : ∀ᶠ n in atTop,n∈paper ↔ n∈B) : profile B := by
  have cap := fun {p : ℝ} => upper (g.mono fun _ h => h.mpr) (p:=p)
  have low := endpoint (g.mono fun _ h => h.mp)
  have bounded : BddAbove {p : ℝ | answer B p} := ⟨1,fun _ h => cap h⟩
  have e : value B=1 := by
    rw [value,liminf_eq]
    exact (csSup_le (show {p : ℝ | answer B p}.Nonempty from ⟨_,low⟩)
      (fun _ h => cap h)).antisymm (le_csSup bounded low)
  have l : largeFor (1/2) B := by
    rw [Range.lower_test,←root_eq]
    exact low
  refine ⟨e,fun p => ⟨cap,Size.Edge.above low⟩,fun c =>
    ⟨fun t => le_of_not_gt (fun d => Range.below d ?_ t),fun h => Range.up h l⟩⟩
  rw [←root_eq]
  exact one_pos.trans_eq e.symm

theorem original : profile paper := robust (Eventually.of_forall fun _ => Iff.rfl)

theorem meets_print : 1/Real.sqrt 2 ≤ value paper := by
  rw [original.1]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ)≤2))).trans (by norm_num)

theorem full : Reading.strict paper ∧ (∀ n∈paper,0<n) ∧ profile paper :=
  ⟨legal,positive,original⟩

#print axioms amount_cast
#print axioms room
#print axioms upper
#print axioms endpoint
#print axioms robust
#print axioms original
#print axioms meets_print
#print axioms full
end
end TP01.PaperA
