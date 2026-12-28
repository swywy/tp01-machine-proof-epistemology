/- Exact ratio cut of the particular named set in APN #12(i).
The same cut survives every finite edit, whether or not it preserves
the addition/divisibility condition.  The cut is for a real liminf. -/
import MarginA
import Stable
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedA
noncomputable section
open Thin (root cnt rel largeFor)
open Size Size.Edge

theorem q_growth (j : ℕ) : j ≤ q j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (q_gt j))

theorem power_growth (j : ℕ) : j ≤ P j ^ 4 :=
  (q_growth j).trans ((Nat.le_mul_of_pos_left (q j) (K_pos j)).trans
    (Nat.le_self_pow (by decide) _))

theorem at_start (j : ℕ) : root (M j) = (P j:ℝ)^4 := by
  rw [root,square]; push_cast
  exact Real.sqrt_sq (by positivity)

theorem before (j : ℕ) :
    2*cnt MyGoodSet (M (j+1)) ≤ P (j+1)^4 + 4*P j^4 := by
  rw [step,quota]
  have v : cnt MyGoodSet (M j) ≤ 2*P j^4 := count_upper_bound j
  omega

theorem upper {B : Set ℕ} (g : ∀ᶠ n in atTop, n ∈ B → n ∈ MyGoodSet) {p : ℝ}
    (h : answer B p) : p ≤ 1/2 := by
  by_contra! u
  have z : 0 < p-1/2 := sub_pos.mpr u
  obtain ⟨k,v⟩ := TP01.Scripts.difference g
  obtain ⟨N,w⟩ := eventually_atTop.mp h
  obtain ⟨t,d⟩ := exists_nat_gt (3/(p-1/2))
  let j := N+k+t
  have r : (t:ℝ) ≤ (q (j+1):ℝ)^4 := by
    exact_mod_cast (show t ≤ q (j+1)^4 from
      (show t ≤ j+1 by unfold j; omega).trans
       ((q_growth _).trans (Nat.le_self_pow (by decide) _)))
  have b : 3 < (q (j+1):ℝ)^4 * (p-1/2) := (div_lt_iff₀ z).mp (d.trans_le r)
  have e : k ≤ P j^4 := (show k ≤ j by unfold j; omega).trans (power_growth _)
  have a : 2*cnt B (M (j+1)) ≤ P (j+1)^4 + 6*P j^4 := by
    have l := v (M (j+1))
    have f := before j
    omega
  have low := w (M (j+1)) ((show N ≤ j+1 by unfold j; omega).trans (M_gt_m _).le)
  rw [rel,at_start] at low
  have y := (le_div_iff₀ (by have := P_pos (j+1); positivity)).mp low
  have ar : 2*(cnt B (M (j+1)):ℝ) ≤ (P (j+1):ℝ)^4 + 6*(P j:ℝ)^4 := by exact_mod_cast a
  have jn : P (j+1) = P j * q (j+1) := rfl
  rw [jn,Nat.cast_mul,mul_pow] at y ar
  have s := mul_lt_mul_of_pos_left b (by have := P_pos j; positivity : (0:ℝ)<(P j:ℝ)^4)
  linarith only [y,ar,s]

theorem endpoint {B : Set ℕ} (g : ∀ᶠ n in atTop, n ∈ MyGoodSet → n ∈ B) :
    answer B (1/2) := by
  obtain ⟨k,v⟩ := TP01.Scripts.difference g
  filter_upwards [margin_grows.eventually_ge_atTop k,Thin.root_grows.eventually_gt_atTop 0] with n l r
  have b : (cnt MyGoodSet n:ℝ) ≤ (cnt B n:ℝ)+k := by exact_mod_cast v n
  exact (le_div_iff₀ r).mpr (by linarith only [l,b])

def profile (B : Set ℕ) :=
  value B=1/2 ∧ (∀ p, answer B p ↔ p≤1/2) ∧ (∀ c, largeFor c B ↔ 1/2<c)

theorem robust {B : Set ℕ} (g : ∀ᶠ n in atTop, n∈MyGoodSet ↔ n∈B) : profile B := by
  have cap := fun {p : ℝ} => upper (g.mono fun _ h => h.mpr) (p:=p)
  have low := endpoint (g.mono fun _ h => h.mp)
  have bounded : BddAbove {p : ℝ | answer B p} := ⟨1/2,fun _ h => cap h⟩
  have eq : value B=1/2 := by
    rw [value,liminf_eq]
    exact (csSup_le (show {p : ℝ | answer B p}.Nonempty from ⟨_,low⟩)
      (fun _ h => cap h)).antisymm (le_csSup bounded low)
  refine ⟨eq,fun _ => ⟨cap,Size.Edge.above low⟩,?_⟩
  rw [value,root_eq] at eq
  exact TP01.Range.open_cut eq

theorem original : profile MyGoodSet :=
  robust (Eventually.of_forall fun _ => Iff.rfl)

theorem full :
    Reading.strict MyGoodSet ∧ (∀ n∈MyGoodSet, 0<n) ∧ profile MyGoodSet :=
  ⟨stronger,positive,original⟩

#print axioms q_growth
#print axioms power_growth
#print axioms at_start
#print axioms before
#print axioms upper
#print axioms endpoint
#print axioms robust
#print axioms original
#print axioms full
end
end TP01.NamedA
