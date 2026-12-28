/- Quantitative levels for the stage construction in TP01. -/
import Probes12
import Union12
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range
noncomputable section

def d (i : ℕ) : ℝ := ((i:ℝ)+2)⁻¹
def e (i t : ℕ) : ℝ := max (d (i+1)) (d i - d t)

theorem dpos (i : ℕ) : 0 < d i := by unfold d; positivity
theorem dsmall (i : ℕ) : d i < 1 := by
  unfold d
  exact inv_lt_one_of_one_lt₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) i])

theorem danti : StrictAnti d := by
  intro a b h
  unfold d
  have t : (a:ℝ)+2 < (b:ℝ)+2 := by exact_mod_cast Nat.add_lt_add_right h 2
  simpa only [one_div] using one_div_lt_one_div_of_lt (by positivity) t

theorem cofinal {c : ℝ} (h : 0<c) : ∃ i, d i < c := by
  obtain ⟨i,g⟩ := exists_nat_gt (1/c)
  refine ⟨i,?_⟩
  rw [d,←one_div]
  apply (div_lt_iff₀' (by positivity)).mpr
  exact (div_lt_iff₀ h).mp (g.trans (lt_add_of_pos_right _ (by norm_num)))

theorem epos (i t : ℕ) : 0 < e i t := (dpos _).trans_le (le_max_left _ _)
theorem elower (i t : ℕ) : e i t < d i :=
  max_lt (danti (Nat.lt_succ_self i)) (sub_lt_self _ (dpos _))

theorem e_hit {i : ℕ} {c : ℝ} (h : c<d i) : ∀ᶠ t in atTop, c ≤ e i t := by
  obtain ⟨j,u⟩ := cofinal (sub_pos.mpr h)
  filter_upwards [eventually_ge_atTop j] with t g
  exact le_trans (by linarith only [danti.antitone g,u] : c≤ d i-d t) (le_max_right _ _)

def meets (A : Set ℕ) (c : ℝ) (n : ℕ) : Prop := weight c n ≤ (cnt A n:ℝ)
def tail (A : Set ℕ) (c : ℝ) (N : ℕ) := ∀ n≥N, meets A c n

theorem weaker {b c : ℝ} {n : ℕ} (u : b≤c) (h : 1≤n) :
    weight c n ≤ weight b n :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h) (sub_le_sub_left u 1)

theorem reduce {A : Set ℕ} :
    allExponents A ↔ ∀ k, largeFor (d (k+1)) A := by
  constructor
  · exact fun u k => u _ (dpos _)
  · intro u c h
    obtain ⟨k,t⟩ := cofinal h
    exact up ((danti.antitone (Nat.le_succ k)).trans t.le) (u k)

theorem absorb {b q : ℝ} (u : b<q) (t : q<1) (s : ℕ) :
    ∀ᶠ n in atTop, 2 * weight q n + s < weight b n := by
  have r : Tendsto (fun n : ℕ => (n:ℝ)^(q-b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr u)).comp tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually_gt_atTop ((s:ℝ)+2),
      (weight_grows t).eventually_ge_atTop 1, eventually_gt_atTop (0:ℕ)] with n h z a
  have v := mul_lt_mul_of_pos_right h (by linarith only [z] : 0 < weight q n)
  have w := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) s)
  have eq : (n:ℝ)^(q-b) * weight q n = weight b n := by
    unfold weight
    rw [←Real.rpow_add (show (0:ℝ)<n by exact_mod_cast a),show q-b+(1-q)=1-b by ring]
  rw [eq] at v
  linarith only [v,w]

theorem margin {U : Set ℕ} (z : allExponents U) {q : ℝ} (p : 0<q) (t : q<1) (s : ℕ) :
    ∀ᶠ n in atTop, 2 * weight q n + s < (cnt U n:ℝ) :=
  (absorb (half_lt_self p) t s).and (z _ (half_pos p)) |>.mono fun _ x => x.1.trans_le x.2

theorem small_often (U : Set ℕ) (i : ℕ) :
    ∃ᶠ n in atTop, (cnt (slice U (d i)) n:ℝ) ≤ 2 * weight (d i) n := by
  have r := often_low (weight_grows (dsmall i)) (weight_mono (dsmall i))
      (by norm_num : (0:ℝ)<2) U
  exact (r.and_eventually (weight_pos (q:=d i))).mono
    (fun _ h => (div_le_iff₀ h.2).mp h.1)

#print axioms dpos
#print axioms dsmall
#print axioms danti
#print axioms cofinal
#print axioms epos
#print axioms elower
#print axioms e_hit
#print axioms weaker
#print axioms reduce
#print axioms absorb
#print axioms margin
#print axioms small_often
end
end TP01.Inquiry
