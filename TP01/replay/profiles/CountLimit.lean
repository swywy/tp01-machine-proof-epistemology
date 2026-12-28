/-
Change of witness for any nondecreasing unbounded real normalizer.
No infinite-valued liminf is used. Relative to the actual real-valued
sSup convention, a sequence escaping to +infinity has liminf zero.
-/
import Thinning
import Frequency
import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
open Filter Set
open scoped Classical
namespace TP01.Thin
noncomputable section
variable {A B : Set ℕ} {w : ℕ → ℝ} {p : ℝ}

def rel (A : Set ℕ) (w : ℕ → ℝ) (n : ℕ) := (cnt A n : ℝ) / w n
def ample (A : Set ℕ) (w : ℕ → ℝ) :=
  ∃ p > (0:ℝ), ∀ᶠ n in atTop, p ≤ rel A w n
def finitePos (A : Set ℕ) (w : ℕ → ℝ) := 0 < liminf (rel A w) atTop
def demand (w : ℕ → ℝ) (p : ℝ) (n : ℕ) := ⌊p*w n⌋₊

theorem unbounded_zero {g : ℕ → ℝ} (u : Tendsto g atTop atTop) :
    liminf g atTop = 0 := by
  rw [liminf_eq]
  apply Real.sSup_of_not_bddAbove
  rintro ⟨k,h⟩
  exact (lt_add_one k).not_ge (h (u.eventually_ge_atTop (k+1)))

theorem eventual_of_real {g : ℕ → ℝ} (h : 0 < liminf g atTop) :
    ∃ p > (0:ℝ), ∀ᶠ n in atTop, p ≤ g n := by
  rw [liminf_eq] at h
  let S := {c : ℝ | ∀ᶠ n in atTop, c ≤ g n}
  have t : ∃ c ∈ S, 0 < c := by
    apply Classical.byContradiction
    intro no
    have z : sSup S ≤ 0 := Real.sSup_le (fun c e => le_of_not_gt fun u => no ⟨c,e,u⟩) le_rfl
    exact h.not_ge z
  obtain ⟨c,v,u⟩ := t
  exact ⟨c,u,v⟩

theorem unbounded_ampleness (u : Tendsto (rel A w) atTop atTop) :
    ample A w ∧ ¬finitePos A w := by
  exact ⟨⟨1,one_pos,u.eventually_ge_atTop _⟩,fun t => lt_irrefl 0 (lt_of_lt_of_eq t (unbounded_zero u))⟩

theorem infinite (hw : Tendsto w atTop atTop) (h : ample A w) : A.Infinite := by
  obtain ⟨c,hc,g⟩ := h
  intro fin
  obtain ⟨k,u,v,t⟩ := (g.and ((hw.eventually_gt_atTop 0).and
    (hw.eventually_gt_atTop ((A.ncard : ℝ)/c)))).exists
  have high := (div_lt_iff₀ hc).mp t
  have low := (le_div_iff₀ v).mp u
  have small : (cnt A k : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard (inter_subset_left : A ∩ Icc 1 k ⊆ A) fin
  rw [mul_comm] at high
  exact high.not_ge (low.trans small)

theorem mono_demand (mw : Monotone w) (hp : 0 < p) : Monotone (demand w p) :=
  fun _ _ g => Nat.floor_mono (mul_le_mul_of_nonneg_left (mw g) hp.le)

theorem reaches (hw : Tendsto w atTop atTop) (hp : 0<p)
    (h : ∀ᶠ n in atTop, p ≤ rel A w n) :
    ∀ᶠ n in atTop, demand w p n ≤ cnt A n := by
  filter_upwards [h,hw.eventually_gt_atTop 0] with n b c
  have u : (demand w p n : ℝ) ≤ cnt A n :=
    (Nat.floor_le (mul_nonneg hp.le c.le)).trans ((le_div_iff₀ c).mp b)
  exact_mod_cast u

theorem often_low (hw : Tendsto w atTop atTop) (mw : Monotone w)
    (hp : 0 < p) (A : Set ℕ) :
    ∃ᶠ n in atTop, rel (select A (demand w p)) w n ≤ p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.eventually_gt_atTop 0)
  apply frequently_atTop.mpr
  intro k
  obtain ⟨m,q,t⟩ := touches A (mono_demand mw hp) (max k N)
  have u := hN m (le_of_max_le_right q)
  refine ⟨m,le_of_max_le_left q,(div_le_iff₀ u).mpr ?_⟩
  have l : cnt (select A (demand w p)) m ≤ demand w p m := t.trans_le (min_le_right _ _)
  exact le_trans (Nat.cast_le.mpr l) (Nat.floor_le (mul_nonneg hp.le u.le))

theorem eventually_high (hw : Tendsto w atTop atTop) (mw : Monotone w)
    (hp : 0 < p) (h : ∀ᶠ n in atTop, p ≤ rel A w n) {q : ℝ} (u : q < p) :
    ∀ᶠ n in atTop, q ≤ rel (select A (demand w p)) w n := by
  have d := sub_pos.mpr u
  filter_upwards [reaches hw hp h,hw.eventually_gt_atTop 0,
    hw.eventually_gt_atTop (1/(p-q))] with n b c t
  have g := quota A (mono_demand mw hp) n
  rw [min_eq_right b] at g
  have l : (demand w p n : ℝ) ≤ (cnt (select A (demand w p)) n : ℝ) := by exact_mod_cast g
  have bound : p*w n < (demand w p n : ℝ)+1 := Nat.lt_floor_add_one _
  have big := (div_lt_iff₀ d).mp t
  rw [mul_comm,sub_mul] at big
  apply (le_div_iff₀ c).mpr
  linarith only [l,bound,big]

theorem exact_liminf (hw : Tendsto w atTop atTop) (mw : Monotone w)
    (hp : 0 < p) (h : ∀ᶠ n in atTop, p ≤ rel A w n) :
    liminf (rel (select A (demand w p)) w) atTop = p := by
  let S := {c : ℝ | ∀ᶠ n in atTop, c ≤ rel (select A (demand w p)) w n}
  have upper : ∀ c ∈ S, c≤p := by
    intro c b
    obtain ⟨_,y,z⟩ := ((often_low hw mw hp A).and_eventually b).exists
    exact z.trans y
  rw [liminf_eq]
  apply le_antisymm (Real.sSup_le upper hp.le)
  apply le_of_forall_pos_le_add
  intro ε e
  rw [←sub_le_iff_le_add]
  exact le_csSup ⟨p,fun _ u => upper _ u⟩ (eventually_high hw mw hp h (sub_lt_self p e))

theorem transfer (hw : Tendsto w atTop atTop) (mw : Monotone w) :
    ample A w ↔ ∃ B ⊆ A, B.Infinite ∧ finitePos B w := by
  constructor
  · rintro ⟨p,hp,h⟩
    have g : finitePos (select A (demand w p)) w := by
      unfold finitePos
      rw [exact_liminf hw mw hp h]
      exact hp
    exact ⟨_,subset _ _,infinite hw (eventual_of_real g),g⟩
  · rintro ⟨B,s,_,h⟩
    obtain ⟨p,hp,g⟩ := eventual_of_real h
    refine ⟨p,hp,?_⟩
    filter_upwards [g,hw.eventually_gt_atTop 0] with n u v
    exact u.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (cnt_mono s n)) v.le)

def root (n : ℕ) := Real.sqrt (n:ℝ)
theorem root_grows : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
theorem root_mono : Monotone root := fun _ _ h => Real.sqrt_le_sqrt (Nat.cast_le.mpr h)

theorem root_transfer :
    ample A root ↔ ∃ B ⊆ A, B.Infinite ∧ finitePos B root := transfer root_grows root_mono

#print axioms unbounded_zero
#print axioms eventual_of_real
#print axioms unbounded_ampleness
#print axioms infinite
#print axioms mono_demand
#print axioms reaches
#print axioms often_low
#print axioms eventually_high
#print axioms exact_liminf
#print axioms transfer
#print axioms root_grows
#print axioms root_transfer
end
end TP01.Thin
