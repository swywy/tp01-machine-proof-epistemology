/- Keep the first R entries and a quota floor(p sqrt(n))+1.
When A has some spare room beyond p, this gives a subset with
real liminf p, attaining the weak lower bound itself eventually. -/
import Recover
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def want (p : ℝ) (n : ℕ) := demand root p n+1
def patched (A : Set ℕ) (p : ℝ) (R : ℕ) :=
  {k | k ∈ A ∧ (k≤R ∨ k∈select A (want p))}
def room (A : Set ℕ) (p : ℝ) := ∃ q : ℝ, p < q ∧ ∀ᶠ n in atTop, q ≤ rel A root n

variable {A : Set ℕ} {p : ℝ}

theorem spare (hp : 0<p) (g : room A p) : ∀ᶠ n in atTop, want p n ≤ cnt A n := by
  obtain ⟨q,h,t⟩ := g
  have z := sub_pos.mpr h
  filter_upwards [t,root_grows.eventually_gt_atTop 0,root_grows.eventually_gt_atTop
      (1/(q-p))] with n m b e
  have a := (div_lt_iff₀ z).mp e
  have w := (le_div_iff₀ b).mp m
  have d := (Nat.floor_lt (mul_nonneg hp.le b.le)).mpr
    (by linarith only [a,w] : p * root n < (cnt A n:ℝ))
  exact d

theorem want_mono (h : 0<p) : Monotone (want p) :=
  fun _ _ v => Nat.succ_le_succ (mono_demand root_mono h v)

theorem smaller (A : Set ℕ) (p : ℝ) (R : ℕ) : patched A p R ⊆ A :=
  fun _ e => e.1

theorem unchanged {R n : ℕ} (v : n≤R) : cnt (patched A p R) n = cnt A n := by
  apply cnt_agrees
  exact fun _ t => ⟨fun b => b.1,fun a => ⟨a,.inl (t.trans v)⟩⟩

theorem low_target (hp : 0 < p) {n : ℕ} (m : 0<n) (u : want p n ≤ cnt A n)
    (R : ℕ) : p ≤ rel (patched A p R) root n := by
  have b := quota A (want_mono hp) n
  rw [min_eq_right u] at b
  have s : select A (want p) ⊆ patched A p R :=
    fun _ t => ⟨t.1,.inr t⟩
  have e : (want p n:ℝ) ≤ cnt (patched A p R) n :=
    Nat.cast_le.mpr (b.trans (cnt_mono s n))
  apply (le_div_iff₀ (Strip.root_positive m)).mpr
  apply le_trans _ e
  rw [want, Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem patch_bound (A : Set ℕ) (p : ℝ) {R n : ℕ} (e : R≤n) :
    cnt (patched A p R) n ≤ cnt (select A (want p)) n + R := by
  have t : ∀ k, R<k → k≤n → k ∈ patched A p R → k ∈ select A (want p) :=
    fun _ g _ a => a.2.resolve_left g.not_ge
  have m := incr e t
  have k := cnt_upper (patched A p R) R
  omega

theorem cap_target (hp : 0<p) (R : ℕ) {q : ℝ}
    (w : ∀ᶠ n in atTop, q ≤ rel (patched A p R) root n) : q ≤ p := by
  apply le_of_not_gt
  intro g
  have z := sub_pos.mpr g
  obtain ⟨K,t⟩ := eventually_atTop.mp
    (w.and ((root_grows.eventually_gt_atTop 0).and
      (root_grows.eventually_gt_atTop (((R:ℝ)+1)/(q-p)))))
  obtain ⟨m,u,b⟩ := touches A (want_mono hp) (max K R)
  obtain ⟨l,x,y⟩ := t m (le_of_max_le_left u)
  have v := (le_div_iff₀ x).mp l
  have r := (div_lt_iff₀ z).mp y
  have i := patch_bound A p (le_of_max_le_right u)
  have s : cnt (patched A p R) m ≤ demand root p m + 1 + R :=
    i.trans (Nat.add_le_add_right (b.trans_le (min_le_right _ _)) _)
  have e : (cnt (patched A p R) m:ℝ) ≤ (demand root p m:ℝ) + 1 + R := by exact_mod_cast s
  have j : (demand root p m:ℝ) ≤ p*root m := Nat.floor_le (mul_nonneg hp.le x.le)
  linarith only [v,r,e,j]

theorem patch_value (hp : 0<p) (g : room A p) (R : ℕ) :
    value (patched A p R) = p := by
  let S := {q : ℝ | ∀ᶠ n in atTop, q ≤ rel (patched A p R) root n}
  have b : ∀ q∈S,q≤p := fun _ u => cap_target hp R u
  have h : p∈S := by
    filter_upwards [spare hp g,eventually_gt_atTop (0:ℕ)] with n u m
    exact low_target hp m u R
  unfold value
  rw [liminf_eq]
  exact le_antisymm (Real.sSup_le b hp.le) (le_csSup ⟨p,fun _ u => b _ u⟩ h)

#print axioms spare
#print axioms want_mono
#print axioms smaller
#print axioms unchanged
#print axioms low_target
#print axioms patch_bound
#print axioms cap_target
#print axioms patch_value
end
end TP01.Size
