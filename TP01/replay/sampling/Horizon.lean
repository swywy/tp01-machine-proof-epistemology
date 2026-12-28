/- Any admissible source with a positive eventual coefficient can
supply a smaller target whose selection is local with an explicit
polynomial look-ahead, past a source-dependent finite threshold. -/
import Coverage
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section
variable {U : Set ℕ} {m : ℕ}

structure Supply (U : Set ℕ) (m : ℕ) where
  a : ℝ
  pos : 0<a
  small : a ≤ 1/4
  K : ℕ
  first : 2≤K
  buffer : ∀ n≥K, (m:ℝ)+1 ≤ a * root n
  plenty : ∀ n≥K, 2*a*root n ≤ (cnt U n:ℝ)

theorem available (h : ample U root) (m : ℕ) : Nonempty (Supply U m) := by
  obtain ⟨b,g,t⟩ := h
  let a := min (b/2) (1/4)
  have z : 0<a := lt_min (half_pos g) (by norm_num)
  have y : 2*a≤b := by linarith only [show a≤b/2 from min_le_left _ _]
  obtain ⟨K,l,f,r,s⟩ := ((eventually_ge_atTop (2:ℕ)).and
    ((eventually_forall_ge_atTop.mpr t).and
    ((eventually_forall_ge_atTop.mpr (root_grows.eventually_gt_atTop 0)).and
     (eventually_forall_ge_atTop.mpr (root_grows.eventually_ge_atTop (((m:ℝ)+1)/a)))))).exists
  exact ⟨⟨a,z,min_le_right _ _,K,l,fun n u => (div_le_iff₀' z).mp (s n u),
    fun n u => (mul_le_mul_of_nonneg_right y (r _ u).le).trans
      ((le_div_iff₀ (r _ u)).mp (f _ u))⟩⟩

theorem root_cube (n : ℕ) : root (n^3)=(n:ℝ)*root n := by
  rw [root,root,Nat.cast_pow,show (n:ℝ)^3=(n:ℝ)^2*n by ring,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

namespace Supply
variable (p : Supply U m) {t w : ℕ → ℕ}

def light (t : ℕ → ℕ) := ∀ n≥p.K, (t n:ℝ) ≤ p.a*root n

theorem fits (g : p.light t) {n : ℕ} (u : p.K≤n) : t n ≤ cnt U n := by
  have b := p.buffer _ u
  exact (Nat.cast_le (α:=ℝ)).mp (by
    linarith only [b,p.plenty _ u,g _ u,Nat.cast_nonneg (α:=ℝ) m])

theorem spare (g : p.light t) {n j : ℕ} (u : p.K≤n) (r : n^3 ≤ j) :
    n ≤ held U t j := by
  have nj : n≤j := le_trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) _) r
  have z := p.buffer _ u
  have b := mul_le_mul_of_nonneg_left (root_mono r) p.pos.le
  rw [root_cube] at b
  have e : (1:ℝ) ≤ p.a*root n := by linarith only [z,Nat.cast_nonneg (α:=ℝ) m]
  have a : n+t j ≤ cnt U j := by
    exact_mod_cast (show (n:ℝ)+t j ≤ (cnt U j:ℝ) by
      linarith only [b,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) n),
        p.plenty _ (u.trans nj),g _ (u.trans nj)])
  unfold held
  omega

def bound (n : ℕ) := (max p.K n)^3

theorem local_min (g : p.light t) (n : ℕ) :
    ∃ j≥n, j≤p.bound n ∧ held U t j = drop U t n := by
  obtain ⟨j,q,v⟩ := attains U t n
  rcases le_total j (p.bound n) with a|a
  · exact ⟨j,q,a,v⟩
  · have u : n ≤ p.bound n :=
      (le_max_right p.K n).trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) _)
    have b : n≤held U t j := (le_max_right _ _).trans (p.spare g (le_max_left _ _) a)
    have e : held U t n ≤n := (Nat.sub_le _ _).trans (cnt_upper _ _)
    exact ⟨n,le_rfl,u,le_antisymm (e.trans (b.trans_eq v)) (low _ _ le_rfl)⟩

theorem local_drop (g : p.light t) (b : p.light w) {n : ℕ}
    (h : ∀ j≥n, j≤p.bound n → t j=w j) : drop U t n=drop U w n := by
  obtain ⟨j,r,v,e⟩ := p.local_min g n
  obtain ⟨k,s,u,d⟩ := p.local_min b n
  have y := low U t s
  have z := low U w r
  rw [held,h k s u] at y
  rw [held,←h j r v] at z
  exact le_antisymm (y.trans_eq d) (z.trans_eq e)

theorem near (g : p.light t) (b : Monotone t) {n : ℕ} (u : p.K≤n) :
    ∃ j≥n, j≤n^3 ∧ cnt (select U t) j=t j := by
  obtain ⟨j,r,v,e⟩ := p.local_min g n
  rw [bound,max_eq_right u] at v
  refine ⟨j,r,v,?_⟩
  have q := p.fits g (u.trans r)
  have y := increasing U t r
  have z := low U t (le_refl j)
  have a := budget U b j
  unfold held at z e
  omega

#print axioms fits
#print axioms spare
#print axioms local_min
#print axioms local_drop
#print axioms near
end Supply
#print axioms available
#print axioms root_cube
end
end TP01.Sampling
