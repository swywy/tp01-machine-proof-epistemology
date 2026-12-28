/- Fixed contacts for a real p>1. An escaping ambient set supplies
unused elements after every bounded adjustment. -/
import Deficit
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {A C : Set ℕ} {p : ℝ} {R : ℕ}

def answer (A : Set ℕ) (p : ℝ) := ∀ᶠ n in atTop,p ≤ rel A root n

theorem extra (s : C ⊆ A) (a : escapes A)
    (u : ∀ q : ℝ, answer C q → q ≤ p) :
    Tendsto (fun n => cnt A n-cnt C n) atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  by_contra z
  have h : ∀ n, cnt A n ≤ cnt C n+L := by
    intro n
    by_contra h
    apply z
    filter_upwards [eventually_ge_atTop n] with m t
    have d : cnt A n - cnt C n ≤ cnt A m - cnt C m := diff_mono s t
    omega
  apply (lt_add_one p).not_ge
  apply u
  filter_upwards [a.eventually_ge_atTop (p+2),root_grows.eventually_gt_atTop (L:ℝ)] with n t l
  have b : 0 < root n := (Nat.cast_nonneg L).trans_lt l
  have d := (le_div_iff₀ b).mp t
  apply (le_div_iff₀ b).mpr
  have h' : (cnt A n:ℝ) ≤ (cnt C n:ℝ) + L := by exact_mod_cast h n
  linarith only [l,d,h']

theorem growth (h : 1 ≤ p) (v : lowerFrom C p R) :
    Tendsto (cnt C) atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  filter_upwards [eventually_ge_atTop R,root_grows.eventually_gt_atTop (L:ℝ)] with n t l
  have b : 0 < root n := (Nat.cast_nonneg L).trans_lt l
  have d := (le_div_iff₀ b).mp (h.trans (v n t))
  rw [one_mul] at d
  exact Nat.cast_le.mp (l.le.trans d)

theorem close (a : 0<p) (A : Set ℕ) (R M : ℕ) :
    ∃ m≥M, (cnt (patched A p R) m:ℝ)<p*root m+(↑(R+2 : ℕ):ℝ) := by
  obtain ⟨m,u,b⟩ := touches A (want_mono a) (max M R)
  have i := patch_bound A p (le_of_max_le_right u)
  have s : cnt (patched A p R) m ≤ demand root p m + 1 + R :=
    i.trans (Nat.add_le_add_right (b.trans_le (min_le_right _ _)) _)
  have e : (cnt (patched A p R) m:ℝ) ≤ (demand root p m:ℝ) + 1 + R := by exact_mod_cast s
  have j : (demand root p m:ℝ) ≤ p*root m := Nat.floor_le (mul_nonneg a.le (Real.sqrt_nonneg _))
  refine ⟨m,le_of_max_le_left u,?_⟩
  push_cast
  linarith only [e,j]

theorem contacts (h : 1<p) (a : escapes A) (R K : ℕ) (v : lowerFrom (patched A p R) p R) :
    ∃ w : Grid A (patched A p R) (R+2) K,
      ∀ i,(cnt (patched A p R) (w.J i):ℝ)<p*root (w.J i)+(↑(R+2 : ℕ):ℝ) := by
  have hp := one_pos.trans h
  have t : ∀ i : ℕ,∃ j, K+i < j ∧
      cnt (patched A p R) (K+i)+(R+2)≤cnt (patched A p R) j ∧
      (cnt (patched A p R) j:ℝ)<p*root j+(↑(R+2 : ℕ):ℝ) := by
    intro i
    obtain ⟨M,d⟩ := eventually_atTop.mp ((eventually_gt_atTop (K+i)).and
      ((growth h.le v).eventually_ge_atTop (cnt (patched A p R) (K+i)+(R+2))))
    obtain ⟨j,r,y⟩ := close hp A R M
    exact ⟨j,(d _ r).1,(d _ r).2,y⟩
  choose J u v' q using t
  have s := smaller A p R
  exact ⟨⟨s,J,u,v',extra s a (fun _ => cap_target hp R)⟩,q⟩

#print axioms extra
#print axioms growth
#print axioms close
#print axioms contacts

end
end TP01.Size.Edge
