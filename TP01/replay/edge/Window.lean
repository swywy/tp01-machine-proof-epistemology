/- A fixed range of admissible counts, uniform in the entire stream. -/
import Cuts
import Shift
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

structure Window (A : Set ℕ) (p : ℝ) (m : ℕ) where
  R : ℕ
  K : ℕ
  seed : m ≤ R
  posR : 2 ≤ R
  order : R ≤ K
  grid : Grid A (patched A p R) (R+2) K
  pos : 1 < p
  lower : lowerFrom (patched A p R) p R
  space : ∀ n≥K, ((R+2 : ℕ):ℝ) ≤ (p-1)*root n
  closeAt : ∀ i, (cnt (patched A p R) (grid.J i):ℝ) <
    p*root (grid.J i)+((R+2 : ℕ):ℝ)
variable {A : Set ℕ} {p : ℝ} {m : ℕ}

theorem build_window (a : escapes A) (h : 1<p) (m : ℕ) : Nonempty (Window A p m) := by
  have hp := one_pos.trans h
  have g : room A p := ⟨p+1,lt_add_one _,a.eventually_ge_atTop _⟩
  obtain ⟨R,r,l,t⟩ := ((eventually_forall_ge_atTop.mpr (spare hp g)).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop 2))).exists
  have y : lowerFrom (patched A p R) p R :=
    fun n u => low_target hp (by omega) (r _ u) _
  obtain ⟨K,k,u⟩ := ((eventually_ge_atTop R).and (eventually_forall_ge_atTop.mpr
      (root_grows.eventually_ge_atTop (((R+2:ℕ):ℝ)/(p-1))))).exists
  obtain ⟨w,s⟩ := contacts h a R K y
  refine ⟨⟨R,K,l,t,k,w,h,y,?_,s⟩⟩
  intro n b
  rw [mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr h)).mp (u _ b)

namespace Window
variable (w : Window A p m)
abbrev B (b : Stream) : Set ℕ := w.grid.output b
abbrev C : Set ℕ := patched A p w.R

theorem partial_count (b : Stream) {n : ℕ} (h : w.R≤n) :
    p*root n ≤ (cnt (w.B b) n:ℝ)+(w.grid.loss b n:ℝ) := by
  rw [←Nat.cast_add,w.grid.budget]
  exact (le_div_iff₀ (Strip.root_positive (show 0<n by have := w.posR; omega))).mp (w.lower n h)

theorem whole (b : Stream) (n : ℕ) :
    (cnt (w.B b) n:ℝ) ≤ (cnt w.C n:ℝ) ∧
    (cnt w.C n:ℝ) ≤ (cnt (w.B b) n:ℝ)+((w.R+2:ℕ):ℝ) := by
  have a : cnt (w.B b) n+w.grid.loss b n=cnt w.C n := w.grid.budget b n
  have q := (w.grid.bounds b n).2.1
  constructor <;> exact_mod_cast (by omega)

theorem enough (b : Stream) : lowerFrom (w.B b) 1 w.R := by
  intro n t
  have u := Strip.root_positive (show 0<n by have := w.posR; omega)
  apply (le_div_iff₀ u).mpr
  have l := w.partial_count b t
  rcases le_total n w.K with r|r
  · rw [w.grid.initial b r,Nat.cast_zero,add_zero] at l
    exact (mul_le_mul_of_nonneg_right w.pos.le u.le).trans l
  · have high := w.space n r
    have d : (w.grid.loss b n:ℝ) ≤ ((w.R+2:ℕ):ℝ) := Nat.cast_le.mpr (w.grid.bounds b n).2.1
    linarith only [high,l,d]

theorem start (b : Stream) {k : ℕ} (h : k≤w.R) : k∈w.B b ↔ k∈A :=
   (w.grid.before b (h.trans w.order)).trans ⟨fun x => x.1,fun y => ⟨y,.inl h⟩⟩

theorem same_record (b : Stream) (a : critical A) : table (w.B b)=table A :=
  same_tail_after a (w.grid.subset_out b) (R:=w.R)
    (fun _ h => cnt_agrees fun _ e => w.start b (e.trans h)) (w.enough b) (by have := w.posR; omega)

theorem good (b : Stream) (u : P A) : P (w.B b) :=
  hereditary u (w.grid.subset_out b) (infinite root_grows
    ⟨1,one_pos,eventually_atTop.mpr ⟨_,w.enough b⟩⟩)

#print axioms build_window
#print axioms partial_count
#print axioms whole
#print axioms enough
#print axioms start
#print axioms same_record
#print axioms good
end Window

end
end TP01.Size.Edge
