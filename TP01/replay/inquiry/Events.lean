/- The exact correspondence between eventual success and the active
row labels. All Plan outputs are good when the original U is good. -/
import Windows
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range
noncomputable section
namespace Plan
variable {U : Set ℕ} {row : ℕ → ℕ} (p : Plan U row) (x : ℕ → Prop)

theorem tail_of_safe {T : ℕ} {c : ℝ}
    (u : d (T+1) ≤ c) (h : ∀ t≥T, x t → d (row t) ≤ c) :
    tail (p.out x) c (p.start T) := by
  intro n v
  obtain ⟨t,g,a,b⟩ := p.locate v
  have l : 1 ≤ n := by have := (p.ok t).before; omega
  by_cases q : x t
  · exact (weaker (h t g q) l).trans (p.lower_keep x a b.le)
  · have r := (danti.antitone (Nat.succ_le_succ g)).trans u
    exact (weaker r l).trans (p.lower_free x q a b.le)

theorem good (a : P U) : P (p.out x) := by
  have y := p.tail_of_safe x (T:=0) (danti.antitone (Nat.zero_le 1))
      (fun t _ _ => danti.antitone (Nat.zero_le (row t)))
  have h : largeFor (d 0) (p.out x) := eventually_atTop.mpr ⟨_,y⟩
  have l : ample (p.out x) (weight (d 0)) := ⟨1,one_pos,lower_test.mp h⟩
  exact hereditary a (p.sub x) (infinite (weight_grows (dsmall 0)) l)

theorem no_unsafe {t N : ℕ} {c : ℝ} (u : tail (p.out x) c N)
    (b : N ≤ p.edge (t+1)) (v : c ≤ e (row t) t) : ¬x t := by
  intro s
  have r : 1 ≤ p.edge (t+1) := by have := (p.ok t).after; omega
  exact p.spoil x s ((weaker v r).trans (u _ b))

theorem exact_level (k : ℕ) :
    largeFor (d (k+1)) (p.out x) ↔ ∀ᶠ t in atTop, x t → k<row t := by
  constructor
  · intro h
    obtain ⟨N,l⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N] with t b s
    by_contra g
    have v : d (k+1) ≤ e (row t) t :=
      (danti.antitone (Nat.succ_le_succ (le_of_not_gt g))).trans (le_max_left _ _)
    have m : N ≤ p.edge (t+1) := (b.trans (Nat.le_succ t)).trans (p.edges.id_le _)
    exact p.no_unsafe x l m v s
  · intro h
    obtain ⟨N,l⟩ := eventually_atTop.mp h
    have y : d (max N k+1) ≤ d (k+1) :=
      danti.antitone (Nat.succ_le_succ (le_max_right _ _))
    apply eventually_atTop.mpr
    refine ⟨_,p.tail_of_safe x y ?_⟩
    exact fun t v s => danti.antitone (l t (le_of_max_le_left v) s)

theorem exact_events :
    allExponents (p.out x) ↔ ∀ k, ∀ᶠ t in atTop, x t → k < row t := by
  rw [reduce]
  exact forall_congr' (p.exact_level x)

theorem each_bad_row {i N : ℕ} {c : ℝ} (g : c<d i) (h : tail (p.out x) c N) :
    ∀ᶠ t in atTop, row t=i → ¬x t := by
  filter_upwards [e_hit g,eventually_ge_atTop N] with t a b s
  apply p.no_unsafe x h ((b.trans (Nat.le_succ t)).trans (p.edges.id_le _))
  rw [s]
  exact a

#print axioms tail_of_safe
#print axioms good
#print axioms no_unsafe
#print axioms exact_level
#print axioms exact_events
#print axioms each_bad_row
end Plan
end
end TP01.Inquiry
