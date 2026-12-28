/- In the very same class of sets, a correct answer at each exponent
can be supplied by witnesses among which none solves the joint demand. -/
import Boundary12
set_option autoImplicit false
open Filter Set
namespace TP01.Range
open Thin Cubic
noncomputable section
variable {A : Set ℕ} {q b c : ℝ}

theorem trim (u : P A) :
    P (A \ {0}) ∧ (∀ n ∈ A \ {0}, 0<n) ∧
    (∀ n, cnt (A \ {0}) n = cnt A n) := by
  refine ⟨hereditary u diff_subset (u.1.diff (finite_singleton 0)),?_,?_⟩
  · exact fun n h => Nat.pos_of_ne_zero h.2
  · intro n
    have v : (A \ {0}) ∩ Icc 1 n = A ∩ Icc 1 n := by
      ext x
      exact ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,Nat.ne_of_gt g.2.1⟩,g.2⟩⟩
    unfold cnt
    rw [v]

theorem realize (a : P A) (u : b<q) (t : q<1) (h : largeFor b A)
    (d : ℝ) (p : 0<d) :
    ∃ B ⊆ A, P B ∧ B ≠ A ∧ liminf (rel B (weight q)) atTop = d := by
  have z := dominates u h
  have s := subset A (demand (weight q) d)
  have v := exact_liminf (weight_grows t) (weight_mono t) p (z.eventually_ge_atTop d)
  have pos : finitePos (select A (demand (weight q) d)) (weight q) := p.trans_eq v.symm
  have infi := infinite (weight_grows t) (eventual_of_real pos)
  refine ⟨_,s,hereditary a s infi,?_,v⟩
  intro e
  rw [e] at pos
  exact (unbounded_ampleness z).2 pos

theorem twins (a : P A) (u : b<q) (t : q<1) (h : largeFor b A) :
    ∃ B ⊆ A, ∃ C ⊆ A, P B ∧ P C ∧ B≠C ∧
      (∀ c, largeFor c B ↔ q ≤ c) ∧ (∀ c, largeFor c C ↔ q<c) := by
  obtain ⟨B,s,p,_,x⟩ := realize a u t h 2 (by norm_num)
  obtain ⟨C,r,g,_,y⟩ := realize a u t h (1/2) (by norm_num)
  refine ⟨B,s,C,r,p,g,?_,closed_cut x,open_cut y⟩
  intro e
  rw [e,y] at x
  norm_num at x

theorem family (z : answerB) :
    ∀ c : ℝ, c>0 → ∃ A, P A ∧ (∀ n ∈ A, 0<n) ∧ largeFor c A ∧ ¬allExponents A := by
  intro c hc
  let q := min c (1/2)
  have p : 0<q := lt_min hc (by norm_num)
  have v : q<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨A,u,h⟩ := orderB.mp z (q/2) (half_pos p)
  obtain ⟨r,t,e⟩ := trim u
  have d : largeFor (q/2) (A \ {0}) := by
    unfold largeFor at *
    simpa only [e] using h
  obtain ⟨B,s,_,_,g,_,_,x,_⟩ := twins r (half_lt_self p) v d
  refine ⟨B,g,fun _ b => t _ (s b),(x c).mpr (min_le_left _ _),?_⟩
  exact fun w => (half_lt_self p).not_ge ((x _).mp (w _ (half_pos p)))

theorem hereditary_nonuniform {B : Set ℕ} (s : B ⊆ A) (u : ¬allExponents A) :
    ¬allExponents B := by
  intro h
  apply u
  intro c hc
  have g := h c hc
  unfold largeFor at *
  exact g.mono fun n t => t.trans (Nat.cast_le.mpr (cnt_mono s n))

theorem separate (z : answerB) :
    ∃ F : ℝ → Set ℕ, (∀ c > (0:ℝ), P (F c) ∧ largeFor c (F c)) ∧
      ∀ c > (0:ℝ), ∀ B ⊆ F c, ¬allExponents B := by
  let C := {x : ℝ // 0<x}
  have e : ∀ c : C, ∃ A, P A ∧ (∀ n ∈ A, 0<n) ∧ largeFor c.1 A ∧ ¬allExponents A :=
    fun c => family z c.1 c.2
  choose G g using e
  let F : ℝ → Set ℕ := fun c => if h : 0<c then G ⟨c,h⟩ else ∅
  refine ⟨F,?_,?_⟩
  · intro c hc
    simp only [F,dif_pos hc]
    exact ⟨(g ⟨c,hc⟩).1,(g ⟨c,hc⟩).2.2.1⟩
  · intro c hc B s
    apply hereditary_nonuniform s
    simp only [F,dif_pos hc]
    exact (g ⟨c,hc⟩).2.2.2

#print axioms trim
#print axioms realize
#print axioms twins
#print axioms family
#print axioms hereditary_nonuniform
#print axioms separate
end
end TP01.Range
