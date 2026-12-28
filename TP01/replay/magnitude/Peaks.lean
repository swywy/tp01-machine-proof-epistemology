/- Exact possible readings. If row i is the first recurring active
row, the real liminf is i+3. Otherwise the sequence escapes to infinity
and the real liminf at this library version is zero. -/
import Mass
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def recurs (x : ℕ → Prop) (i : ℕ) := ∃ᶠ t in atTop, x t ∧ row t=i

theorem after_rows {x : ℕ → Prop} {i : ℕ} (h : ∀ j < i, ¬recurs x j) :
    ∀ᶠ t in atTop, x t → i≤row t := by
  have y : ∀ j < i, ∀ᶠ t in atTop, ¬(x t ∧ row t=j) :=
    fun j u => not_frequently.mp (h j u)
  filter_upwards [many i y] with t a b
  exact le_of_not_gt fun l => a (row t) l ⟨b,rfl⟩

theorem small_error {v : ℝ} (h : 0<v) : ∀ᶠ t in atTop, d t < v := by
  obtain ⟨N,z⟩ := cofinal h
  exact (eventually_ge_atTop N).mono fun _ t => (danti.antitone t).trans_lt z

namespace Strip
variable {U : Set ℕ} (p : Strip U row) (x : ℕ → Prop)

theorem high {i : ℕ} (h : ∀ j < i, ¬recurs x j) {c : ℝ} (g : c < factor i) :
    ∀ᶠ n in atTop, c ≤ rel (p.out x) root n := by
  have b := ((after_rows h).and ((small_error (sub_pos.mpr g)).and (eventually_gt_atTop i)))
  obtain ⟨N,z⟩ := eventually_atTop.mp b
  filter_upwards [eventually_ge_atTop (p.start N)] with n l
  obtain ⟨t,k,u,v⟩ := p.locate l
  obtain ⟨m,e,y⟩ := z t k
  by_cases a : x t
  · have r : (i:ℝ) ≤ row t := Nat.cast_le.mpr (m a)
    have w := p.on_lower x u v.le
    unfold factor at e w
    linarith only [r,e,w]
  · have r : (i:ℝ)+1 ≤ t := by exact_mod_cast y
    have w := p.off_lower x a u v.le
    unfold factor at g
    linarith only [r,w,g]

theorem bounded_by {i : ℕ} (u : recurs x i) {c : ℝ}
    (w : ∀ᶠ n in atTop, c ≤ rel (p.out x) root n) : c ≤ factor i := by
  apply le_of_not_gt
  intro g
  obtain ⟨N,t⟩ := eventually_atTop.mp w
  obtain ⟨k,⟨y,e⟩,m,r⟩ := (u.and_eventually
    ((small_error (sub_pos.mpr g)).and (eventually_ge_atTop N))).exists
  have b := p.at_edge x y
  rw [e] at b
  have z := t _ ((r.trans (Nat.le_succ k)).trans (p.edges.id_le _))
  linarith only [b,m,z]

theorem first_value {i : ℕ} (u : recurs x i) (h : ∀ j < i, ¬recurs x j) :
    liminf (rel (p.out x) root) atTop = factor i := by
  let S := {c : ℝ | ∀ᶠ n in atTop, c ≤ rel (p.out x) root n}
  have b : ∀ c ∈ S, c ≤ factor i := fun _ a => p.bounded_by x u a
  rw [liminf_eq]
  apply le_antisymm (Real.sSup_le b (positive i).le)
  apply le_of_forall_pos_le_add
  intro v g
  rw [←sub_le_iff_le_add]
  exact le_csSup ⟨_,fun _ t => b _ t⟩ (p.high x h (sub_lt_self _ g))

theorem alternatives :
    (Tendsto (rel (p.out x) root) atTop atTop ∧ liminf (rel (p.out x) root) atTop = 0) ∨
    ∃ i, recurs x i ∧ (∀ j < i, ¬recurs x j) ∧
      liminf (rel (p.out x) root) atTop = (i:ℝ)+3 := by
  classical
  by_cases h : ∃ i, recurs x i
  · have f := Nat.find_spec h
    have b : ∀ j<Nat.find h, ¬recurs x j := fun _ u => Nat.find_min h u
    exact .inr ⟨_,f,b,p.first_value x f b⟩
  · have e : Tendsto (rel (p.out x) root) atTop atTop :=
      (p.escape_iff x).mpr fun k => after_rows (i:=k+1) (fun j _ r => h ⟨j,r⟩)
    exact .inl ⟨e,unbounded_zero e⟩

#print axioms TP01.Size.after_rows
#print axioms TP01.Size.small_error
#print axioms high
#print axioms bounded_by
#print axioms first_value
#print axioms alternatives
end Strip
end
end TP01.Size
