/- The same interval bookkeeping as Windows.lean, now with the
normalized amplitude controlled in place of the exponent. -/
import Size
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry
noncomputable section

structure Strip (U : Set ℕ) (row : ℕ → ℕ) where
  edge : ℕ → ℕ
  start : ℕ → ℕ
  initial : edge 0 = 0
  ok : ∀ t, Stage U (row t) t (edge t) (start t) (edge (t+1))

def arrange_from {U : Set ℕ} (v : Tendsto (rel U root) atTop atTop) (row : ℕ → ℕ) : Strip U row := by
  choose left right good using fun t r => next_stage v (row t) t r
  let edge := Nat.rec (motive:=fun _ => ℕ) 0 right
  exact ⟨edge,fun t => left t (edge t),rfl,fun t => good t (edge t)⟩

def arrange {U : Set ℕ} (v : allExponents U) (row : ℕ → ℕ) : Strip U row :=
  arrange_from (quarter (v _ (by norm_num))) row

variable {U : Set ℕ} {row : ℕ → ℕ}

theorem Strip.edges (p : Strip U row) : StrictMono p.edge :=
  strictMono_nat_of_lt_succ fun t => (p.ok t).first.trans (p.ok t).last

theorem Strip.starts (p : Strip U row) : StrictMono p.start :=
  strictMono_nat_of_lt_succ fun t => (p.ok t).last.trans (p.ok (t+1)).first

theorem Strip.locate (p : Strip U row) {N j : ℕ} (h : p.start j ≤ N) :
    ∃ n ≥ j, p.start n ≤ N ∧ N < p.start (n+1) := by
  have hh : ∃ m, N < p.start m := ⟨N+1,p.starts.id_le (N+1)⟩
  have t := Nat.find_spec hh
  have u : j < Nat.find hh := p.starts.lt_iff_lt.mp (h.trans_lt t)
  let n := Nat.find hh-1
  have b : n+1=Nat.find hh := by unfold n; omega
  refine ⟨n,by omega,le_of_not_gt (Nat.find_min hh (show n<Nat.find hh by omega)),?_⟩
  rw [b]
  exact t

namespace Strip
def arrange {U : Set ℕ} (v : allExponents U) (row : ℕ → ℕ) : Strip U row :=
  arrange_from (quarter (v _ (by norm_num))) row

variable {U : Set ℕ} {row : ℕ → ℕ} (p : Strip U row) (x : ℕ → Prop)

def out : Set ℕ := {k | k∈U ∧ ∀ t, p.start t < k → k ≤ p.edge (t+1) →
                  x t → k ∈ thinAt U (row t)}

theorem sub : p.out x ⊆ U := fun _ h => h.1

theorem local_bit {y : ℕ → Prop} {n : ℕ} (h : ∀ t<n, x t ↔ y t) :
    n ∈ p.out x ↔ n ∈ p.out y := by
  have v (t : ℕ) (q : p.start t < n) : t<n := lt_of_le_of_lt (p.starts.id_le t) q
  exact ⟨fun w => ⟨w.1,fun t a b u => w.2 t a b ((h t (v t a)).mpr u)⟩,
         fun w => ⟨w.1,fun t a b u => w.2 t a b ((h t (v t a)).mp u)⟩⟩

theorem index {t j k : ℕ}
    (a : p.edge t < k) (b : k ≤ p.start (t+1))
    (g : p.start j < k) (l : k ≤ p.edge (j+1)) : j=t := by
  rcases lt_trichotomy j t with q|q|q
  · exact (a.not_ge (l.trans (p.edges.monotone q))).elim
  · exact q
  · exact (g.not_ge (b.trans (p.starts.monotone q))).elim

theorem before {t : ℕ} :
    cnt U (p.start t) ≤ cnt (p.out x) (p.start t) + p.edge t := by
  have a := (p.ok t).first.le
  have z : ∀ k, p.edge t<k → k ≤ p.start t → k ∈ U → k ∈ p.out x := by
    intro k l h u
    refine ⟨u,fun j g b _ => ?_⟩
    have e := p.index l (h.trans (p.starts (Nat.lt_succ_self t)).le) g b
    subst j
    exact (g.not_ge h).elim
  have d := incr a z
  have y := cnt_upper U (p.edge t)
  omega

theorem lower_free {t n : ℕ} (h : ¬x t) (a : p.start t ≤ n) (b : n ≤ p.start (t+1)) :
    ((t:ℝ)+2) * root n ≤ (cnt (p.out x) n:ℝ) := by
  have l := (p.ok t).first.trans_le a
  have s : ∀ k, p.edge t < k → k ≤ n → k ∈ U → k ∈ p.out x := by
    intro k z c u
    refine ⟨u,fun j g w hj => ?_⟩
    exact (h ((p.index z (c.trans b) g w) ▸ hj)).elim
  have y := incr l.le s
  have m := cnt_upper U (p.edge t)
  have v : (cnt U n:ℝ) ≤ (cnt (p.out x) n:ℝ) + p.edge t := by
    exact_mod_cast (show cnt U n ≤ cnt (p.out x) n + p.edge t by omega)
  exact le_of_add_le_add_right (((p.ok t).off n a).trans v)

theorem lower_keep {t n : ℕ} (a : p.start t ≤ n) (b : n ≤ p.start (t+1)) :
    (factor (row t)-d t) * root n ≤ (cnt (p.out x) n:ℝ) := by
  have s : ∀ k, p.start t<k → k≤n → k ∈ thinAt U (row t) → k ∈ p.out x := by
    intro k z c u
    refine ⟨u.1,fun j g w _ => ?_⟩
    have e := p.index ((p.ok t).first.trans z) (c.trans b) g w
    subst j
    exact u
  have m := incr a s
  have y := (p.ok t).buffer
  have v := p.before x (t:=t)
  exact ((p.ok t).on n a).trans (Nat.cast_le.mpr (by omega))

theorem spoil {t : ℕ} (h : x t) :
    (cnt (p.out x) (p.edge (t+1)):ℝ) < (factor (row t)+d t) * root (p.edge (t+1)) := by
  have y := (p.ok t).last.le
  have u : ∀ k, p.start t<k → k≤p.edge (t+1) → k∈p.out x → k∈thinAt U (row t) :=
    fun _ a b z => z.2 t a b h
  have s := incr y u
  have v := cnt_upper (p.out x) (p.start t)
  have w : cnt (p.out x) (p.edge (t+1)) ≤ cnt (thinAt U (row t)) (p.edge (t+1))+p.start t := by omega
  have l : (cnt (p.out x) (p.edge (t+1)):ℝ) ≤ (cnt (thinAt U (row t)) (p.edge (t+1)):ℝ)+p.start t := by exact_mod_cast w
  exact l.trans_lt (p.ok t).low

end Strip
#print axioms arrange_from
#print axioms arrange
#print axioms Strip.edges
#print axioms Strip.starts
#print axioms Strip.locate
#print axioms Strip.sub
#print axioms Strip.local_bit
#print axioms Strip.index
#print axioms Strip.before
#print axioms Strip.lower_free
#print axioms Strip.lower_keep
#print axioms Strip.spoil
end
end TP01.Size
