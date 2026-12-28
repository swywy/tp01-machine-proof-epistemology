/- One bit per window controls membership. All sets are subsets of U.
Pointwise claims about each decision at a window endpoint are verified
here; no passage to a limit or regularity assumption on a learner. -/
import Stages
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range
noncomputable section

theorem incr {A B : Set ℕ} {n m : ℕ} (h : n ≤ m)
    (u : ∀ k, n < k → k ≤ m → k ∈ A → k ∈ B) :
    cnt A m + cnt B n ≤ cnt B m + cnt A n := by
  induction m, h using Nat.le_induction with
  | base => omega
  | succ m h ih =>
    have r := ih fun k a b => u k a (Nat.le_succ_of_le b)
    rw [cnt_step, cnt_step B m]
    by_cases s : m+1 ∈ A
    · rw [if_pos s,if_pos (u _ (Nat.lt_succ_of_le h) le_rfl s)]
      omega
    · rw [if_neg s]
      split <;> omega

namespace Plan
variable {U : Set ℕ} {row : ℕ → ℕ} (p : Plan U row) (x : ℕ → Prop)

def out : Set ℕ := {k | k∈U ∧ ∀ t, p.start t < k → k ≤ p.edge (t+1) →
                  x t → k ∈ slice U (d (row t))}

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
  have a := (p.ok t).before.le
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
    meets (p.out x) (d (t+1)) n := by
  have l := (p.ok t).before.trans_le a
  have s : ∀ k, p.edge t < k → k ≤ n → k ∈ U → k ∈ p.out x := by
    intro k z c u
    refine ⟨u,fun j g w hj => ?_⟩
    exact (h ((p.index z (c.trans b) g w) ▸ hj)).elim
  have y := incr l.le s
  have m := cnt_upper U (p.edge t)
  have v : (cnt U n:ℝ) ≤ (cnt (p.out x) n:ℝ) + p.edge t := by
    exact_mod_cast (show cnt U n ≤ cnt (p.out x) n + p.edge t by omega)
  exact le_of_add_le_add_right (((p.ok t).free n a).trans v)

theorem lower_keep {t n : ℕ} (a : p.start t ≤ n) (b : n ≤ p.start (t+1)) :
    meets (p.out x) (d (row t)) n := by
  have s : ∀ k, p.start t<k → k≤n → k ∈ slice U (d (row t)) → k ∈ p.out x := by
    intro k z c u
    refine ⟨u.1,fun j g w _ => ?_⟩
    have e := p.index ((p.ok t).before.trans z) (c.trans b) g w
    subst j
    exact u
  have m := incr a s
  have y := (p.ok t).surplus
  have v := p.before x (t:=t)
  exact ((p.ok t).keep n a).trans (Nat.cast_le.mpr (by omega))

theorem spoil {t : ℕ} (h : x t) :
    ¬meets (p.out x) (e (row t) t) (p.edge (t+1)) := by
  have y := (p.ok t).after.le
  have u : ∀ k, p.start t<k → k≤p.edge (t+1) → k∈p.out x → k∈slice U (d (row t)) :=
    fun _ a b z => z.2 t a b h
  have s := incr y u
  have v := cnt_upper (p.out x) (p.start t)
  have w : cnt (p.out x) (p.edge (t+1)) ≤ cnt (slice U (d (row t))) (p.edge (t+1))+p.start t := by omega
  have l : (cnt (p.out x) (p.edge (t+1)):ℝ) ≤ (cnt (slice U (d (row t))) (p.edge (t+1)):ℝ)+p.start t := by exact_mod_cast w
  exact (l.trans_lt (p.ok t).loss).not_ge

#print axioms TP01.Inquiry.incr
#print axioms sub
#print axioms local_bit
#print axioms index
#print axioms before
#print axioms lower_free
#print axioms lower_keep
#print axioms spoil
end Plan
end
end TP01.Inquiry
