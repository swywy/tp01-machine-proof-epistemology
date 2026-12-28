/- Turn the future minimum from the thinning lemma into a bounded search
when the excess eventually dominates the integer square root. The
constant K can be chosen once for a given source. No procedure for
inferring K uniformly from arbitrary source codes is presumed. -/
import Combined
set_option autoImplicit false
open Set Filter
namespace TP01.Effective
open Primrec Thin Range
open scoped Classical
noncomputable section
variable {A : Set ℕ} {t : ℕ → ℕ}

theorem count_pr (a : PrimrecPred fun k => k∈A) : Primrec (cnt A) := by
  let next := fun i s : ℕ => if i+1∈A then s+1 else s
  have p : Primrec₂ next := Primrec.ite (a.comp (succ.comp fst)) (succ.comp snd) snd
  refine (nat_rec₁ 0 p).of_eq fun n => ?_
  induction n with
  | zero => exact (cnt_zero _).symm
  | succ n ih =>
    rw [cnt_step]
    exact congrArg (next n) ih

def H (K n : ℕ) := max K ((n+1)*(n+1))
def valid (A : Set ℕ) (t : ℕ → ℕ) (K n d : ℕ) :=
  ∀ j < H K n, j<n ∨ d ≤ held A t j

theorem bounded (h : ∀ᶠ j in atTop, Nat.sqrt j ≤ held A t j) :
    ∃ K, ∀ n, drop A t n = Nat.findGreatest (valid A t K n) n := by
  obtain ⟨K,g⟩ := eventually_atTop.mp h
  refine ⟨K,fun n => ?_⟩
  have l : drop A t n ≤ n :=
    (low A t (le_refl n)).trans ((Nat.sub_le _ _).trans (cnt_upper _ _))
  have v : valid A t K n (drop A t n) := by
    intro j _
    exact or_iff_not_imp_left.mpr fun u => low A t (le_of_not_gt u)
  have s := Nat.findGreatest_spec l v
  refine le_antisymm (Nat.le_findGreatest l v) ?_
  obtain ⟨m,w,z⟩ := attains A t n
  have q : m < H K n := by
    by_contra! y
    have a := g m (le_trans (le_max_left _ _) y)
    have b : n+1≤Nat.sqrt m := Nat.le_sqrt.mpr (le_trans (le_max_right _ _) y)
    omega
  exact ((s m q).resolve_left w.not_gt).trans_eq z

theorem valid_pr (a : PrimrecPred fun k => k∈A) (b : Primrec t) (K : ℕ) :
    PrimrecRel (valid A t K) := by
  have w : Primrec (held A t) := nat_sub.comp (count_pr a) b
  have r : PrimrecRel fun j (v : ℕ×ℕ) => j<v.1 ∨ v.2≤held A t j :=
    (nat_lt.comp fst (fst.comp snd)).or (nat_le.comp (snd.comp snd) (w.comp fst))
  have u : Primrec (H K) := nat_max.comp (const K) (nat_mul.comp succ succ)
  exact ((PrimrecRel.forall_mem_list r).comp (list_range.comp (u.comp fst)) Primrec.id).of_eq
    (fun _ => by simp only [valid,List.mem_range,id_eq])

theorem drop_pr (a : PrimrecPred fun k => k∈A) (b : Primrec t)
    (h : ∀ᶠ j in atTop, Nat.sqrt j ≤ held A t j) : Primrec (drop A t) := by
  obtain ⟨K,r⟩ := bounded h
  exact (nat_findGreatest Primrec.id (valid_pr a b K)).of_eq fun n => (r n).symm

theorem select_pr (a : PrimrecPred fun k => k∈A) (b : Primrec t)
    (h : ∀ᶠ j in atTop, Nat.sqrt j ≤ held A t j) :
    PrimrecPred fun k => k∈select A t := by
  have p := drop_pr a b h
  exact a.and (Primrec.eq.comp (p.comp (nat_sub.comp Primrec.id (const 1))) p)

#print axioms count_pr
#print axioms bounded
#print axioms valid_pr
#print axioms drop_pr
#print axioms select_pr
end
end TP01.Effective
