/- A concrete primitive recursive source. Membership checks only
bounded inequalities and residues, without an oracle for a selected CRT
solution. A separate proof establishes admissibility and density. -/
import Combined
import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false
open Set Filter
namespace TP01.Effective
open Primrec TP01.Thin TP01.Cubic
noncomputable section

theorem pow_pr : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have r := nat_rec' (α:=ℕ×ℕ) (β:=ℕ) (h:=fun p v => v.2 * p.1)
    snd (const 1) (nat_mul.comp (snd.comp snd) (fst.comp fst)).to₂
  refine r.to₂.of_eq fun x y => ?_
  induction y with
  | zero => exact (pow_zero x).symm
  | succ y ih =>
    rw [pow_succ]
    exact congrArg (fun n => n*x) ih

theorem rem_pr : PrimrecRel fun m p : ℕ => ¬m∣p ∨ m=1 := by
  have q := (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)).not.or
    (Primrec.eq.comp fst (const 1))
  exact q.of_eq fun p => by simp only [Nat.dvd_iff_mod_eq_zero]

theorem prime_pr : PrimrecPred Nat.Prime := by
  refine ((nat_le.comp (const 2) Primrec.id).and
    (PrimrecRel.forall_lt rem_pr |>.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  simp only [Nat.prime_def_lt,imp_iff_not_or,id_eq]

def topPrime (i : ℕ) := Nat.findGreatest Nat.Prime (2^(i+2))

theorem top_pr : Primrec topPrime :=
  nat_findGreatest (p:=fun (_ k : ℕ) => k.Prime)
    (pow_pr.comp (const 2) (nat_add.comp Primrec.id (const 2))) (prime_pr.comp snd)

theorem M_pr : Primrec M :=
  pow_pr.comp (const 2) (pow_pr.comp (nat_add.comp Primrec.id (const 2)) (const 3))

def portion (n : ℕ) : Set ℕ :=
  {x | 10*M n ≤ x ∧ x≤14*M n ∧ x%topPrime n=0 ∧ ∀ i<n, x%topPrime i=1}
def source : Set ℕ := ⋃ n, portion n

theorem portion_pr : PrimrecRel fun n x : ℕ => x ∈ portion n := by
  have r : PrimrecRel fun i x : ℕ => x%topPrime i=1 :=
    Primrec.eq.comp (nat_mod.comp snd (top_pr.comp fst)) (const 1)
  exact (nat_le.comp (nat_mul.comp (const 10) (M_pr.comp fst)) snd).and
    ((nat_le.comp snd (nat_mul.comp (const 14) (M_pr.comp fst))).and
      ((Primrec.eq.comp (nat_mod.comp snd (top_pr.comp fst)) (const 0)).and
        (PrimrecRel.forall_lt r)))

theorem source_pr : PrimrecPred fun x => x∈source := by
  refine ((PrimrecRel.exists_lt portion_pr).comp Primrec.succ Primrec.id).of_eq ?_
  intro x
  constructor
  · rintro ⟨n,_,t⟩
    exact mem_iUnion_of_mem n t
  · intro t
    obtain ⟨n,w⟩ := mem_iUnion.mp t
    have g : n ≤ M n := by
      have v : StrictMono M := by
        intro j k e
        have r := gap e
        omega
      exact v.id_le _
    have z := w.1
    exact ⟨n,by omega,w⟩

#print axioms pow_pr
#print axioms rem_pr
#print axioms prime_pr
#print axioms top_pr
#print axioms M_pr
#print axioms portion_pr
#print axioms source_pr
end
end TP01.Effective
