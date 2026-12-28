/- Use the very same auxiliary parameters as the reconstructed APN branch. -/
import SphereEdge
import RankLoss
import ValidB
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.Sphere
open Printed Quadratic NamedB
open Thin (largeFor)
noncomputable section
open scoped Classical
variable {p K : ℕ → ℕ} {m : ℕ} {c : ℝ}

theorem canonical (v : primeSpec p) (n : ℕ) : residues p v n < run p n := by
  have hp : 0 < run p n := by unfold run prior; exact Finset.prod_pos fun i _ => (v.2.2.1 i).pos
  have t (i : ℕ) (h : i≤n) : p i ∣ run p n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have y := residues_fit _ v n
  let r := residues p v n % run p n
  have z : residues p v n ≤ r := by
    unfold residues
    apply Nat.find_min'
    refine ⟨?_,?_⟩
    · unfold r
      rw [Nat.mod_mod_of_dvd _ (t n le_rfl)]
      exact y.1
    · intro i h
      unfold r
      rw [Nat.mod_mod_of_dvd _ (t i h.le)]
      exact y.2 i h
  exact z.trans_lt (Nat.mod_lt _ hp)

theorem synchronized (v : primeSpec p) (h : 2 ≤ m) (w : Wide m K) :
    Plan m p (residues p v) K := by
  refine ⟨h,v.1,fun i => (v.2.2.2 i).trans (Nat.pow_le_pow_left (by decide) _),
    ?_,canonical v,fun i => (residues_fit _ v i).1,fun i j => (residues_fit _ v j).2 i,w⟩
  intro i j u
  apply (Nat.coprime_primes (v.2.2.1 _) (v.2.2.1 _)).mpr
  rcases u.lt_or_gt with d|d
  · exact v.2.1 i j d
  · exact (v.2.1 j i d).symm

def question (c : ℝ) (A : Set ℕ) := IsGood A ∧ largeFor c A

theorem claim_text {R} (h : 0<c) (a : allowed m c) (t : Plan m p R K) :
    question c (body m p R K) := by
  have g := (freedom a.1).mp a
  have w := (t.exact c).mpr (g.trans (half_lt_self h))
  exact ⟨⟨t.legal.1,fun i x j y k z d l r => (t.legal.2 i x j y k z l r d).elim⟩,w⟩

theorem claim_public (h : 0<c) (v : primeSpec p) :
    question c (witness c p v) := by
  obtain ⟨_,_,t,_,w⟩ := stage_valid h v
  exact ⟨⟨t.1,fun a u b z d y r l g => (t.2 a u b z d y l g r).elim⟩,w⟩

theorem coefficient (h : 0<c) (v : primeSpec p) (u : Dyadic p) (d : ℝ) :
    largeFor d (witness c p v) ↔ cut (parameter c) < d := by
  have w := (dyadic_case h v u (residues_fit _ v)).2.2
  exact (w.2.2.2.2 d).1

#print axioms canonical
#print axioms synchronized
#print axioms claim_text
#print axioms claim_public
#print axioms coefficient
end
end TP01.Sphere
