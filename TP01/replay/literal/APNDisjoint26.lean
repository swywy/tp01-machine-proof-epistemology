/- Consecutive triples in the actual APN attachment. -/
import Apart26
import ShiftedBlocks
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical
namespace TP01.Text26
noncomputable section
variable {j x y z : ℕ}

theorem another (u : 1≤j) (v : y∈A_j j) : ∃ w∈A_j j,w≠y := by
  by_contra! h
  have g : A_j j={y} := by
    ext w
    rw [Finset.mem_singleton]
    exact ⟨h w,fun e => e.symm ▸ v⟩
  have b := (step_valid j u).2.2.1
  rw [g,Finset.sum_singleton] at b
  have t : (10:ℝ)<y := by exact_mod_cast Shift.large u v
  exact (one_div_lt_one_div_of_lt (by norm_num) t).not_ge b

theorem interval_closed (u : 1≤j) (v : x∈A_j j) (w : z∈A_j j) (t : y∈seqA_set)
    (a : x≤y) (b : y≤z) : y∈A_j j := by
  obtain ⟨k,d⟩ := mem_iUnion.mp t
  obtain ⟨h,e⟩ := mem_iUnion.mp d
  rcases lt_trichotomy k j with g|rfl|g
  · exact (a.not_gt (A_j_disjoint_lt k j h u g y e x v)).elim
  · exact e
  · exact (b.not_gt (A_j_disjoint_lt j k u h g z w y e)).elim

theorem together (u : 1≤j) (v : x∈A_j j) (w : y∈A_j j) : ¬x.Coprime y := by
  obtain ⟨p,_,pr,d⟩ := (step_valid j u).1 0 (Nat.zero_le _)
  exact share pr.one_lt (by simpa using d x v : p ∣ x) (by simpa using d y w)

theorem no_three : breaks (range seqA) := by
  rw [seqA_range]
  rintro x y z ⟨a,b,c,r,t,h⟩ ⟨p,q⟩
  obtain ⟨j,s⟩ := mem_iUnion.mp b
  obtain ⟨u,v⟩ := mem_iUnion.mp s
  obtain ⟨w,l,g⟩ := another u v
  have m : w∈seqA_set := mem_iUnion_of_mem j (mem_iUnion_of_mem u l)
  by_cases e : x<w
  · have zle := le_of_not_gt (show ¬ w<z from fun f => g (h w m e f))
    exact together u v (interval_closed u v l c t.le zle) q
  · exact together u (interval_closed u l v a (le_of_not_gt e) r.le) v p

theorem release_distinct {A J R q : ℕ → ℕ} (v : Formula A J R q) :
    diverge (range A) (range seqA) :=
  apart v no_three

#print axioms another
#print axioms interval_closed
#print axioms together
#print axioms no_three
#print axioms release_distinct
end
end TP01.Text26
