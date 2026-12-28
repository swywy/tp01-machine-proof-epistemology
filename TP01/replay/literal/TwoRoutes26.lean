/- Under the April toolchain and the original project imports,
  with a local scoped Classical instance at the finite-count lemma:
  (i) the named April witness has no admissible three-term window,
  (ii) a literal positive-index assembly exists, using the original
       CRT and stopping lemmas but recomputing P and L. -/
import April26
import ExactText26
import Apart26
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical
namespace TP01.Text26
noncomputable section

theorem common (n : ℕ) : q 0 ∣ seq_A n := by
  obtain ⟨i,u,v⟩ := exists_interval seq_J J_zero J_strict_mono n
  have h := seq_A_mod i n (Finset.mem_Ico.mpr ⟨u,v⟩) 0 (Nat.zero_le _)
  exact Nat.dvd_of_mod_eq_zero (by simpa using h)

theorem april_breaks : breaks (range seq_A) := by
  rintro _ _ _ ⟨⟨x,rfl⟩,⟨y,rfl⟩,_⟩ h
  exact share (q_prime 0).one_lt (common x) (common y) h.1

theorem april_distinct {A J R p : ℕ → ℕ} (h : Formula A J R p) :
    diverge (range A) (range seq_A) :=
  apart h april_breaks

theorem step_pos (n : ℕ) : 0 < stride q n := by
  unfold stride
  exact Finset.prod_pos fun i _ => (q_prime i).pos

theorem piece (n t : ℕ) : Nonempty (Piece q n t) := by
  obtain ⟨R,_,_,h,g,_,u⟩ := exists_R_P n t
  obtain ⟨L,l,a,b⟩ := exists_L R _ (step_pos n) g
  exact ⟨⟨R,L,l,h,fun i _ y => u i y,a,b⟩⟩

def chosen : Ready q where
  first := q_ge_29 _
  rise := fun _ _ => (Classical.choose_spec exists_strict_mono_primes).1 (Nat.lt_succ_self _)
  prime := fun i _ => q_prime i
  pick := fun n t => Classical.choice (piece n t)

theorem populated : Formula chosen.term chosen.J chosen.R q := chosen.printed

theorem actual_disagreement : diverge (range chosen.term) (range seq_A) :=
  april_distinct populated

theorem exact_positive {A J R : ℕ → ℕ} (h : Formula A J R q) (i : ℕ) : 0<A i := by
  obtain ⟨m,l,u⟩ := exists_interval J h.start h.jumps i
  rw [h.rule _ _ l u]
  exact Nat.add_pos_left (h.base m) _

theorem exact_thick {A J R : ℕ → ℕ} (h : Formula A J R q) : IsThick A :=
  A_is_thick A J h.start h.jumps (exact_positive h) h.amount

theorem exact_mod {A J R : ℕ → ℕ} (h : Formula A J R q) {k : ℕ} (l : 1≤k)
    (m i : ℕ) (t : i ∈ Finset.Ico (J m) (J (m+1))) (u : k ≤ 10 * J m) : q k ∣ A i+k := by
  obtain ⟨r,s⟩ := Finset.mem_Ico.mp t
  rw [h.rule _ _ r s]
  exact divides_add_mul _ _ _ _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨l,u⟩))
    (h.crt _ _ l u)

#print axioms common
#print axioms april_breaks
#print axioms april_distinct
#print axioms step_pos
#print axioms piece
#print axioms populated
#print axioms actual_disagreement
#print axioms exact_positive
#print axioms exact_thick
#print axioms exact_mod
end
end TP01.Text26
