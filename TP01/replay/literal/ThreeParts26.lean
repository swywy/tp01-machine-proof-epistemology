/- Expose the upper bound before comparison to the lower density.
For positive k use only the congruence for that k. No q 0 congruence
is needed for the literal recipe. -/
import TwoRoutes26
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical
namespace TP01.Text26
noncomputable section
variable {A J R : ℕ → ℕ} {k : ℕ}

theorem to_one {B : Type} {f : B → ℕ} {p : ℕ} (h : ∀ i, p∣f i) :
    MultiplesOf f ⊆ MultiplesOf (fun _ : Unit => p) := by
  rintro x ⟨⟨n,i⟩,rfl⟩
  obtain ⟨t,g⟩ := h i
  exact ⟨(n*t,()),by change n*t*p=n*f i;rw [g];ring⟩

theorem tail_single (s : J 0=0) (g : StrictMono J) {m : ℕ}
    (w : k ≤ 10*J (m+1))
    (u : ∀ j i, i ∈ Finset.Ico (J j) (J (j+1)) → k ≤ 10*J j → q k ∣ A i+k) :
    (MultiplesOf (fun i : {x // x≥J (m+1)} => A i.val+k)).upperDensity ≤ 1/29 := by
  have t : ∀ i : {x // x≥J (m+1)}, q k ∣ A i.val+k := by
    intro i
    obtain ⟨j,a,b⟩ := exists_interval J s g i.val
    have r := g.lt_iff_lt.mp (lt_of_le_of_lt i.property b)
    exact u j i.val (Finset.mem_Ico.mpr ⟨a,b⟩)
      (w.trans (Nat.mul_le_mul_left _ (g.monotone (show m+1≤j by omega))))
  exact (upperDensity_mono (to_one t)).trans ((upperDensity_single_multiple _ (q_prime k).pos).trans
    (inv_q_le k))

theorem first_part (A : ℕ → ℕ) (h : 1≤k) {n : ℕ} (u : 10*n≤k) :
    (MultiplesOf (fun i : Finset.Ico 0 n => A i.val+k)).upperDensity ≤ 1/10 := by
  have g := upperDensity_multiples_le_sum (Finset.Ico 0 n)
    (fun i => A i+k) (fun i _ => (show 0<k from h).trans_le (Nat.le_add_left k (A i)))
  push_cast at g
  refine (g.trans (sum_inv_add_le_card_div A n k h)).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ)<k)]
  linarith only [show (10:ℝ) * n ≤ k by exact_mod_cast u]

theorem middle_part {a b : ℕ} (v : ∀ i, 0<A i)
    (h : (∑ i ∈ Finset.Ico a b, (1:ℝ)/A i) ≤ 2/10) (k : ℕ) :
    (MultiplesOf (fun i : Finset.Ico a b => A i.val+k)).upperDensity ≤ 2/10 := by
  have g := upperDensity_multiples_le_sum (Finset.Ico a b)
    (fun i => A i+k) (fun i _ => Nat.add_pos_left (v i) _)
  push_cast at g
  exact g.trans ((sum_inv_add_le_sum_inv A a b k v).trans h)

theorem upper (h : 1≤k) (s : J 0=0) (g : StrictMono J) (v : ∀ i, 0<A i)
    (b : ∀ m, (∑ i ∈ Finset.Ico (J m) (J (m+1)), (1:ℝ)/A i) ≤ 2/10)
    (u : ∀ j i, i ∈ Finset.Ico (J j) (J (j+1)) → k ≤ 10*J j → q k ∣ A i+k) :
    (MultiplesOf (fun i => A i+k)).upperDensity ≤ 97/290 := by
  obtain ⟨m,l,r,_⟩ := exists_m0 J s g k
  have z := (upperDensity_mono (multiples_union_three A J k m)).trans
    (upperDensity_union_bound _ _ _)
  refine z.trans ?_
  exact (add_le_add (add_le_add (first_part A h l) (middle_part v (b m) k))
    (tail_single s g r u)).trans (by norm_num)

theorem written (v : Formula A J R q) :
    StrictMono A ∧ IsThick A ∧ ∀ k ≥ 1, (MultiplesOf (fun i => A i+k)).upperDensity ≤ 97/290 :=
  ⟨v.seq,exact_thick v,fun _ h => upper h v.start v.jumps (exact_positive v)
    v.cost (exact_mod v h)⟩

theorem april_density (k : ℕ) :
    (MultiplesOf (fun i => seq_A i+k)).upperDensity ≤ 97/290 := by
  rcases eq_zero_or_pos k with rfl|h
  · have u : ∀ i, q 0 ∣ seq_A i + 0 := by simpa using common
    exact (upperDensity_mono (to_one u)).trans ((upperDensity_single_multiple _ (q_prime 0).pos).trans
      ((inv_q_le 0).trans (by norm_num)))
  apply upper h J_zero J_strict_mono seq_A_pos
  · intro m
    rw [seq_A_sum_recip_eq]
    exact (Classical.choose_spec
      (exists_block_params (seq_J m) (seq_A_last m))).2.2.2.2.2.2.2
  · intro m i g l
    exact Nat.dvd_of_mod_eq_zero (seq_A_mod _ _ g _ l)

theorem april_thick : IsThick seq_A := by
  apply A_is_thick seq_A seq_J J_zero J_strict_mono seq_A_pos
  intro m
  rw [seq_A_sum_recip_eq]
  exact (Classical.choose_spec
    (exists_block_params (seq_J m) (seq_A_last m))).2.2.2.2.2.2.1

def prose (A : ℕ → ℕ) := StrictMono A ∧ (∀ i, 0<A i) ∧ IsThick A ∧
  ∀ k ≥ 1, (MultiplesOf (fun i => A i+k)).upperDensity < 3/4

theorem same_answer : prose chosen.term ∧ prose seq_A ∧
    diverge (range chosen.term) (range seq_A) := by
  have h := written populated
  exact ⟨⟨h.1,exact_positive populated,h.2.1,fun _ v => (h.2.2 _ v).trans_lt (by norm_num)⟩,
    ⟨seq_A_strict_mono,seq_A_pos,april_thick,fun k _ => (april_density k).trans_lt (by norm_num)⟩,
    actual_disagreement⟩

theorem read_target :
    ¬(∀ A : ℕ → ℕ, StrictMono A → IsThick A →
        ∀ ε > (0:ℝ), ∃ k : ℕ, 1-ε ≤ (MultiplesOf (fun i => A i+k)).lowerDensity) :=
  Erdos26.erdos_26.variants.tenenbaum.mpr

#print axioms to_one
#print axioms tail_single
#print axioms first_part
#print axioms middle_part
#print axioms upper
#print axioms written
#print axioms april_density
#print axioms april_thick
#print axioms same_answer
#print axioms read_target
#print axioms Erdos26.erdos_26.variants.tenenbaum
#print axioms Erdos26.elementary_thick_sequence_exists
#print axioms Erdos26.multiples_density_bound
#print axioms Erdos26.upperDensity_multiples_le_sum
#print axioms Erdos26.seq_A_mod
#print axioms Erdos26.exists_R_P
#print axioms Erdos26.exists_L
#print axioms Erdos26.counterexample_exists
end
end TP01.Text26
