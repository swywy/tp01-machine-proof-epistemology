/- Import the full original source. All additional declarations are
under TP01.Shift. Prefix and tail refer to the blocks of Erdos26.seqA. -/
import APNOriginal26
import PrefixError
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos26
open scoped Classical
namespace TP01.Shift
open Common
noncomputable section

def mult (A : ℕ → ℕ) (k : ℕ) := MultiplesOf (fun n => A n + k)
def first (k i : ℕ) := ⋃ j ∈ Finset.Icc 1 i, block_multiples_A j k
def rest (k i : ℕ) := ⋃ j ≥ i+1, block_multiples_A j k
def cycle (k i : ℕ) := ∏ y ∈ (Finset.Icc 1 i).sigma A_j, (y.snd+k)

theorem mem_val {x a : ℕ} : x∈M_val a ↔ a∣x := by
  constructor
  · rintro ⟨n,rfl⟩
    exact dvd_mul_left _ _
  · rintro ⟨n,rfl⟩
    exact ⟨n,mul_comm _ _⟩

theorem large {j x : ℕ} (q : 1≤j) (t : x ∈ A_j j) : 10<x := by
  have u := step_valid j q
  obtain ⟨r,a,_,b⟩ := u.1 0 (Nat.zero_le _)
  have y : (10:ℕ)≤10^j :=
    le_trans (by decide : 10 ≤ 10^1) (Nat.pow_le_pow_right (by decide) q)
  have g : 0<x := (Nat.zero_le _).trans_lt (u.2.1 x t)
  exact (y.trans_lt a).trans_le (Nat.le_of_dvd g (by simpa using b x t))

theorem first_positive (n : ℕ) : 10 < seqA n := by
  have g : seqA n ∈ seqA_set := by rw [←seqA_range];exact mem_range_self _
  obtain ⟨j,y⟩ := mem_iUnion.mp g
  obtain ⟨q,x⟩ := mem_iUnion.mp y
  exact large q x

theorem nonzero (k i : ℕ) : 0<cycle k i := by
  unfold cycle
  apply Finset.prod_pos
  intro y u
  obtain ⟨g,t⟩ := Finset.mem_sigma.mp u
  have b := large (Finset.mem_Icc.mp g).1 t
  omega

theorem generator (k i x : ℕ) : x∈first k i ↔
    ∃ y∈(Finset.Icc 1 i).sigma A_j, (y.snd+k) ∣ x := by
  rw [first,bUnion_block_multiples_A_eq_sigma]
  simp only [Set.mem_iUnion,exists_prop,mem_val]

theorem periodic (k i : ℕ) : repeats (first k i) (cycle k i) := by
  intro x
  rw [generator,generator]
  apply exists_congr
  intro y
  apply and_congr_right
  intro u
  exact Nat.dvd_add_left (Finset.dvd_prod_of_mem (fun y => y.snd+k) u)

theorem included (k i : ℕ) : first k i ⊆ mult seqA k := by
  intro x g
  obtain ⟨y,u,d⟩ := (generator k i x).mp g
  obtain ⟨w,t⟩ := Finset.mem_sigma.mp u
  have l : y.snd ∈ seqA_set :=
    mem_iUnion_of_mem y.fst (mem_iUnion_of_mem (Finset.mem_Icc.mp w).1 t)
  rw [←seqA_range] at l
  obtain ⟨n,h⟩ := l
  rw [←h] at d
  obtain ⟨m,rfl⟩ := d
  exact ⟨(m,n),mul_comm _ _⟩

theorem covered (k i : ℕ) : mult seqA k ⊆ first k i ∪ rest k i := by
  intro x d
  obtain ⟨j,z⟩ := mem_iUnion.mp (seqA_multiples_subset k d)
  obtain ⟨u,y⟩ := mem_iUnion.mp z
  rcases le_or_gt j i with h|h
  · exact .inl (mem_iUnion_of_mem j (mem_iUnion_of_mem (Finset.mem_Icc.mpr ⟨u,h⟩) y))
  · exact .inr (mem_iUnion_of_mem j (mem_iUnion_of_mem (Nat.succ_le_of_lt h) y))

#print axioms mem_val
#print axioms large
#print axioms first_positive
#print axioms nonzero
#print axioms generator
#print axioms periodic
#print axioms included
#print axioms covered
end
end TP01.Shift
