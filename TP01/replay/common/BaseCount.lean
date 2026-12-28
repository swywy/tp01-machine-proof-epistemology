/-
TP-01 W. Counts on half-open prefixes, and combining the yields of
any finite set of pairwise disjoint, equally long subintervals.
-/
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
set_option autoImplicit false
open Set
namespace TP01.Common
noncomputable section

def hit (Y : Set ℕ) (n : ℕ) := (Y ∩ Iio n).ncard
def miss (Y : Set ℕ) (n : ℕ) := n - hit Y n

theorem hit_le (Y : Set ℕ) (n : ℕ) : hit Y n ≤ n := by
  have h : (Iio n : Set ℕ) = (Finset.range n : Set ℕ) :=
    Set.ext fun _ => Finset.mem_range.symm
  have a : hit Y n ≤ (Iio n).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right (finite_Iio _)
  rwa [h, Set.ncard_coe_finset,Finset.card_range] at a

theorem hit_mono (Y : Set ℕ) {n m : ℕ} (e : n≤m) : hit Y n ≤ hit Y m :=
  Set.ncard_le_ncard (fun _ h => ⟨h.1,h.2.trans_le e⟩)
    ((finite_Iio m).inter_of_right Y)

theorem hit_split (Y : Set ℕ) {a b : ℕ} (ab : a≤b) :
    hit Y b = hit Y a + (Y ∩ Ico a b).ncard := by
  have eq : Y ∩ Iio b = (Y ∩ Iio a) ∪ (Y ∩ Ico a b) := by
    rw [← Set.inter_union_distrib_left, Set.Iio_union_Ico_eq_Iio ab]
  have dj : Disjoint (Y ∩ Iio a) (Y ∩ Ico a b) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact not_lt.mpr hy.2.1 hx.2
  unfold hit
  rw [eq,Set.ncard_union_eq dj ((finite_Iio a).inter_of_right Y)
    ((finite_Ico a b).inter_of_right Y)]

theorem miss_mono (Y : Set ℕ) {a b : ℕ} (ab : a≤b) : miss Y a ≤ miss Y b := by
  have h : (Ico a b : Set ℕ) = (Finset.Ico a b : Set ℕ) :=
    Set.ext fun _ => Finset.mem_Ico.symm
  have u : (Y ∩ Ico a b).ncard ≤ (Ico a b).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right (finite_Ico _ _)
  have hcard : (Ico a b).ncard=b-a := by rw [h,Set.ncard_coe_finset,Nat.card_Ico]
  rw [hcard] at u
  unfold miss
  rw [hit_split Y ab]
  omega

theorem miss_step (Y : Set ℕ) {a b : ℕ} (ab : a≤b) : miss Y b ≤ miss Y a + (b-a) := by
  have := hit_mono Y ab
  unfold miss
  omega

theorem hit_extra {Y : Set ℕ} {a b : ℕ} (ab : a≤b)
    {F : Finset ℕ} (h : ∀ x ∈ F, x ∈ Y ∧ a≤x ∧ x<b) :
    hit Y a + F.card ≤ hit Y b := by
  rw [hit_split Y ab, ← Set.ncard_coe_finset]
  exact Nat.add_le_add_left
    (Set.ncard_le_ncard (fun x hx => h x hx) ((finite_Ico a b).inter_of_right Y)) _

theorem complete_step {Y : Set ℕ} {a b : ℕ} (ab : a≤b)
    (h : ∀ x, a≤x → x<b → x ∈ Y) : miss Y b ≤ miss Y a := by
  have u : hit Y a + (Finset.Ico a b).card ≤ hit Y b := by
    apply hit_extra ab
    intro x hx
    have t := Finset.mem_Ico.mp hx
    exact ⟨h x t.1 t.2,t⟩
  rw [Nat.card_Ico] at u
  unfold miss
  omega

theorem aligned {Y : Set ℕ} (X D K m : ℕ) (Z : Finset ℕ)
    (sub : Z ⊆ Finset.range m)
    (yield : ∀ j ∈ Z, hit Y (X+j*D) + K ≤ hit Y (X+(j+1)*D)) :
    hit Y X + Z.card*K ≤ hit Y (X+m*D) := by
  classical
  induction m generalizing Z with
  | zero =>
    have e : Z=∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      (Nat.not_lt_zero i (Finset.mem_range.mp (sub hi)))
    simp [e]
  | succ m ih =>
    by_cases h : m ∈ Z
    · have low : Z.erase m ⊆ Finset.range m := by
        intro i hi
        obtain ⟨ne,t⟩ := Finset.mem_erase.mp hi
        have := Finset.mem_range.mp (sub t)
        exact Finset.mem_range.mpr (by omega)
      have u := ih (Z.erase m) low (fun _ hj => yield _ (Finset.mem_of_mem_erase hj))
      rw [← Finset.card_erase_add_one h, Nat.add_mul,one_mul,← add_assoc]
      exact (Nat.add_le_add_right u _).trans (yield m h)
    · have low : Z ⊆ Finset.range m := by
        intro i hi
        have ne : i≠m := fun e => h (e ▸ hi)
        have := Finset.mem_range.mp (sub hi)
        exact Finset.mem_range.mpr (by omega)
      exact (ih Z low yield).trans (hit_mono Y (by rw [Nat.succ_mul]; omega))

def Full (Y : Set ℕ) : Prop := ∀ K : ℕ, ∃ N, ∀ n : ℕ, N ≤ n → K*miss Y n ≤ n

def Positive (Y : Set ℕ) : Prop := ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → n ≤ K*hit Y n

def Sparse (Y : Set ℕ) : Prop := ∀ K N : ℕ, ∃ n : ℕ, N ≤ n ∧ K*hit Y n < n

theorem sparse_iff (Y : Set ℕ) : Sparse Y ↔ ¬ Positive Y := by
  simp only [Sparse,Positive,not_exists,not_forall,not_le,exists_prop]

#print axioms hit_split
#print axioms miss_mono
#print axioms hit_extra
#print axioms complete_step
#print axioms aligned
#print axioms sparse_iff
end
end TP01.Common
