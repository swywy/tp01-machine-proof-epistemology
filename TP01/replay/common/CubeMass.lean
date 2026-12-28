/- TP-01 W. Unnormalized concentration bound via a nearest element. -/
import CubeBase

set_option autoImplicit false
namespace TP01.Cube
open Finset

private theorem cauchy_zero {m : ℕ} (f : ℕ → ℤ)
    {J : Finset ℕ} (sub : J ⊆ range m) (size : m ≤ 2*J.card)
    (hz : ∀ x ∈ J, f x=0) :
    2*(∑ i ∈ range m, f i)^2 ≤ (m:ℤ) * ∑ i ∈ range m, f i^2 := by
  let K := range m \ J
  have sumK : ∑ i ∈ K, f i = ∑ i ∈ range m, f i := by
    apply sum_subset (show K ⊆ range m from sdiff_subset)
    intro x hx no
    exact hz x (Classical.byContradiction fun n => no (mem_sdiff.mpr ⟨hx,n⟩))
  have sqK : ∑ i ∈ K, f i^2 = ∑ i ∈ range m, f i^2 := by
    apply sum_subset (show K ⊆ range m from sdiff_subset)
    intro x hx no
    rw [hz x (Classical.byContradiction fun n => no (mem_sdiff.mpr ⟨hx,n⟩))]
    simp
  have cardK : 2*K.card≤m := by
    unfold K
    rw [card_sdiff_of_subset sub,card_range]
    omega
  have cs : (∑ i ∈ K, f i)^2 ≤ (K.card:ℤ) * ∑ i ∈ K, f i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq K (fun _ => (1:ℤ)) f
  rw [sumK,sqK] at cs
  have hsq : (0:ℤ) ≤ ∑ i ∈ range m, f i^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hh : 2*(K.card:ℤ)≤(m:ℤ) := by exact_mod_cast cardK
  linarith only [cs, mul_le_mul_of_nonneg_right hh hsq]

theorem concentration (n : ℕ) (f : ℕ → ℤ) (hl : Lip n f)
    {J : Finset ℕ} (sub : J ⊆ range (2^n)) (size : 2^n ≤ 2*J.card)
    (hz : ∀ x ∈ J, f x=0)
    {T : Finset ℕ} (small : T ⊆ range (2^n)) {k : ℕ}
    (far : ∀ x ∈ T, (k:ℤ)≤f x) : 2 * k^2 * T.card ≤ n * 2^n := by
  have d := variance n f hl
  have c := cauchy_zero f sub size hz
  push_cast at c
  have u : 2 * (∑ i ∈ range (2^n), f i^2) ≤ (n:ℤ)*2^n := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^n)
    linarith only [d,c]
  have s : (T.card:ℤ)*(k:ℤ)^2 ≤ ∑ i ∈ range (2^n), f i^2 := by
    calc
      _ = ∑ _i ∈ T, (k:ℤ)^2 := by simp
      _ ≤ ∑ i ∈ T, f i^2 := sum_le_sum fun i hi =>
        sq_le_sq' (by have := far i hi; omega) (far i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg small fun i _ _ => sq_nonneg _
  have res : 2*(k:ℤ)^2*(T.card:ℤ)≤(n:ℤ)*2^n := by linarith only [u,s]
  exact_mod_cast res

theorem expansion (k : ℕ) (hk : 0<k) {n : ℕ} (hn : n=32*k) {J : Finset ℕ}
    (sub : J ⊆ range (2^n)) (size : 2^n ≤ 2*J.card)
    {T : Finset ℕ} (small : T ⊆ range (2^n))
    (far : ∀ x ∈ T, ∀ y ∈ J, k≤ham n x y) :
    k*T.card≤16*2^n := by
  have jp : J.Nonempty := by
    have : 0<(2:ℕ)^n := by positivity
    exact card_pos.mp (by omega)
  have haveMin : ∀ x : ℕ, ∃ y ∈ J, ∀ z ∈ J, ham n x y ≤ ham n x z :=
    fun x => exists_min_image J (ham n x) jp
  choose g ing opt using haveMin
  let f := fun i : ℕ => (ham n i (g i):ℤ)
  have hl : Lip n f := by
    intro x _ y _
    have a := opt x (g y) (ing y)
    have b := triangle n x y (g y)
    unfold f
    omega
  have hz : ∀ i ∈ J, f i=0 := by
    intro i hi
    have a := opt i i hi
    rw [self] at a
    unfold f
    omega
  have hf : ∀ i ∈ T, (k:ℤ)≤f i := by
    intro i hi
    unfold f
    exact_mod_cast far i hi (g i) (ing i)
  have a := concentration n f hl sub size hz small hf
  rw [hn] at a ⊢
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*k)
  linarith only [a]

#print axioms concentration
#print axioms expansion
end TP01.Cube
