/- TP-01 W. Sparse translations, simultaneous expansion of every majority. -/
import CubeMass
import CubeShift
set_option autoImplicit false
namespace TP01.Cube
open Finset

def cover (m : ℕ) (J U : Finset ℕ) : Finset ℕ :=
  (range m).filter fun x => ∃ y ∈ J, ∃ u ∈ U, (y+u)%m=x

theorem majority (k m : ℕ) (hk : 0<k) (hm : m=2^(32*k))
    (J : Finset ℕ) (sub : J⊆range m) (large : m≤2*J.card) :
    k*(m-(cover m J (shifts m (32*k) k)).card) ≤ 16*m := by
  subst m
  let n := 32*k
  let U := shifts (2^n) n k
  let C := cover (2^n) J U
  have sc : C ⊆ range (2^n) := filter_subset _ _
  let T := range (2^n) \ C
  have ct : T.card=2^n-C.card := by rw [show T=range (2^n) \ C from rfl,card_sdiff_of_subset sc,card_range]
  have h : ∀ x ∈ T, ∀ y ∈ J, k≤ham n x y := by
    intro x hx y hy
    obtain ⟨xx,no⟩ := mem_sdiff.mp hx
    have a := mem_range.mp xx
    have b := mem_range.mp (sub hy)
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,hu,e⟩ := realize (le_refl (2^n)) a b (by omega : ham n x y≤k)
    have eq : (y+u)%(2^n) = x := Eq.trans e (Nat.mod_eq_of_lt a)
    exact no (mem_filter.mpr ⟨xx,y,hy,u,hu,eq⟩)
  have result := expansion k hk (show n = 32*k from rfl) sub large
    (show T⊆range (2^n) from sdiff_subset) h
  rw [ct] at result
  exact result

theorem thin (k m : ℕ) (hm : m=2^(32*k)) :
    (shifts m (32*k) k).card^2 * 2^(8*k) ≤ m := by
  have h := Nat.pow_le_pow_left (sparse k m) 2
  apply (Nat.mul_le_mul_right (2^(8*k)) h).trans
  rw [← pow_mul, ← pow_add, hm, show 12*k*2+8*k=32*k by omega]

theorem sparse_majority (k : ℕ) (hk : 0<k) {m : ℕ} (hm : m=2^(32*k)) :
    ∃ U : Finset ℕ, 0 ∈ U ∧ U ⊆ range m ∧ U.card^2 * 2^(8*k) ≤ m ∧
    ∀ J : Finset ℕ, J ⊆ range m → m ≤ 2 * J.card →
        k * (m - (cover m J U).card) ≤ 16 * m := by
  have mp : 0<m := by rw [hm]; positivity
  exact ⟨shifts m (32*k) k, zero_mem _ _ _,shift_lt mp _ _, thin k m hm,majority k m hk hm⟩

#print axioms majority
#print axioms thin
#print axioms sparse_majority
end TP01.Cube
