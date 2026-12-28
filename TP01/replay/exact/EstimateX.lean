/-
TP01 W*. Partition into the four (overlapping) upper estimates:
old+old, slot+slot, zero fibre, boundary digits.
-/
import LightX
import ClassifyX
import CountX
import FiberX
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Exact
open TP01.Common (hit)
noncomputable section

def support {k : ℕ} (r : Fin (RParam k)) : Finset ℕ :=
  Finset.range (2*NScale k r.val) ∪
    (buckets k (limitX k r.val) ∪ (fiber (getCfg k r) (limitX k r.val) ∪
      marked k (limitX k r.val)))

theorem support_card {k : ℕ} (r : Fin (RParam k)) :
    (k+1)*(support r).card ≤ 7*limitX k r.val := by
  let N := limitX k r.val
  let F := Finset.range (2*NScale k r.val)
  let G := buckets k N
  let H := fiber (getCfg k r) N
  let I := marked k N
  have a : (k+1)*F.card ≤ N := by
    unfold F
    rw [Finset.card_range]
    have h := Nat.mul_le_mul_right (2*NScale k r.val) (stage_le_m k)
    unfold N limitX
    linarith only [h]
  have b : (k+1)*G.card ≤ 4*N := bucket_bound k N
  have c : (k+1)*H.card ≤ N := fiber_bound _ (full_blocks _ _)
  have d : (k+1)*I.card ≤ N := mark_bound _ _
  have h : (support r).card ≤ F.card+(G.card+(H.card+I.card)) :=
    (Finset.card_union_le F (G ∪ (H ∪ I))).trans (Nat.add_le_add_left
      ((Finset.card_union_le G (H ∪ I)).trans
        (Nat.add_le_add_left (Finset.card_union_le H I) _)) _)
  have w := Nat.mul_le_mul_left (k+1) h
  rw [mul_add,mul_add,mul_add] at w
  change _ ≤ 7*N
  omega

theorem both_slots {k x y : ℕ} {r : Fin (RParam k)}
    (a : Slot k x) (b : Slot k y) (h : x+y < limitX k r.val) : x+y ∈ support r :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (bucket_mem (divisible _ _) h a b))

theorem old_new {k x y : ℕ} {r : Fin (RParam k)}
    (a : old r x) (b : y ∈ Wk k r) (h : x+y < limitX k r.val) : x+y ∈ support r := by
  rcases a.2 with slot|other
  · exact both_slots slot b.2.2.1 h
  apply Finset.mem_union_right
  apply Finset.mem_union_right
  rcases control other b with lin|edge
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,lin⟩)
  · exact Finset.mem_union_right _ (marked_mem (full_blocks _ _) h edge)

theorem opposite {k : ℕ} (r : Fin (RParam k)) {E : Set ℕ}
    (sub : E ⊆ CounterexampleA) (absent : Disjoint E (hubSet k (getCfg k r))) :
    (k+1)*hit (E+E) (limitX k r.val) ≤ 7*limitX k r.val := by
  have covered : (E+E) ∩ Iio (limitX k r.val) ⊆ (support r : Set ℕ) := by
    rintro n ⟨hn,lt⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hn
    rw [Set.mem_Iio] at lt
    have h := classify r sub absent hx (by omega)
    have g := classify r sub absent hy (by omega)
    change x+y ∈ support r
    rcases h with a|a <;> rcases g with b|b
    · have := a.1
      have := b.1
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · exact old_new a b lt
    · rw [add_comm] at lt ⊢
      exact old_new b a lt
    · exact both_slots a.2.2.1 b.2.2.1 lt
  have t := Set.ncard_le_ncard covered (support r).finite_toSet
  rw [Set.ncard_coe_finset] at t
  exact (Nat.mul_le_mul_left _ t).trans (support_card r)

#print axioms support_card
#print axioms both_slots
#print axioms old_new
#print axioms opposite
end
end TP01.Exact
