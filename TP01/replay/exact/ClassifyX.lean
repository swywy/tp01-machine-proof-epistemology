/-
TP01 W*. Classify each summand from the colour missing all selected hubs.
The current W begins two periods early. Later configurations cannot enter
below limitX. Earlier W's are covered by the very same slot constraint.
-/
import StageX
set_option autoImplicit false
open Set
namespace TP01.Exact

def old {k : ℕ} (r : Fin (RParam k)) (x : ℕ) : Prop :=
  x < NScale k r.val ∧ (Slot k x ∨ x ∈ Jk k ∨ x ∈ Hk k \ hubSet k (getCfg k r))

theorem classify {k : ℕ} (r : Fin (RParam k)) {E : Set ℕ}
    (sub : E ⊆ CounterexampleA) (absent : Disjoint E (hubSet k (getCfg k r)))
    {x : ℕ} (hx : x ∈ E) (lt : x < limitX k r.val) : old r x ∨ x ∈ Wk k r := by
  have sc := scale_chain k
  have M := M_end_ge_16 k
  have left := start_le k r.val
  have room := early k r.val
  have tiny : x < L0 k → old r x := fun h => ⟨by omega,Or.inl (small_slot h)⟩
  rcases sub hx with h|h
  · exact .inl (tiny (by rw [Set.mem_Iio] at h;omega))
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  obtain ⟨l,b⟩ := GadgetK_subset_Ico i hi
  rcases lt_trichotomy i k with earlier|eq|later
  · have a := b.trans_le (M_end_strictMono.monotone earlier)
    exact .inl (tiny (by omega))
  · subst i
    rcases hi with ((I|J)|H)|W
    · exact .inl (tiny I.2)
    · exact .inl ⟨J.2.1.trans_le left,.inr (.inl J)⟩
    · obtain ⟨j,u,rfl⟩ := H
      have hb := (hub_bounds k j u).2.2
      exact .inl ⟨by omega,.inr (.inr ⟨⟨j,u,rfl⟩,Set.disjoint_left.mp absent hx⟩)⟩
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp W
      rcases lt_trichotomy t.val r.val with a|a|a
      · exact .inl ⟨ht.2.1.trans_le ((NScale_strictMono k).monotone a),.inl ht.2.2.1⟩
      · exact .inr (Fin.ext a ▸ ht)
      · have b' : NScale k (r.val+1) ≤ x+2*PParam k := ((NScale_strictMono k).monotone a).trans ht.1
        omega
  · have b' := ((NScale_strictMono k).monotone r.isLt)
    rw [←M_end_succ] at b'
    have c : NScale k (r.val+1) ≤ x := (b'.trans (M_end_strictMono.monotone later)).trans l
    omega

#print axioms classify
end TP01.Exact
