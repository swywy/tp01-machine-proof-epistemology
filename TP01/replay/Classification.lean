/- TP01. Import the real SandorA in the pinned APN file. Together with the
   four internally proved roles, it completes the five-case classification. -/
import APNSandor
import FCAPI
import Discard
-- Local bridge theorems are not entries in the Formal Conjectures catalogue.
set_option linter.style.copyright false
set_option linter.style.category_attribute false
set_option linter.style.ams_attribute false
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Witness
open Erdos741

theorem factors (n : ℕ) : split1 n ∈ SandorA ∧ split2 n ∈ SandorA :=
  ⟨.inl (.inl ⟨n,rfl⟩),.inl (.inr ⟨n,rfl⟩)⟩

theorem sandor_grid : residueCover SandorA := by
  constructor
  · intro n
    obtain ⟨x,y⟩ := factors (4*n)
    have a := split1_mod (4*n)
    have b := split_add (4*n)
    exact ⟨_,x,_,y,b,by omega,by omega⟩
  · intro n
    obtain ⟨x,y⟩ := factors (4*n+3)
    have a := split1_mod (4*n+3)
    have b := split_add (4*n+3)
    exact ⟨_,x,_,y,b,by omega,by omega⟩

theorem roleS : profile SandorA True False False := by
  apply roleN SandorA_add_SandorA_eq_univ _ sandor_grid
  rintro T O e d ⟨p,h⟩
  exact SandorA_no_valid_partition T O e d
    ⟨(Interfaces.positive _).mpr p,(Interfaces.positive _).mpr h⟩

theorem sandor_loose : Loose SandorA := by
  apply discard (D:=B1) (E:=B2) (fun _ h => .inl (.inl h)) (fun _ h => .inl (.inr h)) _
    B1_sum_ncard B2_sum_ncard (roleS.2.1.mpr trivial)
  intro n
  exact ⟨split1 n,⟨n,rfl⟩,split2 n,⟨n,rfl⟩,split_add n,split1_mod n⟩

theorem five (n l g : Prop) : (∃ Y, profile Y n l g) ↔ (l → n ∧ g) :=
  classify roleS n l g

theorem five_FC (n l g : Prop) :
    (∃ Y : Set ℕ, Y+Y=Set.univ ∧
      (blocks (fun X => X.HasPosDensity) Y ↔ n) ∧
      (blocks (fun X => 0 < X.lowerDensity) Y ↔ l) ∧
      (blocks (fun X => IsSyndetic X) Y ↔ g)) ↔ (l → n ∧ g) := by
  have eqN : (fun X : Set ℕ => X.HasPosDensity) = Exact.natural_pos :=
    funext fun X => propext (Interfaces.positive X)
  have eqL : (fun X : Set ℕ => 0 < X.lowerDensity) =
      (fun X : Set ℕ => 0 < liminf (Common.ratio X) atTop) := by
    funext X
    rw [Interfaces.lower]
  rw [eqN,eqL]
  exact five n l g

#print axioms factors
#print axioms sandor_grid
#print axioms roleS
#check sandor_loose
#print axioms sandor_loose
#check five
#print axioms five
#check five_FC
#print axioms five_FC
end TP01.Witness
