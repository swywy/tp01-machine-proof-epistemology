/- The upper bound needs two stable limits, not three. The coefficient
and starting point can be paired in one existential quantifier. -/
import Coverage
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section

theorem pair_test (A : Set ℕ) : ample A root ↔
    ∃ k, ∀ t, d (row k) ≤ rel A root (col k+t) := by
  rw [condition_low]
  constructor
  · rintro ⟨i,N,u⟩
    exact ⟨Nat.pair i N,by simpa only [row_pair,col_pair] using u⟩
  · rintro ⟨k,u⟩
    exact ⟨_,_,u⟩

theorem upper {U : Set ℕ} {b : ℕ} : Height (Inquiry.test b) 2 (label (U:=U)) := by
  let J := fun k t (A : Domain U) => d (row k) ≤ rel A.1 root (col k+t)
  have u : label (U:=U)=(fun A => ∃ k, ∀ t, J k t A) :=
    funext fun _ => propext (pair_test _)
  rw [u]
  refine height_ex (f:=fun k A => ∀ t, J k t A) (fun k => ?_)
  exact height_all (f:=J k) (fun t => atom (col k+t) (fun z => d (row k)≤z))

theorem with_values {U : Set ℕ} {b : ℕ} :
    Height (more number b) 0 (label (U:=U)) := by
  rw [Height]
  intro A
  refine ⟨∅,fun B w _ => ?_⟩
  change ample A.1 root ↔ ample B.1 root
  have h : value A.1=value B.1 := congrArg Prod.fst w
  have t : escapes A.1=escapes B.1 := congrArg Prod.snd w
  have s : ∀ X, ample X root ↔ 0<value X ∨ escapes X := by
    intro X
    by_cases g : escapes X
    · exact iff_of_true (unbounded_ampleness g).1 (.inr g)
    · change _ ↔ finitePos X root ∨ escapes X
      rw [or_iff_left g,fixed_iff]
      exact ⟨fun y => ⟨y,g⟩,And.left⟩
  rw [s,s,h,t]

#print axioms pair_test
#print axioms upper
#print axioms with_values
end
end TP01.Sampling
