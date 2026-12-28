/-
TP01. Modify the zone basis at zero or one scales. Its full double,
and obstruction to a split with syndetic self-sums, are preserved.
Exactly one previously valid local inference can be lost.
-/
import FiniteTransfer
set_option autoImplicit false
namespace TP01.Scales
open Zone FiniteTransfer
variable {n : Nat}

def altered (d : Option (Fin n)) (x : Nat) :=
  Zone.A x ∨ ∃ i, d = some i ∧ x = lo i.val

def step (B : Nat → Prop) (j : Nat) :=
  ∀ a b, B a → B b → 1100*t j ≤ a+b → a+b ≤ 1100*t j+j →
    a = center j ∨ b = center j

theorem basis_unchanged (d : Option (Fin n)) : exactBasis (altered d) := by
  intro k
  obtain ⟨a,b,u,v,h⟩ := Zone.basis k
  exact ⟨a,b,.inl u,.inl v,h⟩

theorem obstruction_unchanged (d : Option (Fin n)) : forbids (altered d) := by
  apply extend_gap (N:=lo n) two_examples.1.2.1
  rintro x p (u|⟨i,_,rfl⟩)
  · exact u
  · have := Zone.mono (Nat.le_of_lt i.isLt)
    unfold lo at p
    omega

theorem untouched {d : Option (Fin n)} {j : Fin n} (h : d ≠ some j)
    {x : Nat} (m : altered d x) (l : lo j.val ≤ x) (r : x ≤ hi j.val) :
    x = center j.val := by
  rcases m with m|⟨i,e,rfl⟩
  · exact m _ l r
  · have ne : i.val ≠ j.val := fun g => h (e.trans (congrArg some (Fin.ext g)))
    by_cases lt : i.val < j.val
    · have a := Zone.separation lt
      obtain ⟨b,c⟩ := Zone.safety j.val
      unfold lo at l
      unfold hi at a
      omega
    · have a := Zone.separation (show j.val < i.val by omega)
      obtain ⟨b,c⟩ := Zone.safety i.val
      unfold lo at r
      omega

theorem step_iff (d : Option (Fin n)) (j : Fin n) :
    step (altered d) j.val ↔ d ≠ some j := by
  constructor
  · intro u e
    have b : altered d (lo j.val) := .inr ⟨j,e,rfl⟩
    have bad := u _ _ b b (by unfold lo;omega) (by unfold lo;omega)
    have p := Zone.power j.val
    unfold lo center at bad
    omega
  · intro e a b x y l r
    by_cases q : lo j.val ≤ a
    · exact .inl (untouched e x q (by unfold hi;omega))
    · unfold lo at q
      exact .inr (untouched e y (by unfold lo;omega) (by unfold hi;omega))

theorem family (d : Option (Fin n)) :
    exactBasis (altered d) ∧ forbids (altered d) ∧
      ∀ j : Fin n, step (altered d) j.val ↔ d ≠ some j :=
  ⟨basis_unchanged d,obstruction_unchanged d,step_iff d⟩

#print axioms basis_unchanged
#print axioms obstruction_unchanged
#print axioms untouched
#print axioms step_iff
#print axioms family
end TP01.Scales
