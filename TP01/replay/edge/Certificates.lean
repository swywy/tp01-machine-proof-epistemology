/- Handoff before the recipient names an arbitrary real query.
Allow a fixed countable family of certificates of unrestricted content.
Even certifying just one polarity per threshold forces continuum many
distinct handoff labels. The label may depend on the full input. -/
import EndpointCost
import Mathlib.Analysis.Real.Cardinality
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {Z J : Type}

def certifies (G : Cell U T F n → Z) (tests : J → Pred (Cell U T F n))
    (side : ℝ → Prop) :=
  ∀ p : ℝ, 1<p → ∀ A : Cell U T F n, (target p A ↔ side p) →
    ∃ i : J, tests i A ∧ ∀ B : Cell U T F n, G A=G B → tests i B → (target p B ↔ side p)

theorem choose_boundary (h : Cell.divided U T F n) (p : ℝ) (l : 1<p) (z : Prop) :
    ∃ A : Cell U T F n, ¬escapes A.obj.1 ∧ value A.obj.1=p ∧ (target p A ↔ z) := by
  obtain ⟨A,B,e,f,v,w,u,t,_⟩ := pair h l
  by_cases i : z
  · exact ⟨A,e,v,iff_of_true u i⟩
  · exact ⟨B,f,w,iff_of_false t i⟩

theorem conflict {A B : Cell U T F n} {p q : ℝ} (a : ¬escapes A.obj.1)
    (v : value A.obj.1=p) (w : value B.obj.1=q)
    {z : Prop} (x : target p B ↔ z) (y : target q A ↔ z) : ¬p<q := by
  intro u
  have g := x.mp (below (u.trans_eq w.symm))
  exact u.not_ge ((at_most a (y.mpr g)).trans_eq v)

theorem encode (h : Cell.divided U T F n) {G : Cell U T F n → Z}
    {tests : J → Pred (Cell U T F n)} {side : ℝ → Prop} (d : certifies G tests side) :
    ∃ f : ℝ → Set.range G × (J × Prop), Function.Injective f := by
  let p : ℝ → ℝ := fun x => 1 + Real.exp x
  have l : ∀ x, 1 < p x := fun x => lt_add_of_pos_right _ (Real.exp_pos _)
  choose A a v c using fun x => choose_boundary h (p x) (l x) (side (p x))
  choose i k r using fun x => d (p x) (l x) (A x) (c x)
  let f : ℝ → Set.range G × (J × Prop) :=
    fun x => (⟨G (A x),A x,rfl⟩,i x,side (p x))
  refine ⟨f,?_⟩
  intro x y e
  have b : G (A x) = G (A y) := congrArg (fun t => t.1.val) e
  have u : i x=i y := congrArg (fun t => t.2.1) e
  have t : side (p x)=side (p y) := congrArg (fun t => t.2.2) e
  have j : target (p x) (A y) ↔ side (p x) := r x (A y) b (u.symm ▸ k y)
  have m : target (p y) (A x) ↔ side (p x) := (r y (A x) b.symm (u ▸ k x)).trans (iff_of_eq t.symm)
  have same : p x=p y :=
    le_antisymm (le_of_not_gt (conflict (a y) (v y) (v x) m j))
      (le_of_not_gt (conflict (a x) (v x) (v y) j m))
  exact Real.exp_injective (add_left_cancel same)

theorem object_inj :
    Function.Injective (fun a : Cell U T F n => a.obj.1) := by
  rintro ⟨x,a,b⟩ ⟨y,c,d⟩ g
  have e : x=y := Subtype.ext g
  subst y
  rfl

open Cardinal in
theorem cardinal [Countable J] (h : Cell.divided U T F n) {G : Cell U T F n → Z}
    {tests : J → Pred (Cell U T F n)} {side : ℝ → Prop} (d : certifies G tests side) :
    #(Set.range G)=𝔠 := by
  obtain ⟨f,u⟩ := encode h d
  have b := mk_le_of_injective u
  rw [mk_real,mk_prod,lift_id,lift_id] at b
  have i : #(J × Prop) ≤ ℵ₀ := mk_le_aleph0
  have y := b.trans (mul_le_max _ _)
  apply le_antisymm
  · exact mk_range_le.trans ((mk_le_of_injective object_inj).trans_eq mk_set_nat)
  · rcases le_max_iff.mp y with z | z
    · exact (le_max_iff.mp z).resolve_right (fun t => aleph0_lt_continuum.not_ge (t.trans i))
    · exact (aleph0_lt_continuum.not_ge z).elim

theorem simple (tests : J → Pred (Cell U T F n)) (side : ℝ → Prop) (i : J)
    (l : ∀ A, tests i A) :
    certifies (fun A : Cell U T F n => summary A.obj.1) tests side := by
  intro p _ A a
  exact ⟨i,l A,fun _ e _ => (sufficient e p).symm.trans a⟩

#print axioms choose_boundary
#print axioms conflict
#print axioms encode
#print axioms object_inj
#print axioms cardinal
#print axioms simple

end
end TP01.Size.Edge
