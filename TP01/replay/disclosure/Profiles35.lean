/- Rows with a prescribed histogram, and truthful messages opening b named cells. -/
import Delegation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
set_option autoImplicit false
namespace TP01.Disclose
open Finset
open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I]

def histogram (x : I → C) (c : C) := Fintype.card { i // x i = c }

theorem reorder (x y : I → C) (h : histogram x = histogram y) :
    ∃ p : Equiv.Perm I, ∀ i, x (p i) = y i := by
  let lift (c : C) : {i // y i = c} ≃ {i // x i = c} :=
    Fintype.equivOfCardEq (congrFun h.symm c)
  let p := (Equiv.sigmaFiberEquiv y).symm.trans
      ((Equiv.sigmaCongrRight lift).trans (Equiv.sigmaFiberEquiv x))
  exact ⟨p,fun i => (lift (y i) ⟨i,rfl⟩).property⟩

theorem keep (x y : I → C) (h : histogram x = histogram y)
    (s : Finset I) (agree : ∀ i ∈ s, x i = y i) :
    ∃ p : Equiv.Perm I, (∀ i, x (p i) = y i) ∧ (∀ i ∈ s, p i = i) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp⟩ := reorder x y h
    exact ⟨p,hp,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨p,hp,fixed⟩ := ih (fun z hz => agree z (mem_insert_of_mem hz))
    have same : x (p i) = x i := (hp i).trans (agree i (mem_insert_self ..)).symm
    refine ⟨p.trans (Equiv.swap (p i) i),?_,?_⟩
    · intro j
      rw [Equiv.trans_apply,Equiv.swap_apply_def]
      split
      · next eq => rw [← same,← eq,hp]
      split
      · next eq => rw [same,← eq,hp]
      · exact hp j
    · intro j h'
      rw [Equiv.trans_apply]
      rcases mem_insert.mp h' with e|e
      · subst j
        exact Equiv.swap_apply_left _ _
      have ne : j ≠ i := fun a => fresh (a ▸ e)
      have diff : p j ≠ p i := fun a => ne (p.injective a)
      rw [Equiv.swap_apply_def, if_neg diff, fixed j e, if_neg ne]

def agrees (x : I → C) (m : I → Option C) :=
  ∀ i c, m i = some c → x i = c

def rotate {A : Type} (p : Equiv.Perm I) : Equiv.Perm (I → A) :=
  p.symm.arrowCongr (Equiv.refl A)

theorem histogramRotate (x : I → C) (p : Equiv.Perm I) :
    histogram (rotate p x) = histogram x := by
  funext c
  exact Fintype.card_congr (p.subtypeEquivOfSubtype (p := fun i => x i = c))

omit [Fintype I] in
theorem agreesRotate (x : I → C) (m : I → Option C) (p : Equiv.Perm I) :
    agrees x m ↔ agrees (rotate p x) (rotate p m) := by
  constructor
  · exact fun h j c hj => h (p j) c hj
  · intro h i c hi
    obtain ⟨j,rfl⟩ := p.surjective i
    exact h j c hi

def opens (m : I → Option C) := Fintype.card {i // m i ≠ none}
abbrev Rows (I : Type) [Fintype I] (s : C → ℕ) := {x : I → C // histogram x = s}
abbrev Messages (I : Type) [Fintype I] (s : C → ℕ) (b : ℕ) :=
  {m : I → Option C // opens m = b ∧ ∃ x : Rows I s, agrees x.val m}

variable {s : C → ℕ} {b : ℕ}
def entry (x : Rows I s) (m : Messages I s b) := agrees x.val m.val

def rowPerm (p : Equiv.Perm I) : Equiv.Perm (Rows I s) :=
  (rotate p).subtypeEquiv fun x => by rw [histogramRotate]

def msgPerm (p : Equiv.Perm I) : Equiv.Perm (Messages I s b) :=
  (rotate p).subtypeEquiv fun m => by
    have eq : opens (rotate p m) = opens m :=
      Fintype.card_congr (p.subtypeEquivOfSubtype (p := fun i => m i ≠ none))
    rw [eq]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨x,h⟩
      exact ⟨rowPerm p x,(agreesRotate _ _ _).mp h⟩
    · rintro ⟨x,h⟩
      obtain ⟨z,rfl⟩ := (rowPerm p).surjective x
      exact ⟨z,(agreesRotate _ _ p).mpr h⟩

theorem move : transitiveLeft (entry (I := I) (s := s) (b := b)) := by
  intro x y
  obtain ⟨p,h⟩ := reorder _ _ (x.property.trans y.property.symm)
  exact ⟨rowPerm p,msgPerm p,Subtype.ext (funext h),fun z m => agreesRotate _ _ p⟩

theorem stabilize {x y : Rows I s} (m : Messages I s b)
    (hx : entry x m) (hy : entry y m) :
    ∃ p : Equiv.Perm I, rowPerm p x = y ∧ msgPerm p m = m := by
  let t := univ.filter (fun i => m.val i ≠ none)
  have agree : ∀ i ∈ t, x.val i = y.val i := by
    intro i hi
    obtain ⟨c,h⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    exact (hx i c h).trans (hy i c h).symm
  obtain ⟨p,h,fix⟩ := keep _ _ (x.property.trans y.property.symm) t agree
  refine ⟨p,Subtype.ext (funext h),Subtype.ext (funext ?_)⟩
  intro i
  change m.val (p i) = m.val i
  by_cases hn : m.val (p i) ≠ none
  · rw [p.injective (fix (p i) (mem_filter.mpr ⟨mem_univ _,hn⟩))]
  by_cases hc : m.val i ≠ none
  · rw [fix i (mem_filter.mpr ⟨mem_univ _,hc⟩)]
  exact (not_not.mp hn).trans (not_not.mp hc).symm

#print axioms reorder
#print axioms keep
#print axioms histogramRotate
#print axioms agreesRotate
#print axioms move
#print axioms stabilize
end
end TP01.Disclose
