/- Sharp effective separation. The upper bound is explicit with
primitive recursive leaves. The lower bound persists even for an
r.e. set of stages at which the putative sequence guesses true. -/
import Represent
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

open Nat.Partrec

def two_guesses (f : I → Prop) :=
    ∃ g : I × ℕ × ℕ → Prop, PrimrecPred g ∧
     ∃ R : I × ℕ → Prop, converges R f ∧
        ∀ e i, ∀ᶠ j in atTop, g (e,i,j) ↔ R (e,i)

def no_one (f : I → Prop) := ∀ g, REPred g → ¬converges g f

def stage (Q : Matrix I) (p : I × ℕ × ℕ) :=
  ∃ i < p.2.1,∀ j < p.2.2,Q p.1 i j

theorem stage_pr {Q : Matrix I} (h : regular Q) : PrimrecPred (stage Q) := by
  have w : PrimrecRel fun (r : (I × ℕ × ℕ) × ℕ) j => Q r.1.1 r.2 j :=
    h.comp ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))
  have k : PrimrecRel fun (p : I × ℕ × ℕ) i => ∀ j < p.2.2,Q p.1 i j :=
    bounded_all (X:=(I × ℕ × ℕ) × ℕ) w (snd.comp (snd.comp fst))
  exact bounded_ex (X:=I × ℕ × ℕ) k (fst.comp snd)

theorem two {f : I → Prop} (b : two_block f) : two_guesses f := by
  obtain ⟨Q,h,l⟩ := b
  let R : I × ℕ → Prop := fun p => ∃ i < p.2,∀ j,Q p.1 i j
  refine ⟨stage Q,stage_pr h,R,?_,?_⟩
  · intro e
    by_cases t : f e
    · obtain ⟨i,v⟩ := (l e).mp t
      exact (eventually_gt_atTop i).mono fun _ a => iff_of_true ⟨i,a,v⟩ t
    · exact Eventually.of_forall fun _ => iff_of_false
        (fun ⟨i,_,u⟩ => t ((l e).mpr ⟨i,u⟩)) t
  · intro e m
    by_cases t : R (e,m)
    · obtain ⟨i,u,v⟩ := t
      exact Eventually.of_forall fun _ => iff_of_true ⟨i,u,fun j _ => v j⟩ ⟨i,u,v⟩
    have y : ∀ i<m, ∀ᶠ k in atTop,∃ j<k, ¬Q e i j := by
      intro i g
      have a : ¬∀ j,Q e i j := fun v => t ⟨i,g,v⟩
      obtain ⟨j,u⟩ := not_forall.mp a
      exact (eventually_gt_atTop j).mono fun _ w => ⟨j,w,u⟩
    filter_upwards [many m y] with k v
    apply iff_of_false _ t
    rintro ⟨i,g,r⟩
    obtain ⟨j,a,z⟩ := v i g
    exact z (r j a)

theorem enumerate {f : I → Prop} (h : REPred f) :
    ∃ g, PrimrecPred g ∧ converges g f := by
  unfold REPred Partrec at h
  obtain ⟨c,q⟩ := Code.exists_code.mp h
  have dom : ∀ e : I, (c.eval (Encodable.encode e)).Dom ↔ f e := by
    intro e
    rw [q]
    simp [Part.assert,Part.bind,Part.some]
  let g : I × ℕ → Prop := fun p =>
    (Code.evaln p.2 c (Encodable.encode p.1)).isSome=true
  have a : PrimrecPred g := Primrec.eq.comp (option_isSome.comp
      (Code.primrec_evaln.comp ((snd.pair (const c)).pair (Primrec.encode.comp fst)))) (const true)
  refine ⟨g,a,fun e => ?_⟩
  by_cases v : f e
  · obtain ⟨b,w⟩ := Part.dom_iff_mem.mp ((dom e).mpr v)
    obtain ⟨j,k⟩ := Code.evaln_complete.mp w
    exact (eventually_ge_atTop j).mono fun _ l =>
      iff_of_true (Option.isSome_iff_exists.mpr ⟨b,Code.evaln_mono l k⟩) v
  · refine Eventually.of_forall fun t => iff_of_false ?_ v
    intro y
    obtain ⟨b,r⟩ := Option.isSome_iff_exists.mp y
    exact v ((dom e).mp (Part.dom_iff_mem.mpr ⟨_,Code.evaln_sound r⟩))

theorem neither {f : I → Prop} (h : no_one f) :
    ¬REPred f ∧ ¬REPred (fun e => ¬f e) := by
  constructor
  · intro a
    obtain ⟨g,b,l⟩ := enumerate a
    exact h g b.computablePred.to_re l
  · intro a
    obtain ⟨g,b,l⟩ := enumerate a
    exact h _ b.not.computablePred.to_re (fun e => (l e).mono fun _ u => (not_congr u).trans not_not)

theorem critical_code : two_block opposite ∧ no_one opposite :=
  ⟨⟨negative,negative_pr,fun _ => Iff.rfl⟩,fun _ h => no_approx h⟩

#print axioms stage_pr
#print axioms two
#print axioms enumerate
#print axioms neither
#print axioms critical_code

end
end TP01.Size.EndCode
