/- T34. Fixed plans after the initial reports are all affirmative.
A delivery of n-r true labels is possible exactly when at most r rows
survive each transcript. The decoder is a padded list of those rows. -/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.CardEmbedding
set_option autoImplicit false
namespace TP01.Consult
open Fintype
variable {W I T : Type} {r : ℕ}

def same (src : I → W) (truth : W → I → Bool) (x : W) (y : I → Bool) :=
  ∀ j, src j ≠ x → y j = truth x j

def keeps (src : I → W) (truth : W → I → Bool)
    (read : (I → Bool) → Fin r → W) :=
  ∀ x y, same src truth x y → ∃ j, read y j = x

def plan (src : I → W) (r : ℕ) :=
  ∃ (truth : W → I → Bool) (read : (I → Bool) → Fin r → W), keeps src truth read

theorem count [Fintype T] [Fintype I] (read : (I → Bool) → Fin r → W)
    (tag : T → W × (I → Bool)) (h : Function.Injective tag)
    (hit : ∀ t, ∃ j, read (tag t).2 j = (tag t).1) :
    card T ≤ 2 ^ card I * r := by
  classical
  let location : T → (I → Bool) × Fin r := fun t => ((tag t).2, (hit t).choose)
  have g : Function.Injective location := by
    intro a b e
    have v : (tag a).2=(tag b).2 := congrArg Prod.fst e
    have u : (hit a).choose = (hit b).choose := congrArg Prod.snd e
    apply h
    refine Prod.ext ?_ v
    exact (hit a).choose_spec.symm.trans ((congr (congrArg read v) u).trans (hit b).choose_spec)
  simpa only [card_prod,card_fun,card_bool,card_fin] using card_le_of_injective location g

section
variable [DecidableEq I] (src : I → W) (truth : W → I → Bool)

def changeOne (i : I) (j : I) : Bool :=
  if j=i then !(truth (src i) j) else truth (src i) j

def tag : W ⊕ I → W × (I → Bool)
  | .inl x => (x,truth x)
  | .inr i => (src i,changeOne src truth i)

theorem differs (i : I) : changeOne src truth i ≠ truth (src i) := by
  intro h
  have u := congrFun h i
  simp [changeOne] at u

theorem separate : Function.Injective (tag src truth) := by
  rintro (x|i) (z|j) g
  · exact congrArg Sum.inl (congrArg Prod.fst g)
  · have y : x=src j := congrArg Prod.fst g
    subst x
    exact (differs src truth j (congrArg Prod.snd g).symm).elim
  · have y : src i=z := congrArg Prod.fst g
    subst z
    exact (differs src truth i (congrArg Prod.snd g)).elim
  · have y : src i=src j := congrArg Prod.fst g
    have e : changeOne src truth i=changeOne src truth j := congrArg Prod.snd g
    by_cases h : i=j
    · exact congrArg Sum.inr h
    have w := congrFun e i
    simp [changeOne,h,y] at w
end

theorem lower [Fintype W] [Fintype I] {src : I → W} (p : plan src r) :
    card W + card I ≤ 2 ^ card I * r := by
  classical
  obtain ⟨truth,read,k⟩ := p
  rw [← card_sum]
  apply count read _ (separate src truth)
  rintro (x|i)
  · exact k x _ (fun _ _ => rfl)
  · apply k (src i) (changeOne src truth i)
    intro j a
    have m : j≠i := fun e => a (congrArg src e)
    exact if_neg m

theorem first [Fintype W] [Fintype I]
    (read : (I → Bool) → Fin r → W) (v : W → I → Bool)
    (u : I → Bool) (x : W) (e : u ≠ v x)
    (p : ∀ z, ∃ j, read (v z) j = z) (q : ∃ j, read u j=x) :
    card W+1 ≤ 2^card I*r := by
  let t : Option W → W × (I → Bool)
    | .none => (x,u)
    | .some z => (z,v z)
  have g : Function.Injective t := by
    rintro (_|z) (_|w) h
    · rfl
    · have r : x=w := congrArg Prod.fst h
      subst w
      exact (e (congrArg Prod.snd h)).elim
    · have r : z=x := congrArg Prod.fst h
      subst z
      exact (e (congrArg Prod.snd h).symm).elim
    · exact congrArg some (congrArg Prod.fst h)
  rw [← card_option]
  apply count read t g
  rintro (_|z)
  · exact q
  · exact p z

#print axioms count
#print axioms differs
#print axioms separate
#print axioms lower
#print axioms first
end TP01.Consult

