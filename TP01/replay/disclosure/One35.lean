/- One true labelled entry identifies a class of 10 rows under a trusted policy.
No such policy remains correct after unmarked truthful additions.
A false bit in the message means its position lies in the two-element set. -/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit false
namespace TP01.OneCell
open Finset
abbrev I := Fin 5
abbrev Row := {x : Finset I // x.card = 2}
abbrev Msg := I × Bool
def fits (x : Row) (m : Msg) := if m.2 then m.1 ∉ x.val else m.1 ∈ x.val
def label (m : Msg) : Finset I :=
  if m.2 then {m.1+4,m.1+1} else {m.1,m.1+1}

theorem equalSize : Fintype.card Row = Fintype.card Msg := by
  rw [Fintype.card_finset_len,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  decide

theorem sizeTwo : ∀ m, (label m).card = 2 := by decide
def decode (m : Msg) : Row := ⟨label m,sizeTwo m⟩

theorem genuine (m : Msg) : fits (decode m) m := by
  have h : ∀ u : Msg, if u.2 then u.1 ∉ label u else u.1 ∈ label u := by decide
  exact h m

theorem onto : Function.Bijective decode := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,equalSize.symm⟩
  have h : ∀ a b : Msg, label a = label b → a = b := by decide
  intro a b e
  exact h a b (congrArg Subtype.val e)

theorem possible : ∃ f : Row → Msg, Function.Injective f ∧ ∀ x, fits x (f x) := by
  let d := Equiv.ofBijective decode onto
  refine ⟨d.symm,d.symm.injective,?_⟩
  intro x
  have eq : decode (d.symm x) = x := d.apply_symm_apply x
  have hx := genuine (d.symm x)
  rwa [eq] at hx

theorem tooMany (A B : I → Row) (p : ∀ i, i ∈ (A i).val)
    (q : ∀ j, j ∉ (B j).val) :
    ∃ i j, i ∈ (B j).val ∧ j ∉ (A i).val := by
  by_contra reject
  have lt : (10 : ℕ) ≤ 5 := by
    calc
      10 = ∑ j : I, ∑ i : I, if i ∈ (B j).val then (1 : ℕ) else 0 := by
        simp only [sum_boole,filter_mem_eq_inter,univ_inter,(B _).property]
        simp [I]
      _ = ∑ i : I, ∑ j : I, if i ∈ (B j).val then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ i : I, ∑ j : I, if j ∈ (A i).val.erase i then (1 : ℕ) else 0 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        split
        · next a =>
          have ne : j ≠ i := fun e => q j (e ▸ a)
          have c : j ∈ (A i).val := by
            by_contra t
            exact reject ⟨i,j,a,t⟩
          rw [if_pos (mem_erase.mpr ⟨ne,c⟩)]
        · exact Nat.zero_le _
      _ = 5 := by
        simp only [sum_boole,filter_mem_eq_inter,univ_inter,card_erase_of_mem (p _),(A _).property]
        simp [I]
  exact (by decide : ¬ (10:ℕ) ≤ 5) lt

theorem clash (f : Row → Msg) (inject : Function.Injective f)
    (ok : ∀ x, fits x (f x)) :
    ∃ x y, x ≠ y ∧ fits x (f y) ∧ fits y (f x) := by
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inject,equalSize⟩
  let g := (Equiv.ofBijective f bij).symm
  have gf (m) : f (g m) = m := (Equiv.ofBijective f bij).apply_symm_apply m
  have good (m) : fits (g m) m := by
    have a := ok (g m)
    rwa [gf] at a
  let A := fun i => g (i,false)
  let B := fun i => g (i,true)
  obtain ⟨i,j,h,t⟩ := tooMany A B (fun i => good (i,false)) (fun j => good (j,true))
  refine ⟨A i,B j,?_,?_,?_⟩
  · exact fun u => Bool.false_ne_true (congrArg Prod.snd (g.injective u))
  · unfold B
    rw [gf]
    exact t
  · unfold A
    rw [gf]
    exact h

theorem unstable (f : Row → Msg) (ok : ∀ x, fits x (f x)) :
    ¬∃ read : Finset Msg → Row,
      ∀ x s, f x ∈ s → (∀ m ∈ s, fits x m) → read s = x := by
  rintro ⟨read,h⟩
  have recover (x : Row) : read {f x} = x :=
    h x _ (mem_singleton_self _) (by simpa using ok x)
  have inject : Function.Injective f := fun x y e =>
    (recover x).symm.trans (by rw [e,recover])
  obtain ⟨x,y,ne,u,v⟩ := clash f inject ok
  let s : Finset Msg := {f x,f y}
  have one : read s = x := h x s (by simp [s]) (by simp [s,ok,u])
  have two : read s = y := h y s (by simp [s]) (by simp [s,ok,v])
  exact ne (one.symm.trans two)

#print axioms equalSize
#print axioms sizeTwo
#print axioms genuine
#print axioms onto
#print axioms possible
#print axioms tooMany
#print axioms clash
#print axioms unstable
end TP01.OneCell
