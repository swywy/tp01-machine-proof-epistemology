/- The geometry of simultaneous choice on five named objects.
This file treats the obstructions, not the numerical constructions. -/
import Exchange
import Mathlib.Data.Finset.BooleanAlgebra
set_option autoImplicit false

namespace TP01.Exchange.Five
open Finset
abbrev I := Fin 5
abbrev Menu := Finset I
variable {P Q : Type} {f : Set I → P} {g : Set I → Q}
variable {l : Set I → Q → I} {r : Set I → P → I}
variable {X Y U V : Menu}

def color (f : Set I → P) (X : Menu) := f (X : Set I)
def Last (f : Set I → P) (X : Menu) := ∀ U : Menu, color f U = color f X → U ⊆ X

theorem mirror (h : works f g l r) (X : Menu) :
    Last f Xᶜ ∨ Last g X := by
  rcases complementary h (Xᶜ : Menu) with e|e
  · exact Or.inl (fun _ u => coe_subset.mp (e _ u))
  · rw [coe_compl,compl_compl] at e
    exact Or.inr (fun _ u => coe_subset.mp (e _ u))

theorem comparable (h : works f g l r) (e : color f X = color f U) :
    X ⊆ U ∨ U ⊆ X :=
  (nested h e).imp coe_subset.mp coe_subset.mp

theorem equal_rank (h : works f g l r) (e : color f X = color f U) (k : #X = #U) :
    X=U := by
  rcases comparable h e with t|t
  · exact eq_of_subset_of_card_le t k.ge
  · exact (eq_of_subset_of_card_le t k.le).symm

theorem unique (a : Last f X) (b : Last f Y) (e : color f X = color f Y) : X=Y :=
  Subset.antisymm (b _ e) (a _ e.symm)

theorem extends_to (h : works f g l r) (a : ¬ Last f X) :
    ∃ U, color f X = color f U ∧ X ⊂ U := by
  unfold Last at a
  obtain ⟨U,e,t⟩ := not_forall.mp a |>.imp fun _ z => Classical.not_imp.mp z
  exact ⟨U,e.symm,(comparable h e.symm).resolve_right t,t⟩

theorem position (h : works f g l r) (e : color f X = color f U)
    (s : X ⊆ Yᶜ) (d : color g Y = color g V) (meet : ∃ i ∈ X, i ∈ V) :
    U ⊆ Yᶜ := by
  obtain ⟨i,m,n⟩ := meet
  intro j hj
  apply mem_compl.mpr
  intro t
  exact collision h e d (fun _ p => mem_compl.mp (s p)) ⟨j,hj,t⟩ ⟨i,m,n⟩

theorem one_less (h : works f g l r) (s : X ⊆ Yᶜ)
    (size : #Yᶜ = #X + 1) (d : color g Y = color g V)
    (meet : ∃ i ∈ X, i ∈ V) (a : ¬ Last f X) : color f X = color f Yᶜ := by
  obtain ⟨U,e,b⟩ := extends_to h a
  have eq := eq_of_subset_of_card_le (position h e s d meet)
    (by rw [size]; exact card_lt_card b)
  exact eq ▸ e

/-- A right pair can grow only if an entire left pair in its complement ends a chain. -/
theorem pair_end (h : works f g l r) (b : #Y = 2) (a : ¬ Last g Y) :
    ∃ X : Menu, X ⊆ Yᶜ ∧ #X = 2 ∧ Last f X := by
  obtain ⟨V,d,t⟩ := extends_to (swap h) a
  obtain ⟨j,p,q⟩ := not_subset.mp t.2
  have jmem : j ∈ Yᶜ := mem_compl.mpr q
  have three : #Yᶜ = 3 := by rw [card_compl,b]; rfl
  have two : #(Yᶜ.erase j) = 2 := by rw [card_erase_of_mem jmem,three]
  obtain ⟨a,ua,c,uc,ne⟩ := one_lt_card.mp (show 1 < #(Yᶜ.erase j) by rw [two]; decide)
  obtain ⟨aj,am⟩ := mem_erase.mp ua
  obtain ⟨cj,cm⟩ := mem_erase.mp uc
  have u : ({a,j} : Menu) ⊆ Yᶜ := insert_subset am (singleton_subset_iff.mpr jmem)
  have v : ({c,j} : Menu) ⊆ Yᶜ := insert_subset cm (singleton_subset_iff.mpr jmem)
  have ca : #({a,j} : Menu) = 2 := by simp [aj]
  have cc : #({c,j} : Menu) = 2 := by simp [cj]
  by_cases k : Last f {a,j}
  · exact ⟨_,u,ca,k⟩
  by_cases z : Last f {c,j}
  · exact ⟨_,v,cc,z⟩
  have e := one_less h u (by rw [ca,three]) d ⟨j,by simp,p⟩ k
  have w := one_less h v (by rw [cc,three]) d ⟨j,by simp,p⟩ z
  have eq := equal_rank h (e.trans w.symm) (ca.trans cc.symm)
  have mem : a ∈ ({c,j} : Menu) := eq ▸ (show a ∈ ({a,j} : Menu) by simp)
  simp [ne,aj] at mem

theorem triple_singleton (h : works f g l r) (t : #X = 3)
    (e : color f X = color f univ) : ∃ Y : Menu, #Y=1 ∧ Last g Y := by
  have two : #Xᶜ = 2 := by rw [card_compl,t]; rfl
  obtain ⟨a,ma,b,mb,n⟩ := one_lt_card.mp (show 1 < #Xᶜ by rw [two]; decide)
  have key (i : I) (s : i ∈ Xᶜ) (k : ¬ Last g {i}) : color g {i} = color g Xᶜ :=
    one_less (swap h) (singleton_subset_iff.mpr s) (by rw [two,card_singleton])
      e ⟨i,mem_singleton_self _,mem_univ _⟩ k
  by_cases u : Last g {a}
  · exact ⟨{a},card_singleton _,u⟩
  by_cases v : Last g {b}
  · exact ⟨{b},card_singleton _,v⟩
  have eq := equal_rank (swap h) ((key a ma u).trans (key b mb v).symm)
    ((card_singleton a).trans (card_singleton b).symm)
  exact (n (singleton_injective eq)).elim

#print axioms mirror
#print axioms comparable
#print axioms equal_rank
#print axioms unique
#print axioms extends_to
#print axioms position
#print axioms one_less
#print axioms pair_end
#print axioms triple_singleton
end TP01.Exchange.Five
