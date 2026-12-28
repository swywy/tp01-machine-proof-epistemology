/- Asymmetric lower bounds for selection from five approved objects.
For 10 or fewer left messages one needs at least 27 right messages.
For 11 or fewer left messages one needs at least 23 right messages. -/
import Ends
set_option autoImplicit false

namespace TP01.Exchange.Five
open Finset
variable {P Q : Type} {f : Set I → P} {g : Set I → Q}
variable {l : Set I → Q → I} {r : Set I → P → I}
variable {X Y U V : Menu}

def triples : Finset Menu := powersetCard 3 univ
def high : Finset Menu := univ.filter (fun Y => 2 ≤ #Y)
def off (X : Menu) : Finset Menu :=
  insert Xᶜ (if #X = 2 then powersetCard 2 Xᶜ else ∅)

theorem mem_three : X ∈ triples ↔ #X = 3 := by
  simp [triples]
theorem mem_high : X ∈ high ↔ 2 ≤ #X := by
  simp [high]
theorem count_triples : #triples = 10 := by
  rw [triples,card_powersetCard,card_univ,Fintype.card_fin]; rfl
set_option maxRecDepth 3200 in
set_option maxHeartbeats 1000000 in
theorem count_high : #high = 26 := by decide
theorem small_off (X : Menu) : #(off X) ≤ 4 := by
  unfold off
  apply (card_insert_le _ _).trans
  by_cases e : #X = 2
  · rw [if_pos e,card_powersetCard,card_compl,e,Fintype.card_fin]
    decide
  · rw [if_neg e,card_empty]; decide

def exception (f : Set I → P) (X : Menu) := #X ≤ 2 ∧ Last f X

theorem possible_end (h : works f g l r) (a : Y ∈ high) (w : ¬Last g Y) :
    ∃ X, exception f X ∧ Y ∈ off X := by
  have size := mem_high.mp a
  by_cases b : #Y = 2
  · obtain ⟨X,s,e,p⟩ := pair_end h b w
    refine ⟨X,⟨e.le,p⟩,?_⟩
    have t : Y ⊆ Xᶜ := fun i u => mem_compl.mpr fun v => mem_compl.mp (s v) u
    apply mem_insert_of_mem
    rw [if_pos e]
    exact mem_powersetCard.mpr ⟨t,b⟩
  · have p := (mirror h Y).resolve_right w
    have low : #Yᶜ ≤ 2 := by rw [card_compl,Fintype.card_fin]; omega
    exact ⟨Yᶜ,⟨low,p⟩,mem_insert.mpr (Or.inl (compl_compl Y).symm)⟩

theorem count_ends [Fintype Q] {S : Finset Menu} (good : ∀ X ∈ S, Last g X) :
    #S ≤ Fintype.card Q := by
  classical
  have inj : Set.InjOn (color g) ↑S :=
    fun _ a _ b e => unique (good _ a) (good _ b) e
  exact (card_image_of_injOn inj).symm.le.trans (card_le_univ _)

theorem count_bonus [Fintype Q] {S : Finset Menu} (sub : S ⊆ high) (good : ∀ X ∈ S, Last g X)
    (a : ∃ Y : Menu, #Y=1 ∧ Last g Y) : #S+1 ≤ Fintype.card Q := by
  obtain ⟨Y,b,u⟩ := a
  have ne : Y ∉ S := by
    intro t
    have := mem_high.mp (sub t)
    omega
  rw [← card_insert_of_notMem ne]
  apply count_ends (g:=g)
  intro X t
  rcases mem_insert.mp t with rfl|z
  · exact u
  exact good _ z

section
variable [DecidableEq P]
def range3 (f : Set I → P) := triples.image (color f)

theorem ten_labels (h : works f g l r) : #(range3 f) = 10 := by
  have inj : Set.InjOn (color f) ↑triples := by
    intro x a y b e
    exact equal_rank h e ((mem_three.mp a).trans (mem_three.mp b).symm)
  exact (card_image_of_injOn inj).trans count_triples

theorem outside (u : exception f X) : color f X ∉ range3 f := by
  intro t
  obtain ⟨Y,a,e⟩ := mem_image.mp t
  have s := card_le_card (u.2 _ e)
  have b := mem_three.mp a
  have c := u.1
  omega

omit [DecidableEq P] in
theorem full_ne (u : exception f X) : color f univ ≠ color f X := by
  intro e
  have t := card_le_card (u.2 _ e)
  rw [card_univ,Fintype.card_fin] at t
  have := u.1
  omega

theorem covers [Fintype P] {D : Finset P} (n : Fintype.card P ≤ #D) (x : P) : x ∈ D := by
  by_contra b
  have t := card_le_univ (insert x D)
  rw [card_insert_of_notMem b] at t
  omega

theorem forces_one (h : works f g l r) (a : color f univ ∈ range3 f) :
    ∃ Y : Menu, #Y=1 ∧ Last g Y := by
  obtain ⟨X,u,e⟩ := mem_image.mp a
  exact triple_singleton h (mem_three.mp u) e

theorem one_extra [Fintype P] (h : works f g l r) (p : Fintype.card P ≤ 11) (u : exception f X) :
    (∀ Y, exception f Y → Y=X) ∧ (∃ Y : Menu, #Y=1 ∧ Last g Y) := by
  have c : Fintype.card P ≤ #(insert (color f X) (range3 f)) := by
    rw [card_insert_of_notMem (outside u),ten_labels h]
    exact p
  constructor
  · intro Y v
    exact unique v.2 u.2 ((mem_insert.mp (covers c _)).resolve_right (outside v))
  · exact forces_one h ((mem_insert.mp (covers c _)).resolve_left (full_ne u))
end

theorem inject_level [Fintype P] (h : works f g l r) : 10 ≤ Fintype.card P := by
  classical
  exact (ten_labels h).symm.le.trans (card_le_univ _)

theorem bound_ten [Fintype P] [Fintype Q] (h : works f g l r) (p : Fintype.card P ≤ 10) :
    27 ≤ Fintype.card Q := by
  classical
  have c := covers (p.trans (ten_labels h).symm.le)
  have ends (Y) (a : Y ∈ high) : Last g Y := by
    by_contra w
    obtain ⟨X,u,_⟩ := possible_end h a w
    exact outside u (c _)
  have b := count_bonus (Subset.refl _) ends (forces_one h (c _))
  rw [count_high] at b
  exact b

theorem bound_eleven [Fintype P] [Fintype Q] (h : works f g l r) (p : Fintype.card P ≤ 11) :
    23 ≤ Fintype.card Q := by
  classical
  by_cases e : ∃ X, exception f X
  · obtain ⟨X,u⟩ := e
    obtain ⟨unique_x,one⟩ := one_extra h p u
    have ends : ∀ Y ∈ high \ off X, Last g Y := by
      intro Y a
      obtain ⟨t,k⟩ := mem_sdiff.mp a
      by_contra w
      obtain ⟨Z,v,b⟩ := possible_end h t w
      exact k ((unique_x _ v) ▸ b)
    have b := count_bonus sdiff_subset ends one
    have k : #high ≤ #(high \ off X) + #(off X) := card_le_card_sdiff_add_card
    have z := small_off X
    rw [count_high] at k
    omega
  · have ends (Y) (a : Y ∈ high) : Last g Y := by
      by_contra w
      obtain ⟨X,u,_⟩ := possible_end h a w
      exact e ⟨_,u⟩
    have b := count_ends ends
    rw [count_high] at b
    omega

#print axioms count_triples
#print axioms count_high
#print axioms small_off
#print axioms possible_end
#print axioms count_ends
#print axioms count_bonus
#print axioms ten_labels
#print axioms outside
#print axioms full_ne
#print axioms covers
#print axioms forces_one
#print axioms one_extra
#print axioms inject_level
#print axioms bound_ten
#print axioms bound_eleven
end TP01.Exchange.Five
