/-
TP-01 · What is needed if the next audit fixes at most t answers?
A list of literals is a conjunction, not a disjunction. The order is immaterial;
repetitions are harmless. The nonempty list is divided into a question and its
context. “t” counts single-coordinate restrictions, not the number of sentences.
-/
import Profiles
set_option autoImplicit false

namespace TP01.Profiles
variable {D R : Type}

def Fits (L : List (R × Bool)) (v : R → Bool) : Prop :=
  ∀ x, x ∈ L → v x.1 = x.2

def cell (M : Table (R → Bool) D) (L : List (R × Bool)) : Table Unit D :=
  fun _ F => ∃ v, M v F ∧ Fits L v

theorem up_cell {M : Table (R → Bool) D} (hu : Up M) (L : List (R × Bool)) :
    Up (cell M L) := by
  rintro _ F G h ⟨v,hv,hL⟩
  exact ⟨v,hu v F G h hv,hL⟩

def Preserve (M N : Table (R → Bool) D) (t : Nat) : Prop :=
  ∀ L : List (R × Bool), L ≠ [] → L.length ≤ t+1 →
    Same (Front (cell M L)) (Front (cell N L))

def Ask (M : Table (R → Bool) D) (p : Family (Family D))
    (L : List (R × Bool)) (r : R) (b : Bool) : Prop :=
  Can M p (fun v => Fits L v ∧ v r=b)

theorem cell_ask (M : Table (R → Bool) D) (p : Family (Family D))
    (L : List (R × Bool)) (r : R) (b : Bool) :
    Ask M p L r b ↔ Can (cell M ((r,b)::L)) p (fun _ => True) := by
  constructor
  · rintro ⟨F,v,hp,hm,hl,hv⟩
    refine ⟨F,(),hp,⟨v,hm,?_⟩,trivial⟩
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x; exact hv
    · exact hl x h
  · rintro ⟨F,_,hp,⟨v,hm,hl⟩,_⟩
    exact ⟨F,v,hp,hm,fun x hx => hl x (List.mem_cons.mpr (.inr hx)),
      hl (r,b) (List.mem_cons.mpr (.inl rfl))⟩

theorem unit_probe {M : Table Unit D} (hu : Up M) (H : Family D) :
    Can M (Down H) (fun _ => True) ↔ M () H := by
  constructor
  · rintro ⟨F,_,hf,hm,_⟩
    exact hu () F H hf hm
  · intro h
    exact ⟨H,(),refl_below H,h,trivial⟩

/-- Exact necessity and sufficiency for every policy and at most t
    additional literal restrictions on answers. -/
theorem arity_iff (ds : List D) (all : ∀ d, d ∈ ds)
    {M N : Table (R → Bool) D} (hm : Up M) (hn : Up N) (t : Nat) :
    Preserve M N t ↔ ∀ p L r b, L.length ≤ t → (Ask M p L r b ↔ Ask N p L r b) := by
  constructor
  · intro h p L r b hl
    have hlength : ((r,b)::L).length ≤ t+1 := Nat.succ_le_succ hl
    have hs := (same_front_iff ds all (up_cell hm _) (up_cell hn _)).mp
      (h ((r,b)::L) (by simp) hlength)
    rw [cell_ask,cell_ask]
    exact can_same hs p _
  · intro h L hne hl
    cases L with
    | nil => exact False.elim (hne rfl)
    | cons head tail =>
      obtain ⟨r,b⟩ := head
      have ht : tail.length ≤ t := Nat.le_of_succ_le_succ hl
      apply (same_front_iff ds all (up_cell hm _) (up_cell hn _)).mpr
      intro u F
      cases u
      have heq := h (Down F) tail r b ht
      rw [cell_ask,cell_ask,unit_probe (up_cell hm _),unit_probe (up_cell hn _)] at heq
      exact heq

/-- A family of strict separation examples. A fault in a opens all rows
    except one. A fault in b as well also opens the omitted row. The looser
    packet has no exception. Both allow all rows when both sources fail. -/
def strictPacket (u : R → Bool) : Table (R → Bool) Bool :=
  fun v F => v = (fun _ => true) ∨ (F false ∧ (v ≠ u ∨ F true))

def loosePacket (R : Type) : Table (R → Bool) Bool :=
  fun v F => v = (fun _ => true) ∨ F false

theorem strict_up (u : R → Bool) : Up (strictPacket u) := by
  intro v F G sub h
  rcases h with he|⟨ha,hb⟩
  · exact .inl he
  · exact .inr ⟨sub false ha, hb.imp id (sub true)⟩

theorem loose_up (R : Type) : Up (loosePacket R) := by
  intro v F G sub h
  exact h.imp id (sub false)

/-- An unobserved coordinate can always be flipped to avoid the omitted row.
    Hence every proper projection of these packets is the same. -/
theorem proper_projections (u : R → Bool) (L : List (R × Bool))
    (i : R) (omitted : ∀ x, x ∈ L → x.1 ≠ i) :
    Same (cell (strictPacket u) L) (cell (loosePacket R) L) := by
  classical
  intro z F
  constructor
  · rintro ⟨v,hv,hl⟩
    exact ⟨v,hv.imp id And.left,hl⟩
  · rintro ⟨v,hv,hl⟩
    rcases hv with h|ha
    · exact ⟨v,.inl h,hl⟩
    · let w := fun j => if j=i then !(u j) else v j
      have ne : w ≠ u := by
        intro eq
        have he := congrFun eq i
        simp [w] at he
      refine ⟨w,.inr ⟨ha,.inl ne⟩,?_⟩
      intro x hx
      simp [w, omitted x hx, hl x hx]

theorem full_separates (u : R → Bool) (i : R) (hi : u i = false) :
    let F : Family Bool := fun d => d = false
    loosePacket R u F ∧ ¬ strictPacket u u F := by
  dsimp [loosePacket,strictPacket]
  refine ⟨.inr rfl,?_⟩
  rintro (h|⟨_,h⟩)
  · have he := congrFun h i
    simp [hi] at he
  · rcases h with h|h
    · exact h rfl
    · cases h

#print axioms arity_iff
#print axioms strict_up
#print axioms loose_up
#print axioms proper_projections
#print axioms full_separates
end TP01.Profiles
