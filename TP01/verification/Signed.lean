/-
A later user gives a menu of yes/no questions and requests any one
correctly signed answer.  When the realizable rows are closed under
coordinatewise majority, an adequate set of observed columns contains
one adequate column per nontrivial menu.

The proof includes the finite convex Helly argument.  It uses neither
independence of the columns nor an assumption of distinct rows.
-/
import Std
set_option autoImplicit false
namespace TP01.Signed
variable {W I : Type}
abbrev Family (I : Type) := I → Prop
abbrev Table (W I : Type) := W → I → Bool
abbrev Ternary (W : Type) := W → W → W → W
def Two {A : Type} (p : A → Prop) (x y z : A) : Prop :=
  (p x ∧ p y) ∨ (p x ∧ p z) ∨ (p y ∧ p z)
def Stable (m : Ternary W) (p : Family W) : Prop :=
  ∀ x y z, Two p x y z → p (m x y z)
def Med (a : Table W I) (m : Ternary W) : Prop :=
  ∀ i (r : Bool → Prop), Stable m (fun w => r (a w i))
def Total (s : List I) := ∀ i, i ∈ s
def Fits (B : I → W → Prop) (s : List I) (w : W) :=
  ∀ i, i ∈ s → B i w
variable {B : I → W → Prop} {m : Ternary W}

theorem extend {H : W → Prop} (hb : ∀ j, Stable m (B j))
    (hh : Stable m H) (pair : ∀ j, ∃ w, H w ∧ B j w)
    (has : ∃ w, H w) (s : List I) {x : W} (hx : Fits B s x) :
    ∃ w, H w ∧ Fits B s w := by
  induction s with
  | nil =>
    obtain ⟨z,hz⟩ := has
    exact ⟨z,hz,fun i v => False.elim (List.not_mem_nil v)⟩
  | cons j s ih =>
    obtain ⟨y,hy,ys⟩ := ih (fun _ v => hx _ (List.mem_cons_of_mem _ v))
    obtain ⟨z,hz,zj⟩ := pair j
    refine ⟨m x y z,hh x y z (.inr (.inr ⟨hy,hz⟩)),?_⟩
    intro i v
    apply hb i
    rcases List.mem_cons.mp v with rfl|u
    · exact .inr (.inl ⟨hx _ v,zj⟩)
    · exact .inl ⟨hx _ v,ys i u⟩

theorem helly [Nonempty W] (hb : ∀ i, Stable m (B i))
    (pair : ∀ i j, ∃ w, B i w ∧ B j w) (s : List I) :
    ∃ w, Fits B s w := by
  induction s with
  | nil => exact ⟨Classical.ofNonempty,fun i v => False.elim (List.not_mem_nil v)⟩
  | cons i s ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨t,ti,_⟩ := pair i i
    obtain ⟨w,hi,hws⟩ := extend hb (hb i) (pair i) ⟨t,ti⟩ s hx
    refine ⟨w,?_⟩
    intro j u
    rcases List.mem_cons.mp u with rfl|e
    · exact hi
    · exact hws _ e

def EqOn (a : Table W I) (J : Family I) (x y : W) :=
  ∀ j, J j → a x j = a y j
def Fix (a : Table W I) (Q : Family I) (r : W → W → Prop) (x : W) :=
  ∃ i, Q i ∧ ∀ y, r x y → a x i = a y i
def Solves (a : Table W I) (Q : Family I) (r : W → W → Prop) :=
  ∀ x, Fix a Q r x
def Sees (a : Table W I) (j : I) := fun x y => a x j = a y j
def Free (a : Table W I) (Q : Family I) (j : I) (x : W) :=
  ¬ Fix a Q (Sees a j) x
def Constant (a : Table W I) (Q : Family I) :=
  ∃ i, Q i ∧ ∀ x y, a x i = a y i

variable {a : Table W I} {Q J : Family I} {x y : W} {j k : I}

theorem move (h : Free a Q j x) (e : a x j = a y j) : Free a Q j y := by
  rintro ⟨i,u,t⟩
  have b := t x e.symm
  exact h ⟨i,u,fun z p => b.symm.trans (t z (e.symm.trans p))⟩

theorem free_pair (h : Free a Q j x) (g : Free a Q k y) :
    ∃ z, Free a Q j z ∧ Free a Q k z := by
  by_cases p : Free a Q k x
  · exact ⟨x,h,p⟩
  obtain ⟨i,v,t⟩ := Classical.byContradiction p
  have ex : ∃ z, a x j = a z j ∧ a x k ≠ a z k := by
    apply Classical.byContradiction
    intro no
    exact h ⟨i,v,fun z r => t z (Classical.byContradiction fun u => no ⟨z,r,u⟩)⟩
  obtain ⟨z,r,u⟩ := ex
  have xy : a x k ≠ a y k := fun eq => p (move g eq.symm)
  have two : ∀ a b c : Bool, a≠b → a≠c → b=c := by decide
  exact ⟨z,move h r,move g (two _ _ _ xy u)⟩

theorem only_value (ma : Med a m) (i : I) {p : W → Prop}
    (H : ∀ x y, p x → a x i = a y i → p y) : Stable m p := by
  intro x y z h
  have v : Two (fun t => ∃ w, p w ∧ a w i = a t i) x y z := by
    rcases h with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
    · exact .inl ⟨⟨x,u,rfl⟩,⟨y,w,rfl⟩⟩
    · exact .inr (.inl ⟨⟨x,u,rfl⟩,⟨z,w,rfl⟩⟩)
    · exact .inr (.inr ⟨⟨y,u,rfl⟩,⟨z,w,rfl⟩⟩)
  obtain ⟨w,pw,ew⟩ := ma i (fun b => ∃ w, p w ∧ a w i = b) x y z v
  exact H _ _ pw ew

theorem all_free [Nonempty W] (ma : Med a m) {s : List I} (hs : Total s)
    (h : ∀ j, J j → ¬Solves a Q (Sees a j)) :
    ∃ x, ∀ j, J j → Free a Q j x := by
  let C : I → W → Prop := fun j x => J j → Free a Q j x
  have hun : ∀ j, ∃ x, Free a Q j x ∨ ¬J j := by
    intro j
    by_cases tj : J j
    · apply Classical.byContradiction
      intro no
      exact h j tj fun x => Classical.byContradiction fun f => no ⟨x,.inl f⟩
    · exact ⟨Classical.ofNonempty,.inr tj⟩
  have stable : ∀ j, Stable m (C j) := by
    intro j
    exact only_value ma j fun _ _ p e u => move (p u) e
  have pair : ∀ i j, ∃ w, C i w ∧ C j w := by
    intro i j
    obtain ⟨x,u|u⟩ := hun i
    · obtain ⟨y,v|v⟩ := hun j
      · obtain ⟨z,k,l⟩ := free_pair u v
        exact ⟨z,fun _ => k,fun _ => l⟩
      · exact ⟨x,fun _ => u,fun g => (v g).elim⟩
    · obtain ⟨y,v|v⟩ := hun j
      · exact ⟨y,fun g => (u g).elim,fun _ => v⟩
      · exact ⟨x,fun g => (u g).elim,fun g => (v g).elim⟩
  obtain ⟨w,r⟩ := helly stable pair s
  exact ⟨w,fun j => r j (hs j)⟩

theorem joint (ma : Med a m) {s : List I} (hs : Total s)
    (nc : ¬Constant a Q) (h : ∀ j, J j → Free a Q j x) :
    ¬Fix a Q (EqOn a J) x := by
  rintro ⟨i,qi,t⟩
  let H : W → Prop := fun y => a x i ≠ a y i
  let C : I → W → Prop := fun j y => J j → a x j = a y j
  have has : ∃ y, H y := by
    apply Classical.byContradiction
    intro no
    have e : ∀ w, a x i = a w i := fun w => Classical.byContradiction fun g => no ⟨w,g⟩
    exact nc ⟨i,qi,fun u v => (e u).symm.trans (e v)⟩
  have pair : ∀ j, ∃ w, H w ∧ C j w := by
    intro j
    by_cases p : J j
    · apply Classical.byContradiction
      intro no
      exact h j p ⟨i,qi,fun y r => Classical.byContradiction fun v => no ⟨y,v,fun _ => r⟩⟩
    · obtain ⟨w,g⟩ := has
      exact ⟨w,g,fun v => (p v).elim⟩
  have stable : ∀ j, Stable m (C j) := fun j => ma j (fun b => J j → a x j = b)
  have hx : Fits C s x := fun _ _ _ => rfl
  obtain ⟨w,u,v⟩ := extend stable (ma i (fun b => a x i ≠ b)) pair has s hx
  exact u (t w (fun j => v j (hs j)))

theorem one_coordinate [Nonempty W] (ma : Med a m) {s : List I} (hs : Total s) :
    Solves a Q (EqOn a J) ↔ Constant a Q ∨ ∃ j, J j ∧ Solves a Q (Sees a j) := by
  constructor
  · intro works
    apply Classical.byContradiction
    intro no
    have h : ∀ j, J j → ¬Solves a Q (Sees a j) := fun j g v => no (.inr ⟨j,g,v⟩)
    obtain ⟨w,t⟩ := all_free ma hs h
    exact joint ma hs (fun g => no (.inl g)) t (works w)
  · rintro (⟨i,q,g⟩|⟨j,r,t⟩) x
    · exact ⟨i,q,fun y _ => g x y⟩
    · obtain ⟨i,q,g⟩ := t x
      exact ⟨i,q,fun y e => g y (e j r)⟩

def Majority (a : Table W I) (m : Ternary W) :=
  ∀ x y z i, a (m x y z) i = if a x i = a y i then a x i else a z i

theorem med_of_majority (h : Majority a m) : Med a m := by
  intro i r x y z g
  rw [h x y z i]
  have both : ∀ a b c : Bool, a≠b → a=c ∨ b=c := by decide
  by_cases e : a x i = a y i
  · rw [if_pos e]
    rcases g with ⟨p,_⟩|⟨p,_⟩|⟨p,_⟩
    · exact p
    · exact p
    · exact e.symm ▸ p
  · rw [if_neg e]
    rcases g with ⟨p,q⟩|⟨_,q⟩|⟨_,q⟩
    · rcases both _ _ (a z i) e with u|u
      · exact u ▸ p
      · exact u ▸ q
    · exact q
    · exact q

#print axioms extend
#print axioms helly
#print axioms move
#print axioms free_pair
#print axioms only_value
#print axioms all_free
#print axioms joint
#print axioms one_coordinate
#print axioms med_of_majority
end TP01.Signed
