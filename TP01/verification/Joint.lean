/-
Two offices may have separate observations. If they must name the same
licensed witness, pooled information is in general insufficient. No graph
or finiteness library is needed. All guarantees are worst-case.
-/
import Std
set_option autoImplicit false
namespace TP01.Joint
variable {W X Y A M D : Type}

def adjacent (x : W → X) (y : W → Y) (s t : W) : Prop := x s = x t ∨ y s = y t

def flat (r : W → W → Prop) (p : W → Prop) : Prop :=
  ∀ i j, r i j → (p i ↔ p j)

def reach (r : W → W → Prop) (i j : W) : Prop :=
  ∀ p, flat r p → (p i ↔ p j)

variable {r : W → W → Prop} {i j k : W}

theorem stay (r : W → W → Prop) (i : W) : reach r i i := fun _ _ => Iff.rfl
theorem go (h : r i j) : reach r i j := fun _ u => u _ _ h
theorem back (h : reach r i j) : reach r j i := fun p u => (h p u).symm
theorem join (h : reach r i j) (e : reach r j k) : reach r i k :=
  fun p u => (h p u).trans (e p u)
theorem fixed (f : W → A) (h : ∀ a b, r a b → f a = f b) (w : reach r i j) :
    f i = f j := by
  apply (w (fun z => f i = f z) ?_).mp rfl
  intro a b e
  exact congrArg (fun z => f i = z) (h a b e) |> Iff.of_eq

def certified (r : W → W → Prop) (ok : W → A → Prop) : Prop :=
  ∃ f : W → A, (∀ i, ok i (f i)) ∧ ∀ i j, r i j → f i = f j

def overlap (r : W → W → Prop) (ok : W → A → Prop) : Prop :=
  ∀ i, ∃ a, ∀ j, reach r i j → ok j a

theorem components (r : W → W → Prop) (ok : W → A → Prop) :
    certified r ok ↔ overlap r ok := by
  constructor
  · rintro ⟨f,rule,h⟩ i
    exact ⟨f i,fun j e => (fixed f h e).symm ▸ rule j⟩
  · intro h
    let available : W → A → Prop := fun s a => ∀ t, reach r s t → ok t a
    have good (s) : ∃ a, available s a := h s
    let f := fun s => Classical.choose (good s)
    refine ⟨f, fun s => Classical.choose_spec (good s) s (stay r s), ?_⟩
    intro s t e
    have eqv : available s = available t := by
      funext a
      exact propext ⟨fun m u hu => m u (join (go e) hu),
                     fun m u hu => m u (join (back (go e)) hu)⟩
    have same (p q : A → Prop) (hp : ∃ a, p a) (hq : ∃ a, q a) (z : p=q) :
        Classical.choose hp = Classical.choose hq := by cases z; rfl
    exact same _ _ _ _ eqv

def agree (x : W → X) (y : W → Y) (ok : W → A → Prop) : Prop :=
  ∃ f : X → A, ∃ g : Y → A, ∀ s, f (x s) = g (y s) ∧ ok s (f (x s))

theorem factor [Nonempty A] (x : W → X) (f : W → A)
    (h : ∀ i j, x i = x j → f i = f j) : ∃ g : X → A, ∀ i, g (x i) = f i := by
  classical
  let g (v : X) : A :=
    if s : ∃ t, x t = v then f (Classical.choose s) else Classical.ofNonempty
  refine ⟨g,?_⟩
  intro i
  have hi : ∃ t, x t = x i := ⟨i,rfl⟩
  simp only [g,dif_pos hi]
  exact h _ _ (Classical.choose_spec hi)

theorem agreement [Nonempty A] (x : W → X) (y : W → Y) (ok : W → A → Prop) :
    agree x y ok ↔ overlap (adjacent x y) ok := by
  rw [← components]
  constructor
  · rintro ⟨f,g,t⟩
    refine ⟨fun i => f (x i),fun i => (t i).2,?_⟩
    intro u v e
    rcases e with h|h
    · exact congrArg f h
    · exact (t u).1.trans ((congrArg g h).trans (t v).1.symm)
  · rintro ⟨f,t,r⟩
    obtain ⟨g,u⟩ := factor x f (fun i j e => r i j (Or.inl e))
    obtain ⟨h,v⟩ := factor y f (fun i j e => r i j (Or.inr e))
    exact ⟨g,h,fun i => ⟨(u i).trans (v i).symm,(u i).symm ▸ t i⟩⟩

/-- A connected set with no usable common output. -/
def obstruct (r : W → W → Prop) (ok : W → A → Prop) (U : W → Prop) : Prop :=
  (∃ i, U i) ∧ (∀ p : W → Prop,
    (∀ i j, U i → U j → r i j → (p i ↔ p j)) →
      ∀ i j, U i → U j → (p i ↔ p j)) ∧ ¬ ∃ a, ∀ i, U i → ok i a

def marked (r : W → W → Prop) (m : W → M) := fun i j => r i j ∧ m i = m j

theorem colouring (r : W → W → Prop) (ok : W → A → Prop) (m : W → M) :
    certified (marked r m) ok ↔
      ∀ U, obstruct r ok U → ¬ ∀ i j, U i → U j → m i = m j := by
  constructor
  · rintro ⟨f,t,h⟩ U ⟨⟨i,hi⟩,conn,bad⟩ eqv
    apply bad
    refine ⟨f i,?_⟩
    intro j hj
    have e : f i = f j := by
      apply (conn (fun z => f i = f z) ?_ i j hi hj).mp rfl
      intro a b ha hb e
      exact Iff.of_eq (congrArg (fun z => f i = z) (h a b ⟨e,eqv a b ha hb⟩))
    exact e.symm ▸ t j
  · intro h
    rw [components]
    intro i
    let U := reach (marked r m) i
    have eqv (a b) (u : U a) (v : U b) : m a = m b :=
      fixed m (fun _ _ (z : marked r m _ _) => z.2) (join (back u) v)
    apply Classical.byContradiction
    intro bad
    apply h U ⟨⟨i,stay _ _⟩,?_,bad⟩ eqv
    intro p cuts a b u v
    have c : flat (marked r m) (fun z => U z ∧ p z) := by
      rintro d e t
      have s : U d ↔ U e := ⟨fun w => join w (go t),fun w => join w (back (go t))⟩
      exact ⟨fun ⟨w,z⟩ => ⟨s.mp w,(cuts d e w (s.mp w) t.1).mp z⟩,
             fun ⟨w,z⟩ => ⟨s.mpr w,(cuts d e (s.mpr w) w t.1).mpr z⟩⟩
    have q := join (back u) v _ c
    exact ⟨fun z => (q.mp ⟨u,z⟩).2,fun z => (q.mpr ⟨v,z⟩).2⟩

def paired (x : W → X) (m : W → M) := fun i => (x i,m i)

theorem message [Nonempty A] (x : W → X) (y : W → Y) (ok : W → A → Prop) (m : W → M) :
    agree (paired x m) (paired y m) ok ↔
      ∀ U, obstruct (adjacent x y) ok U → ¬ ∀ i j, U i → U j → m i = m j := by
  have e : adjacent (paired x m) (paired y m) = marked (adjacent x y) m := by
    funext a b
    simp only [adjacent,marked,paired,Prod.mk.injEq,or_and_right]
  rw [agreement,e,← components,colouring]

theorem sender [Nonempty A] (x : W → X) (y : W → Y) (ok : W → A → Prop)
    (z : W → D) :
    (∃ g : D → M, agree (paired x (fun i => g (z i))) (paired y (fun i => g (z i))) ok) ↔
    ∃ g : D → M, ∀ U, obstruct (adjacent x y) ok U → ¬ ∀ i j, U i → U j → g (z i) = g (z j) := by
  simp only [message]

#print axioms fixed
#print axioms components
#print axioms factor
#print axioms agreement
#print axioms colouring
#print axioms message
#print axioms sender
end TP01.Joint
