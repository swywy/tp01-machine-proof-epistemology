/-
TP-01 · Conditional public warrant for a definite answer.
Lean 4.27.0, standard library only. All inputs (including the choice of live
readings and fault domains) are parameters. No assumption about actual people,
psychological understanding, or the reliability of a physical computer is proved.
-/
import Std
set_option autoImplicit false

namespace TP01
abbrev Family (α : Type) := α → Prop

structure Model (W E D : Type) where
  background : W → Prop
  permitted : (D → Prop) → Nat → Prop
  grows : ∀ {F i j}, permitted F i → i ≤ j → permitted F j
  needs : E → D → Prop
  asserts : E → W → Prop

variable {W E D R : Type} (m : Model W E D)

def Clean (e : E) (F : Family D) : Prop :=
  ∀ d, m.needs e d → ¬ F d

def Valid (S : Family E) (w : W) (F : Family D) : Prop :=
  ∀ e, S e → Clean m e F → m.asserts e w

def Live (S : Family E) (w : W) (F : Family D) (k : Nat) : Prop :=
  m.background w ∧ m.permitted F k ∧ Valid m S w F

def Possible (S : Family E) (P : Family W) (k : Nat) : Prop :=
  ∃ w F, Live m S w F k ∧ P w

def Coherent (S : Family E) (k : Nat) : Prop :=
  Possible m S (fun _ => True) k

def Counter (S : Family E) (P : Family W) (k : Nat) : Prop :=
  Possible m S (fun w => ¬ P w) k

def Warrant (S : Family E) (P : Family W) (k : Nat) : Prop :=
  Coherent m S k ∧ ¬ Counter m S P k

def remove (S G : Family E) : Family E := fun e => S e ∧ ¬ G e
def add (S H : Family E) : Family E := fun e => S e ∨ H e

def Essential (S G : Family E) (P : Family W) (k : Nat) : Prop :=
  Warrant m S P k ∧ ¬ Warrant m (remove S G) P k

def Uniform (q : R → W → Bool) (b : Bool) : Family W :=
  fun w => ∀ r, q r w = b

variable {m} {S G H : Family E} {P : Family W} {k : Nat}

theorem warrant_iff :
    Warrant m S P k ↔ Coherent m S k ∧ ∀ w F, Live m S w F k → P w := by
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun w F hw => ?_⟩
    exact Classical.byContradiction fun h => hn ⟨w,F,hw,h⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    rintro ⟨w,F,hw,hp⟩
    exact hp (h w F hw)

/-- Simultaneous exclusion of every rejected observation is needed.
    A single failure can disable many observations. -/
theorem live_iff_hits {w : W} {F : Family D} :
    Live m S w F k ↔ m.background w ∧ m.permitted F k ∧
      ∀ e, S e → ¬ m.asserts e w → ∃ d, m.needs e d ∧ F d := by
  constructor
  · rintro ⟨hb, hf, hv⟩
    refine ⟨hb, hf, fun e he hn => ?_⟩
    exact Classical.byContradiction fun hmiss =>
      hn (hv e he fun d hd hfd => hmiss ⟨d, hd, hfd⟩)
  · rintro ⟨hb, hf, hh⟩
    refine ⟨hb, hf, fun e he hclean => ?_⟩
    apply Classical.byContradiction
    intro hn
    obtain ⟨d, hd, hfd⟩ := hh e he hn
    exact hclean d hd hfd

theorem possible_mono {i j : Nat} (hi : Possible m S P i) (hij : i ≤ j) :
    Possible m S P j := by
  obtain ⟨w,F,⟨hw,hf,hv⟩,hp⟩ := hi
  exact ⟨w,F,⟨hw,m.grows hf hij,hv⟩,hp⟩

theorem possible_weaken {T : Family E} (h : ∀ e, T e → S e)
    (hs : Possible m S P k) : Possible m T P k := by
  obtain ⟨w,F,⟨hw,hf,hv⟩,hp⟩ := hs
  exact ⟨w,F,⟨hw,hf,fun e he => hv e (h e he)⟩,hp⟩

/-- For a common sign, all readings require the very same sign.
    Nonemptiness of R is needed for the reverse implication. -/
theorem uniform_iff [Nonempty R] {q : R → W → Bool} {b : Bool} :
    Warrant m S (Uniform q b) k ↔ ∀ r, Warrant m S (fun w => q r w = b) k := by
  constructor
  · intro h r
    obtain ⟨hc, ha⟩ := warrant_iff.mp h
    exact warrant_iff.mpr ⟨hc, fun w F hw => ha w F hw r⟩
  · intro h
    obtain ⟨r₀⟩ := (inferInstance : Nonempty R)
    exact warrant_iff.mpr ⟨(h r₀).1, fun w F hw r =>
      (warrant_iff.mp (h r)).2 w F hw⟩

theorem opposed_no_uniform {q : R → W → Bool} {a b : R}
    (hy : Warrant m S (fun w => q a w = true) k)
    (hn : Warrant m S (fun w => q b w = false) k) :
    ¬ ∃ s, Warrant m S (Uniform q s) k := by
  rintro ⟨s, h⟩
  obtain ⟨w,F,hw,_⟩ := h.1
  have hu := (warrant_iff.mp h).2 w F hw
  have hyes := (warrant_iff.mp hy).2 w F hw
  have hno := (warrant_iff.mp hn).2 w F hw
  exact Bool.noConfusion (hyes.symm.trans ((hu a).trans ((hu b).symm.trans hno)))

/-- The threshold none denotes infinity. -/
def Reached (t : Option Nat) (k : Nat) : Prop :=
  ∃ n, t = some n ∧ n ≤ k

def Threshold (p : Nat → Prop) (t : Option Nat) : Prop :=
  ∀ k, p k ↔ Reached t k

private theorem has_least (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ p j
    · obtain ⟨j,hj,hp⟩ := h
      exact ih j hj hp
    · exact ⟨n,hn,fun j hp => Nat.le_of_not_lt fun hj => h ⟨j,hj,hp⟩⟩

theorem threshold_exists (m : Model W E D) (S : Family E) (P : Family W) :
    ∃ t, Threshold (Possible m S P) t := by
  by_cases h : ∃ n, Possible m S P n
  · obtain ⟨n,hn⟩ := h
    obtain ⟨i,hi,least⟩ := has_least (Possible m S P) n hn
    refine ⟨some i,fun k => ⟨fun hk => ⟨i,rfl,least k hk⟩, ?_⟩⟩
    rintro ⟨j,eq,hj⟩
    cases eq
    exact possible_mono hi hj
  · refine ⟨none,fun k => ⟨fun hk => False.elim (h ⟨k,hk⟩), ?_⟩⟩
    rintro ⟨_,eq,_⟩
    cases eq

theorem threshold_unique {p : Nat → Prop} {x y : Option Nat}
    (hx : Threshold p x) (hy : Threshold p y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j =>
      obtain ⟨_,h,_⟩ := (hx j).mp ((hy j).mpr ⟨j,rfl,Nat.le_refl j⟩)
      cases h
  | some i =>
    obtain ⟨j,hj,hji⟩ := (hy i).mp ((hx i).mpr ⟨i,rfl,Nat.le_refl i⟩)
    subst y
    obtain ⟨a,ha,haj⟩ := (hx j).mp ((hy j).mpr ⟨j,rfl,Nat.le_refl j⟩)
    cases ha
    exact congrArg some (Nat.le_antisymm haj hji)

theorem warrant_window {α β : Option Nat}
    (ha : Threshold (Coherent m S) α) (hb : Threshold (Counter m S P) β) :
    Warrant m S P k ↔ Reached α k ∧ ¬ Reached β k := by
  unfold Warrant
  rw [ha k, hb k]

/-- The group can become necessary when the fault budget grows,
    then cease to be sufficient. This is not a claim of authorship. -/
theorem dependence_window {α β γ : Option Nat}
    (ha : Threshold (Coherent m S) α) (hb : Threshold (Counter m S P) β)
    (hg : Threshold (Counter m (remove S G) P) γ) :
    Essential m S G P k ↔ Reached α k ∧ Reached γ k ∧ ¬ Reached β k := by
  constructor
  · rintro ⟨h, hm⟩
    have hv := (warrant_window ha hb).mp h
    refine ⟨hv.1, (hg k).mp ?_, hv.2⟩
    exact Classical.byContradiction fun hn =>
      hm ⟨possible_weaken (fun _ he => he.1) h.1,hn⟩
  · rintro ⟨a,g,b⟩
    exact ⟨(warrant_window ha hb).mpr ⟨a,b⟩,
      fun hm => hm.2 ((hg k).mpr g)⟩

theorem live_add {w : W} {F : Family D} :
    Live m (add S H) w F k ↔ Live m S w F k ∧ Valid m H w F := by
  constructor
  · rintro ⟨hw,hf,hv⟩
    exact ⟨⟨hw,hf,fun e he => hv e (.inl he)⟩,fun e he => hv e (.inr he)⟩
  · rintro ⟨⟨hw,hf,hs⟩,hh⟩
    exact ⟨hw,hf,fun e he => he.elim (hs e) (hh e)⟩

/-- Precise repair condition when the same fault model and states are used.
    Every old bad state/failure pair must be challenged by clean new evidence.
    Some good pair must remain to prevent a vacuous repair. -/
theorem repair_iff :
    Warrant m (add S H) P k ↔
    (∃ w F, Live m S w F k ∧ P w ∧ Valid m H w F) ∧
    ∀ w F, Live m S w F k → ¬ P w →
      ∃ e, H e ∧ Clean m e F ∧ ¬ m.asserts e w := by
  constructor
  · intro h
    obtain ⟨w,F,hw,_⟩ := h.1
    obtain ⟨hs,hh⟩ := live_add.mp hw
    refine ⟨⟨w,F,hs,(warrant_iff.mp h).2 w F hw,hh⟩,?_⟩
    intro v f hv hn
    apply Classical.byContradiction
    intro hnone
    have hold : Valid m H v f := by
      intro e he hc
      exact Classical.byContradiction fun hbad => hnone ⟨e,he,hc,hbad⟩
    exact h.2 ⟨v,f,live_add.mpr ⟨hv,hold⟩,hn⟩
  · rintro ⟨⟨w,F,hw,_,hv⟩,hcover⟩
    refine ⟨⟨w,F,live_add.mpr ⟨hw,hv⟩,trivial⟩,?_⟩
    rintro ⟨v,f,hnew,hn⟩
    obtain ⟨hs,hh⟩ := live_add.mp hnew
    obtain ⟨e,he,hclean,hbad⟩ := hcover v f hs hn
    exact hbad (hh e he hclean)

/-- A duplicate or weaker item using every dependency of its original
    cannot restore a lost warrant, even if it has a different filename. -/
theorem redundant_add
    (hsim : ∀ a, H a → ∃ e, S e ∧ (∀ d, m.needs e d → m.needs a d) ∧
      ∀ w, m.asserts e w → m.asserts a w) :
    Warrant m (add S H) P k ↔ Warrant m S P k := by
  have eq : ∀ w F, Live m (add S H) w F k ↔ Live m S w F k := by
    intro w F
    refine ⟨fun h => (live_add.mp h).1, fun h => live_add.mpr ⟨h, ?_⟩⟩
    intro a ha hclean
    obtain ⟨e,he,hd,hw⟩ := hsim a ha
    exact hw w (h.2.2 e he fun d h' => hclean d (hd d h'))
  have poss : ∀ T, Possible m (add S H) T k ↔ Possible m S T k := by
    intro T
    constructor
    · rintro ⟨w,F,hw,ht⟩
      exact ⟨w,F,(eq w F).mp hw,ht⟩
    · rintro ⟨w,F,hw,ht⟩
      exact ⟨w,F,(eq w F).mpr hw,ht⟩
  exact and_congr (poss _) (not_congr (poss _))

/-- No classifier using only identical visible features can always distinguish
    two packets requiring opposite judgments. -/
theorem indistinguishable {X Y : Type} (view : X → Y) (needed : X → Prop)
    (a b : X) (eq : view a = view b) (ha : needed a) (hb : ¬ needed b) :
    ¬ ∃ f : Y → Prop, ∀ x, f (view x) ↔ needed x := by
  rintro ⟨f,hf⟩
  exact hb ((hf b).mp (eq ▸ (hf a).mpr ha))

#print axioms live_iff_hits
#print axioms uniform_iff
#print axioms opposed_no_uniform
#print axioms threshold_exists
#print axioms threshold_unique
#print axioms warrant_window
#print axioms dependence_window
#print axioms repair_iff
#print axioms redundant_add
#print axioms indistinguishable
end TP01
