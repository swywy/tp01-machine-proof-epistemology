/-
TP01. When does agreeing on local designators have exactly the same
feasibility profile as agreeing directly on objects? An undefined lookup is
allowed but never counts as an answer. No finite-type assumptions.
-/
import Joint
set_option autoImplicit false
namespace TP01.Naming
open Joint
variable {W X Y A I K : Type}

/-- A complete list of the objects delivered in each possible case. -/
abbrev Trace (W A : Type) := W → A

/-- At each row there must be a common denotation, not merely one successful lookup. -/
def names (x : W → X) (y : W → Y) (p : W → I → Option A) (q : W → K → Option A)
    (t : Trace W A) : Prop :=
  ∃ u : X → I, ∃ v : Y → K, ∀ w, p w (u (x w)) = some (t w) ∧ q w (v (y w)) = some (t w)

def stable (x : W → X) (y : W → Y) (t : Trace W A) : Prop :=
  ∀ w z, adjacent x y w z → t w = t z

def fits (D : Trace W A → Prop) (J : W → A → Prop) : Prop :=
  ∃ t, D t ∧ ∀ w, J w (t w)

def sub (J H : W → A → Prop) : Prop := ∀ w a, J w a → H w a

/-- Even if authorizations are limited to refinements of H, singleton rows
suffice. The set of all achievable traces is what matters. -/
theorem refinements (H : W → A → Prop) (D E : Trace W A → Prop) :
    (∀ J, sub J H → fits D J → fits E J) ↔
    (∀ t, (∀ w, H w (t w)) → D t → E t) := by
  constructor
  · intro test t licensed h
    obtain ⟨z,hz,eq⟩ := test (fun w a => a = t w) (by
      intro w a ha
      exact ha.symm ▸ licensed w) ⟨t,h,fun _ => rfl⟩
    have e : z = t := funext eq
    exact e ▸ hz
  · rintro hh J lim ⟨t,h,ok⟩
    exact ⟨t,hh t (fun w => lim w _ (ok w)) h,ok⟩

theorem tests (D E : Trace W A → Prop) :
    (∀ J, fits D J → fits E J) ↔ ∀ t, D t → E t := by
  constructor
  · intro m t
    exact (refinements (fun _ _ => True) D E).mp
      (fun J _ => m J) t (fun _ => trivial)
  · rintro k J ⟨t,h,hJ⟩
    exact ⟨t,k t h,hJ⟩

variable (x : W → X) (y : W → Y) (p : W → I → Option A) (q : W → K → Option A)

theorem object_test [Nonempty A] (J : W → A → Prop) :
    agree x y J ↔ fits (stable x y) J := by
  rw [agreement,← components]
  constructor
  · rintro ⟨t,h,k⟩
    exact ⟨t,k,h⟩
  · rintro ⟨t,h,k⟩
    exact ⟨t,k,h⟩

/-- Can the two offices jointly designate each fixed object in all worlds? -/
def coverage : Prop := ∀ a : A, names x y p q (fun _ => a)

/-- Can a successful joint designation change its denotation undetectably
for either one of the two offices? Constrain only successful pairs. -/
def persistence : Prop := ∀ t, names x y p q t → stable x y t

theorem choose_names [Nonempty A] :
    (∀ t, stable x y t → names x y p q t) ↔ coverage x y p q := by
  constructor
  · exact fun all a => all _ (fun _ _ _ => rfl)
  · intro all t loc
    obtain ⟨f,hf⟩ := factor x t (fun i j e => loc i j (Or.inl e))
    obtain ⟨g,hg⟩ := factor y t (fun i j e => loc i j (Or.inr e))
    let l (a : A) := Classical.choose (all a)
    let r (a : A) := Classical.choose (Classical.choose_spec (all a))
    have sol (a : A) (w) : p w (l a (x w)) = some a ∧ q w (r a (y w)) = some a :=
      Classical.choose_spec (Classical.choose_spec (all a)) w
    refine ⟨fun i => l (f i) i,fun j => r (g j) j,?_⟩
    intro w
    simp only [hf,hg]
    exact sol _ w

theorem forward [Nonempty A] :
    (∀ J, agree x y J → fits (names x y p q) J) ↔ coverage x y p q := by
  simp only [object_test]
  rw [tests, choose_names]

theorem reverse [Nonempty A] :
    (∀ J, fits (names x y p q) J → agree x y J) ↔ persistence x y p q := by
  simp only [object_test]
  exact tests _ _

theorem replacement [Nonempty A] :
    (∀ J, agree x y J ↔ fits (names x y p q) J) ↔
      coverage x y p q ∧ persistence x y p q := by
  rw [← forward,← reverse]
  exact ⟨fun h => ⟨fun J => (h J).mp,fun J => (h J).mpr⟩,
         fun h J => ⟨h.1 J,h.2 J⟩⟩

/-- No two commands refer to the same available object at the same site. -/
def unaliased (e : W → I → Option A) : Prop :=
  ∀ w i j a, e w i = some a → e w j = some a → i = j

/-- Having stable names forces every successful pair to be stable if
neither site has aliases. It need not do so in the presence of aliases. -/
theorem no_alias (hl : unaliased p) (hr : unaliased q) (h : coverage x y p q) :
    persistence x y p q := by
  rintro t ⟨u,v,ok⟩ s z edge
  obtain ⟨f,g,both⟩ := h (t s)
  rcases edge with e|e
  · have h1 := hl s _ _ _ (both s).1 (ok s).1
    rw [e] at h1
    have h2 : p z (f (x z)) = some (t s) := (both z).1
    rw [h1,(ok z).1] at h2
    exact (Option.some.inj h2).symm
  · have h1 := hr s _ _ _ (both s).2 (ok s).2
    rw [e] at h1
    have h2 : q z (g (y z)) = some (t s) := (both z).2
    rw [h1,(ok z).2] at h2
    exact (Option.some.inj h2).symm

theorem no_alias_iff [Nonempty A] (hl : unaliased p) (hr : unaliased q) :
    (∀ J, agree x y J ↔ fits (names x y p q) J) ↔ coverage x y p q :=
  (replacement x y p q).trans ⟨And.left,fun h => ⟨h,no_alias x y p q hl hr h⟩⟩

#print axioms refinements
#print axioms tests
#print axioms object_test
#print axioms choose_names
#print axioms forward
#print axioms reverse
#print axioms replacement
#print axioms no_alias
#print axioms no_alias_iff
end TP01.Naming
