/-
TP-01 · Confirmations and reversals
Rows are predicates on R. Membership means agreement with the original
answer, so the default row is all coordinates. Equivalence of this coding
with a Bool vector uses ordinary classical logic.
-/
import Profiles
set_option autoImplicit false

namespace TP01.Confirm
open Profiles
variable {R D : Type}

abbrev Rows (R : Type) := Family (Family R)
def topRow (R : Type) : Family R := fun _ => True

def Entails (X : Rows R) (A : Family R) (i : R) : Prop :=
  ∀ v, X v → Below A v → v i

/-- All intersections of rows of X, including the empty intersection. -/
def Meets (X : Rows R) : Rows R :=
  fun v => ∃ T : Rows R, (∀ x, T x → X x) ∧ (∀ i, v i ↔ ∀ x, T x → x i)

theorem included {v : Family R} {X : Rows R} (h : X v) : Meets X v := by
  refine ⟨fun u => u=v, ?_, ?_⟩
  · rintro x rfl
    exact h
  · intro i
    constructor
    · rintro hv x rfl
      exact hv
    · exact fun hx => hx v rfl

theorem entails_meets {X : Rows R} {A : Family R} {i : R} :
    Entails (Meets X) A i ↔ Entails X A i := by
  constructor
  · exact fun h v hv => h v (included hv)
  · intro h v hv sub
    obtain ⟨T,ht,heq⟩ := hv
    exact (heq i).mpr fun x hx =>
      h x (ht x hx) fun j hj => (heq j).mp (sub j hj) x hx

theorem meet_iff {X : Rows R} {v : Family R} :
    Meets X v ↔ ∀ i, Entails X v i → v i := by
  constructor
  · exact fun h i hi => (entails_meets.mpr hi) v h (refl_below _)
  · intro h
    refine ⟨fun u => X u ∧ Below v u,fun _ hu => hu.1,?_⟩
    intro i
    exact ⟨fun hi u hu => hu.2 i hi,fun hh =>
      h i fun u hx hs => hh u ⟨hx,hs⟩⟩

theorem meet_theory {X Y : Rows R} :
    (∀ v, Meets X v ↔ Meets Y v) ↔
    ∀ A i, Entails X A i ↔ Entails Y A i := by
  constructor
  · intro h A i
    rw [← entails_meets (X:=X),← entails_meets (X:=Y)]
    exact ⟨fun l v hv => l v ((h v).mpr hv),fun l v hv => l v ((h v).mp hv)⟩
  · intro h v
    rw [meet_iff,meet_iff]
    exact ⟨fun hv i he => hv i ((h v i).mpr he),fun hv i he => hv i ((h v i).mp he)⟩

def atFault (M : Table (Family R) D) (F : Family D) : Rows R := fun v => M v F

/-- After confirming A, is a departure from the original answer to i still
possible? The positive option is always possible for nonempty policies
if the default row is retained in every fault set. -/
def Deviates (M : Table (Family R) D) (p : Family (Family D))
    (A : Family R) (i : R) : Prop :=
  Can M p (fun v => Below A v ∧ ¬ v i)

theorem confirm_possible {M : Table (Family R) D}
    (ht : ∀ F, M (topRow R) F) {p : Family (Family D)}
    (hp : ∃ F, p F) (A : Family R) (i : R) :
    Can M p (fun v => Below A v ∧ v i) := by
  obtain ⟨F,h⟩ := hp
  exact ⟨F,topRow R,h,ht F,fun _ _ => trivial,trivial⟩

theorem downward_probe {M : Table (Family R) D} (hu : Up M)
    (F : Family D) (A : Family R) (i : R) :
    Entails (atFault M F) A i ↔ ¬ Deviates M (Down F) A i := by
  constructor
  · rintro h ⟨G,v,hg,hv,ha,hi⟩
    exact hi (h v (hu v G F hg hv) ha)
  · intro h v hv ha
    exact Classical.byContradiction fun hi => h ⟨F,v,refl_below F,hv,ha,hi⟩

theorem confirmation_iff {M N : Table (Family R) D}
    (hm : Up M) (hn : Up N) :
    (∀ F v, Meets (atFault M F) v ↔ Meets (atFault N F) v) ↔
    ∀ p A i, Deviates M p A i ↔ Deviates N p A i := by
  constructor
  · intro h p A i
    constructor
    · rintro ⟨F,v,hf,hv,ha,hi⟩
      apply Classical.byContradiction
      intro he
      have hy : Entails (atFault N F) A i := by
        intro w hw hs
        exact Classical.byContradiction fun n => he ⟨F,w,hf,hw,hs,n⟩
      exact hi (((meet_theory.mp (h F)) A i).mpr hy v hv ha)
    · rintro ⟨F,v,hf,hv,ha,hi⟩
      apply Classical.byContradiction
      intro he
      have hx : Entails (atFault M F) A i := by
        intro w hw hs
        exact Classical.byContradiction fun n => he ⟨F,w,hf,hw,hs,n⟩
      exact hi (((meet_theory.mp (h F)) A i).mp hx v hv ha)
  · intro h F
    apply meet_theory.mpr
    intro A i
    rw [downward_probe hm,downward_probe hn,h (Down F) A i]

/-- P are confirmed coordinates. Z is a list of counter-confirmations.
    A failure of this test says P implies the disjunction of Z. -/
def Match (A : Family R) (Z : List R) (v : Family R) : Prop :=
  Below A v ∧ ∀ i, i ∈ Z → ¬ v i

def BoundedCan (M : Table (Family R) D) (p : Family (Family D))
    (A : Family R) (Z : List R) := Can M p (Match A Z)

def PossibleReply (M : Table (Family R) D) (p : Family (Family D))
    (A : Family R) (Z : List R) (i : R) (b : Bool) : Prop :=
  Can M p (fun v => Match A Z v ∧ if b then v i else ¬ v i)

theorem reply_no (M : Table (Family R) D) (p : Family (Family D))
    (A : Family R) (Z : List R) (i : R) :
    PossibleReply M p A Z i false ↔ BoundedCan M p A (i::Z) := by
  constructor
  · rintro ⟨F,v,hf,hv,⟨ha,hz⟩,hi⟩
    refine ⟨F,v,hf,hv,ha,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hin
    · exact hi
    · exact hz j hin
  · rintro ⟨F,v,hf,hv,ha,hz⟩
    exact ⟨F,v,hf,hv,⟨ha,fun j hj => hz j (List.mem_cons.mpr (.inr hj))⟩,
      hz i (List.mem_cons.mpr (.inl rfl))⟩

theorem reply_yes (M : Table (Family R) D) (p : Family (Family D))
    (A : Family R) (Z : List R) (i : R) :
    PossibleReply M p A Z i true ↔ BoundedCan M p (fun j => A j ∨ j=i) Z := by
  constructor
  · rintro ⟨F,v,hf,hv,⟨ha,hz⟩,hi⟩
    refine ⟨F,v,hf,hv,?_,hz⟩
    rintro j (hj|rfl)
    · exact ha j hj
    · exact hi
  · rintro ⟨F,v,hf,hv,ha,hz⟩
    exact ⟨F,v,hf,hv,⟨fun j hj => ha j (.inl hj),hz⟩,ha i (.inr rfl)⟩

theorem bounded_iff {M N : Table (Family R) D}
    (ht : ∀ F, M (topRow R) F) (ht' : ∀ F, N (topRow R) F) (b : Nat) :
    (∀ p A Z, List.length Z ≤ b+1 →
      (BoundedCan M p A Z ↔ BoundedCan N p A Z)) ↔
    (∀ p A Z i s, List.length Z ≤ b →
      (PossibleReply M p A Z i s ↔ PossibleReply N p A Z i s)) := by
  constructor
  · intro h p A Z i s hz
    cases s with
    | false =>
      rw [reply_no,reply_no]
      exact h p A _ (Nat.succ_le_succ hz)
    | true =>
      rw [reply_yes,reply_yes]
      exact h p _ Z (Nat.le_trans hz (Nat.le_succ _))
  · intro h p A Z hz
    cases Z with
    | nil =>
      constructor
      · rintro ⟨F,_,hf,_⟩
        exact ⟨F,topRow R,hf,ht' F,fun _ _ => trivial,fun _ h' => by cases h'⟩
      · rintro ⟨F,_,hf,_⟩
        exact ⟨F,topRow R,hf,ht F,fun _ _ => trivial,fun _ h' => by cases h'⟩
    | cons i Z =>
      rw [← reply_no,← reply_no]
      exact h p A Z i false (Nat.le_of_succ_le_succ hz)

#print axioms meet_iff
#print axioms meet_theory
#print axioms confirm_possible
#print axioms confirmation_iff
#print axioms bounded_iff
end TP01.Confirm
