/-
TP-01 · Which policies let bounded corrections determine every revision?
An offered policy is downward closed. Its maximal fault sets dominate
all its members (automatic with finitely many sources). Exact-fault rows
are closed under intersections, as for positive Horn implications.
The number t counts *negative entries including the query*. Thus t=b+1
if b reversals can be supplied as premises. A row records agreement with
the original answer, which may differ in sign between readings.
Lean 4.27.0 + Std. No finite counts, probabilities or empirical claims here.
-/
import Confirm
set_option autoImplicit false

namespace TP01.Tests
open Profiles Confirm
variable {D R : Type}
abbrev Policy (D : Type) := Family (Family D)
abbrev Packet (R D : Type) := Table (Family R) D
def empty (X : Type) : Family X := fun _ => False
def Maximal (p : Policy D) (H : Family D) : Prop :=
  p H ∧ ∀ J, p J → Below H J → Below J H

structure Menu (D : Type) where
  offers : Family (Policy D)
  lower : ∀ {p F G}, offers p → p G → Below F G → p F
  dominates : ∀ {p F}, offers p → p F → ∃ H, Maximal p H ∧ Below F H

/-- Exact-fault Horn closure, and a uniquely fixed answer when nothing fails. -/
structure Admissible (M : Packet R D) : Prop where
  up : Up M
  closed : ∀ F v, Meets (atFault M F) v → M v F
  fresh : ∀ v, M v (empty D) ↔ v = topRow R

def Observe (m : Menu D) (t : Nat) (M N : Packet R D) : Prop :=
  ∀ p, m.offers p → ∀ A Z, List.length Z ≤ t →
    (BoundedCan M p A Z ↔ BoundedCan N p A Z)

def Everything (m : Menu D) (M N : Packet R D) : Prop :=
  ∀ p, m.offers p → ∀ v, (∃ F, p F ∧ M v F) ↔ (∃ F, p F ∧ N v F)

def Sufficient (m : Menu D) (R : Type) (t : Nat) : Prop :=
  ∀ M N : Packet R D, Admissible M → Admissible N → Observe m t M N →
    Everything m M N

/-- Color the maximal fault sets of an offered policy by readings.
    Every maximal H must be testable in some offered subpolicy covered
    by at most t colors among those original maximal sets. -/
def Covered (m : Menu D) (R : Type) (t : Nat) : Prop :=
  ∀ p, m.offers p → ∀ H, Maximal p H → ∀ f : Family D → R,
    ∃ q, m.offers q ∧ q H ∧ Below q p ∧ ∃ Z : List R, Z.length ≤ t ∧
      ∀ F, q F → ∃ J, Maximal p J ∧ Below F J ∧ f J ∈ Z

private theorem antisymm {A B : Family D} (ha : Below A B) (hb : Below B A) : A=B :=
  funext fun x => propext ⟨ha x,hb x⟩

private theorem sub_empty (F : Family D) : Below (empty D) F := fun _ h => h.elim

theorem top_of {M : Packet R D} (h : Admissible M) (F : Family D) :
    M (topRow R) F := h.up _ _ F (sub_empty F) ((h.fresh _).mpr rfl)

theorem observe_as_replies {M N : Packet R D} (h : ∀ F, M (topRow R) F)
    (g : ∀ F, N (topRow R) F) (m : Menu D) (b : Nat) :
    Observe m (b+1) M N ↔
    ∀ p, m.offers p → ∀ A Z i s, List.length Z ≤ b →
      (PossibleReply M p A Z i s ↔ PossibleReply N p A Z i s) := by
  constructor
  · intro obs p hp A Z i s hz
    cases s with
    | false =>
      rw [reply_no,reply_no]
      exact obs p hp A _ (Nat.succ_le_succ hz)
    | true =>
      rw [reply_yes,reply_yes]
      exact obs p hp _ Z (Nat.le_trans hz (Nat.le_succ _))
  · intro rep p hp A Z hz
    cases Z with
    | nil =>
      constructor
      · rintro ⟨F,_,hf,_⟩
        exact ⟨F,topRow R,hf,g F,fun _ _ => trivial,fun _ hx => by cases hx⟩
      · rintro ⟨F,_,hf,_⟩
        exact ⟨F,topRow R,hf,h F,fun _ _ => trivial,fun _ hx => by cases hx⟩
    | cons i Z =>
      rw [← reply_no,← reply_no]
      exact rep p hp A Z i false (Nat.le_of_succ_le_succ hz)

private theorem transfer [Nonempty R] {m : Menu D} {t : Nat}
    (cov : Covered m R t) {M N : Packet R D} (hm : Admissible M)
    (hn : Admissible N) (obs : Observe m t M N) {p : Policy D} (hp : m.offers p)
    (v : Family R) (pos : ∃ F, p F ∧ M v F) : ∃ F, p F ∧ N v F := by
  classical
  apply Classical.byContradiction
  intro hno
  obtain ⟨F,hf,hv⟩ := pos
  obtain ⟨H,hh,sub⟩ := m.dominates hp hf
  have challenge : ∀ J, ∃ i : R, Maximal p J →
      ¬ v i ∧ Entails (atFault N J) v i := by
    intro J
    by_cases hj : Maximal p J
    · suffices ∃ i, ¬ v i ∧ Entails (atFault N J) v i by
        obtain ⟨i,hi⟩ := this
        exact ⟨i,fun _ => hi⟩
      apply Classical.byContradiction
      intro h
      exact hno ⟨J,hj.1,hn.closed J v (meet_iff.mpr fun i ent =>
        Classical.byContradiction fun n => h ⟨i,n,ent⟩)⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty R), fun h => (hj h).elim⟩
  obtain ⟨f,hit⟩ := Classical.axiomOfChoice challenge
  obtain ⟨q,hq,qh,_,Z,hz,cover⟩ := cov p hp H hh f
  let Z' := Z.filter (fun i => decide (¬ v i))
  have hz' : Z'.length ≤ t := Nat.le_trans (List.length_filter_le _ _) hz
  have ok : BoundedCan M q v Z' := by
    refine ⟨H,v,qh,hm.up v F H sub hv,refl_below _,?_⟩
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  obtain ⟨G,w,hg,hw,hwv,neg⟩ := (obs q hq v Z' hz').mp ok
  obtain ⟨J,hj,gj,ij⟩ := cover G hg
  have a := hit J hj
  have mem : f J ∈ Z' := List.mem_filter.mpr ⟨ij,decide_eq_true a.1⟩
  exact neg (f J) mem (a.2 w (hn.up w G J gj hw) hwv)

theorem covered_suffices [Nonempty R] (m : Menu D) (t : Nat)
    (h : Covered m R t) : Sufficient m R t := by
  intro M N hm hn obs p hp v
  exact ⟨transfer h hm hn obs hp v,
    transfer h hn hm (fun q hq A Z hz => (obs q hq A Z hz).symm) hp v⟩

/- Counterexample when coverage fails.
   Y has unit requirements. X allows the empty row at exactly one
   maximal point H as well. Both have intersection-closed fibers. -/
def forced (p : Policy D) (f : Family D → R) (F : Family D) : Family R :=
  fun i => F = empty D ∨ ∃ J, Maximal p J ∧ Below F J ∧ f J=i

def unitTable (p : Policy D) (f : Family D → R) : Packet R D :=
  fun v F => Below (forced p f F) v

def extraTable (p : Policy D) (H : Family D) (f : Family D → R) : Packet R D :=
  fun v F => unitTable p f v F ∨ (F=H ∧ v=empty R)

private theorem unit_ok (p : Policy D) (f : Family D → R) :
    Admissible (unitTable p f) := by
  constructor
  · intro v F G sub h i hi
    apply h i
    rcases hi with h0|⟨J,hj,gj,e⟩
    · subst G
      exact .inl (antisymm sub (sub_empty _))
    · exact .inr ⟨J,hj,trans_below sub gj,e⟩
  · intro F v hv i hi
    exact (meet_iff.mp hv) i (fun _ h _ => h i hi)
  · intro v
    constructor
    · intro h
      exact antisymm (fun _ _ => trivial) (fun i _ => h i (.inl rfl))
    · rintro rfl
      exact fun _ _ => trivial

private theorem extra_ok {m : Menu D} {p : Policy D} {H : Family D}
    (hp : m.offers p) (hh : Maximal p H) (ne : H ≠ empty D)
    (f : Family D → R) : Admissible (extraTable p H f) := by
  have hu := unit_ok p f
  constructor
  · intro v F G sub h
    rcases h with a|⟨rfl,rfl⟩
    · exact .inl (hu.up _ _ _ sub a)
    by_cases eq : G=F
    · exact .inr ⟨eq,rfl⟩
    refine .inl ?_
    intro i hi
    rcases hi with g0|⟨J,hj,gj,_⟩
    · subst G
      exact (ne (antisymm sub (sub_empty _))).elim
    · exact (eq (antisymm (hh.2 G (m.lower hp hj.1 gj) sub) sub)).elim
  · intro F v hv
    by_cases ex : F=H ∧ v=empty R
    · exact .inr ex
    refine .inl ?_
    intro i hi
    apply (meet_iff.mp hv) i
    intro w hw sub
    rcases hw with a|⟨e,rfl⟩
    · exact a i hi
    · exact (ex ⟨e,antisymm sub (sub_empty _)⟩).elim
  · intro v
    exact ⟨fun a => a.elim (hu.fresh v).mp (fun b => (ne b.1.symm).elim),
      fun a => .inl ((hu.fresh v).mpr a)⟩

private theorem forced_hit {p : Policy D} {f : Family D → R} {q : Policy D}
    {A : Family R} {Z : List R} (ha : Below A (empty R))
    (no : ¬ BoundedCan (unitTable p f) q A Z)
    {F : Family D} (hf : q F) (ne : F ≠ empty D) :
    ∃ J, Maximal p J ∧ Below F J ∧ f J ∈ Z := by
  apply Classical.byContradiction
  intro h
  refine no ⟨F,forced p f F,hf,refl_below _,trans_below ha (sub_empty _),?_⟩
  rintro i hi (e|⟨J,hj,sub,rfl⟩)
  · exact ne e
  · exact h ⟨J,hj,sub,hi⟩

theorem coverage_needed {m : Menu D} {t : Nat} (ht : 1 ≤ t)
    (suff : Sufficient m R t) : Covered m R t := by
  classical
  intro p hp H hh f
  by_cases e : H=empty D
  · refine ⟨p,hp,hh.1,refl_below _,[f H],ht,?_⟩
    intro F hf
    have sub : Below H F := e.symm ▸ sub_empty F
    exact ⟨H,hh,hh.2 F hf sub,by simp⟩
  let M := extraTable p H f
  let N := unitTable p f
  apply Classical.byContradiction
  intro no_cover
  have obs : Observe m t M N := by
    intro q hq A Z hz
    constructor
    · rintro ⟨F,v,hf,hv,ha,hzv⟩
      rcases hv with a|⟨rfl,rfl⟩
      · exact ⟨F,v,hf,a,ha,hzv⟩
      apply Classical.byContradiction
      intro no
      have ht0 := forced_hit ha no hf e
      have sub : Below q p := by
        intro G hg
        by_cases g0 : G=empty D
        · exact m.lower hp hh.1 (g0.symm ▸ sub_empty _)
        · obtain ⟨J,hj,gj,_⟩ := forced_hit ha no hg g0
          exact m.lower hp hj.1 gj
      refine no_cover ⟨q,hq,hf,sub,Z,hz,?_⟩
      intro G hg
      by_cases g0 : G=empty D
      · obtain ⟨J,hj,_,mem⟩ := ht0
        exact ⟨J,hj,g0.symm ▸ sub_empty J,mem⟩
      · exact forced_hit ha no hg g0
    · rintro ⟨F,v,hf,hv,rest⟩
      exact ⟨F,v,hf,.inl hv,rest⟩
  have allEq := suff M N (extra_ok hp hh e f) (unit_ok p f) obs
  have bad : ∃ F, p F ∧ M (empty R) F := ⟨H,hh.1,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨F,hf,hv⟩ := (allEq p hp _).mp bad
  obtain ⟨J,hj,sub⟩ := m.dominates hp hf
  exact hv (f J) (.inr ⟨J,hj,sub,rfl⟩)

theorem coverage_iff [Nonempty R] (m : Menu D) (b : Nat) :
    Sufficient m R (b+1) ↔ Covered m R (b+1) :=
  ⟨coverage_needed (Nat.succ_le_succ (Nat.zero_le _)),covered_suffices m _⟩

theorem everything_as_tests (rs : List R) (all : ∀ i, i ∈ rs) (m : Menu D)
    (M N : Packet R D) :
    Everything m M N ↔ ∀ p, m.offers p → ∀ A Z,
      BoundedCan M p A Z ↔ BoundedCan N p A Z := by
  classical
  constructor
  · intro h p hp A Z
    constructor
    · rintro ⟨F,v,hf,hv,fit⟩
      obtain ⟨G,hg,hw⟩ := (h p hp v).mp ⟨F,hf,hv⟩
      exact ⟨G,v,hg,hw,fit⟩
    · rintro ⟨F,v,hf,hv,fit⟩
      obtain ⟨G,hg,hw⟩ := (h p hp v).mpr ⟨F,hf,hv⟩
      exact ⟨G,v,hg,hw,fit⟩
  · intro h p hp v
    let Z := rs.filter (fun i => decide (¬ v i))
    have cv : ∀ X : Packet R D, (∃ F, p F ∧ X v F) ↔ BoundedCan X p v Z := by
      intro X
      constructor
      · rintro ⟨F,hf,hv⟩
        exact ⟨F,v,hf,hv,refl_below _,fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2⟩
      · rintro ⟨F,u,hf,hu,sub,neg⟩
        have eu : v=u := antisymm sub (fun i hi => Classical.byContradiction fun n =>
          neg i (List.mem_filter.mpr ⟨all i,decide_eq_true n⟩) hi)
        exact ⟨F,hf,eu.symm ▸ hu⟩
    exact (cv M).trans ((h p hp v Z).trans (cv N).symm)

/-- Principal policies must be available at the maximal points that matter. -/
def Isolates (m : Menu D) : Prop :=
  ∀ p, m.offers p → ∀ H, Maximal p H → m.offers (Down H)

private theorem singleton_mem {X : Type} {L : List X} (hl : L.length ≤ 1)
    {x y : X} (hx : x ∈ L) (hy : y ∈ L) : x=y := by
  cases L with
  | nil => cases hx
  | cons z zs =>
    have ha : zs.length = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hl)
    have e := List.length_eq_zero_iff.mp ha
    subst zs
    exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm

theorem isolate_iff (m : Menu D) (x y : R) (ne : x ≠ y) :
    Sufficient m R 1 ↔ Isolates m := by
  classical
  letI : Nonempty R := ⟨x⟩
  rw [coverage_iff (R:=R) m 0]
  constructor
  · intro cov p hp H hh
    let f : Family D → R := fun J => if J=H then x else y
    obtain ⟨q,hq,qh,_,Z,hz,cover⟩ := cov p hp H hh f
    obtain ⟨J,hj,hj',jz⟩ := cover H qh
    have eq := antisymm (hh.2 J hj.1 hj') hj'
    have xz : x ∈ Z := by simpa [f,eq] using jz
    have all : Below q (Down H) := by
      intro F hf
      obtain ⟨K,hk,fk,kz⟩ := cover F hf
      have same : x=f K := singleton_mem hz xz kz
      have ek : K=H := Classical.byContradiction fun h => ne (by simpa [f,h] using same)
      exact ek ▸ fk
    have eq' : q=Down H := antisymm all (fun _ sub => m.lower hq qh sub)
    exact eq' ▸ hq
  · intro iso p hp H hh f
    refine ⟨Down H,iso p hp H hh,refl_below _,
      fun _ sub => m.lower hp hh.1 sub,[f H],Nat.le_refl _,?_⟩
    exact fun _ sub => ⟨H,hh,sub,by simp⟩

#print axioms observe_as_replies
#print axioms covered_suffices
#print axioms coverage_needed
#print axioms coverage_iff
#print axioms everything_as_tests
#print axioms isolate_iff
end TP01.Tests
