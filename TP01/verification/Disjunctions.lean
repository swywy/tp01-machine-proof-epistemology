/-
TP-01 · The general case: admissible sets of alternative conclusions.
The restricted Horn result in Tests.lean is also proved there directly.
An exact fault profile may be given by facts and implications whose head
is one of the allowed nonempty disjunctions. We require the promise on the
visible answers, not on an arbitrary representation with auxiliary atoms.
-/
import Tests
set_option autoImplicit false

namespace TP01.Alternatives
open Profiles Confirm Tests
variable {R D : Type}

structure Shapes (R : Type) where
  allows : Family (Family R)
  singleton : ∀ i, allows (fun j => j=i)
  nonempty : ∀ L, allows L → ∃ i, L i

def Hit (L v : Family R) : Prop := ∃ i, L i ∧ v i
def Lit (Z : List R) : Family R := fun i => i ∈ Z
def Prompt (M : Packet R D) (F : Family D) (v L : Family R) : Prop :=
  ¬ Hit L v ∧ ∀ w, M w F → Below v w → Hit L w

/-- The shape promise: each excluded row violates such a head, with its
    positive coordinates as the body of the implication. -/
structure FitsShapes (s : Shapes R) (M : Packet R D) : Prop where
  up : Up M
  fresh : ∀ v, M v (empty D) ↔ v=topRow R
  rule : ∀ F v, ¬ M v F → ∃ L, s.allows L ∧ Prompt M F v L

def Complete (m : Menu D) (s : Shapes R) (t : Nat) : Prop :=
  ∀ M N : Packet R D, FitsShapes s M → FitsShapes s N →
    Observe m t M N → Everything m M N

def Covers (m : Menu D) (s : Shapes R) (t : Nat) : Prop :=
  ∀ p, m.offers p → ∀ H, Maximal p H → H ≠ empty D →
    ∀ f : Family D → Family R, (∀ J, Maximal p J → s.allows (f J)) →
      ∃ q, m.offers q ∧ q H ∧ Below q p ∧ ∃ Z : List R, Z.length ≤ t ∧
        ∀ F, q F → ∃ J, Maximal p J ∧ Below F J ∧ Below (f J) (Lit Z)

private theorem antisymm {A B : Family D} (ha : Below A B) (hb : Below B A) : A=B :=
  funext fun x => propext ⟨ha x,hb x⟩

private theorem low (F : Family D) : Below (empty D) F := fun _ h => h.elim

theorem top_exists {M : Packet R D} {s : Shapes R} (hm : FitsShapes s M) (F : Family D) :
    M (topRow R) F := hm.up _ _ F (low _) ((hm.fresh _).mpr rfl)

private theorem transfer {m : Menu D} {s : Shapes R} {t : Nat}
    (cov : Covers m s t) {M N : Packet R D} (hm : FitsShapes s M)
    (hn : FitsShapes s N) (obs : Observe m t M N) {p : Policy D} (hp : m.offers p)
    (v : Family R) (pos : ∃ F, p F ∧ M v F) : ∃ F, p F ∧ N v F := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨F,hf,hv⟩ := pos
  obtain ⟨H,hh,sub⟩ := m.dominates hp hf
  have vh := hm.up v F H sub hv
  have ne : H ≠ empty D := by
    intro e
    subst H
    exact no ⟨_,hh.1,(hn.fresh v).mpr ((hm.fresh v).mp vh)⟩
  have derive : ∀ J, ∃ L, Maximal p J → s.allows L ∧ Prompt N J v L := by
    intro J
    by_cases hj : Maximal p J
    · obtain ⟨L,h⟩ := hn.rule J v (fun vx => no ⟨J,hj.1,vx⟩)
      exact ⟨L,fun _ => h⟩
    · exact ⟨empty R,fun h => (hj h).elim⟩
  obtain ⟨f,challenge⟩ := Classical.axiomOfChoice derive
  obtain ⟨q,hq,qh,_,Z,hz,cover⟩ :=
    cov p hp H hh ne f (fun J hj => (challenge J hj).1)
  let Z' := Z.filter (fun i => decide (¬ v i))
  have hz' : Z'.length ≤ t := Nat.le_trans (List.length_filter_le _ _) hz
  have yes : BoundedCan M q v Z' :=
    ⟨H,v,qh,vh,refl_below _,fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2⟩
  obtain ⟨G,w,hg,hw,hwv,neg⟩ := (obs q hq v Z' hz').mp yes
  obtain ⟨J,hj,gj,inc⟩ := cover G hg
  have bad := (challenge J hj).2
  obtain ⟨i,hi,hwi⟩ := bad.2 w (hn.up w G J gj hw) hwv
  have nvi : ¬ v i := fun h => bad.1 ⟨i,hi,h⟩
  exact neg i (List.mem_filter.mpr ⟨inc i hi,decide_eq_true nvi⟩) hwi

theorem covers_suffice (m : Menu D) (s : Shapes R) (t : Nat)
    (h : Covers m s t) : Complete m s t := by
  intro M N hm hn obs p hp v
  exact ⟨transfer h hm hn obs hp v,
    transfer h hn hm (fun q hq A Z hz => (obs q hq A Z hz).symm) hp v⟩

def units (p : Policy D) (f : Family D → Family R) : Packet R D :=
  fun v F => (F=empty D → v=topRow R) ∧
    ∀ J, Maximal p J → Below F J → Hit (f J) v

def extra (p : Policy D) (H : Family D) (f : Family D → Family R) : Packet R D :=
  fun v F => units p f v F ∨ (F=H ∧ v=empty R)

theorem units_ok {s : Shapes R} {p : Policy D} {f : Family D → Family R}
    (hf : ∀ J, Maximal p J → s.allows (f J)) : FitsShapes s (units p f) := by
  constructor
  · intro v F G sub h
    constructor
    · intro g
      subst G
      exact h.1 (antisymm sub (low _))
    · exact fun J hj gj => h.2 J hj (trans_below sub gj)
  · intro v
    refine ⟨fun h => h.1 rfl,?_⟩
    rintro rfl
    refine ⟨fun _ => rfl, ?_⟩
    intro J hj _
    obtain ⟨i,hi⟩ := s.nonempty _ (hf J hj)
    exact ⟨i,hi,trivial⟩
  · intro F v h
    by_cases fe : F=empty D
    · have missing : ∃ i, ¬ v i := by
        apply Classical.byContradiction
        intro none
        have eq : v=topRow R := antisymm (fun _ _ => trivial)
          (fun i _ => Classical.byContradiction fun n => none ⟨i,n⟩)
        refine h ⟨fun _ => eq,?_⟩
        intro J hj _
        obtain ⟨i,hi⟩ := s.nonempty _ (hf J hj)
        exact ⟨i,hi,by rw [eq]; trivial⟩
      obtain ⟨i,hi⟩ := missing
      refine ⟨fun j => j=i,s.singleton i,?_,?_⟩
      · rintro ⟨j,e,hj⟩
        exact hi (e ▸ hj)
      · intro w hw _
        exact ⟨i,rfl,by rw [hw.1 fe]; trivial⟩
    have miss : ∃ J, Maximal p J ∧ Below F J ∧ ¬ Hit (f J) v := by
      apply Classical.byContradiction
      intro none
      exact h ⟨fun e => (fe e).elim,fun J hj sub =>
        Classical.byContradiction fun n => none ⟨J,hj,sub,n⟩⟩
    obtain ⟨J,hj,sub,no⟩ := miss
    exact ⟨f J,hf J hj,no,fun _ hw _ => hw.2 J hj sub⟩

theorem extra_ok {m : Menu D} {p : Policy D} {H : Family D} {s : Shapes R}
    {f : Family D → Family R} (hp : m.offers p) (hh : Maximal p H) (ne : H ≠ empty D)
    (hf : ∀ J, Maximal p J → s.allows (f J)) : FitsShapes s (extra p H f) := by
  have hu := units_ok hf
  constructor
  · intro v F G sub h
    rcases h with a|⟨rfl,rfl⟩
    · exact .inl (hu.up _ _ _ sub a)
    by_cases eq : G=F
    · exact .inr ⟨eq,rfl⟩
    refine .inl ⟨?_,?_⟩
    · intro e
      subst G
      exact (ne (antisymm sub (low _))).elim
    · exact fun J hj gj =>
        (eq (antisymm (hh.2 G (m.lower hp hj.1 gj) sub) sub)).elim
  · intro v
    exact ⟨fun a => a.elim (hu.fresh v).mp (fun b => (ne b.1.symm).elim),
      fun a => .inl ((hu.fresh v).mpr a)⟩
  · intro F v hv
    obtain ⟨L,ok,bad,hit⟩ := hu.rule F v (fun h => hv (.inl h))
    refine ⟨L,ok,bad,?_⟩
    intro w hw sub
    rcases hw with a|⟨e,rfl⟩
    · exact hit w a sub
    · exact (hv (.inr ⟨e,antisymm sub (low _)⟩)).elim

private theorem forced_hit {p : Policy D} {f : Family D → Family R} {q : Policy D}
    {A : Family R} {Z : List R} (ha : Below A (empty R))
    (no : ¬ BoundedCan (units p f) q A Z)
    {F : Family D} (hf : q F) (ne : F ≠ empty D) :
    ∃ J, Maximal p J ∧ Below F J ∧ Below (f J) (Lit Z) := by
  apply Classical.byContradiction
  intro h
  let v : Family R := fun i => i ∉ Z
  refine no ⟨F,v,hf,⟨fun e => (ne e).elim,?_⟩,trans_below ha (low _),
    fun _ hi hv => hv hi⟩
  intro J hj sub
  apply Classical.byContradiction
  intro none
  exact h ⟨J,hj,sub,fun i hi => Classical.byContradiction fun n => none ⟨i,hi,n⟩⟩

theorem covers_needed {m : Menu D} {s : Shapes R} {t : Nat}
    (suff : Complete m s t) : Covers m s t := by
  intro p hp H hh ne f hf
  let M := extra p H f
  let N := units p f
  apply Classical.byContradiction
  intro no_cover
  have obs : Observe m t M N := by
    intro q hq A Z hz
    constructor
    · rintro ⟨F,v,hF,hv,ha,hzv⟩
      rcases hv with a|⟨rfl,rfl⟩
      · exact ⟨F,v,hF,a,ha,hzv⟩
      apply Classical.byContradiction
      intro no
      have ht0 := forced_hit ha no hF ne
      have sub : Below q p := by
        intro G hg
        by_cases g0 : G=empty D
        · exact m.lower hp hh.1 (g0.symm ▸ low _)
        · obtain ⟨J,hj,gj,_⟩ := forced_hit ha no hg g0
          exact m.lower hp hj.1 gj
      refine no_cover ⟨q,hq,hF,sub,Z,hz,?_⟩
      intro G hg
      by_cases g0 : G=empty D
      · obtain ⟨J,hj,_,mem⟩ := ht0
        exact ⟨J,hj,g0.symm ▸ low J,mem⟩
      · exact forced_hit ha no hg g0
    · rintro ⟨F,v,hF,hv,rest⟩
      exact ⟨F,v,hF,.inl hv,rest⟩
  have allEq := suff M N (extra_ok hp hh ne hf) (units_ok hf) obs
  have bad : ∃ F, p F ∧ M (empty R) F := ⟨H,hh.1,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨F,hF,hv⟩ := (allEq p hp _).mp bad
  obtain ⟨J,hj,sub⟩ := m.dominates hp hF
  obtain ⟨i,_,hi⟩ := hv.2 J hj sub
  exact hi

theorem covers_iff (m : Menu D) (s : Shapes R) (t : Nat) :
    Complete m s t ↔ Covers m s t := ⟨covers_needed,covers_suffice m s t⟩

def one (R : Type) : Shapes R where
  allows L := ∃ i, L=(fun j => j=i)
  singleton i := ⟨i,rfl⟩
  nonempty _ h := by
    obtain ⟨i,rfl⟩ := h
    exact ⟨i,rfl⟩

theorem singleton_iff (M : Packet R D) :
    FitsShapes (one R) M ↔ Admissible M := by
  constructor
  · intro h
    refine ⟨h.up,?_,h.fresh⟩
    intro F v hv
    apply Classical.byContradiction
    intro no
    obtain ⟨L,⟨i,eli⟩,miss,hit⟩ := h.rule F v no
    subst L
    have ent : Entails (atFault M F) v i := by
      intro w hw sub
      obtain ⟨j,eq,hj⟩ := hit w hw sub
      exact eq ▸ hj
    exact miss ⟨i,rfl,(meet_iff.mp hv) i ent⟩
  · intro h
    refine ⟨h.up,h.fresh,?_⟩
    intro F v no
    have c : ∃ i, ¬ v i ∧ Entails (atFault M F) v i := by
      apply Classical.byContradiction
      intro none
      exact no (h.closed F v (meet_iff.mpr fun i ent =>
        Classical.byContradiction fun n => none ⟨i,n,ent⟩))
    obtain ⟨i,n,ent⟩ := c
    refine ⟨fun j => j=i,⟨i,rfl⟩,?_,fun w hw sub => ⟨i,rfl,ent w hw sub⟩⟩
    rintro ⟨j,e,hj⟩
    exact n (e ▸ hj)

#print axioms top_exists
#print axioms covers_suffice
#print axioms units_ok
#print axioms extra_ok
#print axioms covers_needed
#print axioms covers_iff
#print axioms singleton_iff
end TP01.Alternatives
