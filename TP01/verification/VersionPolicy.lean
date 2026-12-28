/-
TP-01 · Combined theorem for prospective public explanations.
The observer can inspect a menu of source-failure policies, test a limited
set of coordinates on this version, add other POSSIBLE versions, and then
impose common coordinate facts. The only public actions are specified rows.
We characterize when these actions determine all original answer rows
under the offered policies. No data about concrete dossiers enter the test.
-/
import Disjunctions
import Context
set_option autoImplicit false

namespace TP01.VersionPolicy
open Profiles Confirm Tests Alternatives
variable {R D : Type}

def rows (M : Packet R D) (p : Policy D) : Rows R :=
  fun w => ∃ F, p F ∧ M w F

def AllActions (m : Menu D) (s : Shapes R) (S : Rows R) (K : Rows R) : Prop :=
  ∀ M N : Packet R D, FitsShapes s M → FitsShapes s N →
    (∀ p, m.offers p → Context.Responses S K (rows M p) (rows N p)) →
    Everything m M N

def Labels (s : Shapes R) (p : Policy D) (v : Family R) (f : Family D → Family R) :=
  ∀ J, Maximal p J → s.allows (f J) ∧ ¬ Hit (f J) v

def Bar (p : Policy D) (v : Family R) (f : Family D → Family R)
    (F : Family D) (w : Family R) :=
  Below v w ∧ ∃ J, Maximal p J ∧ Below F J ∧ ¬ Hit (f J) w

/-- A version-specific test, a competing public target u, and an offered
    subpolicy exposing this version. A rival must violate a marked rule. -/
def Screen (m : Menu D) (S K : Rows R) (p : Policy D) (H : Family D)
    (v : Family R) (f : Family D → Family R) :=
  ∃ q, m.offers q ∧ q H ∧ Below q p ∧ ∃ u, S u ∧ ∃ L, K L ∧
    ∀ F, q F → ∀ w, w≠u → Public.Agree L w v →
      Public.Agree (Context.common v u) w u → Bar p v f F w

def Condition (m : Menu D) (s : Shapes R) (S K : Rows R) : Prop :=
  ∀ p, m.offers p → ∀ H, Maximal p H → H≠empty D → ∀ v, v≠topRow R → ¬ S v →
    ∀ f, Labels s p v f → Screen m S K p H v f

private theorem low (F : Family D) : Below (empty D) F := fun _ h => h.elim

private theorem antisymm {A B : Family D} (a : Below A B) (b : Below B A) : A=B :=
  funext fun i => propext ⟨a i,b i⟩

private theorem transfer {m : Menu D} {s : Shapes R} {S K : Rows R}
    (useK : ∃ L, K L) (ok : Condition m s S K) {M N : Packet R D}
    (hm : FitsShapes s M) (hn : FitsShapes s N)
    (obs : ∀ p, m.offers p → Context.Responses S K (rows M p) (rows N p))
    {p : Policy D} (hp : m.offers p) (v : Family R) (hv : rows M p v) : rows N p v := by
  apply Classical.byContradiction
  intro no
  have notS : ¬ S v := by
    intro sv
    obtain ⟨L,hl⟩ := useK
    have a := (Context.self_probe (rows M p) v L).mpr hv
    exact no ((Context.self_probe (rows N p) v L).mp ((obs p hp v sv L hl v _ _ _).mp a))
  obtain ⟨F,hf,vF⟩ := hv
  obtain ⟨H,hh,sub⟩ := m.dominates hp hf
  have vh := hm.up v F H sub vF
  have vt : v≠topRow R := fun e => no ⟨H,hh.1,e.symm ▸ top_exists hn H⟩
  have he : H≠empty D := fun e => vt ((hm.fresh v).mp (e ▸ vh))
  have choose : ∀ J, ∃ L, Maximal p J → s.allows L ∧ Prompt N J v L := by
    intro J
    by_cases hj : Maximal p J
    · obtain ⟨L,h⟩ := hn.rule J v (fun vj => no ⟨J,hj.1,vj⟩)
      exact ⟨L,fun _ => h⟩
    · exact ⟨empty R,fun h => (hj h).elim⟩
  obtain ⟨f,sel⟩ := Classical.axiomOfChoice choose
  have lab : Labels s p v f := fun J hj => ⟨(sel J hj).1,(sel J hj).2.1⟩
  obtain ⟨q,hq,qh,_,u,hu,L,hl,bar⟩ := ok p hp H hh he v vt notS f lab
  have yes : Public.Settled (Context.pool (rows N q) L v (Context.alone u)) u
      (fun w => Public.Agree (Context.common v u) w u) := by
    apply (Public.settle_iff _ _ _).mpr
    refine ⟨.inr rfl,fun _ _ => rfl,?_⟩
    rintro w (⟨⟨G,hg,gw⟩,wv⟩|e) wu
    · apply Classical.byContradiction
      intro ne
      obtain ⟨vw,J,hj,gj,miss⟩ := bar G hg w ne wv wu
      exact miss ((sel J hj).2.2 w (hn.up w G J gj gw) vw)
    · exact e
  have bad := (obs q hq u hu L hl v (Context.alone u) (Context.common v u) u).mpr yes
  have eu : v=u := bad.2 v (.inl ⟨⟨H,qh,vh⟩,fun _ _ => rfl⟩) (fun _ e => e)
  exact notS (eu.symm ▸ hu)

theorem sufficient {m : Menu D} {s : Shapes R} {S K : Rows R}
    (useK : ∃ L, K L) (ok : Condition m s S K) : AllActions m s S K := by
  intro M N hm hn obs p hp v
  have flip : ∀ q, m.offers q → Context.Responses S K (rows N q) (rows M q) :=
    fun q hq u hu L hl a C I b => (obs q hq u hu L hl a C I b).symm
  exact ⟨transfer useK ok hm hn obs hp v,transfer useK ok hn hm flip hp v⟩

/- Canonical adversarial pair: require each local head whenever the body v
   holds. Make one marked row additionally possible at a single maximal H. -/
def strict (p : Policy D) (v : Family R) (f : Family D → Family R) : Packet R D :=
  fun w F => (F=empty D → w=topRow R) ∧
    ∀ J, Maximal p J → Below F J → Below v w → Hit (f J) w

def loose (p : Policy D) (H : Family D) (v : Family R) (f : Family D → Family R) :
    Packet R D :=
  fun w F => strict p v f w F ∨ F=H ∧ w=v

theorem reject {p : Policy D} {v w : Family R} {f : Family D → Family R}
    {F : Family D} (ne : F≠empty D) (no : ¬ strict p v f w F) : Bar p v f F w := by
  have sub : Below v w := Classical.byContradiction fun n =>
    no ⟨fun e => (ne e).elim,fun _ _ _ h => (n h).elim⟩
  refine ⟨sub,?_⟩
  apply Classical.byContradiction
  intro none
  exact no ⟨fun e => (ne e).elim,fun J hj fj _ =>
    Classical.byContradiction fun n => none ⟨J,hj,fj,n⟩⟩

theorem strict_ok {s : Shapes R} {p : Policy D} {v : Family R} {f : Family D → Family R}
    (lab : Labels s p v f) : FitsShapes s (strict p v f) := by
  constructor
  · intro w F G sub h
    constructor
    · intro g
      subst G
      exact h.1 (antisymm sub (low _))
    · exact fun J hj gj => h.2 J hj (trans_below sub gj)
  · intro w
    refine ⟨fun h => h.1 rfl,?_⟩
    rintro rfl
    refine ⟨fun _ => rfl, ?_⟩
    intro J hj _ _
    obtain ⟨i,hi⟩ := s.nonempty _ (lab J hj).1
    exact ⟨i,hi,trivial⟩
  · intro F w h
    by_cases fe : F=empty D
    · have missing : ∃ i, ¬ w i := by
        apply Classical.byContradiction
        intro none
        have eq : w=topRow R := antisymm (fun _ _ => trivial)
          (fun i _ => Classical.byContradiction fun n => none ⟨i,n⟩)
        refine h ⟨fun _ => eq,?_⟩
        intro J hj _ _
        obtain ⟨i,hi⟩ := s.nonempty _ (lab J hj).1
        exact ⟨i,hi,by rw [eq];trivial⟩
      obtain ⟨i,hi⟩ := missing
      refine ⟨fun j => j=i,s.singleton i,?_,?_⟩
      · rintro ⟨j,e,hj⟩
        exact hi (e ▸ hj)
      · intro x hx _
        exact ⟨i,rfl,by rw [hx.1 fe];trivial⟩
    obtain ⟨vw,J,hj,sub,no⟩ := reject fe h
    exact ⟨f J,(lab J hj).1,no,fun x hx wx => hx.2 J hj sub (trans_below vw wx)⟩

theorem loose_ok {m : Menu D} {p : Policy D} {H : Family D} {s : Shapes R}
    {f : Family D → Family R} {v : Family R} (hp : m.offers p) (hh : Maximal p H)
    (ne : H≠empty D) (lab : Labels s p v f) : FitsShapes s (loose p H v f) := by
  have hu := strict_ok lab
  constructor
  · intro w F G sub h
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
  · intro w
    exact ⟨fun a => a.elim (hu.fresh w).mp (fun b => (ne b.1.symm).elim),
      fun a => .inl ((hu.fresh w).mpr a)⟩
  · intro F w no
    have miss : ¬strict p v f w F := fun h => no (.inl h)
    obtain ⟨L,ok,bad,hit⟩ := hu.rule F w miss
    refine ⟨L,ok,bad,?_⟩
    intro x hx sub
    rcases hx with a|⟨e,rfl⟩
    · exact hit x a sub
    · have fe : F≠empty D := fun g => ne (e.symm.trans g)
      have le := (reject fe miss).1
      exact (no (.inr ⟨e,antisymm sub le⟩)).elim

/-- If a public decision exposes the only additional possible row v, then
    the policy must be a subpolicy and the marked rules must block all rivals. -/
private theorem extract {m : Menu D} {p q : Policy D} {H : Family D}
    {f : Family D → Family R} {v u L a I z : Family R} {C S K : Rows R}
    (hp : m.offers p) (hh : Maximal p H) (ne : H≠empty D)
    (hq : m.offers q) (qh : q H) (hu : S u) (hl : K L) (sn : ¬ S v)
    (va : Public.Agree L v a) (vz : Public.Agree I v z)
    (ans : Public.Settled (Context.pool (rows (strict p v f) q) L a C) u
      (fun w => Public.Agree I w z)) : Screen m S K p H v f := by
  have uz := ((Public.settle_iff _ _ _).mp ans).2.1
  have banned : ∀ F, q F → ∀ w, w≠u → Public.Agree L w v →
      Public.Agree (Context.common v u) w u → ¬ strict p v f w F := by
    intro F hf w wn wv wu hw
    exact wn (ans.2 w (.inl ⟨⟨F,hf,hw⟩,fun i hi => (wv i hi).trans (va i hi)⟩)
      (fun i hi => (wu i ((vz i hi).trans (uz i hi).symm)).trans (uz i hi)))
  have sub : Below q p := by
    intro G hg
    by_cases g0 : G=empty D
    · exact m.lower hp hh.1 (g0.symm ▸ low H)
    · have no := banned G hg v (fun e => sn (e.symm ▸ hu)) (fun _ _ => rfl) (fun _ h => h)
      obtain ⟨_,J,hj,gj,_⟩ := reject g0 no
      exact m.lower hp hj.1 gj
  refine ⟨q,hq,qh,sub,u,hu,L,hl,?_⟩
  intro F hf w wn wv wu
  by_cases g0 : F=empty D
  · obtain ⟨vw,J,hj,_,nj⟩ := reject ne (banned H qh w wn wv wu)
    exact ⟨vw,J,hj,g0.symm ▸ low J,nj⟩
  · exact reject g0 (banned F hf w wn wv wu)

theorem necessary {m : Menu D} {s : Shapes R} {S K : Rows R}
    (full : AllActions m s S K) : Condition m s S K := by
  intro p hp H hh ne v vt sn f lab
  let M := loose p H v f
  let N := strict p v f
  apply Classical.byContradiction
  intro no
  have obs : ∀ q, m.offers q → Context.Responses S K (rows M q) (rows N q) := by
    intro q hq u hu L hl a C I z
    have inc : ∀ w, Context.pool (rows N q) L a C w →
          Context.pool (rows M q) L a C w := by
      rintro w (⟨⟨F,hf,fw⟩,wa⟩|hw)
      · exact .inl ⟨⟨F,hf,.inl fw⟩,wa⟩
      · exact .inr hw
    constructor
    · intro ans
      have h := (Public.settle_iff _ _ _).mp ans
      apply (Public.settle_iff _ _ _).mpr
      refine ⟨?_,h.2.1,fun w hw => ans.2 w (inc w hw)⟩
      rcases h.1 with ⟨⟨F,hf,(ok|⟨_,e⟩)⟩,ua⟩|other
      · exact .inl ⟨⟨F,hf,ok⟩,ua⟩
      · exact (sn (e ▸ hu)).elim
      · exact .inr other
    · intro ans
      have h := (Public.settle_iff _ _ _).mp ans
      apply (Public.settle_iff _ _ _).mpr
      refine ⟨inc u h.1,h.2.1,?_⟩
      rintro w (⟨⟨F,hf,(ok|⟨e,e'⟩)⟩,wa⟩|other) wz
      · exact ans.2 w (.inl ⟨⟨F,hf,ok⟩,wa⟩) wz
      · subst w
        exact (no (extract hp hh ne hq (e ▸ hf) hu hl sn wa wz ans)).elim
      · exact ans.2 w (.inr other) wz
  have eq := full M N (loose_ok hp hh ne lab) (strict_ok lab) obs
  have mv : rows M p v := ⟨H,hh.1,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨F,hf,nv⟩ := (eq p hp v).mp mv
  obtain ⟨J,hj,sub⟩ := m.dominates hp hf
  exact (lab J hj).2 (nv.2 J hj sub (refl_below _))

theorem version_policy_iff (m : Menu D) (s : Shapes R) (S K : Rows R)
    (useK : ∃ L, K L) :
    AllActions m s S K ↔ Condition m s S K := ⟨necessary,sufficient useK⟩

#print axioms sufficient
#print axioms reject
#print axioms strict_ok
#print axioms loose_ok
#print axioms necessary
#print axioms version_policy_iff
end TP01.VersionPolicy
