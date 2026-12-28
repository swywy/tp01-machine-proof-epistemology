/-
TP-01. Which readings are covered by a qualified public answer?
A coordinate already used as a common fact may or may not be in the question.
A separate theorem treats updates local to one possible historical version.
-/
import Public
set_option autoImplicit false
namespace TP01.Scopes
open Profiles Public
variable {R X P : Type}

abbrev Vec (R : Type) := R → Bool
abbrev Pool (R : Type) := Family (Vec R)
def One (i : R) : Family R := fun j => j=i

def Mono (A : Family R) (s : Bool) (v : Vec R) : Prop :=
  ∀ i, A i → v i=s

def Says (U : Pool R) (A L : Family R) (v : Vec R) (s : Bool) : Prop :=
  (∃ w, U w ∧ Agree L w v) ∧ ∀ w, U w → Agree L w v → Mono A s w

def Same (ask : Family (Family R)) (U V : Pool R) : Prop :=
  ∀ A, ask A → ∀ L v s, Says U A L v s ↔ Says V A L v s

theorem fixed (U : Pool R) (A : Family R) (v : Vec R) (s : Bool) :
    Says U A (fun _ => True) v s ↔ U v ∧ Mono A s v := by
  have eq : ∀ w, Agree (fun _ => True) w v → w=v :=
    fun _ h => funext fun i => h i trivial
  constructor
  · rintro ⟨⟨w,hw,ha⟩,h⟩
    obtain rfl := eq w ha
    exact ⟨hw,h w hw ha⟩
  · rintro ⟨hv,hs⟩
    exact ⟨⟨v,hv,fun _ _ => rfl⟩,fun w _ hw => (eq w hw).symm ▸ hs⟩

theorem monochrome_iff (ask : Family (Family R)) :
    (∀ U V, Same ask U V → ∀ v, U v ↔ V v) ↔
    ∀ v, ∃ A s, ask A ∧ Mono A s v := by
  constructor
  · intro h v
    apply Classical.byContradiction
    intro no
    let U : Pool R := fun w => w=v
    let V : Pool R := fun _ => False
    have sam : Same ask U V := by
      intro A ha L x s
      constructor
      · rintro ⟨⟨w,hw,hwx⟩,good⟩
        exact (no ⟨A,s,ha,(show w=v from hw) ▸ good w hw hwx⟩).elim
      · rintro ⟨⟨_,bad,_⟩,_⟩
        exact False.elim bad
    exact (h U V sam v).mp rfl
  · intro h U V sam v
    obtain ⟨A,s,ha,hm⟩ := h v
    have e := sam A ha (fun _ => True) v s
    rw [fixed,fixed] at e
    exact ⟨fun hv => (e.mp ⟨hv,hm⟩).1,fun hv => (e.mpr ⟨hv,hm⟩).1⟩

def Fresh (ask : Family (Family R)) (U V : Pool R) : Prop :=
  ∀ A, ask A → ∀ L, (∀ i, A i → ¬L i) →
    ∀ v s, Says U A L v s ↔ Says V A L v s

def Other (i : R) : Family R := fun j => j≠i

theorem edge {i : R} {v w x : Vec R} (h : v i≠w i)
    (hw : Agree (Other i) w v) (hx : Agree (Other i) x v) :
    x=v ∨ x=w := by
  by_cases he : x i=v i
  · left
    apply funext
    intro j
    by_cases eq : j=i
    · exact eq.symm ▸ he
    · exact hx j eq
  · right
    apply funext
    intro j
    by_cases eq : j=i
    · subst j
      have key : ∀ a b c : Bool, a≠b → c≠a → c=b := by decide
      exact key _ _ _ h he
    · exact (hx j eq).trans (hw j eq).symm

theorem move {U V : Pool R} {i : R} {v w : Vec R}
    (probe : ∀ s, Says U (One i) (Other i) v s ↔ Says V (One i) (Other i) v s)
    (diff : U v ∧ ¬V v) (hw : Agree (Other i) w v) : U w ∧ ¬V w := by
  have center : Agree (Other i) v v := fun _ _ => rfl
  by_cases hi : v i=w i
  · have e : w=v := by
      apply funext
      intro j
      by_cases eq : j=i
      · subst j
        exact hi.symm
      · exact hw j eq
    exact e.symm ▸ diff
  constructor
  · apply Classical.byContradiction
    intro no
    have u : Says U (One i) (Other i) v (v i) := by
      refine ⟨⟨v,diff.1,center⟩,?_⟩
      intro x hu hx j hj
      change j=i at hj
      subst j
      rcases edge hi hw hx with e | e
      · exact congrFun e i
      · exact (no (e ▸ hu)).elim
    obtain ⟨⟨x,hx,hxv⟩,good⟩ := (probe (v i)).mp u
    rcases edge hi hw hxv with e | e
    · exact diff.2 (e ▸ hx)
    · exact hi ((good x hx hxv i rfl).symm.trans (congrFun e i))
  · intro vw
    have d : Says V (One i) (Other i) v (w i) := by
      refine ⟨⟨w,vw,hw⟩,?_⟩
      intro x hv hx j hj
      change j=i at hj
      subst j
      rcases edge hi hw hx with e | e
      · exact (diff.2 (e ▸ hv)).elim
      · exact congrFun e i
    exact hi (((probe (w i)).mpr d).2 v diff.1 center i rfl)

theorem spread {ask : Family (Family R)} (single : ∀ i, ask (One i))
    {U V : Pool R} (same : Fresh ask U V) (w : Vec R)
    (rs : List R) (v : Vec R) (diff : U v ∧ ¬V v)
    (outside : ∀ i, i ∉ rs → v i=w i) : U w ∧ ¬V w := by
  classical
  induction rs generalizing v with
  | nil =>
    have eq : v=w := funext fun i => outside i (by simp)
    exact eq ▸ diff
  | cons i rs ih =>
    let x : Vec R := fun j => if j=i then w i else v j
    have near : Agree (Other i) x v :=
      fun j hj => if_neg (show j≠i from hj)
    have hx : U x ∧ ¬V x := move (same (One i) (single i) (Other i)
      (fun _ eq ne => ne eq) v) diff near
    apply ih x hx
    intro j out
    by_cases e : j=i
    · simp [x,e]
    · rw [show x j=v j from if_neg e]
      exact outside j (by simp [out,e])

theorem one_needed {A L : Family R} {k : R} {U : Pool R}
    (canFlip : ∀ x, U x → ∀ w : Vec R, w k=x k → U w)
    (other : ∃ i, A i ∧ i≠k) (fresh : ∀ i, A i → ¬L i)
    (v : Vec R) (s : Bool) : ¬ Says U A L v s := by
  classical
  rintro ⟨⟨x,hx,hxv⟩,ok⟩
  obtain ⟨i,ai,ne⟩ := other
  let w : Vec R := fun j => if j=i then !s else x j
  have hw : U w := canFlip x hx w (if_neg ne.symm)
  have hwv : Agree L w v := by
    intro j lj
    have n : j≠i := fun e => fresh i ai (e ▸ lj)
    exact (show w j=x j from if_neg n).trans (hxv j lj)
  have bad : (!s)=s := (show w i=(!s) from if_pos rfl).symm.trans (ok w hw hwv i ai)
  cases s <;> contradiction

theorem fresh_iff (rs : List R) (all : ∀ i, i ∈ rs)
    (ask : Family (Family R)) (some : ∀ A, ask A → ∃ i, A i) :
    (∀ U V : Pool R, (∃ u, U u) → (∃ v, V v) → Fresh ask U V →
      ∀ w, U w ↔ V w) ↔ ∀ i, ask (One i) := by
  constructor
  · intro h k
    apply Classical.byContradiction
    intro miss
    let U : Pool R := fun _ => True
    let V : Pool R := fun x => x k=true
    have same : Fresh ask U V := by
      intro A ha L fr v s
      have other : ∃ i, A i ∧ i≠k := by
        apply Classical.byContradiction
        intro no
        have ok : ∀ i, A i → i=k :=
          fun i ai => Classical.byContradiction fun n => no ⟨i,ai,n⟩
        obtain ⟨i,ai⟩ := some A ha
        have ak : A k := ok i ai ▸ ai
        have eq : A=One k := funext fun j => propext
          ⟨ok j,fun e => (show j=k from e).symm ▸ ak⟩
        exact miss (eq ▸ ha)
      exact iff_of_false (one_needed (fun _ _ _ _ => trivial) other fr v s)
        (one_needed (fun _ hx _ eq => eq.trans hx) other fr v s)
    have bad := h U V ⟨fun _ => true,trivial⟩ ⟨fun _ => true,rfl⟩ same
    exact Bool.false_ne_true ((bad (fun _ => false)).mp trivial)
  · intro single U V u vv same w
    obtain ⟨a,ha⟩ := u
    obtain ⟨b,hb⟩ := vv
    constructor
    · intro hw
      exact Classical.byContradiction fun n =>
        (spread single same b rs w ⟨hw,n⟩ (fun i out => (out (all i)).elim)).2 hb
    · intro hw
      have rev : Fresh ask V U :=
        fun A t L f v s => (same A t L f v s).symm
      exact Classical.byContradiction fun n =>
        (spread single rev a rs w ⟨hw,n⟩ (fun i out => (out (all i)).elim)).2 ha

#print axioms monochrome_iff
#print axioms edge
#print axioms move
#print axioms spread
#print axioms one_needed
#print axioms fresh_iff

end TP01.Scopes
