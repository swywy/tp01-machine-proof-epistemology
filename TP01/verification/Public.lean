/-
TP-01 · The cheaper task: a categorical answer or a single abstention.
Incoherence and unresolved cases both abstain. No Horn or clean-state
assumption. A target is an arbitrary row; public signs use constant rows.
Answers follow zero or more trustworthy signed literal updates.
-/
import Profiles
set_option autoImplicit false

namespace TP01.Public
open Profiles
variable {R B X Y A : Type}

def Safe (view : X → Y) (permit : X → A → Prop) : Prop :=
  ∃ answer : Y → A, ∀ x, permit x (answer (view x))

theorem safe_iff (view : X → Y) (permit : X → A → Prop) :
    Safe view permit ↔ ∀ y, ∃ a, ∀ x, view x=y → permit x a := by
  constructor
  · rintro ⟨f,h⟩ y
    exact ⟨f y,fun x e => e ▸ h x⟩
  · intro h
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
    exact ⟨f,fun x => hf (view x) x rfl⟩

theorem exact_iff [Nonempty A] (view : X → Y) (goal : X → A) :
    (∃ f : Y → A, ∀ x, f (view x)=goal x) ↔
    ∀ x z, view x=view z → goal x=goal z := by
  constructor
  · rintro ⟨f,h⟩ x z e
    exact (h x).symm.trans ((congrArg f e).trans (h z))
  · intro h
    apply (safe_iff view (fun x a => a=goal x)).mpr
    intro y
    by_cases ex : ∃ x, view x=y
    · obtain ⟨x,hx⟩ := ex
      exact ⟨goal x,fun z hz => h x z (hx.trans hz.symm)⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty A),
        fun x hx => (ex ⟨x,hx⟩).elim⟩

theorem abstain (view : X → Y) (permit : X → A → Prop)
    (wait : A) (ok : ∀ x, permit x wait) : Safe view permit :=
  ⟨fun _ => wait,ok⟩

abbrev Row (R B : Type) := R → B
abbrev Rows (R B : Type) := Family (Row R B)
def Agree (L : Family R) (x y : Row R B) := ∀ i, L i → x i=y i

def Settled (U : Rows R B) (s : Row R B) (T : Family (Row R B)) : Prop :=
  (∃ w, U w ∧ T w) ∧ ∀ w, U w → T w → w=s

def Grant (U : Rows R B) (s : Row R B) : Table Unit R :=
  fun _ L => U s ∧ ∀ w, U w → Agree L w s → w=s

def comp (L : Family R) : Family R := fun i => ¬ L i
def Rival (U : Rows R B) (s : Row R B) : Table Unit R :=
  fun _ F => ∃ w, U w ∧ w≠s ∧ ∀ i, w i≠s i → F i

theorem settle_iff (U : Rows R B) (s : Row R B) (T : Family (Row R B)) :
    Settled U s T ↔ U s ∧ T s ∧ ∀ w, U w → T w → w=s := by
  constructor
  · rintro ⟨⟨w,hw,ht⟩,un⟩
    have h := un w hw ht
    exact ⟨h ▸ hw,h ▸ ht,un⟩
  · rintro ⟨hs,ht,un⟩
    exact ⟨⟨s,hs,ht⟩,un⟩

theorem signed_iff (U : Rows R B) (s : Row R B) (L : Family R) (a : Row R B) :
    Settled U s (fun w => Agree L w a) ↔ Agree L s a ∧ Grant U s () L := by
  rw [settle_iff]
  constructor
  · rintro ⟨hs,sa,h⟩
    exact ⟨sa,hs,fun w hw ws => h w hw (fun i hi => (ws i hi).trans (sa i hi))⟩
  · rintro ⟨sa,hs,h⟩
    exact ⟨hs,sa,fun w hw wa => h w hw (fun i hi => (wa i hi).trans (sa i hi).symm)⟩

theorem grant_up (U : Rows R B) (s : Row R B) : Up (Grant U s) := by
  rintro _ L K sub ⟨hs,h⟩
  exact ⟨hs,fun w hw wk => h w hw (fun i hi => wk i (sub i hi))⟩

theorem rival_up (U : Rows R B) (s : Row R B) : Up (Rival U s) := by
  rintro _ F G sub ⟨w,hw,ne,h⟩
  exact ⟨w,hw,ne,fun i hi => sub i (h i hi)⟩

theorem grant_rival (U : Rows R B) (s : Row R B) (L : Family R) :
    Grant U s () L ↔ U s ∧ ¬ Rival U s () (comp L) := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    rintro ⟨w,hw,ne,miss⟩
    exact ne (h w hw fun i hi => Classical.byContradiction fun n => miss i n hi)
  · rintro ⟨hs,h⟩
    exact ⟨hs,fun w hw ws => Classical.byContradiction fun ne =>
      h ⟨w,hw,ne,fun i n hi => n (ws i hi)⟩⟩

theorem hits (U : Rows R B) (s : Row R B) (L : Family R) :
    Grant U s () L ↔ U s ∧ ∀ w, U w → w≠s → ∃ i, L i ∧ w i≠s i := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro w hw ne
    exact Classical.byContradiction fun no => ne
      (h w hw (fun i hi => Classical.byContradiction fun n => no ⟨i,hi,n⟩))
  · rintro ⟨hs,h⟩
    refine ⟨hs,?_⟩
    intro w hw ws
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,hi,n⟩ := h w hw ne
    exact n (ws i hi)

theorem restricted_iff (rs : List R) (all : ∀ i, i ∈ rs)
    (U V : Rows R B) (s : Row R B) (K : Family (Family R))
    (down : ∀ L H, K H → Below L H → K L) :
    (∀ L, K L → ∀ a, Settled U s (fun w => Agree L w a) ↔
                        Settled V s (fun w => Agree L w a)) ↔
    (∀ L, K L → (Front (Grant U s) () L ↔ Front (Grant V s) () L)) := by
  constructor
  · intro obs
    have eq : ∀ L, K L → (Grant U s () L ↔ Grant V s () L) := by
      intro L hl
      have e := obs L hl s
      rw [signed_iff,signed_iff] at e
      have re : Agree L s s := fun _ _ => rfl
      exact ⟨fun h => (e.mp ⟨re,h⟩).2,fun h => (e.mpr ⟨re,h⟩).2⟩
    intro L hl
    constructor
    · rintro ⟨h,k⟩
      exact ⟨(eq L hl).mp h,fun G sub a => k G sub ((eq G (down G L hl sub)).mpr a)⟩
    · rintro ⟨h,k⟩
      exact ⟨(eq L hl).mpr h,fun G sub a => k G sub ((eq G (down G L hl sub)).mp a)⟩
  · intro h L hl a
    rw [signed_iff,signed_iff,recover rs all (grant_up U s) () L,
      recover rs all (grant_up V s) () L]
    refine and_congr Iff.rfl (exists_congr fun G => ?_)
    exact ⟨fun x => ⟨x.1,(h G (down G L hl x.1)).mp x.2⟩,
      fun x => ⟨x.1,(h G (down G L hl x.1)).mpr x.2⟩⟩

private theorem double_comp (F : Family R) : comp (comp F)=F :=
  funext fun _ => propext Classical.not_not

theorem public_iff (rs : List R) (all : ∀ i, i ∈ rs)
    (U V : Rows R B) (s : Row R B) :
    (∀ L a, Settled U s (fun w => Agree L w a) ↔ Settled V s (fun w => Agree L w a)) ↔
    ((U s ↔ V s) ∧ (U s → Same (Front (Rival U s)) (Front (Rival V s)))) := by
  rw [same_front_iff rs all (rival_up U s) (rival_up V s)]
  constructor
  · intro obs
    have eq : ∀ L, Grant U s () L ↔ Grant V s () L := by
      intro L
      have e := obs L s
      rw [signed_iff,signed_iff] at e
      have re : Agree L s s := fun _ _ => rfl
      exact ⟨fun h => (e.mp ⟨re,h⟩).2,fun h => (e.mpr ⟨re,h⟩).2⟩
    have presence : U s ↔ V s :=
      ⟨fun h => ((eq (fun _ => True)).mp
         ⟨h,fun w _ hw => funext (fun i => hw i trivial)⟩).1,
       fun h => ((eq (fun _ => True)).mpr
         ⟨h,fun w _ hw => funext (fun i => hw i trivial)⟩).1⟩
    refine ⟨presence,?_⟩
    intro hu a F
    cases a
    have e := eq (comp F)
    rw [grant_rival,grant_rival,double_comp] at e
    exact ⟨fun x => Classical.byContradiction fun n =>
      (e.mpr ⟨presence.mp hu,n⟩).2 x,
      fun x => Classical.byContradiction fun n => (e.mp ⟨hu,n⟩).2 x⟩
  · rintro ⟨p,e⟩ L a
    rw [signed_iff,signed_iff,grant_rival,grant_rival]
    exact and_congr Iff.rfl
      ⟨fun x => ⟨p.mp x.1,fun n => x.2 ((e x.1 _ _).mpr n)⟩,
       fun x => ⟨p.mpr x.1,fun n => x.2 ((e (p.mpr x.1) _ _).mp n)⟩⟩

theorem predicate_iff (U V : Rows R B) (s : Row R B) :
    (∀ T, Settled U s T ↔ Settled V s T) ↔
    ((U s ↔ V s) ∧ (U s → ∀ w, U w ↔ V w)) := by
  constructor
  · intro obs
    have one : ∀ W : Rows R B, Settled W s (fun w => w=s) ↔ W s := by
      intro W
      rw [settle_iff]
      exact ⟨fun h => h.1, fun h => ⟨h,rfl,fun _ _ e => e⟩⟩
    have p := obs (fun w => w=s)
    rw [one,one] at p
    refine ⟨p,?_⟩
    intro hs w
    by_cases e : w=s
    · subst w
      exact p
    have two := obs (fun x => x=s ∨ x=w)
    rw [settle_iff,settle_iff] at two
    constructor
    · intro hw
      apply Classical.byContradiction
      intro n
      apply e
      refine (two.mpr ⟨p.mp hs,.inl rfl,?_⟩).2.2 w hw (.inr rfl)
      rintro v hv (h|rfl)
      · exact h
      · exact (n hv).elim
    · intro hw
      apply Classical.byContradiction
      intro n
      apply e
      refine (two.mp ⟨hs,.inl rfl,?_⟩).2.2 w hw (.inr rfl)
      rintro v hv (h|rfl)
      · exact h
      · exact (n hv).elim
  · rintro ⟨p,h⟩ T
    rw [settle_iff,settle_iff]
    constructor
    · rintro ⟨hs,t,u⟩
      exact ⟨p.mp hs,t,fun w hw => u w ((h hs w).mpr hw)⟩
    · rintro ⟨hs,t,u⟩
      exact ⟨p.mpr hs,t,fun w hw => u w ((h (p.mpr hs) w).mp hw)⟩

#print axioms safe_iff
#print axioms exact_iff
#print axioms abstain
#print axioms signed_iff
#print axioms grant_up
#print axioms rival_up
#print axioms grant_rival
#print axioms hits
#print axioms restricted_iff
#print axioms public_iff
#print axioms predicate_iff
end TP01.Public
