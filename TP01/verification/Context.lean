/-
TP-01 · Preserving a public answer as branches of interpretation are pooled.
A branch is a POSSIBLE VERSION, not a second independent constraint.
A local update applies to one branch only. A common update applies to all.
No assumptions about likelihood, expertise, or causal intervention.
-/
import Public
set_option autoImplicit false

namespace TP01.Context
open Profiles Public
variable {R B : Type}

def merge (U C : Rows R B) : Rows R B := fun w => U w ∨ C w
def alone (s : Row R B) : Rows R B := fun w => w=s
def noRows (R B : Type) : Rows R B := fun _ => False

theorem rival_merge (U C : Rows R B) (s : Row R B) (a : Unit) (F : Family R) :
    Rival (merge U C) s a F ↔ Rival U s a F ∨ Rival C s a F := by
  constructor
  · rintro ⟨w,(hw|hw),ne,sub⟩
    · exact .inl ⟨w,hw,ne,sub⟩
    · exact .inr ⟨w,hw,ne,sub⟩
  · rintro (⟨w,hw,ne,sub⟩|⟨w,hw,ne,sub⟩)
    · exact ⟨w,.inl hw,ne,sub⟩
    · exact ⟨w,.inr hw,ne,sub⟩

private theorem with_target (U : Rows R B) (s : Row R B) (a : Unit) (F : Family R) :
    Rival (merge U (alone s)) s a F ↔ Rival U s a F := by
  rw [rival_merge]
  exact ⟨fun h => h.elim id (fun ⟨_,e,ne,_⟩ => (ne e).elim),Or.inl⟩

/-- In contrast to public_iff, the minimal rival information is now required
    even when the branch by itself cannot support the target. -/
theorem merge_iff (rs : List R) (all : ∀ i, i ∈ rs)
    (U V : Rows R B) (s : Row R B) :
    (∀ C L a, Settled (merge U C) s (fun w => Agree L w a) ↔
              Settled (merge V C) s (fun w => Agree L w a)) ↔
    ((U s ↔ V s) ∧ Same (Front (Rival U s)) (Front (Rival V s))) := by
  rw [same_front_iff rs all (rival_up U s) (rival_up V s)]
  constructor
  · intro obs
    have p := ((public_iff rs all _ _ s).mp (obs (noRows R B))).1
    have t := ((public_iff rs all _ _ s).mp (obs (alone s))).2 (.inr rfl)
    have eq := (same_front_iff rs all (rival_up _ _) (rival_up _ _)).mp t
    refine ⟨by simpa [merge,noRows] using p,?_⟩
    exact fun a F => (with_target U s a F).symm.trans
      ((eq a F).trans (with_target V s a F))
  · rintro ⟨p,e⟩ C
    apply (public_iff rs all _ _ s).mpr
    refine ⟨or_congr p Iff.rfl,fun _ => ?_⟩
    apply (same_front_iff rs all (rival_up _ _) (rival_up _ _)).mpr
    intro a F
    rw [rival_merge,rival_merge,e a F]

def pool (U : Rows R B) (H : Family R) (a : Row R B) (C : Rows R B) : Rows R B :=
  merge (fun w => U w ∧ Agree H w a) C

/-- Candidate public rows S, admissible supports for branch-only updates K. -/
def Responses (S : Rows R B) (K : Family (Family R)) (U V : Rows R B) : Prop :=
  ∀ s, S s → ∀ H, K H → ∀ a C L z,
  Settled (pool U H a C) s (fun w => Agree L w z) ↔
  Settled (pool V H a C) s (fun w => Agree L w z)

def Complete (S : Rows R B) (K : Family (Family R)) : Prop :=
  ∀ U V, Responses S K U V → ∀ v, U v ↔ V v

def common (v s : Row R B) : Family R := fun i => v i=s i

def Pin (v s : Row R B) (H : Family R) : Prop :=
  ∀ w, Agree H w v → Agree (common v s) w s → w=s ∨ w=v

def Exposes (S : Rows R B) (K : Family (Family R)) : Prop :=
  ∀ v, ∃ s, S s ∧ ∃ H, K H ∧ Pin v s H

/-- With a complete common query the target's membership can be seen directly. -/
theorem self_probe (U : Rows R B) (s : Row R B) (H : Family R) :
    Settled (pool U H s (noRows R B)) s (fun w => Agree (fun _ => True) w s) ↔ U s := by
  rw [settle_iff]
  exact ⟨fun h => h.1.elim And.left False.elim,fun hs =>
    ⟨.inl ⟨hs,fun _ _ => rfl⟩,fun _ _ => rfl,fun _ _ hk => funext fun i => hk i trivial⟩⟩

/-- A singleton alternative suffices to expose a distinct specified row. -/
theorem competitor_probe (U : Rows R B) {v s : Row R B} {H : Family R}
    (ne : v ≠ s) (pin : Pin v s H) :
    Settled (pool U H v (alone s)) s (fun w => Agree (common v s) w s) ↔ ¬ U v := by
  rw [settle_iff]
  constructor
  · intro h hv
    exact ne (h.2.2 v (.inl ⟨hv,fun _ _ => rfl⟩) (fun _ e => e))
  · intro no
    refine ⟨.inr rfl,fun _ _ => rfl,?_⟩
    rintro w (⟨hw,localAgree⟩|e) com
    · exact (pin w localAgree com).elim id (fun e => (no (e ▸ hw)).elim)
    · exact e

theorem exposure_suffices (S : Rows R B) (K : Family (Family R))
    (ex : Exposes S K) : Complete S K := by
  intro U V obs v
  obtain ⟨s,hs,H,hh,pin⟩ := ex v
  by_cases e : v=s
  · subst v
    exact (self_probe U s H).symm.trans
      ((obs s hs H hh s _ _ _).trans (self_probe V s H))
  · have neg : ¬ U v ↔ ¬ V v := (competitor_probe U e pin).symm.trans
      ((obs s hs H hh v _ _ _).trans (competitor_probe V e pin))
    exact ⟨fun u => Classical.byContradiction fun n => neg.mpr n u,
      fun w => Classical.byContradiction fun n => neg.mp n w⟩

/-- A row which cannot be exposed can be removed from the complete relation
    without changing ANY response, even with an arbitrary context C. -/
theorem exposure_needed (S : Rows R B) (K : Family (Family R))
    (full : Complete S K) : Exposes S K := by
  intro v
  apply Classical.byContradiction
  intro no
  let U : Rows R B := fun _ => True
  let V : Rows R B := fun w => w≠v
  have obs : Responses S K U V := by
    intro s hs H hh a C L z
    have sn : s≠v := by
      intro eq
      apply no
      refine ⟨s,hs,H,hh,fun w _ hw => .inl ?_⟩
      exact funext fun i => hw i (by unfold common; rw [eq])
    have inc : ∀ w, pool V H a C w → pool U H a C w :=
      fun _ h => h.elim (fun hw => .inl ⟨trivial,hw.2⟩) Or.inr
    rw [settle_iff,settle_iff]
    constructor
    · rintro ⟨ps,sa,uniq⟩
      refine ⟨ps.elim (fun h => .inl ⟨sn,h.2⟩) Or.inr,sa,?_⟩
      exact fun w hw => uniq w (inc w hw)
    · rintro ⟨ps,sa,uniq⟩
      refine ⟨inc s ps,sa,?_⟩
      rintro w (⟨_,wa⟩|hw) wz
      · by_cases e : w=v
        · subst w
          apply False.elim
          apply no
          refine ⟨s,hs,H,hh,?_⟩
          intro x xv xs
          by_cases eq : x=v
          · exact .inr eq
          refine .inl (uniq x (.inl ⟨eq,fun i hi => (xv i hi).trans (wa i hi)⟩) ?_)
          exact fun i hi => (xs i ((wz i hi).trans (sa i hi).symm)).trans (sa i hi)
        · exact uniq w (.inl ⟨e,wa⟩) wz
      · exact uniq w (.inr hw) wz
  exact (full U V obs v).mp trivial rfl

theorem exposure_iff (S : Rows R B) (K : Family (Family R)) :
    Complete S K ↔ Exposes S K :=
  ⟨exposure_needed S K,exposure_suffices S K⟩

def Near (v s : Row R Bool) : Prop :=
  ∀ i j, v i ≠ s i → v j ≠ s j → i=j

private theorem bool_other {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x=y := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- For binary rows a test works exactly if all disagreements are local,
    OR there is at most one disagreement. -/
theorem pin_bool (v s : Row R Bool) (H : Family R) :
    Pin v s H ↔ (∀ i, v i ≠ s i → H i) ∨ Near v s := by
  classical
  constructor
  · intro pin
    by_cases ex : ∀ i, v i ≠ s i → H i
    · exact .inl ex
    right
    have miss : ∃ i, v i ≠ s i ∧ ¬ H i := by
      apply Classical.byContradiction
      intro h
      exact ex (fun i n => Classical.byContradiction fun ni => h ⟨i,n,ni⟩)
    obtain ⟨i,ine,ih⟩ := miss
    let w : Row R Bool := fun j => if j=i then s j else v j
    have hw : Agree H w v :=
      fun j hj => if_neg (show j ≠ i from fun e => ih (e ▸ hj))
    have wg : Agree (common v s) w s := by
      intro j h
      by_cases e : j=i
      · exact if_pos e
      · exact (if_neg e).trans h
    rcases pin w hw wg with ws|wv
    · have same : ∀ j, v j ≠ s j → j=i := by
        intro j n
        apply Classical.byContradiction
        intro ne
        have q : w j = v j := if_neg ne
        exact n (q.symm.trans (congrFun ws j))
      exact fun j k hj hk => (same j hj).trans (same k hk).symm
    · have q : w i = s i := if_pos rfl
      exact (ine ((congrFun wv i).symm.trans q)).elim
  · intro h w hw wg
    rcases h with all|near
    · right
      apply funext
      intro i
      by_cases e : v i=s i
      · exact (wg i e).trans e.symm
      · exact hw i (all i e)
    by_cases e : w=s
    · exact .inl e
    right
    have neq : ∃ i, w i ≠ s i := by
      apply Classical.byContradiction
      intro n
      exact e (funext fun i => Classical.byContradiction fun ne => n ⟨i,ne⟩)
    obtain ⟨i,hi⟩ := neq
    have vi : v i ≠ s i := fun x => hi (wg i x)
    apply funext
    intro j
    by_cases ej : v j=s j
    · exact (wg j ej).trans ej.symm
    · have hj := near i j vi ej
      subst j
      exact bool_other hi vi

theorem binary_criterion (S : Rows R Bool) (K : Family (Family R)) :
    Complete S K ↔ ∀ v, ∃ s, S s ∧ ∃ H, K H ∧
      ((∀ i, v i ≠ s i → H i) ∨ Near v s) := by
  rw [exposure_iff]
  unfold Exposes
  simp only [pin_bool]

#print axioms rival_merge
#print axioms merge_iff
#print axioms self_probe
#print axioms competitor_probe
#print axioms exposure_suffices
#print axioms exposure_needed
#print axioms exposure_iff
#print axioms pin_bool
#print axioms binary_criterion
end TP01.Context
