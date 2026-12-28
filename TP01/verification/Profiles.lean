/-
TP-01 · What a review has to retain to answer later questions.
Lean 4.27.0 and Warrant.lean. Faults below invalidate reports by removing
constraints. No probabilistic independence or causal model is assumed.
-/
import Warrant
set_option autoImplicit false

namespace TP01.Profiles
variable {D V R W E : Type}

def Below (F G : Family D) : Prop := ∀ d, F d → G d

theorem refl_below (F : Family D) : Below F F := fun _ h => h

theorem trans_below {F G H : Family D} (h : Below F G) (j : Below G H) :
    Below F H := fun d x => j d (h d x)

abbrev Table (V D : Type) := V → Family D → Prop

def Up (M : Table V D) : Prop :=
  ∀ v F G, Below F G → M v F → M v G

def TableOf (m : Model W E D) (S : Family E) (q : W → V) : Table V D :=
  fun v F => ∃ w, m.background w ∧ Valid m S w F ∧ q w = v

theorem table_up (m : Model W E D) (S : Family E) (q : W → V) :
    Up (TableOf m S q) := by
  rintro v F G sub ⟨w, hw, hv, hq⟩
  refine ⟨w,hw,?_,hq⟩
  intro e he hg
  exact hv e he fun d hd hfd => hg d hd (sub d hfd)

/-- Members are minimal remaining failure sets. Empty collection = impossible.
    Collection containing the empty set = already possible without failure. -/
def Front (M : Table V D) : Table V D :=
  fun v F => M v F ∧ ∀ G, Below G F → M v G → Below F G

open Classical in
noncomputable def weight (F : Family D) : List D → Nat
  | [] => 0
  | d :: ds => (if F d then 1 else 0) + weight F ds

private theorem weight_le {F G : Family D} (h : Below F G) (ds : List D) :
    weight F ds ≤ weight G ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons a ds ih =>
    by_cases ha : F a
    · rw [weight, weight, if_pos ha, if_pos (h a ha)]
      omega
    · rw [weight, weight, if_neg ha]
      split <;> omega

private theorem weight_lt {F G : Family D} (h : Below F G) (ds : List D)
    {a : D} (ha : a ∈ ds) (hga : G a) (hfa : ¬ F a) :
    weight F ds < weight G ds := by
  induction ds with
  | nil => cases ha
  | cons b ds ih =>
    rcases List.mem_cons.mp ha with he|hin
    · subst b
      rw [weight,weight,if_pos hga,if_neg hfa]
      have hh := weight_le h ds
      omega
    · have hi := ih hin
      by_cases hb : F b
      · rw [weight,weight,if_pos hb,if_pos (h b hb)]
        omega
      · rw [weight,weight,if_neg hb]
        split <;> omega

/-- The list may repeat an element. It must cover all domain labels. -/
theorem contains_minimal (ds : List D) (all : ∀ d, d ∈ ds)
    {M : Table V D} (v : V) (F : Family D) (hf : M v F) :
    ∃ G, Below G F ∧ Front M v G := by
  suffices step : ∀ n : Nat, ∀ H, weight H ds = n → M v H →
      ∃ G, Below G H ∧ Front M v G by
    exact step (weight F ds) F rfl hf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H heq hh
    by_cases h : ∃ K, Below K H ∧ M v K ∧ ¬ Below H K
    · obtain ⟨K,hk,hv,hn⟩ := h
      have he : ∃ d, H d ∧ ¬ K d := by
        exact Classical.byContradiction fun hne => hn fun d hd =>
          Classical.byContradiction fun nK => hne ⟨d,hd,nK⟩
      obtain ⟨d,hd,nk⟩ := he
      have hl := weight_lt hk ds (all d) hd nk
      rw [heq] at hl
      obtain ⟨G,sub,hmin⟩ := ih _ hl K rfl hv
      exact ⟨G,trans_below sub hk,hmin⟩
    · exact ⟨H,refl_below H,hh,fun K hsub hK =>
        Classical.byContradiction fun hn => h ⟨K,hsub,hK,hn⟩⟩

theorem recover (ds : List D) (all : ∀ d, d ∈ ds)
    {M : Table V D} (hu : Up M) (v : V) (F : Family D) :
    M v F ↔ ∃ G, Below G F ∧ Front M v G := by
  constructor
  · exact contains_minimal ds all v F
  · rintro ⟨G,hg,hmin⟩
    exact hu v G F hg hmin.1

def Same (M N : Table V D) : Prop := ∀ v F, M v F ↔ N v F

theorem same_front_iff (ds : List D) (all : ∀ d, d ∈ ds)
    {M N : Table V D} (hm : Up M) (hn : Up N) :
    Same (Front M) (Front N) ↔ Same M N := by
  constructor
  · intro h v F
    rw [recover ds all hm v F, recover ds all hn v F]
    exact exists_congr fun G => and_congr Iff.rfl (h v G)
  · intro h v F
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(h v F).mp x,fun G hs y => hx G hs ((h v G).mpr y)⟩
    · rintro ⟨x,hx⟩
      exact ⟨(h v F).mpr x,fun G hs y => hx G hs ((h v G).mp y)⟩

/-- A policy lists allowed failure sets. A trusted test T uses only the
    visible answer vector. The outcome distinguishes an empty set of
    possible answers from other outcomes. -/
def Can (M : Table V D) (policy : Family (Family D)) (T : Family V) : Prop :=
  ∃ F v, policy F ∧ M v F ∧ T v

def Down (H : Family D) : Family (Family D) := fun F => Below F H

theorem point_probe {M : Table V D} (hu : Up M) (v : V) (H : Family D) :
    Can M (Down H) (fun x => x = v) ↔ M v H := by
  constructor
  · rintro ⟨F,x,hf,hm,rfl⟩
    exact hu x F H hf hm
  · intro hv
    exact ⟨H,v,refl_below H,hv,rfl⟩

theorem can_same {M N : Table V D} (h : Same M N)
    (policy : Family (Family D)) (T : Family V) :
    Can M policy T ↔ Can N policy T := by
  constructor
  · rintro ⟨F,v,hf,hm,ht⟩
    exact ⟨F,v,hf,(h v F).mp hm,ht⟩
  · rintro ⟨F,v,hf,hn,ht⟩
    exact ⟨F,v,hf,(h v F).mpr hn,ht⟩

/-- Joint minima are exactly the information needed for every policy
    and every extra trusted restriction on vectors. -/
theorem joint_sufficient_necessary (ds : List D) (all : ∀ d, d ∈ ds)
    {M N : Table V D} (hm : Up M) (hn : Up N) :
    Same (Front M) (Front N) ↔
    ∀ policy T, Can M policy T ↔ Can N policy T := by
  rw [same_front_iff ds all hm hn]
  constructor
  · exact can_same
  · intro h v F
    exact (point_probe hm v F).symm.trans
      ((h (Down F) (fun x => x=v)).trans (point_probe hn v F))

def project (M : Table (R → Bool) D) (r : R) : Table Bool D :=
  fun b F => ∃ v, M v F ∧ v r = b

theorem up_project {M : Table (R → Bool) D} (hu : Up M) (r : R) :
    Up (project M r) := by
  rintro b F G sub ⟨v,hv,he⟩
  exact ⟨v,hu v F G sub hv,he⟩

/-- With no additional restriction on vectors, marginal minima suffice
    exactly for the possibility of each answer to each reading. -/
theorem marginal_sufficient_necessary (ds : List D) (all : ∀ d, d ∈ ds)
    {M N : Table (R → Bool) D} (hm : Up M) (hn : Up N) :
    (∀ r, Same (Front (project M r)) (Front (project N r))) ↔
    ∀ policy r b, Can M policy (fun v => v r = b) ↔
      Can N policy (fun v => v r = b) := by
  have bridge : ∀ (X : Table (R → Bool) D) p r b,
      Can X p (fun v => v r = b) ↔ Can (project X r) p (fun a => a=b) := by
    intro X p r b
    constructor
    · rintro ⟨F,v,hf,hv,he⟩
      exact ⟨F,b,hf,⟨v,hv,he⟩,rfl⟩
    · rintro ⟨F,a,hf,⟨v,hv,he⟩,rfl⟩
      exact ⟨F,v,hf,hv,he⟩
  constructor
  · intro h p r b
    rw [bridge M p r b, bridge N p r b]
    exact (joint_sufficient_necessary ds all (up_project hm r)
      (up_project hn r)).mp (h r) p _
  · intro h r
    apply (same_front_iff ds all (up_project hm r) (up_project hn r)).mpr
    intro b F
    rw [← point_probe (up_project hm r) b F, ← point_probe (up_project hn r) b F,
        ← bridge M (Down F) r b, ← bridge N (Down F) r b]
    exact h (Down F) r b

/-- Any upward table can be represented by a system of reports.
    For each (v,H) that is infeasible, assert “not v” with dependency
    set complement H. An empty dependency set denotes a fixed restriction. -/
def realization (_M : Table V D) : Model V (V × Family D) D where
  background := fun _ => True
  permitted := fun _ _ => True
  grows := fun _ _ => trivial
  needs := fun a d => ¬ a.2 d
  asserts := fun a w => w ≠ a.1

def reports (M : Table V D) : Family (V × Family D) :=
  fun a => ¬ M a.1 a.2

theorem realizable {M : Table V D} (hu : Up M) :
    Same (TableOf (realization M) (reports M) id) M := by
  intro v F
  constructor
  · rintro ⟨w,_,hv,rfl⟩
    apply Classical.byContradiction
    intro h
    have hc : Clean (realization M) (w,F) F := fun _ hn hf => hn hf
    exact hv (w,F) h hc rfl
  · intro h
    refine ⟨v,trivial,?_,rfl⟩
    rintro ⟨u,H⟩ hn hc he
    change v = u at he
    subst u
    have inc : Below F H := by
      intro d hd
      exact Classical.byContradiction fun nH => hc d nH hd
    exact hn (hu v F H inc h)

#print axioms table_up
#print axioms contains_minimal
#print axioms recover
#print axioms same_front_iff
#print axioms point_probe
#print axioms joint_sufficient_necessary
#print axioms marginal_sufficient_necessary
#print axioms realizable
end TP01.Profiles
