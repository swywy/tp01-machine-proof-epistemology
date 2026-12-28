/-
Is there one coarsest adequate record for a policy of signed questions?
For a majority-closed table the only possible record (up to renaming)
retains the columns that can effectively be requested one at a time.
Logically complementary columns count as the same information.
-/
import LocalSigned
set_option autoImplicit false
namespace TP01.Signed

variable {I W : Type}
abbrev Policy (I : Type) := Family (Family I)
abbrev Rel (W : Type) := W → W → Prop
def Qualifies (a : Table W I) (P : Policy I) (r : Rel W) :=
  Equivalence r ∧ ∀ Q, P Q → Solves a Q r
def Coarsest (a : Table W I) (P : Policy I) (r : Rel W) :=
  Qualifies a P r ∧ ∀ t, Qualifies a P t → ∀ x y, t x y → r x y
def Tied (a : Table W I) (i j : I) :=
  ∀ x y, Sees a i x y ↔ Sees a j x y
def Demanded (a : Table W I) (P : Policy I) (i : I) :=
  ∃ Q, P Q ∧ ∀ j, Q j → Tied a i j
def Pair (a : Table W I) (P : Policy I) (x y : W) :=
  ∀ Q, P Q → ∃ i, Q i ∧ a x i = a y i
def Glue (x y v w : W) := v=w ∨ ((v=x ∨ v=y) ∧ (w=x ∨ w=y))

variable {a : Table W I} {P : Policy I} {r : Rel W} {m : Ternary W} {x y z : W}

theorem eq_equiv (a : Table W I) (L : Family I) : Equivalence (EqOn a L) :=
  ⟨fun _ _ _ => rfl,fun e j h => (e j h).symm,
    fun e f j h => (e j h).trans (f j h)⟩

theorem needs (g : Qualifies a P r) (e : r x y) : EqOn a (Demanded a P) x y := by
  rintro i ⟨Q,t,u⟩
  obtain ⟨j,v,k⟩ := g.2 Q t x
  exact (u j v x y).mpr (k y e)

theorem glue_pair (e : Pair a P x y) : Qualifies a P (Glue x y) := by
  refine ⟨⟨fun _ => .inl rfl,fun g => g.imp Eq.symm And.symm,?_⟩,?_⟩
  · intro v w z h g
    rcases h with rfl|h
    · exact g
    rcases g with rfl|g
    · exact .inr h
    · exact .inr ⟨h.1,g.2⟩
  · intro Q h v
    obtain ⟨i,qi,t⟩ := e Q h
    refine ⟨i,qi,?_⟩
    intro w f
    rcases f with rfl|⟨v',w'⟩
    · rfl
    rcases v' with rfl|rfl <;> rcases w' with rfl|rfl
    · rfl
    · exact t
    · exact t.symm
    · rfl

theorem glue_in (g : Coarsest a P r) (e : Pair a P x y) : r x y :=
  g.2 _ (glue_pair e) x y (.inr ⟨.inl rfl,.inr rfl⟩)

def diff (a : Table W I) (x y : W) (i : I) := a x i ≠ a y i
def Divides (a : Table W I) (x y z : W) :=
  (∃ i, diff a x y i ∧ a x i = a z i) ∧ (∃ i, diff a x y i ∧ a y i = a z i)

theorem split_or_pair (real : ∀ Q, P Q → ∃ i, Q i) (e : EqOn a (Demanded a P) x y) :
    Pair a P x y ∨ ∃ z, Divides a x y z := by
  by_cases g : ∃ z, Divides a x y z
  · exact .inr g
  left
  intro Q h
  apply Classical.byContradiction
  intro no
  have d : ∀ i, Q i → diff a x y i := fun i qi u => no ⟨i,qi,u⟩
  by_cases ex : ∃ i, Q i
  · obtain ⟨i,hi⟩ := ex
    apply d i hi
    refine e i ⟨Q,h,?_⟩
    intro j hj
    have alt : ∀ a b c : Bool, a≠b → a≠c → b=c := by decide
    have key : ∀ z, (a x i = a z i ↔ a x j = a z j) := by
      intro z
      constructor
      · intro k
        exact Classical.byContradiction fun l =>
          g ⟨z,⟨i,d i hi,k⟩,⟨j,d j hj,alt _ _ _ (d j hj) l⟩⟩
      · intro k
        exact Classical.byContradiction fun l =>
          g ⟨z,⟨j,d j hj,k⟩,⟨i,d i hi,alt _ _ _ (d i hi) l⟩⟩
    have two : ∀ a b c p q r : Bool, (a=b ↔ p=q) → (a=c ↔ p=r) → (b=c ↔ q=r) := by decide
    exact fun v w => two _ _ _ _ _ _ (key v) (key w)
  · exact ex (real Q h)

noncomputable def Count (p : I → Prop) (s : List I) : Nat := by
  classical
  exact (s.filter (fun j => decide (p j))).length

theorem count_le {p q : I → Prop} (sub : ∀ i, p i → q i) (s : List I) :
    Count p s ≤ Count q s := by
  classical
  induction s with
  | nil => simp [Count]
  | cons i s ih =>
    by_cases u : p i
    · simpa [Count,List.filter_cons,u,sub i u] using ih
    · by_cases v : q i
      · simp only [Count,List.filter_cons,decide_eq_false u,decide_eq_true v] at *
        simp only [Bool.false_eq_true, if_false,if_true,List.length_cons] at *
        omega
      · simpa [Count,List.filter_cons,u,v] using ih

theorem count_lt {p q : I → Prop} (sub : ∀ i, p i → q i) (s : List I)
    {k : I} (hk : k∈s) (v : q k) (u : ¬p k) : Count p s < Count q s := by
  classical
  induction s with
  | nil => exact (List.not_mem_nil hk).elim
  | cons i s ih =>
    rcases List.mem_cons.mp hk with rfl|ht
    · simpa [Count,List.filter_cons,u,v,Nat.lt_succ_iff] using count_le sub s
    have h := ih ht
    by_cases w : p i
    · simpa [Count,List.filter_cons,w,sub i w] using h
    · by_cases t : q i
      · simp only [Count,List.filter_cons,decide_eq_false w,decide_eq_true t] at *
        simp only [Bool.false_eq_true, if_false,if_true,List.length_cons] at *
        omega
      · simpa [Count,List.filter_cons,w,t] using h

theorem compelled (major : Majority a m) {s : List I} (hs : Total s)
    (g : Coarsest a P r) (e : EqOn a (Demanded a P) x y) : r x y := by
  have real : ∀ Q, P Q → ∃ i, Q i := by
    intro Q h
    obtain ⟨i,f,_⟩ := g.1.2 Q h x
    exact ⟨i,f⟩
  suffices st : ∀ n u v, Count (diff a u v) s = n →
      EqOn a (Demanded a P) u v → r u v by exact st _ _ _ rfl e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v ne eq
    rcases split_or_pair real eq with pair|⟨z,⟨i,di,ti⟩,⟨j,dj,tj⟩⟩
    · exact glue_in g pair
    let w := m u v z
    have fixed : ∀ k, a u k=a v k → a w k=a u k :=
      fun k h => (major u v z k).trans (if_pos h)
    have left : ∀ k, diff a u w k → diff a u v k :=
      fun k d eq => d (fixed k eq).symm
    have right : ∀ k, diff a w v k → diff a u v k :=
      fun k d eq => d ((fixed k eq).trans eq)
    have li : ¬diff a u w i := fun d => d (ti.trans ((major u v z i).trans (if_neg di)).symm)
    have rj : ¬diff a w v j := fun d => d (((major u v z j).trans (if_neg dj)).trans tj.symm)
    have lc := count_lt left s (hs i) di li
    have rc := count_lt right s (hs j) dj rj
    rw [ne] at lc rc
    exact g.1.1.trans (ih _ lc u w rfl (fun k l => (fixed k (eq k l)).symm))
      (ih _ rc w v rfl (fun k l => (fixed k (eq k l)).trans (eq k l)))

theorem exact_classes (major : Majority a m) {s : List I} (hs : Total s)
    (g : Coarsest a P r) (x y : W) :
    r x y ↔ EqOn a (Demanded a P) x y :=
  ⟨needs g.1,compelled major hs g⟩

theorem coarsest_iff [Nonempty W] (major : Majority a m) {s : List I} (hs : Total s) :
    (∃ r, Coarsest a P r) ↔
      ∀ Q, P Q → Constant a Q ∨ ∃ i, Demanded a P i ∧ Solves a Q (Sees a i) := by
  constructor
  · rintro ⟨r,g⟩ Q h
    apply (one_coordinate (J:=Demanded a P) (med_of_majority major) hs).mp
    intro x
    obtain ⟨i,q,t⟩ := g.1.2 Q h x
    exact ⟨i,q,fun y e => t y (compelled major hs g e)⟩
  · intro h
    refine ⟨EqOn a (Demanded a P),⟨eq_equiv _ _,?_⟩,fun _ u _ _ e => needs u e⟩
    exact fun Q t => (one_coordinate (med_of_majority major) hs).mpr (h Q t)

#print axioms eq_equiv
#print axioms needs
#print axioms glue_pair
#print axioms glue_in
#print axioms split_or_pair
#print axioms count_le
#print axioms count_lt
#print axioms compelled
#print axioms exact_classes
#print axioms coarsest_iff
end TP01.Signed
