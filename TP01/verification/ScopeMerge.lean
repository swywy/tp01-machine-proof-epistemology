/-
TP-01. What a public record must retain when a reader can narrow the scope,
and historical versions can still be possible. The query space P includes a
candidate sign. A test combines version-specific and common conditions, so
any row passing the test must be compatible with the common conditions.
-/
import Public
set_option autoImplicit false
namespace TP01.ScopeMerge
variable {X P : Type}

structure Rules (X P : Type) where
  test : P → X → Prop
  shared : P → X → Prop
  good : P → X → Prop
  lawful : ∀ p x, test p x → shared p x

def Alive (m : Rules X P) (p : P) (U C : Family X) (x : X) : Prop :=
  U x ∧ m.test p x ∨ C x ∧ m.shared p x

def Grant (m : Rules X P) (p : P) (U C : Family X) : Prop :=
  (∃ x, Alive m p U C x) ∧ (∀ x, Alive m p U C x → m.good p x)

def AllGood (m : Rules X P) (p : P) (U : Family X) : Prop :=
  ∀ x, U x → m.test p x → m.good p x

def CanAdd (m : Rules X P) (p : P) : Prop :=
  ∃ x, m.shared p x ∧ m.good p x

def Empty (X : Type) : Family X := fun _ => False

def View (m : Rules X P) (p : P) (U V : Family X) : Prop :=
  (Grant m p U (Empty X) ↔ Grant m p V (Empty X)) ∧
  (CanAdd m p → (AllGood m p U ↔ AllGood m p V))

theorem single (m : Rules X P) (p : P) (U : Family X)
    {w : X} (hs : m.shared p w) (hg : m.good p w) :
    Grant m p U (fun y => y=w) ↔ AllGood m p U := by
  constructor
  · rintro ⟨_,ok⟩ x hx ht
    exact ok x (.inl ⟨hx,ht⟩)
  · intro h
    refine ⟨⟨w,.inr ⟨rfl,hs⟩⟩,?_⟩
    rintro x (⟨hx,ht⟩ | ⟨rfl,_⟩)
    · exact h x hx ht
    · exact hg

theorem preserve {m : Rules X P} {p : P} {U V : Family X}
    (v : View m p U V) (C : Family X) (h : Grant m p U C) : Grant m p V C := by
  have safe : ∀ x, C x → m.shared p x → m.good p x :=
    fun x cx sx => h.2 x (.inr ⟨cx,sx⟩)
  by_cases ex : ∃ w, C w ∧ m.shared p w
  · obtain ⟨w,cw,sw⟩ := ex
    have good := (v.2 ⟨w,sw,safe w cw sw⟩).mp
      (fun x u t => h.2 x (.inl ⟨u,t⟩))
    refine ⟨⟨w,.inr ⟨cw,sw⟩⟩,?_⟩
    rintro x (⟨vx,t⟩ | ⟨cx,s⟩)
    · exact good x vx t
    · exact safe x cx s
  · have alone : ∀ W, Grant m p W C ↔ Grant m p W (Empty X) := by
      intro W
      have eq : Alive m p W C = Alive m p W (Empty X) := by
        apply funext
        intro x
        apply propext
        constructor
        · rintro (e | e)
          · exact .inl e
          · exact (ex ⟨x,e⟩).elim
        · rintro (e | ⟨bad,_⟩)
          · exact .inl e
          · exact False.elim bad
      unfold Grant
      rw [eq]
    exact (alone V).mpr (v.1.mp ((alone U).mp h))

theorem view_iff (m : Rules X P) (p : P) (U V : Family X) :
    (∀ C, Grant m p U C ↔ Grant m p V C) ↔ View m p U V := by
  constructor
  · intro h
    refine ⟨h (Empty X),?_⟩
    rintro ⟨w,sw,gw⟩
    exact (single m p U sw gw).symm.trans
      ((h (fun x => x=w)).trans (single m p V sw gw))
  · intro h C
    exact ⟨preserve h C,preserve ⟨h.1.symm, fun e => (h.2 e).symm⟩ C⟩

def Exposed (m : Rules X P) (v : X) : Prop :=
  ∃ p, m.test p v ∧
    ((m.good p v ∧ ∀ x, m.test p x → x=v) ∨
     (¬m.good p v ∧ CanAdd m p ∧ ∀ x, m.test p x → x≠v → m.good p x))

theorem witness {m : Rules X P} {v : X} (h : Exposed m v) :
    ∃ p C, ∀ U V : Family X, (Grant m p U C ↔ Grant m p V C) → (U v ↔ V v) := by
  obtain ⟨p,hv,⟨gv,unique⟩ | ⟨bad,⟨w,sw,gw⟩,rest⟩⟩ := h
  · have key : ∀ W : Family X, Grant m p W (Empty X) ↔ W v := by
      intro W
      constructor
      · rintro ⟨⟨x,⟨wx,tx⟩ | ⟨e,_⟩⟩,_⟩
        · exact unique x tx ▸ wx
        · exact False.elim e
      · intro w
        refine ⟨⟨v,.inl ⟨w,hv⟩⟩,?_⟩
        rintro x (⟨_,tx⟩ | ⟨e,_⟩)
        · exact (unique x tx).symm ▸ gv
        · exact False.elim e
    exact ⟨p,Empty X,fun U V e => (key U).symm.trans (e.trans (key V))⟩
  · let C := fun x => x=w
    have key : ∀ W : Family X, Grant m p W C ↔ ¬ W v := by
      intro W
      apply (single m p W sw gw).trans
      exact ⟨fun g wv => bad (g v wv hv),
        fun n x wx tx => rest x tx (fun e => n (e ▸ wx))⟩
    refine ⟨p,C,?_⟩
    intro U V e
    have en := (key U).symm.trans (e.trans (key V))
    exact ⟨fun u => Classical.byContradiction fun n => en.mpr n u,
           fun t => Classical.byContradiction fun n => en.mp n t⟩

theorem test_pair {m : Rules X P} (v : X) (p : P) (C : Family X)
    (e : ¬ (Grant m p (fun _ => True) C ↔ Grant m p (fun x => x≠v) C)) :
    Exposed m v := by
  let U : Family X := fun _ => True
  let V : Family X := fun x => x≠v
  have less : ∀ x, Alive m p V C x → Alive m p U C x := by
    rintro x (⟨_,t⟩ | ext)
    · exact .inl ⟨trivial,t⟩
    · exact .inr ext
  have split : ∀ x, Alive m p U C x → Alive m p V C x ∨ (x=v ∧ m.test p v) := by
    rintro x (⟨_,t⟩ | ext)
    · by_cases h : x=v
      · exact .inr ⟨h,h ▸ t⟩
      · exact .inl (.inl ⟨h,t⟩)
    · exact .inl (.inr ext)
  by_cases g : Grant m p U C
  · have no : ∀ x, ¬ Alive m p V C x := by
      intro x a
      exact e ⟨fun _ => ⟨⟨x,a⟩,fun y b => g.2 y (less y b)⟩,fun _ => g⟩
    obtain ⟨x,ax⟩ := g.1
    obtain ⟨eq,hv⟩ := (split x ax).resolve_left (no x)
    refine ⟨p,hv,.inl ⟨eq ▸ g.2 x ax,?_⟩⟩
    intro y ty
    exact Classical.byContradiction fun ne => no y (.inl ⟨ne,ty⟩)
  · have k : Grant m p V C :=
      Classical.byContradiction fun n => e (iff_of_false g n)
    obtain ⟨w,aw⟩ := k.1
    have sw : m.shared p w := by
      rcases aw with ⟨_,t⟩ | ⟨_,s⟩
      · exact m.lawful p w t
      · exact s
    have fail : ¬ (m.test p v → m.good p v) := by
      intro pass
      refine g ⟨⟨w,less w aw⟩,?_⟩
      intro y ay
      rcases split y ay with a | ⟨eq,t⟩
      · exact k.2 y a
      · exact eq.symm ▸ pass t
    have tv : m.test p v := Classical.byContradiction fun n => fail fun t => (n t).elim
    exact ⟨p,tv,.inr ⟨fun a => fail fun _ => a,⟨w,sw,k.2 w aw⟩,
      fun x tx ne => k.2 x (.inl ⟨ne,tx⟩)⟩⟩

theorem merge_complete_iff (m : Rules X P) :
    (∀ U V, (∀ p C, Grant m p U C ↔ Grant m p V C) → ∀ v, U v ↔ V v) ↔
    ∀ v, Exposed m v := by
  constructor
  · intro h v
    apply Classical.byContradiction
    intro no
    have same : ∀ p C, Grant m p (fun _ => True) C ↔ Grant m p (fun x => x≠v) C :=
      fun p C => Classical.byContradiction fun e => no (test_pair v p C e)
    exact (h _ _ same v).mp trivial rfl
  · intro h U V same v
    obtain ⟨p,C,key⟩ := witness (h v)
    exact key U V (same p C)

#print axioms single
#print axioms preserve
#print axioms view_iff
#print axioms witness
#print axioms test_pair
#print axioms merge_complete_iff
end TP01.ScopeMerge
