/-
TP-01 · Which reports carry an answer? Provenance is external input.
An explicit group deletion must also delete its downstream copies where
the intended question requires that. Minimal logical supports are not
credit, historical priority, or a full account of epistemic basing.
-/
import Profiles
set_option autoImplicit false

namespace TP01.Support
open Profiles
variable {W E D : Type} (m : Model W E D) (S : Family E) (P : Family W) (k : Nat)

def Bad (w : W) (F : Family D) := m.background w ∧ m.permitted F k ∧ ¬ P w

def Challenge (w : W) (F : Family D) : Family E :=
  fun e => S e ∧ Clean m e F ∧ ¬ m.asserts e w

def Supports : Table Unit E :=
  fun _ K => Below K S ∧ Warrant m K P k

def Loses : Table Unit E :=
  fun _ G => ¬ Warrant m (remove S G) P k

def Edges : Table Unit E :=
  fun _ A => ∃ w F, Bad m P k w F ∧ A=Challenge m S w F

def Intersects (K G : Family E) := ∃ e, K e ∧ G e
def emptyD (D : Type) : Family D := fun _ => False
def disabled (F : Family D) (G : Family E) : Family E :=
  fun e => G e ∨ ∃ d, m.needs e d ∧ F d

variable {m S P k}

theorem compiled_deletion (w : W) (F : Family D) (G : Family E) :
    Valid m (remove S G) w F ↔ Valid m (remove S (disabled m F G)) w (emptyD D) := by
  constructor
  · intro v e he _
    exact v e ⟨he.1,fun g => he.2 (.inl g)⟩
      (fun d need failed => he.2 (.inr ⟨d,need,failed⟩))
  · intro v e he hc
    have clean : ¬ disabled m F G e := fun h =>
      h.elim he.2 (fun ⟨d,need,failed⟩ => hc d need failed)
    exact v e ⟨he.1,clean⟩ (fun _ _ h => h.elim)

theorem coherence_sub {K : Family E} (hs : Coherent m S k) (sub : Below K S) :
    Coherent m K k := possible_weaken sub hs

theorem warrant_grows {K U : Family E} (hs : Coherent m U k) (sub : Below K U)
    (wk : Warrant m K P k) : Warrant m U P k :=
  ⟨hs,fun c => wk.2 (possible_weaken sub c)⟩

theorem support_iff {K : Family E} (hs : Coherent m S k) (sub : Below K S) :
    Warrant m K P k ↔ ∀ w F, Bad m P k w F → Intersects K (Challenge m S w F) := by
  constructor
  · intro wk w F h
    apply Classical.byContradiction
    intro no
    refine wk.2 ⟨w,F,⟨h.1,h.2.1,?_⟩,h.2.2⟩
    intro e he clean
    exact Classical.byContradiction fun neg => no ⟨e,he,sub e he,clean,neg⟩
  · intro cover
    refine ⟨coherence_sub hs sub,?_⟩
    rintro ⟨w,F,⟨hw,hf,hv⟩,neg⟩
    obtain ⟨e,he,_,clean,no⟩ := cover w F ⟨hw,hf,neg⟩
    exact no (hv e he clean)

theorem loss_iff (hs : Coherent m S k) (G : Family E) :
    Loses m S P k () G ↔ ∃ A, Edges m S P k () A ∧ Below A G := by
  constructor
  · intro lost
    have hc := coherence_sub hs (K:=remove S G) (fun _ h => h.1)
    have poss : Counter m (remove S G) P k :=
      Classical.byContradiction fun n => lost ⟨hc,n⟩
    obtain ⟨w,F,⟨hw,hf,hv⟩,no⟩ := poss
    refine ⟨Challenge m S w F,⟨w,F,⟨hw,hf,no⟩,rfl⟩,?_⟩
    intro e h
    exact Classical.byContradiction fun n => h.2.2 (hv e ⟨h.1,n⟩ h.2.1)
  · rintro ⟨A,⟨w,F,bad,rfl⟩,sub⟩ wr
    obtain ⟨e,h,g⟩ := (support_iff hs (K:=remove S G) (fun _ a => a.1)).mp wr w F bad
    exact h.2 (sub e g)

theorem minimal_loss (hs : Coherent m S k) :
    Same (Front (Loses m S P k)) (Front (Edges m S P k)) := by
  intro x G
  cases x
  constructor
  · rintro ⟨lost,minG⟩
    obtain ⟨A,ha,ag⟩ := (loss_iff hs G).mp lost
    have ga := minG A ag ((loss_iff hs A).mpr ⟨A,ha,refl_below A⟩)
    have eq : A=G := funext fun e => propext ⟨ag e,ga e⟩
    refine ⟨eq ▸ ha,?_⟩
    intro T tg ht
    exact minG T tg ((loss_iff hs T).mpr ⟨T,ht,refl_below T⟩)
  · rintro ⟨edge,minG⟩
    refine ⟨(loss_iff hs G).mpr ⟨G,edge,refl_below G⟩,?_⟩
    intro T tg ht
    obtain ⟨A,ha,at'⟩ := (loss_iff hs T).mp ht
    exact trans_below (minG A (trans_below at' tg) ha) at'

theorem group_iff (es : List E) (all : ∀ e, e ∈ es) (ws : Warrant m S P k)
    (G : Family E) :
    Essential m S G P k ↔
      ∀ K, Front (Supports m S P k) () K → Intersects K G := by
  constructor
  · rintro ⟨_,lost⟩ K h
    apply Classical.byContradiction
    intro miss
    have sub : Below K (remove S G) :=
      fun e he => ⟨h.1.1 e he,fun g => miss ⟨e,he,g⟩⟩
    exact lost (warrant_grows (coherence_sub ws.1 (fun _ x => x.1)) sub h.1.2)
  · intro allMeet
    refine ⟨ws,?_⟩
    intro reduced
    have ss : Supports m S P k () (remove S G) := ⟨fun _ h => h.1,reduced⟩
    obtain ⟨K,sub,h⟩ := contains_minimal es all () _ ss
    obtain ⟨e,he,g⟩ := allMeet K h
    exact (sub e he).2 g

/-- Participation in at least one minimal support is strictly weaker
    than being required by the entire packet. -/
theorem participates_iff (es : List E) (all : ∀ e, e ∈ es)
    (hs : Coherent m S k) (a : E) :
    (∃ K, Front (Supports m S P k) () K ∧ K a) ↔
    ∃ K, Below K S ∧ Essential m K (fun e => e=a) P k := by
  constructor
  · rintro ⟨K,h,ha⟩
    refine ⟨K,h.1.1,h.1.2,?_⟩
    intro wr
    let J := remove K (fun e => e=a)
    have sub : Below J K := fun _ e => e.1
    have kj := h.2 J sub ⟨trans_below sub h.1.1,wr⟩
    exact (kj a ha).2 rfl
  · rintro ⟨K,sub,hk,lost⟩
    have ss : Supports m S P k () K := ⟨sub,hk⟩
    obtain ⟨J,jk,hj⟩ := contains_minimal es all () _ ss
    refine ⟨J,hj,?_⟩
    apply Classical.byContradiction
    intro no
    have inc : Below J (remove K (fun e => e=a)) :=
      fun i hi => ⟨jk i hi,fun eq => no (eq ▸ hi)⟩
    have co := coherence_sub hs (K:=remove K (fun e => e=a)) (fun i e => sub i e.1)
    exact lost (warrant_grows co inc hj.1.2)

#print axioms compiled_deletion
#print axioms coherence_sub
#print axioms warrant_grows
#print axioms support_iff
#print axioms loss_iff
#print axioms minimal_loss
#print axioms group_iff
#print axioms participates_iff
end TP01.Support
