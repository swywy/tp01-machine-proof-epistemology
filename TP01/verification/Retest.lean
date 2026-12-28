/-
When a source fails its associated reports may say anything, including the truth.
The source is fixed over one interrogation. No probability model and no assumption
of independence among entries. Alternative scenarios may lose different sources.
-/
import Std
set_option autoImplicit false
namespace TP01.Retest
variable {W I D K V : Type}
variable (allow : (D → Prop) → Prop) (uses : I → D → Prop)
variable (predict : W → I → V) (ok : W → K → Prop)

def healthy (i : I) (F : D → Prop) := ∀ d, uses i d → ¬F d

def possible (w : W) (y : I → V) :=
  ∃ F, allow F ∧ ∀ i, healthy uses i F → predict w i = y i

def service :=
  ∃ f : (I → V) → K, ∀ w y, possible allow uses predict w y → ok w (f y)

def atEach :=
  ∀ y, ∃ k, ∀ w, possible allow uses predict w y → ok w k

theorem uniform :
    service allow uses predict ok ↔ atEach allow uses predict ok := by
  constructor
  · rintro ⟨f,t⟩ y
    exact ⟨f y,fun w h => t w y h⟩
  · intro u
    exact ⟨fun y => (u y).choose,fun w y => (u y).choose_spec w⟩

def clash :=
  ∃ (x : K → W) (F : K → D → Prop),
    (∀ k, ¬ok (x k) k) ∧ (∀ k, allow (F k)) ∧
    ∀ a b i, healthy uses i (F a) → healthy uses i (F b) →
        predict (x a) i = predict (x b) i

theorem obstruction [Nonempty V] :
    ¬service allow uses predict ok ↔ clash allow uses predict ok := by
  classical
  rw [uniform]
  constructor
  · intro bad
    have ny := Classical.not_forall.mp bad
    obtain ⟨y,h⟩ := ny
    have witness : ∀ k, ∃ w, ¬ok w k ∧ possible allow uses predict w y := by
      intro k
      apply Classical.byContradiction
      intro hn
      exact h ⟨k,fun w t => Classical.byContradiction fun v => hn ⟨w,v,t⟩⟩
    let x := fun k => (witness k).choose
    have row : ∀ k, ¬ok (x k) k ∧ possible allow uses predict (x k) y :=
      fun k => (witness k).choose_spec
    let F := fun k => (row k).2.choose
    exact ⟨x,F,fun k => (row k).1,fun k => (row k).2.choose_spec.1,
      fun a b i u v => ((row a).2.choose_spec.2 i u).trans
        ((row b).2.choose_spec.2 i v).symm⟩
  · rintro ⟨x,F,t,r,p⟩ total
    have pick : ∀ i, ∃ v, ∀ a, healthy uses i (F a) → predict (x a) i = v := by
      intro i
      by_cases h : ∃ b, healthy uses i (F b)
      · obtain ⟨b,u⟩ := h
        exact ⟨predict (x b) i,fun a g => p a b i g u⟩
      exact ⟨Classical.ofNonempty,fun a g => (h ⟨a,g⟩).elim⟩
    let y := fun i => (pick i).choose
    obtain ⟨a,u⟩ := total y
    exact t a (u (x a) ⟨F a,r a,fun i => (pick i).choose_spec a⟩)

def repeats (x z : W) :=
  ∃ F G, allow F ∧ allow G ∧
    ∀ i, healthy uses i F → healthy uses i G → predict x i = predict z i

theorem common [Nonempty V] (x z : W) :
    repeats allow uses predict x z ↔
    ∃ y, possible allow uses predict x y ∧ possible allow uses predict z y := by
  classical
  constructor
  · rintro ⟨F,G,u,v,h⟩
    let y := fun i => if healthy uses i F then predict x i else predict z i
    refine ⟨y,⟨F,u,fun i g => (if_pos g).symm⟩,G,v,?_⟩
    intro i g
    by_cases b : healthy uses i F
    · exact (h i b g).symm.trans (if_pos b).symm
    exact (if_neg b).symm
  · rintro ⟨y,⟨F,u,r⟩,G,v,s⟩
    exact ⟨F,G,u,v,fun i a b => (r i a).trans (s i b).symm⟩

theorem full [Nonempty W] [Nonempty V] :
    service allow uses predict (fun w k => w=k) ↔
       ∀ x z, repeats allow uses predict x z → x=z := by
  classical
  constructor
  · rintro ⟨f,g⟩ x z t
    obtain ⟨y,u,v⟩ := (common allow uses predict x z).mp t
    exact (g x y u).trans (g z y v).symm
  · intro t
    rw [uniform]
    intro y
    by_cases u : ∃ v, possible allow uses predict v y
    · obtain ⟨v,g⟩ := u
      exact ⟨v,fun w h => t w v ((common allow uses predict w v).mpr ⟨y,h,g⟩)⟩
    exact ⟨Classical.ofNonempty,fun w h => (u ⟨w,h⟩).elim⟩

#print axioms uniform
#print axioms obstruction
#print axioms common
#print axioms full
end TP01.Retest

