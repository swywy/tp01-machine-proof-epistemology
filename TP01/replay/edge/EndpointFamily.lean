/- Every divided cell can carry an arbitrary two-quantifier signal
at any prescribed p>1 while every other weak threshold stays fixed. -/
import Attainment
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {p : ℝ} {S : Set ℝ}
def target (p : ℝ) : Pred (Cell U T F n) := fun a => answer a.obj.1 p
def info (S : Set ℝ) (A : Set ℕ) :=
  (escapes A,value A,fun q : S => answer A q.1)
def aware (S : Set ℝ) : Method (Cell U T F n) := fun f =>
  ∀ A, ∃ L : Finset Probe, ∀ B : Cell U T F n, info S A.obj.1=info S B.obj.1 →
    agreesOn L A.obj.1 B.obj.1 → (f A ↔ f B)

def carries (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ) (p : ℝ) :=
  ∀ Q : DoubleTest, (∀ i j, seen (Q i j)) →
    ∃ f : Data → Cell U T F n,
      (∀ x, target p (f x) ↔ ∃ i, ∀ j, Q i j x) ∧
      (∀ m, seen (fun x => m ∈ (f x).obj.1)) ∧
      (∀ x, ¬escapes (f x).obj.1 ∧ value (f x).obj.1=p ∧
       ∀ q, q≠p → (answer (f x).obj.1 q ↔ q<p))

theorem carry (h : Cell.divided U T F n) (l : 1<p) : carries U T F n p := by
  intro Q g
  obtain ⟨A,a,e⟩ := Cell.alternative.mp h
  obtain ⟨w⟩ := build_window e l n
  let R : Triple := fun _ => Q
  let b : Data → Stream := fun x i => Inquiry.pulse R 0 i x
  let f : Data → Cell U T F n := fun x =>
    ⟨⟨w.B (b x),(w.grid.subset_out _).trans A.obj.2.1,w.good _ A.obj.2.2⟩,
      (w.same_record _ a).trans A.recorded,
      fun k t => (w.start _ (t.le.trans w.seed)).trans (A.front k t)⟩
  refine ⟨f,fun x => (w.endpoint (b x)).trans (quiet R 0 x),?_,?_⟩
  · exact w.grid.output_seen b (fun i => seen_pulse R (fun _ => g) 0 i)
  · exact fun x => ⟨(w.fixed _).1,(w.fixed _).2,fun _ r => w.other _ r⟩

theorem info_fixed {A B : Set ℕ} (h : p∉S) (a : ¬escapes A) (b : ¬escapes B)
    (v : value A=p) (w : value B=p) : info S A=info S B := by
  refine Prod.ext (propext (iff_of_false a b)) (Prod.ext (v.trans w.symm) ?_)
  funext q
  have y : q.val ≠ p := fun t => h (t ▸ q.property)
  apply propext
  change answer A q.1 ↔ answer B q.1
  rw [criterion,criterion B,v,w]
  simp only [y,a,b,false_or,false_and,or_false]

theorem insensitive (f : Data → Cell U T F n)
    (a : ∀ m, seen (fun x => m∈(f x).obj.1))
    (t : ∀ x y, info S (f x).obj.1=info S (f y).obj.1)
    {k : ℕ} (g : Height (aware S) k (target p (U:=U) (T:=T) (F:=F) (n:=n))) :
    Height seen k (target p ∘ f) := by
  have l : ∀ q : Probe, q.level ≤ 0 → seen (fun x => Probe.ask (f x).obj.1 q) := by
    intro q u
    cases q with
    | mem m => exact a m
    | after | eventually => simp [Probe.level] at u
  refine compose seen (aware S) f ?_ k (target p) g
  intro r v x
  obtain ⟨L,j⟩ := v (f x)
  obtain ⟨m,u⟩ := seen_queries (fun y => (f y).obj) 0 l x L
  exact ⟨m,fun y z => j _ (t x y) (u y z)⟩

theorem hard (a : carries U T F n p) (h : p∉S) :
    ¬Height (aware S) 1 (target p (U:=U) (T:=T) (F:=F) (n:=n)) := by
  let Q : DoubleTest := fun i j x => ¬check x x i j
  obtain ⟨f,u,g,t⟩ := a Q (fun _ _ => seen_neg (check_seen _ _))
  have eq : (fun x => ¬(target p ∘ f) x) = D2 := by
    funext x
    dsimp only [Function.comp_apply]
    rw [u x]
    simp only [Q,not_exists,not_forall,not_not,D2]
  have r : ∀ x y, info S (f x).obj.1=info S (f y).obj.1 :=
    fun x y => info_fixed h (t x).1 (t y).1 (t x).2.1 (t y).2.1
  intro v
  exact diagonal_two (eq ▸ flip_seen (insensitive f g r v))

#print axioms carry
#print axioms info_fixed
#print axioms insensitive
#print axioms hard

end
end TP01.Size.Edge
