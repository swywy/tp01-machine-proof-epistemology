/- Exact representation theorem at one integer threshold. Every
object lies in one fixed record and has the same numerical value.
Varying the uniformly primitive recursive membership family realizes
precisely a leading existential and a universal quantifier over a
primitive recursive test. -/
import FiniteOutput
import FiniteSignal
set_option autoImplicit false
open Set Filter Primrec
namespace TP01.Size.EndCode
open Thin Cubic Range Inquiry TP01.Test Edge TP01.Effective
noncomputable section
open scoped Classical

variable {X : Type} [Primcodable X] {A : Set ℕ} {m : ℕ}
def two_block (f : X → Prop) := ∃ Q : Matrix X, regular Q ∧ ∀ x, f x ↔ sigma Q x

def realized (A : Set ℕ) (m : ℕ) (f : X → Prop) :=
  ∃ B : X → Cell A (table A) A m,
    (PrimrecPred fun p : X × ℕ => p.2∈(B p.1).obj.1) ∧
    (∀ x, ¬escapes (B x).obj.1 ∧ value (B x).obj.1=2 ∧
        ∀ q : ℝ, q ≠ 2 → (Edge.target q (B x) ↔ q<2)) ∧
    (∀ x, f x ↔ Edge.target 2 (B x))

theorem compile (a : PrimrecPred fun k => k∈A) (e : escapes A)
    (u : P A) (t : critical A) {f : X → Prop} (g : two_block f) (m : ℕ) :
    realized A m f := by
  obtain ⟨Q,l,r⟩ := g
  obtain ⟨w,j⟩ := make e a m
  let B : X → Cell A (table A) A m := fun x =>
    ⟨⟨w.B (alert Q x),w.grid.subset_out _,w.good _ u⟩,w.same_record _ t,
      fun _ k => w.start _ (k.le.trans w.seed)⟩
  exact ⟨B,uniform w a e j (b:=alert Q) (alert_pr l),
    fun _ => ⟨(w.fixed _).1,(w.fixed _).2,fun _ z => w.other _ z⟩,
    fun x => (r x).trans ((w.endpoint (alert Q x)).trans (alerts_iff Q x)).symm⟩

theorem counts {B : X → Set ℕ} (h : PrimrecPred fun p : X × ℕ => p.2∈B p.1) :
    Primrec₂ (fun x => cnt (B x)) := by
  let step := fun (x : X) (p : ℕ × ℕ) => if p.1+1∈B x then p.2+1 else p.2
  have r : Primrec₂ step :=
    Primrec.ite (h.comp (fst.pair (succ.comp (fst.comp snd)))) (succ.comp (snd.comp snd))
      (snd.comp snd)
  refine (nat_rec (const 0) r).of_eq ?_
  intro x n
  induction n with
  | zero => exact (cnt_zero _).symm
  | succ n ih =>
    rw [cnt_step]
    exact congrArg (fun y => step x (n,y)) ih

theorem square (B : Set ℕ) {n : ℕ} (h : 0<n) :
    (2 ≤ rel B root n) ↔ 4*n ≤ (cnt B n)*(cnt B n) := by
  rw [rel,le_div_iff₀ (Strip.root_positive h)]
  have v : 2*root n=Real.sqrt ((4*n:ℕ):ℝ) := by
    rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
    have four : ((4:ℕ):ℝ) = (2:ℝ)^2 := by norm_num
    rw [four,Real.sqrt_sq (by norm_num)]
    rfl
  rw [v,Real.sqrt_le_left (Nat.cast_nonneg _),pow_two]
  exact_mod_cast Iff.rfl

def check2 (B : X → Set ℕ) (x : X) (i j : ℕ) :=
  4*(i+1+j) ≤ (cnt (B x) (i+1+j))*(cnt (B x) (i+1+j))

theorem check2_pr {B : X → Set ℕ} (h : PrimrecPred fun p : X × ℕ => p.2∈B p.1) :
    regular (check2 B) := by
  have k : Primrec fun p : X × ℕ × ℕ => p.2.1+1+p.2.2 :=
    nat_add.comp (succ.comp (fst.comp snd)) (snd.comp snd)
  have c := (counts (B:=B) h).comp fst k
  exact nat_le.comp (nat_mul.comp (const 4) k) (nat_mul.comp c c)

omit [Primcodable X] in
theorem standard (B : X → Set ℕ) (x : X) : answer (B x) 2 ↔ sigma (check2 B) x := by
  rw [answer,eventually_atTop]
  constructor
  · rintro ⟨i,t⟩
    exact ⟨i,fun j => (square _ (show 0 < i+1+j by omega)).mp (t _ (by omega))⟩
  · rintro ⟨i,t⟩
    refine ⟨i+1,fun n v => ?_⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
    exact (square _ (by omega)).mpr (t j)

theorem upper {f : X → Prop} (g : realized A m f) : two_block f := by
  obtain ⟨B,h,_,r⟩ := g
  let D := fun x => (B x).obj.1
  exact ⟨check2 D,check2_pr (B:=D) h,fun x => (r x).trans (standard D x)⟩

theorem exact_class (a : PrimrecPred fun k => k∈A) (e : escapes A)
    (u : P A) (t : critical A) (f : X → Prop) (m : ℕ) :
    realized A m f ↔ two_block f :=
  ⟨upper,fun g => compile a e u t g m⟩

#print axioms compile
#print axioms counts
#print axioms square
#print axioms check2_pr
#print axioms standard
#print axioms upper
#print axioms exact_class

end
end TP01.Size.EndCode
