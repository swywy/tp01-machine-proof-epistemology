/- Even when the whole eventual profile and all sampled starting
points are free, any collection of local ∃∀ tests can be simulated
inside one record. Each extra arbitrary probe is still a local test. -/
import LocalQ
import AmpleCost
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Cubic Range Inquiry Size TP01.Test
noncomputable section
open scoped Classical
variable {U A : Set ℕ} {S : Set ℝ}

def encoded (U A : Set ℕ) (m : ℕ) (S : Set ℝ) (R : DoubleTest) :=
  ∃ f : Data → Domain U,
    (∀ x, label (f x) ↔ ∃ i, ∀ j, R i j x) ∧
    (∀ x, openAt (f x).1) ∧
    (∀ x, (f x).1 ⊆ A) ∧
    (∀ x, ∀ k≤m, k∈(f x).1 ↔ k∈A) ∧
    (∀ x y, transcript S (f x).1=transcript S (f y).1) ∧
    ∀ q : Probe, seen (fun x => Probe.ask (f x).1 q)

theorem simulation (p : P A) (a : ample A root) (s : A ⊆ U)
    (g : ¬covers S) (m : ℕ) (R : DoubleTest) (u : ∀ i j, seen (R i j)) :
    encoded U A m S R := by
  obtain ⟨y⟩ := available a m
  let r := y.arrange g
  let Q : Triple := fun _ => R
  let b := fun x i => pulse Q 0 i x
  have w : ∀ i, seen (fun x => b x i) :=
    fun i => seen_pulse Q (fun _ => u) 0 i
  let f : Data → Domain U := fun x =>
    ⟨r.out (b x),(r.sub _).trans s,r.good _ p⟩
  exact ⟨f,fun x => (r.ample_iff _).trans (quiet Q 0 x),
    fun _ => r.profile _,fun _ => r.sub _,fun _ _ e => r.front _ e,fun _ _ => r.identical _ _,
    r.probes b w⟩

theorem diagonal (p : P A) (a : ample A root) (s : A ⊆ U) (g : ¬covers S) (m : ℕ) :
    ∃ f : Data → Domain U,
    (∀ x, ¬label (f x) ↔ D2 x) ∧
    (∀ x, openAt (f x).1) ∧
    (∀ x, ∀ k≤m, k∈(f x).1 ↔ k∈A) ∧
    (∀ x y, transcript S (f x).1=transcript S (f y).1) ∧
    ∀ q : Probe, seen (fun x => Probe.ask (f x).1 q) := by
  let R : DoubleTest := fun i j x => ¬check x x i j
  obtain ⟨f,v,e,_,h,t,y⟩ := simulation p a s g m R (fun i j => seen_neg (check_seen i j))
  refine ⟨f,fun x => ?_,e,h,t,y⟩
  rw [v]
  simp only [D2,R,not_exists,not_forall,not_not]

theorem necessary (p : P A) (a : ample A root) (s : A ⊆ U) (g : ¬covers S) (b : ℕ) :
    exact_cost (more (transcript S) b) (label (U:=U)) 2 := by
  apply combine _ (gains _ upper)
  obtain ⟨f,y,_,_,e,l⟩ := diagonal p a s g 0
  have z : (fun x => ¬(label ∘ f) x)=D2 := funext fun x => propext (y x)
  intro h
  exact diagonal_two (z ▸ flip_seen (pull _ f e (fun q _ => l q) h))

theorem level (p : P A) (a : ample A root) (s : A ⊆ U) (S : Set ℝ) (b : ℕ) :
    exact_cost (more (transcript S) b) (label (U:=U)) (if covers S then 0 else 2) := by
  by_cases g : covers S
  · rw [if_pos g]
    exact fun _ => ⟨fun _ => Nat.zero_le _,fun v => higher v (sufficient g _)⟩
  · rw [if_neg g]
    exact necessary p a s g b

theorem raw_channels (p : P A) (a : ample A root) (s : A ⊆ U) (b : ℕ) :
    exact_cost (Inquiry.test b) (label (U:=U)) 2 := by
  apply combine _ upper
  have z : ¬covers (∅ : Set ℝ) := by
    rintro ⟨_,_,r,y,w⟩
    obtain ⟨_,g,_⟩ := w r y le_rfl
    exact g
  intro v
  exact (by decide : ¬(2:ℕ) ≤ 1) (((necessary p a s z b) 1).mp (gains _ v))

#print axioms simulation
#print axioms diagonal
#print axioms necessary
#print axioms level
#print axioms raw_channels
end
end TP01.Sampling
