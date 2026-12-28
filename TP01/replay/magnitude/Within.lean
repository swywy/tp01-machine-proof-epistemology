/- Once an escaping witness is available at a critical power table,
start the same construction after any fixed prefix. No further
property of the source U or its witnesses is needed. -/
import Cells
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def delayBits (n : ℕ) (x : ℕ → Prop) (t : ℕ) := n≤t ∧ x t

theorem rows_iff (x : ℕ → Prop) :
    (∀ k, ∀ᶠ t in atTop, x t → k<row t) ↔
      ∀ i, ∀ᶠ j in atTop, ¬x (Nat.pair i j) := by
  constructor
  · intro h i
    apply to_row
    filter_upwards [h i] with t u v w
    exact (u w).ne v.symm
  · intro h k
    have y := many (H:=fun i t => row t=i → ¬x t) (k+1) (fun i _ => from_row (h i))
    filter_upwards [y] with t u v
    exact lt_of_not_ge fun g => u _ (Nat.lt_succ_of_le g) rfl v

theorem delay_iff (n : ℕ) (x : ℕ → Prop) :
    (∀ k, ∀ᶠ t in atTop, delayBits n x t → k<row t) ↔
      ∀ k, ∀ᶠ t in atTop, x t → k<row t := by
  constructor
  · intro h k
    filter_upwards [h k,eventually_ge_atTop n] with t u v w
    exact u ⟨v,w⟩
  · exact fun h k => (h k).mono fun _ u v => u v.2

namespace Strip
variable {A : Set ℕ} (p : Strip A row)

theorem prior (n : ℕ) (x : ℕ → Prop) {k : ℕ} (u : k<n) :
    k ∈ p.out (delayBits n x) ↔ k∈A := by
  refine ⟨fun w => w.1,fun v => ⟨v,fun t z _ q => ?_⟩⟩
  exact ((lt_of_le_of_lt (p.starts.id_le t) z).trans u).not_ge q.1 |>.elim

theorem fixed (h : critical A) (x : ℕ → Prop) :
    table (p.out x)=table A := by
  have b : 1≤p.start 0 := by have := (p.ok 0).first; omega
  exact same_tail_after h (p.sub x) (fun _ v => p.initial_same x v)
    (fun _ v => (by norm_num : (1:ℝ)≤2).trans (p.minimum x v)) b

theorem dependent (n : ℕ) (Q : Triple) (x : Data) :
    finitePos (p.out (delayBits n (signal Q x))) root ↔
      ¬(∀ i, ∃ j, ∀ k, Q i j k x) := by
  rw [fixed_iff, and_iff_right (p.plenty _),p.escape_iff,delay_iff,rows_iff]
  apply not_congr
  apply forall_congr'
  intro i
  simp only [signal,row_pair,col_pair]
  exact quiet Q i x

theorem finite_at (n : ℕ) (Q : Triple) (g : ∀ i j k, seen (Q i j k)) (m : ℕ) :
    seen (fun x => m ∈ p.out (delayBits n (signal Q x))) := by
  intro x
  have t : ∀ k, seen (fun y => delayBits n (signal Q y) k) :=
    fun k => seen_both (seen_const (n≤k)) (seen_pulse Q g (row k) (col k))
  obtain ⟨u,b⟩ := uniform_finite (Q:=fun k y => delayBits n (signal Q y) k) t x m
  exact ⟨u,fun y e => p.local_bit _ (b y e)⟩
end Strip

namespace Cell
variable {U F : Set ℕ} {T : Tables} {n : ℕ}

def rich (U : Set ℕ) (T : Tables) (F : Set ℕ) (n : ℕ) :=
  ∀ Q : Triple, (∀ i j k, seen (Q i j k)) →
    ∃ f : Data → Cell U T F n,
      (∀ x, readout (f x) ↔ ¬(∀ i, ∃ j, ∀ k, Q i j k x)) ∧
      ∀ m, seen (fun x => m ∈ (f x).obj.1)

theorem reduction_at (B : Cell U T F n) (h : critical B.obj.1) (p : Strip B.obj.1 row) :
    rich U T F n := by
  intro Q g
  let f : Data → Cell U T F n := fun x =>
    ⟨⟨p.out (delayBits n (signal Q x)),(p.sub _).trans B.obj.2.1,
       p.admissible _ B.obj.2.2⟩,(p.fixed h _).trans B.recorded,
      fun k t => (p.prior n _ t).trans (B.front k t)⟩
  exact ⟨f,p.dependent n Q,p.finite_at n Q g⟩

theorem lower (r : rich U T F n) :
    ¬Height leaf 2 (readout (U:=U) (T:=T) (F:=F) (n:=n)) := by
  let Q : Triple := fun i j k x => ¬check x x (Nat.pair i j) k
  have g : ∀ i j k, seen (Q i j k) := fun _ _ _ => seen_neg (check_seen _ _)
  obtain ⟨f,h,b⟩ := r Q g
  have eq : (fun x => ¬(readout ∘ f) x) = D3 :=
    funext fun x => propext ((not_congr (h x)).trans not_not)
  intro v
  exact diagonal_three (eq ▸ flip_seen (pullback f b v))

end Cell

#print axioms rows_iff
#print axioms delay_iff
#print axioms Strip.prior
#print axioms Strip.fixed
#print axioms Strip.dependent
#print axioms Strip.finite_at
#print axioms Cell.reduction_at
#print axioms Cell.lower
end
end TP01.Size
