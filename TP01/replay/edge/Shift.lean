/- A bounded temporary deficit yields an admissible pointwise count:
the new count can rise only at a position of A, and by at most one. -/
import Deficit
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

namespace Grid
variable {A C : Set ℕ} {D K : ℕ} (w : Grid A C D K)
theorem step (b : Stream) (n : ℕ) :
    w.loss b (n+1) + cnt C n ≤ w.loss b n + cnt C (n+1) ∧
    w.loss b n + cnt C (n+1) ≤ w.loss b (n+1) + cnt C n + (cnt A (n+1)-cnt A n) := by
  obtain ⟨u,_,i,r⟩ := w.bounds b n
  obtain ⟨v,_,j,s⟩ := w.bounds b (n+1)
  have h : cnt C n ≤ cnt C (n+1) := prefix_mono C (Nat.le_succ n)
  have g : cnt A n - cnt C n ≤ cnt A (n+1)-cnt C (n+1) := diff_mono w.sub (Nat.le_succ n)
  have l := cnt_mono w.sub n
  have t := cnt_mono w.sub (n+1)
  constructor
  · have e := u j
    unfold pulse aux at s e
    by_cases p : b j
    · rw [if_pos p] at s e
      omega
    · rw [if_neg p] at s e
      omega
  · have e := v i
    unfold pulse aux at r e
    by_cases p : b i
    · rw [if_pos p] at r e
      omega
    · rw [if_neg p] at r e
      omega

def output (b : Stream) : Set ℕ :=
  {k | k ∈ A ∧ (if k=0 then k∈C else
    cnt C (k-1)+w.loss b k < cnt C k+w.loss b (k-1))}

theorem subset_out (b : Stream) : w.output b ⊆ A := fun _ t => t.1

theorem budget (b : Stream) (n : ℕ) : cnt (w.output b) n + w.loss b n=cnt C n := by
  induction n with
  | zero => rw [cnt_zero,cnt_zero,w.initial b (Nat.zero_le _),Nat.zero_add]
  | succ n e =>
    obtain ⟨h,g⟩ := w.step b n
    rw [cnt_step A n] at g
    have v : n+1 ∈ w.output b ↔ n+1∈A ∧
        cnt C n+w.loss b (n+1)<cnt C (n+1)+w.loss b n := by
      simp only [output,mem_setOf_eq,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [cnt_step, v]
    by_cases p : n+1∈A
    · rw [if_pos p] at g
      split
      next r => have f := r.2; omega
      next r =>
        have f := mt (fun z => And.intro p z) r
        omega
    · rw [if_neg p] at g
      rw [if_neg (fun a => p a.1)]
      omega

theorem before (b : Stream) {k : ℕ} (u : k≤K) : k∈w.output b ↔ k∈C := by
  cases k with
  | zero => simp only [output,mem_setOf_eq,if_true,and_iff_right_of_imp (fun c => w.sub c)]
  | succ k =>
    simp only [output,mem_setOf_eq,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      w.initial b u,w.initial b (show k≤K by omega),cnt_step C k]
    by_cases t : k+1∈C
    · simp [t,w.sub t]
    · simp [t]

theorem output_seen (f : Data → Stream) (h : ∀ i,seen (fun x => f x i)) (n : ℕ) :
    seen (fun x => n∈w.output (f x)) := by
  intro x
  obtain ⟨m,u⟩ := uniform_finite h x n
  refine ⟨m,fun y e => ?_⟩
  have a : w.loss (f x) n=w.loss (f y) n := w.local_loss (u y e)
  have d : w.loss (f x) (n-1)=w.loss (f y) (n-1) :=
    w.local_loss fun i t => u y e i (by omega)
  simp only [output,mem_setOf_eq,a,d]

#print axioms step
#print axioms subset_out
#print axioms budget
#print axioms before
#print axioms output_seen
end Grid

end
end TP01.Size.Edge
