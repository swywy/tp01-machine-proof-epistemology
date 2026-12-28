/- Fix an exact eventual exponent profile and a finite prefix; the
ambient set is arbitrary. Give all sampled tails for free, and allow
arbitrary further individual probes. -/
import HardQ
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section

structure Sheet (U F : Set ℕ) (m : ℕ) (L : ℝ → Prop) where
  obj : Domain U
  profile : ∀ c, largeFor c obj.1 ↔ L c
  front : ∀ k<m, k∈obj.1 ↔ k∈F

namespace Sheet
variable {U F : Set ℕ} {L : ℝ → Prop} {m : ℕ} {S : Set ℝ}

def verdict : Pred (Sheet U F m L) := fun x => second x.obj
def ordinary : Pred (Sheet U F m L) := fun x => label x.obj

def inspect (S : Set ℝ) (b : ℕ) : Method (Sheet U F m L) := fun f =>
  ∀ A, ∃ J : Finset Probe, ∀ B : Sheet U F m L, transcript S A.obj.1=transcript S B.obj.1 →
    (∀ q∈J, q.level≤b → (Probe.ask A.obj.1 q ↔ Probe.ask B.obj.1 q)) → (f A ↔ f B)

def split (U F : Set ℕ) (m : ℕ) (L : ℝ → Prop) :=
  ∃ A B : Sheet U F m L, verdict A ∧ ¬verdict B

theorem inherited {H : Pred (Domain U)} {k b : ℕ}
    (h : Height (more (transcript S) b) k H) :
    Height (inspect S b) k (H ∘ (obj (F:=F) (m:=m) (L:=L))) := by
  refine compose (inspect S b) (more (transcript S) b) obj ?_ k H h
  intro f w A
  obtain ⟨J,g⟩ := w A.obj
  exact ⟨J,fun B => g B.obj⟩

theorem fixed_cost (h : ¬split U F m L) (S : Set ℝ) (b : ℕ) :
    exact_cost (inspect S b) (verdict (U:=U) (F:=F) (m:=m) (L:=L)) 0 := by
  have g : Height (inspect S b) 0 (verdict (U:=U) (F:=F) (m:=m) (L:=L)) := by
    rw [Height]
    refine fun A => ⟨∅,fun B _ _ => ⟨?_,?_⟩⟩
    · exact fun w => Classical.byContradiction fun z => h ⟨A,B,w,z⟩
    · exact fun w => Classical.byContradiction fun z => h ⟨B,A,w,z⟩
  exact fun _ => ⟨fun _ => Nat.zero_le _,fun v => higher v g⟩

theorem no_half (e : ¬L (1/2)) :
    verdict (U:=U) (F:=F) (m:=m) (L:=L) = ordinary := by
  funext A
  have h : ¬escapes A.obj.1 := by
    intro t
    exact e ((A.profile _).mp (lower_test.mpr (by
      rw [←root_eq]
      exact t.eventually_ge_atTop _)))
  exact propext (show finitePos A.obj.1 root ↔ ample A.obj.1 root by
    rw [fixed_iff]
    exact ⟨And.left,fun v => ⟨v,h⟩⟩)

theorem passes_half (e : L (1/2)) (A : Sheet U F m L) : ordinary A := by
  have t := lower_test.mp ((A.profile _).mpr e)
  rw [←root_eq] at t
  exact ⟨1,one_pos,t⟩

theorem open_profile (e : ¬L (1/2)) (A : Sheet U F m L) (v : ordinary A) :
    ∀ c, L c ↔ 1/2<c := by
  have h : ample A.obj.1 (weight (1/2)) := by rw [←root_eq]; exact v
  exact fun c => ⟨fun t => lt_of_not_ge fun w => e
    ((A.profile _).mp (up w ((A.profile _).mpr t))),fun u => (A.profile c).mp (above u h)⟩

theorem closed_profile (e : L (1/2)) (A : Sheet U F m L) (v : verdict A) :
    ∀ c, L c ↔ 1/2≤c := by
  have h : finitePos A.obj.1 (weight (1/2)) := by rw [←root_eq]; exact v
  exact fun c => ⟨fun t => le_of_not_gt fun w => below w h ((A.profile _).mpr t),
    fun u => (A.profile c).mp (up u ((A.profile _).mpr e))⟩

#print axioms inherited
#print axioms fixed_cost
#print axioms no_half
#print axioms passes_half
#print axioms open_profile
#print axioms closed_profile
end Sheet
end
end TP01.Sampling
