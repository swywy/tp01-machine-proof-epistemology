/- A closed predicate on Baire space reduces via delayed shadows even
when all three forms of exact observation are available. -/
import Ladder
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range TP01.Test
noncomputable section
open scoped Classical
variable {U : Set ℕ} (a : P U) (p : Plan U row) (R : ℕ → Pred Data)

def delayed (x : Data) : Domain U :=
  if h : ∃ i, ¬R i x then
    ⟨p.out (disturb (Nat.find h)),p.sub _,p.good _ a⟩
  else ⟨U,Subset.rfl,a⟩

theorem delayed_iff (v : allExponents U) (x : Data) :
    task (delayed a p R x) ↔ ∀ i, R i x := by
  unfold delayed
  split
  next h =>
    exact iff_of_false (p.fails _) fun w => (Nat.find_spec h) (w _)
  next h =>
    exact iff_of_true v (fun i => Classical.byContradiction (fun w => h ⟨i,w⟩))

theorem delayed_seen (g : ∀ i, seen (R i)) (q : Probe) :
    seen (fun x => Probe.ask (delayed a p R x).1 q) := by
  intro x
  by_cases h : ∃ i, ¬R i x
  · obtain ⟨m,u⟩ := uniform_finite g x (Nat.find h+1)
    refine ⟨m,fun y s => ?_⟩
    have z : ¬R (Nat.find h) y := mt ((u y s _ (Nat.lt_succ_self _)).mpr) (Nat.find_spec h)
    have t : ∃ i, ¬R i y := ⟨_,z⟩
    have b := Nat.find_min' t z
    have w := mt ((u y s _ (Nat.lt_succ_of_le b)).mp) (Nat.find_spec t)
    have e := Nat.le_antisymm (Nat.find_min' h w) b
    simp only [delayed,dif_pos h,dif_pos t,e]
  · obtain ⟨l,r⟩ := eventually_atTop.mp (p.probes a q)
    obtain ⟨m,u⟩ := uniform_finite g x l
    refine ⟨m,fun y s => ?_⟩
    by_cases t : ∃ i, ¬R i y
    · have b : l ≤ Nat.find t := by
        by_contra w
        have d := mt ((u y s _ (lt_of_not_ge w)).mp) (Nat.find_spec t)
        exact h ⟨_,d⟩
      simpa only [delayed,dif_neg h,dif_pos t] using r _ b
    · simp only [delayed,dif_neg h,dif_neg t]

theorem hard_one {X : Set ℕ} (aX : P X) (v : allExponents X)
    (F : ℕ → Pred Data) (g : ∀ i, seen (F i)) :
    simulation X 2 (fun x => ∀ i, F i x) := by
  let l := build v row
  exact ⟨delayed aX l F,delayed_iff aX l F v,fun q _ => delayed_seen aX l F g q⟩

def universality (X : Set ℕ) :=
  (∀ Q : Triple, (∀ i j k, seen (Q i j k)) →
    simulation X 0 (fun x => ∀ i, ∃ j, ∀ k, Q i j k x)) ∧
  (∀ R : DoubleTest, (∀ i j, seen (R i j)) →
    simulation X 1 (fun x => ∀ i, ∃ j, R i j x)) ∧
  (∀ F : ℕ → Pred Data, (∀ i, seen (F i)) →
    simulation X 2 (fun x => ∀ i, F i x))

theorem complete_levels {X : Set ℕ} (pX : P X) (v : allExponents X) :
    universality X := ⟨hard_three pX v,hard_two pX v,hard_one pX v⟩

#print axioms delayed
#print axioms delayed_iff
#print axioms delayed_seen
#print axioms hard_one
#print axioms complete_levels
end
end TP01.Inquiry
