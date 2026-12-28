/- Direct diagonal lower bounds on Baire space. Cylinders have an
explicit code. We do not import or assume a Borel non-collapse theorem. -/
import Limits
set_option autoImplicit false
open Filter Nat
namespace TP01.Test
noncomputable section

def stamp (x : Data) : ℕ → ℕ
  | 0 => 0
  | n+1 => pair (stamp x n) (x n)

theorem stamp_iff {n : ℕ} {x y : Data} : stamp x n=stamp y n ↔ same n x y := by
  induction n with
  | zero => simp [stamp,same]
  | succ n ih =>
    rw [stamp,stamp,pair_eq_pair,ih]
    exact ⟨fun ⟨t,e⟩ i h => by
       rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with b|rfl
       · exact t i b
       · exact e, fun h => ⟨h.shrink (Nat.le_succ n),h n (Nat.lt_succ_self n)⟩⟩

def cyl (k : ℕ) (x : Data) := stamp x (unpair k).1 = (unpair k).2

theorem base_point (x : Data) (n : ℕ) :
    ∃ k, cyl k x ∧ ∀ y, cyl k y → same n x y := by
  refine ⟨pair n (stamp x n),?_,?_⟩
  · simp [cyl,unpair_pair]
  · intro y h
    apply stamp_iff.mp
    simpa only [cyl,unpair_pair] using (show _ = _ from Eq.symm h)

def check (p x : Data) (i k : ℕ) := p (pair i k) = 1 ∧ cyl k x

theorem check_seen (i k : ℕ) : seen (fun x => check x x i k) := by
  intro x
  refine ⟨max (pair i k+1) (unpair k).1,fun y h => ?_⟩
  have e := h (pair i k) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have t := stamp_iff.mpr (h.shrink (le_max_right _ _))
  simp only [check,cyl,e,t]

theorem code_open (Q : ℕ → ℕ → Pred Data) (g : ∀ i j, seen (Q i j)) :
    ∃ p : Data, ∀ i x, (∃ j, Q i j x) ↔ ∃ k, check p x i k := by
  classical
  let p : Data := fun a => if ∀ y, cyl (unpair a).2 y → ∃ j, Q (unpair a).1 j y then 1 else 0
  refine ⟨p,fun i x => ?_⟩
  have rule (k : ℕ) : p (pair i k)=1 ↔ ∀ y, cyl k y → ∃ j, Q i j y := by
    simp [p,unpair_pair]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨n,t⟩ := g i j x
    obtain ⟨k,q,u⟩ := base_point x n
    exact ⟨k,(rule k).mpr (fun y c => ⟨j,(t y (u y c)).mp h⟩),q⟩
  · rintro ⟨k,w,v⟩
    exact (rule k).mp w x v

def D2 (x : Data) := ∀ i, ∃ k, check x x i k
def D3 (x : Data) := ∀ i, ∃ j, ∀ k, ¬check x x (pair i j) k

theorem diagonal_two : ¬Height seen 1 D2 := by
  rw [Height]
  rintro ⟨f,a,h⟩
  let Q := fun (i j : ℕ) (x : Data) => ¬f (i+j) x
  obtain ⟨p,t⟩ := code_open Q (fun i j => seen_neg (a (i+j)))
  have q : D2 p ↔ ¬D2 p := by
    conv => rhs; rw [eventually_true (h p)]
    unfold D2
    constructor
    · rintro b ⟨i,g⟩
      obtain ⟨j,r⟩ := (t i p).mpr (b i)
      exact r (g j)
    · intro b i
      apply (t i p).mp
      by_contra no
      exact b ⟨i,fun j => Classical.byContradiction fun u => no ⟨j,u⟩⟩
  exact iff_not_self q

theorem diagonal_three : ¬Height seen 2 D3 := by
  rw [Height]
  rintro ⟨f,a,h⟩
  have b : ∀ i, ∃ g : ℕ → Pred Data, (∀ j, seen (g j)) ∧
      ∀ x, ∀ᶠ m in atTop, g m x ↔ f i x := fun i => a i
  choose g m z using b
  let Q := fun (v k : ℕ) => g ((unpair v).1 + (unpair (unpair v).2).1)
    ((unpair (unpair v).2).2 + k)
  obtain ⟨p,t⟩ := code_open Q (fun _ _ => m _ _)
  have eq (i j : ℕ) : (∃ k, check p p (pair i j) k) ↔
      ∃ k, g (i+(unpair j).1) ((unpair j).2+k) p := by
    rw [←t]
    simp only [Q,unpair_pair]
  have encode (i : ℕ) : (∀ u, f (i+u) p) ↔ ∀ j, ∃ k, check p p (pair i j) k := by
    constructor
    · exact fun s j => (eq i j).mpr ((often_true (z _ p)).mp (s _) _)
    · intro s u
      apply (often_true (z _ p)).mpr
      intro l
      simpa only [unpair_pair] using ((eq i (pair u l)).mp (s _))
  have q : D3 p ↔ ¬D3 p := by
    conv => rhs; rw [eventually_true (h p)]
    unfold D3
    constructor
    · rintro r ⟨i,v⟩
      obtain ⟨j,w⟩ := r i
      obtain ⟨k,y⟩ := (encode i).mp v j
      exact w k y
    · intro r i
      by_contra no
      apply r
      refine ⟨i,(encode i).mpr fun j => ?_⟩
      by_contra d
      exact no ⟨j,fun k b => d ⟨k,b⟩⟩
  exact iff_not_self q

#print axioms stamp_iff
#print axioms base_point
#print axioms check_seen
#print axioms code_open
#print axioms diagonal_two
#print axioms diagonal_three
end
end TP01.Test
