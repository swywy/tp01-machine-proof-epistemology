/- No positive result for the joint demand has a finite certificate
consisting solely of membership queries and queries at exponents.
This is a restriction on the information offered, not on proofs. -/
import Panel12
set_option autoImplicit false
open Set Filter
namespace TP01.Range
open Thin Cubic
noncomputable section

theorem not_zero {A : Set ℕ} (u : P A) : ¬largeFor 0 A := by
  have h : cnt A 3 < 3 := by
    have no : ¬(1 ∈ A ∧ 2 ∈ A ∧ 3 ∈ A) := by
      rintro ⟨x,y,z⟩
      exact (by decide : (2:ℕ)≠3) (u.2 1 x 2 y 3 z (one_dvd _) (by decide) (by decide))
    rw [show 3=(2:ℕ)+1 by rfl,cnt_step,cnt_step A 1,cnt_step A 0,cnt_zero]
    by_cases x : 1∈A <;> by_cases y : 2∈A <;> by_cases z : 3∈A
    · exact (no ⟨x,y,z⟩).elim
    all_goals simp [x,y,z]
  have t : ∀ n≥3, cnt A n < n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h
    | succ n _ ih => rw [cnt_step]; split <;> omega
  intro p
  obtain ⟨n,x,y⟩ := (Filter.Eventually.and p (eventually_ge_atTop 3)).exists
  have z : (n:ℝ) ≤ cnt A n := by simpa only [sub_zero,Real.rpow_one] using x
  exact (t n y).not_ge (Nat.cast_le.mp z)

theorem choose_query (S : Finset ℝ) {r : ℝ} (t : 0<r) :
    ∃ q : ℝ, 0<q ∧ q≤r ∧ ∀ c ∈ S, 0<c → q<c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨r,t,le_rfl,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨q,p,l,u⟩ := ih
    by_cases v : a>0
    · refine ⟨min q (a/2),lt_min p (half_pos v),(min_le_left _ _).trans l,?_⟩
      intro c g w
      rcases Finset.mem_insert.mp g with rfl|e
      · exact (min_le_right _ _).trans_lt (half_lt_self v)
      · exact (min_le_left _ _).trans_lt (u c e w)
    · refine ⟨q,p,l,?_⟩
      intro c g w
      rcases Finset.mem_insert.mp g with rfl|e
      · exact (v w).elim
      · exact u c e w

def compatible12 (A B : Set ℕ) (n : ℕ) (S : Finset ℝ) : Prop :=
  (∀ k ≤ n, k ∈ B ↔ k ∈ A) ∧
  (∀ c ∈ S, largeFor c B ↔ largeFor c A) ∧
  (∀ c ∈ S, 0<c → liminf (rel B (weight c)) atTop = liminf (rel A (weight c)) atTop)

theorem indistinguishable {A : Set ℕ} (a : P A) (v : allExponents A)
    (n : ℕ) (S : Finset ℝ) :
    ∃ B ⊆ A, P B ∧ compatible12 A B n S ∧ ¬allExponents B := by
  obtain ⟨q,t,l,g⟩ := choose_query S (by positivity : (0:ℝ)<((n:ℝ)+1)⁻¹)
  obtain ⟨s,p,h,f⟩ := reply_ok a v t
  refine ⟨reply A q,s,p,⟨agrees _ l,?_,?_⟩,?_⟩
  · intro c m
    by_cases u : 0<c
    · exact iff_of_true (up (g c m u).le h) (v c u)
    · have b := le_of_not_gt u
      exact iff_of_false (fun x => not_zero p (up b x)) (fun x => not_zero a (up b x))
  · intro c m r
    have w := g c m r
    rw [unbounded_zero (dominates w h),unbounded_zero (dominates w (v q t))]
  · intro z
    have y := clamp_pos t
    exact (half_lt_self y).not_ge ((f _).mp (z _ (half_pos y)))

theorem no_local_certificate {A : Set ℕ} (a : P A) (v : allExponents A) :
    ¬∃ n S, ∀ B ⊆ A, P B → compatible12 A B n S → allExponents B := by
  rintro ⟨n,S,g⟩
  obtain ⟨B,s,p,h,w⟩ := indistinguishable a v n S
  exact w (g B s p h)

#print axioms not_zero
#print axioms choose_query
#print axioms indistinguishable
#print axioms no_local_certificate
end
end TP01.Range
