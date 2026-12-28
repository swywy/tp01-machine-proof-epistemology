/- Upper bounds use only fixed finite families of observations at each
leaf. No nonuniform choice of a finite probe family is needed. -/
import Channels
set_option autoImplicit false
open Set Filter
namespace TP01.Inquiry
open Thin Cubic Range TP01.Test
noncomputable section
open scoped Classical
variable {U : Set ℕ} {b n : ℕ} {G H : Pred (Domain U)}

theorem height_neg (a : Height (test b) n G) :
    Height (test b) n (fun x => ¬G x) := by
  induction n generalizing G with
  | zero =>
    rw [Height] at a ⊢
    intro x
    obtain ⟨S,t⟩ := a x
    exact ⟨S,fun y u => not_congr (t y u)⟩
  | succ n ih =>
    rw [Height] at a ⊢
    obtain ⟨f,g,h⟩ := a
    exact ⟨fun i x => ¬f i x,fun i => ih (g i),fun x =>
     (h x).mono fun _ t => not_congr t⟩

theorem height_and (a : Height (test b) n G) (r : Height (test b) n H) :
    Height (test b) n (fun x => G x ∧ H x) := by
  induction n generalizing G H with
  | zero =>
    rw [Height] at a r ⊢
    intro x
    obtain ⟨S,t⟩ := a x
    obtain ⟨T,v⟩ := r x
    refine ⟨S ∪ T,fun y u => ?_⟩
    exact and_congr (t y (fun q h => u q (Finset.mem_union_left _ h)))
      (v y (fun q h => u q (Finset.mem_union_right _ h)))
  | succ n ih =>
    rw [Height] at a r ⊢
    obtain ⟨f,g,h⟩ := a
    obtain ⟨f',g',h'⟩ := r
    exact ⟨fun i x => f i x ∧ f' i x,fun i => ih (g i) (g' i),fun x =>
      ((h x).and (h' x)).mono fun _ t => and_congr t.1 t.2⟩

theorem height_true : Height (test (U:=U) b) n (fun _ => True) := by
  induction n with
  | zero => exact fun _ => ⟨∅,fun _ _ => Iff.rfl⟩
  | succ _ ih => exact lift_height ih

theorem height_all {f : ℕ → Pred (Domain U)} (a : ∀ i, Height (test b) n (f i)) :
    Height (test b) (n+1) (fun x => ∀ i, f i x) := by
  rw [Height]
  refine ⟨fun m x => ∀ i<m, f i x,?_,?_⟩
  · intro m
    induction m with
    | zero => simpa using (height_true (U:=U) (b:=b) (n:=n))
    | succ m ih =>
      have t : (fun x => ∀ i<m+1, f i x) = (fun x => (∀ i<m, f i x) ∧ f m x) := by
        funext x
        apply propext
        constructor
        · exact fun h => ⟨fun i t => h i (Nat.lt_succ_of_lt t),h m (Nat.lt_succ_self m)⟩
        · rintro ⟨u,v⟩ i h
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with t|rfl
          · exact u _ t
          · exact v
      dsimp only
      rw [t]
      exact height_and ih (a _)
  · intro x
    by_cases u : ∀ i, f i x
    · exact Eventually.of_forall fun _ => ⟨fun _ => u,fun _ i _ => u i⟩
    · obtain ⟨i,t⟩ := not_forall.mp u
      exact (eventually_gt_atTop i).mono fun _ v =>
        ⟨fun w => (t (w i v)).elim,fun w => (u w).elim⟩

theorem height_ex {f : ℕ → Pred (Domain U)} (a : ∀ i, Height (test b) n (f i)) :
    Height (test b) (n+1) (fun x => ∃ i, f i x) := by
  have t := height_neg (height_all (f:=fun i x => ¬ f i x) (fun i => height_neg (a i)))
  simpa only [not_forall, not_not] using t

theorem form1 : task (U:=U) = fun A => ∀ k, largeFor (d (k+1)) A.1 :=
  funext fun _ => propext reduce

theorem form2 (c : ℝ) :
    (fun A : Domain U => largeFor c A.1) = (fun A => ∃ N, tail A.1 c N) :=
  funext fun _ => propext eventually_atTop

theorem form3 (c : ℝ) (N : ℕ) :
    (fun A : Domain U => tail A.1 c N) = (fun A => ∀ k, meets A.1 c (N+k)) := by
  funext A
  apply propext
  constructor
  · exact fun h k => h _ (Nat.le_add_right N k)
  · intro g n v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le v
    exact g k

theorem three_upper : Height (test 0) 3 (task (U:=U)) := by
  rw [form1]
  refine height_all (f:=fun k A => largeFor (d (k+1)) A.1) (fun k => ?_)
  dsimp only
  rw [form2]
  refine height_ex (f:=fun N A => tail A.1 (d (k+1)) N) fun N => ?_
  dsimp only
  rw [form3]
  exact height_all (f:=fun j A => meets A.1 (d (k+1)) (N+j)) fun _ => count_test _ _

theorem two_upper : Height (test 1) 2 (task (U:=U)) := by
  rw [form1]
  refine height_all (f:=fun k A => largeFor (d (k+1)) A.1) (fun k => ?_)
  dsimp only
  rw [form2]
  exact height_ex (f:=fun N A => tail A.1 (d (k+1)) N)
    (fun N => ask_zero (.after (d (k+1)) N) le_rfl)

theorem one_upper : Height (test 2) 1 (task (U:=U)) := by
  rw [form1]
  exact height_all (f:=fun k A => largeFor (d (k+1)) A.1)
    (fun k => ask_zero (.eventually (d (k+1))) le_rfl)

#print axioms height_neg
#print axioms height_and
#print axioms height_true
#print axioms height_all
#print axioms height_ex
#print axioms form1
#print axioms form2
#print axioms form3
#print axioms three_upper
#print axioms two_upper
#print axioms one_upper
end
end TP01.Inquiry
