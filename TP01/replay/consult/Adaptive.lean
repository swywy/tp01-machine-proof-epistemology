/- Worst-case adaptive budget for an arbitrary binary predicate.
All first replies may be positive, in which case the hidden failed
reviewer is exactly the index of the unique false claim. -/
import ReplyTree
set_option autoImplicit false
namespace TP01.Consult
open Finset Tree
variable {W : Type} [Fintype W] {r b : ℕ}

def active (W : Type) (r b : ℕ) :=
  ∀ v : W → Prop, ∃ t : Tree W r b, ∀ x f, initial v x f → t.keeps x f

theorem root_bound (p : active W r (b+1)) :
    Fintype.card W+1 ≤ 2^(b+1)*r := by
  classical
  obtain ⟨q,u⟩ := p (fun _ => True)
  cases q with
  | ask d m a c =>
    exact Tree.split d m a c fun x => u x x (fun _ h => ⟨fun _ => h,fun _ => trivial⟩)

theorem fewer (h : 3 ≤ Fintype.card W) (s : 0<r)
    (v : W → Prop) (no : ¬∀ i, v i) :
    ∃ t : Tree W r (b+1), ∀ x f, initial v x f → t.keeps x f := by
  classical
  obtain ⟨d,p⟩ := Classical.not_forall.mp no
  have forced : ∀ x f, initial v x f → d=x ∨ d=f := by
    intro x f w
    by_cases l : d=f
    · exact .inr l
    exact .inl (Classical.byContradiction fun m => p ((w d l).mpr m))
  by_cases g : ∃ z, z≠d ∧ ¬ v z
  · obtain ⟨z,n,y⟩ := g
    let S : Finset W := {d,z}
    have a : S.card=2 := by simp [S,n.symm]
    obtain ⟨i,_,k⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset W).card by rw [a,card_univ];omega)
    have two : S.card ≤ 2^(b+1)*r := by
      rw [pow_succ,Nat.mul_right_comm _ 2 r]
      have u : 0<2^b*r := Nat.mul_pos (Nat.pow_pos (by decide)) s
      omega
    obtain ⟨t,u⟩ := trusted i S two
    refine ⟨t,?_⟩
    intro x f m
    have zn : z=x ∨ z=f := by
      by_cases q : z=f
      · exact .inr q
      exact .inl (Classical.byContradiction fun w => y ((m z q).mpr w))
    have pair : x∈S ∧ f∈S := by
      rcases forced x f m with e|e <;> rcases zn with l|l
      · exact (n (l.trans e.symm)).elim
      · simp [S,←e,←l]
      · simp [S,←e,←l]
      exact (n (l.trans e.symm)).elim
    exact u x pair.1 f (fun e => k (e.symm ▸ pair.2))
  · obtain ⟨t,u⟩ := always d {d} (show ({d} : Finset W).card ≤ r by simp;omega) (b+1)
    refine ⟨t,?_⟩
    intro x f m
    apply u
    rw [mem_singleton]
    by_cases a : x=d
    · exact a
    have j : d=f := (forced x f m).resolve_left (Ne.symm a)
    exact (g ⟨x,a,fun b => (m x (fun e => a (e.trans j.symm))).mp b rfl⟩).elim

theorem helper (S : Finset W) (u : S.card < Fintype.card W)
    (p : S.card ≤ 2^b*r) :
    ∃ t : Tree W r b, ∀ x ∈ S, t.keeps x x := by
  classical
  obtain ⟨d,_,n⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset W).card by rw [card_univ];exact u)
  obtain ⟨t,k⟩ := trusted d S p
  exact ⟨t,fun x h => k x h x (fun e => n (e.symm ▸ h))⟩

theorem both (h : 3≤Fintype.card W) (u : Fintype.card W+1 ≤ 2^(b+1)*r) :
    ∃ t : Tree W r (b+1), ∀ x, t.keeps x x := by
  classical
  rw [pow_succ,Nat.mul_right_comm _ 2 r] at u
  let L := min (Fintype.card W-2) (2^b*r-1)
  have Ldef : L=min (Fintype.card W-2) (2^b*r-1) := rfl
  have e : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d⟩ := e
  obtain ⟨T,w,p⟩ := Finset.exists_subset_card_eq
    (show L ≤ ((univ : Finset W).erase d).card by
       rw [card_erase_of_mem (mem_univ _),card_univ];omega)
  have m : d∉T := fun a => notMem_erase d _ (w a)
  have a : (insert d T).card=L+1 := by rw [card_insert_of_notMem m,p]
  have c : (univ\T).card=Fintype.card W-L := by
    rw [card_sdiff_of_subset (subset_univ T),card_univ,p]
  obtain ⟨s,k⟩ := helper (r:=r) (b:=b) (insert d T) (by omega) (by omega)
  obtain ⟨t,j⟩ := helper (r:=r) (b:=b) (univ\T) (by omega) (by omega)
  refine ⟨ask d (fun x => decide (x∈T)) s t,?_⟩
  intro x
  rw [Tree.keeps]
  constructor
  · intro q
    apply k
    rcases q with q|q
    · exact mem_insert.mpr (.inl q.symm)
    exact mem_insert.mpr (.inr (of_decide_eq_true q))
  · intro q
    apply j
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases q with q|q
    · exact q ▸ m
    exact of_decide_eq_false q

theorem active_iff (h : 3≤Fintype.card W) (s : 0<r) :
    active W r (b+1) ↔ Fintype.card W+1 ≤ 2^(b+1)*r := by
  refine ⟨root_bound,?_⟩
  intro g v
  by_cases c : ∀ i, v i
  · obtain ⟨t,u⟩ := both h g
    refine ⟨t,?_⟩
    intro x f m
    have e : x=f := Classical.byContradiction fun n => (m x n).mp (c x) rfl
    exact e ▸ u x
  exact fewer h s v c

#print axioms root_bound
#print axioms fewer
#print axioms helper
#print axioms both
#print axioms active_iff
end TP01.Consult

