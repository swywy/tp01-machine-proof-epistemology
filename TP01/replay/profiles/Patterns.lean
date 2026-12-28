/- TP01. Classification for exact bases. The final existence premise
   is instantiated by the original APN file under the pinned FC imports. -/
import Roles
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Witness
open Common Exact

abbrev allColor (c : Bool) := hue (fun _ => True) c

theorem high (c : Bool) : natural_pos (allColor c + allColor c) := by
  refine ⟨1,one_pos,(full_iff _).mp ?_⟩
  intro K
  refine ⟨8+K*8,fun n hn => ?_⟩
  have s := complete_step (Y:=allColor c + allColor c) (show 8 ≤ n by omega)
      (fun m h _ => early c m h)
  have small : miss (allColor c + allColor c) 8 ≤ 8 := Nat.sub_le _ _
  exact (Nat.mul_le_mul_left K (s.trans small)).trans (by omega)

theorem syndetic (c : Bool) : bounded_gaps (allColor c + allColor c) :=
  ⟨8,fun n => ⟨n+8, early c (n+8) (by omega),by omega,le_rfl⟩⟩

theorem role0 : profile Set.univ False False False := by
  obtain ⟨e,d⟩ := hue_split (fun _ => True)
  have a : (Set.univ : Set ℕ) + Set.univ = Set.univ :=
    exact_double (X:=fun _ => True) fun n => ⟨0,n,trivial,trivial,Nat.zero_add n⟩
  have n : ¬N Set.univ := fun h => h _ _ e d ⟨high true,high false⟩
  have g : ¬G Set.univ := fun h => h _ _ e d ⟨syndetic true,syndetic false⟩
  exact ⟨a,iff_false_intro n,iff_false_intro (fun l => n (must l).1),iff_false_intro g⟩

def residueCover (A : Set ℕ) : Prop :=
    (∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, x+y=4*n ∧ x%4=0 ∧ y%4=0) ∧
    (∀ n : ℕ, ∃ x ∈ A, ∃ y ∈ A, x+y=4*n+3 ∧ x%4≠0 ∧ y%4≠0)

theorem free_gap {A : Set ℕ} (u : residueCover A) : ¬G A := by
  let T := {n ∈ A | n%4=0}
  let O := {n ∈ A | n%4≠0}
  have e : A=T ∪ O := by
    ext n
    change n∈A ↔ (n∈A ∧ n%4=0) ∨ (n∈A ∧ n%4≠0)
    by_cases h : n%4=0 <;> simp [h]
  have d : Disjoint T O := Set.disjoint_left.mpr fun _ x y => y.2 x.2
  intro g
  apply g T O e d
  constructor
  · refine ⟨3, fun n => ?_⟩
    obtain ⟨x,h,y,k,a,b,c⟩ := u.1 ((n+3)/4)
    exact ⟨x+y,Set.add_mem_add ⟨h,b⟩ ⟨k,c⟩,by omega,by omega⟩
  · refine ⟨3, fun n => ?_⟩
    obtain ⟨x,h,y,k,a,b,c⟩ := u.2 (n/4)
    exact ⟨x+y,Set.add_mem_add ⟨h,b⟩ ⟨k,c⟩,by omega,by omega⟩

theorem roleN {A : Set ℕ} (a : A+A=Set.univ) (n : N A) (r : residueCover A) :
    profile A True False False := by
  have h := free_gap r
  exact ⟨a,iff_true_intro n,iff_false_intro (fun l => h (must l).2),iff_false_intro h⟩

theorem classify {A : Set ℕ} (s : profile A True False False) (n l g : Prop) :
    (∃ Y, profile Y n l g) ↔ (l → n ∧ g) := by
  constructor
  · rintro ⟨Y,_,y,z,w⟩ e
    have h := must (z.mpr e)
    exact ⟨y.mp h.1,w.mp h.2⟩
  · intro e
    by_cases a : l
    · obtain ⟨b,c⟩ := e a
      rw [propext (iff_true_intro a),propext (iff_true_intro b),propext (iff_true_intro c)]
      exact ⟨_,roleX⟩
    rw [propext (iff_false_intro a)]
    by_cases b : n
    · rw [propext (iff_true_intro b)]
      by_cases c : g
      · rw [propext (iff_true_intro c)];exact ⟨_,roleB⟩
      · rw [propext (iff_false_intro c)];exact ⟨_,s⟩
    rw [propext (iff_false_intro b)]
    by_cases c : g
    · rw [propext (iff_true_intro c)];exact ⟨_,roleZ⟩
    · rw [propext (iff_false_intro c)];exact ⟨_,role0⟩

#print axioms high
#print axioms syndetic
#print axioms role0
#print axioms free_gap
#print axioms roleN
#print axioms classify
end TP01.Witness
