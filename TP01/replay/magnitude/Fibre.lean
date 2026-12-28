/- Exact boundary of table sufficiency. A fibre is ambiguous for the
real-valued test iff it contains an escaping witness at the closed
threshold 1/2. In such a fibre the real liminf values are exactly
{0} ∪ [1,∞), even allowing any finite prescribed prefix of that witness. -/
import Patch
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def critical (A : Set ℕ) := ∀ c, largeFor c A ↔ 1/2≤c
def splitAt (U : Set ℕ) (T : Tables) := ∃ A B : Domain U,
    table A.1=T ∧ table B.1=T ∧ second A ∧ ¬second B
def exceptional (U : Set ℕ) (T : Tables) := ∃ A : Domain U,
    table A.1=T ∧ critical A.1 ∧ escapes A.1

variable {A B U : Set ℕ} {p : ℝ} {T : Tables}

theorem include_growth (s : B ⊆ A) {c : ℝ} (h : largeFor c B) : largeFor c A :=
  Filter.Eventually.mono h fun n t => t.trans (Nat.cast_le.mpr (cnt_mono s n))

theorem critical_of_split (h : table A=table B) (v : finitePos A root)
    (w : ¬finitePos B root) : critical B ∧ escapes B := by
  have y := (one_bit A).mp v
  have e : escapes B := by
    by_contra no
    exact w ((one_bit _).mpr ⟨h ▸ y.1,no⟩)
  have r : largeFor (1/2) B := by
    apply lower_test.mpr
    rw [←root_eq]
    exact Filter.Tendsto.eventually_ge_atTop e 1
  refine ⟨fun c => ⟨fun t => le_of_not_gt (fun g => y.2 ?_),fun a => up a r⟩,e⟩
  have q : largeFor c A := Eq.mpr (congrFun (congrArg Prod.fst h) c) t
  unfold escapes
  rw [root_eq]
  exact dominates g q

theorem same_tail_after (a : critical A) (s : B ⊆ A)
    {R : ℕ} (w : ∀ n≤R, cnt B n=cnt A n)
    (g : lowerFrom B 1 R) (l : 1 ≤ R) : table B=table A := by
  have high : largeFor (1/2) B := lower_test.mpr (by
    rw [←root_eq]
    exact eventually_atTop.mpr ⟨R,g⟩)
  apply Prod.ext
  · exact funext fun _ => propext ⟨include_growth s,fun t => up ((a _).mp t) high⟩
  · apply funext
    intro c
    apply funext
    intro N
    apply propext
    change tail B c N ↔ tail A c N
    constructor
    · exact fun t n v => (t n v).trans (Nat.cast_le.mpr (cnt_mono s n))
    · intro t n u
      rcases le_total n R with e|e
      · exact (t n u).trans_eq (congrArg Nat.cast (w _ e).symm)
      · have z := (a c).mp (eventually_atTop.mpr ⟨N,t⟩)
        have m : 1≤n := by omega
        have b := (le_div_iff₀ (Strip.root_positive m)).mp (g n e)
        rw [one_mul,root_eq] at b
        exact (weaker z m).trans b

theorem fill (a : critical A) (u : P A) (h : 1≤p) (g : room A p) (m : ℕ) :
    ∃ B ⊆ A, P B ∧ table B=table A ∧ value B=p ∧
      (∀ k≤m, k∈B ↔ k∈A) ∧ ∃ N, lowerFrom B p N := by
  have hp := one_pos.trans_le h
  obtain ⟨R,r,l,b⟩ := ((eventually_forall_ge_atTop.mpr (spare hp g)).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop 2))).exists
  have y : lowerFrom (patched A p R) p R :=
    fun n t => low_target hp (by omega) (r _ t) _
  have z := smaller A p R
  have e := same_tail_after a z (R:=R) (fun _ v => unchanged v) (fun _ v => h.trans (y _ v)) (by omega)
  have infi : (patched A p R).Infinite := infinite root_grows ⟨p,hp,eventually_atTop.mpr ⟨_,y⟩⟩
  refine ⟨_,z,hereditary u z infi,e,patch_value hp g R,?_,R,y⟩
  exact fun _ t => ⟨fun f => f.1,fun w => ⟨w,.inl (t.trans l)⟩⟩

theorem fill_all (a : critical A) (u : P A) (v : escapes A) (h : 1≤p) (m : ℕ) :
    ∃ B ⊆ A, P B ∧ table B=table A ∧ value B=p ∧
      (∀ k≤m, k∈B ↔ k∈A) ∧ ∃ N, lowerFrom B p N :=
  fill a u h ⟨p+1,lt_add_one _,Filter.Tendsto.eventually_ge_atTop v _⟩ m

theorem classification : splitAt U T ↔ exceptional U T := by
  constructor
  · rintro ⟨A,B,u,v,t,g⟩
    exact ⟨B,v,critical_of_split (u.trans v.symm) t g⟩
  · rintro ⟨A,t,c,e⟩
    obtain ⟨B,s,g,h,l,_,_⟩ := fill_all c A.2.2 e (le_refl 1) 0
    have w : finitePos B root := one_pos.trans_eq l.symm
    exact ⟨⟨B,s.trans A.2.1,g⟩,A,h.trans t,t,w,(unbounded_ampleness e).2⟩

theorem value_range (s : largeFor (1/2) A) : value A = 0 ∨ 1 ≤ value A := by
  let D := {c : ℝ | ∀ᶠ n in atTop, c≤rel A root n}
  have l : (1:ℝ)∈D := by
    change ∀ᶠ n in atTop, 1≤rel A root n
    rw [root_eq]
    exact lower_test.mp s
  unfold value
  rw [liminf_eq]
  by_cases t : BddAbove D
  · exact .inr (le_csSup t l)
  · exact .inl (Real.sSup_of_not_bddAbove t)

theorem spectrum (e : exceptional U T) (p : ℝ) :
    (∃ A : Domain U, table A.1=T ∧ value A.1=p) ↔ p=0 ∨ 1≤p := by
  obtain ⟨A,t,c,u⟩ := e
  constructor
  · rintro ⟨B,g,rfl⟩
    have h := (c _).mpr (le_refl (1/2:ℝ))
    exact value_range (Eq.mp (congrFun (congrArg Prod.fst (t.trans g.symm)) (1/2:ℝ)) h)
  · rintro (rfl|h)
    · exact ⟨A,t,unbounded_zero u⟩
    · obtain ⟨B,s,g,l,y,_,_⟩ := fill_all c A.2.2 u h 0
      exact ⟨⟨B,s.trans A.2.1,g⟩,l.trans t,y⟩

#print axioms include_growth
#print axioms critical_of_split
#print axioms same_tail_after
#print axioms fill
#print axioms fill_all
#print axioms classification
#print axioms value_range
#print axioms spectrum
end
end TP01.Size
