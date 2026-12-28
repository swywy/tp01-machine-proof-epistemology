/- TP01. Three *uses* of a fixed exact additive basis. A 1 means that
   this very set excludes a good split under the indicated predicate. -/
import ConsequencesX
import FullZ
import GapB
import Band125
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Witness
open Common Exact

def blocks (P : Set ℕ → Prop) (A : Set ℕ) : Prop :=
  ∀ T O : Set ℕ, A=T ∪ O → Disjoint T O → ¬ (P (T+T) ∧ P (O+O))

def N := blocks natural_pos
def L := blocks (fun Y => 0 < liminf (ratio Y) atTop)
def G := blocks bounded_gaps

def profile (A : Set ℕ) (n l g : Prop) : Prop :=
  A+A=Set.univ ∧ (N A ↔ n) ∧ (L A ↔ l) ∧ (G A ↔ g)

theorem must {A : Set ℕ} (l : L A) : N A ∧ G A := by
  constructor
  · rintro T O e d ⟨⟨a,h,p⟩,⟨b,k,u⟩⟩
    exact l T O e d ⟨pos_limit h p,pos_limit k u⟩
  · rintro T O e d ⟨t,o⟩
    exact l T O e d ⟨(positive_iff _).mp (gaps_positive t),(positive_iff _).mp (gaps_positive o)⟩

theorem exact_double {X : ℕ → Prop} (s : FiniteTransfer.exactBasis X) :
    {n | X n}+{n | X n}=Set.univ := by
  ext n
  refine ⟨fun _ => Set.mem_univ _,fun _ => ?_⟩
  obtain ⟨a,b,x,y,e⟩ := s n
  exact Set.mem_add.mpr ⟨a,x,b,y,e⟩

theorem bounded {T : Set ℕ} (t : bounded_gaps (T+T)) : Zone.bounded (fun n => n∈T) := by
  obtain ⟨p,h⟩ := t
  refine ⟨p,fun n => ?_⟩
  obtain ⟨z,s,l,r⟩ := h n
  obtain ⟨a,u,b,v,rfl⟩ := Set.mem_add.mp s
  exact ⟨a,b,u,v,l,r⟩

theorem blocked {X : ℕ → Prop} (s : FiniteTransfer.forbids X) : G {n | X n} := by
  rintro T O e d ⟨t,o⟩
  have ht : T ⊆ {n| X n} := e.symm ▸ Set.subset_union_left
  have ho : O ⊆ {n| X n} := e.symm ▸ Set.subset_union_right
  exact s (fun n => n∈T) (fun n => n∈O) (fun _ x => ht x) (fun _ x => ho x)
    (fun _ x y => Set.disjoint_left.mp d x y) ⟨bounded t,bounded o⟩

theorem absentL {X : ℕ → Prop} (p : Rank.Split X) : ¬L {n| X n} := by
  obtain ⟨T,O,e,d,t,o⟩ := p
  intro h
  have ht := (pos _).mp t
  have ho := (pos _).mp o
  rw [double_set] at ht ho
  exact h {n | T n} {n | O n} (Set.ext e) (Set.disjoint_left.mpr fun a => d a)
    ⟨(positive_iff _).mp ht,(positive_iff _).mp ho⟩

abbrev Z := {n | Zone.A n}
abbrev Padded := {n | GapB.Bplus n}

theorem roleZ : profile Z False False True := by
  obtain ⟨a,g,l⟩ := FiniteTransfer.two_examples.1
  refine ⟨exact_double a,iff_false_intro ?_,iff_false_intro (absentL l),iff_true_intro (blocked g)⟩
  obtain ⟨e,d⟩ := hue_split Zone.A
  intro h
  exact h _ _ e d ⟨⟨1,one_pos,density_one_Z true⟩,⟨1,one_pos,density_one_Z false⟩⟩

theorem roleB : profile Padded True False True := by
  obtain ⟨a,g,l⟩ := FiniteTransfer.two_examples.2
  refine ⟨exact_double a,iff_true_intro ?_,iff_false_intro (absentL l),iff_true_intro (blocked g)⟩
  rintro T O e d ⟨t,o⟩
  have ht : T ⊆ Padded := e.symm ▸ Set.subset_union_left
  have ho : O ⊆ Padded := e.symm ▸ Set.subset_union_right
  rcases GapB.gap_either (X:=fun n => n∈T) (Y:=fun n => n∈O)
    (fun _ x => ht x) (fun _ x => ho x) (fun _ x y => Set.disjoint_left.mp d x y) with f|f
  · have bad := Powers125.no_natural_from_gaps f
    rw [double_set] at bad
    exact bad t
  · have bad := Powers125.no_natural_from_gaps f
    rw [double_set] at bad
    exact bad o

theorem roleX : profile Exact.CounterexampleA True True True := by
  have l : L Exact.CounterexampleA := by
    rintro T O e d ⟨t,o⟩
    have ht : T ⊆ Exact.CounterexampleA := e.symm ▸ Set.subset_union_left
    have ho : O ⊆ Exact.CounterexampleA := e.symm ▸ Set.subset_union_right
    exact Exact.incompatible ht ho d ⟨(positive_iff _).mpr t,(positive_iff _).mpr o⟩
  exact ⟨Exact.whole,iff_true_intro (must l).1,iff_true_intro l,iff_true_intro (must l).2⟩

#print axioms must
#print axioms exact_double
#print axioms bounded
#print axioms blocked
#print axioms absentL
#print axioms roleZ
#print axioms roleB
#print axioms roleX
end TP01.Witness
