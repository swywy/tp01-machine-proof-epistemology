/- TP01. Keeping two disjoint subsets while dropping the other elements
   can invalidate an obstruction regarding natural, convergent density. -/
import Quarter
import Patterns
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Witness
open Common

def slice (D E : Set ℕ) (a b : ℕ) :=
  {n ∈ D | n%4=a} ∪ {n ∈ E | n%4=b}

theorem only_cross (D E : Set ℕ) (a b : ℕ) (w : a+b<4) :
    slice D E a b + slice D E a b ⊆ Progress (a+b) ∪ ((D+D) ∪ (E+E)) := by
  intro y mem
  obtain ⟨u,hu,v,hv,e⟩ := Set.mem_add.mp mem
  subst y
  change (u ∈ D ∧ u%4=a) ∨ (u ∈ E ∧ u%4=b) at hu
  change (v ∈ D ∧ v%4=a) ∨ (v ∈ E ∧ v%4=b) at hv
  rcases hu with h|h <;> rcases hv with g|g
  · exact .inr (.inl (Set.add_mem_add h.1 g.1))
  · have p := h.2
    have q := g.2
    exact .inl (by change (u+v)%4=a+b;omega)
  · have p := h.2
    have q := g.2
    exact .inl (by change (u+v)%4=a+b;omega)
  · exact .inr (.inr (Set.add_mem_add h.1 g.1))

def Factor (D E : Set ℕ) := ∀ n : ℕ, ∃ x ∈ D, ∃ y ∈ E, x+y=n ∧ x%4=n%2

theorem inside {D E A : Set ℕ} (s : D ⊆ A) (t : E ⊆ A) (a b : ℕ) :
    slice D E a b ⊆ A := by
  intro _ x
  exact x.elim (fun h => s h.1) (fun h => t h.1)

theorem apart (D E : Set ℕ) : Disjoint (slice D E 0 0) (slice D E 1 2) := by
  apply Set.disjoint_left.mpr
  intro n h g
  have e : n%4=0 := h.elim (fun x => x.2) (fun y => y.2)
  rcases g with g|g <;> have u := g.2 <;> omega

theorem slices {D E : Set ℕ} (f : Factor D E) (u : Light (D+D)) (v : Light (E+E)) :
    Tendsto (ratio (slice D E 0 0 + slice D E 0 0)) atTop (𝓝 (1/4)) ∧
    Tendsto (ratio (slice D E 1 2 + slice D E 1 2)) atTop (𝓝 (1/4)) := by
  constructor
  · apply quarter (by decide : 0+0<4) _ (only_cross D E 0 0 (by decide)) u v
    intro n h
    change n%4=0 at h
    obtain ⟨x,a,y,b,g,i⟩ := f n
    exact Set.mem_add.mpr ⟨x,.inl ⟨a,by omega⟩,y,.inr ⟨b,by omega⟩,g⟩
  · apply quarter (by decide : 1+2<4) _ (only_cross D E 1 2 (by decide)) u v
    intro n h
    change n%4=3 at h
    obtain ⟨x,a,y,b,g,i⟩ := f n
    exact Set.mem_add.mpr ⟨x,.inl ⟨a,by omega⟩,y,.inr ⟨b,by omega⟩,g⟩

def Loose (A : Set ℕ) : Prop :=
  ∃ T O : Set ℕ, T ⊆ A ∧ O ⊆ A ∧ Disjoint T O ∧ A ≠ T ∪ O ∧
    Tendsto (ratio (T+T)) atTop (𝓝 (1/4)) ∧ Tendsto (ratio (O+O)) atTop (𝓝 (1/4))

theorem discard {D E A : Set ℕ} (s : D ⊆ A) (t : E ⊆ A)
    (f : Factor D E) (u : Light (D+D)) (v : Light (E+E)) (n : N A) : Loose A := by
  obtain ⟨x,y⟩ := slices f u v
  refine ⟨_,_,inside s t 0 0,inside s t 1 2,apart D E,?_,x,y⟩
  intro h
  exact n _ _ h (apart D E) ⟨⟨1/4,by positivity,x⟩,⟨1/4,by positivity,y⟩⟩

#print axioms only_cross
#print axioms inside
#print axioms apart
#print axioms slices
#print axioms discard
end TP01.Witness
