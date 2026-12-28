/- No countable list of pointwise usable candidates is coinitial
under local decoding, even relative to the smaller class in which
the finite support for each query is fixed independently of the object.
The support rates of any coinitial list form a dominating family. -/
import QueryReport
set_option autoImplicit false
open Set Filter
namespace TP01.Size.Edge
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical

variable {U F : Set ℕ} {T : Tables} {n : ℕ} {I : Type} {Z : I → Type}
variable {G : (i : I) → Cell U T F n → Z i}
abbrev Ticket := Option (Prop × ℝ × Prop)

def dominates_all (r : I → ℕ → ℕ) :=
  ∀ s : ℕ → ℕ, ∃ i : I, ∀ᶠ k in atTop, s k < r i k

def coinitial (G : (i : I) → Cell U T F n → Z i) :=
  ∀ H : Cell U T F n → Ticket, fixed_supports H → ∃ i, reads H (G i)

def radii (A : Cell U T F n) (G : (i : I) → Cell U T F n → Z i)
    (r : I → ℕ → ℕ) :=
  ∀ i k, ∀ B, G i A=G i B → frontEq (r i k) A B →
    (target ((k:ℝ)+2) A ↔ target ((k:ℝ)+2) B)

theorem rate_lower {A : Cell U T F n} (c : critical A.obj.1) (e : escapes A.obj.1)
    {r : I → ℕ → ℕ} (u : radii A G r) (d : coinitial G) : dominates_all r := by
  intro s
  obtain ⟨w⟩ := make_fan c e s
  obtain ⟨i,t⟩ := d w.tag w.works
  obtain ⟨m,v⟩ := t A
  refine ⟨i,?_⟩
  filter_upwards [w.close m] with k q
  have z := v _ (w.tag_center k) q
  apply lt_of_not_ge
  intro f
  have a := u i k _ z (restrict_pre (w.pre k) (f.trans (Nat.le_add_left _ _)))
  exact w.misses k (a.mp (e.eventually_ge_atTop _))

theorem rate_exists (d : Cell.divided U T F n) (g : ∀ i, each (G i))
    (h : coinitial G) : ∃ r : I → ℕ → ℕ, dominates_all r := by
  obtain ⟨A,c,e⟩ := Cell.alternative.mp d
  choose r w using fun i (k : ℕ) => g i ((k:ℝ)+2) A
  exact ⟨r,rate_lower c e w h⟩

theorem diagonal (r : ℕ → ℕ → ℕ) : ¬dominates_all r := by
  intro d
  obtain ⟨i,t⟩ := d (fun k => r (row k) k)
  obtain ⟨m,u⟩ := eventually_atTop.mp t
  have v : m ≤ Nat.pair i m :=
    by simpa only [Nat.unpair_pair] using Nat.unpair_right_le (Nat.pair i m)
  have z := u _ v
  rw [row_pair] at z
  exact (lt_irrefl _ z)

theorem no_directory (d : Cell.divided U T F n) {Y : ℕ → Type}
    (L : (i : ℕ) → Cell U T F n → Y i) (g : ∀ i, each (L i)) :
    ∃ H : Cell U T F n → Ticket, fixed_supports H ∧ ∀ i, ¬reads H (L i) := by
  by_contra h
  have t : coinitial L := by
    intro H w
    by_contra z
    exact h ⟨H,w,fun i q => z ⟨i,q⟩⟩
  obtain ⟨r,y⟩ := rate_exists d g t
  exact diagonal r y

theorem no_least {Y : Type} (d : Cell.divided U T F n)
    (g : Cell U T F n → Y) (h : each g) :
    ∃ H : Cell U T F n → Ticket, fixed_supports H ∧ ¬reads H g := by
  obtain ⟨H,t,a⟩ := no_directory d (Y:=fun _ => Y) (fun _ => g) (fun _ => h)
  exact ⟨H,t,a 0⟩

#print axioms rate_lower
#print axioms rate_exists
#print axioms diagonal
#print axioms no_directory
#print axioms no_least

end
end TP01.Size.Edge
