/- A single bit suffices in addition to the full table. Up to local
decoding with membership probes its content is forced. If instead we
compare literal partitions, no coarsest sufficient supplement exists,
even among the lower bounds of all sufficient one-bit supplements. -/
import Recover
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
open scoped Classical
variable {U V : Set ℕ} {X Y Z : Type}

def augment (G : Set ℕ → X) (A : Set ℕ) := (table A,G A)
def usable (U : Set ℕ) (G : Set ℕ → X) := Height (more (augment G) 0) 0 (second (U:=U))

def refines (U : Set ℕ) (G : Set ℕ → X) (H : Set ℕ → Y) :=
  ∀ A B : Domain U, table A.1=table B.1 → G A.1=G B.1 → H A.1=H B.1

def agreesOn (S : Finset Probe) (A B : Set ℕ) :=
  ∀ q∈S, q.level≤0 → (Probe.ask A q ↔ Probe.ask B q)

def decodes (U : Set ℕ) (G : Set ℕ → X) (H : Set ℕ → Y) :=
  ∀ A : Domain U, ∃ S : Finset Probe, ∀ B : Domain U, table A.1=table B.1 →
    G A.1=G B.1 → agreesOn S A.1 B.1 → H A.1=H B.1

theorem invert (A : Set ℕ) :
    escapes A ↔ canRead (table A) ∧ ¬finitePos A root := by
  constructor
  · intro g
    have y := unbounded_ampleness g
    exact ⟨(exact_ample A).mp y.1,y.2⟩
  · rintro ⟨u,t⟩
    exact Classical.byContradiction fun h => t ((one_bit A).mpr ⟨u,h⟩)

theorem exchange {A B : Set ℕ} (u : table A=table B) :
    (finitePos A root ↔ finitePos B root) ↔ escapes A=escapes B := by
  constructor
  · intro v
    apply propext
    rw [invert A,invert B,u,v]
  · intro v
    rw [one_bit,one_bit,u,v]

theorem recode_iff (G : Set ℕ → X) :
    usable U G ↔ decodes U G escapes := by
  unfold usable
  rw [Height]
  constructor
  · intro h A
    obtain ⟨S,u⟩ := h A
    exact ⟨S,fun B e w t => (exchange e).mp (u B (Prod.ext e w) t)⟩
  · intro h A
    obtain ⟨S,u⟩ := h A
    exact ⟨S,fun B e t => (exchange (congrArg Prod.fst e)).mpr
      (u B (congrArg Prod.fst e) (congrArg Prod.snd e) t)⟩

theorem ordinary {G : Set ℕ → X} {H : Set ℕ → Y} (g : refines U G H) :
    decodes U G H := fun A => ⟨∅, fun B t v _ => g A B t v⟩

theorem recode_trans {G : Set ℕ → X} {H : Set ℕ → Y} {J : Set ℕ → Z}
    (g : decodes U G H) (h : decodes U H J) : decodes U G J := by
  intro A
  obtain ⟨S,t⟩ := g A
  obtain ⟨T,w⟩ := h A
  refine ⟨S∪T,fun B e v u => ?_⟩
  have l : agreesOn S A.1 B.1 := fun q z => u q (Finset.mem_union_left _ z)
  have r : agreesOn T A.1 B.1 := fun q z => u q (Finset.mem_union_right _ z)
  exact w B e (t B e v l) r

theorem direct_ok : usable U escapes :=
  (recode_iff _).mpr (ordinary (fun _ _ _ t => t))

def mask (k : ℕ) (A : Set ℕ) := (escapes A ↔ k∈A)

theorem masked_ok (k : ℕ) : usable U (mask k) := by
  apply (recode_iff _).mpr
  intro A
  refine ⟨{.mem k},fun B _ t u => ?_⟩
  have v : k∈A.1 ↔ k∈B.1 := u (.mem k) (Finset.mem_singleton_self _) le_rfl
  unfold mask at t
  apply propext
  have e := Iff.of_eq t
  tauto

theorem mutual_decoding (k : ℕ) : decodes U escapes (mask k) ∧ decodes U (mask k) escapes := by
  refine ⟨?_,(recode_iff _).mp (masked_ok k)⟩
  intro A
  refine ⟨{.mem k},fun B _ t u => ?_⟩
  have v : k∈A.1 ↔ k∈B.1 := u (.mem k) (Finset.mem_singleton_self _) le_rfl
  unfold mask
  rw [v,t]

theorem collapse (G : Set ℕ → X)
    (g : ∀ H : Set ℕ → Prop, usable U H → refines U H G) :
    ∀ A B : Domain U, table A.1=table B.1 → G A.1=G B.1 := by
  intro A B t
  by_cases e : escapes A.1=escapes B.1
  · exact g escapes direct_ok A B t e
  have ne : A.1≠B.1 := fun q => e (congrArg escapes q)
  obtain ⟨k,d⟩ := not_forall.mp (mt Set.ext ne)
  apply g (mask k) (masked_ok k) A B t
  unfold mask
  apply propext
  have w : ¬(escapes A.1 ↔ escapes B.1) := fun q => e (propext q)
  tauto

theorem no_raw_least (a : P U) (v : allExponents U) (s : U ⊆ V) (G : Set ℕ → X) :
    ¬(usable V G ∧ ∀ H : Set ℕ → Prop, usable V H → refines V H G) := by
  rintro ⟨u,g⟩
  have zero : Height (more table 0) 0 (second (U:=V)) := by
    rw [Height]
    intro A
    obtain ⟨S,w⟩ := (recode_iff G).mp u A
    exact ⟨S, fun B t l => (exchange t).mpr (w B t (collapse G g A B t) l)⟩
  exact (by decide : ¬(3:ℕ) ≤ 0) (((no_help a v s).1 0).mp zero)

#print axioms invert
#print axioms exchange
#print axioms recode_iff
#print axioms ordinary
#print axioms recode_trans
#print axioms direct_ok
#print axioms masked_ok
#print axioms mutual_decoding
#print axioms collapse
#print axioms no_raw_least
end
end TP01.Size
