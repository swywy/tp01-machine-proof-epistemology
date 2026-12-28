/- The 10 latent rows really arise by relabelling the five checked bases.
There is no addition of hypotheses about their profiles. -/
import One35
import Classification
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open scoped Pointwise
namespace TP01.OneCell
open Witness
open Finset
noncomputable def basis : I → Set ℕ
  | 0 => Set.univ
  | 1 => Erdos741.SandorA
  | 2 => Z
  | 3 => Padded
  | _ => Exact.CounterexampleA

def original : Row := ⟨{0,2},by decide⟩

theorem named (i : I) :
    basis i + basis i = Set.univ ∧
    (N (basis i) ↔ i ∉ original.val) ∧
    (L (basis i) ↔ i = 4) ∧ (G (basis i) ↔ i ∈ ({2,3,4} : Finset I)) := by
  fin_cases i
  · simpa [profile,basis,original] using role0
  · simpa [profile,basis,original] using roleS
  · simpa [profile,basis,original] using roleZ
  · simpa [profile,basis,original] using roleB
  · simpa [profile,basis,original] using roleX

theorem permute (x y : Row) :
    ∃ p : Equiv.Perm I, ∀ i, p i ∈ x.val ↔ i ∈ y.val := by
  let a := fun i => i ∈ y.val
  let b := fun i => i ∈ x.val
  have eq : Fintype.card {i // a i} = Fintype.card {i // b i} := by
    simpa [a,b,Fintype.card_subtype,filter_mem_eq_inter] using y.property.trans x.property.symm
  have rem : Fintype.card {i // ¬a i} = Fintype.card {i // ¬b i} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,eq]
  let f := Fintype.equivOfCardEq eq
  let g := Fintype.equivOfCardEq rem
  let p := Equiv.subtypeCongr f g
  refine ⟨p,?_⟩
  intro i
  change b (p i) ↔ a i
  by_cases h : a i
  · have k : p i = (f ⟨i,h⟩).val := by simp [p,Equiv.subtypeCongr,h]
    rw [k]
    exact iff_of_true (f ⟨i,h⟩).property h
  · have k : p i = (g ⟨i,h⟩).val := by simp [p,Equiv.subtypeCongr,h]
    rw [k]
    exact iff_of_false (g ⟨i,h⟩).property h

theorem realize (x : Row) : ∃ p : Equiv.Perm I,
    ∀ i, N (basis (p i)) ↔ i ∉ x.val := by
  obtain ⟨p,h⟩ := permute original x
  exact ⟨p,fun i => (named (p i)).2.1.trans (not_congr (h i))⟩

theorem onlyRows (p : Equiv.Perm I) : ∃ x : Row,
    ∀ i, N (basis (p i)) ↔ i ∉ x.val := by
  let x : Row := ⟨original.val.map p.symm.toEmbedding,by rw [card_map,original.property]⟩
  refine ⟨x,?_⟩
  intro i
  refine (named _).2.1.trans (not_congr ?_)
  constructor
  · exact fun h => mem_map.mpr ⟨p i,h,p.symm_apply_apply i⟩
  · intro h
    obtain ⟨k,hk,h⟩ := mem_map.mp h
    have e : p i = k := by rw [← h]; exact p.apply_symm_apply k
    exact e.symm ▸ hk

theorem checkable : ∃ policy : Row → Msg,
    Function.Injective policy ∧
    ∀ x, ∃ p : Equiv.Perm I, (∀ i, N (basis (p i)) ↔ i ∉ x.val) ∧
       (N (basis (p (policy x).1)) ↔ (policy x).2 = true) := by
  obtain ⟨f,hf,h⟩ := possible
  refine ⟨f,hf,?_⟩
  intro x
  obtain ⟨p,hit⟩ := realize x
  refine ⟨p,hit,(hit _).trans ?_⟩
  have u := h x
  unfold fits at u
  cases e : (f x).2 <;> simp [e] at u ⊢ <;> exact u

#print axioms named
#print axioms permute
#print axioms realize
#print axioms onlyRows
#print axioms checkable
end TP01.OneCell
