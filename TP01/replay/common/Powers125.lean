/-
TP-01 case 125. Independent bridge between ordinary digits in the locked
natural-number API and sums of distinct powers with ANY starting exponent.
-/
import Lower125
import PredicateCount
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Finset.Insert
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Powers125
open Gap Common

def binary (b x : ℕ) : Prop := (Nat.digits b x).toFinset ⊆ {0,1}

theorem list_powers {b : ℕ} (l : List ℕ)
    (h : ∀ i ∈ l, i=0 ∨ i=1) (s : ℕ) :
    Powers b s (b^s * Nat.ofDigits b l) := by
  induction l generalizing s with
  | nil => simpa using (Powers.nil (b:=b) s)
  | cons d tail ih =>
    have t := ih (fun i hi => h i (List.mem_cons_of_mem d hi)) (s+1)
    rw [Nat.ofDigits_cons,mul_add,← mul_assoc,← pow_succ]
    rcases h d List.mem_cons_self with z|o
    · rw [z,mul_zero,zero_add]
      exact powers_weaken t (by omega)
    · rw [o,mul_one]
      exact Powers.put le_rfl t

theorem digit_powers {b x : ℕ} (h : binary b x) (s : ℕ) : Powers b s (b^s*x) := by
  have good : ∀ i ∈ Nat.digits b x, i=0 ∨ i=1 := by
    intro i hi
    have := h (List.mem_toFinset.mpr hi)
    simpa using this
  have m := list_powers (b:=b) (Nat.digits b x) good s
  rwa [Nat.ofDigits_digits] at m

theorem powers_digit {b s x : ℕ} (hb : 1<b) (h : Powers b s x) :
    ∃ u, binary b u ∧ x=b^s*u := by
  induction h with
  | nil s => exact ⟨0,by simp [binary],by simp⟩
  | @put i s x le _ ih =>
    obtain ⟨y,hy,rfl⟩ := ih
    refine ⟨b^(i-s)*(1+b*y),?_,?_⟩
    · unfold binary
      rw [Nat.digits_base_pow_mul hb (show 0<1+b*y by omega),
        Nat.digits_add b hb 1 y hb (Or.inl (by decide))]
      intro d hd
      have hin := List.mem_toFinset.mp hd
      rcases List.mem_append.mp hin with a|a
      · have : d=0 := (List.mem_replicate.mp a).2
        simp [this]
      · rcases List.mem_cons.mp a with z|z
        · simp [z]
        · exact hy (List.mem_toFinset.mpr z)
    · rw [← mul_assoc,←pow_add,Nat.add_sub_of_le le,pow_succ,mul_add,mul_one,mul_assoc]

theorem powers_eq {b : ℕ} (hb : 1<b) (s : ℕ) :
    {x | Powers b s x} = (fun x => b^s*x) '' {x | binary b x} := by
  ext x
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := powers_digit hb h
    exact ⟨u,hu,e.symm⟩
  · rintro ⟨u,h,rfl⟩
    exact digit_powers h s

theorem powers_zero {b : ℕ} (hb : 1<b) : {x | Powers b 0 x} = {x | binary b x} := by
  rw [powers_eq hb]
  simp

theorem sums_eq (s : ℕ) :
    {x | Gap.sums s x} = {x | Powers 3 s x} + {x | Powers 4 s x} := by
  ext x
  change Gap.sums s x ↔ _
  rw [Set.mem_add]
  exact ⟨fun ⟨a,b,p,q,e⟩ => ⟨a,p,b,q,e⟩,fun ⟨a,p,b,q,e⟩ => ⟨a,b,p,q,e⟩⟩

theorem digits_sum :
    {x | Gap.sums 0 x} =
      {x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0,1}} +
      {x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0,1}} := by
  rw [sums_eq,powers_zero (by decide : 1<3),powers_zero (by decide : 1<4)]
  rfl

theorem sparse_every_start (s : ℕ) : Sparse {x | Gap.sums s x} := by
  intro K N
  obtain ⟨n,hn,b⟩ := Lower125.lower_zero_every_start s K N
  rw [count_hit] at b
  exact ⟨n,hn.le,b⟩

#print axioms powers_eq
#print axioms digits_sum
#print axioms sparse_every_start
end TP01.Powers125
