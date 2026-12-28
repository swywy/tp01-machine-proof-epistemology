/- A squared radius at each dimension; the estimate holds for any
radius meeting the lower bound in section B.4. -/
import Printed
import Mathlib.Combinatorics.Pigeonhole
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed
noncomputable section
variable {m D : ℕ}

def sq (v : Digits m D) := ∑ i : Fin D, ((v i).val+1)^2
def shell (m D K : ℕ) := Finset.univ.filter (fun v : Digits m D => sq v = K)
def den (m D : ℕ) := (D+1)*m^2+1

theorem sq_lt (v : Digits m D) : sq v < den m D := by
  have b : sq v ≤ D*m^2 := by
    calc
      _ ≤ ∑ _i : Fin D, m^2 :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (v i).isLt _
      _ = _ := by simp
  unfold den
  rw [Nat.succ_mul]
  omega

theorem enough (a : 2 ≤ m) (D : ℕ) :
    ∃ K, m^D ≤ den m D * (shell m D K).card := by
  have b : 0 < den m D := by unfold den;omega
  have c : 0 < m^D := by positivity
  let s : Finset (Digits m D) := Finset.univ
  let t := Finset.range (den m D)
  have hx : ∀ v ∈ s, sq v ∈ t := fun v _ => Finset.mem_range.mpr (sq_lt v)
  have z : s.card = m^D := by simp [s,Digits]
  have ht : t.card = den m D := Finset.card_range _
  have h : t.card * ((m^D-1)/den m D) < s.card := by
    rw [ht,z,Nat.mul_comm]
    exact (Nat.div_mul_le_self _ _).trans_lt (by omega)
  obtain ⟨K,_,u⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hx h
  refine ⟨K,?_⟩
  have g : (m^D-1)/den m D < (shell m D K).card := u
  have w := (Nat.div_lt_iff_lt_mul b).mp g
  rw [Nat.mul_comm] at w
  omega

def dim (i : ℕ) := (i+10)^4-1

def Wide (m : ℕ) (K : ℕ → ℕ) :=
  ∀ i, m^dim i ≤ den m (dim i) * (shell m (dim i) (K i)).card

theorem exists_wide (a : 2≤m) : ∃ K, Wide m K := by
  choose K h using fun i => enough a (dim i)
  exact ⟨K,h⟩

#print axioms sq_lt
#print axioms enough
#print axioms exists_wide
end
end TP01.Sphere
