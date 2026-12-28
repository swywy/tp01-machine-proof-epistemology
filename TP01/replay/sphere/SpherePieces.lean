/- Count completed pieces; bound each next piece, including its CRT offset. -/
import SphereData
set_option autoImplicit false
open Set Filter
namespace TP01.Sphere
open Printed Thin
noncomputable section
variable {m i j x : ℕ} {p R K : ℕ → ℕ}

def unit (m : ℕ) (p : ℕ → ℕ) (i : ℕ) := run p i * (radix m)^dim i
def top (m : ℕ) (p : ℕ → ℕ) (i : ℕ) := (m+1)*unit m p i
def point (p R : ℕ → ℕ) (i : ℕ) (v : Digits m (dim i)) :=
  run p i*num v + R i
def block (m : ℕ) (p R K : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  point p R i '' (shell m (dim i) (K i) : Set (Digits m (dim i)))
def body (m : ℕ) (p R K : ℕ → ℕ) := ⋃ i, block m p R K i

theorem subset (m : ℕ) (p R K : ℕ → ℕ) :
    body m p R K ⊆ future m p dim (fun i => (R i:ℤ)) 0 := by
  intro x h
  obtain ⟨i,v,_,rfl⟩ := mem_iUnion.mp h
  refine ⟨i,Nat.zero_le _,v,?_⟩
  unfold point run
  rw [Nat.cast_add,Nat.cast_mul,written]

theorem Plan.upos (t : Plan m p R K) (i : ℕ) : 0<unit m p i :=
  Nat.mul_pos (t.run_pos i) (pow_pos (show 0 < radix m by unfold radix; omega) _)

theorem Plan.shape (t : Plan m p R K) (h : x∈block m p R K i) :
    m*unit m p i ≤ x ∧ x < top m p i := by
  obtain ⟨v,_,rfl⟩ := h
  have y := covers v
  unfold point top unit
  constructor
  · rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ y.1).trans (Nat.le_add_right _ _)
  · have u := Nat.mul_le_mul_left (run p i) y.2
    rw [Nat.mul_succ] at u
    rw [mul_left_comm (m+1)]
    exact (Nat.add_lt_add_left (t.small i) _).trans_le u

theorem Plan.pos (t : Plan m p R K) (h : x∈body m p R K) : 1≤x := by
  obtain ⟨i,u⟩ := mem_iUnion.mp h
  exact (Nat.mul_pos (lt_of_lt_of_le (by decide) t.digits) (t.upos i)).trans_le (t.shape u).1

theorem Plan.step (t : Plan m p R K) (h : i<j) :
    top m p i ≤ m*unit m p j := by
  have u : (m+1)*unit m p i ≤ unit m p j := by
    have a : m+1 ≤ radix m := by unfold radix;omega
    refine (Nat.mul_le_mul_right _ a).trans ?_
    unfold unit
    rw [mul_left_comm,←pow_succ']
    exact Nat.mul_le_mul (t.run_mono h.le)
      (Nat.pow_le_pow_right (by unfold radix;omega) (inc_dim h))
  exact u.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide) t.digits))

theorem Plan.rising (t : Plan m p R K) : StrictMono (top m p) := by
  intro i j h
  exact (t.step h).trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (t.upos _))

theorem Plan.one (t : Plan m p R K) (i : ℕ) :
    Function.Injective (point (m:=m) p R i) := by
  intro v w h
  exact injective (Nat.eq_of_mul_eq_mul_left (t.run_pos _) (Nat.add_right_cancel h))

theorem Plan.count (t : Plan m p R K) {N : ℕ} (h : top m p i ≤ N) :
    m^dim i ≤ den m (dim i)*cnt (body m p R K) N := by
  have s : block m p R K i ⊆ body m p R K ∩ Icc 1 N := by
    intro x u
    have y : x ∈ body m p R K := mem_iUnion_of_mem i u
    exact ⟨y,t.pos y,(t.shape u).2.le.trans h⟩
  have w := ncard_le_ncard s ((finite_Icc _ _).inter_of_right _)
  rw [block,ncard_image_of_injective _ (t.one i),ncard_coe_finset] at w
  exact (t.wide i).trans (Nat.mul_le_mul_left _ w)

theorem Plan.upper (t : Plan m p R K) (i : ℕ) :
    top m p i ≤ (radix m)^(1+(i+2)^2+dim i) := by
  rw [pow_add,pow_add,pow_one,top,unit,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by unfold radix;omega)
    ((t.bound i).trans (Nat.pow_le_pow_left t.base _)))

#print axioms subset
#print axioms Plan.upos
#print axioms Plan.shape
#print axioms Plan.pos
#print axioms Plan.step
#print axioms Plan.rising
#print axioms Plan.one
#print axioms Plan.count
#print axioms Plan.upper
end
end TP01.Sphere
