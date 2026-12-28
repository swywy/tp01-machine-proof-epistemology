/- Two countable samplers approaching 1/2. Geometric offsets are
sufficient. Squaring the offset at each step loses the guarantee. -/
import HardQ
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling
open Thin Range Inquiry Size TP01.Test
noncomputable section
open scoped Classical

def grid := Set.range fun n : ℕ => (1/2:ℝ)+(1/2:ℝ)^n
def rapid (n : ℕ) := (1/2:ℝ)^(2^n:ℕ)
def rare := Set.range fun n : ℕ => (1/2:ℝ)+rapid n

theorem covers_grid : covers grid := by
  refine ⟨2,by norm_num,1,one_pos,fun x u v => ?_⟩
  have e := exists_pow_lt_of_lt_one u (by norm_num : (1/2:ℝ)<1)
  have s := Nat.find_spec e
  have j : Nat.find e ≠ 0 := fun h => v.not_gt (by simpa only [h,pow_zero] using s)
  let n := Nat.find e-1
  have a : n<Nat.find e := by unfold n; omega
  have b : Nat.find e=n+1 := by unfold n; omega
  have z : x ≤ (1/2:ℝ)^n := le_of_not_gt (Nat.find_min e a)
  rw [b,pow_succ] at s
  refine ⟨_,⟨n,rfl⟩,?_⟩
  dsimp
  constructor <;> linarith only [z,s]

theorem rapid_small {x : ℝ} (u : 0<x) : ∃ n, rapid n < x := by
  obtain ⟨n,g⟩ := exists_pow_lt_of_lt_one u (by norm_num : (1/2:ℝ)<1)
  exact ⟨n,(pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.lt_two_pow_self (n:=n)).le).trans_lt g⟩

theorem rapid_sq (n : ℕ) : rapid (n+1) = rapid n ^ 2 := by
  rw [rapid,rapid,pow_succ,←pow_mul]

theorem decreasing : Antitone rapid := by
  intro n m h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.pow_le_pow_right (by decide) h)

theorem misses_rare : ¬covers rare := by
  rintro ⟨K,k,r,v,t⟩
  obtain ⟨n,g⟩ := rapid_small (lt_min v (div_pos one_pos (show 0<2*K by positivity)))
  have p : 0<rapid n := by unfold rapid;positivity
  have w : K * (2*rapid (n+1)) < rapid n := by
    have a := (lt_div_iff₀ (show 0<2*K by positivity)).mp (lt_of_lt_of_le g (min_le_right _ _))
    rw [rapid_sq]
    linarith only [mul_lt_mul_of_pos_right a p]
  have y : 2*rapid (n+1) ≤ r := by
    have b := (decreasing (Nat.zero_le n))
    have e : rapid 0 = 1/2 := by norm_num [rapid]
    rw [e] at b
    rw [rapid_sq]
    linarith only [mul_le_mul_of_nonneg_right b p.le,lt_of_lt_of_le g (min_le_left _ _)]
  obtain ⟨_,⟨i,rfl⟩,l,u⟩ := t _ (by unfold rapid; positivity) y
  dsimp at l u
  rcases le_or_gt i n with e|e
  · linarith only [decreasing e,w,u]
  · have z := decreasing e
    have b : 0<rapid (n+1) := by unfold rapid;positivity
    linarith only [z,l,b]

def determines (S : Set ℝ) (U : Set ℕ) :=
  ∀ A B : Domain U, transcript S A.1=transcript S B.1 → (label A ↔ label B)

theorem criterion {A U : Set ℕ} (p : P A) (a : ample A root) (s : A ⊆ U)
    (S : Set ℝ) : determines S U ↔ covers S := by
  constructor
  · intro h
    by_contra z
    have r : Height (more (transcript S) 0) 0 (label (U:=U)) := by
      rw [Height]
      exact fun X => ⟨∅,fun Y e _ => h X Y e⟩
    exact (by decide : ¬(2:ℕ)≤0) (((necessary p a s z 0) 0).mp r)
  · exact fun g _ _ u => ⟨transmit g (get u),transmit g (get u.symm)⟩

#print axioms covers_grid
#print axioms rapid_small
#print axioms rapid_sq
#print axioms decreasing
#print axioms misses_rare
#print axioms criterion
end
end TP01.Sampling
