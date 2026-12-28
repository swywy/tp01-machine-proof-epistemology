/- TP01. A full residue class with two negligible error sets has density
   exactly a quarter. The hypotheses are chosen for the APN split digits. -/
import RankAPI
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Witness
open Common
noncomputable section

def Progress (r : ℕ) := {n : ℕ | n%4=r}

theorem prog_card {r : ℕ} (hr : r<4) (n : ℕ) :
    hit (Progress r) (4*n) = n := by
  induction n with
  | zero => simp [hit]
  | succ n ih =>
    rw [Nat.mul_succ,hit_split _ (by omega : 4*n ≤ 4*n+4),ih]
    have s : Progress r ∩ Ico (4*n) (4*n+4) = {4*n+r} := by
      ext x
      change x%4=r ∧ 4*n≤x ∧ x<4*n+4 ↔ x=4*n+r
      omega
    rw [s,Set.ncard_singleton]

theorem estimate {A B C : Set ℕ} {r : ℕ} (hr : r<4)
    (lo : Progress r ⊆ A) (hi : A ⊆ Progress r ∪ (B ∪ C)) (n : ℕ) :
    n/4 ≤ hit A n ∧ hit A n ≤ n/4+1+hit B n + hit C n := by
  have low : hit (Progress r) n ≤ hit A n :=
    Set.ncard_le_ncard (fun _ h => ⟨lo h.1,h.2⟩) ((finite_Iio _).inter_of_right _)
  have high : hit A n ≤ (hit (Progress r) n+(hit B n+hit C n)) := by
    have u : A ∩ Iio n ⊆ (Progress r ∩ Iio n) ∪ ((B ∩ Iio n) ∪ (C ∩ Iio n)) := by
      intro x h
      rcases hi h.1 with t|t
      · exact .inl ⟨t,h.2⟩
      exact .inr (t.imp (fun g => ⟨g,h.2⟩) (fun g => ⟨g,h.2⟩))
    refine (Set.ncard_le_ncard u (((finite_Iio _).inter_of_right _).union
      (((finite_Iio _).inter_of_right _).union ((finite_Iio _).inter_of_right _)))).trans ?_
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
  have a := hit_mono (Progress r) (by omega : 4*(n/4)≤n)
  have b := hit_mono (Progress r) (by omega : n≤4*(n/4+1))
  rw [prog_card hr] at a b
  omega

def Light (E : Set ℕ) := ∀ i : ℕ, hit E (4^i) ≤ 3^i

theorem decay3 (i : ℕ) : (i+3)*3^i ≤ 3*4^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have e : (i+1+3)*3^(i+1) = 3*((i+3)*3^i)+3*3^i := by ring
    have u : 3^i ≤ 4^i := Nat.pow_le_pow_left (by decide) _
    rw [e,Nat.pow_succ 4 i]
    omega

theorem bands4 {A B C : Set ℕ} {r : ℕ} (hr : r<4)
    (lo : Progress r ⊆ A) (hi : A ⊆ Progress r ∪ (B ∪ C))
    (b : Light B) (c : Light C) (K n : ℕ) (hn : 4^(84*K) ≤ n) :
    K*n ≤ K*(4*hit A n)+n ∧ K*(4*hit A n) ≤ K*n+n := by
  have hp : 84*K < 4^(84*K) := Nat.lt_pow_self (by decide)
  have hq : n < 4^n := Nat.lt_pow_self (by decide)
  obtain ⟨i,l,u⟩ := Rank.before_cross 1 4 n (by omega) n (by omega)
  rw [one_mul] at l u
  have big : 84*K ≤ i := by
    by_contra! g
    have t := Nat.pow_le_pow_right (show 0<4 by decide) (show i+1 ≤ 84*K by omega)
    omega
  obtain ⟨a,d⟩ := estimate hr lo hi n
  have v := (hit_mono B u.le).trans (b _)
  have w := (hit_mono C u.le).trans (c _)
  rw [Nat.pow_succ] at v w
  have pos : 0<3^i := by positivity
  have e : 4*hit A n ≤ n+28*3^i := by omega
  have f := Nat.mul_le_mul_left K e
  rw [Nat.mul_add] at f
  have mult := Nat.mul_le_mul_right (3^i) (show 84*K≤ i+3 by omega)
  have h := mult.trans (decay3 i)
  have eq : 84*K*3^i=3*(K*(28*3^i)) := by ring
  have a' := Nat.mul_le_mul_left K (show n ≤ 4*hit A n + 3 by omega)
  rw [Nat.mul_add] at a'
  omega

theorem quarter {A B C : Set ℕ} {r : ℕ} (hr : r<4)
    (lo : Progress r ⊆ A) (hi : A ⊆ Progress r ∪ (B ∪ C))
    (b : Light B) (c : Light C) :
    Tendsto (ratio A) atTop (𝓝 (1/4)) := by
  rw [Metric.tendsto_nhds]
  intro ε p
  obtain ⟨K,kp,h⟩ := recip p
  refine eventually_atTop.mpr ⟨4^(84*K),fun n hn => ?_⟩
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr ((by positivity : 0 < 4^(84*K)).trans_le hn)
  obtain ⟨x,y⟩ := bands4 hr lo hi b c K n hn
  have X : K*(n:ℝ) ≤ K*(4*(hit A n:ℝ))+n := by exact_mod_cast x
  have Y : K*(4*(hit A n:ℝ)) ≤ K*(n:ℝ)+n := by exact_mod_cast y
  refine lt_of_le_of_lt ?_ h
  rw [Real.dist_eq,abs_le,ratio]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ np]
    rw [←neg_div]
    apply (mul_le_mul_iff_of_pos_left kp).mp
    have e : (K:ℝ)*(-1/K+1/4)*n = -(n:ℝ) + K*n/4 := by
      rw [mul_add,←mul_div_assoc,mul_neg,mul_one,neg_div,div_self kp.ne']
      ring
    rw [←mul_assoc,e]
    linarith only [X,np]
  · rw [sub_le_iff_le_add,div_le_iff₀ np]
    apply (mul_le_mul_iff_of_pos_left kp).mp
    have e : (K:ℝ)*(1/K+1/4)*n = (n:ℝ) + K*n/4 := by
      rw [mul_add,←mul_div_assoc,mul_one,div_self kp.ne']
      ring
    rw [←mul_assoc,e]
    linarith only [Y,np]

#print axioms prog_card
#print axioms estimate
#print axioms decay3
#print axioms bands4
#print axioms quarter
end
end TP01.Witness
