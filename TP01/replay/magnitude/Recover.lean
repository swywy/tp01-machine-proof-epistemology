/- A diagonal reading of a full power table. For 0<p≤1 and m≥2,
choose c(m,p) so m^(1-c) = p sqrt(m). Monotonicity makes the
whole tail check safe. This recovers every tail in the amplitude
interval (0,1], and the ordinary eventual positive bound. -/
import Dual
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section

def exponentAt (p : ℝ) (m : ℕ) : ℝ := 1/2 - Real.log p / Real.log (m:ℝ)
def retained (T : Tables) (p : ℝ) (N : ℕ) :=
  ∀ m≥N, T.2 (exponentAt p m) m
def canRead (T : Tables) := ∃ i N : ℕ, 2≤N ∧ retained T (d i) N
def escapes (A : Set ℕ) := Tendsto (rel A root) atTop atTop
def lowerFrom (A : Set ℕ) (p : ℝ) (N : ℕ) := ∀ n≥N, p ≤ rel A root n

theorem diagonal_term {m n : ℕ} (h : 2≤m) (t : m≤n) (p : ℝ) :
    weight (exponentAt p m) n =
    (n:ℝ)^(Real.log p / Real.log (m:ℝ)) * root n := by
  have z : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [weight,exponentAt,root,Real.sqrt_eq_rpow,←Real.rpow_add z,
      show 1-((1:ℝ)/2-Real.log p / Real.log (m:ℝ)) =
        Real.log p / Real.log (m:ℝ) + 1/2 by ring]

theorem calibration {p : ℝ} (hp : 0<p) {m : ℕ} (h : 2≤m) :
    (m:ℝ)^(Real.log p / Real.log (m:ℝ)) = p := by
  have a : (1:ℝ)<m := by exact_mod_cast h
  exact (Real.mul_log_eq_log_iff (one_pos.trans a) hp).mp
    (div_mul_cancel₀ _ (Real.log_pos a).ne')

theorem recover {p : ℝ} (hp : 0<p) (small : p≤1) (A : Set ℕ)
    {N : ℕ} (h : 2≤N) :
    lowerFrom A p N ↔ retained (table A) p N := by
  constructor
  · intro g m u n v
    have a : (1:ℝ)<m := by exact_mod_cast (h.trans u)
    have z := Strip.root_positive (show 0<n by omega)
    have r : Real.log p / Real.log (m:ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp.le small) (Real.log_pos a).le
    have b := Real.rpow_le_rpow_of_nonpos (one_pos.trans a) (Nat.cast_le.mpr v) r
    rw [calibration hp (h.trans u)] at b
    unfold meets
    rw [diagonal_term (h.trans u) v]
    exact (mul_le_mul_of_nonneg_right b z.le).trans ((le_div_iff₀ z).mp (g n (u.trans v)))
  · intro g n u
    have y : meets A (exponentAt p n) n := g n u n le_rfl
    unfold meets at y
    rw [diagonal_term (h.trans u) le_rfl,calibration hp (h.trans u)] at y
    exact (le_div_iff₀ (Strip.root_positive (show 0<n by omega))).mpr y

theorem exact_ample (A : Set ℕ) : ample A root ↔ canRead (table A) := by
  constructor
  · rintro ⟨p,u,h⟩
    obtain ⟨i,g⟩ := cofinal u
    obtain ⟨N,l⟩ := eventually_atTop.mp h
    have t := le_max_left 2 N
    exact ⟨i,_,t,(recover (dpos i) (dsmall _).le A t).mp
      (fun n v => g.le.trans (l n (le_of_max_le_right v)))⟩
  · rintro ⟨i,N,k,h⟩
    exact ⟨d i,dpos _,eventually_atTop.mpr ⟨N,(recover (dpos i) (dsmall _).le A k).mpr h⟩⟩

theorem one_bit (A : Set ℕ) :
    finitePos A root ↔ canRead (table A) ∧ ¬escapes A := by
  rw [fixed_iff,exact_ample]
  exact Iff.rfl

def withEscape (A : Set ℕ) := (table A, escapes A)

theorem datum_suffices {U : Set ℕ} : Height (more withEscape 0) 0 (second (U:=U)) := by
  rw [Height]
  intro A
  refine ⟨∅,fun B u _ => ?_⟩
  change finitePos A.1 root ↔ finitePos B.1 root
  have e : table A.1=table B.1 := congrArg Prod.fst u
  have t : escapes A.1=escapes B.1 := congrArg Prod.snd u
  rw [one_bit,one_bit,e,t]

theorem ample_zero {U : Set ℕ} :
    Height (more table 0) 0 (fun A : Domain U => ample A.1 root) := by
  rw [Height]
  intro A
  refine ⟨∅,fun B u _ => ?_⟩
  change ample A.1 root ↔ ample B.1 root
  rw [exact_ample,exact_ample,u]

#print axioms diagonal_term
#print axioms calibration
#print axioms recover
#print axioms exact_ample
#print axioms one_bit
#print axioms datum_suffices
#print axioms ample_zero
end
end TP01.Size
