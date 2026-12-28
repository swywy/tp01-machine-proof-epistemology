/-
TP01. Consequences stated without the repository abbreviations.
The same A works for both density readings and for bounded gaps.
-/
import ExactX
set_option autoImplicit false
open Set Filter
open scoped Pointwise Topology
namespace TP01.Exact
open TP01.Common

def bounded_gaps (Y : Set ℕ) : Prop := ∃ p : ℕ, ∀ n : ℕ, (Y ∩ Icc n (n+p)).Nonempty

def natural_pos (Y : Set ℕ) : Prop := ∃ a : ℝ, 0<a ∧ Tendsto (ratio Y) atTop (𝓝 a)

theorem gaps_positive {Y : Set ℕ} (g : bounded_gaps Y) : Positive Y := by
  obtain ⟨p,h⟩ := g
  have many : ∀ j : ℕ, j≤hit Y (j*(p+1)) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨x,hx,a,b⟩ := h (j*(p+1))
      have y : hit Y (j*(p+1))+({x}:Finset ℕ).card ≤ hit Y ((j+1)*(p+1)) := by
        apply hit_extra (by rw [add_mul,one_mul];omega)
        intro z hz
        rw [Finset.mem_singleton] at hz
        exact ⟨hz.symm ▸ hx,by omega,by rw [add_mul j 1,one_mul];omega⟩
      rw [Finset.card_singleton] at y
      omega
  refine ⟨2*(p+1),p+1,fun n hn => ?_⟩
  let q := n/(p+1)
  have lo : 1 ≤ q := Nat.div_pos hn (by omega)
  have e : q ≤ hit Y n := (many q).trans (hit_mono Y (Nat.div_mul_le_self _ _))
  have less : n < (q+1)*(p+1) := (Nat.div_lt_iff_lt_mul (by omega : 0<p+1)).mp
    (show q<q+1 by omega)
  exact less.le.trans ((Nat.mul_le_mul_right (p+1) (show q+1≤2*hit Y n by omega)).trans_eq
    (by ring))

theorem univ_full : Full Set.univ := by
  refine fun K => ⟨0,fun n _ => ?_⟩
  have e : (Iio n : Set ℕ) = (Finset.range n : Set ℕ) := Set.ext fun _ => Finset.mem_range.symm
  rw [miss,hit,Set.univ_inter,e,Set.ncard_coe_finset,Finset.card_range,Nat.sub_self,mul_zero]
  omega

theorem univ_limit : Tendsto (ratio Set.univ) atTop (𝓝 1) := (full_iff _).mp univ_full

theorem simultaneous :
    ∃ A : Set ℕ, A + A = Set.univ ∧ natural_pos (A+A) ∧ 0 < liminf (ratio (A+A)) atTop ∧
      ∀ T O : Set ℕ, A = T ∪ O → Disjoint T O →
        (¬ (natural_pos (T+T) ∧ natural_pos (O+O))) ∧
        (¬ (0 < liminf (ratio (T+T)) atTop ∧ 0 < liminf (ratio (O+O)) atTop)) ∧
        (¬ (bounded_gaps (T+T) ∧ bounded_gaps (O+O))) := by
  have pos : natural_pos (CounterexampleA+CounterexampleA) := by
    rw [whole]
    exact ⟨1,one_pos,univ_limit⟩
  refine ⟨CounterexampleA,whole,pos,?_,fun T O e d => ?_⟩
  · rw [whole]
    exact pos_limit one_pos univ_limit
  · have t : T ⊆ CounterexampleA := e.symm ▸ Set.subset_union_left
    have o : O ⊆ CounterexampleA := e.symm ▸ Set.subset_union_right
    have c := incompatible t o d
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟨a,ha,h⟩,⟨b,hb,g⟩⟩
      exact c ⟨(positive_iff _).mpr (pos_limit ha h),(positive_iff _).mpr (pos_limit hb g)⟩
    · rintro ⟨h,g⟩
      exact c ⟨(positive_iff _).mpr h,(positive_iff _).mpr g⟩
    · rintro ⟨h,g⟩
      exact c ⟨gaps_positive h,gaps_positive g⟩

#print axioms gaps_positive
#print axioms univ_full
#print axioms univ_limit
#print axioms simultaneous
end TP01.Exact
