/- TP01. General bridge, used again in the separate replay of #26. -/
import Frequency
-- BEGIN BRIDGE
set_option autoImplicit false
open Set Filter
open scoped Classical
namespace TP01.Replay

theorem from_all_counts (S : Set ℕ) (c : ℝ)
    (h : ∀ n : ℕ, (((Finset.Icc 1 n).filter (· ∈ S)).card : ℝ) ≤ n*c) :
    limsup (fun n : ℕ => ((S ∩ Iio n).ncard : ℝ) / n) atTop ≤ c := by
  let u := fun n : ℕ => ((S ∩ Iio n).ncard : ℝ) / n
  have pos : ∀ n, 0 ≤ u n := by intro n; unfold u; positivity
  have counts : ∀ n : ℕ, ((S ∩ Iio n).ncard : ℝ) ≤ n*c+1 := by
    intro n
    let B := (Finset.Icc 1 n).filter (· ∈ S)
    have incl : S ∩ Iio n ⊆ insert 0 (B : Set ℕ) := by
      intro x hx
      have hxn : x<n := hx.2
      by_cases e : x=0
      · exact .inl e
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hx.1⟩)
    have l := Set.ncard_le_ncard incl ((B.finite_toSet).insert 0)
    have e := l.trans (Set.ncard_insert_le 0 (B : Set ℕ))
    rw [Set.ncard_coe_finset] at e
    have z : ((S ∩ Iio n).ncard : ℝ) ≤ (B.card : ℝ)+1 := by exact_mod_cast e
    exact z.trans (add_le_add_left (h n) 1)
  change limsup u atTop ≤ c
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨K,hk⟩ := exists_nat_gt (1/ε)
  have kp := lt_trans (by positivity : (0:ℝ)<1/ε) hk
  rw [limsup_eq]
  refine csInf_le ⟨0,fun _ hx => (pos _).trans hx.exists.choose_spec⟩ ?_
  apply eventually_atTop.mpr
  refine ⟨K,fun n hn => ?_⟩
  have kn : (K : ℝ) ≤ n := by exact_mod_cast hn
  have np := lt_of_lt_of_le kp kn
  have small := (div_lt_iff₀ hp).mp (hk.trans_le kn)
  unfold u
  rw [div_le_iff₀ np,add_mul,mul_comm c,mul_comm ε]
  exact (counts n).trans (add_le_add_right small.le _)

end TP01.Replay
-- END BRIDGE
#print axioms TP01.Replay.from_all_counts
