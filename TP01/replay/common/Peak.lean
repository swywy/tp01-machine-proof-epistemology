/- TP01. An explicit integer criterion sufficient for upper density one. -/
import SignTransfer
set_option autoImplicit false
open Set Filter
namespace TP01.Common

def Peak (Y : Set ℕ) : Prop :=
  ∀ K N : ℕ, ∃ n : ℕ, N≤n ∧ K * miss Y n ≤ n

theorem peak_one {Y : Set ℕ} (peak : Peak Y) : limsup (ratio Y) atTop = 1 := by
  have up := ceiling_ratio Y (Eventually.of_forall (ratio_le Y))
  apply le_antisymm up
  by_contra! h
  let a := limsup (ratio Y) atTop
  have b : 0 < (1-a)/2 := half_pos (sub_pos.mpr h)
  obtain ⟨K,kp,small⟩ := recip b
  have bound : IsBoundedUnder (· ≤ ·) atTop (ratio Y) :=
    ⟨1,eventually_map.mpr (Eventually.of_forall (ratio_le Y))⟩
  have u : limsup (ratio Y) atTop < a+(1-a)/2 := lt_add_of_pos_right a b
  obtain ⟨N,q⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt u bound)
  obtain ⟨n,hn,l⟩ := peak K (max N 1)
  have np : 0<n := by omega
  have high : dist (ratio Y n) 1 < (1-a)/2 := by
    rw [dist_miss Y np]
    apply lt_of_le_of_lt _ small
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr np) kp,one_mul,mul_comm]
    exact_mod_cast l
  rw [Real.dist_eq,abs_lt] at high
  have t := q n (le_of_max_le_left hn)
  linarith only [high.1,t]

theorem peak_mono {X Y : Set ℕ} (sub : X ⊆ Y) (p : Peak X) : Peak Y := by
  intro K N
  obtain ⟨n,hn,h⟩ := p K N
  have l : hit X n ≤ hit Y n :=
    Set.ncard_le_ncard (fun _ g => ⟨sub g.1,g.2⟩) ((finite_Iio n).inter_of_right _)
  exact ⟨n,hn,(Nat.mul_le_mul_left _ (show miss Y n ≤ miss X n by unfold miss;omega)).trans h⟩

#print axioms peak_one
#print axioms peak_mono
end TP01.Common
