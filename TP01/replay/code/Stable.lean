/- Finite edits preserve escape. A complete comparison table is
unchanged between any two nested sets if it agrees at the endpoints.
These lemmas need no assumption about computability. -/
import Dichotomy
set_option autoImplicit false
open Filter Set
namespace TP01.Scripts
open Thin Cubic Range Inquiry Size
noncomputable section
variable {A B X : Set ℕ}

theorem between (l : B ⊆ X) (u : X ⊆ A) (h : table B=table A) : table X=table A := by
  have e : ∀ c, largeFor c B=largeFor c A :=
    fun c => congrFun (congrArg Prod.fst h) c
  have g : ∀ c n, tail B c n=tail A c n :=
    fun c n => congrFun (congrFun (congrArg Prod.snd h) c) n
  refine Prod.ext (funext fun c => propext ⟨include_growth u,fun w => include_growth l ?_⟩)
    (funext fun c => funext fun n => propext ⟨?_,?_⟩)
  · exact Eq.mpr (e c) w
  · exact fun y m z => (y m z).trans (Nat.cast_le.mpr (cnt_mono u m))
  · intro y m z
    have k : tail B c n := Eq.mpr (g c n) y
    exact (k m z).trans (Nat.cast_le.mpr (cnt_mono l m))

theorem difference (g : ∀ᶠ k in atTop, k∈A → k∈B) :
    ∃ m, ∀ n, cnt A n ≤ cnt B n+m := by
  obtain ⟨m,h⟩ := eventually_atTop.mp g
  refine ⟨m,fun n => ?_⟩
  let S := (Finset.range m : Set ℕ)
  have incl : A ∩ Icc 1 n ⊆ (B ∩ Icc 1 n) ∪ S := by
    rintro k ⟨v,y⟩
    rcases lt_or_ge k m with z|z
    · exact .inr (Finset.mem_range.mpr z)
    · exact .inl ⟨h k z v,y⟩
  have f : ((B ∩ Icc 1 n) ∪ S).Finite :=
    ((Set.finite_Icc _ _).inter_of_right _).union (Finset.finite_toSet _)
  refine (Set.ncard_le_ncard incl f).trans ((Set.ncard_union_le _ _).trans_eq ?_)
  rw [show S.ncard=m by rw [show S=(Finset.range m : Set ℕ) by rfl,Set.ncard_coe_finset,
    Finset.card_range]]
  rfl

theorem transmit (g : ∀ᶠ k in atTop, k∈A → k∈B) (v : escapes A) : escapes B := by
  obtain ⟨m,h⟩ := difference g
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [v.eventually_ge_atTop (r+m),root_grows.eventually_ge_atTop 1] with n u w
  have b : 0<root n := lt_of_lt_of_le one_pos w
  have z := (le_div_iff₀ b).mp u
  have t := (Nat.cast_le (α:=ℝ)).mpr (h n)
  rw [Nat.cast_add] at t
  apply (le_div_iff₀ b).mpr
  linarith only [z,t,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) m)]

theorem stable (g : ∀ᶠ k in atTop, k∈A ↔ k∈B) (h : table A=table B) :
    finitePos A root ↔ finitePos B root := by
  have y : escapes A ↔ escapes B :=
    ⟨transmit (g.mono fun _ u => u.mp),transmit (g.mono fun _ u => u.mpr)⟩
  rw [one_bit,one_bit,h,y]

#print axioms between
#print axioms difference
#print axioms transmit
#print axioms stable
end
end TP01.Scripts
