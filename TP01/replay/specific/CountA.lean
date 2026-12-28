/- Count the actual APN blocks up to their right endpoints. -/
import RepeatedA
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedA
noncomputable section
open Thin (cnt)

def quota (m : ℕ) := P (m+1)^4 / 2

theorem not_start (m : ℕ) : M m ∉ MyGoodSet := by
  rintro ⟨j,u,v,_,z,_⟩
  have g := M_increasing m
  have e := block_unique u v (le_refl (M m)) (by omega : M m < M (m+1))
  subst j
  rw [Nat.mod_eq_zero_of_dvd (K_dvd_M m)] at z
  omega

theorem step_lower (m N t : ℕ) (ht : t≤quota m) (hN : M m+t*P m ≤ N) :
    cnt MyGoodSet (M m) + t ≤ cnt MyGoodSet N := by
  let old := MyGoodSet ∩ Icc 1 (M m)
  let fresh := f_val m '' Iio t
  have inj : InjOn (f_val m) (Iio t) :=
    fun _ u _ v e => f_val_inj m ⟨Nat.zero_le _,lt_of_lt_of_le u ht⟩
      ⟨Nat.zero_le _,lt_of_lt_of_le v ht⟩ e
  have mid (i : ℕ) (e : i<t) : f_val m i ∈ MyGoodSet ∧ M m < f_val m i := by
    have b := f_val_in_good_set m i (lt_of_lt_of_le e ht)
    exact ⟨b.1,lt_of_le_of_ne b.2.1 fun y => not_start m (y.symm ▸ b.1)⟩
  have dj : Disjoint old fresh := by
    rw [Set.disjoint_left]
    rintro _ h ⟨i,e,rfl⟩
    exact (mid i e).2.not_ge h.2.2
  have inc : old ∪ fresh ⊆ MyGoodSet ∩ Icc 1 N := by
    rintro x (⟨u,d,e⟩|⟨i,h,rfl⟩)
    · exact ⟨u,d,by omega⟩
    · obtain ⟨u,v⟩ := mid i h
      refine ⟨u,by omega,?_⟩
      have y := Nat.mul_le_mul_right (P m) (show i+1 ≤ t from h)
      rw [add_mul,one_mul] at y
      have z := x_val_lt_P m
      unfold f_val
      omega
  have b := Set.ncard_le_ncard inc ((finite_Icc _ _).inter_of_right _)
  rw [Set.ncard_union_eq dj ((finite_Icc _ _).inter_of_right _) ((finite_Iio _).image _),
      show fresh = _ from (rfl : fresh = f_val m '' Iio t),Set.ncard_image_of_injOn inj,
      Nat.ncard_Iio] at b
  exact b

theorem step_upper (m : ℕ) :
    cnt MyGoodSet (M (m+1)) ≤ cnt MyGoodSet (M m) + quota m := by
  let fresh := MyGoodSet ∩ Ioo (M m) (M (m+1))
  have inc : MyGoodSet ∩ Icc 1 (M (m+1)) ⊆ (MyGoodSet ∩ Icc 1 (M m)) ∪ fresh := by
    rintro x ⟨v,g,t⟩
    rcases le_or_gt x (M m) with z|z
    · exact .inl ⟨v,g,z⟩
    · exact .inr ⟨v,z,lt_of_le_of_ne t (fun e => not_start _ (e ▸ v))⟩
  have upper : fresh.ncard ≤ (Iio (quota m)).ncard := by
    have identify : ∀ x ∈ fresh, g_block x = m := by
      rintro x ⟨u,v,w⟩
      obtain ⟨j,a,b,_⟩ := u
      exact (block_unique a b (g_block_spec ⟨m,v.le,w⟩).1
        (g_block_spec ⟨m,v.le,w⟩).2).symm.trans (block_unique a b v.le w)
    refine ncard_le_ncard_of_injOn (fun x => (x-M m)/P m) ?_ ?_ (finite_Iio _)
    · rintro x ⟨⟨j,a,b,r,_⟩,v,w⟩
      have e := block_unique a b v.le w
      subst j
      apply (Nat.div_lt_iff_lt_mul (P_pos m)).mpr
      unfold quota
      omega
    · intro x a y b u
      apply g_val_inj a.1 b.1
      simp only [g_val,identify x a,identify y b,u]
  rw [Nat.ncard_Iio] at upper
  have f : ((MyGoodSet ∩ Icc 1 (M m)) ∪ fresh).Finite :=
    ((finite_Icc _ _).inter_of_right _).union ((finite_Ioo _ _).inter_of_right _)
  exact (Set.ncard_le_ncard inc f).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left upper _))

theorem step (m : ℕ) :
    cnt MyGoodSet (M (m+1)) = cnt MyGoodSet (M m) + quota m := by
  have u := f_val_bound m (quota m) le_rfl
  have v := M_increasing m
  exact (step_upper m).antisymm (step_lower m _ _ le_rfl (by omega))

#print axioms not_start
#print axioms step_lower
#print axioms step_upper
#print axioms step
end
end TP01.NamedA
