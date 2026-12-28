/-
TP01 W*. From an arbitrary desired sum, infer the selected label first.
A borrowed digit is allowed. Its cost is paid in the opposite-colour proof.
-/
import StageX
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Exact
noncomputable section

theorem choose_slot (k : ℕ) (c : Cfg k) (n : ℕ) :
    ∃ j ∈ c.1.val, ∃ u ∈ Seven.shift (level k), ∃ x < D0 k,
      n ≡ (mParam k+j.val)*D0 k+(u*D0 k+x) [MOD PParam k] := by
  let z := (n%PParam k)/D0 k
  let x := (n%PParam k)%D0 k
  have zm : z < mParam k := by
    apply (Nat.div_lt_iff_lt_mul (d_pos k)).mpr
    exact Nat.mod_lt n (p_pos k)
  have xx : x<D0 k := Nat.mod_lt _ (d_pos k)
  obtain ⟨j,hj,u,hu,h⟩ := c.1.property ⟨z,zm⟩
  change (j.val + u)%mParam k = z at h
  have zq : n ≡ z*D0 k+x [MOD PParam k] := by
    have e : z*D0 k + x = n%PParam k := by rw [mul_comm];exact Nat.div_add_mod _ _
    rw [e]
    exact (Nat.mod_mod _ _).symm
  have t : mParam k+j.val+u ≡ z [MOD mParam k] := by
    change (mParam k+j.val+u)%mParam k=z%mParam k
    rw [add_assoc,add_comm (mParam k),Nat.add_mod_right,h,Nat.mod_eq_of_lt zm]
  refine ⟨j,hj,u,hu,x,xx,?_⟩
  rw [←add_assoc,←add_mul]
  exact zq.trans ((t.mul_right' (D0 k)).add_right x).symm

theorem fit {k w b u x : ℕ} (j : Fin (mParam k))
    (hu : u ∈ Seven.shift (level k)) (hx : x<D0 k) (hb : b<D0 k)
    (pos : (mParam k+j.val)*D0 k+b+w ≡
      (mParam k+j.val)*D0 k+(u*D0 k+x) [MOD PParam k]) : Slot k w := by
  rw [add_assoc,add_comm b] at pos
  have c := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) pos
  have um : u < mParam k := Seven.inside hu
  have l := Nat.mul_le_mul_right (D0 k) (show u+1 ≤ mParam k from um)
  rw [add_mul,one_mul] at l
  have lt : u*D0 k+x < PParam k := by unfold PParam; omega
  exact ⟨u,hu,b,x,hb,hx,Eq.trans c (Nat.mod_eq_of_lt lt)⟩

theorem make_sum {k n : ℕ} (r : Fin (RParam k))
    (lo : NScale k r.val ≤ n) (hi : n < NScale k (r.val+1)) :
    n ∈ CounterexampleA + CounterexampleA := by
  let c := getCfg k r
  obtain ⟨j,hj,u,hu,x,hx,pos⟩ := choose_slot k c n
  let v : Fin (mParam k) := ⟨linForm k c n % mParam k,Nat.mod_lt _ (m_pos k)⟩
  let h := hub k j (c.2 j v)
  let w := n-h
  obtain ⟨bt,_,b⟩ := hub_bounds k j (c.2 j v)
  change h < 2*PParam k at b
  have a := start_le k r.val
  have sc := scale_chain k
  have he : h+w=n := Nat.add_sub_of_le (by omega)
  have hw : w ∈ Wk k r := by
    refine ⟨by omega,by omega,?_,?_⟩
    · apply fit j hu hx (show BParam k ^ coordIdx k j (c.2 j v) < D0 k by omega)
      change h + w ≡ _ [MOD PParam k]
      rwa [he]
    · intro clean
      have t := linForm_hub_add c j (c.2 j v) clean
      rw [coeffPair_apply c j hj] at t
      change linForm k c (h+w) = linForm k c w + v.val at t
      rw [he] at t
      have q : linForm k c w + v.val ≡ 0 + v.val [MOD mParam k] := by
        rw [← t,zero_add]
        exact (Nat.mod_eq_of_lt v.isLt).symm
      exact Eq.trans (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) q) (Nat.zero_mod _)
  exact Set.mem_add.mpr ⟨h,hub_mem k _ _,w,W_mem hw,he⟩

theorem whole : CounterexampleA + CounterexampleA = (Set.univ : Set ℕ) := by
  apply Set.eq_univ_of_forall
  intro n
  by_cases small : n < 16
  · exact Set.mem_add.mpr ⟨0,base_mem,n,Or.inl small,zero_add _⟩
  obtain ⟨k,_,lo,hi⟩ := exists_step_interval (f:=M_end) (n+1)
    (show M_end 0 ≤ n from (show 16≤n by omega)) (M_end_strictMono.id_le (n+1))
  by_cases left : n < N0 k
  · exact transition lo left
  rw [M_end_succ] at hi
  obtain ⟨r,hr,a,b⟩ := exists_step_interval (f:=NScale k) (RParam k)
    (show NScale k 0 ≤ n from (show N0 k ≤ n by omega)) hi
  exact make_sum ⟨r,hr⟩ a b

#print axioms choose_slot
#print axioms fit
#print axioms make_sum
#print axioms whole
end
end TP01.Exact
