/-
TP-01 W. A selected hub reads its own label from the ordinary sum.
This is where uniqueness, digit carries and cyclic slot carries interact.
-/
import RowsW
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Common
noncomputable section

def point (k p u y t : ℕ) := p*PParam k + u*D0 k + y*QParam k + t

theorem room {k y t : ℕ} (hy : y<bins k) (ht : t<QParam k) :
    y*QParam k + t < D0 k - QParam k := by
  have a := Nat.mul_le_mul_right (QParam k) (show y+1≤bins k from hy)
  have b := bins_eq k
  rw [add_mul,one_mul] at a b
  omega

theorem slot_space {k u x : ℕ} (hu : u ∈ shiftsW k) (hx : x<D0 k) :
    u*D0 k+x<PParam k := by
  have um : u < mParam k :=
    Finset.mem_range.mp (Cube.shift_lt (m_pos k) (32*(k+1)) (k+1) hu)
  have a := Nat.mul_le_mul_right (D0 k) (show u+1≤mParam k from um)
  rw [add_mul,one_mul] at a
  unfold PParam
  omega

theorem point_ok {k p u y t : ℕ} {r : Fin (RParam k)}
    (lower : NScale k r.val ≤ p*PParam k)
    (upper : (p+1)*PParam k ≤ NScale k (r.val+1))
    (hu : u ∈ shiftsW k) (hy : y<bins k) (ht : t ∈ baseWFinset k (getCfg k r)) :
    point k p u y t ∈ Wk k r := by
  obtain ⟨tq,dt,lt⟩ := mem_baseWFinset ht
  have hr := room hy tq
  have hs := slot_space hu (show y*QParam k+t < D0 k by omega)
  have d : QParam k ∣ p * PParam k + u*D0 k + y*QParam k :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right (q_dvd_P k) _)
                     (dvd_mul_of_dvd_right (QParam_dvd_D0 k) _))
            (dvd_mul_left _ _)
  rw [add_mul,one_mul] at upper
  unfold point
  refine ⟨by omega,by omega,⟨u,hu,_,hr,?_⟩,?_,?_⟩
  · rw [add_assoc,add_assoc,(mul_add_div_mod p hs).2]
  · intro s h
    rw [div_BParam_digit_add_mul_QParam d h]
    exact dt s h
  · rw [linForm_add_mul_QParam _ d]
    exact lt

theorem carry {k a j u z S T : ℕ}
    (lower : S + PParam k ≤ a*PParam k) (upper : (a+1)*PParam k ≤ T)
    (position : j+1+u=z ∨ j+1+u=mParam k+z) :
    ∃ p : ℕ, S≤p*PParam k ∧ (p+1)*PParam k ≤T ∧
      p*PParam k+(j+1+u)*D0 k=a*PParam k+z*D0 k := by
  rcases position with same | next
  · exact ⟨a,by omega,upper,by rw [same]⟩
  · cases a with
    | zero =>
      have := p_pos k
      rw [zero_mul] at lower
      omega
    | succ a =>
      refine ⟨a,?_,?_,?_⟩
      · rw [Nat.succ_mul] at lower
        omega
      · exact (Nat.mul_le_mul_right (PParam k) (show a+1≤a+1+1 by omega)).trans upper
      · rw [next,Nat.succ_mul]
        unfold PParam
        ring

abbrev Triple (k : ℕ) := Fin (mParam k) × ℕ × ℕ

def batch (k : ℕ) (r : Fin (RParam k)) : Finset (Triple k) :=
  Finset.univ ×ˢ (Finset.range (bins k) ×ˢ baseWFinset k (getCfg k r))

def emit (k : ℕ) (r : Fin (RParam k)) (p u : ℕ) (i : Fin (qParam k)) (x : Triple k) :=
  hub k ((getCfg k r).1 i) ((getCfg k r).2 i x.1) + point k p u x.2.1 x.2.2

theorem member {k : ℕ} {r : Fin (RParam k)} {x : Triple k} (hx : x ∈ batch k r) :
    x.2.1 < bins k ∧ x.2.2 ∈ baseWFinset k (getCfg k r) := by
  simpa only [batch,Finset.mem_product,Finset.mem_univ,true_and,Finset.mem_range] using hx

theorem read_label {k p u : ℕ} {r : Fin (RParam k)}
    (lower : NScale k r.val ≤ p*PParam k)
    (upper : (p+1)*PParam k ≤ NScale k (r.val+1)) (hu : u ∈ shiftsW k)
    (i : Fin (qParam k)) {x : Triple k} (hx : x ∈ batch k r) :
    linForm k (getCfg k r) (emit k r p u i x) % mParam k=x.1.val := by
  have h := point_ok lower upper hu (member hx).1 (member hx).2
  rw [emit, linForm_hub_add _ _ _ h.2.2.2.1, coeffPair_apply,
      Nat.add_mod, h.2.2.2.2, zero_add,Nat.mod_eq_of_lt x.1.isLt,
      Nat.mod_eq_of_lt x.1.isLt]

theorem emit_inj {k p u : ℕ} {r : Fin (RParam k)}
    (lower : NScale k r.val ≤ p*PParam k)
    (upper : (p+1)*PParam k ≤ NScale k (r.val+1)) (hu : u ∈ shiftsW k)
    (i : Fin (qParam k)) : Set.InjOn (emit k r p u i) (batch k r : Set (Triple k)) := by
  intro x hx y hy e
  have he : x.1=y.1 := by
    apply Fin.ext
    rw [← read_label lower upper hu i hx, ← read_label lower upper hu i hy, e]
  obtain ⟨tx,_,_⟩ := mem_baseWFinset (member hx).2
  obtain ⟨ty,_,_⟩ := mem_baseWFinset (member hy).2
  unfold emit at e
  rw [he] at e
  have e₁ := Nat.add_left_cancel e
  unfold point at e₁
  have t : x.2.1*QParam k+x.2.2=y.2.1*QParam k+y.2.2 := by omega
  have a : x.2.1=y.2.1 :=
    (mul_add_div_mod x.2.1 tx).1.symm.trans
      ((congrArg (fun n => n / QParam k) t).trans (mul_add_div_mod y.2.1 ty).1)
  rw [a] at t
  exact Prod.ext he (Prod.ext a (Nat.add_left_cancel t))

theorem emit_bounds {k p u a z : ℕ} {r : Fin (RParam k)} {i : Fin (qParam k)}
    (whereAt : p*PParam k+(((getCfg k r).1 i).val+1+u)*D0 k=a*PParam k+z*D0 k)
    {x : Triple k} (hx : x ∈ batch k r) :
    a*PParam k+z*D0 k ≤ emit k r p u i x ∧
    emit k r p u i x < a*PParam k+(z+1)*D0 k := by
  have b := (hub_bounds k ((getCfg k r).1 i) ((getCfg k r).2 i x.1)).1
  have e := room (member hx).1 (mem_baseWFinset (member hx).2).1
  rw [add_mul] at whereAt
  unfold emit point hub
  rw [add_mul z 1, one_mul]
  omega

theorem fill_slot {k a z : ℕ} {r : Fin (RParam k)}
    (lo : NScale k r.val + PParam k ≤ a*PParam k)
    (hi : (a+1)*PParam k ≤ NScale k (r.val+1))
    (hz : z ∈ slots (getCfg k r)) :
    hit sums (a*PParam k+z*D0 k)+perSlot (getCfg k r) ≤
      hit sums (a*PParam k+(z+1)*D0 k) := by
  obtain ⟨i,u,hu,hpos⟩ := slot_data hz
  obtain ⟨p,lower,upper,whereAt⟩ := carry lo hi hpos
  let F := (batch k r).image (emit k r p u i)
  have card : F.card=perSlot (getCfg k r) := by
    rw [show F = _ from rfl, Finset.card_image_of_injOn (emit_inj lower upper hu i)]
    simp [batch,perSlot]
  rw [← card]
  apply hit_extra (by rw [add_mul,one_mul]; omega)
  intro b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
  have hw := point_ok lower upper hu (member hx).1 (member hx).2
  exact ⟨Set.add_mem_add (hub_mem k _ _) (W_mem hw),emit_bounds whereAt hx⟩

theorem fill_period {k a : ℕ} {r : Fin (RParam k)}
    (lo : NScale k r.val + PParam k ≤ a*PParam k)
    (hi : (a+1)*PParam k ≤ NScale k (r.val+1)) :
    (k+1)*miss sums ((a+1)*PParam k) ≤ (k+1)*miss sums (a*PParam k) + 18*PParam k := by
  let c := getCfg k r
  have h := aligned (Y:=sums) (a*PParam k) (D0 k) (perSlot c) (mParam k) (slots c)
    (slots_sub c) (fun _ hz => fill_slot lo hi hz)
  rw [show a*PParam k+mParam k*D0 k=(a+1)*PParam k from
    (by rw [add_mul,one_mul];rfl)] at h
  have d := period_loss c
  have h₁ := hit_le sums (a*PParam k)
  have h₂ := hit_le sums ((a+1)*PParam k)
  unfold miss
  rw [Nat.mul_sub, Nat.mul_sub]
  have hh := Nat.mul_le_mul_left (k+1) h
  have v₁ := Nat.mul_le_mul_left (k+1) h₁
  have v₂ := Nat.mul_le_mul_left (k+1) h₂
  have line : (k+1)*((a+1)*PParam k)+(k+1)*hit sums (a*PParam k) ≤
      (k+1)*(a*PParam k)+18*PParam k+(k+1)*hit sums ((a+1)*PParam k) := by
    linarith only [hh,d]
  omega

#print axioms point_ok
#print axioms carry
#print axioms read_label
#print axioms emit_inj
#print axioms emit_bounds
#print axioms fill_slot
#print axioms fill_period
end
end TP01.Common
