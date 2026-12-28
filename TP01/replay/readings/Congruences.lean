/- Residue 2 as well as residue 1 is allowed on later blocks.
Every chosen modulus is >4. Thus any divisibility with a smaller
divisor can take place only inside a single branch. -/
import Sites
set_option autoImplicit false
open Set Filter
namespace TP01.Reading.Layout
open Thin Cubic Range
noncomputable section
open scoped Classical
variable (T : Layout) (H : Bits) {i j k a b d : ℕ} {r s t : Bool}

theorem key_pos (i : ℕ) (r : Bool) : 0 < key i r := by
  cases r <;> simp [key,mark,heightN]

theorem key_eq (u : key i r = key j s) : i=j ∧ r=s := by
  cases r <;> cases s <;> simp [key,mark,heightN] at * <;> omega

theorem order (u : a∈T.branch H i r) (w : b∈T.branch H j s)
    (l : key i r < key j s) : a<b := by
  have e : i≤j := by
    cases r <;> cases s <;> simp [key,mark,heightN] at l <;> omega
  rcases eq_or_lt_of_le e with rfl|g
  · have f : r=false ∧ s=true := by
      cases r <;> cases s <;> simp [key,mark,heightN] at *
    obtain ⟨rfl,rfl⟩ := f
    have y := T.box i a u
    simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff] at w
    have z := T.ybounds H i
    have x := T.place i
    have c := bpos i
    omega
  · have x := T.package H _ _ u
    have y := T.package H _ _ w
    have z := spread g
    omega

theorem on_key (u : a∈T.branch H i r) : a % T.p (key i r)=0 := by
  cases r
  · exact T.at_D _ _ u
  · simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff] at u
    rcases u with rfl|rfl
    · exact T.at_x i
    · change T.y H i % T.p (heightN i)=0
      unfold y
      split
      · simp [Nat.mul_mod,T.at_x]
      · rw [Nat.add_mod,T.at_x,T.step_zero i _ le_rfl]
        simp

theorem later (u : a∈T.branch H j s) (v : key i r < key j s) :
    a % T.p (key i r)=1 ∨ a % T.p (key i r)=2 := by
  cases s
  · exact .inl (T.prior_D j a u _ v)
  · have b := T.gt _ (key_pos i r)
    have t := T.prior_x j _ v
    simp only [branch,if_true,stub,Set.mem_insert_iff,Set.mem_singleton_iff] at u
    rcases u with rfl|rfl
    · exact .inl t
    · unfold y
      split
      · right
        rw [two_mul,Nat.add_mod,t,show 1+1=2 by decide,Nat.mod_eq_of_lt (by omega)]
      · left
        rw [Nat.add_mod,t,T.step_zero j _ (show key i r < heightN j from v).le,
          add_zero,Nat.mod_eq_of_lt (by omega)]

theorem stay (u : a∈T.branch H i r) (v : b∈T.branch H j s)
    (w : d∈T.branch H k t) (l : a<b) (g : a<d) (z : a∣b+d) :
    b∈T.branch H i r ∧ d∈T.branch H i r := by
  have h : key i r ≤ key j s := le_of_not_gt fun h => (T.order H v u h).not_gt l
  have q : key i r ≤ key k t := le_of_not_gt fun q => (T.order H w u q).not_gt g
  let m := T.p (key i r)
  have m0 : 4<m := T.gt _ (key_pos i r)
  have p : (b%m+d%m)%m=0 := (Nat.add_mod b d m).symm.trans
    (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero (T.on_key H u)).trans z))
  have cases_at : ∀ {j b s}, b∈T.branch H j s → key i r ≤ key j s →
      (b%m=0 ∧ b∈T.branch H i r) ∨ b%m=1 ∨ b%m=2 := by
    intro j b s f h'
    rcases eq_or_lt_of_le h' with e|e
    · obtain ⟨rfl,rfl⟩ := key_eq e
      exact .inl ⟨T.on_key H f,f⟩
    · exact .inr (T.later H f e)
  have a1 := cases_at v h
  have a2 := cases_at w q
  have e : b%m+d%m=0 := (Nat.mod_eq_of_lt (by omega : b%m+d%m<m)).symm.trans p
  exact ⟨(a1.resolve_right (by omega)).2,(a2.resolve_right (by omega)).2⟩

#print axioms key_eq
#print axioms order
#print axioms on_key
#print axioms later
#print axioms stay
end
end TP01.Reading.Layout
