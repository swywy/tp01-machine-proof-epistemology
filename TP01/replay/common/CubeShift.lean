/- TP-01 W. Small sets of ordinary cyclic shifts implement bit changes. -/
import CubeBase
set_option autoImplicit false
namespace TP01.Cube
open Finset

def shifts (m : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => {0}
  | _+1, 0 => {0}
  | n+1, k+1 =>
    shifts m n (k+1) ∪
     ((shifts m n k).image (fun u => (u+2^n)%m) ∪
      (shifts m n k).image (fun u => (u+(m-2^n))%m))

theorem zero_mem (m n k : ℕ) : 0 ∈ shifts m n k := by
  induction n generalizing k with
  | zero => simp [shifts]
  | succ n ih =>
    cases k with
    | zero => simp [shifts]
    | succ k => exact mem_union_left _ (ih _)

theorem shift_lt {m : ℕ} (hm : 0<m) (n k : ℕ) : shifts m n k ⊆ range m := by
  induction n generalizing k with
  | zero => simp [shifts, hm]
  | succ n ih =>
    cases k with
    | zero => simp [shifts, hm]
    | succ k =>
      intro x hx
      rw [shifts, mem_union, mem_union] at hx
      rcases hx with h | h | h
      · exact ih _ h
      · obtain ⟨_,_,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (Nat.mod_lt _ hm)
      · obtain ⟨_,_,rfl⟩ := mem_image.mp h
        exact mem_range.mpr (Nat.mod_lt _ hm)

theorem card_bound (m n k : ℕ) : (shifts m n k).card*16^n ≤ 16^k*18^n := by
  induction n generalizing k with
  | zero =>
    simp only [shifts, card_singleton, pow_zero, mul_one]
    exact Nat.one_le_pow _ _ (by decide)
  | succ n ih =>
    cases k with
    | zero =>
      simp only [shifts, card_singleton, one_mul, pow_zero]
      exact Nat.pow_le_pow_left (by decide) _
    | succ k =>
      let A := shifts m n (k+1)
      let B := shifts m n k
      have sc : (shifts m (n+1) (k+1)).card≤A.card+B.card+B.card := by
        rw [shifts,add_assoc]
        exact (card_union_le _ _).trans <| Nat.add_le_add_left
          ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _
      have x := ih (k+1)
      have y := ih k
      rw [pow_succ] at x
      dsimp [A,B] at sc
      rw [pow_succ,pow_succ,pow_succ]
      linarith only [x,y,Nat.mul_le_mul_right (16^n) sc]

theorem sparse (k m : ℕ) : (shifts m (32*k) k).card ≤ 2^(12*k) := by
  have a := card_bound m (32*k) k
  have b : 16^k*18^(32*k) ≤ 2^(12*k)*16^(32*k) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_of_mul_le_mul_right (a.trans b) (by positivity)

private theorem lift {m n k x y : ℕ} (u : ℕ) (h : u ∈ shifts m n k)
    (e : y + u ≡ x [MOD m]) : ∃ a ∈ shifts m (n+1) k, y + a ≡ x [MOD m] := by
  refine ⟨u,?_,e⟩
  cases k with
  | succ k => exact mem_union_left _ h
  | zero =>
    cases n <;> simpa [shifts] using h

private theorem with_pos {m n k x y : ℕ} (u : ℕ)
    (h : u ∈ shifts m n k) (e : y + u ≡ x [MOD m]) :
    ∃ a ∈ shifts m (n+1) (k+1), y + a ≡ 2^n+x [MOD m] := by
  refine ⟨(u+2^n)%m,mem_union_right _ <| mem_union_left _ <|
    mem_image.mpr ⟨u,h,rfl⟩,?_⟩
  calc
    _ ≡ y+(u+2^n) [MOD m] := Nat.ModEq.add (Nat.ModEq.refl _) (Nat.mod_modEq _ _)
    _ = (y+u)+2^n := (add_assoc _ _ _).symm
    _ ≡ x+2^n [MOD m] := e.add_right _
    _ = 2^n+x := add_comm _ _

private theorem with_neg {m n k x y : ℕ} (hm : 2^n≤m) (u : ℕ)
    (h : u ∈ shifts m n k) (e : y + u ≡ x [MOD m]) :
    ∃ a ∈ shifts m (n+1) (k+1), (2^n+y) + a ≡ x [MOD m] := by
  refine ⟨(u+(m-2^n))%m,mem_union_right _ <| mem_union_right _ <|
    mem_image.mpr ⟨u,h,rfl⟩,?_⟩
  calc
    _ ≡ 2^n+y+(u+(m-2^n)) [MOD m] :=
      Nat.ModEq.add (Nat.ModEq.refl _) (Nat.mod_modEq _ _)
    _ = m+(y+u) := by omega
    _ ≡ x [MOD m] := Nat.modulus_add_modEq_iff.mpr e

theorem realize {m n k x y : ℕ} (hm : 2^n≤m) (hx : x<2^n) (hy : y<2^n)
    (h : ham n x y ≤ k) : ∃ u ∈ shifts m n k, y + u ≡ x [MOD m] := by
  induction n generalizing k x y with
  | zero =>
    rw [pow_zero] at hx hy
    exact ⟨0,zero_mem _ _ _, (by rw [show y+0=x by omega])⟩
  | succ n ih =>
    have hn : 2^n≤m := by rw [pow_succ] at hm; omega
    rw [pow_succ] at hx hy
    rcases lt_or_ge x (2^n) with a|a <;> rcases lt_or_ge y (2^n) with b|b
    · rw [(block a b).1] at h
      obtain ⟨u,hu,e⟩ := ih hn a b h
      exact lift u hu e
    · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le b
      have by' : y<2^n := by omega
      rw [(block a by').2.2.2] at h
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨u,hu,e⟩ := ih hn a by' (Nat.le_of_succ_le_succ h)
        exact with_neg hn u hu e
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le a
      have ax : x<2^n := by omega
      rw [(block ax b).2.2.1] at h
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨u,hu,e⟩ := ih hn ax b (Nat.le_of_succ_le_succ h)
        exact with_pos u hu e
    · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le a
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le b
      have ax : x<2^n := by omega
      have by' : y<2^n := by omega
      rw [(block ax by').2.1] at h
      obtain ⟨u,hu,e⟩ := ih hn ax by' h
      obtain ⟨v,hv,t⟩ := lift u hu e
      refine ⟨v,hv,?_⟩
      rw [add_assoc]
      exact t.add_left _

#print axioms zero_mem
#print axioms shift_lt
#print axioms card_bound
#print axioms sparse
#print axioms realize
end TP01.Cube
