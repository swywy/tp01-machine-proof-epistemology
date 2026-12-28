/-
TP-01 125. Explicit finite translates and two-sided prefix bounds.
No statement about actual density of this particular set is used.
-/
import Powers125
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finite.Prod
set_option autoImplicit false
open Set
open scoped Pointwise
namespace TP01.Powers125
open Gap Common

def low (b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 => low b s ∪ (low b s).image (fun x => x+b^s)

theorem card_low (b s : ℕ) : (low b s).card ≤ 2^s := by
  induction s with
  | zero => simp [low]
  | succ s ih =>
    rw [low,pow_succ]
    apply (Finset.card_union_le _ _).trans
    have a : ((low b s).image (fun x => x+b^s)).card ≤ (low b s).card :=
      Finset.card_image_le
    omega

theorem cut {b x s : ℕ} (p : Powers b s x) :
    Powers b (s+1) x ∨ ∃ y, Powers b (s+1) y ∧ x=y+b^s := by
  cases p with
  | nil s => exact .inl (.nil _)
  | @put i s y le q =>
    by_cases e : i=s
    · subst i
      exact .inr ⟨y,q,add_comm _ _⟩
    · exact .inl (.put (by omega) q)

theorem translate (b x s : ℕ) :
    Powers b 0 x ↔ ∃ a ∈ low b s, ∃ y, Powers b s y ∧ x=y+a := by
  induction s with
  | zero => simp [low]
  | succ s ih =>
    rw [ih,low]
    constructor
    · rintro ⟨a,h,y,p,rfl⟩
      rcases cut p with u|⟨t,q,rfl⟩
      · exact ⟨a,Finset.mem_union_left _ h,y,u,rfl⟩
      · exact ⟨a+b^s,Finset.mem_union_right _ (Finset.mem_image_of_mem _ h),
               t,q,by omega⟩
    · rintro ⟨a,ha,y,h,rfl⟩
      rcases Finset.mem_union.mp ha with keep|new
      · exact ⟨a,keep,y,powers_weaken h (by omega),rfl⟩
      · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp new
        exact ⟨r,hr,b^s+y,.put le_rfl h,by omega⟩

def deltas (s : ℕ) : Finset ℕ :=
  (low 3 s ×ˢ low 4 s).image (fun p => p.1+p.2)

def S (s : ℕ) : Set ℕ := {n | Gap.sums s n}

theorem card_deltas (s : ℕ) : (deltas s).card ≤ 4^s := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product]
  have h := Nat.mul_le_mul (card_low 3 s) (card_low 4 s)
  rwa [← mul_pow,show (2:ℕ)*2=4 by decide] at h

theorem exact_translate (s : ℕ) : S 0 = S s + (deltas s : Set ℕ) := by
  ext n
  rw [Set.mem_add]
  change Gap.sums 0 n ↔ _
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨a,ha,u,hu,rfl⟩ := (translate _ _ s).mp hx
    obtain ⟨b,hb,v,hv,rfl⟩ := (translate _ _ s).mp hy
    have e : a+b ∈ deltas s :=
      Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
    exact ⟨u+v,⟨u,v,hu,hv,rfl⟩,a+b,e,by omega⟩
  · rintro ⟨z,⟨u,v,hu,hv,rfl⟩,w,h,rfl⟩
    obtain ⟨⟨a,b⟩,pair,rfl⟩ := Finset.mem_image.mp (show w ∈ deltas s from h)
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp pair
    exact ⟨u+a,v+b,(translate _ _ s).mpr ⟨a,ha,u,hu,rfl⟩,
      (translate _ _ s).mpr ⟨b,hb,v,hv,rfl⟩,by dsimp;omega⟩

theorem add_finite_hit (X : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    hit (X+(F:Set ℕ)) n ≤ F.card * hit X n := by
  let t := (F : Set ℕ) ×ˢ (X ∩ Iio n)
  let plus := fun p : ℕ × ℕ => p.2+p.1
  have f : t.Finite := Set.Finite.prod F.finite_toSet ((finite_Iio n).inter_of_right _)
  have sub : (X+(F:Set ℕ)) ∩ Iio n ⊆ plus '' t := by
    rintro z ⟨h,lo⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp h
    refine ⟨(y,x),⟨hy,hx,?_⟩,rfl⟩
    exact lt_of_le_of_lt (Nat.le_add_right x y) lo
  apply ((Set.ncard_le_ncard sub (f.image plus)).trans (Set.ncard_image_le f)).trans_eq
  rw [show t = (F : Set ℕ) ×ˢ (X ∩ Iio n) from rfl,Set.ncard_prod,Set.ncard_coe_finset]
  rfl

theorem sandwich (s n : ℕ) :
    hit (S s) n ≤ hit (S 0) n ∧ hit (S 0) n ≤ 4^s * hit (S s) n := by
  constructor
  · exact Set.ncard_le_ncard (fun x hx => ⟨included s x hx.1,hx.2⟩)
      ((finite_Iio n).inter_of_right _)
  · rw [exact_translate s]
    exact (add_finite_hit _ _ _).trans (Nat.mul_le_mul_right _ (card_deltas s))

#print axioms card_low
#print axioms translate
#print axioms card_deltas
#print axioms exact_translate
#print axioms add_finite_hit
#print axioms sandwich
end TP01.Powers125
