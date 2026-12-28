/-
The actual missing steps in the zone construction yield an unbounded
difference between the number of possible values of a record made from
fixed exact answers and of a record using derived facts.
-/
import RankAPI
import Scales
set_option autoImplicit false
open Finset
namespace TP01.Scales
variable {n r k : ℕ} {V : Type} [DecidableEq V]

def Good (r : ℕ) (f : Option (Fin n) → V) :=
  ∀ d (Q : Finset (Fin n)), r ≤ Q.card →
    ∃ i ∈ Q, ∀ e, f d=f e →
      (step (altered d) i.val ↔ step (altered e) i.val)

def failures (f : Option (Fin n) → V) (v : V) :=
  univ.filter (fun i => f (some i) = v)

omit [DecidableEq V] in
theorem agree {f : Option (Fin n) → V} (g : Good r f)
    {d : Option (Fin n)} {Q : Finset (Fin n)} (q : r ≤ Q.card) :
    ∃ i ∈ Q, ∀ e, f d=f e → (d=some i ↔ e=some i) := by
  obtain ⟨i,h,u⟩ := g d Q q
  refine ⟨i,h,fun e k => ?_⟩
  have w := u e k
  simpa only [step_iff,ne_eq,not_iff_not] using w

theorem good_iff (f : Option (Fin n) → V) (hr : 2 ≤ r) :
    Good r f ↔ ∀ v, (failures f v).card < r := by
  constructor
  · intro g v
    apply Nat.lt_of_not_ge
    intro big
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (failures f v).card by omega)
    obtain ⟨i,hi,u⟩ := agree g (d:=some z) big
    have gap : ({i} : Finset (Fin n)).card < (failures f v).card := by
      rw [card_singleton]
      omega
    obtain ⟨j,hj,no⟩ := exists_mem_notMem_of_card_lt_card gap
    have he : f (some z)=v := (mem_filter.mp hz).2
    have t := (u (some i) (he.trans (mem_filter.mp hi).2.symm)).mpr rfl
    have w := (u (some j) (he.trans (mem_filter.mp hj).2.symm)).mp t
    exact no (mem_singleton.mpr (Option.some.inj w))
  · intro h d Q big
    obtain ⟨i,hi,v⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_lt_of_le (h (f d)) big)
    have key : ∀ e, f d=f e → e≠some i := by
      rintro _ t rfl
      exact v (mem_filter.mpr ⟨mem_univ _,t.symm⟩)
    exact ⟨i,hi,fun e eq =>
      ⟨fun _ => (step_iff e i).mpr (key e eq),fun _ => (step_iff d i).mpr (key d rfl)⟩⟩

theorem limit (f : Option (Fin n) → Fin k) (hr : 2 ≤ r) (g : Good r f) :
    n ≤ k*(r-1) := by
  have h : ∀ v ∈ univ, (failures f v).card ≤ r-1 := by
    intro v _
    have := (good_iff f hr).mp g v
    omega
  have e : univ.biUnion (failures f) = univ := by
    apply eq_univ_of_forall
    exact fun i => mem_biUnion.mpr ⟨f (some i),mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have t := card_biUnion_le_card_mul univ (failures f) (r-1) h
  simpa only [e,card_fin] using t

def bin (k r : ℕ) (hr : 2 ≤ r) (hk : 0 < k) (hn : n ≤ k*(r-1)) :
    Option (Fin n) → Fin k
  | none => ⟨0,hk⟩
  | some i => ⟨i.val / (r-1),
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_lt_of_le i.isLt hn)⟩

theorem bin_size (hr : 2 ≤ r) (hk : 0 < k) (hn : n ≤ k*(r-1)) (v : Fin k) :
    (failures (bin k r hr hk hn) v).card ≤ r-1 := by
  let s := failures (bin k r hr hk hn) v
  have inv : ∀ i ∈ s, (r-1)*v.val + i.val % (r-1) = i.val := by
    intro i e
    have t : i.val/(r-1) = v.val := congrArg Fin.val (mem_filter.mp e).2
    rw [←t,Nat.div_add_mod]
  have g : s.card ≤ (range (r-1)).card := by
    apply card_le_card_of_injOn (fun i : Fin n => i.val % (r-1))
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro i hi j hj e
      apply Fin.ext
      exact (inv i hi).symm.trans ((congrArg (fun z => (r-1)*v.val+z) e).trans (inv j hj))
  rwa [card_range] at g

theorem capacity (hr : 2 ≤ r) (hn : 0 < n) :
    (∃ f : Option (Fin n) → Fin k, Good r f) ↔ n ≤ k*(r-1) := by
  constructor
  · rintro ⟨f,g⟩
    exact limit f hr g
  · intro h
    have hk : 0<k := by
      by_contra! e
      have z : k=0 := by omega
      rw [z,zero_mul] at h
      omega
    refine ⟨bin k r hr hk h,(good_iff _ hr).mpr ?_⟩
    intro v
    have := bin_size hr hk h v
    omega

def raw (J : Finset (Fin n)) : Option (Fin n) → Option (Fin n)
  | none => none
  | some i => if i∈J then some i else none

theorem raw_fixed (J : Finset (Fin n)) (d : Option (Fin n)) (i : Fin n) :
    raw J d=some i ↔ d=some i ∧ i∈J := by
  cases d with
  | none => simp [raw]
  | some j =>
    by_cases h : j∈J
    · simp only [raw,if_pos h,Option.some.injEq]
      exact ⟨fun e => ⟨e,e ▸ h⟩,And.left⟩
    · simp only [raw,if_neg h,Option.some.injEq]
      exact ⟨fun t => (nomatch t),fun ⟨e,u⟩ => (h (e.symm ▸ u)).elim⟩

theorem raw_iff (J : Finset (Fin n)) (d e : Option (Fin n)) :
    raw J d = raw J e ↔
      ∀ i ∈ J, (step (altered d) i.val ↔ step (altered e) i.val) := by
  simp only [step_iff,ne_eq,not_iff_not]
  constructor
  · intro h i u
    exact ⟨fun t => ((raw_fixed J e i).mp (h.symm.trans ((raw_fixed J d i).mpr ⟨t,u⟩))).1,
        fun t => ((raw_fixed J d i).mp (h.trans ((raw_fixed J e i).mpr ⟨t,u⟩))).1⟩
  · intro h
    have t : ∀ i, raw J d=some i ↔ raw J e=some i := by
      intro i
      rw [raw_fixed,raw_fixed]
      exact ⟨fun ⟨u,v⟩ => ⟨(h i v).mp u,v⟩,fun ⟨u,v⟩ => ⟨(h i v).mpr u,v⟩⟩
    cases a : raw J d with
    | some i => exact ((t i).mp a).symm
    | none =>
      cases b : raw J e with
      | none => rfl
      | some i =>
        have f := a.symm.trans ((t i).mpr b)
        contradiction

theorem raw_fails (J : Finset (Fin n)) : failures (raw J) none = Jᶜ := by
  ext i
  by_cases h : i∈J <;> simp [failures,raw,h]

theorem raw_capacity (J : Finset (Fin n)) (hr : 2 ≤ r) :
    Good r (raw J) ↔ n-J.card < r := by
  rw [good_iff _ hr]
  constructor
  · intro g
    simpa only [raw_fails,card_compl,Fintype.card_fin] using g none
  intro h v
  cases v with
  | none => simpa only [raw_fails,card_compl,Fintype.card_fin] using h
  | some i =>
    have small : failures (raw J) (some i) ⊆ {i} := by
      intro j t
      exact mem_singleton.mpr (Option.some.inj ((raw_fixed J _ _).mp (mem_filter.mp t).2).1)
    have g := card_le_card small
    rw [card_singleton] at g
    omega

theorem raw_count (J : Finset (Fin n)) :
    (univ.image (raw J)).card = J.card+1 := by
  have image : univ.image (raw J) = insert none (J.image some) := by
    ext d
    cases d with
    | none =>
      exact iff_of_true (mem_image.mpr ⟨none,mem_univ _,rfl⟩) (mem_insert_self _ _)
    | some i =>
      constructor
      · intro h
        obtain ⟨e,_,t⟩ := mem_image.mp h
        exact mem_insert_of_mem (mem_image.mpr ⟨i,((raw_fixed _ _ _).mp t).2,rfl⟩)
      · intro h
        have hi : i∈J := by simpa using h
        exact mem_image.mpr ⟨some i,mem_univ _,(raw_fixed _ _ _).mpr ⟨rfl,hi⟩⟩
  rw [image,card_insert_of_notMem (by simp),card_image_of_injective _ (show Function.Injective (some : Fin n → Option (Fin n)) from fun _ _ e => Option.some.inj e)]

theorem separation {h : ℕ} (p : 1 ≤ h) :
    (∃ f : Option (Fin (2*h)) → Fin 2, Good (h+1) f) ∧
    (¬∃ f : Option (Fin (2*h)) → Fin 1, Good (h+1) f) ∧
    (∀ J : Finset (Fin (2*h)), Good (h+1) (raw J) → h+1 ≤ (univ.image (raw J)).card) := by
  rw [capacity (by omega) (by omega),capacity (by omega) (by omega)]
  refine ⟨by omega,by omega,?_⟩
  intro J g
  have t := (raw_capacity J (by omega : 2 ≤ h+1)).mp g
  rw [raw_count]
  omega

#print axioms agree
#print axioms good_iff
#print axioms limit
#print axioms bin_size
#print axioms capacity
#print axioms raw_fixed
#print axioms raw_iff
#print axioms raw_fails
#print axioms raw_capacity
#print axioms raw_count
#print axioms separation
end TP01.Scales
