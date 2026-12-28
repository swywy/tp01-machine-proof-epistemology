/- A direct three-limit procedure for the second task, independent
of any power oracle. Positive lower bounds and bounded returns are
kept as separate requirements. -/
import Access
set_option autoImplicit false
open Set Filter
namespace TP01.Size
open Thin Cubic Range Inquiry TP01.Test
noncomputable section
variable {U : Set ℕ} {b : ℕ}

theorem atom (n : ℕ) (P' : ℝ → Prop) :
    Height (test b) 0 (fun A : Domain U => P' (rel A.1 root n)) := by
  classical
  rw [Height]
  intro A
  refine ⟨(Finset.range (n+1)).image Probe.mem,fun B u => ?_⟩
  have t : ∀ k≤n, k∈A.1 ↔ k∈B.1 :=
    fun k v => u (.mem k) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le v))) (Nat.zero_le b)
  dsimp only [rel]
  rw [cnt_agrees t]

theorem condition_low (A : Set ℕ) :
    ample A root ↔ ∃ i : ℕ, ∃ N : ℕ, ∀ t : ℕ, d i ≤ rel A root (N+t) := by
  constructor
  · rintro ⟨z,p,h⟩
    obtain ⟨i,r⟩ := cofinal p
    obtain ⟨N,u⟩ := eventually_atTop.mp h
    exact ⟨i,N,fun t => r.le.trans (u _ (Nat.le_add_right N t))⟩
  · rintro ⟨i,N,u⟩
    refine ⟨d i,dpos _,eventually_atTop.mpr ⟨N,fun n t => ?_⟩⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
    exact u j

theorem condition_high (A : Set ℕ) :
    (∃ C : ℝ, ∃ᶠ n in atTop, rel A root n ≤ C) ↔
    ∃ i : ℕ, ∀ N : ℕ, ∃ t : ℕ, rel A root (N+t) ≤ (i:ℝ) := by
  constructor
  · rintro ⟨C,u⟩
    obtain ⟨i,g⟩ := exists_nat_gt C
    refine ⟨i,fun N => ?_⟩
    obtain ⟨m,q,v⟩ := frequently_atTop.mp u N
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le q
    exact ⟨k,v.trans g.le⟩
  · rintro ⟨i,u⟩
    refine ⟨i,frequently_atTop.mpr fun m => ?_⟩
    obtain ⟨t,v⟩ := u m
    exact ⟨m+t,Nat.le_add_right _ _,v⟩

theorem size_upper : Height (test b) 3 (second (U:=U)) := by
  let g : Pred (Domain U) := fun A => ample A.1 root
  let h : Pred (Domain U) := fun A => ∃ C : ℝ, ∃ᶠ n in atTop, rel A.1 root n ≤ C
  have p : Height (test b) 3 g := by
    have e : g = fun A => ∃ i N, ∀ t, d i ≤ rel A.1 root (N+t) :=
      funext fun _ => propext (condition_low _)
    rw [e]
    refine height_ex (f:=fun i A => ∃ N, ∀ t, d i ≤ rel A.1 root (N+t)) (fun i => ?_)
    refine height_ex (f:=fun N A => ∀ t, d i ≤ rel A.1 root (N+t)) (fun N => ?_)
    exact height_all (f:=fun t A => d i ≤ rel A.1 root (N+t))
      (fun t => atom (N+t) (fun x => d i≤x))
  have r : Height (test b) 3 h := by
    have e : h = fun A => ∃ i : ℕ, ∀ N, ∃ t, rel A.1 root (N+t) ≤ (i:ℝ) :=
      funext fun _ => propext (condition_high _)
    rw [e]
    refine height_ex (f:=fun i A => ∀ N, ∃ t, rel A.1 root (N+t) ≤ (i:ℝ)) (fun i => ?_)
    refine height_all (f:=fun N A => ∃ t, rel A.1 root (N+t) ≤ (i:ℝ)) (fun N => ?_)
    exact height_ex (f:=fun t A => rel A.1 root (N+t) ≤ (i:ℝ))
      (fun t => atom (N+t) (fun x => x ≤ i))
  have eq : (second (U:=U)) = (fun A => g A ∧ h A) :=
    funext fun _ => propext positive_real_iff
  rw [eq]
  exact height_and p r

#print axioms atom
#print axioms condition_low
#print axioms condition_high
#print axioms size_upper
end
end TP01.Size
