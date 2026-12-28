/- For the real-valued question, fixing the entire eventual profile
leaves three possible heights: 0, 2 or 3. A covering set of tail
queries removes exactly the height-two case. -/
import Sheets
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling.Sheet
open Thin Range Inquiry Size TP01.Test
noncomputable section
open scoped Classical
variable {U F : Set ℕ} {L : ℝ → Prop} {m : ℕ} {S : Set ℝ}

theorem height_open (e : ¬L (1/2)) (A : Sheet U F m L) (v : ordinary A) (S : Set ℝ) (b : ℕ) :
    exact_cost (inspect S b) (verdict (U:=U) (F:=F) (m:=m) (L:=L))
      (if covers S then 0 else 2) := by
  rw [no_half e]
  by_cases g : covers S
  · rw [if_pos g]
    have h : Height (inspect S b) 0 (ordinary (U:=U) (F:=F) (m:=m) (L:=L)) :=
      inherited (sufficient g b)
    exact fun _ => ⟨fun _ => Nat.zero_le _,fun u => higher u h⟩
  rw [if_neg g]
  apply combine _ (inherited (gains _ upper))
  obtain ⟨f,r,t,w,h,q⟩ := diagonal A.obj.2.2 v A.obj.2.1 g m
  let J : Data → Sheet U F m L := fun x => ⟨f x,
    fun c => (t x c).trans (open_profile e A v c).symm,
    fun k y => (w x k y.le).trans (A.front k y)⟩
  have y : (fun x => ¬(ordinary ∘ J) x)=D2 := funext fun x => propext (r x)
  intro z
  have u : Height seen 1 (ordinary ∘ J) := by
    refine compose seen (inspect S b) J ?_ _ _ z
    intro H l x
    obtain ⟨I,k⟩ := l (J x)
    obtain ⟨n,d⟩ := seen_queries f b (fun a _ => q a) x I
    exact ⟨n,fun j a => k (J j) (h x j) (d j a)⟩
  exact diagonal_two (y ▸ flip_seen u)

theorem forced {T : Tables} (B : Sheet U F m L) (a : table B.obj.1=T)
    (S : Set ℝ) (b k : ℕ)
    (u : Height (inspect S b) k (verdict (U:=U) (F:=F) (m:=m) (L:=L))) :
    Height Cell.leaf k (Cell.readout (U:=U) (T:=T) (F:=F) (n:=m)) := by
  have t (X : Cell U T F m) (c : ℝ) : largeFor c X.obj.1 ↔ L c :=
    (iff_of_eq (congrFun (congrArg Prod.fst (X.recorded.trans a.symm)) c)).trans (B.profile c)
  let f : Cell U T F m → Sheet U F m L := fun X => ⟨X.obj,t X,X.front⟩
  refine compose Cell.leaf (inspect S b) f ?_ k verdict u
  intro H l X
  obtain ⟨J,h⟩ := l (f X)
  refine ⟨J,fun Y y => ?_⟩
  have z := X.recorded.trans Y.recorded.symm
  have z0 := congrArg Prod.fst z
  have z1 := congrArg Prod.snd z
  have v : transcript S X.obj.1=transcript S Y.obj.1 :=
    Prod.ext z0 (funext fun c => congrFun z1 c.val)
  refine h (f Y) v ?_
  intro q y' _
  cases q with
  | mem n => exact y _ y' le_rfl
  | after c N => exact iff_of_eq (congrFun (congrFun (congrArg Prod.snd z) c) N)
  | eventually c => exact iff_of_eq (congrFun (congrArg Prod.fst z) c)

theorem height_closed (e : L (1/2)) (d : split U F m L) (S : Set ℝ) (b : ℕ) :
    exact_cost (inspect S b) (verdict (U:=U) (F:=F) (m:=m) (L:=L)) 3 := by
  obtain ⟨A,B,v,w⟩ := d
  have c : critical B.obj.1 := fun q => (B.profile q).trans (closed_profile e A v q)
  have y : escapes B.obj.1 := by
    by_contra z
    exact w (fixed_iff.mpr ⟨passes_half e B,z⟩)
  have h : Cell.divided U (table B.obj.1) F m :=
    Cell.alternative.mpr ⟨⟨B.obj,rfl,B.front⟩,c,y⟩
  apply combine _ (inherited (gains _ size_upper))
  intro z
  exact (by decide : ¬(3:ℕ) ≤ 2) (((Cell.three h) 2).mp (forced B rfl S b 2 z))

theorem trichotomy (S : Set ℝ) (b : ℕ) :
    exact_cost (inspect S b) (verdict (U:=U) (F:=F) (m:=m) (L:=L))
      (if split U F m L then (if L (1/2) then 3 else if covers S then 0 else 2) else 0) := by
  by_cases h : split U F m L
  · rw [if_pos h]
    by_cases e : L (1/2)
    · rw [if_pos e]; exact height_closed e h S b
    · rw [if_neg e]
      obtain ⟨A,_,u,_⟩ := h
      exact height_open e A ((no_half e) ▸ u) S b
  · rw [if_neg h];exact fixed_cost h S b

#print axioms height_open
#print axioms forced
#print axioms height_closed
#print axioms trichotomy
end
end TP01.Sampling.Sheet
