/- TP01. Intervals whose length is proportional to their location.
   B is the explicit APSSV set. We use the exact padded version Bplus. -/
import FiniteTransfer
import Gap
set_option autoImplicit false
namespace TP01.GapB
open Bases Rank Gap FiniteTransfer

def Bplus := pad B 4

theorem force_pad {i x y : Nat} (ip : 1≤i) (hx : Bplus x) (hy : Bplus y)
    (lo : 9*q i ≤ x+y) (hi : x+y < 10*q i-1) : x=4*q i ∨ y=4*q i := by
  have h : 5≤q i := climb (show 0<i from ip)
  have padded : ∀ z : Nat, Bplus z →
      z ≤ 3*q i ∨ z=4*q i ∨ (5*q i ≤ z ∧ z < 6*q i) ∨ 10*q i-1 ≤ z := by
    intro z hz
    rcases hz with g|a
    · exact (region g i).2
    · exact .inl (by omega)
  have b := padded x hx
  have c := padded y hy
  omega

theorem many_miss {X : Nat → Prop} (s : ∀ a, X a → Bplus a)
    (miss : ∀ j, ∃ i, j<i ∧ ¬ X (4*q i)) : HasGaps (pair X) := by
  intro N
  obtain ⟨i,ip,f⟩ := miss (N+5)
  have := qp i
  refine ⟨9*q i,10*q i-1,by omega,by omega,by omega,?_⟩
  rintro n a b ⟨x,y,hx,hy,rfl⟩
  rcases force_pad (i:=i) (by omega) (s x hx) (s y hy) (Nat.le_of_lt a) b with e|e
  · exact f (e ▸ hx)
  · exact f (e ▸ hy)

theorem gap_either {X Y : Nat → Prop} (x : ∀ a, X a → Bplus a)
    (y : ∀ a, Y a → Bplus a) (d : ∀ a, X a → Y a → False) :
    HasGaps (pair X) ∨ HasGaps (pair Y) := by
  by_cases h : ∀ j, ∃ i, j<i ∧ ¬ X (4*q i)
  · exact .inl (many_miss x h)
  · have z : ∃ j, ¬ ∃ i, j<i ∧ ¬ X (4*q i) := Classical.not_forall.mp h
    obtain ⟨j,u⟩ := z
    refine .inr (many_miss y ?_)
    intro m
    refine ⟨j+m+1,by omega,fun hy => u ⟨j+m+1,by omega,fun hx => d _ hx hy⟩⟩

#print axioms force_pad
#print axioms many_miss
#print axioms gap_either
end TP01.GapB
