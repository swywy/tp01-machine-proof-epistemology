/- TP01. A short periodic two-colouring and two explicit intervals of representation.
   All membership and residue checks are elementary natural-number statements. -/
import Zone
import Rank
set_option autoImplicit false
namespace TP01.Eight
open Zone Rank

def red (n : Nat) : Bool :=
  decide (n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 4)
def part (X : Nat → Prop) (c : Bool) (n : Nat) := X n ∧ red n=c

theorem table : ∀ (c : Bool) (r : Fin 8), ∃ a : Fin 8,
    red a.val=c ∧ red ((r.val+8-a.val)%8)=c := by decide

theorem residue (n : Nat) (c : Bool) :
    ∃ a : Nat, a < 8 ∧ red a=c ∧ red ((n%8+8-a)%8)=c := by
  obtain ⟨a,h,g⟩ := table c ⟨n%8,by omega⟩
  exact ⟨a.val,a.isLt,h,g⟩

theorem congr {a b : Nat} (e : a%8=b%8) : red a=red b := by
  unfold red
  rw [e]

theorem short (c : Bool) (n : Nat) (p : 8≤n) :
    ∃ a b, red a=c ∧ red b=c ∧ a+b=n ∧ a<8 := by
  obtain ⟨a,u,v,w⟩ := residue n c
  exact ⟨a,n-a,v,(congr (by omega)).trans w, by omega,u⟩

theorem middle (c : Bool) (n : Nat) (p : 16≤n) :
    ∃ a b, red a=c ∧ red b=c ∧ a+b=n ∧
      n≤2*a+16 ∧ 2*a≤n+16 ∧ n≤2*b+16 ∧ 2*b≤n+16 := by
  obtain ⟨r,u,v,w⟩ := residue n c
  let a := 8*(n/16)+r
  have h : a%8=r%8 := by unfold a;omega
  have t : a≤n := by unfold a;omega
  refine ⟨a,n-a,(congr h).trans v,(congr (by omega)).trans w,by omega,?_⟩
  unfold a
  omega

def floorEnd (i : Nat) := 2*lo i-20
def start (i : Nat) := Zone.next i+8

theorem filled {n i : Nat} (c : Bool) (l : start i ≤ n) (h : n < floorEnd i) :
    pair (part A c) n := by
  have b := safety i
  unfold start at l
  unfold floorEnd at h
  by_cases g : n < lo i
  · obtain ⟨a,d,x,y,e,t⟩ := short c n (by omega)
    have f : A a := clear (i:=0) (by rw [Zone.next];omega)
      (by change a < 550;omega)
    exact ⟨a,d,⟨f,x⟩,⟨clear (i:=i) (by omega) (by omega),y⟩,e⟩
  · unfold lo at g h
    obtain ⟨a,d,x,y,e,u⟩ := middle c n (by omega)
    exact ⟨a,d,⟨clear (i:=i) (by omega) (by unfold lo;omega),x⟩,
      ⟨clear (i:=i) (by omega) (by unfold lo;omega),y⟩,e⟩

theorem endpoints (i : Nat) :
    start i ≤ floorEnd i ∧
    start (i+1) = floorEnd i + (i+30) ∧
    t (i+1) ≤ floorEnd i := by
  have b := safety i
  unfold start floorEnd lo
  rw [Zone.next,hi,scale]
  omega

#print axioms table
#print axioms short
#print axioms middle
#print axioms filled
#print axioms endpoints
end TP01.Eight
