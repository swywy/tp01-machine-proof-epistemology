/- TP01. Although the zone basis admits no split into two syndetic
   self-sums, each self-sum in one explicit split has natural density one. -/
import RankAPI
import Eight
set_option autoImplicit false
open Set Filter
open scoped Topology Pointwise
namespace TP01.Witness
open Common Eight

def hue (X : ℕ → Prop) (c : Bool) := {n | part X c n}

theorem hue_split (X : ℕ → Prop) :
    {n | X n}=hue X true ∪ hue X false ∧ Disjoint (hue X true) (hue X false) := by
  constructor
  · ext n
    change X n ↔ (X n ∧ red n=true) ∨ (X n ∧ red n=false)
    cases red n <;> simp
  · apply Set.disjoint_left.mpr
    intro n h g
    exact (by decide : true ≠ false) (h.2.symm.trans g.2)

theorem early (c : Bool) (n : ℕ) (p : 8≤n) :
    n ∈ hue (fun _ => True) c + hue (fun _ => True) c := by
  obtain ⟨a,b,x,y,e,_⟩ := short c n p
  exact Set.mem_add.mpr ⟨a,⟨trivial,x⟩,b,⟨trivial,y⟩,e⟩

abbrev painted (c : Bool) := hue Zone.A c + hue Zone.A c

theorem advanceZ (c : Bool) (i : ℕ) :
    miss (painted c) (floorEnd i) ≤ miss (painted c) (start i) := by
  apply complete_step (endpoints i).1
  intro n l h
  obtain ⟨a,b,x,y,e⟩ := filled c l h
  exact Set.mem_add.mpr ⟨a,x,b,y,e⟩

theorem holesZ (c : Bool) (i : ℕ) :
    miss (painted c) (floorEnd i) ≤ 40*(i+1)^2 := by
  apply (advanceZ c i).trans
  induction i with
  | zero =>
    change miss (painted c) 8 ≤ 40
    unfold miss
    omega
  | succ i ih =>
    have e := (endpoints i).2.1
    have t := miss_step (painted c) (show floorEnd i ≤ start (i+1) by omega)
    have y := (advanceZ c i).trans ih
    have z : 40*(i+1+1)^2 = 40*(i+1)^2 + 80*(i+1)+40 := by ring
    omega

theorem cube (i : ℕ) : (i+1)^3 ≤ Zone.t i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := Nat.pow_le_pow_left (show i+1+1≤2*(i+1) by omega) 3
    rw [Nat.mul_pow] at h
    rw [Zone.scale]
    omega

theorem zone_full (c : Bool) : Full (painted c) := by
  intro K
  refine ⟨Zone.t (40*K),fun n hn => ?_⟩
  have hp := Zone.power (40*K)
  have hq := Zone.power n
  obtain ⟨i,l,u⟩ := Rank.before_cross 1 100 n (by omega) n
    (by change n < 1*Zone.t n;omega)
  change 1*Zone.t i ≤ n at l
  change n < 1*Zone.t (i+1) at u
  have hi : 40*K ≤ i := by
    by_contra! y
    have g := Zone.mono (show i+1 ≤ 40*K by omega)
    omega
  have h := (endpoints i).2.2
  have b := (miss_mono (painted c) (show n≤floorEnd i by omega)).trans (holesZ c i)
  refine (Nat.mul_le_mul_left K b).trans ?_
  calc
    _ = (40*K)*(i+1)^2 := by ring
    _ ≤ (i+1)*(i+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (i+1)^3 := by ring
    _ ≤ _ := (cube i).trans (by omega)

theorem density_one_Z (c : Bool) : Tendsto (ratio (painted c)) atTop (𝓝 1) :=
  (full_iff _).mp (zone_full c)

#print axioms hue_split
#print axioms early
#print axioms advanceZ
#print axioms holesZ
#print axioms cube
#print axioms zone_full
#print axioms density_one_Z
end TP01.Witness
