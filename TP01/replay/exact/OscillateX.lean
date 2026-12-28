/-
TP01. Hold the very same set AND the very same partition fixed.
Both doubled colours then have lower density 0 and upper density 1.
-/
import ExactX
import Peak
set_option autoImplicit false
open Set Filter
open scoped Pointwise
namespace TP01.Exact
open TP01.Common
noncomputable section

def red : Set ℕ := {x | ∃ k : ℕ, k%2=0 ∧ x ∈ Ik k}
def blue : Set ℕ := CounterexampleA \ red

theorem red_sub : red ⊆ CounterexampleA := by
  rintro x ⟨k,_,h⟩
  exact I_mem h

theorem colour_union : CounterexampleA = red ∪ blue := by
  ext x
  constructor
  · intro h
    exact (em (x ∈ red)).imp_right (fun no => ⟨h,no⟩)
  · rintro (hx|hx)
    · exact red_sub hx
    · exact hx.1

theorem colour_disjoint : Disjoint red blue := Set.disjoint_left.mpr fun _ a b => b.2 a

theorem before {i k x : ℕ} (lt : i<k) (a : x ∈ Ik i) : x < M_end k := by
  have b : x ∈ GadgetK i := .inl (.inl (.inl a))
  exact (GadgetK_subset_Ico _ b).2.trans_le (M_end_strictMono.monotone lt)

theorem owns_red (k : ℕ) (h : k%2=0) : Ik k ⊆ red :=
  fun _ a => ⟨k,h,a⟩

theorem owns_blue (k : ℕ) (h : k%2=1) : Ik k ⊆ blue := by
  intro x hx
  refine ⟨I_mem hx,?_⟩
  rintro ⟨i,ev,hi⟩
  rcases lt_trichotomy i k with lt|eq|lt
  · exact (not_lt_of_ge hx.1) (before lt hi)
  · omega
  · exact (not_lt_of_ge hi.1) (before lt hx)

theorem bridge_long (k : ℕ) : (k+1)*(2*M_end k)<L0 k := by
  have a := (stage_le_m k).trans ((mParam_lt_BParam k).le.trans
    (Nat.le_of_dvd (q_pos k) (BParam_dvd_QParam k)))
  have b := Nat.mul_le_mul_right (2*M_end k) a
  have h := M_end_ge_16 k
  have q := q_pos k
  have c : 0 < M_end k * QParam k := Nat.mul_pos (by omega) q
  unfold L0
  linarith only [b,c]

theorem beyond {N k : ℕ} (h : N≤k) : N≤L0 k := by
  have := (le_trans h (M_end_strictMono.id_le _))
  have := scale_chain k
  omega

theorem high_at {k : ℕ} {T : Set ℕ} (h : Ik k ⊆ T) :
    miss (T+T) (L0 k) ≤ 2*M_end k := by
  have sc := scale_chain k
  have M := M_end_ge_16 k
  have s : ∀ x, 2*M_end k ≤ x → x < L0 k → x ∈ T+T := by
    intro x l u
    exact Set.mem_add.mpr ⟨M_end k,h ⟨le_rfl,by omega⟩,x-M_end k,
      h ⟨by omega,by omega⟩,by omega⟩
  exact (complete_step (by omega) s).trans (by unfold miss;omega)

theorem low_at {k : ℕ} {T O : Set ℕ} (d : Disjoint T O) (h : Ik k ⊆ O) :
    hit (T+T) (L0 k) ≤ 2*M_end k := by
  have p : ∀ a, a ∈ T → a<L0 k → a<M_end k := by
    intro a ha lt
    exact lt_of_not_ge (fun ge => Set.disjoint_left.mp d ha (h ⟨ge,lt⟩))
  have z : (T+T) ∩ Iio (L0 k) ⊆ (Finset.range (2*M_end k) : Set ℕ) := by
    rintro w ⟨hw,u⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hw
    rw [Set.mem_Iio] at u
    have b := p x hx (by omega)
    have a := p y hy (by omega)
    exact Finset.mem_range.mpr (by omega)
  have t := Set.ncard_le_ncard z (Finset.range _).finite_toSet
  rw [Set.ncard_coe_finset,Finset.card_range] at t
  exact t

def Osc (Y : Set ℕ) : Prop := liminf (ratio Y) atTop=0 ∧ limsup (ratio Y) atTop=1

theorem fixed {T O : Set ℕ} (d : Disjoint T O)
    (a : ∀ j, ∃ k ≥ j, Ik k ⊆ T) (b : ∀ j, ∃ k ≥ j, Ik k ⊆ O) :
    Osc (T+T) := by
  constructor
  · apply (zero_iff _).mp
    intro K N
    obtain ⟨k,h,g⟩ := b (K+N)
    exact ⟨L0 k,beyond (by omega),
      lt_of_le_of_lt (Nat.mul_le_mul (by omega) (low_at d g)) (bridge_long k)⟩
  · apply peak_one
    intro K N
    obtain ⟨k,h,g⟩ := a (K+N)
    exact ⟨L0 k,beyond (by omega),
      (Nat.mul_le_mul (by omega) (high_at g)).trans (bridge_long k).le⟩

theorem explicit_split :
    CounterexampleA=red ∪ blue ∧ Disjoint red blue ∧ Osc (red+red) ∧ Osc (blue+blue) := by
  have a : ∀ j, ∃ k ≥ j, Ik k ⊆ red :=
    fun j => ⟨2*j,by omega,owns_red _ (by omega)⟩
  have b : ∀ j, ∃ k ≥ j, Ik k ⊆ blue :=
    fun j => ⟨2*j+1,by omega,owns_blue _ (by omega)⟩
  exact ⟨colour_union,colour_disjoint,fixed colour_disjoint a b,fixed colour_disjoint.symm b a⟩

#print axioms colour_union
#print axioms owns_blue
#print axioms bridge_long
#print axioms high_at
#print axioms low_at
#print axioms fixed
#print axioms explicit_split
end
end TP01.Exact
