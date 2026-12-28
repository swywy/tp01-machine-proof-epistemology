/- Exact printed steps can be iterated if local block choices are
available. No choice of names of the A/J sequences is built into Formula. -/
import BlockPath26
set_option autoImplicit false
open Set Filter
namespace TP01.Text26.Ready
noncomputable section
variable {q : ℕ → ℕ} (v : Ready q)

theorem ending (m : ℕ) : v.term (v.J (m+1)-1)=v.last (m+1) := by
  have u : v.J m < v.J (m+1) := v.goes (by omega)
  rw [v.formula (i:=m) (by omega) (by omega),v.end_eq]
  have e := v.next m
  rw [show v.J (m+1)-1-v.J m+1 = v.L m by omega]

theorem previous {m : ℕ} (g : 0<v.J m) : v.term (v.J m-1) < v.R m := by
  cases m with
  | zero => rw [v.start] at g;omega
  | succ m => rw [v.ending];exact v.advance _

theorem ordered : StrictMono v.term := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨i,l,u⟩ := v.slot n
  rcases lt_or_eq_of_le (show n+1 ≤ v.J (i+1) from u) with d|d
  · rw [v.formula l u,v.formula (i:=i) (by omega) d]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) (v.pos _)) _
  · have y : v.J (i+1)<v.J (i+1+1) := v.goes (by omega)
    rw [d,v.formula le_rfl y]
    have g := v.previous (m:=i+1) (by omega)
    rw [←d,Nat.add_sub_cancel] at g
    exact g.trans_le (Nat.le_add_right _ _)

theorem total (i : ℕ) :
    (∑ n ∈ Finset.Ico (v.J i) (v.J (i+1)), (1:ℝ)/(v.term n:ℝ)) =
      weight (v.R i) (v.P i) (v.L i) := by
  have s := v.next i
  unfold weight
  refine Finset.sum_bij (fun n _ => n-v.J i+1) ?_ ?_ ?_ ?_
  · intro n g
    rw [Finset.mem_Ico] at g
    rw [Finset.mem_Icc]
    dsimp only
    omega
  · intro n g k t h
    dsimp only at h
    rw [Finset.mem_Ico] at g t
    omega
  · intro j y
    rw [Finset.mem_Icc] at y
    exact ⟨v.J i+j-1,Finset.mem_Ico.mpr (by omega),by dsimp only;omega⟩
  · intro n u
    obtain ⟨a,b⟩ := Finset.mem_Ico.mp u
    rw [v.formula a b]

theorem printed : Formula v.term v.J v.R q := by
  refine ⟨v.ordered,v.start,v.goes,v.first,v.rise,v.prime,fun m => (v.part m).crt,
    fun m => (Nat.zero_le _).trans_lt (v.advance m),
    fun _ => v.previous,fun _ _ => v.formula,?_,?_⟩
  · intro m
    rw [v.total]
    exact (v.part m).amount
  · intro m
    rw [v.total]
    exact (v.part m).cost

#print axioms ending
#print axioms previous
#print axioms ordered
#print axioms total
#print axioms printed
end
end TP01.Text26.Ready
