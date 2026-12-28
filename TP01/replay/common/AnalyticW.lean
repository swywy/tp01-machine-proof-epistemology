/- TP-01 W. Exact metric limit and lower limits. -/
import CommonW
import Frequency
set_option autoImplicit false
open Set Filter
open scoped Pointwise Topology
namespace TP01.Common
noncomputable section

theorem common_limits :
    ∃ A : Set ℕ, Tendsto (ratio (A+A)) atTop (𝓝 1) ∧ ∀ T O : Set ℕ,
      A=T ∪ O → Disjoint T O →
      liminf (ratio (T+T)) atTop = 0 ∨ liminf (ratio (O+O)) atTop = 0 := by
  obtain ⟨A,h,g⟩ := common_witness
  exact ⟨A,(full_iff _).mp h, fun T O cov d => (g T O cov d).imp
    (zero_iff _).mp (zero_iff _).mp⟩

#print axioms common_limits
end
end TP01.Common
