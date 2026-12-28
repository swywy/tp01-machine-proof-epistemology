/- Pair the public theorem *value* with a separate proof for the
formula printed in the prose. A negative same-object test: even the
weaker printed numerical bound fails on the released named set. -/
import PaperCut
import ExactA
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.PairedA
open Size Size.Edge
noncomputable section

def headline (A : Set ℕ) := IsGood A ∧ 0 < value A
def quoted (A : Set ℕ) := 1/Real.sqrt 2 ≤ value A

theorem by_text : headline PaperA.paper := by
  have t := PaperA.legal
  exact ⟨⟨t.1,fun a u b v d z m l g => (t.2 a u b v d z l g m).elim⟩,
    one_pos.trans_eq PaperA.original.1.symm⟩

theorem by_release : headline MyGoodSet :=
  ⟨my_good_set_is_good,my_good_set_density⟩

theorem same_claim :
    (Exists.intro _ by_text : ∃ A, headline A) = Erdos12.target_theorem_0.mp True.intro ∧
    (Exists.intro _ by_release : ∃ A, headline A) = Erdos12.target_theorem_0.mp True.intro :=
  ⟨rfl,rfl⟩

theorem strict_gap : 1/2 < 1/Real.sqrt 2 := by
  exact one_div_lt_one_div_of_lt (by positivity) (by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num)

theorem different : quoted PaperA.paper ∧ ¬quoted MyGoodSet := by
  refine ⟨PaperA.meets_print,?_⟩
  rw [quoted,NamedA.original.1]
  exact strict_gap.not_ge

theorem robust {B C : Set ℕ} (u : ∀ᶠ n in atTop,n∈PaperA.paper ↔ n∈B)
    (v : ∀ᶠ n in atTop,n∈MyGoodSet ↔ n∈C) :
    value B=1 ∧ value C=1/2 ∧ quoted B ∧ ¬quoted C ∧
    Thin.largeFor (1/2) B ∧ ¬Thin.largeFor (1/2) C := by
  have x := PaperA.robust u
  have y := NamedA.robust v
  refine ⟨x.1,y.1,?_,?_,(x.2.2 _).mpr le_rfl,mt (y.2.2 _).mp (lt_irrefl _)⟩
  · rw [quoted,x.1]
    have z := PaperA.meets_print
    rw [PaperA.original.1] at z
    exact z
  · rw [quoted,y.1];exact strict_gap.not_ge

theorem separation : (PaperA.paper \ MyGoodSet).Infinite := by
  intro f
  obtain ⟨k,t⟩ := f.bddAbove
  have u : ∀ᶠ n in atTop, n∈PaperA.paper → n∈MyGoodSet := by
    filter_upwards [eventually_gt_atTop k] with n y r
    exact Classical.byContradiction fun z => y.not_ge (t ⟨r,z⟩)
  have v := NamedA.upper u (PaperA.endpoint (Eventually.of_forall fun _ => id))
  norm_num at v

theorem hidden :
    ¬∃ F : (∃ A, headline A) → Prop,
        ∀ A (u : headline A), F ⟨A,u⟩ ↔ quoted A := by
  rintro ⟨F,r⟩
  exact different.2 ((r _ by_release).mp ((r _ by_text).mpr different.1))

#print axioms by_text
#print axioms by_release
#print axioms same_claim
#print axioms strict_gap
#print axioms different
#print axioms robust
#print axioms separation
#print axioms hidden
end
end TP01.PairedA
