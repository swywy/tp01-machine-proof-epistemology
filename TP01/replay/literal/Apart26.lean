/- A triple of consecutive members detects a robust disagreement of
sets. Deleting or adding finitely many members cannot avoid the test. -/
import Triple26
import Mathlib.Order.Filter.AtTopBot.Finite
set_option autoImplicit false
open Set Filter
namespace TP01.Text26
noncomputable section
variable {A J R q : ℕ → ℕ} {S : Set ℕ}

theorem huge (h : Formula A J R q) (N : ℕ) :
    ∃ x y z, N≤x ∧ consecutive (range A) x y z ∧ x.Coprime y ∧ y.Coprime z := by
  let m := N+21
  have a := h.width (m:=m) (by unfold m;omega)
  refine ⟨_,_,_,((Nat.le_add_right N 21).trans (h.jumps.id_le m)).trans
    (h.seq.id_le (J m)),three h.seq (J m),h.adjacent le_rfl (by omega),?_⟩
  exact h.adjacent (m:=m) (Nat.le_succ _) a

def diverge (S T : Set ℕ) := ∀ N : ℕ, ∃ n≥N, ¬ (n∈S ↔ n∈T)

theorem apart (h : Formula A J R q) (b : breaks S) : diverge (range A) S := by
  intro N
  by_contra! g
  obtain ⟨x,y,z,l,⟨u,v,w,r,t,q⟩,d,e⟩ := huge h N
  refine b x y z ⟨(g x l).mp u,(g y (by omega)).mp v,(g z (by omega)).mp w,r,t,?_⟩ ⟨d,e⟩
  intro j s a c
  exact q j ((g j (by omega)).mpr s) a c

theorem not_tail (h : Formula A J R q) (b : breaks S) :
    ¬∀ᶠ n in atTop,n∈range A ↔ n∈S := by
  intro t
  obtain ⟨N,g⟩ := eventually_atTop.mp t
  obtain ⟨n,l,u⟩ := apart h b N
  exact u (g n l)

theorem share {x y d : ℕ} (p : 1<d) (u : d ∣ x) (v : d ∣ y) : ¬x.Coprime y := by
  intro t
  have g := Nat.dvd_gcd u v
  rw [show x.gcd y = 1 from t] at g
  exact p.not_ge (Nat.le_of_dvd one_pos g)

#print axioms huge
#print axioms apart
#print axioms not_tail
#print axioms share
end
end TP01.Text26
