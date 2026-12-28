/- The APN source is included via ValidB. Use one p and one CRT
selector for both encodings and both choices of the alphabet. -/
import SharedModuli
import CompareGrowth
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.Sphere
open Printed Quadratic NamedB
open Thin (largeFor)
noncomputable section
variable {p R K : ℕ → ℕ} {m : ℕ} {c : ℝ}

theorem read_answer (h : 0<c) : ∃ A, question c A :=
  Thin.orderB.mp Erdos12.target_theorem_0.mpr c h

theorem joint (h : 0<c) (v : primeSpec p) (a : allowed m c) (t : Plan m p R K) :
    (Exists.intro _ (claim_public h v) : ∃ A, question c A) = read_answer h ∧
    (Exists.intro _ (claim_text h a t) : ∃ A, question c A) = read_answer h :=
  ⟨rfl,rfl⟩

theorem separates {q : ℕ → ℕ} (h : 0<c) (v : primeSpec p) (d : Dyadic p) (t : Plan m R K q) :
    outruns (body m R K q) (witness c p v) ∨ outruns (witness c p v) (body m R K q) := by
  have g : 2 ≤ parameter c := le_trans (by decide) (integer_size h).1
  have o : tells (body m R K q) (loss m) := t.exact
  have u : tells (witness c p v) (cut (parameter c)) := coefficient h v d
  rcases (unequal t.digits g).lt_or_gt with l|l
  · exact .inl (contrast o u l (lt_of_le_of_lt (cut_le g) (by norm_num)))
  · exact .inr (contrast u o l (sub_lt_self _ (theta_range t.digits).1))

theorem bracketed (h : 0<c) (v : primeSpec p) (d : Dyadic p) :
    let R := residues p v
    ∃ F G,
      allowed (few c) c ∧ allowed (many c) c ∧
      Plan (few c) p R F ∧ Plan (many c) p R G ∧
      question c (body (few c) p R F) ∧ question c (witness c p v) ∧
      question c (body (many c) p R G) ∧
      outruns (witness c p v) (body (few c) p R F) ∧
      outruns (body (many c) p R G) (witness c p v) := by
  obtain ⟨a,b,l,g⟩ := ranks h
  obtain ⟨F,f⟩ := exists_wide a.1
  obtain ⟨G,z⟩ := exists_wide b.1
  have x := synchronized v a.1 f
  have y := synchronized v b.1 z
  have e : tells (witness c p v) (cut (parameter c)) := coefficient h v d
  have r : 2 ≤ parameter c := le_trans (by decide) (integer_size h).1
  exact ⟨F,G,a,b,x,y,claim_text h a x,claim_public h v,claim_text h b y,
    contrast e x.exact g (sub_lt_self _ (theta_range a.1).1),
    contrast y.exact e l (lt_of_le_of_lt (cut_le r) (by norm_num))⟩

theorem no_rank (h : 0<c) :
    let U := witness c Effective.topPrime top_spec
    ¬∃ F : (∃ A, question c A) → Prop, ∀ A (u : question c A), F ⟨A,u⟩ ↔ outruns A U := by
  dsimp only
  rintro ⟨F,f⟩
  obtain ⟨_,_,_,_,_,_,_,a,b,_,l⟩ := bracketed h top_spec rich
  have z := (f _ a).mp ((f _ b).mpr l)
  obtain ⟨_,⟨_,j,k⟩,_⟩ := z
  exact k j

#print axioms read_answer
#print axioms joint
#print axioms separates
#print axioms bracketed
#print axioms no_rank
end
end TP01.Sphere
