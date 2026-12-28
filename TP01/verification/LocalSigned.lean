/-
Pointwise lack of synergy for determining a bit is equivalent to closure
under majority on a finite table. The backward argument is the binary
projection characterization, proved here directly. Compare the global
one-menu test of Signed.lean.
-/
import Signed
set_option autoImplicit false
namespace TP01.Signed
variable {W I : Type} {a : Table W I} {m : Ternary W}
def Determined (a : Table W I) (r : W → W → Prop) (x : W) (i : I) :=
  ∀ y, r x y → a x i = a y i
def Local (a : Table W I) :=
  ∀ x i J, Determined a (EqOn a J) x i →
    (∀ y, a x i = a y i) ∨ ∃ j, J j ∧ Determined a (Sees a j) x i
def BinaryComplete (a : Table W I) :=
  ∀ b : I → Bool, (∀ i j, ∃ w, a w i = b i ∧ a w j = b j) → ∃ x, ∀ i, a x i = b i

theorem local_of_med (ma : Med a m) {s : List I} (hs : Total s) : Local a := by
  intro x i J t
  apply Classical.byContradiction
  intro no
  let Q : I → Prop := fun j => j=i
  have nc : ¬Constant a Q := by
    rintro ⟨k,h,g⟩
    have e : k=i := h
    subst k
    exact no (.inl (g x))
  have hfree : ∀ j, J j → Free a Q j x := by
    rintro j u ⟨k,v,h⟩
    have e : k=i := v
    subst k
    exact no (.inr ⟨j,u,h⟩)
  exact joint ma hs nc hfree ⟨i,rfl,t⟩

theorem binary_of_local [Nonempty W] (h : Local a) {s : List I} (hs : Total s) :
    BinaryComplete a := by
  intro b pair
  have extend_list : ∀ t : List I, ∃ w, ∀ i, i ∈ t → a w i = b i := by
    intro t
    induction t with
    | nil => exact ⟨Classical.ofNonempty,fun i u => (List.not_mem_nil u).elim⟩
    | cons i t ih =>
      obtain ⟨x,hx⟩ := ih
      have ex : ∃ y, a y i = b i ∧ EqOn a (fun j => j ∈ t) x y := by
        apply Classical.byContradiction
        intro no
        have bad : a x i ≠ b i := fun e => no ⟨x,e,fun _ _ => rfl⟩
        have g : Determined a (EqOn a (fun j => j ∈ t)) x i := by
          intro y p
          have hy : a y i ≠ b i := fun e => no ⟨y,e,p⟩
          have two : ∀ a b c : Bool, a≠c → b≠c → a=b := by decide
          exact two _ _ _ bad hy
        rcases h x i _ g with u|⟨j,r,w⟩
        · obtain ⟨y,e,_⟩ := pair i i
          exact bad ((u y).trans e)
        · obtain ⟨y,e,f⟩ := pair j i
          exact bad ((w y ((hx j r).trans e.symm)).trans f)
      obtain ⟨y,u,g⟩ := ex
      refine ⟨y,?_⟩
      intro j v
      rcases List.mem_cons.mp v with rfl|v
      · exact u
      · exact (g j v).symm.trans (hx j v)
  obtain ⟨w,t⟩ := extend_list s
  exact ⟨w,fun i => t i (hs i)⟩

def maj (x y z : Bool) := if x=y then x else z

theorem majority_of_binary (h : BinaryComplete a) : ∃ m, Majority a m := by
  have two : ∀ u v w r s t : Bool,
      (u=maj u v w ∧ r=maj r s t) ∨
      (v=maj u v w ∧ s=maj r s t) ∨
      (w=maj u v w ∧ t=maj r s t) := by decide
  have g : ∀ x y z, ∃ w, ∀ i, a w i = maj (a x i) (a y i) (a z i) := by
    intro x y z
    apply h
    intro i j
    rcases two (a x i) (a y i) (a z i) (a x j) (a y j) (a z j) with p|p|p
    · exact ⟨x,p⟩
    · exact ⟨y,p⟩
    · exact ⟨z,p⟩
  exact ⟨fun x y z => (g x y z).choose,fun x y z => (g x y z).choose_spec⟩

theorem local_iff [Nonempty W] {s : List I} (hs : Total s) :
    Local a ↔ ∃ m, Majority a m :=
  ⟨fun h => majority_of_binary (binary_of_local h hs),
   fun ⟨_,g⟩ => local_of_med (med_of_majority g) hs⟩

theorem binary_iff [Nonempty W] {s : List I} (hs : Total s) :
    BinaryComplete a ↔ ∃ m, Majority a m :=
  ⟨majority_of_binary,fun h => binary_of_local ((local_iff hs).mpr h) hs⟩

#print axioms local_of_med
#print axioms binary_of_local
#print axioms majority_of_binary
#print axioms local_iff
#print axioms binary_iff
end TP01.Signed
