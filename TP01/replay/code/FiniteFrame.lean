/- The two endpoints can be primitive recursive with a common
critical table, and this remains true after any prescribed finite
prefix of the escaping endpoint has been disclosed. -/
import Controlled
set_option autoImplicit false
open Filter Set
namespace TP01.Effective
open Thin Cubic Range Inquiry Size Scripts
noncomputable section
variable {A : Set ℕ}

theorem want_exact (n : ℕ) : want 1 n=Nat.sqrt n+1 := by
  simp only [want,demand,one_mul,root,Real.nat_floor_real_sqrt_eq_nat_sqrt]

theorem want_pr : Primrec (want 1) :=
  (Primrec.succ.comp Primrec.nat_sqrt).of_eq (fun n => (want_exact n).symm)

theorem patch_excess (h : escapes A) :
    ∀ᶠ n in atTop, Nat.sqrt n ≤ held A (want 1) n := by
  filter_upwards [h.eventually_ge_atTop 3,root_grows.eventually_ge_atTop 1] with n u v
  have z : 0<root n := one_pos.trans_le v
  have b := (le_div_iff₀ z).mp u
  have t : (Nat.sqrt n:ℝ) ≤ root n := Real.nat_sqrt_le_real_sqrt
  have q : Nat.sqrt n+1+Nat.sqrt n ≤ cnt A n := by
    exact_mod_cast (show (Nat.sqrt n:ℝ)+1+Nat.sqrt n ≤ (cnt A n:ℝ) by linarith only [b,v,t])
  rw [held,want_exact]
  omega

theorem patched_pr (a : PrimrecPred fun k => k∈A) (h : escapes A) (R : ℕ) :
    PrimrecPred fun k => k∈patched A 1 R :=
  a.and ((Primrec.nat_le.comp Primrec.id (Primrec.const R)).or
    (select_pr a want_pr (patch_excess h)))

theorem give_frame (a : PrimrecPred fun k => k∈A) (u : P A) (c : critical A)
    (h : escapes A) (m : ℕ) :
    ∃ f : Frame A (table A) A m, f.effective ∧ value f.low.obj.1=1 ∧ f.high.obj.1=A := by
  have g : room A 1 := ⟨2,by norm_num,h.eventually_ge_atTop _⟩
  obtain ⟨R,r,l,b⟩ := ((eventually_forall_ge_atTop.mpr (spare one_pos g)).and
    ((eventually_ge_atTop m).and (eventually_ge_atTop 2))).exists
  have y : lowerFrom (patched A 1 R) 1 R := fun n t => low_target one_pos (by omega) (r _ t) _
  have s := smaller A 1 R
  have e := same_tail_after c s (R:=R) (fun _ v => unchanged v) y (by omega)
  have infi : (patched A 1 R).Infinite := infinite root_grows ⟨1,one_pos,eventually_atTop.mpr ⟨_,y⟩⟩
  have j : ∀ k<m, k ∈ patched A 1 R ↔ k∈A :=
    fun _ t => ⟨fun f => f.1,fun w => ⟨w,.inl (t.le.trans l)⟩⟩
  let low : Cell A (table A) A m := ⟨⟨_,s,hereditary u s infi⟩,e,j⟩
  let big : Cell A (table A) A m := ⟨⟨A,Subset.rfl,u⟩,rfl,fun _ _ => Iff.rfl⟩
  have val := patch_value one_pos g R
  have j' : low.readout := one_pos.trans_eq val.symm
  let f : Frame A (table A) A m := ⟨low,big,s,j',(unbounded_ampleness h).2⟩
  exact ⟨f,⟨patched_pr a h R,a⟩,val,rfl⟩

def challenge (A : Set ℕ) :=
  P A ∧ critical A ∧ escapes A ∧ (PrimrecPred fun k => k∈A) ∧
  ∀ m : ℕ, ∃ f : Frame A (table A) A m, f.effective ∧ value f.low.obj.1=1 ∧ f.high.obj.1=A ∧
    (PrimrecPred fun p : Index × ℕ => p.2 ∈ (f.script p.1).obj.1) ∧
    (¬REPred f.answer) ∧ (¬REPred fun i => ¬f.answer i) ∧
    (∀ i, ∀ᶠ k in atTop, guess i k ↔ f.answer i)

theorem complete (a : PrimrecPred fun k => k∈A) (p : P A) (v : allExponents A) :
    challenge (high A) := by
  have b := high_pr a v
  have u := high_good p v
  have c := high_critical v
  have e := high_escape v
  refine ⟨u,c,e,b,fun m => ?_⟩
  obtain ⟨f,l,w,g⟩ := give_frame b u c e m
  exact ⟨f,l,w,g,f.membership_primitive l,f.two_sides.1,f.two_sides.2,f.correct_guess⟩

#print axioms want_exact
#print axioms want_pr
#print axioms patch_excess
#print axioms patched_pr
#print axioms give_frame
#print axioms complete
end
end TP01.Effective
