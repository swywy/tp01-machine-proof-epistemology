/- If a count at n can differ, one window [x_i,x_i^18] contains n.
Inside such a window the smaller thresholds always hold, and the
larger ones fail by x_i^54. Hence every sampled tail is unchanged. -/
import TracesQ
set_option autoImplicit false
open Set Filter
namespace TP01.Sampling.Supply.Calendar
open Thin Range Inquiry Size TP01.Test
noncomputable section
variable {U : Set ℕ} {m : ℕ} {S : Set ℝ} {p : Supply U m}
variable (r : p.Calendar S) (b y : ℕ → Prop)

theorem fixed_quota {n : ℕ} (u : ¬∃ i, r.span i n)
    (j : ℕ) (l : n≤j) (v : j≤p.bound n) : r.quotaAt b j=p.base j := by
  by_contra h
  obtain ⟨i,_,w,q,_⟩ := r.change b h
  have t : r.x i<n := by
    by_contra! t
    have e := max_le (r.ready i).first t
    exact w.not_ge (v.trans (Nat.pow_le_pow_left e 3))
  exact u ⟨i,t.le,l.trans q⟩

theorem fixed_count {n : ℕ} (u : ¬∃ i, r.span i n) :
    cnt (r.out b) n = cnt (r.out y) n := by
  have w := p.local_drop (r.light_quota b) (r.light_quota y) (n:=n)
    (fun j l v => (r.fixed_quota b u j l v).trans (r.fixed_quota y u j l v).symm)
  have a := budget U (r.monotone b) n
  have c := budget U (r.monotone y) n
  unfold out
  omega

theorem transmit {c : ℝ} (q : c∈S) {N : ℕ} (t : tail (r.out b) c N) :
    tail (r.out y) c N := by
  intro n l
  by_cases v : ∃ i, r.span i n
  · obtain ⟨i,u,w⟩ := v
    have x := (r.positive i).trans_le u
    rcases r.holes i c q with low|high
    · obtain ⟨j,g,s,d⟩ := r.later_low b ((r.ready i).first.trans (u.trans w))
      have e : j≤r.x i^54 := by rw [←pow_mul] at s;exact s
      have f := (Sampling.test (x.trans_le (w.trans g)) _ _).mp (t j ((l.trans w).trans g))
      exact ((by norm_num : (1/4:ℝ)<1/2).not_ge
        ((low j (u.trans (w.trans g)) e).trans (f.trans (d.trans p.small)))).elim
    · exact (Sampling.test x _ _).mpr ((high n u).trans (r.lower_span y ⟨u,w⟩))
  · unfold meets
    rw [←r.fixed_count b y v]
    exact t _ l

theorem identical : transcript S (r.out b)=transcript S (r.out y) := by
  refine Prod.ext (funext fun c => propext ((r.profile b c).trans (r.profile y c).symm))
    (funext fun c => funext fun _ => propext ?_)
  exact ⟨r.transmit b y c.2,r.transmit y b c.2⟩

theorem local_bit {n : ℕ} (v : ∀ i < p.bound n, b i ↔ y i) :
    n∈r.out b ↔ n∈r.out y := by
  have u : ∀ l≤n, drop U (r.quotaAt b) l=drop U (r.quotaAt y) l := by
    intro l h
    apply p.local_drop (r.light_quota b) (r.light_quota y)
    intro j _ z
    have s : j ≤ p.bound n := z.trans (Nat.pow_le_pow_left (max_le_max le_rfl h) 3)
    exact le_antisymm (r.quota_comp y (fun i t => (v i (t.trans_le s)).mpr))
      (r.quota_comp b (fun i t => (v i (t.trans_le s)).mp))
  simp only [out,select,Set.mem_setOf_eq]
  rw [u (n-1) (by omega),u n le_rfl]

#print axioms fixed_quota
#print axioms fixed_count
#print axioms transmit
#print axioms identical
#print axioms local_bit
end
end TP01.Sampling.Supply.Calendar
