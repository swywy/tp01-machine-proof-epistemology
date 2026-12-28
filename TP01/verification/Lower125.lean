/-
TP-01. Case 125: an explicit bridge to the historical exponent cut-off.
Independent Lean implementation, not a claim to a new density result.
The proof strategy (split into high / low digits, compare near powers,
contract on chosen scales) is that of Tsoukalas et al., arXiv:2605.22763v2,
pp.34-35, and the AlphaProof Nexus 125 materials. Here we work over natural
numbers, use elementary integer pigeonholing and a fixed 11/12 contraction.
LowerZero means that arbitrarily large prefixes have frequency below
every positive reciprocal integer. This does not determine upper density.
Lean 4.27.0. Dependencies: Std and Gap.lean only.
-/
import Gap
set_option autoImplicit false

namespace TP01.Lower125
open Gap

theorem pigeon (n : Nat) (f : Nat → Nat) (h : ∀ i, i≤n → f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f i=f j := by
  induction n generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (h 0 (Nat.le_refl _)))
  | succ n ih =>
    by_cases ex : ∃ i, i≤n ∧ f i=f (n+1)
    · obtain ⟨i,hi,he⟩ := ex
      exact ⟨i,n+1,by omega,Nat.le_refl _,he⟩
    have diff : ∀ i, i≤n → f i≠f (n+1) := fun i hi e => ex ⟨i,hi,e⟩
    let g := fun i => if f i=n then f (n+1) else f i
    have bound : ∀ i, i≤n → g i<n := by
      intro i hi
      have d := diff i hi
      have a := h i (by omega)
      have b := h (n+1) (Nat.le_refl _)
      unfold g
      split <;> omega
    obtain ⟨i,j,ij,jl,ge⟩ := ih g bound
    refine ⟨i,j,ij,by omega,?_⟩
    have di := diff i (by omega)
    have dj := diff j jl
    unfold g at ge
    split at ge <;> split at ge <;> omega

private theorem bucket (i : Nat) : ∃ p : Nat, 4^p ≤ 3^i ∧ 3^i < 4 * 4^p := by
  induction i with
  | zero => exact ⟨0,by decide⟩
  | succ i ih =>
    obtain ⟨p,lo,hi⟩ := ih
    rw [Nat.pow_succ]
    by_cases q : 3^i*3 < 4*4^p
    · exact ⟨p,by omega,q⟩
    · exact ⟨p+1,by rw [Nat.pow_succ]; omega⟩

private theorem close_bin {a b u v L : Nat} (bp : 0<b) (vp : 0<v)
    (ab : b≤a) (eq : L*a/b=L*(a*u)/(b*v)) :
    ∃ z, L≤z ∧ z*u ≤ (z+1)*v ∧ z*v ≤ (z+1)*u := by
  let z := L*a/b
  have zp : L≤z := (Nat.le_div_iff_mul_le bp).mpr (Nat.mul_le_mul_left L ab)
  have l1 : b*z ≤ L*a := Nat.mul_div_le _ _
  have l2 : b*v*z ≤ L*a*u := by
    unfold z
    rw [eq,Nat.mul_assoc L a u]
    exact Nat.mul_div_le _ _
  have r1 : L*a < b*(z+1) := Nat.lt_mul_div_succ _ bp
  have r2 : L*a*u < b*v*(z+1) := by
    unfold z
    rw [eq,Nat.mul_assoc L a u]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos bp vp)
  refine ⟨z,zp,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ bp
    have h := Nat.le_trans (Nat.mul_le_mul_right u l1) (Nat.le_of_lt r2)
    rw [Nat.mul_assoc b z u,Nat.mul_assoc b v _,Nat.mul_comm v (z+1)] at h
    exact h
  · apply Nat.le_of_mul_le_mul_left _ bp
    have h := Nat.le_trans l2 (Nat.mul_le_mul_right u (Nat.le_of_lt r1))
    rw [Nat.mul_assoc b v z,Nat.mul_comm v z,Nat.mul_assoc b (z+1) u] at h
    exact h

def Close (L u v M δ : Nat) : Prop :=
  4≤M ∧ M≤u ∧ u≤M+δ ∧ M≤v ∧ v≤M+δ ∧ L*δ≤M

private theorem close_choose {u v L z : Nat} (up : 9≤u) (lp : 1≤L) (lz : L≤z)
    (h1 : z*u≤(z+1)*v) (h2 : z*v≤(z+1)*u) :
    ∃ M δ, Close L u v M δ := by
  rw [Nat.succ_mul] at h1 h2
  by_cases c : u≤v
  · have h := Nat.mul_le_mul_right (v-u) lz
    rw [Nat.mul_sub z] at h
    exact ⟨u,v-u,by unfold Close; omega⟩
  · have h := Nat.mul_le_mul_right (u-v) lz
    have n := Nat.mul_le_mul_right (u-v) lp
    rw [Nat.one_mul] at n
    rw [Nat.mul_sub z] at h
    exact ⟨v,u-v,by unfold Close; omega⟩

/-- Quantitative near powers from 4L+1 buckets of exponents. -/
theorem near_powers (L : Nat) (lp : 1≤L) :
    ∃ k m M δ, Close L (3^k) (4^m) M δ := by
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice (fun i => bucket (2*i))
  let f := fun i => L*3^(2*i)/4^(p i)
  have bound : ∀ i, i≤4*L → f i<4*L := by
    intro i _
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<4))).mpr
    have h := Nat.mul_lt_mul_of_pos_left (hp i).2 lp
    rw [← Nat.mul_assoc, Nat.mul_comm L 4] at h
    exact h
  obtain ⟨i,j,ij,_,eq⟩ := pigeon (4*L) f bound
  have pij : p i≤p j := by
    apply Nat.le_of_not_lt
    intro gt
    have a := Nat.pow_le_pow_right (n:=4) (by decide) gt
    have b := Nat.pow_le_pow_right (n:=3) (by decide)
      (show 2*i≤2*j by omega)
    have c := (hp i).1
    have d := (hp j).2
    rw [Nat.pow_succ] at a
    omega
  let k := 2*j-2*i
  let m := p j-p i
  have eu : 3^(2*j)=3^(2*i)*3^k := by rw [←Nat.pow_add,show 2*i+k=2*j by unfold k;omega]
  have ev : 4^(p j)=4^(p i)*4^m := by rw [←Nat.pow_add,Nat.add_sub_of_le pij]
  unfold f at eq
  rw [eu,ev] at eq
  obtain ⟨z,hz,low,high⟩ := close_bin (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    (hp i).1 eq
  have hk : 3^2 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  obtain ⟨M,δ,h⟩ := close_choose hk lp hz low high
  exact ⟨k,m,M,δ,h⟩

/-- A cut into a high part (again a finite sum of distinct powers)
    and a low part satisfying the finite geometric bound. -/
theorem split_digits {b s x : Nat} (hb : 1<b) (h : Powers b s x) (k : Nat) :
    ∃ a r, Powers b (s-k) a ∧ x=b^k*a+r ∧ (b-1)*r+b^(min s k)≤b^k := by
  induction h with
  | nil s =>
    exact ⟨0,0,.nil _,by simp,by simpa using Nat.pow_le_pow_right (n:=b) (by omega) (Nat.min_le_right s k)⟩
  | @put i s x si _ ih =>
    obtain ⟨a,r,ha,ex,hg⟩ := ih
    have sub : min s k ≤ min (i+1) k := by omega
    have hsub := Nat.pow_le_pow_right (n:=b) (by omega) sub
    by_cases small : i<k
    · have ei : min (i+1) k=i+1 := by omega
      have es : min s k=s := by omega
      rw [ei] at hg
      have hp := Nat.pow_le_pow_right (n:=b) (by omega) si
      have he : (b-1)*b^i+b^i=b^(i+1) := by
        rw [← Nat.succ_mul, (show (b-1).succ = b by omega),Nat.pow_succ,Nat.mul_comm]
      refine ⟨a,b^i+r,powers_weaken ha (by omega),by omega,?_⟩
      rw [Nat.mul_add,es]
      omega
    · have ei : i+1-k=i-k+1 := by omega
      rw [ei] at ha
      refine ⟨b^(i-k)+a,r,.put (by omega) ha,?_,by omega⟩
      rw [Nat.mul_add,←Nat.pow_add,Nat.add_sub_of_le (show k≤i by omega)]
      omega

def Cover (X : Nat → Prop) (N M B : Nat) : Prop :=
  ∀ x, X x → x < M*N → ∃ y, X y ∧ y<N ∧ M*y≤x ∧ x<M*y+B

private theorem finite_interval {u v M δ N x a b r t : Nat}
    (h : Close (24*N+24) u v M δ) (hx : x=u*a+r+(v*b+t))
    (hr : 2*r+1≤u) (ht : 3*t+1≤v) (hn : x<M*N) :
    a+b<N ∧ M*(a+b)≤x ∧ x<M*(a+b)+(11*M/12) := by
  obtain ⟨m4,lu,uu,lv,uv,c⟩ := h
  have a1 := Nat.mul_le_mul_right a lu
  have b1 := Nat.mul_le_mul_right b lv
  have low : M*(a+b) ≤ x := by rw [Nat.mul_add]; omega
  have ab : a+b<N := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt low hn)
  have a2 := Nat.mul_le_mul_right a uu
  have b2 := Nat.mul_le_mul_right b uv
  rw [Nat.add_mul] at a2 b2
  have extra := Nat.mul_le_mul_left δ (Nat.le_of_lt ab)
  rw [Nat.mul_add] at extra
  rw [Nat.add_mul, Nat.mul_assoc 24 N δ, Nat.mul_comm N δ] at c
  refine ⟨ab,low,?_⟩
  rw [Nat.mul_add]
  omega

theorem scale_cover (N : Nat) :
    ∃ M B, 4≤M ∧ 12*B≤11*M ∧ Cover (sums 0) N M B := by
  obtain ⟨k,m,M,δ,hc⟩ := near_powers (24*N+24) (by omega)
  refine ⟨M,11*M/12,hc.1,Nat.mul_div_le _ _,?_⟩
  rintro x ⟨y,z,hy,hz,hx⟩ hn
  obtain ⟨a,r,ha,ey,hr⟩ := split_digits (by decide : 1<3) hy k
  obtain ⟨b,t,hb,ez,ht⟩ := split_digits (by decide : 1<4) hz m
  simp only [Nat.zero_sub] at ha hb
  simp only [Nat.zero_min,Nat.pow_zero] at hr ht
  refine ⟨a+b,⟨a,b,ha,hb,rfl⟩,?_⟩
  exact finite_interval hc (by rw [←hx,ey,ez]) hr ht hn

theorem count_bound (X : Nat → Prop) (a t : Nat) :
    count X (a+t) ≤ count X a+t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [←Nat.add_assoc, count]
    split <;> omega

theorem count_flat (X : Nat → Prop) {a b : Nat} (ab : a≤b)
    (gap : ∀ x, a≤x → x<b → ¬X x) : count X b=count X a := by
  induction ab with
  | refl => rfl
  | @step n an ih =>
    have stop := gap n an (Nat.lt_succ_self _)
    rw [count, if_neg stop, Nat.add_zero]
    exact ih (fun x lo hi => gap x lo (Nat.lt_succ_of_lt hi))

theorem count_mono {X Y : Nat → Prop} (sub : ∀ n, X n → Y n) (N : Nat) :
    count X N ≤ count Y N := by
  induction N with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count]
    by_cases h : X n
    · rw [if_pos h,if_pos (sub n h)]
      omega
    · rw [if_neg h]
      split <;> omega

theorem count_cover {X : Nat → Prop} {N M B : Nat} (bs : B≤M)
    (cover : Cover X N M B) : count X (M*N)≤B*count X N := by
  have block : ∀ n, n<N → ∀ x, M*n≤x → x<M*(n+1) → X x →
      X n ∧ x<M*n+B := by
    intro n nN x low high hx
    have xn := Nat.lt_of_lt_of_le high (Nat.mul_le_mul_left M nN)
    obtain ⟨y,hy,_,lo,hi⟩ := cover x hx xn
    have yh : y<n+1 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt lo high)
    have ny : n<y+1 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=M)
      rw [Nat.mul_succ]
      omega
    have eq : y=n := by omega
    exact eq ▸ And.intro hy hi
  suffices ∀ n, n≤N → count X (M*n) ≤ B*count X n from this N (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; simp [count]
  | succ n ih =>
    intro hn
    have prev := ih (by omega)
    have atn := block n hn
    rw [count]
    by_cases h : X n
    · have flat : count X (M*(n+1))=count X (M*n+B) := by
        apply count_flat X (by rw [Nat.mul_succ];omega)
        intro x l u hx
        have := (atn x (by omega) u hx).2
        omega
      rw [flat, if_pos h, Nat.mul_succ B]
      exact Nat.le_trans (count_bound X (M*n) B) (Nat.add_le_add_right prev B)
    · have flat : count X (M*(n+1))=count X (M*n) :=
        count_flat X (by rw [Nat.mul_succ];omega) fun x l u hx => h (atn x l u hx).1
      rw [flat,if_neg h,Nat.add_zero]
      exact prev

theorem contract (N : Nat) :
    ∃ M, 4≤M ∧ 12*count (sums 0) (M*N) ≤ 11*(M*count (sums 0) N) := by
  obtain ⟨M,B,hM,hB,h⟩ := scale_cover N
  have small := count_cover (by omega) h
  have a := Nat.mul_le_mul_left 12 small
  have b := Nat.mul_le_mul_right (count (sums 0) N) hB
  rw [Nat.mul_assoc,Nat.mul_assoc] at b
  exact ⟨M,hM,Nat.le_trans a b⟩

private theorem relax {a b i M N : Nat} (old : (11+i)*a ≤ 11*N)
    (new : 12*b≤11*(M*a)) : (11+(i+1))*b ≤ 11*(M*N) := by
  have ha := Nat.mul_le_mul_left M old
  rw [Nat.mul_left_comm M (11+i),Nat.mul_left_comm M 11,Nat.add_mul] at ha
  have extra := Nat.mul_le_mul_left i (show b≤M*a by omega)
  rw [Nat.add_mul,Nat.succ_mul i]
  omega

/-- An elementary reciprocal bound avoids assuming convergence,
    logarithms, real numbers, or an actual infinite sequence. -/
theorem sparse_prefix (N₀ i : Nat) :
    ∃ N, N₀<N ∧ (11+i)*count (sums 0) N≤11*N := by
  induction i with
  | zero =>
    have h := count_bound (sums 0) 0 (N₀+1)
    simp only [Nat.zero_add,count.eq_1] at h
    exact ⟨N₀+1,Nat.lt_succ_self _,Nat.mul_le_mul_left 11 h⟩
  | succ i ih =>
    obtain ⟨N,hN,old⟩ := ih
    obtain ⟨M,hM,new⟩ := contract N
    have bigger := Nat.mul_le_mul_right N (show 1≤M by omega)
    rw [Nat.one_mul] at bigger
    exact ⟨M*N,by omega,relax old new⟩

def LowerZero (X : Nat → Prop) : Prop :=
  ∀ K N₀ : Nat, ∃ N, N₀<N ∧ K*count X N<N

theorem lower_zero : LowerZero (sums 0) := by
  intro K N₀
  obtain ⟨N,hN,h⟩ := sparse_prefix N₀ (11*K+1)
  rw [Nat.add_mul,Nat.succ_mul (11*K),Nat.mul_assoc 11 K] at h
  refine ⟨N,hN,?_⟩
  by_cases q : count (sums 0) N=0
  · rw [q,Nat.mul_zero]
    omega
  · omega

theorem lower_zero_sub {X Y : Nat → Prop} (low : LowerZero X)
    (sub : ∀ n, Y n → X n) : LowerZero Y := by
  intro K N₀
  obtain ⟨N,hN,h⟩ := low K N₀
  exact ⟨N,hN,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K (count_mono sub N)) h⟩

theorem lower_zero_every_start (s : Nat) : LowerZero (sums s) :=
  lower_zero_sub lower_zero (included s)

#print axioms pigeon
#print axioms near_powers
#print axioms split_digits
#print axioms scale_cover
#print axioms count_bound
#print axioms count_mono
#print axioms count_cover
#print axioms contract
#print axioms sparse_prefix
#print axioms lower_zero
#print axioms lower_zero_sub
#print axioms lower_zero_every_start
end TP01.Lower125
