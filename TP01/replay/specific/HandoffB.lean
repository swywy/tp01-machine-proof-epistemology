/- The directly imported APN predicates are held true throughout.
Any finite number of exact CRT representatives, entire blocks,
membership tests and prime entries is allowed, at any positions. -/
import ValidB
import SelectorCost
set_option autoImplicit false
set_option linter.style.copyright false
set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false
open Set Filter Erdos12
namespace TP01.NamedB
open Quadratic Selector TP01.Test
open Cubic (allExponents)
noncomputable section
variable {p q : Data} {m n : ℕ} {c : ℝ}

theorem minimal {v : primeSpec p} {w : primeSpec q} (h : same n p q) {i : ℕ}
    (l : i<n) : residues p v i ≤ residues q w i := by
  apply Nat.find_min'
  have z := residues_fit q w i
  exact ⟨by rw [h i l];exact z.1,fun j e => by rw [h _ (e.trans l)];exact z.2 j e⟩

theorem residues_agree {v : primeSpec p} {w : primeSpec q} (h : same n p q) :
    same n (residues p v) (residues q w) :=
  fun _ l => (minimal h l).antisymm (minimal (fun j t => (h j t).symm) l)

theorem block_agrees (a : ℕ) {v : primeSpec p} {w : primeSpec q} (h : same n p q)
    {i : ℕ} (l : i<n) :
    block a p (residues p v) i = block a q (residues q w) i := by
  have b := products (h.shrink (Nat.succ_le_of_lt l))
  rw [mass_eq,mass_eq] at b
  rw [block,block,b,residues_agree (v:=v) (w:=w) h i l]

theorem inclusion (t : 0<c) {v : primeSpec p} {w : primeSpec q} (h : same n p q)
    {x : ℕ} (l : x<n) (e : x∈witness c p v) : x∈witness c q w := by
  obtain ⟨i,b⟩ := mem_iUnion.mp e
  have y : i ≤ radius (parameter c) i :=
    (strict_radius ((show 2≤4 by decide).trans (integer_size t).1)).id_le i
  have d := b.1.1
  have r : i<n := by omega
  apply mem_iUnion_of_mem i
  rw [←block_agrees _ (v:=v) (w:=w) h r]
  exact b

def together (c : ℝ) (n : ℕ) (x y : Room p m) :=
  same n x.1 y.1 ∧
  same n (residues x.1 x.2.1) (residues y.1 y.2.1) ∧
  (∀ i<n, block (parameter c) x.1 (residues x.1 x.2.1) i =
    block (parameter c) y.1 (residues y.1 y.2.1) i) ∧
  (∀ i<n, i∈witness c x.1 x.2.1 ↔ i∈witness c y.1 y.2.1)

theorem agreement (t : 0<c) (x y : Room p m) :
    together c n x y ↔ same n x.1 y.1 := by
  refine ⟨And.left,fun h => ⟨h,residues_agree h,fun _ r => block_agrees _ h r,?_⟩⟩
  exact fun _ l => ⟨inclusion t h l,inclusion t (fun j r => (h j r).symm) l⟩

def inspect (c : ℝ) : Method (Room p m) :=
  fun f => ∀ x, ∃ n, ∀ y, together c n x y → (f x ↔ f y)

def usable (c : ℝ) : Pred (Room p m) :=
  fun x => allExponents (witness c x.1 x.2.1)

theorem scope (t : 0<c) (x : Room p m) : stage c x.1 x.2.1 := stage_valid t _

theorem exact_read (t : 0<c) : inspect (p:=p) (m:=m) c = Selector.read := by
  funext f
  simp only [inspect,agreement t,Selector.read]

theorem exact_task (t : 0<c) :
    usable (p:=p) (m:=m) c = judge (parameter c) := by
  have h := (show 2≤4 by decide).trans (integer_size t).1
  funext x
  exact propext (criterion h (envelope x) (measured h (envelope x) (residues _ x.2.1)))

theorem price (t : 0<c) (x : Room p m) : usable c x ↔ ∀ k, rare (heavy x.1 k) := by
  rw [exact_task t]
  exact by_frequency ((show 2≤4 by decide).trans (integer_size t).1) (envelope x)

theorem twins (t : 0<c) (v : primeSpec p) (m : ℕ) :
    ∃ x y : Room p m, together c m x y ∧ usable c x ∧ ¬usable c y := by
  have h := (show 2≤4 by decide).trans (integer_size t).1
  obtain ⟨x,y,u,w⟩ := both v have_prime h m
  refine ⟨x,y,(agreement t x y).mpr (fun i l =>
    (x.2.2 i l).symm.trans (y.2.2 i l)),?_⟩
  rw [exact_task t]
  exact ⟨u,w⟩

theorem cost (t : 0<c) (v : primeSpec p) (m : ℕ) :
    Height (inspect (p:=p) (m:=m) c) 3 (usable c) ∧
    ¬Height (inspect (p:=p) (m:=m) c) 2 (usable c) := by
  rw [exact_read t,exact_task t]
  exact ⟨triple_limit _,obstruction v have_prime
    ((show 2≤4 by decide).trans (integer_size t).1) _⟩

#print axioms minimal
#print axioms residues_agree
#print axioms block_agrees
#print axioms inclusion
#print axioms agreement
#print axioms scope
#print axioms exact_read
#print axioms exact_task
#print axioms price
#print axioms twins
#print axioms cost
end
end TP01.NamedB
