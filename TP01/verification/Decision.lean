/-
TP01. One decision after an observation. Feasibility across an information
class, and the exact role of an additional unrestricted signal alphabet.
Nonempty actions are used only for the values of unused observations.
-/
import Std
set_option autoImplicit false
namespace TP01.Decision
variable {W V K I : Type} (look : W → V) (allowed : W → K → Prop)
def feasible : Prop := ∃ use : V → K, ∀ w, allowed w (use (look w))
def uniform : Prop := ∀ v, (∃ w, look w=v) → ∃ k, ∀ w, look w=v → allowed w k

theorem one [Nonempty K] : feasible look allowed ↔ uniform look allowed := by
  constructor
  · rintro ⟨f,u⟩ v _
    exact ⟨f v,fun w e => e ▸ u w⟩
  · intro h
    have p : ∀ v, ∃ k, ∀ w, look w=v → allowed w k := by
      intro v
      by_cases t : ∃ w, look w=v
      · exact h v t
      exact ⟨Classical.ofNonempty,fun w e => False.elim (t ⟨w,e⟩)⟩
    exact ⟨fun v => (p v).choose,fun w => (p (look w)).choose_spec w rfl⟩

def signal (I : Type) : Prop :=
  ∃ encode : W → I, ∃ use : V → I → K, ∀ w, allowed w (use (look w) (encode w))
def covers (I : Type) : Prop :=
  ∀ v, (∃ w, look w=v) → ∃ menu : I → K, ∀ w, look w=v → ∃ i, allowed w (menu i)

theorem menu [Nonempty K] : signal look allowed I ↔ covers look allowed I := by
  constructor
  · rintro ⟨e,f,h⟩ v _
    exact ⟨f v,fun w p => ⟨e w,p ▸ h w⟩⟩
  · intro c
    have p : ∀ v, ∃ f : I → K, ∀ w, look w=v → ∃ i, allowed w (f i) := by
      intro v
      by_cases t : ∃ w, look w=v
      · exact c v t
      exact ⟨fun _ => Classical.ofNonempty,fun w e => False.elim (t ⟨w,e⟩)⟩
    have q := fun w => (p (look w)).choose_spec w rfl
    exact ⟨fun w => (q w).choose,fun v => (p v).choose,fun w => (q w).choose_spec⟩

theorem coarser {V' : Type} (f : V → V') :
    feasible (f ∘ look) allowed → feasible look allowed := by
  rintro ⟨u,g⟩
  exact ⟨u ∘ f,g⟩

theorem each [Nonempty K] :
    feasible (id : W → W) allowed ↔ ∀ w, ∃ k, allowed w k := by
  constructor
  · rintro ⟨f,g⟩ w
    exact ⟨f w,g w⟩
  · intro h
    exact ⟨fun w => (h w).choose,fun w => (h w).choose_spec⟩

theorem unobserved :
    feasible (fun _ : W => ()) allowed ↔ ∃ k, ∀ w, allowed w k := by
  constructor
  · rintro ⟨f,g⟩
    exact ⟨f (),g⟩
  · rintro ⟨k,g⟩
    exact ⟨fun _ => k,g⟩

theorem three : (∀ w v : Fin 3, ∃ k : Fin 3, w≠k ∧ v≠k) ∧
    ¬ feasible (fun _ : Fin 3 => ()) (fun w (k : Fin 3) => w≠k) := by
  rw [unobserved]
  decide

#print axioms one
#print axioms menu
#print axioms coarser
#print axioms each
#print axioms unobserved
#print axioms three
end TP01.Decision
