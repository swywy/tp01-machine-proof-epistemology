#!/usr/bin/env python3
"""Assemble W*; line references are inclusive, for aa88a549a5c17fce7cc97aef62949ebab69e2fb9.
Names and syntax of some intermediate assertions follow Ilia Pauzner,
who made the original lower-density construction. This adaptation is not
a replay of its theorem. It uses an entirely different coverage argument.
"""
import argparse
import hashlib
from pathlib import Path
import re

SHA="4b3740639627c2916bdd69be8e5a6961d6d1b480a05951cd2cbfb0cf46918027"

def build(raw):
    if hashlib.sha256(raw).hexdigest()!=SHA:raise ValueError("Wrong Pauzner source")
    ls=raw.decode("utf-8").splitlines()
    def take(a,b):
        return "\n".join(s for s in ls[a-1:b] if not s.startswith("@[category"))+"\n"
    def change(i,old,new):
        if ls[i-1].count(old)!=1:raise ValueError(f"Unexpected line {i}")
        ls[i-1]=ls[i-1].replace(old,new)

    # The old P was twice as large for this m and D.
    change(218,"(2 * mParam k * (2 * (2 * mParam k * (4", "(mParam k * (2 * (2 * mParam k * (4")
    change(224,"2 * mParam k","mParam k")
    change(249,"80 *","40 *")
    change(271,"(mParam k + 1) * D0 k < PParam k","(mParam k + 1) * D0 k < 2 * PParam k")
    # J now contains all Q-multiples in the gap between M and N0.
    ls[361]="  {x | M_end k ≤ x ∧ x < N0 k ∧ QParam k ∣ x}"
    # Place each hub in period 1, indexed by its own group.
    for i in [364,382]:
        change(i,"(j.val + 1)","(mParam k + j.val)")
    change(405,"hub k j u < PParam k","hub k j u < 2 * PParam k")
    change(423,"⟨q, hq1, hq_lt, rfl⟩","⟨lo,hi,_⟩")

    out=take(1,15)+"""
/-
Modified for TP01 W*. Selected lines of Ilia Pauzner's lower-density
construction, commit aa88a549. Replaced m, Cfg, periods, J, location of
hubs, selection and label functions, W criterion, endpoint conditions,
and partition extraction. This file has been checked after adaptation.
-/
import Seven
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped Pointwise Classical
open Set
namespace TP01.Exact
"""+take(79,105)+"""
@[irreducible] def level (k : ℕ) := 6*(k+1)
def mParam (k : ℕ) := 7^(level k)
"""+take(187,190)+"""
abbrev Picks (k : ℕ) := {J : Finset (Fin (mParam k)) // Seven.Good (level k) J}
abbrev Cfg (k : ℕ) := Picks k × (Fin (mParam k) → Fin (mParam k) ↪ Fin (2*mParam k))

"""+take(195,198)+"""
lemma RParam_pos (k : ℕ) : 0 < RParam k := by
  unfold RParam
  exact Fintype.card_pos_iff.mpr ⟨⟨Finset.univ, Seven.good_univ _⟩,
    fun _ => Fin.castLEEmb (by omega)⟩

"""+take(206,233)+"""
lemma mParam_ge_four (k : ℕ) : 4 ≤ mParam k := by
  unfold mParam level
  exact (show 4 ≤ 7^1 by decide).trans
    (Nat.pow_le_pow_right (n:=7) (by decide) (by omega))

"""+take(237,308)+"""
noncomputable def coeffPair (k : ℕ) (cfg : Cfg k)
    (p : Fin (mParam k) × Fin (2 * mParam k)) : ℕ :=
  if h : ∃ v, p.1 ∈ cfg.1.val ∧ cfg.2 p.1 v = p.2 then h.choose.val else 0

theorem coeffPair_apply {k : ℕ} (cfg : Cfg k) (j : Fin (mParam k))
    (hj : j ∈ cfg.1.val) (v : Fin (mParam k)) :
    coeffPair k cfg (j,cfg.2 j v) = v.val := by
  have e : ∃ u, j ∈ cfg.1.val ∧ cfg.2 j u = cfg.2 j v := ⟨v,hj,rfl⟩
  rw [coeffPair,dif_pos e]
  exact congrArg Fin.val ((cfg.2 j).injective e.choose_spec.2)

"""+take(326,366)+"""
  {x | ∃ j ∈ cfg.1.val, ∃ v, x = hub k j (cfg.2 j v)}

def Slot (k w : ℕ) : Prop :=
  ∃ u ∈ Seven.shift (level k), ∃ b x : ℕ,
    b < D0 k ∧ x < D0 k ∧ (w+b) % PParam k = u * D0 k + x

def Clean (k w : ℕ) : Prop :=
  ∀ s < d0Param k, digit (BParam k) (w / BParam k) s < BParam k - 1

noncomputable def Wk (k : ℕ) (r : Fin (RParam k)) : Set ℕ :=
  {w | NScale k r.val ≤ w + 2*PParam k ∧ w < NScale k (r.val+1) ∧ Slot k w ∧
    (Clean k w → linForm k (getCfg k r) w % mParam k = 0)}

"""+take(372,411)+"""
  · have hm := mParam_ge_four k
    have : 1 * D0 k ≤ (mParam k+j.val)*D0 k := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : (mParam k+j.val+1)*D0 k ≤ (2*mParam k)*D0 k :=
      Nat.mul_le_mul_right _ (by omega)
    rw [add_mul (mParam k+j.val) 1,one_mul,mul_assoc] at this
    unfold PParam
    omega

"""+take(418,424)+"""
  · exact ⟨lo, hi.trans_le hN0_le⟩
"""+take(429,449)+"""
  have extract : ∀ {S : Set ℕ} (U : Fin (mParam k) → Finset (Fin (2 * mParam k))),
      Seven.Good (level k) (Finset.univ.filter (fun j => mParam k ≤ (U j).card)) →
      (∀ j u, u ∈ U j → hub k j u ∈ S) →
      ∃ r : Fin (RParam k), hubSet k (getCfg k r) ⊆ S := by
    intro S U good inside
    let J := Finset.univ.filter (fun j => mParam k ≤ (U j).card)
    have choose : ∀ j, ∃ f : Fin (mParam k) ↪ Fin (2*mParam k),
        j ∈ J → ∀ v, f v ∈ U j := by
      intro j
      by_cases h : j ∈ J
      · obtain ⟨V,sub,vcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp h).2
        exact ⟨(V.orderEmbOfFin vcard).toEmbedding,fun _ v => sub (V.orderEmbOfFin_mem vcard v)⟩
      · exact ⟨Fin.castLEEmb (by omega), fun e => (h e).elim⟩
    choose f hf using choose
    obtain ⟨r,e⟩ := exists_getCfg_eq k (⟨J,good⟩,f)
    refine ⟨r,?_⟩
    rw [e]
    rintro x ⟨j,hj,v,rfl⟩
    exact inside j _ (hf j hj v)
"""+take(464,472)+"""
  let J₁ := Finset.univ.filter (fun j => mParam k ≤ (U₁ j).card)
  let J₂ := Finset.univ.filter (fun j => mParam k ≤ (U₂ j).card)
  have cov : ∀ j, j ∈ J₁ ∨ j ∈ J₂ := by
    intro j
    simpa [J₁,J₂] using hblock j
  rcases Seven.one_good cov with h|h
  · exact .inl (extract U₁ h (fun _ _ g => (Finset.mem_filter.mp g).2))
  · exact .inr (extract U₂ h (fun _ _ g => (Finset.mem_filter.mp g).2))

"""+take(725,731)+"""
#print axioms RParam_pos
#print axioms scale_chain
#print axioms coeffPair_apply
#print axioms linForm_hub_add
#print axioms hub_bounds
#print axioms GadgetK_subset_Ico
#print axioms exists_cfg_of_partition
end TP01.Exact
"""
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b",out):
        raise ValueError("Unexpected unsafe marker")
    return out

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file",type=Path)
    cli.add_argument("out",type=Path)
    args=cli.parse_args()
    src=build(args.file.read_bytes())
    args.out.write_text(src,encoding="utf-8")
    print("W* assembled source SHA256",hashlib.sha256(src.encode()).hexdigest())
