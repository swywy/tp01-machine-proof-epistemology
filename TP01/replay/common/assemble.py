#!/usr/bin/env python3
"""Construct a separately named adaptation of selected public lemmas.

Read ONLY the pinned Apache-2.0 licensed source supplied by the reviewer.
The upstream proof of the final theorem is not used as a premise.
Line numbers refer to commit aa88a549a5c17fce7cc97aef62949ebab69e2fb9.
"""
from pathlib import Path
import argparse
import hashlib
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
    # Stage k in the Lean implementation corresponds to k+1 in the note.
    # Change q to half the dimension of the shift group.
    ls[184]="@[irreducible] def qParam (k : ℕ) : ℕ := 2 ^ (32*(k+1)-1)"
    # P=mD and N₀=40m³L, as opposed to 2mD and 80m³L.
    change(218,"(2 * mParam k * (2 * (2 * mParam k * (4", "(mParam k * (2 * (2 * mParam k * (4")
    change(224,"2 * mParam k","mParam k")
    change(249,"80 *","40 *")
    change(271,"(mParam k + 1) * D0 k < PParam k","(mParam k + 1) * D0 k < 2 * PParam k")
    change(362,"80 *","40 *")
    change(405,"hub k j u < PParam k","hub k j u < 2 * PParam k")
    preamble=take(1,15)+"""
/-
Modified for TP01. Donor code: Ilia Pauzner, public proof of the lower-density
refutation of Erdős 741, at commit aa88a549. Uses selected portions only.
Changes: namespace, imports, metadata, q, periods, scales, W and hub bounds,
an exact digit cardinality lemma, and any compatibility edits in assemble.py.
This is not the unmodified original result.
-/
import Cube
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped Pointwise
open Set
namespace TP01.Common
"""
    pre=preamble+take(79,234)+"""
theorem m_eq (k : ℕ) : mParam k = 2^(32*(k+1)) := by
  rw [mParam,qParam,← pow_succ',show 32*(k+1)-1+1=32*(k+1) by omega]

lemma mParam_ge_four (k : ℕ) : 4 ≤ mParam k := by
  rw [m_eq]
  exact Nat.pow_le_pow_right (n:=2) (by omega) (show 2≤32*(k+1) by omega)
"""+take(237,367)
    pre+="""
def shiftsW (k : ℕ) : Finset ℕ := Cube.shifts (mParam k) (32*(k+1)) (k+1)
def Slot (k w : ℕ) : Prop :=
  ∃ u ∈ shiftsW k, ∃ x : ℕ, x < D0 k - QParam k ∧ w % PParam k = u * D0 k + x
"""
    change(369,"w % PParam k < DHalf k","Slot k w")
    pre+=take(368,528)+"""
lemma baseW_size (k : ℕ) (cfg : Cfg k) :
    (baseWFinset k cfg).card = (BParam k-1)^(d0Param k) * (8 * mParam k^2) := by
  have hm4 := mParam_ge_four k
"""+take(534,545)+"  exact hcard\n\n"+take(725,731)+"""
#print axioms m_eq
#print axioms scale_chain
#print axioms linForm_hub_add
#print axioms GadgetK_subset_Ico
#print axioms exists_cfg_of_partition
#print axioms mem_baseWFinset
#print axioms baseW_size
#print axioms pow_le_pred_pow_add
end TP01.Common
"""
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b",pre):
        raise ValueError("Unexpected unsafe marker")
    return pre

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file",type=Path)
    cli.add_argument("out",type=Path)
    args=cli.parse_args()
    src=build(args.file.read_bytes())
    args.out.write_text(src,encoding="utf-8")
    print("Adapted source SHA256",hashlib.sha256(src.encode()).hexdigest())
