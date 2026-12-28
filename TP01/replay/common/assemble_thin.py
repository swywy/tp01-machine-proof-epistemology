#!/usr/bin/env python3
"""Adapt the opposite-colour decomposition from the same pinned file.
All slices below are one-based inclusive line numbers. The only use of
the old upper-count proof is as text to be edited and then checked afresh.
"""
from pathlib import Path
import argparse
import hashlib
import re
from assemble import SHA

def build(raw):
    if hashlib.sha256(raw).hexdigest()!=SHA:raise ValueError("Wrong Pauzner source")
    ls=raw.decode("utf-8").splitlines()
    def take(a,b):
        return "\n".join(ls[a-1:b])+"\n"
    def change(i,old,new):
        if ls[i-1].count(old)!=1:raise ValueError(f"Unexpected line {i}")
        ls[i-1]=ls[i-1].replace(old,new)
    for i in [799,805]:
        change(i,"x % PParam k < DHalf k","Slot k x")
    ls[805]="    ⟨by omega, Or.inl (small_slot hlt)⟩"
    for i in [896,897,899]:
        change(i,"hmod_sum","bucket_mem (PParam_dvd_NScale k (r.val+1)) hz_lt")
    s=take(1,15)+"""
/-
Ilia Pauzner, lower-density proof of Erdős 741, commit aa88a549.
Modified for TP01. The old one-slot estimate cannot apply. Use Slot,
bucket_mem and bucket_bound for all shifted slots, changed k dependence,
new constants, and a different conclusion. See assemble_thin.py.
-/
import BucketW
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped Pointwise
open Set
namespace TP01.Common
"""+take(794,831)+"\n"+take(834,836)+"""
    (k+1) * ((A_t + A_t) ∩ Iio (NScale k (r.val + 1))).ncard ≤
      4 * NScale k (r.val + 1) := by
"""+take(839,854)+take(858,858)+"""  let E₂ := buckets k N
"""+take(861,869)+"""    have m2 : x+y ∈ buckets k N → x+y ∈ E₁ ∪ E₂ ∪ E₃ := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_right _ h)
"""+take(878,904)+take(911,917)+"""
  have e1 : (k+1)*E₁.card ≤ N := (Nat.mul_le_mul_right E₁.card
    (show k+1≤2*mParam k by have := stage_le_m k; omega)).trans_eq hE1
  have e2 : (k+1)*E₂.card ≤ 2*N := bucket_bound k N
  have e3 := (Nat.mul_le_mul_right E₃.card (stage_le_m k)).trans hE3
  have total := Nat.mul_le_mul_left (k+1) hncard
  rw [mul_add,mul_add] at total
  omega

#print axioms mem_target_lt_NScale_cases
#print axioms target_sumset_ncard_bound
end TP01.Common
"""
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b",s):
        raise ValueError("Unexpected unsafe marker")
    return s

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file",type=Path)
    cli.add_argument("out",type=Path)
    args=cli.parse_args()
    src=build(args.file.read_bytes())
    args.out.write_text(src,encoding="utf-8")
    print("Adapted source SHA256",hashlib.sha256(src.encode()).hexdigest())
