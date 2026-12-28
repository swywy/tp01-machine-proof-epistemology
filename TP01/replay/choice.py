#!/usr/bin/env python3
"""Recheck locations of explicit #12(ii) choices in a pinned release.

This script checks the material needed for manual reading. It cannot
reconstruct the hidden witness from a proof of an existential in Prop.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import unicodedata

from public_check import CFG, digest, require
from acquire import PDF, PDF_HASH, PDF_V1, PDF_V1_HASH

RULES=[
    (48,50,"predicate",["IsGood","Infinite"]),
    (112,119,"same_block",["sarkozy_case_same","b + d > 2 * a"]),
    (243,243,"public_prime_bounds",["sarkozy_primes","p n > 2","p n ≤ 2^(n+2)"]),
    (244,245,"prime_choice",["Nat.exists_prime_lt_and_le_two_mul (2^ (and + 1))","exact ⟨A,"]),
    (284,291,"residues_and_product",["sarkozy_CRT","P_n_def","p n * ∏ m ∈ Finset.range n, p m"]),
    (329,336,"block_definition",["B_n_props","Icc (10 * M n) (14 * M n)","C n % (P_n_def p n)"]),
    (421,424,"radius",["exists_valid_M_seq","Nat.ceil (3 / c) + 1","2^(A_nat * (n + 2 * A_nat)^2)","use M"]),
    (623,624,"count_lemma",["B_seq_ncard","4 * M n / P_n_def p n - 1"]),
    (637,647,"block_choice",["exists_M_n_and_B_n","exists_valid_M_seq c","let B := fun n =>","use B, M"]),
    (689,704,"parameter_link",["exists_sarkozy_seq_aux",":= sarkozy_primes",":= sarkozy_CRT p",
           ":= exists_M_n_and_B_n c","use B, p, M"]),
    (741,752,"union",["exists_sarkozy_seq_aux c","exists_good_set_dense_c_lt_1","exists_sarkozy_seq c",
                     "use ⋃ n, B n","sarkozy_implies_good"]),
    (762,779,"final_parameter",["theorem target_theorem_0","answer(False)","let c' := min c (1/2)",
                                 "exists_good_set_dense_c_lt_1 c'"])
]
def body(nexus):
    item=CFG["cases"]["APN12B"]
    src=nexus/item["path"]
    require(digest(src)==item["sha256"],"Wrong APN12B source")
    lines=src.read_text(encoding='utf-8').splitlines(keepends=True)
    anchors=[]
    for a,b,name,marks in RULES:
        t=''.join(lines[a-1:b])
        require(all(x in t for x in marks),name)
        anchors.append(dict(label=name,lines=[a,b],span_sha256=hashlib.sha256(t.encode()).hexdigest(),
          url=CFG['repo']+'/blob/'+CFG['commit']+'/'+item["path"]+f'#L{a}-L{b}'))
    return dict(source=item["url"],sha256=item["sha256"],locations=anchors)
def article(path,v):
    import fitz
    link,sha=(PDF_V1,PDF_V1_HASH) if v==1 else (PDF,PDF_HASH)
    require(digest(path)==sha,'Wrong article '+str(v))
    with fitz.open(path) as doc:
        pages={j:re.sub(r'\s+','',unicodedata.normalize("NFKC",doc[j-1].get_text()))
               for j in range(30+v,33+v)}
    checks=[
      ('statement',30+v,'Erdős#12-(ii)'),
      ('one_set',30+v,'Theorem(ii).Thereexistsaninfiniteset'),
      ('any_epsilon',32,'foranyε>0'),
      ('fix_c',32,'Letc∈(0,1)'),
      ('alphabet',31+v,'m≥2satisfyingm>(2m+1)1−c/2'),
      ('dimension',31+v,'(k+10)4'),
      ('sphere',31+v,'squarednorm'),
      ('comment',32+v,'forpresentation')
    ]
    hits=[]
    for item,page,mark in checks:
        require(mark in pages[page],item+': page '+str(page))
        hits.append(dict(label=item,page=page,url=link+'#page='+str(page)))
    return dict(pdf=link,sha256=sha,locations=hits)
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ('nexus','v1','v2','save-evidence'):
        ap.add_argument('--'+k,required=True,type=Path)
    a=ap.parse_args()
    data=dict(id='TP01-T19',commit=CFG['commit'],code=body(a.nexus),v1=article(a.v1,1),v2=article(a.v2,2),
        scope='Pinned bytes and reading locations only. No judgement of witness identity or authorial intention.')
    a.save_evidence.mkdir(parents=True,exist_ok=True)
    (a.save_evidence/'choices-12.json').write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(len(RULES),'Lean and',len(data['v1']['locations'])+len(data['v2']['locations']),'PDF anchors matched.')
if __name__=='__main__':main()
