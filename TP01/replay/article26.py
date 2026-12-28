#!/usr/bin/env python3
"""Recover the #26 text window, including its artifact link, from each pinned PDF.
Use the page image (not these lossy strings) to interpret the typeset product."""
from pathlib import Path
from printed_check import HEADER
from acquire import PDF,PDF_HASH,PDF_V1,PDF_V1_HASH
from public_check import digest,require
import argparse,hashlib,json,unicodedata,re
def section(path,version):
    import fitz
    url,pin=(PDF_V1,PDF_V1_HASH) if version==1 else (PDF,PDF_HASH)
    require(digest(path)==pin,"Article pin")
    with fitz.open(path) as doc:
        pages=[re.sub(r"\s+","",unicodedata.normalize("NFKC",doc[n-1].get_text()))
          .removeprefix(HEADER).removesuffix(str(n)) for n in range(38,39+version)]
    raw="".join(pages)
    part=raw[raw.index("Erdős#26,MoreGeneralVariant"):raw.index("Erdős#846")]
    anchors={"where":"Erdős#26,MoreGeneralVariant","quantifier":"forallk≥1",
             "condition":"upperasymptoticdensity","primes":"q1≥29","product":"Pm=Î10Jmj=1qj",
             "CRT":"Rm≡−j(modqj)for1≤j≤10Jm","length":"wecancomputeablocklength",
             "term":"A(i)=Rm+(i−Jm+1)Pm","end":"0.1+0.2+129≈0.334",
             "link":"erdos_26.variants.tenenbaum.lean"}
    where={}
    for key,token in anchors.items():
        require(token in part,token)
        where[key]=[38+j for j,t in enumerate(pages) if token in t]
        require(where[key],key)
    return {"url":url,"pdf_sha256":pin,"locations":where,"normalized_length":len(part),
            "normalized_section_sha256":hashlib.sha256(part.encode()).hexdigest()}
def run(a,b):
    old,new=section(a,1),section(b,2)
    require(old["normalized_section_sha256"]==new["normalized_section_sha256"]
        =="ce08567e184eca1049321cb6d57042138ab477a210a2aff44906951d49a5c985",
        "Revisit article comparison, PDF parser or pins.")
    return {"v1":old,"v2":new,"scope":"Lossy extracted text. NFKC, remove whitespace, headers and footers. "
        "Do not infer layout, powers or lower limits from text alone."}
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("v1",type=Path)
    p.add_argument("v2",type=Path)
    p.add_argument("--save",type=Path)
    a=p.parse_args()
    r=run(a.v1,a.v2)
    if a.save:a.save.write_text(json.dumps(r,indent=2,ensure_ascii=False)+"\n")
    print("PASS #26 section",r["v2"]["normalized_length"],"normalized code points")

