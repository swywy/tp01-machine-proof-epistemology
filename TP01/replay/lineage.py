#!/usr/bin/env python3
"""Compare pinned primary proof text, its credited port and density definitions."""
from pathlib import Path
import argparse
import hashlib
import json
from difflib import SequenceMatcher
from collections import Counter

HERE=Path(__file__).resolve().parent
MAN=json.loads((HERE/"lower-ledger.json").read_text(encoding="utf-8"))

def digest(x):
    return hashlib.sha256(x).hexdigest()

def verified(path,key):
    text=path.read_bytes()
    if digest(text)!=MAN[key]["sha256"]:raise ValueError("Hash mismatch: "+key)
    return text.decode("utf-8").splitlines()

def lines(src,first,last):
    return src[first-1:last]

def clean(src):
    return [t.rstrip() for t in src if t.strip() and not t.startswith(("@[category", "--"))]

def text_hash(ls):
    return digest(("\n".join(ls)+"\n").encode("utf-8"))

def compare(extras):
    def get(key):
        return verified(extras/MAN[key]["name"],key)
    original = get("Pauzner741")
    port = get("OMA741")
    a=clean(lines(original,51,924))
    b=clean(lines(port,26,858))
    changes=Counter(op for op,*_ in SequenceMatcher(None,a,b,autojunk=False).get_opcodes() if op!="equal")
    heads=[t.split(" (")[0] for t,u in zip(a,b) if t!=u]
    if not (len(a)==len(b) and len(heads)==2 and
            [t.removeprefix("@[irreducible] ") for t in a]==b):
        raise ValueError("Investigate helper code")
    at=lines(original,936,967)
    bt=lines(port,865,896)
    if at!=bt:raise ValueError("Investigate final bodies")
    orig_def=lines(get("PauznerDefs"),42,102)
    used_def=lines(get("APNDefs"),42,102)
    if orig_def!=used_def:raise ValueError("Density definitions disagree")
    return {"input_manifest":"replay/lower-ledger.json",
      "helper_code":{"original":[51,924],"credited_port":[26,858],"retained_lines_per_file":len(a),
        "normalization":"Omit blank lines, -- line comments at column 1, and @[category ...] lines. Strip trailing spaces.",
        "difference_blocks":dict(changes),"different_lines":len(heads),
        "different_declarations":heads,"after_removing_two_irreducible_tags":"identical",
        "normalized_sha256":text_hash(b)},
      "concluding_proof_body":{"original":[936,967],"credited_port":[865,896],
        "comparison":"identical lines including spaces","line_count":len(at),"sha256":text_hash(at)},
      "density_definitions":{"lines_both":[42,102],"comparison":"identical lines including spaces",
        "sha256":text_hash(orig_def)},
      "scope":"Textual comparison only. Does not type-check sources or authenticate authors."}

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--extras",type=Path,required=True)
    cli.add_argument("--save-evidence",type=Path)
    args=cli.parse_args()
    result=compare(args.extras)
    text=json.dumps(result,ensure_ascii=False,indent=2)+"\n"
    if args.save_evidence:
        args.save_evidence.mkdir(exist_ok=True,parents=True)
        (args.save_evidence/"741-lineage.json").write_text(text,encoding="utf-8")
    print(text,end="")
