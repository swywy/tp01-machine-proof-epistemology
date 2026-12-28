#!/usr/bin/env python3
"""Extract the cited PDF's live-branch links, then inspect fixed source text.

This performs no Lean check and makes no claim about the current default branch.
The input PDF is not redistributed. It must be supplied by the reviewer.
"""
from pathlib import Path
from importlib.metadata import version
import argparse, hashlib, json
import fitz
from public_check import CFG, check_root
from run_checks import require,digest

PDF="https://arxiv.org/pdf/2605.22763v2"
PIN="d71b78f1ea764ea0489b7fdec3c53d394cf99cd2ac2a22c1d61e744618e9573d"
BASE=CFG["repo"]+"/blob/main/"
CHECKS={
    "125-L":(35,"APN125L",342,347,["False","(A + B).lowerDensity"]),
    "741-i":(37,"APN741N",1486,1491,["False","HasPosDensity (A + A)","Disjoint"]),
    "741-ii-link":(38,"APN12B",762,763,["False","(0 : ℝ)","IsGood","Infinite"]),
    "741-ii-number":(None,"APN741B",625,635,["Classical.choose","cassels_set","IsAddBasisOfOrder","IsSyndetic"])
}
EXTRA={"APN12B":{"path":"APNOutputs/ErdosProblems/erdos_12.parts.ii.lean",
  "sha256":"f155135c1e845cb3041abe20edce22e660c407b48620d696ea6325c75ae91b66"}}
MARKS={6:["#125 and #741(i)","lower density","upper density"],35:["zero lower density"],
       36:["#741-(i)","positive upper density"],37:["proof for the upper density variant","#741-(ii)"],
       38:["upper half"]}
def audit(pdf,repo):
    require(digest(pdf)==PIN,"Unexpected PDF bytes. A different rendering needs manual review.")
    check_root(repo)
    data={"source":PDF,"pdf_sha256":PIN,"pymupdf":version("pymupdf"),
          "commit":CFG["commit"],"test_scope":"PDF annotations and source bytes only",
          "printed_pages":{},"source_targets":{}}
    with fitz.open(pdf) as doc:
        require(len(doc)==60,"Wrong page count")
        for i,markers in MARKS.items():
            p=doc[i-1]
            words=' '.join(p.get_text().split())
            require(all(m in words for m in markers),"Inspect page "+str(i))
            data["printed_pages"][str(i)]={"markers_checked":len(markers)}
        for label,(page,key,start,end,needles) in CHECKS.items():
            item=(CFG["cases"]|EXTRA)[key]
            path=item["path"]
            src=repo/path
            require(digest(src)==item["sha256"],"Wrong source "+path)
            section="\n".join(src.read_text(encoding="utf-8").splitlines()[start-1:end])
            require(all(k in section for k in needles),"Inspect target "+path)
            record={"pdf_page":page,
                    "fixed_url":BASE.replace("/main/","/"+CFG["commit"]+"/")+path+
                                   "#L"+str(start)+"-L"+str(end),
                    "source_sha256":item["sha256"],"lines_inclusive":[start,end],
                    "line_sha256_lf_no_final_lf":hashlib.sha256(section.encode()).hexdigest(),
                    "source_markers":needles}
            if page:
                links=[x["uri"] for x in doc[page-1].get_links() if x.get("uri","").startswith(BASE)]
                require(set(links)=={BASE+path},"Different embedded link on page "+str(page))
                record.update(embedded_url=links[0],link_fragments=len(links))
            data["source_targets"][label]=record
    return data

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pdf",required=True,type=Path)
    cli.add_argument("--nexus",required=True,type=Path)
    cli.add_argument("--save-evidence",type=Path)
    opt=cli.parse_args()
    out=audit(opt.pdf,opt.nexus.resolve())
    if opt.save_evidence:
        opt.save_evidence.mkdir(parents=True,exist_ok=True)
        (opt.save_evidence/"publication.json").write_text(
            json.dumps(out,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    for name,r in out["source_targets"].items():
        print("PDF",r["pdf_page"],name,r["fixed_url"].split("/")[-1])
