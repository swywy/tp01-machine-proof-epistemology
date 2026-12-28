#!/usr/bin/env python3
"""T29. Independent formalization of the *printed* #12(i) witness,
then import the full APN #12(i) branch to test the two side by side.
The text-to-definition correspondence is a reading, never a kernel test."""
import argparse,hashlib,json,os,re,unicodedata
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import (HERE,CFG,check_root,digest,capture,require,
                          audited_axioms,check_lean_version)
from edge_check import deps
from finite_check import edge_imports
from specific_check import files as prior_files,BASES
from acquire import PDF,PDF_HASH,PDF_V1,PDF_V1_HASH

LIST="TernaryMap PaperBlocks PrintedRadius PaperLegal PaperCount PaperMargin PaperCut TwoWitnesses".split()
HEADER="AdvancingMathematicsResearchwithAI-DrivenFormalProofSearch"

def section(path,version):
    import fitz
    url,pin=(PDF_V1,PDF_V1_HASH) if version==1 else (PDF,PDF_HASH)
    require(digest(path)==pin,"Check article version.")
    first=29+version
    with fitz.open(path) as doc:
        pages=[re.sub(r"\s+","",unicodedata.normalize("NFKC",doc[n-1].get_text()))
          .removeprefix(HEADER).removesuffix(str(n)) for n in [first,first+1]]
    raw="".join(pages)
    part=raw[raw.index("Erdős#12-(i)"):raw.index("Erdős#12-(ii)")]
    anchors={"code":"3f(⌊n/2⌋)+(nmod2)","primes":"i-thoddprime",
             "offset":"Ci<Vi","scale":"Yi=3(i+20)3",
             "capacity":"Pi+1","blocks":"Pi+Vif(y)",
             "numeric":"liminfN→∞C(N)N1/2≥1√2>0"}
    where={}
    for key,token in anchors.items():
        require(token in part,token)
        where[key]=[first+j for j,t in enumerate(pages) if token in t]
    return {"url":url,"pdf_sha256":pin,"locations":where,
            "normalized_length":len(part),
            "normalized_section_sha256":hashlib.sha256(part.encode()).hexdigest()}

def articles(o):
    first=section(o.v1,1)
    last=section(o.v2,2)
    require(first["normalized_section_sha256"]==last["normalized_section_sha256"],
            "Check differences between the two PDFs.")
    return {"v1":first,"v2":last,"scope":"PDF pins and normalized extracted-text comparison. "
            "Page furniture and whitespace removed. Layout, powers and typesetting require visual review."}

def run(o,d):
    papers=articles(o)
    repo,ex,ed,sp=[getattr(o,k).resolve() for k in ("nexus","extensions","edge","specific")]
    check_root(repo)
    existing=deps(ex,o.extension_receipt,BASES)
    v=json.loads(o.extension_receipt.read_bytes())["lean"]
    previous=edge_imports(ed,o.edge_receipt,v)
    earlier=json.loads(o.specific_receipt.read_bytes())
    require(v==earlier["lean"],"Different version of Lean in specific proofs")
    checked={}
    for name,src,_,_ in prior_files(repo):
        f=sp/(name+".lean")
        require(f.with_suffix(".olean").is_file() and
             digest(src)==digest(f)==earlier["modules"][name]["source_sha256"],
             "Check specific dependency: "+name)
        checked[name]=digest(f)
    result={"lean":v,"manifest":CFG["lake_manifest_sha256"],"articles":papers,
            "extension_checked":existing,"edge_checked":previous,
            "specific_checked":checked,"modules":{}}
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),str(sp),str(ed),str(ex)]+roots),
        LEAN_NUM_THREADS="1")
    actual=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(actual)
    require(actual==v,"Check toolchain.")
    done={"Ordinals","Release","Repeat","Cuts","Stable"}
    log=[]
    local=HERE/"printed"
    require({p.stem for p in local.glob("*.lean")}==set(LIST),"Check inventory")
    for name in LIST:
        if name=="TwoWitnesses":done.add("ExactA")
        f=d/(name+".lean")
        f.write_bytes((local/f.name).read_bytes())
        src=f.read_text(encoding="utf-8")
        labels=re.findall(r"^#print axioms (\S+)\s*$",src,re.M)
        require(not re.search(r"\b(?:axiom|admit|sorry|native_decide|unsafe)\b",src),name)
        require(labels and src.count("#print axioms ")==len(labels),name)
        imports=[v for v in re.findall(r"^import (\S+)\s*$",src,re.M) if not v.startswith("Mathlib.")]
        require(set(imports)<=done,"Unexpected local import: "+str(imports))
        print("checking",name,flush=True)
        r=capture([lean,"-j","1","-o",name+".olean",f.name],cwd=d,env=env)
        require("error:" not in r and not re.search(r"warning:.*sorry",r,re.I),r)
        for line in r.splitlines():
            if "warning:" in line:
                require(name=="TwoWitnesses" and "copyright header" in line,line)
        inspected=audited_axioms(r,labels)
        result["modules"][name]={"source_sha256":digest(f),"local_imports":imports,
             "targets":inspected,"warnings":r.count("warning:")}
        done.add(name)
        print("PASS",name,len(inspected),flush=True)
        log.append("# "+name+"\n"+r.strip()+"\n")
    result["inspections"]=sum(len(v["targets"]) for v in result["modules"].values())
    if o.save_evidence:
        folder=o.save_evidence
        folder.mkdir(parents=True,exist_ok=True)
        (folder/"printed.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        (folder/"printed.txt").write_text("\n".join(log),encoding="utf-8")
    print("Total",result["inspections"])

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("nexus","extensions","edge","specific","v1","v2"):
        p.add_argument("--"+f,type=Path,required=True)
    for f in ("extension","edge","specific"):
        name="extensions" if f=="extension" else f
        p.add_argument("--"+f+"-receipt",type=Path,default=HERE.parent/("evidence/"+name+".json"))
    p.add_argument("--build-directory",type=Path)
    p.add_argument("--save-evidence",type=Path)
    opts=p.parse_args()
    if opts.build_directory:
        d=opts.build_directory.resolve()
        d.mkdir(parents=True,exist_ok=True)
        require(not any(d.iterdir()),"Choose an empty working directory.")
        run(opts,d)
    else:
        with TemporaryDirectory(prefix="tp01-printed-") as t: run(opts,Path(t))

