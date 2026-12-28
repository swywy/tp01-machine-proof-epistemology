#!/usr/bin/env python3
"""T25. Run after extension_check.py and edge_check.py. The last file
uses the public arithmetic lemmas, without the APN choice of scale."""
import argparse,json,os,re
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import (HERE,CFG,check_root,jobs,digest,capture,require,
                          audited_axioms,check_lean_version,full_imports_12)
from edge_check import deps,LIST as EDGE

LIST=("BudgetTwo Schedule FiniteWindow FiniteOutput DiagEnd FiniteSignal "
      "Represent TwoGuesses FiniteVerdict").split()
BASES=("FiniteFrame","Canonical","Compact")
BRIDGE="Programs12"
SOURCE="APN12B"

def edge_imports(ed,receipt,v):
    report=json.loads(receipt.read_bytes())
    require(report["lean"]==v,"Different version of Lean in edge proofs")
    result={}
    for name in EDGE:
        src=ed/(name+".lean")
        h=digest(src)
        require(h==report["modules"][name]["source_sha256"]==digest(HERE/"edge"/src.name)
                and src.with_suffix(".olean").is_file(),"Check edge dependency: "+name)
        result[name]=h
    return result

def program(repo,extra):
    item=CFG["cases"][SOURCE]
    ident,raw,checks,mode=next(jobs(SOURCE,item,repo,extra))
    require(mode=="new_scale" and ident=="APN12BUniformOnly",ident)
    part=raw[:raw.index("/- TP01. In this job")]
    require(not re.search(r"\b(target_theorem_0|exists_valid_M_seq)\b",part),ident)
    code=(HERE/"targets"/"Code12.leaninc").read_text(encoding="utf-8")
    added=(HERE/"targets"/"Finite12.leaninc").read_text(encoding="utf-8")
    head=checks.index("TP01.Replay.available12")
    end=checks.index("TP01.Replay.actual_codes12")+1
    return "import FiniteVerdict\n"+part+full_imports_12(code+"\n"+added),checks[head:end]+["TP01.Replay.programs12"]

def files(repo,extra):
    require({p.stem for p in (HERE/"finite").glob("*.lean")}==set(LIST),"Check inventory.")
    done=set(BASES)|{"Closure"}
    for name in LIST+[BRIDGE]:
        if name==BRIDGE:
            src,targets=program(repo,extra)
        else:
            src=(HERE/"finite"/(name+".lean")).read_text(encoding="utf-8")
            targets=re.findall(r"^#print axioms (\S+)\s*$",src,re.M)
        require(not re.search(r"\b(?:axiom|admit|sorry|native_decide|unsafe)\b",src),name)
        require(targets and src.count("#print axioms ")==len(targets),"Missing inspection: "+name)
        imports=[v for v in re.findall(r"^import (\S+)\s*$",src,re.M)
                 if not v.startswith(("Mathlib.","FormalConjectures."))]
        require(set(imports)<=done,"Check imports: "+str(imports))
        yield name,src,imports,targets
        done.add(name)

def run(o,d):
    repo=o.nexus.resolve()
    ex=o.extensions.resolve()
    ed=o.edge.resolve()
    check_root(repo)
    existing=deps(ex,o.extension_receipt,BASES+("Dichotomy",))
    v=json.loads(o.extension_receipt.read_bytes())["lean"]
    previous=edge_imports(ed,o.edge_receipt,v)
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),str(ed),str(ex)]+roots),LEAN_NUM_THREADS="1")
    actual=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(actual)
    require(actual==v,"Check toolchain.")
    item=CFG["cases"][SOURCE]
    result={"lean":v,"manifest":CFG["lake_manifest_sha256"],"source":item["url"],
        "source_sha256":item["sha256"],"retained":[[1,358],[377,411],[623,636]],
        "prerequisites":existing,"edge":previous,"modules":{}}
    log=[]
    for name,src,imports,labels in files(repo,o.extras.resolve()):
        f=d/(name+".lean")
        f.write_text(src,encoding="utf-8")
        print("checking",name,flush=True)
        r=capture([lean,"-j","1","-o",name+".olean",f.name],cwd=d,env=env)
        require("error:" not in r and not re.search(r"warning:.*sorry",r,re.I),r)
        if name!=BRIDGE:require("warning:" not in r,r)
        inspected=audited_axioms(r,labels)
        result["modules"][name]={"source_sha256":digest(f),"local_imports":imports,
             "targets":inspected,"warnings":r.count("warning:")}
        print("PASS",name,len(inspected),flush=True)
        log.append("# "+name+"\n"+r.strip()+"\n")
    result["inspections"]=sum(len(v["targets"]) for v in result["modules"].values())
    result["repeat_in_bridge"]=len(result["modules"][BRIDGE]["targets"])-1
    result["new_inspections"]=result["inspections"]-result["repeat_in_bridge"]
    if o.save_evidence:
        folder=o.save_evidence
        folder.mkdir(parents=True,exist_ok=True)
        (folder/"finite.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        (folder/"finite.txt").write_text("\n".join(log),encoding="utf-8")
    print("Total",result["inspections"],"repeated",result["repeat_in_bridge"])

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("nexus","extras","extensions","edge"):
        p.add_argument("--"+f,type=Path,required=True)
    p.add_argument("--extension-receipt",type=Path,default=HERE.parent/"evidence/extensions.json")
    p.add_argument("--edge-receipt",type=Path,default=HERE.parent/"evidence/edge.json")
    p.add_argument("--build-directory",type=Path)
    p.add_argument("--save-evidence",type=Path)
    opts=p.parse_args()
    if opts.build_directory:
        d=opts.build_directory.resolve()
        d.mkdir(parents=True,exist_ok=True)
        require(not any(d.iterdir()),"Choose a new empty working directory.")
        run(opts,d)
    else:
        with TemporaryDirectory(prefix="tp01-programs-") as t: run(opts,Path(t))
