#!/usr/bin/env python3
"""T26--28. Treat each unaltered public #12 file as its own module.
The two public files have clashing declaration names. Their .oleans
are never imported into the same module. Inspect the two original
theorems again in their respective clients and audit all additions."""
import argparse,json,os,re
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import (HERE,CFG,check_root,digest,capture,require,
                          audited_axioms,check_lean_version)
from edge_check import deps
from finite_check import edge_imports

LIST=("RepeatedA CountA MarginA ExactA "
      "Ordinals Interface Subpower Price Roots Heavy Supply Blend Bursts SelectorCost "
      "RepeatedB ValidB HandoffB").split()
BASES=("Repeat","Stable","Release","Canonical","Signals","Dichotomy")
ORIG={"APNOriginalA":"APN12A","APNOriginalB":"APN12B"}

def files(repo):
    local=HERE/"specific"
    require({f.stem for f in local.glob("*.lean")}==set(LIST),"Unexpected local inventory.")
    done=set(BASES)|{"Cuts"}
    for name in list(ORIG)+LIST:
        if name in ORIG:
            item=CFG["cases"][ORIG[name]]
            src=repo/item["path"]
            require(digest(src)==item["sha256"],"Check public source: "+str(src))
        else:src=local/(name+".lean")
        body=src.read_bytes().decode("utf-8")
        require(not re.search(r"\b(?:axiom|admit|sorry|native_decide|unsafe)\b",body),name)
        labels=re.findall(r"^#print axioms (\S+)\s*$",body,re.M)
        require(bool(labels)==(name not in ORIG) and body.count("#print axioms ")==len(labels),
                "Check queries of "+name)
        imports=[v for v in re.findall(r"^import (\S+)\s*$",body,re.M)
                 if not v.startswith(("Mathlib.","FormalConjectures."))]
        require(set(imports)<=done,"Unexpected local import: "+str(imports))
        yield name,src,imports,labels
        done.add(name)

def run(o,d):
    repo=o.nexus.resolve()
    ex=o.extensions.resolve()
    ed=o.edge.resolve()
    check_root(repo)
    existing=deps(ex,o.extension_receipt,BASES)
    v=json.loads(o.extension_receipt.read_bytes())["lean"]
    previous=edge_imports(ed,o.edge_receipt,v)
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),str(ed),str(ex)]+roots),LEAN_NUM_THREADS="1")
    actual=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(actual)
    require(actual==v,"Check toolchain.")
    result={"lean":v,"manifest":CFG["lake_manifest_sha256"],"public_modules":ORIG,
            "prerequisites":existing,"edge_checked":previous,"modules":{}}
    log=[]
    for name,src,imports,labels in files(repo):
        f=d/(name+".lean")
        f.write_bytes(src.read_bytes())
        require(digest(f)==digest(src),name)
        print("checking",name,flush=True)
        r=capture([lean,"-j","1","-o",name+".olean",f.name],cwd=d,env=env)
        require("error:" not in r and not re.search(r"warning:.*sorry",r,re.I),r)
        if name not in ORIG:
            for line in r.splitlines():
                if "warning:" in line: require("copyright header" in line,line)
        inspected=audited_axioms(r,labels)
        if name in ("RepeatedA","RepeatedB"):
            require("Erdos12.target_theorem_0" in inspected,name)
        result["modules"][name]={"source_sha256":digest(f),"local_imports":imports,
             "targets":inspected,"warnings":r.count("warning:")}
        print("PASS",name,len(inspected),flush=True)
        log.append("# "+name+"\n"+r.strip()+"\n")
    result["inspections"]=sum(len(v["targets"]) for v in result["modules"].values())
    result["repeat_in_bridge"]=2
    result["new_inspections"]=result["inspections"]-2
    if o.save_evidence:
        folder=o.save_evidence
        folder.mkdir(parents=True,exist_ok=True)
        (folder/"specific.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        (folder/"specific.txt").write_text("\n".join(log),encoding="utf-8")
    print("Total",result["inspections"],"including two public targets.")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("nexus","extensions","edge"):
        p.add_argument("--"+f,type=Path,required=True)
    for f in ("extension","edge"):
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
        with TemporaryDirectory(prefix="tp01-specific-") as t: run(opts,Path(t))

