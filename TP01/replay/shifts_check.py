#!/usr/bin/env python3
"""T31. Compile the original APN #26 file as a separate module.
Compile the periodic-density proof, sharper bound and k=0 counterexample.
The APN target is reviewed once more along with six upstream lemmas."""
import argparse,json,os,re
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import (HERE,CFG,check_root,digest,capture,require,
                          audited_axioms,check_lean_version)
from edge_check import deps

LIST="PeriodRate ByPeriods PrefixError ShiftedBlocks ShiftRate SmallerCap ShiftWhen ShiftPair".split()
BASES=("Frequency","Bound26")
ORIG={"APNOriginal26":"APN26T"}
def files(repo):
    local=HERE/"shifts"
    require({f.stem for f in local.glob("*.lean")}==set(LIST),"Unexpected local inventory.")
    done=set(BASES)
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
    check_root(repo)
    existing=deps(ex,o.extension_receipt,BASES)
    v=json.loads(o.extension_receipt.read_bytes())["lean"]
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),str(ex)]+roots),LEAN_NUM_THREADS="1")
    actual=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(actual)
    require(actual==v,"Check toolchain.")
    result={"lean":v,"manifest":CFG["lake_manifest_sha256"],"public_modules":ORIG,
            "prerequisites":existing,"modules":{}}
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
        if name=="ShiftPair":
            require("Erdos26.target_theorem_0" in inspected,name)
        result["modules"][name]={"source_sha256":digest(f),"local_imports":imports,
             "targets":inspected,"warnings":r.count("warning:")}
        print("PASS",name,len(inspected),flush=True)
        log.append("# "+name+"\n"+r.strip()+"\n")
    result["inspections"]=sum(len(v["targets"]) for v in result["modules"].values())
    result["original_queries"]=7
    result["new_queries"]=result["inspections"]-7
    if o.save_evidence:
        folder=o.save_evidence
        folder.mkdir(parents=True,exist_ok=True)
        (folder/"shifts.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        (folder/"shifts.txt").write_text("\n".join(log),encoding="utf-8")
    print("Total",result["inspections"],"including seven public targets.")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("nexus","extensions"):
        p.add_argument("--"+f,type=Path,required=True)
    for f in ("extension",):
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
        with TemporaryDirectory(prefix="tp01-shifts-") as t: run(opts,Path(t))

