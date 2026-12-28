#!/usr/bin/env python3
"""T23--24. Rebuild the endpoint and handoff theorems and the direct
APN #12 application, using the extension_check.py import directory."""
import argparse,json,os,re
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import (HERE,CFG,check_root,jobs,digest,capture,require,
                          audited_axioms,check_lean_version,full_imports_12)

LIST=("Deficit Shift Contact Cuts Window Attainment EndpointFamily EndpointCost "
      "Certificates LocalReport Sequence QueryReport Directory Closure").split()
BRIDGE="After12"
SOURCE="APN12B"

def deps(ex,receipt,labels=("Dichotomy",)):
    rows=json.loads(receipt.read_bytes())["modules"]
    hashes={}
    def visit(label):
        if label in hashes:return
        row=rows[label]
        path=ex/(label+".lean")
        require(digest(path)==row["source_sha256"],"Import hash: "+label)
        require((ex/(label+".olean")).is_file(),"Missing import: "+label)
        require(not row["generated"] and digest(HERE.parent/row["from"])==digest(path),
                "Files differ: "+label)
        hashes[label]=digest(path)
        for d in row["local_imports"]: visit(d)
    for k in labels: visit(k)
    return hashes

def program(repo,extra):
    item=CFG["cases"][SOURCE]
    ident,raw,checks,mode=next(jobs(SOURCE,item,repo,extra))
    require(mode=="new_scale" and ident=="APN12BUniformOnly",ident)
    part=raw[:raw.index("/- TP01. In this job")]
    omitted=("target_theorem_0","exists_valid_M_seq")
    require(not any(t in part for t in omitted),"Check source scope.")
    head=(HERE/"targets"/"U12.leaninc").read_text(encoding="utf-8")
    require(head.count("TP01_UNIFORM_12")==1,"Unexpected insertion mark.")
    added=(HERE/"targets"/"Edge12.leaninc").read_text(encoding="utf-8")
    src=head.replace("TP01_UNIFORM_12","")+"\n"+added
    return "import Closure\n"+part+full_imports_12(src),checks[:8]+["TP01.Replay.after12"]

def files(repo,extra):
    require({p.stem for p in (HERE/"edge").glob("*.lean")}==set(LIST),"Check inventory.")
    done={"Dichotomy"}
    for name in LIST+[BRIDGE]:
        if name==BRIDGE:
            src,targets=program(repo,extra)
        else:
            src=(HERE/"edge"/(name+".lean")).read_text(encoding="utf-8")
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
    check_root(repo)
    existing=deps(ex,o.extension_receipt)
    v=json.loads(o.extension_receipt.read_bytes())["lean"]
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(d),str(ex)]+roots),LEAN_NUM_THREADS="1")
    actual=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(actual)
    require(actual==v,"Check toolchain.")
    item=CFG["cases"][SOURCE]
    result={"lean":v,"manifest":CFG["lake_manifest_sha256"],"source":item["url"],
        "source_sha256":item["sha256"],"retained":[[1,358],[377,411],[623,636]],
        "prerequisites":existing,"modules":{}}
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
    result["repeat_in_bridge"]=8
    result["new_inspections"]=result["inspections"]-8
    if o.save_evidence:
        folder=o.save_evidence
        folder.mkdir(parents=True,exist_ok=True)
        (folder/"edge.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
        (folder/"edge.txt").write_text("\n".join(log),encoding="utf-8")
    print("Total",result["inspections"],"including 8 repeated inspections.")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for f in ("nexus","extras","extensions"):
        p.add_argument("--"+f,type=Path,required=True)
    p.add_argument("--extension-receipt",type=Path,default=HERE.parent/"evidence/extensions.json")
    p.add_argument("--build-directory",type=Path)
    p.add_argument("--save-evidence",type=Path)
    opts=p.parse_args()
    if opts.build_directory:
        d=opts.build_directory.resolve()
        d.mkdir(parents=True,exist_ok=True)
        require(not any(d.iterdir()),"Choose a new empty working directory.")
        run(opts,d)
    else:
        with TemporaryDirectory(prefix="tp01-edge-") as t: run(opts,Path(t))
