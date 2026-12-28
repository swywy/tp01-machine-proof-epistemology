#!/usr/bin/env python3
"""Compare named witnesses and quantify the published sumset, Lean 4.27.

Run after extension_check.py --build-directory DIR. Builds the *unchanged*
public construction in the checked port, then ten TP01 modules in another
empty directory. The 4.33 native jobs live in native741.py.
"""
import argparse,json,os,re
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import (CFG,check_root,jobs,digest,capture,require,audited_axioms,
                          check_lean_version,HERE)

PARTS = {
    "OriginalGap":["Original"],
    "BoundedMove":["OriginalGap"],
    "OriginalUpper":["OriginalGap"],
    "OriginalMass":["Original"],
    "OriginalLabels":["OriginalMass"],
    "OriginalBridge":["OriginalUpper","BaseCount"],
    "OriginalPeriod":["OriginalLabels","OriginalBridge"],
    "OriginalTails":["OriginalPeriod","Peak"],
    "OriginalLimits":["OriginalTails","FCAPI"],
    "OriginalFar":["BoundedMove","FCAPI"],
}

def addon(name,namespace):
    code=(HERE/"targets"/(name+".leaninc")).read_text(encoding="utf-8")
    require("SOURCE_NAMESPACE" in code and
            not re.search(r"\b(sorry|axiom|admit|native_decide|unsafe)\b",code),name)
    expected=re.findall(r"^#print axioms (\S+)\s*$",code,re.M)
    return code.replace("SOURCE_NAMESPACE",namespace),["TP01.Original."+t for t in expected]

def dependencies(extension_dir,commit):
    new=set()
    rows=commit["modules"]
    def visit(name):
        if name in new: return
        new.add(name)
        for dep in rows[name]["local_imports"]: visit(dep)
    for label in ("FCAPI","BaseCount","Peak"):visit(label)
    result={}
    for name in sorted(new):
        h=rows[name]["source_sha256"]
        require(digest(extension_dir/(name+".lean"))==h,"Check extension: "+name)
        require((extension_dir/(name+".olean")).is_file(),"Missing built import: "+name)
        result[name]=h
    return result

def run(opts,d):
    repo=opts.nexus.resolve()
    check_root(repo)
    ex=opts.extensions.resolve()
    exr=json.loads(opts.extension_receipt.read_bytes())
    imports=dependencies(ex,exr)
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(d),str(ex)]+roots),LEAN_NUM_THREADS="1")
    v=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(v)
    require(v==exr["lean"],"Lean and extension toolchains differ")
    ident="Pauzner741L"
    item=CFG["cases"][ident]
    _,raw,targets,mode=next(jobs(ident,item,repo,opts.extras.resolve()))
    stamp={"lean":v,"source":item["url"],"source_sha256":item["sha256"],
           "mode":mode,"manifest":CFG["lake_manifest_sha256"],
           "prerequisites":imports,"modules":{}}
    log=[]
    for name,required in [("Original",[]),*PARTS.items()]:
        if name=="Original":
            text,names=raw,targets
        else:
            core,names=addon(name,"Erdos741")
            text="\n".join(["import "+t for t in required]+[
                "set_option linter.style.copyright false",
                "set_option linter.style.category_attribute false",
                "set_option linter.style.ams_attribute false",core])
        f=d/(name+".lean")
        f.write_text(text,encoding="utf-8")
        print("checking",name,flush=True)
        result=capture([lean,"-j","1","-o",name+".olean",f.name],cwd=d,env=env)
        require("error:" not in result and not re.search(r"warning:.*sorry",result),result)
        if name!="Original":require("warning:" not in result,result)
        inspected=audited_axioms(result,names)
        stamp["modules"][name]={"source_sha256":digest(f),"local_imports":required,
              "targets":inspected,"warnings":result.count("warning:")}
        log.append("# "+f.name+"\n"+result.strip()+"\n")
        print("PASS",name,len(inspected),flush=True)
    stamp["new_inspections"]=sum(len(stamp["modules"][n]["targets"]) for n in PARTS)
    if opts.save_evidence:
        folder=opts.save_evidence
        folder.mkdir(parents=True,exist_ok=True)
        (folder/"741-objects.json").write_text(json.dumps(stamp,indent=2)+"\n",encoding="utf-8")
        (folder/"741-objects.txt").write_text("\n".join(log),encoding="utf-8")
    print("Passed, including",stamp["new_inspections"],"new axiom inspections.")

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
        with TemporaryDirectory(prefix="tp01-fixed-objects-") as t:
            run(opts,Path(t))
