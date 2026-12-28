#!/usr/bin/env python3
"""T37. Codelength bounds for the simultaneous choice of a licensed witness."""
from pathlib import Path
import argparse,re
from public_check import HERE,CFG,check_root,digest,capture,require,audited_axioms
from literal_check import toolchain,write
LIST="Exchange Ends Five".split()
def run(o):
    repo=o.nexus.resolve()
    check_root(repo)
    d=o.build_directory.resolve()
    d.mkdir(exist_ok=True,parents=True)
    require(not any(d.iterdir()),"Fresh working directory required")
    lean,env,v=toolchain(repo,d,[])
    result={"lean":v,"manifest":CFG["lake_manifest_sha256"],"modules":{}}
    require(set(p.stem for p in (HERE/"joint").glob("*.lean"))==set(LIST),"Inventory changed")
    log=[]
    for i in LIST:
        p=(HERE/"joint")/(i+".lean")
        (d/p.name).write_bytes(p.read_bytes())
        src=p.read_text()
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",src),i)
        imports=[t for t in re.findall(r"^import (\S+)\s*$",src,re.M)
                   if not t.startswith("Mathlib.") and t!="Std"]
        require(set(imports)<=set(result["modules"]),"Check local imports")
        labels=re.findall(r"^#print axioms (\S+)\s*$",src,re.M)
        require(labels and src.count("#print axioms ")==len(labels),"Check output labels")
        raw=capture([lean,"-j1","-o",i+".olean",p.name],cwd=d,env=env)
        require("warning:" not in raw and "error" not in raw,raw)
        tests=audited_axioms(raw,labels)
        result["modules"][i]={"source":str(p.relative_to(HERE.parent)),
            "source_sha256":digest(p),"local_imports":imports,"targets":tests}
        log.append("# "+i+"\n"+raw.strip()+"\n")
        print("PASS",i,len(tests),flush=True)
    result["inspections"]=sum(len(x["targets"]) for x in result["modules"].values())
    if o.save_evidence:
        write(o.save_evidence/"joint.json",result)
        (o.save_evidence/"joint.txt").write_text("\n".join(log),encoding="utf-8")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("nexus","build-directory","save-evidence"):
        p.add_argument("--"+k,type=Path,required=k!="save-evidence")
    run(p.parse_args())

