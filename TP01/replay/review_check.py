#!/usr/bin/env python3
"""T33. Bridge binary checks to the actual SandorA, Z and X witnesses."""
import argparse,json,re
from pathlib import Path
from public_check import HERE,CFG,check_root,digest,capture,require,audited_axioms
from literal_check import toolchain,write

def validate(ex,repo,proof):
    expected=proof["modules"]
    spec=CFG["cases"]["APN741N"]
    root=repo/spec["path"]
    require(digest(root)==spec["sha256"]==proof["APNSandor"]["input_sha256"],"Sandor source")
    checked={}
    def visit(i):
        if i in checked:return
        path=ex/(i+".lean")
        require(path.with_suffix(".olean").is_file(),"Missing "+i)
        if i=="APNSandor":
            require(path.read_bytes()==root.read_bytes()+b"\nend Erdos741\n","Sandor assembly")
            require(digest(path)==proof[i]["assembled_sha256"],"Sandor build receipt")
        else:
            row=expected[i]
            require(digest(path)==row["source_sha256"],"Import changed "+i)
            if not row["generated"]:
                require(digest(HERE.parent/row["from"])==digest(path),"File changed "+i)
            for j in row["local_imports"]:visit(j)
        checked[i]=digest(path)
    visit("Classification")
    return checked

def run(a):
    repo,ex,d=[s.resolve() for s in (a.nexus,a.extensions,a.build_directory)]
    check_root(repo)
    d.mkdir(exist_ok=True,parents=True)
    require(not any(d.iterdir()),"Fresh build directory required")
    ext=json.loads(a.extensions_receipt.read_bytes())
    deps=validate(ex,repo,ext)
    lean,env,v=toolchain(repo,d,[str(ex)])
    require(ext["lean"]==v,"Lean mismatch")
    result={"lean":v,"prerequisites":deps,"modules":{}}
    log=[]
    for k,f in [("Crosscheck",HERE.parent/"verification/Crosscheck.lean"),("Review741",HERE/"Review741.lean")]:
        dest=d/f.name
        dest.write_bytes(f.read_bytes())
        source=dest.read_text()
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",source),k)
        asks=re.findall(r"^#print axioms (\S+)\s*$",source,re.M)
        require(asks and len(asks)==source.count("#print axioms "),k)
        output=capture([lean,"-j1","-o",k+".olean",dest.name],cwd=d,env=env)
        for line in output.splitlines():
            if "warning:" in line:require("copyright header" in line,line)
        tests=audited_axioms(output,asks)
        result["modules"][k]={"source_sha256":digest(f),"source":str(f.relative_to(HERE.parent)),
                             "targets":tests,"warnings":output.count("warning:")}
        log.append("# "+k+"\n"+output.strip()+"\n")
        print("PASS",k,len(tests),flush=True)
    result["inspections"]=sum(len(m["targets"]) for m in result["modules"].values())
    result["repeated_std"]=len(result["modules"]["Crosscheck"]["targets"])
    if a.save_evidence:
        write(a.save_evidence/"review.json",result)
        (a.save_evidence/"review.txt").write_text("\n".join(log),encoding="utf-8")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for i in ("nexus","extensions","build-directory","save-evidence"):
        p.add_argument("--"+i,type=Path,required=i!="save-evidence")
    p.add_argument("--extensions-receipt",type=Path,default=HERE.parent/"evidence/extensions.json")
    run(p.parse_args())

