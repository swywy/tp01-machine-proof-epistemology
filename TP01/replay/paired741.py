#!/usr/bin/env python3
"""Build TP01's complete basis under Lean 4.33.1, against the original named set.
Recompiles the support library in an isolated directory. Requires native741.py.
"""
from __future__ import annotations
import argparse,gzip,hashlib,json,os,re,sys
from pathlib import Path
from native741 import (HERE,SOURCE,FC,MAN,PARTS,addon,env_lean,verify_sources,assembly,
                       write,capture,require,digest,audited_axioms)
sys.path.insert(0,str(HERE/"exact"))
import construct
from trace741 import sha,read
from intervene741 import clean
STD="Gap Zone ZoneRatio Rank Bases FiniteTransfer".split()
COMMON="BaseCount Frequency SignTransfer Peak".split()
EXACT="Seven Design StageX AllX LightX DigitX CountX ClassifyX FiberX EstimateX ExactX OscillateX".split()
EXTRA=["PredicateCount","RankAPI","ConsequencesX","ProfileX"]
ALL=STD+COMMON+EXACT+EXTRA
INSERT="""noncomputable local instance (k : ℕ) : Fintype (Picks k) :=
  Subtype.fintype (fun J : Finset (Fin (mParam k)) => Seven.Good (level k) J)
"""
def make(name,raw):
    if name=="Design":
        s=construct.build(raw)
        require(s.count("import Seven\n")==s.count("abbrev Cfg")==1,"Check generator")
        s=s.replace("import Seven\n","import Seven\nimport Mathlib.Data.Fintype.Sets\n")
        s=s.replace("abbrev Cfg",INSERT+"abbrev Cfg")
    else:
        base=(HERE.parent/"verification" if name in STD else HERE/(
              "common" if name in COMMON+EXTRA[:2] else "exact"))
        s=(base/(name+".lean")).read_text(encoding="utf-8")
    return s.replace("≤m","≤ m").replace("<m","< m")

def pair(side,extras):
    p,mod,ns,target,ctl=SOURCE[side]
    source=extras/MAN["OMA741"]["name"]
    require(digest(source)==MAN["OMA741"]["sha256"],"Port changed")
    ending="\n".join(source.read_text(encoding="utf-8").splitlines()[867:896])
    final=(HERE/"targets/Pair741.leaninc").read_text(encoding="utf-8")
    require(final.count("\nTP01_IMPORTED_END\n")==1,"Check source fragment")
    final=final.replace("\nTP01_IMPORTED_END\n","\n"+ending+"\n").replace("SOURCE_NAMESPACE",ns)
    api=(HERE/"FCAPI.lean").read_text(encoding="utf-8").splitlines()
    selected=[(13,36),(45,105),(128,132),(135,138),(147,147)]
    combined=["import "+mod+"\nimport ProfileX\n/-! # TP01. Side-by-side verification of two named objects. -/"]
    for start,stop in selected:combined.append("\n".join(api[start-1:stop]))
    for key in PARTS:
        text,_=addon(key,ns)
        combined.append(text)
    combined.append(final)
    out="\n\n".join(combined)+"\n"
    require(not re.search(r"\b(sorry|axiom|admit|native_decide|unsafe)\b",out),"Review combined file")
    return out,dict(public_namespace=ns,source_proof_tail=dict(input=MAN["OMA741"]["name"],
        lines=[868,896],sha256_including_final_newline=sha((ending+"\n").encode())),
        FCAPI_inclusive=selected,original_extensions=list(PARTS),namespace_of_new_object="TP01.Interfaces.X",
        stated_limit="Assembly of X from the same blueprint. No identity of chosen enumerations between Lean versions is assumed.")

def check(lean,env,d,name,src):
    f=d/(name+".lean")
    f.write_text(src,encoding="utf-8")
    expected=re.findall(r"^#print axioms (\S+)\s*$",src,re.M)
    require(expected,"No targets "+name)
    print("Checking",name,flush=True)
    log=capture([lean,"-j","1","-o",name+".olean",f.name],env=env,cwd=d)
    clean(log)
    ax=audited_axioms(log,expected)
    return log,dict(source_sha256=digest(f),inspected_targets=ax,warnings=log.count("warning:"),
        imports=re.findall(r"^import ([^\s]+)",src,re.M))

def support(o):
    d=o.support
    d.mkdir(parents=True,exist_ok=True)
    lean,env,v=env_lean(o.workspace/"origin",d)
    raw=(o.workspace/"origin"/FC).read_bytes()
    result={}
    texts=[]
    for name in ALL:
        s=make(name,raw)
        log,result[name]=check(lean,env,d,name,s)
        texts.append("# "+name+"\n"+log)
    raw_log="\n".join(texts)
    path=o.out/"support.txt"
    path.write_text(raw_log,encoding="utf-8")
    write(o.out/"support.json",dict(lean=v,source_input=MAN["Pauzner741"],
        log_sha256=digest(path),modules=result,queries=sum(len(t["inspected_targets"]) for t in result.values()),
        changes=["Whitespace before tokens m","Import Mathlib.Data.Fintype.Sets in Design",
                 "Declare the finite enumeration instance for Picks using Subtype.fintype in Design"]))
def one(o,side):
    project,mod,ns,target,ctl=SOURCE[side]
    r=read(o.out/"support.json")
    raw=(o.workspace/"origin"/FC).read_bytes()
    for name in ALL:
        require(sha(make(name,raw).encode())==digest(o.support/(name+".lean"))==
            r["modules"][name]["source_sha256"] and (o.support/(name+".olean")).exists(),"Compile support "+name)
    base=o.workspace/"checks"/side
    ref=read(o.save_evidence/(side+".json"))
    require((base/(mod+".lean")).read_bytes()==b"".join(assembly(side,o.workspace,o.extras)[:2]) and
        digest(base/(mod+".lean"))==ref["file_sha256"],"Re-run native741.py")
    d=o.workspace/"paired"/side
    d.mkdir(parents=True,exist_ok=True)
    lean,env,v=env_lean(o.workspace/project,d)
    require(v==r["lean"]==ref["lean"],"Versions disagree")
    env["LEAN_PATH"]=os.pathsep.join([str(o.support),str(base),env["LEAN_PATH"]])
    text,meta=pair(side,o.extras)
    log,info=check(lean,env,d,"Pair741",text)
    logpath=o.out/(side+".txt")
    logpath.write_text(log,encoding="utf-8")
    write(o.out/(side+".json"),dict(lean=v,project=project,log_sha256=digest(logpath),
        root_module_sha256=ref["file_sha256"],assembly=meta,queries=len(info["inspected_targets"]),**info))
    print("PASS",side,len(info["inspected_targets"]),"checks including TP01.Pair741.named_separation.",flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("workspace","extras","catalog","save-evidence","support"):
        p.add_argument("--"+name,type=Path,required=name in ("workspace","extras","save-evidence"))
    p.add_argument("--build",action="store_true")
    p.add_argument("--pair",action="store_true")
    p.add_argument("--side",choices=list(SOURCE),action="append")
    o=p.parse_args()
    require(o.build or o.pair,"No action")
    o.workspace=o.workspace.resolve()
    o.extras=o.extras.resolve()
    o.catalog=(o.catalog or o.workspace/"catalogue").resolve()
    o.save_evidence=o.save_evidence.resolve()
    o.out=o.save_evidence/"paired"
    o.out.mkdir(exist_ok=True)
    o.support=(o.support or o.workspace/"paired/support").resolve()
    require(verify_sources(o.workspace,o.extras,o.catalog)==read(o.save_evidence/"pins.json"),"Review sources")
    if o.build:support(o)
    if o.pair:
        for s in o.side or SOURCE:one(o,s)
if __name__=="__main__":main()
