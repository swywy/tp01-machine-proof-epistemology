#!/usr/bin/env python3
"""Controlled edits for #741. No changed source is called an original replay.

In the 2×2 design the target type and the proof text are fixed. Only the
project root and module header vary. A second test changes the type.
"""
from __future__ import annotations
import argparse, gzip, hashlib, json, os, re, subprocess
from pathlib import Path
from native741 import (SOURCE,FC,REF,MAN,CONTROL,HERE,env_lean,verify_sources,write,
    trace_validate,capture,require,digest,audited_axioms,alignment)
from public_check import CFG
from trace741 import from_archive, read, sha, encode, serialize
MODULE="Variant741"
DNAME="TP01.Scoped.direct"
MODES=["module","legacy"]
ACCESS=["regular","all"]
IMPORTED="FormalConjecturesForMathlib.Data.Int.Order.Basic"
UPPER="TP01.Upper.solved"
TARGET="OMA.disproof"

def inputs(o):
    cat=(o.workspace/"registry"/FC).read_text(encoding="utf-8")
    sign="theorem "+REF.removeprefix("Erdos741.")+" : "
    require(cat.count(sign)==1,sign)
    lower=cat.split(sign)[1].split(" := by")[0]
    require(lower.count("lowerDensity")==3,"Review positive signature")
    upper=lower.replace("lowerDensity","upperDensity")
    port=o.extras/MAN["OMA741"]["name"]
    require(digest(port)==MAN["OMA741"]["sha256"],"Wrong port")
    rows=port.read_text(encoding="utf-8").splitlines()
    require(rows[15]=="import FormalConjectures.ErdosProblems.«741»","Wrong import")
    require(rows[863]=="theorem OMA.disproof : ¬ (type_of% @"+REF+") := by","Wrong headline")
    body="\n".join(rows[864:896])+"\n"
    require(sha(body.encode())=="d766ff879936d07b87dea2260ae791aea90e354034616e5b4a8857d03a302b9e","Proof body changed")
    return lower,upper,rows,body

def experiment(o,mode):
    lower,upper,rows,body=inputs(o)
    header="\n".join(rows[:15])+"\n"
    if mode in ["module",*ACCESS]:
        header+="module\npublic import FormalConjecturesUtil\n"
        if mode in ACCESS:header+="import "+("all " if mode=="all" else "")+IMPORTED+"\n"
    elif mode=="legacy":header+="import FormalConjecturesUtil\n"
    else:raise ValueError(mode)
    header+="/-!\n# TP01. Controlled recompilation of lower-density proof with a local type witness.\n-/\n"
    if mode!="legacy":header+="@[expose] public section\n"
    if mode in ACCESS:header+="#synth Preorder ℤ\n#synth PartialOrder ℤ\n"
    middle="\n".join(rows[16:860])+"\n"
    suffix="section\nvariable (hTP01 : "+lower+")\n"
    suffix+="\n".join(rows[861:864]).replace("type_of% @"+REF,"type_of% @hTP01")+"\n"
    suffix+=body+"end\n"
    suffix+="theorem "+DNAME+" : ¬ ("+lower+") := OMA.disproof\n"
    suffix+="#check "+TARGET+"\n#print axioms "+TARGET+"\n#check "+DNAME+"\n#print axioms "+DNAME+"\n"
    probe=(HERE/"targets/Boundary741.leaninc").read_text(encoding="utf-8").replace("TRACE_ROOT",TARGET)
    fixed=middle+suffix+probe
    require(not re.search(r"\b(?:sorry|axiom|admit|unsafe|native_decide)\b",fixed),"Review edited text")
    require(REF not in fixed and "import FormalConjectures.ErdosProblems" not in fixed,"Registry reference remained")
    return header+fixed,dict(header_sha256=sha(header.encode()),unchanged_between_cells_sha256=sha(fixed.encode()),
        lower_proposition_sha256=sha(lower.encode()),proof_body_sha256=sha(body.encode()),source_body_lines=[865,896])

def save_log(name,raw,receipt,ev):
    out=ev/(name+".txt")
    out.write_text(raw,encoding="utf-8")
    receipt=dict(**receipt,log_sha256=digest(out))
    write(ev/(name+".json"),receipt)
def clean(raw):
    require(not re.search(r"^.*(?:error\(|error:|warning:.*sorry|PANIC|exit code [1-9])",raw,re.M),raw[:800])

def cell(o,side,mode):
    key=side+"-"+mode
    target=o.workspace/"interventions"/key
    target.mkdir(parents=True,exist_ok=True)
    f=target/(MODULE+".lean")
    code,meta=experiment(o,mode)
    f.write_text(code,encoding="utf-8")
    project=SOURCE[side][0]
    lean,env,v=env_lean(o.workspace/project,target)
    print("Running",key,flush=True)
    raw=capture([lean,"-j","1","-o",MODULE+".olean",f.name],cwd=target,env=env)
    clean(raw)
    graph=trace_validate("port",raw)
    ax=audited_axioms(raw,[TARGET,DNAME])
    require(ax[TARGET]==ax[DNAME],"Axioms changed after extracting the direct statement")
    for name,owner in graph["boundary"].items():
        require(owner!="FormalConjectures.ErdosProblems.«741»","Catalogue still present")
    receipt=dict(lean=v,file=f.name,project=project,mode=mode,edited_file_sha256=digest(f),assembly=meta,
        inspected_targets=ax,graph={k:val for k,val in graph.items() if k not in ("local","boundary")})
    data=encode(graph)
    receipt["frontier_uncompressed_sha256"]=sha(data)
    (o.out/(key+"-graph.json.gz")).write_bytes(gzip.compress(data,mtime=0))
    log="\n".join(x for x in raw.splitlines() if not x.startswith(CONTROL))+"\n"
    save_log(key,log,receipt,o.out)
    print(key,len(graph["local"]),len(graph["boundary"]),flush=True)

def obj(o,side,mode):
    key=side+"-"+mode
    d=o.workspace/"interventions"/key
    cert=read(o.out/(key+".json"))
    test,meta=experiment(o,mode)
    require(sha(test.encode())==cert["edited_file_sha256"]==digest(d/(MODULE+".lean"))
            and meta==cert["assembly"],"Re-run intervention with the expected inputs")
    if mode=="all":
        regular=experiment(o,"regular")[0]
        require(regular.replace("import "+IMPORTED,"import all "+IMPORTED)==test,"Extra change beyond all")
    lean,env,v=env_lean(o.workspace/SOURCE[side][0],d)
    f=d/"Identify741.lean"
    fragment,detail=alignment("port",o.extras)
    code="import "+MODULE+"\n/-! # TP01. Compare witness with the original 31 definitions. -/\n"+fragment
    f.write_text(code,encoding="utf-8")
    print("Checking witness against the original definitions",key,flush=True)
    raw=capture([lean,"-j","1",f.name],cwd=d,env=env)
    clean(raw)
    ax=audited_axioms(raw,["TP01.Compared.equal_objects"])
    save_log("object-"+key,raw,dict(lean=v,project=cert["project"],mode=mode,file=f.name,
        treatment_input_sha256=cert["edited_file_sha256"],file_sha256=digest(f),scope=detail,inspected_targets=ax),o.out)

def upper_source(o):
    cfg=CFG["cases"]["FC741U"]
    path=o.extras/cfg["path"]
    require(digest(path)==cfg["sha256"],"Wrong upper source")
    lines=path.read_text(encoding="utf-8").splitlines()
    fragment="\n".join(lines[:34]+lines[61:238]+["end Erdos741"])+"\n"
    edits=[("FormalConjectures.Util.ProblemImports","FormalConjecturesUtil"),
        ("@[category research solved, AMS 5]\n",""),("answer(True)","True"),
        ("open scoped Pointwise","open scoped Pointwise Classical")]
    for a,b in edits:
        require(fragment.count(a)==1,a)
        fragment=fragment.replace(a,b)
    _,upper,_,_=inputs(o)
    fragment+="theorem "+UPPER+" : ("+upper+") := Erdos741.erdos_741.variants.upper.mp True.intro\n"
    fragment+="#print axioms Erdos741.erdos_741.variants.upper\n#print axioms "+UPPER+"\n"
    return fragment,dict(original_source=cfg["url"],source_sha256=digest(path),lines=[[1,34],[62,238]],
        replacements=edits,upper_statement_sha256=sha(upper.encode()))

def one_upper(o):
    folder=o.workspace/"interventions/upper"
    folder.mkdir(parents=True,exist_ok=True)
    lean,env,v=env_lean(o.workspace/"registry",folder)
    code,meta=upper_source(o)
    path=folder/"Upper741.lean"
    path.write_text(code,encoding="utf-8")
    print("Porting the upper-density proof to the same context",flush=True)
    raw=capture([lean,"-j","1","-o","Upper741.olean",path.name],cwd=folder,env=env)
    clean(raw)
    ax=audited_axioms(raw,["Erdos741.erdos_741.variants.upper",UPPER])
    save_log("upper",raw,dict(lean=v,project="registry",file=path.name,edited_file_sha256=digest(path),
        assembly=meta,inspected_targets=ax),o.out)
    print("Upper-density target passed",flush=True)

def one_switch(o):
    key="port-legacy"
    folder=o.workspace/"interventions"/key
    lean,env,v=env_lean(o.workspace/"registry",folder)
    orig=read(o.out/(key+".json"))
    require(digest(folder/(MODULE+".lean"))==orig["edited_file_sha256"],"Check baseline")
    lower,upper,rows,body=inputs(o)
    header="import "+MODULE+"\n/-! # TP01. Intentional mismatch of the density parameter. -/\n"
    header+="open Set\nopen scoped Pointwise\nopen Erdos741.LowerDensityCounterexample\nsection\n"
    def make(p):
        return header+"variable (hTP01 : "+p+")\ntheorem OMA.switched : ¬ (type_of% @hTP01) := by\n"+body+"end\n"
    require(make(lower).replace("lowerDensity","upperDensity",3)==make(upper),"Extra intervention")
    for key,prop in [("matching",lower),("switched",upper)]:
        path=folder/"Attempt741.lean"
        code=make(prop)+"#print axioms OMA.switched\n"*(key=="matching")
        path.write_text(code,encoding="utf-8")
        print("Attempt",key,flush=True)
        a=subprocess.run([lean,"-j","1",path.name],cwd=folder,env=env,
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        log=a.stdout
        receipt=dict(lean=v,project="registry",file=path.name,exit_code=a.returncode,
            edited_file_sha256=digest(path),statement_sha256=sha(prop.encode()),proof_body_sha256=sha(body.encode()),
            compared_without_query_sha256=sha(make(prop).encode()),baseline=orig["edited_file_sha256"])
        if key=="matching":
            require(a.returncode==0,log[:1000])
            clean(log)
            receipt["inspected_targets"]=audited_axioms(log,["OMA.switched"])
            # Preserve this input separately in scratch. Both attempts use the same file name.
            (folder/"Attempt741-matching.lean").write_text(code,encoding="utf-8")
        else:
            require(a.returncode==1 and "Application type mismatch" in log and
                "lowerDensity_CounterexampleA_add_pos" in log and
                ").lowerDensity" in log and ").upperDensity" in log and
                not re.search(r"PANIC|unknown module|invalid import|missing object",log),log[:1000])
            receipt["expected_failure"]="Changed only three density occurrences in the variable type before the same proof. The matching run includes a trailing successful axiom query."
        save_log(key,log,receipt,o.out)
        print("Expected outcome:",key,a.returncode,flush=True)

def args():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("workspace","extras","catalog","save-evidence"):p.add_argument("--"+key,type=Path,required=key=="save-evidence")
    p.add_argument("--side",action="append",choices=list(SOURCE))
    p.add_argument("--mode",action="append",choices=MODES+ACCESS)
    for key in ("matrix","objects","upper","switch","compare","audit"):p.add_argument("--"+key,action="store_true")
    return p.parse_args()
def main():
    o=args()
    o.save_evidence=o.save_evidence.resolve()
    o.out=o.save_evidence/"control"
    if o.matrix or o.objects or o.upper or o.switch:
        o.workspace=o.workspace.resolve()
        o.extras=o.extras.resolve()
        o.catalog=(o.catalog or o.workspace/"catalogue").resolve()
        pins=verify_sources(o.workspace,o.extras,o.catalog)
        require(pins==read(o.save_evidence/"pins.json"),"Wrong input versions")
        o.out.mkdir(parents=True,exist_ok=True)
    if o.matrix:
        for s in o.side or SOURCE:
            for m in o.mode or MODES:cell(o,s,m)
    if o.matrix and o.mode is None and "port" in (o.side or SOURCE):
        for m in ACCESS:cell(o,"port",m)
    if o.objects:
        for s in o.side or SOURCE:
            for m in o.mode or MODES+(ACCESS if s=="port" else []):obj(o,s,m)
    if o.upper:one_upper(o)
    if o.switch:one_switch(o)
    if o.compare or o.audit:summary(o)
    require(o.matrix or o.objects or o.upper or o.switch or o.compare or o.audit,"No actions selected")


def g_read(path):
    b=gzip.decompress(path.read_bytes())
    x=json.loads(b)
    return x,sha(b)

def rename_local(local,n,module,target,ns):
    if n not in local:return n
    name=n.removeprefix("_private."+module+".0.")
    if name==target or name.startswith(target+"."):
        name="$ROOT"+name[len(target):]
    elif name.startswith(ns+"."):
        name="Erdos741."+name[len(ns)+1:]
    return name

def normal(g,module,target,ns):
    local={n for n,row in g.items() if row[0]==module}
    rename=lambda n:rename_local(local,n,module,target,ns)
    table={rename(n):["$FILE" if n in local else m,k,*(sorted(map(rename,r)) for r in rels)]
        for n,(m,k,*rels) in g.items()}
    require(len(table)==len(g),"Normalization collision detected")
    require("$ROOT" in table,"Missing target")
    return table

def frontier(trace,module,side):
    ns,target=SOURCE[side][2:4]
    local={}
    for n,d in trace["local"].items():
        local[n]=[module,"local",d["type"],d["body"],d["constructors"]]
    boundary={n:[owner,"import",[],[],[]] for n,owner in trace["boundary"].items()}
    require(set(local).isdisjoint(boundary),"Producer and external namespaces overlap")
    table={**local,**boundary}
    seen=set()
    todo=[target]
    while todo:
        n=todo.pop()
        if n in seen:continue
        require(n in table,"Missing graph reference: "+n)
        seen.add(n)
        for a in table[n][2:]:todo.extend(a)
    require(seen==set(table),"Unreachable dependency")
    require("sorryAx" not in table and SOURCE[side][4] not in table,"Placeholder reached")
    return normal(table,module,target,ns)

def contrast(a,b):
    ks=set(a)&set(b)
    diffs={field:sorted(n for n in ks if a[n][i]!=b[n][i])
           for i,field in enumerate(("module","kind","type","body","constructors"))}
    return dict(same=a==b,common_names=len(ks),only_left=sorted(set(a)-ks),only_right=sorted(set(b)-ks),changed=diffs)

def validate_logs(folder):
    for p in sorted(folder.glob("*.json")):
        if p.name=="summary.json":continue
        obj=read(p)
        txt=p.with_suffix(".txt")
        require(digest(txt)==obj["log_sha256"],"Archived log changed")
        raw=txt.read_text(encoding="utf-8")
        if p.stem=="switched":
            require(obj["exit_code"]==1 and "Application type mismatch" in raw and
                ").lowerDensity" in raw and ").upperDensity" in raw and
                "lowerDensity_CounterexampleA_add_pos" in raw,"Mismatch control not confirmed")
        else:
            clean(raw)
            expected=obj["inspected_targets"]
            require(expected==audited_axioms(raw,list(expected)),"Mismatch for "+p.name)

def summary(o):
    validate_logs(o.out)
    fronts={}
    full={}
    for side in SOURCE:
        mod,ns,target=SOURCE[side][1:4]
        fronts[side]=frontier(read(o.save_evidence/(side+"-frontier.json")),mod,side)
        full[side]=normal(from_archive(o.save_evidence,side),mod,target,ns)
        require(all(row[0]==full[side][n][0] and (row[1]=="import" or row[2:]==full[side][n][2:])
                for n,row in fronts[side].items()),"Mismatch between projected graphs")
    common=set()
    by_mode={m:set() for m in MODES}
    props=set()
    body_hashes=set()
    for side in SOURCE:
        for mode in MODES:
            key=side+"-"+mode
            desc=read(o.out/(key+".json"))
            z,hs=g_read(o.out/(key+"-graph.json.gz"))
            require(hs==desc["frontier_uncompressed_sha256"],"Frontier hash")
            require(desc["project"]==SOURCE[side][0] and desc["mode"]==mode,key)
            require(desc["file"]==MODULE+".lean" and list(desc["inspected_targets"])==[TARGET,DNAME],key)
            common.add(desc["assembly"]["unchanged_between_cells_sha256"])
            by_mode[mode].add(desc["edited_file_sha256"])
            body_hashes.add(desc["assembly"]["proof_body_sha256"])
            props.add(desc["assembly"]["lower_proposition_sha256"])
            fronts[key]=frontier(z,MODULE,"port")
    for mode in ACCESS:
        key="port-"+mode
        desc=read(o.out/(key+".json"))
        z,hs=g_read(o.out/(key+"-graph.json.gz"))
        require(hs==desc["frontier_uncompressed_sha256"] and desc["mode"]==mode and
                desc["project"]=="registry","Access control metadata")
        common.add(desc["assembly"]["unchanged_between_cells_sha256"])
        body_hashes.add(desc["assembly"]["proof_body_sha256"])
        props.add(desc["assembly"]["lower_proposition_sha256"])
        fronts[key]=frontier(z,MODULE,"port")
    require(len(common)==1 and len(props)==1 and all(len(v)==1 for v in by_mode.values()),"Non-constant conditions")
    for key in ("matching","switched"):
        desc=read(o.out/(key+".json"))
        body_hashes.add(desc["proof_body_sha256"])
    require(len(body_hashes)==1 and next(iter(body_hashes))=="d766ff879936d07b87dea2260ae791aea90e354034616e5b4a8857d03a302b9e","Proof not held fixed")
    require(read(o.out/"matching.json")["statement_sha256"]==next(iter(props)),"Mismatch in lower statement")
    require(read(o.out/"switched.json")["statement_sha256"]==read(o.out/"upper.json")["assembly"]["upper_statement_sha256"],"Mismatch in upper statement")
    report={"scope":"Normalize the goal and its generated suffixes to $ROOT, the module name to $FILE and the local namespace to Erdos741. Remove a single leading _private.<MODULE>.0. only from a local name. Refuse collisions. Each role stores a set of immediate names. No comparison of full terms, elaborator traces, or complete infrastructure dependencies.",
        "originals_closure":contrast(full["origin"],full["port"]),
        "originals_until_import":contrast(fronts["origin"],fronts["port"]),
        "cells":{}, "fixed_part_sha256":next(iter(common)),
        "lower_statement_sha256":next(iter(props)),
        "same_final_32_lines_sha256":next(iter(body_hashes)),
        "all_pairwise_frontier_equalities":{},
        "same_header_between_projects":{},
        "header_contrast_in_each_project":{}}
    for k,g in fronts.items():
        row=g["Erdos741.M_end_ge_16._f"]
        report["cells"][k]=dict(sha256=sha(serialize(g)),local=sum(t[1]=="local" for t in g.values()),
            imported=sum(t[1]=="import" for t in g.values()),
            M_end_ge_16_f_hits=sorted(n for n in row[3] if n=="Int.instConditionallyCompleteLinearOrder"
                or n.startswith("_private.FormalConjecturesForMathlib.Data.Int.Order.Basic.")))
        report["all_pairwise_frontier_equalities"][k]=[j for j in fronts if g==fronts[j]]
    for mode in MODES:
        report["same_header_between_projects"][mode]=contrast(fronts["origin-"+mode],fronts["port-"+mode])
    for s in SOURCE:
        report["header_contrast_in_each_project"][s]=contrast(fronts[s+"-module"],fronts[s+"-legacy"])
    report["object_comparison"]={}
    for side in SOURCE:
        for mode in MODES+(ACCESS if side=="port" else []):
            key=side+"-"+mode
            cert=read(o.out/("object-"+key+".json"))
            require(cert["treatment_input_sha256"]==read(o.out/(key+".json"))["edited_file_sha256"]
                    and list(cert["inspected_targets"])==["TP01.Compared.equal_objects"],"Missing object identity")
            report["object_comparison"][key]=cert["file_sha256"]
    report["single_all_keyword_contrast"]=contrast(fronts["port-regular"],fronts["port-all"])
    file=o.out/"summary.json"
    if o.compare:write(file,report)
    if o.audit:require(report==read(file),"Summary mismatch")
    print("Recomputed normalized frontiers and closure, checked control logs.")
    print(report["all_pairwise_frontier_equalities"])
if __name__=="__main__":main()
