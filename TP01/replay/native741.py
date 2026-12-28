#!/usr/bin/env python3
"""Pinned, two-repository #741 replay in the original Lean 4.33.1 toolchain.

Each native source is an unchanged byte prefix. Only append target queries,
a count-level restatement and the local dependency probe. Reproduce the
distinct project builds with shared *external* packages, never with shared
project outputs. No calls to online judging services or private endpoints.
"""
from __future__ import annotations
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys
from collections import Counter
from public_check import HERE,pin,digest,require,capture
from acquire import get_repo,git,github_file
from lineage import MAN,compare,verified
from run_checks import AXIOM_RE,ALLOWED,audited_axioms
from objects741 import PARTS,addon

PINS=json.loads((HERE/"native741-sources.json").read_bytes())
FC="FormalConjectures/ErdosProblems/741.lean"
DEN="FormalConjecturesForMathlib/Data/Set/Density.lean"
REF="Erdos741.erdos_741.variants.lower"
SOURCE={
 "origin":("origin","Source741","Erdos741",REF,"Erdos741.erdos_741.parts.i"),
 "port":("registry","Port741","Erdos741.LowerDensityCounterexample","OMA.disproof",REF),
}
CONTROL="TP01_FRONTIER "
def write(p,obj):
    p.parent.mkdir(exist_ok=True,parents=True)
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
def verify_external(p,key):
    require(digest(p)==PINS[key]["sha256"],"Wrong "+key)
    require(git(p.parent,"hash-object",p.name)==PINS[key]["git_blob"],"Wrong Git blob: "+key)
def get_sources(root):
    root.mkdir(parents=True,exist_ok=True)
    for project,z in PINS["projects"].items():
        p=root/project
        if not p.exists():get_repo(p,z["url"],z["rev"])
        pin(p,z["rev"])
        require(digest(p/"lake-manifest.json")==MAN["PauznerManifest"]["sha256"],"Manifest changed")
    pkgs=root/"registry/.lake/packages"
    manifest=json.loads((root/"registry/lake-manifest.json").read_bytes())
    require({r["name"]:r["rev"] for r in manifest["packages"]}==PINS["packages"],"Packages changed")
    for r in manifest["packages"]:
        p=pkgs/r["name"]
        if not p.exists():get_repo(p,r["url"].removesuffix(".git"),r["rev"])
        pin(p,r["rev"])
    local=root/"origin/.lake/packages"
    local.parent.mkdir(exist_ok=True)
    if not local.exists(): local.symlink_to("../../registry/.lake/packages",target_is_directory=True)
    require(local.resolve()==pkgs.resolve(),"Check shared external libraries")
def get_catalog(folder):
    folder.mkdir(parents=True,exist_ok=True)
    for label,name in [("catalog","catalog.json"),("client","oma.sh")]:
        p=folder/name
        if not p.exists():github_file(p,PINS[label]["url"],PINS[label]["sha256"],PINS[label]["git_blob"])
        verify_external(p,label)
def verify_sources(root,extras,catalog):
    trees={}
    for project,z in PINS["projects"].items():
        p=root/project
        pin(p,z["rev"])
        for f,tag in [("lake-manifest.json","PauznerManifest"),("lean-toolchain","PauznerToolchain"),(DEN,"PauznerDefs")]:
            require(digest(p/f)==MAN[tag]["sha256"],"Input changed: "+f)
        trees[project]={s:git(p,"rev-parse","HEAD:"+s) for s in [
            "FormalConjecturesForMathlib","FormalConjecturesForMathlib.lean",
            "FormalConjecturesUtil","FormalConjecturesUtil.lean"]}
        for n,rev in PINS["packages"].items():
            pin(p/".lake/packages"/n,rev)
    require(digest(root/"registry"/FC)==PINS["registry_problem_sha256"],"Registry problem changed")
    require(digest(root/"origin"/FC)==MAN["Pauzner741"]["sha256"],"Origin problem changed")
    compare(extras)
    verify_external(catalog/"catalog.json","catalog")
    verify_external(catalog/"oma.sh","client")
    index=json.loads((catalog/"catalog.json").read_bytes())
    meta=index["meta"]
    require(meta["upstreamCommit"]==PINS["projects"]["registry"]["rev"],"Check original registry")
    require(meta["upstream"]==PINS["projects"]["registry"]["url"],"Check original registry URL")
    items=[q for q in index["problems"] if q["id"]==REF]
    require(len(items)==1,"Expect one exact match")
    q=items[0]
    decl=(root/"registry"/FC).read_text(encoding="utf-8").splitlines(keepends=True)
    require(q["file"]==FC and q["decl"]==REF and
            "".join(decl[q["line"]-1:]).startswith(q["lean"]+" := by"),"Catalogue statement mismatch")
    client=(catalog/"oma.sh").read_text(encoding="utf-8").splitlines()
    require("upstreamCommit" in client[42] and "data/catalog.json" in client[42],"Pin not found")
    return {"manifest_sha256":MAN["PauznerManifest"]["sha256"],"commits":PINS["projects"],
      "project_objects":trees,"external_lean_packages":PINS["packages"],
      "catalogue":{"commit":meta["upstreamCommit"],"declaration":q["decl"],"line":q["line"],
        "file":q["file"],"exact_statement_prefix":True,"client_line":43,
        "warning":"Static task description, not the history or outcome of a checker."}}
def build(root):
    for project,target in [("registry","FormalConjecturesUtil"),("registry","FormalConjectures.ErdosProblems.«741»"),
                          ("origin","FormalConjecturesUtil")]:
        print("Building",project,target,flush=True)
        subprocess.run(["lake","build",target],cwd=root/project,check=True)
def env_lean(p,extra):
    env=dict(os.environ,LEAN_NUM_THREADS="1")
    lean=capture(["lake","env","which","lean"],cwd=p,env=env).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=p,env=env).strip().splitlines()[-1]
    roots=[str((p/i).resolve()) for i in paths.split(os.pathsep) if i]
    env["LEAN_PATH"]=os.pathsep.join([str(extra)]+roots)
    version=capture([lean,"--version"],cwd=p,env=env).strip()
    require(PINS["compiler_commit"] in version and ("version "+PINS["toolchain"]+",") in version,version)
    return lean,env,version
def assembly(side,root,extras):
    project,name,ns,target,control=SOURCE[side]
    src=root/"origin"/FC if side=="origin" else extras/MAN["OMA741"]["name"]
    out=src.read_bytes()
    require(digest(src)==MAN["Pauzner741" if side=="origin" else "OMA741"]["sha256"],"Unpinned input")
    rest=(HERE/"targets/Native741.leaninc").read_text(encoding="utf-8")
    rest=rest.replace("TP01_NS",ns).replace("TP01_ROOT_TARGET",target).replace("TP01_CONTROL",control)
    trace=(HERE/"targets/Boundary741.leaninc").read_text(encoding="utf-8").replace("TRACE_ROOT",target)
    names=[target]+[ns+"."+q for q in ("CounterexampleA","sumset_scale_bound","lowerDensity_CounterexampleA_add_pos",
      "exists_cfg_of_partition","target_sumset_ncard_bound")]+["TP01.Native."+q for q in ("by_count","verified","identified")]
    return out,b"\n\n"+rest.encode("utf-8")+b"\n"+trace.encode("utf-8"),names
def trace_validate(side,raw):
    project,name,ns,target,control=SOURCE[side]
    found=[s[len(CONTROL):] for s in raw.splitlines() if s.startswith(CONTROL)]
    require(len(found)==1,"Missing frontier")
    data=json.loads(found[0])
    local={s["name"]:s for s in data["local"]}
    external=dict(data["boundary"])
    require(len(local)==len(data["local"]) and len(external)==len(data["boundary"]),"Name collision")
    require(set(local).isdisjoint(external) and target in local,"Trace mismatch")
    all_names=set(local)|set(external)
    require(not {control,"sorryAx"} & all_names,"Placeholder in local proof or immediate import boundary")
    for q in ("CounterexampleA","lowerDensity_CounterexampleA_add_pos","exists_cfg_of_partition","target_sumset_ncard_bound"):
        require(ns+"."+q in local,"Missing verified use: "+q)
    seen=set()
    todo=[target]
    while todo:
        c=todo.pop()
        if c in seen: continue
        seen.add(c)
        if c in local:
            for tag in ["type","body","constructors"]:
                todo.extend(local[c][tag])
    require(seen==all_names,"Frontier is not locally closed")
    return {"target":target,"excluded_control":control,"local_declarations":len(local),
            "immediate_imports":len(external),"immediate_import_modules":len(set(external.values())),
            "local":dict(sorted(local.items())),"boundary":dict(sorted(external.items()))}
def run_one(side,opts):
    project,name,ns,target,control=SOURCE[side]
    d=opts.workspace/"checks"/side
    d.mkdir(parents=True,exist_ok=True)
    lean,env,v=env_lean(opts.workspace/project,d)
    body,post,names=assembly(side,opts.workspace,opts.extras)
    f=d/(name+".lean")
    f.write_bytes(body+post)
    cmd=[lean,"-j","1"]
    if opts.heartbeats:cmd.append("-DmaxHeartbeats="+str(opts.heartbeats))
    cmd+=["-o",name+".olean",f.name]
    print("Native source:",side,flush=True)
    log=capture(cmd,cwd=d,env=env)
    require("error:" not in log and "error(" not in log,"Native source error")
    vals=[(t,a) for t,a in AXIOM_RE.findall(log) if t==control]
    require(len(vals)==1 and "sorryAx" in vals[0][1],"Placeholder positive control failed")
    clean=AXIOM_RE.sub(lambda m: "" if m[1]==control else m[0],log)
    inspected=audited_axioms(clean,names)
    trace=trace_validate(side,log)
    info={"source":MAN["Pauzner741" if side=="origin" else "OMA741"],"lean":v,
          "working_tree":PINS["projects"][project],"file":f.name,"file_sha256":digest(f),
          "unchanged_prefix_bytes":len(body),"appendix_sha256":hashlib.sha256(post).hexdigest(),
          "command":["lean",*cmd[1:]],"number_of_source_sorry_warnings":len(re.findall(r"warning:.*sorry",log)),
          "all_warnings":len(re.findall("warning:",log)),"inspected_targets":inspected,
          "control_not_counted":{"name":control,"expected_placeholder":True,"reported":vals[0][1]},
          "trace_summary":{k:v for k,v in trace.items() if k not in ("local","boundary")}}
    if side=="port":require(info["number_of_source_sorry_warnings"]==0,"Unexpected port placeholders")
    write(opts.save_evidence/(side+".json"),info)
    write(opts.save_evidence/(side+"-frontier.json"),trace)
    summary="\n".join(x for x in log.splitlines() if not x.startswith(CONTROL))+"\n"
    (opts.save_evidence/(side+".txt")).write_text(summary.replace(str(d),"<work>"),encoding="utf-8")
    print("PASS",side,len(names),"axiom checks, one separate placeholder control.",flush=True)

def extract_definitions(lines):
    # Among the helpers, select only definitions up to and including the set.
    # Record exact source ranges. Leave reducibility attributes unchanged.
    ranges=[]
    defs=[]
    pat=re.compile(r"^(?:@\[irreducible\] )?(?:noncomputable )?(?:def|abbrev) (\w+)\b")
    for i,row in enumerate(lines):
        m=pat.match(row)
        if m is None: continue
        j=i+1
        while j<len(lines) and lines[j].startswith("  "): j+=1
        defs.append("\n".join(lines[i:j]))
        ranges.append({"name":m[1],"inclusive":[i+1,j]})
        if m[1]=="CounterexampleA":break
    require(ranges[-1]["name"]=="CounterexampleA" and len(ranges)==31,"Check witness definitions")
    return "\n\n".join(defs),ranges

def alignment(side,extras):
    other="OMA741" if side=="origin" else "Pauzner741"
    text,lines=extract_definitions(verified(extras/MAN[other]["name"],other))
    ns=SOURCE[side][2]
    proof="""
end TP01.Compared
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
theorem TP01.Compared.equal_objects :
    TP01.Compared.CounterexampleA = TP01_NS.CounterexampleA := by
  rfl'
#check TP01.Compared.equal_objects
#print axioms TP01.Compared.equal_objects
""".replace("TP01_NS",ns)
    modified="""open Set
open scoped Pointwise
namespace TP01.Compared
"""+text+"\n"+proof
    return modified,{"other_input":other,"definition_ranges":lines,
         "recopied_into":"TP01.Compared","comparison_target":ns+".CounterexampleA",
         "meaning":"Equality checked under a common import context. This is not a theorem about proof discovery or transitive dependencies."}

def common_code():
    # Re-use selected TP01 metric/count lemmas. All are recompiled in the
    # new context. No old olean files enter a native run.
    batch={
      "BaseCount":["hit","miss","hit_le","hit_mono","hit_split","hit_extra"],
      "Frequency":["ratio","ratio_le","ratio_nn","dist_miss","recip","floor_ratio"],
      "SignTransfer":["ceiling_ratio"],"Peak":["Peak","peak_one"],
      "FCAPI":["partial_eq","lower","upper","natural"]}
    chunks=["open Set Filter\nopen scoped Pointwise Topology\nnamespace TP01.Common\nnoncomputable section"]
    for key,names in batch.items():
        p=HERE/("FCAPI.lean" if key=="FCAPI" else "common/"+key+".lean")
        if key=="FCAPI":
            chunks.append("end\nend TP01.Common\nnamespace TP01.Interfaces")
        raw=p.read_text(encoding="utf-8")
        for name in names:
            found=re.search(r"^(?:def|theorem) "+name+r"\b.*?(?=\n(?:\n|(?:def|theorem) ))",raw,re.M|re.S)
            require(found is not None,"Missing support lemma: "+name)
            chunks.append(found[0])
    chunks.append("end TP01.Interfaces")
    return "\n\n".join(chunks).replace("≤m","≤ m")

def original_analysis(side):
    chain=["OriginalGap","BoundedMove","OriginalUpper","OriginalMass","OriginalLabels",
           "OriginalBridge","OriginalPeriod","OriginalTails","OriginalLimits"]
    require(set(chain)==set(PARTS)-{"OriginalFar"},"Check native scope")
    out=[common_code()]
    targets=[]
    for key in chain:
        s,names=addon(key,SOURCE[side][2])
        out.append(s)
        targets.extend(names)
    text="\n\n".join(out)
    require(not re.search(r"\b(sorry|axiom|admit|native_decide|unsafe)\b",text),"Forbidden in extension")
    return text,targets
def extra_check(side,opts,step):
    project,name,ns,target,control=SOURCE[side]
    d=opts.workspace/"checks"/side
    lean,env,v=env_lean(opts.workspace/project,d)
    cert=json.loads((opts.save_evidence/(side+".json")).read_bytes())
    body,post,_=assembly(side,opts.workspace,opts.extras)
    require((d/(name+".lean")).read_bytes()==body+post and
            digest(d/(name+".lean"))==cert["file_sha256"],"Recheck the native source first")
    require((d/(name+".olean")).is_file(),"Missing native output")
    if step=="alignment":
        code,details=alignment(side,opts.extras)
        targets=["TP01.Compared.equal_objects"]
    elif step=="analysis":
        code,targets=original_analysis(side)
        details={"independently_recompiled_count_support":True,"new_complete_basis_included":False}
    else: raise ValueError(step)
    out=name+step.capitalize()
    f=d/(out+".lean")
    f.write_text("import "+name+"\n"+code,encoding="utf-8")
    print("Checking",side,step,flush=True)
    result=capture([lean,"-j","1","-o",out+".olean",f.name],cwd=d,env=env)
    require("error:" not in result and "error(" not in result and
            not re.search(r"warning:.*sorry",result),result)
    audited=audited_axioms(result,targets)
    receipt={"lean":v,"parent_file_sha256":cert["file_sha256"],"source_sha256":digest(f),
         "scope":details,"warning_count":result.count("warning:"),"inspected_targets":audited}
    write(opts.save_evidence/(side+"-"+step+".json"),receipt)
    (opts.save_evidence/(side+"-"+step+".txt")).write_text(result.replace(str(d),"<work>"),encoding="utf-8")
    print("PASS",side,step,len(audited),"checks.",flush=True)

def compare_traces(folder):
    a,b=[json.loads((folder/(s+"-frontier.json")).read_bytes()) for s in SOURCE]
    def project(x):
        def short(s):
            if s==x["target"]:return "$ROOT"
            return s.replace("Erdos741.LowerDensityCounterexample.","Erdos741.")
        return {short(k):{tag:sorted(map(short,row[tag])) for tag in ("type","body","constructors")}
                for k,row in x["local"].items()}
    pa,pb=map(project,(a,b))
    ea,eb=a["boundary"],b["boundary"]
    left=set(pa);right=set(pb)
    changed=sorted(s for s in left&right if pa[s]!=pb[s])
    result={"projection":"Target to $ROOT. Replace the prefix Erdos741.LowerDensityCounterexample. with Erdos741. Everywhere else retain exact printed names.",
      "left":"origin","right":"port",
      "shared_projected_local_names":len(left&right),
      "left_only_local":sorted(left-right),"right_only_local":sorted(right-left),
      "changed_local_dependency_lists":changed,
      "shared_imported_names":len(set(ea)&set(eb)),"left_only_imported":sorted(set(ea)-set(eb)),
      "right_only_imported":sorted(set(eb)-set(ea)),
      "module_disagreements":sorted(s for s in set(ea)&set(eb) if ea[s]!=eb[s]),
      "scope":"Only direct constant occurrences in local types and values, recursively until first import. No transitive imported graph, expression equality, elaborator trace, or authorship inference."}
    write(folder/"frontiers-compared.json",result)
    print("Shared local names:",len(left&right),"shared external names:",len(set(ea)&set(eb)))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--workspace",type=Path,required=True)
    p.add_argument("--extras",type=Path,required=True,help="Directory from acquire.py")
    p.add_argument("--catalog",type=Path,help="Two pinned OMA metadata inputs, by default WORKSPACE/catalogue")
    p.add_argument("--save-evidence",type=Path,required=True)
    p.add_argument("--fetch",action="store_true",help="Fetch two public repositories, shared packages and two metadata files")
    p.add_argument("--build",action="store_true",help="Run Lake project builds")
    p.add_argument("--native",action="store_true",help="Check complete unmodified public sources plus post-checks")
    p.add_argument("--align",action="store_true",help="Check the object equality after transplanting the other definitions")
    p.add_argument("--analysis",action="store_true",help="Recompile the exact-density and gaps proofs under original imports")
    p.add_argument("--side",choices=tuple(SOURCE),action="append")
    p.add_argument("--heartbeats",type=int,help="Optional explicit resource budget override for native source only")
    p.add_argument("--compare",action="store_true",help="Compare two locally generated import frontiers")
    o=p.parse_args()
    o.workspace=o.workspace.resolve()
    o.extras=o.extras.resolve()
    o.catalog=(o.catalog or o.workspace/"catalogue").resolve()
    o.save_evidence=o.save_evidence.resolve()
    if o.heartbeats is not None: require(o.heartbeats>0,"Use a positive budget")
    if o.fetch:
        get_sources(o.workspace)
        get_catalog(o.catalog)
    summary=verify_sources(o.workspace,o.extras,o.catalog)
    for side in SOURCE:
        assembly(side,o.workspace,o.extras)
        alignment(side,o.extras)
        original_analysis(side)
    write(o.save_evidence/"pins.json",summary)
    print("Verified fixed inputs and assembly. This message alone is not a Lean result.",flush=True)
    if o.build:
        build(o.workspace)
        verify_sources(o.workspace,o.extras,o.catalog)
    for side in o.side or SOURCE:
        if o.native: run_one(side,o)
        if o.align: extra_check(side,o,"alignment")
        if o.analysis: extra_check(side,o,"analysis")
    if o.compare: compare_traces(o.save_evidence)
if __name__=="__main__":main()
