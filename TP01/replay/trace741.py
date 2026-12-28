#!/usr/bin/env python3
"""Re-read archived declarations in the kernel environment and check occurrence closure.

The graph is a deliberately stated syntactic projection, not an expression hash,
a record of elaborator calls, or a complete list of infrastructure dependencies.
Inspection (--audit) is offline and requires only Python's standard library.
"""
from __future__ import annotations
import argparse,gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
from collections import Counter,deque
from native741 import HERE,SOURCE,assembly,env_lean,verify_sources,write,capture,require,digest,ALLOWED

def read(p):return json.loads(p.read_bytes())
def sha(data):return hashlib.sha256(data).hexdigest()
def encode(v):return json.dumps(v,ensure_ascii=False,separators=(',',':')).encode()+b"\n"
def validated(d,side,root=None):
    g={}
    for row in d:
        mod,n,k,t,v,c=row
        require(n not in g and n and mod,"Name collision or empty field: "+n)
        require(k in {"axiom","def","theorem","opaque","inductive","constructor","recursor","quotient"},k)
        require(all(len(a)==len(set(a)) for a in (t,v,c)),"Duplicate references: "+n)
        require(k=="inductive" or not c,"Invalid constructors field")
        g[n]=[mod,k,t,v,c]
    root=root or SOURCE[side][3]
    seen=set()
    todo=[root]
    while todo:
        n=todo.pop()
        if n in seen:continue
        require(n in g,"Omitted reference "+n)
        seen.add(n)
        for a in g[n][2:]:todo.extend(a)
    require(seen==set(g),"Unreachable names")
    return g

def serialize(g):
    return b"".join(encode([g[n][0],n,*g[n][1:]]) for n in sorted(g))

def describe(g,ev,side):
    project,mod,ns,target,ctl=SOURCE[side]
    cert=read(ev/(side+".json"))
    trace=read(ev/(side+"-frontier.json"))
    axioms=sorted(n for n,r in g.items() if r[1]=="axiom")
    require(set(axioms)<=ALLOWED and axioms==cert["inspected_targets"][target],"Axiom mismatch")
    require(ctl not in g and "sorryAx" not in g,"Unexpected use of a placeholder")
    local={n for n,row in g.items() if row[0]==mod}
    require(local==set(trace["local"]),"Mismatch in reimported local names")
    for name in local:
        item=trace["local"][name]
        require(g[name][2:]==[item[k] for k in ("type","body","constructors")],"Local trace mismatch: "+name)
    for n,owner in trace["boundary"].items():
        require(g[n][0]==owner,"Mismatch at import boundary: "+n)
    # For each significant name retain a shortest example path, not a unique explanation.
    parents={target:None}
    pending=deque([target])
    while pending:
        n=pending.popleft()
        for tag,a in zip(("type","body","constructors"),g[n][2:]):
            for t in a:
                if t not in parents:
                    parents[t]=(n,tag)
                    pending.append(t)
    def path(n):
        a=[]
        while parents[n]:
            p,label=parents[n]
            a.append([p,label,n])
            n=p
        return a[::-1]
    specials=[ns+"."+s for s in ("CounterexampleA","lowerDensity_CounterexampleA_add_pos",
               "exists_cfg_of_partition","target_sumset_ncard_bound")]+["Set.lowerDensity"]+axioms
    return dict(root=target,project=project,names=len(g),modules=len(set(r[0] for r in g.values())),
        local=len(local),direct_import_names=len(trace["boundary"]),kinds=dict(sorted(Counter(r[1] for r in g.values()).items())),
        tagged_occurrence_edges=sum(len(a) for r in g.values() for a in r[2:]),
        axioms_via_reachable_declarations=axioms,control_not_reached=ctl,
        sample_shortest_paths={t:path(t) for t in specials},sha256_raw_graph=sha(serialize(g)))

def run(o,side):
    source=SOURCE[side]
    project,mod,ns,target,ctl=source
    vdir=o.workspace/"checks"/side
    cert=read(o.save_evidence/(side+".json"))
    src=vdir/(mod+".lean")
    require(src.read_bytes()==b"".join(assembly(side,o.workspace,o.extras)[:2]) and
            digest(src)==cert["file_sha256"],"Source not identical to the native input")
    require((vdir/(mod+".olean")).is_file(),"Missing output")
    lean,env,version=env_lean(o.workspace/project,vdir)
    require(cert["lean"]==version,"Version changed")
    temp=vdir/"trace"
    temp.mkdir(exist_ok=True)
    output=o.save_evidence/"trace"
    output.mkdir(exist_ok=True)
    if o.kernel:
        checker=str(Path(lean).with_name("leanchecker"))
        print("Checking module declarations against their imports:",mod,flush=True)
        log=capture([checker,"--verbose",mod],cwd=temp,env=env)
        require(log.strip()=="replaying "+mod,"Review leanchecker output:\n"+log[:500])
        write(output/(side+"-checker.json"),dict(lean=version,command=["leanchecker","--verbose",mod],
            tested_input=cert["file_sha256"],exit_code=0,stdout=log,scope="Replay local declarations in the same kernel against the project's existing imported environment."))
    if not o.trace:return
    probe=HERE/"targets/Trace741.leaninc"
    f=temp/"Trace741.lean"
    f.write_text("import "+mod+"\n"+probe.read_text(encoding="utf-8").replace("TRACE_ROOT",target),encoding="utf-8")
    print("Following reachable names:",target,flush=True)
    log=capture([lean,"-j","1",f.name],cwd=temp,env=env)
    with (temp/"closure.jsonl").open(encoding="utf-8") as h:
        g=validated(map(json.loads,h),side)
    desc=describe(g,o.save_evidence,side)
    a=desc["axioms_via_reachable_declarations"]
    expected=["TP01_AXIOM "+x for x in a]+[f"TP01_ROWS {len(g)} {len(a)}"]
    require(sorted(log.strip().splitlines())==sorted(expected),"Extra or missing diagnostic:\n"+log[:900])
    raw=serialize(g)
    (output/(side+".jsonl.gz")).write_bytes(gzip.compress(raw,compresslevel=7,mtime=0))
    write(output/(side+".json"),dict(lean=version,probe_sha256=digest(probe),assembled_sha256=digest(f),
        scope="Legacy import. Direct constants of types, bodies incl. opaque, and inductive constructors. No expression order, multiplicities, or generation history.",
        stdout=log,**desc))
    print("Saved",len(g),"reachable names,",len(a),"axioms.",flush=True)

def from_archive(ev,side):
    t=ev/"trace"
    stored=read(t/(side+".json"))
    path=t/(side+".jsonl.gz")
    raw=gzip.decompress(path.read_bytes())
    require(sha(raw)==stored["sha256_raw_graph"],"Altered graph")
    g=validated(map(json.loads,raw.splitlines()),side)
    desc=describe(g,ev,side)
    require(all(stored[k]==v for k,v in desc.items()),"Evidence mismatch")
    probe=HERE/"targets/Trace741.leaninc"
    require(digest(probe)==stored["probe_sha256"],"Different probe")
    script="import "+SOURCE[side][1]+"\n"+probe.read_text(encoding="utf-8").replace("TRACE_ROOT",SOURCE[side][3])
    require(sha(script.encode())==stored["assembled_sha256"],"Different command")
    return g

def project(g,side):
    _,mod,ns,target,ctl=SOURCE[side]
    def rename(n):
        if n==target:return "$ROOT"
        return n.replace(ns+".","Erdos741.").replace("_private."+mod+".","_private.$FILE.")
    normalized={rename(n):["$FILE" if m==mod else m,k,*(sorted(map(rename,a)) for a in (t,v,c))]
                for n,(m,k,t,v,c) in g.items()}
    require(len(g)==len(normalized),"Unstable projection")
    return normalized

def compare(ev):
    graphs={side:project(from_archive(ev,side),side) for side in SOURCE}
    x,y=graphs.values()
    common=set(x)&set(y)
    changes={key:sorted(n for n in common if x[n][i]!=y[n][i])
        for i,key in enumerate(("module","kind","type","body","constructors"))}
    return dict(scope="Printed names. Normalize the two goals to $ROOT, the two compiling modules and their private name prefixes to $FILE, and namespace prefixes as specified. Compare sets of direct names by role. Not equality of proof expressions.",
        normalized_namespace="Erdos741.LowerDensityCounterexample. -> Erdos741.",
        shared_names=len(common),origin_only=sorted(set(x)-common),port_only=sorted(set(y)-common),
        changed=changes,normalized_equal=x==y,
        projected_sha256={k:sha(serialize(v)) for k,v in graphs.items()})

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--save-evidence",type=Path,required=True,help="Same folder as native741.py")
    for a in ("workspace","extras","catalog"):p.add_argument("--"+a,type=Path)
    p.add_argument("--side",action="append",choices=list(SOURCE))
    for a in ("trace","kernel","compare","audit"):p.add_argument("--"+a,action="store_true")
    o=p.parse_args()
    o.save_evidence=o.save_evidence.resolve()
    if o.trace or o.kernel:
        o.workspace=o.workspace.resolve()
        o.extras=o.extras.resolve()
        o.catalog=(o.catalog or o.workspace/"catalogue").resolve()
        pins=verify_sources(o.workspace,o.extras,o.catalog)
        require(pins==read(o.save_evidence/"pins.json"),"Different sources")
        for side in o.side or SOURCE:run(o,side)
    if o.compare or o.audit:
        d=compare(o.save_evidence)
        file=o.save_evidence/"trace/comparison.json"
        if o.compare:write(file,d)
        if o.audit:require(d==read(file),"Comparison changed")
        print("Reconstructed comparison:",d["shared_names"],"names shared, equal projection:",d["normalized_equal"])
    require(o.trace or o.kernel or o.compare or o.audit,"No checks selected")
if __name__=="__main__":main()
