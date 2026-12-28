#!/usr/bin/env python3
"""Compare identical module/goal names in two separate environments.
Only the order of the Boolean arguments in the answer record is changed.
The trace records direct names by role. It never records argument order.
"""
from __future__ import annotations
import argparse,gzip,re,os,json,sys
from pathlib import Path
from native741 import HERE,write,capture,digest,require,audited_axioms,env_lean,verify_sources,ALLOWED
from trace741 import sha,read,serialize,validated
from intervene741 import clean,save_log
ROOT="TP01.Citation.answer"
SOURCE=HERE/"targets/Order741.lean"
TRACE=HERE/"targets/Trace741.leaninc"
PAIRS={"forward":"false true","reverse":"true false"}

def answer(pair):
    return f"""import Order741
/-! # TP01. A signed answer with ordered arguments. -/
namespace TP01.Citation
theorem answer : verdict {pair} ↔ smaller {pair} := comparison {pair}
#print answer
#print axioms answer
end TP01.Citation
"""

def load_graph(folder,key):
    b=gzip.decompress((folder/(key+".jsonl.gz")).read_bytes())
    g=validated(map(json.loads,b.splitlines()),None,ROOT)
    require(serialize(g)==b,"Noncanonical graph "+key)
    return g
def profile(g):
    axs=sorted(n for n,r in g.items() if r[1]=="axiom")
    require(set(axs)==ALLOWED,"Check trace of logical basis")
    require("TP01.Citation.comparison" in g[ROOT][3] and
        {"Bool.false","Bool.true"}<=set(g[ROOT][2])&set(g[ROOT][3]),"Missing expected reference")
    require("TP01.Interfaces.X_selfsum" in g and "TP01.Original.not_all" in g,"Named objects lost")
    return dict(raw_sha256=sha(serialize(g)),root_row=g[ROOT],n_names=len(g),
        n_modules=len(set(r[0] for r in g.values())),tagged_edges=sum(len(a) for r in g.values() for a in r[2:]),axioms=axs)
def build(o):
    w=o.workspace.resolve()
    verify=verify_sources(w,o.extras.resolve(),(o.catalog or w/"catalogue").resolve())
    require(verify==read(o.save_evidence/"pins.json"),"Source mismatch")
    base=w/"ordered"
    base.mkdir(exist_ok=True)
    o.out.mkdir(exist_ok=True)
    parent=read(o.save_evidence/"paired/port.json")
    root=w/"paired/port"
    require(digest(root/"Pair741.lean")==parent["source_sha256"],"Wrong parent")
    lean,env,version=env_lean(w/"registry",base)
    require(parent["lean"]==version,"Different compiler")
    env["LEAN_PATH"]=os.pathsep.join([str(w/s) for s in ("checks/port","paired/support","paired/port")]+[env["LEAN_PATH"]])
    (base/SOURCE.name).write_bytes(SOURCE.read_bytes())
    print("Checking common inclusion proof",flush=True)
    log=capture([lean,"-j","1","-o","Order741.olean",SOURCE.name],cwd=base,env=env)
    clean(log)
    checks=audited_axioms(log,["strict","reversed","comparison","no_readout"])
    save_log("base",log,dict(lean=version,parent=parent["source_sha256"],
        file_sha256=digest(SOURCE),inspected_targets=checks),o.out)
    for key,pair in PAIRS.items():
        print("Compiling and tracing",key,flush=True)
        d=base/key
        d.mkdir(exist_ok=True)
        src=answer(pair)
        (d/"Report741.lean").write_text(src,encoding="utf-8")
        en=dict(env,LEAN_PATH=str(d)+os.pathsep+env["LEAN_PATH"])
        log=capture([lean,"-j","1","-o","Report741.olean","Report741.lean"],env=en,cwd=d)
        clean(log)
        ax=audited_axioms(log,[ROOT])
        require("comparison "+pair in log,"Argument report not found:\n"+log[:600])
        probe="import Report741\n"+TRACE.read_text(encoding="utf-8").replace("TRACE_ROOT",ROOT)
        (d/"Trace741.lean").write_text(probe,encoding="utf-8")
        msg=capture([lean,"-j","1","Trace741.lean"],cwd=d,env=en)
        clean(msg)
        with (d/"closure.jsonl").open(encoding="utf-8") as f:
            g=validated(map(json.loads,f),None,ROOT)
        summary=profile(g)
        expected=["TP01_AXIOM "+x for x in summary["axioms"]]+[f"TP01_ROWS {len(g)} 3"]
        require(sorted(msg.strip().splitlines())==sorted(expected),msg[:300])
        (o.out/(key+".jsonl.gz")).write_bytes(gzip.compress(serialize(g),compresslevel=7,mtime=0))
        save_log(key,log,dict(lean=version,module="Report741",root=ROOT,arguments=pair,
            file_sha256=sha(src.encode()),source=src,inspected_targets=ax,trace=msg,
            trace_source_sha256=sha(probe.encode()),profile=summary),o.out)
        print(key,summary["raw_sha256"],len(g),flush=True)
def audit(o):
    def check_record(k):
        r=read(o.out/(k+".json"))
        txt=o.out/(k+".txt")
        require(digest(txt)==r["log_sha256"],k+" log")
        expected=r["inspected_targets"]
        raw=txt.read_text(encoding="utf-8")
        clean(raw)
        require(audited_axioms(raw,list(expected))==expected,k+" axioms")
        return r
    b=check_record("base")
    require(digest(SOURCE)==b["file_sha256"] and read(o.save_evidence/"paired/port.json")["source_sha256"]==b["parent"],"Proof source")
    data={}
    for key,pair in PAIRS.items():
        r=check_record(key)
        require(r["source"]==answer(pair) and sha(answer(pair).encode())==r["file_sha256"],key)
        probe="import Report741\n"+TRACE.read_text(encoding="utf-8").replace("TRACE_ROOT",ROOT)
        require(r["trace_source_sha256"]==sha(probe.encode()),"Changed probe")
        data[key]=load_graph(o.out,key)
        require(r["profile"]==profile(data[key]) and r["profile"]["axioms"]==r["inspected_targets"][ROOT],key+" profile")
    require(data["forward"]==data["reverse"],"Name graphs disagree")
    require(answer("false true").replace("false true","true false")==answer("true false"),"Other text changes")
    print("PASS. Identical tagged direct-name sets at every reachable declaration. No renaming. Different ordered inclusion questions.")
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("workspace","catalog","extras","save-evidence"):p.add_argument("--"+k,type=Path,required=k=="save-evidence")
    p.add_argument("--run",action="store_true",help="Requires paired741.py for the port")
    o=p.parse_args()
    o.save_evidence=o.save_evidence.resolve()
    o.out=o.save_evidence/"order"
    if o.run:build(o)
    audit(o)
if __name__=="__main__":main()
