#!/usr/bin/env python3
"""Offline receipt cross-check. Does not invoke or replace either Lean toolchain."""
from pathlib import Path
import json,re,argparse
from run_checks import audited_axioms,require,digest,check_lean_version
ROOT=Path(__file__).resolve().parents[1]
V=ROOT/"verification"
DATA=ROOT/"evidence"

def regression():
    test="'TP01.Size.EndCode.loss_pr'' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
    actual=audited_axioms(test,["loss_pr'"])
    require(list(actual)==["TP01.Size.EndCode.loss_pr'"],"Apostrophe regression")
    for wrong in (test.replace('propext','sorryAx'),test.replace('propext','unknownAx'),
                  test.replace('loss_pr','wrong'),test+test,test.split('[')[0]):
        try: audited_axioms(wrong,["loss_pr'"])
        except RuntimeError: continue
        raise RuntimeError("Parser accepted a bad case: "+wrong)
    return {"valid_multiline_apostrophe":1,"rejected":5}

def entries(raw,labels):
    require(raw.count("depends on axioms:")+raw.count("does not depend on any axioms")==len(labels),
            "Unparsed or missing record")
    checks=audited_axioms(raw,list(labels))
    if isinstance(labels,dict):
        require(checks==labels,"Names or axiom sets differ")
    else:
        require(list(checks)==labels or
                all(n==l or n.endswith("."+l) for n,l in zip(checks,labels)),"Name mismatch")
    return len(checks)

def audit(path,logname=None):
    receipt=json.loads(path.read_bytes())
    check_lean_version(receipt["lean"])
    log=path.with_name(logname) if logname else path.with_suffix(".txt")
    t=log.read_text(encoding="utf-8")
    if "modules" not in receipt:
        labels=receipt.get("targets",receipt.get("target_axioms"))
        n=entries(t,labels)
        count=1
    else:
        parts=re.split(r"^# ([\w]+)(?:\.lean)?\s*$",t,flags=re.M)
        require(not parts[0].strip(),"Unexpected leading text: "+str(log))
        require(parts[1::2]==list(receipt["modules"]),"Module order in "+str(log))
        n=0
        count=len(receipt["modules"])
        for name,body in zip(parts[1::2],parts[2::2]):
            row=receipt["modules"][name]
            if "checks" in row:
                src=V/(name+".lean")
                require(digest(src)==row["source_sha256"],"Source mismatch: "+name)
                labels=re.findall(r"^#print axioms (\S+)\s*$",src.read_text(encoding="utf-8"),re.M)
                require(len(labels)==row["checks"],"Missing targets for "+name)
            else:
                labels=row.get("targets",row.get("inspections"))
            n+=entries(body,labels)
        require(n==receipt.get("axiom_inspections",receipt.get("inspections",n)),"Total mismatch")
    return {"log":str(log.relative_to(ROOT)),"sha256":digest(log),"groups":count,"queries":n}

def run():
    result={"test":regression(),"scope":"4.27 saved stdout only, repeat inspections included"}
    files=[(f,None) for f in sorted((DATA/"public").glob("*.json"))]
    require(len(files)==16,"Expected 16 public outputs")
    for tag in ("lean-checks","extensions-core","extensions","741-objects","741-alignment427","edge","finite","specific","printed","sphere","shifts","literal-apn","literal-april","review","consult","disclosure","disclosure741","joint741","joint","naming"):
        files.append((DATA/(tag+".json"),"lean-axioms.txt" if tag=="lean-checks" else None))
    result["reports"]=[audit(path,name) for path,name in files]
    result["queries"]=sum(p["queries"] for p in result["reports"])
    return result

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--save",type=Path)
    args=cli.parse_args()
    report=run()
    if args.save:args.save.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print("PASS",len(report["reports"]),"logs",report["queries"],"queries, including prior and repeated checks.")
