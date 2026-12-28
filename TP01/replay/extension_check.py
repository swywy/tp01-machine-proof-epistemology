#!/usr/bin/env python3
"""Rebuild all TP01 mathematical extensions in an empty private directory.

Run after preparing the pinned APN dependencies with Lake. Without --core-only
the last file also checks all central conclusions against named FC definitions.
No download, source changes or file publication is performed by this command.
"""
from __future__ import annotations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import sys

HERE=Path(__file__).resolve().parent
VER=HERE.parent/"verification"
sys.path[:0]=[str(VER),str(HERE),str(HERE/"common"),str(HERE/"exact")]
import assemble
import assemble_thin
import construct
from public_check import CFG, check_root, PROJECT, GROUPS
from run_checks import ALLOWED, audited_axioms, capture, check_lean_version, digest, require

STD="Gap Lower125 Zone ZoneRatio Rank Bases FiniteTransfer Eight GapB Erasure Scales".split()
COMMON=("BaseCount Frequency PredicateCount Powers125 Translate125 Band125 "
        "SignTransfer Analytic125 RankAPI Peak CubeBase CubeMass CubeShift Cube "
        "DonorW Window InitialW RowsW EmitW CoverW BucketW DonorThin CommonW AnalyticW").split()
EXACT=("Seven Design StageX AllX LightX DigitX CountX ClassifyX FiberX EstimateX "
       "ExactX ConsequencesX OscillateX ProfileX").split()
PROFILES="FullZ Roles Patterns Quarter Discard Records ScaleCost ScaleRecords Bound26".split()
SOURCE_DIRS={name:folder for folder,group in {"common":COMMON,"exact":EXACT,
              "profiles":PROFILES}.items() for name in group}
SOURCE_DIRS.update(PROJECT)
GENERATED={"DonorW":assemble,"DonorThin":assemble_thin,"Design":construct}
MODEL=json.loads((HERE/"lower-ledger.json").read_text())["Pauzner741"]

def plan(build,raw,with_api):
    source_map={}
    require(set(SOURCE_DIRS)-set(GENERATED) ==
            {p.stem for d in ("common","exact",*GROUPS) for p in (HERE/d).glob("*.lean")},
            "Unexpected source file inventory")
    for name in STD+list(SOURCE_DIRS)+(["FCAPI"] if with_api else []):
        path=build/(name+".lean")
        if name in GENERATED:
            module=GENERATED[name]
            source=module.build(raw)
            path.write_text(source,encoding="utf-8")
            ref=Path(module.__file__).resolve()
            location=str(ref.relative_to(HERE.parent))
        else:
            root=VER if name in STD else HERE/SOURCE_DIRS.get(name,"")
            original=(HERE if name=="FCAPI" else root)/path.name
            location=str(original.relative_to(HERE.parent))
            path.write_bytes(original.read_bytes())
            source=path.read_text(encoding="utf-8")
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b",source),name)
        imports=re.findall(r"^import (\S+)\s*$",source,re.MULTILINE)
        deps=[s for s in imports if s!="Std" and not s.startswith(("Mathlib.","FormalConjectures"))]
        require(all(d in source_map for d in deps),"Missing import in "+name+": "+str(deps))
        targets=re.findall(r"^#print axioms (\S+)\s*$",source,re.MULTILINE)
        require(targets and len(set(targets))==len(targets),"Check targets: "+name)
        source_map[name]={"from":location,"source_sha256":digest(path),"generated":name in GENERATED,
                          "local_imports":deps,"inspections":targets}
        yield name,path,source_map[name]

def run(args,build):
    repo=args.nexus.resolve()
    source=args.extras.resolve()/MODEL["name"]
    require(digest(source)==MODEL["sha256"],"Wrong upstream lower-density source")
    check_root(repo)
    env=dict(os.environ,LEAN_NUM_THREADS="1")
    lean=capture(["lake","env","which","lean"],cwd=repo,env=env).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo,env=env).strip().splitlines()[-1]
    absolute=[str((repo/p).resolve()) for p in paths.split(os.pathsep) if p]
    env["LEAN_PATH"]=os.pathsep.join([str(build)]+absolute)
    version=capture([lean,"--version"],cwd=build,env=env).strip()
    check_lean_version(version)
    receipt={"lean":version,"source":MODEL,"environment_manifest":CFG["lake_manifest_sha256"],
             "permitted_axioms":sorted(ALLOWED),"contains_FC_API":not args.core_only,
             "modules":{},"std_modules_repeated":STD}
    log=[]
    for name,path,meta in plan(build,source.read_bytes(),not args.core_only):
        print("Checking "+name,flush=True)
        result=capture([lean,"-j","1","-o",name+".olean",path.name],cwd=build,env=env)
        require("error:" not in result and "warning:" not in result,result)
        if name=="Records":
            require("Exists.intro Z zRecord.property" in result and
                    "Exists.intro Exact.CounterexampleA xRecord.property" in result,
                    "Check the two printed witness names in Records")
        rows=audited_axioms(result,meta["inspections"])
        meta["inspections"]=list(rows)
        log.append(f"# {path.name}\n{result.strip()}\n")
        receipt["modules"][name]=meta
        print(f"PASS {name} / {len(rows)} axiom inspections",flush=True)
    if not args.core_only:
        # Recheck the *object* from APN, not merely its existential conclusion.
        spec=CFG["cases"]["APN741N"]
        src=repo/spec["path"]
        require(digest(src)==spec["sha256"],"Wrong SandorA source")
        apn=build/"APNSandor.lean"
        apn.write_bytes(src.read_bytes()+b"\nend Erdos741\n")
        print("Checking APNSandor",flush=True)
        raw=capture([lean,"-j","1","-o","APNSandor.olean",apn.name],cwd=build,env=env)
        require("error:" not in raw and not re.search(r"warning:.*sorry",raw),raw)
        receipt["APNSandor"]={"url":spec["url"],"input_sha256":spec["sha256"],
             "assembled_sha256":digest(apn),"file_warnings":raw.count("warning:")}
        name="Classification"
        end=build/(name+".lean")
        end.write_bytes((HERE/end.name).read_bytes())
        code=end.read_text(encoding="utf-8")
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b",code),name)
        expected=re.findall(r"^#print axioms (\S+)\s*$",code,re.MULTILINE)
        print("Checking "+name,flush=True)
        result=capture([lean,"-j","1","-o",name+".olean",end.name],cwd=build,env=env)
        require("error:" not in result and "warning:" not in result,result)
        rows=audited_axioms(result,expected)
        log.append(f"# {end.name}\n{result.strip()}\n")
        receipt["modules"][name]={"from":"replay/Classification.lean",
             "source_sha256":digest(end),"generated":False,
             "local_imports":["APNSandor","FCAPI","Discard"],"inspections":list(rows)}
        print(f"PASS {name} / {len(rows)} axiom inspections",flush=True)
    receipt["axiom_inspections"]=sum(len(m["inspections"]) for m in receipt["modules"].values())
    receipt["new_axiom_inspections"]=sum(len(m["inspections"]) for k,m in
                                             receipt["modules"].items() if k not in STD)
    print("Total",receipt["axiom_inspections"],"including repeated Std modules.",flush=True)
    if args.save_evidence:
        out=args.save_evidence.resolve()
        out.mkdir(exist_ok=True,parents=True)
        stem="extensions-core" if args.core_only else "extensions"
        (out/(stem+".json")).write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n",
                                        encoding="utf-8")
        (out/(stem+".txt")).write_text("\n".join(log),encoding="utf-8")

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--nexus",type=Path,required=True)
    cli.add_argument("--extras",type=Path,required=True)
    cli.add_argument("--core-only",action="store_true",help="Use Mathlib without the final FC wrapper")
    cli.add_argument("--save-evidence",type=Path)
    cli.add_argument("--build-directory",type=Path,help="Retain reviewer files in an empty directory")
    args=cli.parse_args()
    if args.build_directory:
        b=args.build_directory.resolve()
        b.mkdir(exist_ok=True,parents=True)
        require(not any(b.iterdir()),"Rebuilds require an empty temporary build directory")
        run(args,b)
    else:
        with TemporaryDirectory(prefix="tp01-extensions-") as d:
            run(args,Path(d))

if __name__=="__main__":
    main()
