#!/usr/bin/env python3
"""T32. Two disjoint project roots. A shared Lean 4.27.0 toolchain
and identical locked external packages do not identify project imports.
Compile each module only with the branch named by its evidence file.
The April proof is REPAIRED by a one-line local open, not a pristine replay.
Run negative26.py separately for the unmodified file and catalogue."""
from pathlib import Path
import os,re,json,subprocess,argparse,hashlib
from public_check import (HERE,CFG,check_root,pin,digest,capture,require,
                          audited_axioms,check_lean_version)
from acquire import git,get_repo,PDF,PDF_HASH,PDF_V1,PDF_V1_HASH
from edge_check import deps
from run_checks import AXIOM_RE
from shifts_check import BASES,files
URL="https://github.com/mo271/formal-conjectures"
REV="09c54540aa51cb40dff73660c94a82e2631386f8"
PATH="FormalConjectures/ErdosProblems/26.lean"
SRC="d73523e80012aab575b713103a3bf6030028bdf87c1918a8c33532b741ada77c"
REPAIRED="3163ec4c79a27706a444a636f92a0d6efae44c5d5611ea425080a6e65b3e847e"
MAN="5b99b5f4f807cbba67bbcd22e5e486c17d6a8d970ea218de08d05830ab350c26"
DEN="FormalConjecturesForMathlib/Data/Set/Density.lean"
PROJ=["FormalConjectures/Util","FormalConjecturesForMathlib","FormalConjecturesForMathlib.lean"]
LAYOUT={"apn":["Triple26","Apart26","APNDisjoint26"],
        "april":["April26","Triple26","Apart26","BlockPath26","ExactText26","TwoRoutes26","ThreeParts26"]}
def write(p,obj):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n',encoding="utf-8")
def setup(o):
    repo=o.nexus.resolve()
    root=o.fork.resolve()
    check_root(repo)
    if not root.exists() and o.fetch:get_repo(root,URL,REV)
    pin(root,REV)
    require(digest(root/PATH)==SRC,"April source pin")
    require(digest(root/'lake-manifest.json')==MAN,"April manifest")
    pkgs=repo/".lake/packages"
    main=pkgs/"formal_conjectures"
    require(digest(main/'lake-manifest.json')==MAN,"Different external manifest")
    require((main/'lean-toolchain').read_bytes()==(root/'lean-toolchain').read_bytes()
            ==b'leanprover/lean4:v4.27.0',"Toolchain changed")
    for row in json.loads((root/'lake-manifest.json').read_bytes())['packages']:
        name=row["name"]
        target=root/".lake/packages"/name
        pin(pkgs/name,row["rev"])
        if o.fetch and not target.exists():
            target.parent.mkdir(parents=True,exist_ok=True)
            target.symlink_to((pkgs/name).resolve(),target_is_directory=True)
        pin(target,row["rev"])
    def trees(folder):
        return {"commit":git(folder,"rev-parse","HEAD"),"density":digest(folder/DEN),
            "project_sources":{s:git(folder,"rev-parse","HEAD:"+s) for s in PROJ}}
    info={"april":trees(root),"apn_project":trees(main),"manifest_sha256":MAN,
      "toolchain":"v4.27.0","april_source":URL+"/blob/"+REV+"/"+PATH,"source_sha256":SRC,
      "source_git_blob":git(root,"hash-object",PATH),
      "apn_source":CFG["cases"]["APN26T"]["url"],
      "apn_sha256":CFG["cases"]["APN26T"]["sha256"]}
    require(info["april"]["project_sources"]!=info["apn_project"]["project_sources"],
            "Reassess project difference")
    if o.save_evidence:write(o.save_evidence/"26-pins.json",info)
    if o.build:
        subprocess.run(["lake","build","FormalConjectures.Util.ProblemImports"],
                       cwd=root,check=True)
    return info

def toolchain(repo,d,add):
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d)]+add+roots),LEAN_NUM_THREADS="1")
    version=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(version)
    return lean,env,version

def paths(o,side):
    add=[]
    done=set()
    if side=="apn":
        ex,sh=o.extensions.resolve(),o.shifts.resolve()
        deps(ex,o.extension_receipt,BASES)
        logs=json.loads(o.shifts_receipt.read_bytes())["modules"]
        for name,src,_,_ in files(o.nexus):
            path=sh/(name+".lean")
            require(digest(path)==logs[name]["source_sha256"]==digest(src)
                    and path.with_suffix('.olean').is_file(),"Wrong APN prerequisites: "+name)
        add=[str(sh),str(ex)]
        done={"ShiftedBlocks"}
    return add,done

def originals(d,lean,env,o):
    names=["Erdos26.erdos_26","Erdos26.erdos_26.variants.rusza"]
    file=d/'Placeholders26.lean'
    file.write_text('import April26\n'+'\n'.join('#print axioms '+s for s in names)+'\n',encoding='utf-8')
    raw=capture([lean,'-j','1',file.name],cwd=d,env=env)
    out={n:[s.strip() for s in a.split(',')] for n,a in AXIOM_RE.findall(raw)}
    require(list(out)==names and all('sorryAx' in v for v in out.values()),'Control did not fire')
    if o.save_evidence:
        write(o.save_evidence/'26-controls.json',{"file":file.read_text(),"sha256":digest(file),
            "expected_failures":out,"scope":"Two original unrelated placeholders. Not accepted as proofs."})
        (o.save_evidence/'26-controls.txt').write_text(raw,encoding='utf-8')

def cross(o,d):
    """Expected failure under the APN project, never used as an import."""
    d.mkdir(parents=True,exist_ok=True)
    lean,env,v=toolchain(o.nexus.resolve(),d,[])
    f=d/'April26.lean'
    f.write_bytes((o.fork/PATH).read_bytes())
    r=subprocess.run([lean,"-j","1",f.name],cwd=d,env=env,text=True,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
    lines=[s for s in r.stdout.splitlines() if re.match(r'^April26\.lean:\d+:\d+: error',s)]
    require(r.returncode!=0 and any('Set.interIio' in s for s in lines),"Cross-test unexpectedly changed")
    if o.save_evidence:
        write(o.save_evidence/'26-cross.json',{"lean":v,"exit":r.returncode,"source_sha256":digest(f),
        "against":CFG["commit"],"errors":lines,"scope":"Deliberate version mismatch. Not a failure of the native file."})
    print("Expected project mismatch",len(lines),flush=True)

def repair(file):
    require(digest(file)==SRC,"Original pinned source required")
    rows=file.read_bytes().splitlines(keepends=True)
    require(rows[148].startswith(b"lemma upperDensity_multiples_le_sum ("),"Changed anchor")
    rows.insert(148,b"open scoped Classical in\n")
    data=b"".join(rows)
    require(hashlib.sha256(data).hexdigest()==REPAIRED,"Unexpected local repair")
    return data

def run(o,side,d):
    root=o.nexus.resolve() if side=="apn" else o.fork.resolve()
    d.mkdir(parents=True,exist_ok=True)
    require(not any(d.iterdir()),"Select a new build directory")
    add,done=paths(o,side)
    lean,env,v=toolchain(root,d,add)
    store={"lean":v,"project":side,"revision":git(root,"rev-parse","HEAD"),"modules":{}}
    if side=="april":
        store["repair"]={"input_sha256":SRC,"output_sha256":REPAIRED,
            "edit":"Insert 'open scoped Classical in' and a line feed before original line 149, once.",
            "scope":"Repaired April file, same lemma statements, NOT a pristine April replay."}
    text=[]
    local=HERE/"literal"
    require({f.stem for f in local.glob("*.lean")}==
        (set(LAYOUT["april"]+LAYOUT["apn"])-{"April26"}),"Inventory changed")
    for name in LAYOUT[side]:
        f=d/(name+".lean")
        f.write_bytes(repair(root/PATH) if name=="April26" else (local/f.name).read_bytes())
        src=f.read_text(encoding="utf-8")
        if name=="April26":
            require(digest(f)==REPAIRED and len(re.findall(r"^\s*sorry\s*$",src,re.M))==2,name)
        else:
            require(not re.search(r"\b(?:axiom|admit|sorry|native_decide|unsafe)\b",src),name)
        imports=[s for s in re.findall(r"^import (\S+)\s*$",src,re.M)
              if not s.startswith(("Mathlib.","FormalConjectures."))]
        require(set(imports)<=done,"Check local imports in "+name)
        labels=re.findall(r"^#print axioms (\S+)\s*$",src,re.M)
        require((name=="April26")!=bool(labels) and src.count('#print axioms ')==len(labels),name)
        print(side,name,flush=True)
        r=capture([lean,"-j","1","-o",name+".olean",f.name],cwd=d,env=env)
        require("error:" not in r,r)
        n=len(re.findall(r"warning: declaration uses 'sorry'",r))
        require(n==(2 if name=="April26" else 0),"Unexpected placeholders in "+name)
        if name=="April26":originals(d,lean,env,o)
        else:
            for s in r.splitlines():
                if "warning:" in s:require("copyright header" in s,s)
        t=audited_axioms(r,labels)
        store["modules"][name]={"source_sha256":digest(f),"local_imports":imports,
          "warnings":r.count("warning:"),"original_placeholders":n,"targets":t}
        text.append("# "+name+"\n"+r.strip()+"\n")
        print("PASS",name,len(t),flush=True)
        done.add(name)
    store["inspections"]=sum(len(k["targets"]) for k in store["modules"].values())
    if o.save_evidence:
        write(o.save_evidence/("literal-"+side+".json"),store)
        (o.save_evidence/("literal-"+side+".txt")).write_text("\n".join(text),encoding="utf-8")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("nexus","fork","build-directory","extensions","shifts","save-evidence"):
        p.add_argument("--"+k,type=Path,required=k in ("nexus","fork"))
    for k in ("extension","shifts"):
        name="extensions" if k=="extension" else k
        p.add_argument("--"+k+"-receipt",type=Path,default=HERE.parent/("evidence/"+name+".json"))
    for k in ("fetch","build","cross","apn","april"):
        p.add_argument("--"+k,action="store_true")
    o=p.parse_args()
    setup(o)
    if o.cross or o.apn or o.april:
        require(o.build_directory is not None,"Choose a temporary build directory")
        d=o.build_directory.resolve()
        if o.cross:cross(o,d/"cross")
        if o.apn:run(o,"apn",d/"apn")
        if o.april:run(o,"april",d/"april")

