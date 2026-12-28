#!/usr/bin/env python3
"""Diagnostic, separate from T32's positive checks. Reproduce or recheck
the pinned source's Lake diagnostic and distinguish the registry record.
This is not an instruction to silence any failure in a proof build."""
from literal_check import setup,toolchain,write,digest,require,git,SRC,PATH,REV,URL,HERE,CFG
from public_check import capture
from run_checks import AXIOM_RE
from pathlib import Path
import argparse,json,re,subprocess,os
def lake_check(a):
    root=a.fork.resolve()
    cmd=["lake","build","FormalConjectures.ErdosProblems.«26»"]
    if a.read_log:
        text=a.read_log.read_text()
        code=None
    else:
        r=subprocess.run(cmd,cwd=root,env=dict(os.environ,LEAN_NUM_THREADS="1"),
            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        text=r.stdout
        code=r.returncode
        if code==0:
            print("UNMODIFIED SOURCE PASSED. Reassess previous diagnostic before publishing.")
            return False
    setup_file=root/".lake/build/ir/FormalConjectures/ErdosProblems/26.setup.json"
    opts=json.loads(setup_file.read_bytes())["options"]
    ids=[s for s in text.splitlines() if s.startswith("error: "+PATH+":")]
    error="error: "+PATH+":155:113: typeclass instance problem is stuck"
    require(ids==[error] and "error: Lean exited with code 1" in text and
        "error: build failed" in text and "DecidablePred" in text,"Reassess April diagnostic")
    start=text.index(error)
    lines=text[start:].splitlines()[:4]
    result={"command":cmd,"lean":capture(["lake","env","lean","--version"],cwd=root).strip(),
      "lake_options":opts,"april_source_sha256":SRC,"source":URL+"/blob/"+REV+"/"+PATH,
      "diagnostic":lines,"reported_lean_exit":1,"other_file_errors":len(ids)-1,
      "scope":"Native Lake diagnostic for the unmodified April file. Warnings omitted. "
           "Lack of replay in this environment is not disproof of the proposition."}
    if a.save_evidence:
        write(a.save_evidence/'26-native-diagnostic.json',result)
        # Retain all the warnings and the diagnostic. The one machine-specific line
        # spelling out absolute paths is replaced by a human-readable marker.
        log=re.sub(r"^trace: .> LEAN_PATH=.*$","[absolute build paths elided]",text,flags=re.M)
        (a.save_evidence/'26-native-diagnostic.txt').write_text(log)
    print("April file diagnostic confirmed at 155:113")
    return True
def registry_check(a):
    rec=json.loads((HERE.parent/"evidence/26-merge.json").read_bytes())
    raw=a.registry
    if not raw.exists() and a.fetch:
        from acquire import github_file
        url="https://raw.githubusercontent.com/google-deepmind/formal-conjectures/a6479459a39c5981dcf72ed112219a752ac2678e/"+PATH
        require(url==rec["raw_url"],"Registry URI mismatch")
        pin_sha='0e22681ed7b5eecd4e53c728dbda8599f10a82ca3fd1d1005df763fff3e5c1f7'
        github_file(raw,url,pin_sha,rec['file_blob'])
    require(git(a.fork,"hash-object",str(raw.resolve()))==rec["file_blob"]=="1f5c5db7fd84d54b2d60ee9873f4467b50995c78","April record blob")
    root=a.nexus.resolve()
    downstream=root/".lake/packages/formal_conjectures"/PATH
    uri=URL+"/blob/"+REV+"/"+PATH+"#L625"
    target="Erdos26.erdos_26.variants.tenenbaum"
    for f in [raw,downstream]:
        t=f.read_text().splitlines()
        require(uri in t[114] and "answer(False)" in t[115] and
            "IsWeaklyBehrend" in t[116] and "sorry"==t[117].strip(),"Unexpected registry change")
    # Only run the APN dependency version. The April merge record is inspected as text.
    d=a.build_directory.resolve()
    d.mkdir(exist_ok=True,parents=True)
    require(not any(d.iterdir()),"Select an empty working directory for registry diagnostic.")
    lean,env,v=toolchain(root,d,[])
    f=d/"Record26.lean"
    f.write_bytes(downstream.read_bytes())
    data=capture([lean,"-j1","-o","Record26.olean",f.name],cwd=d,env=env)
    probe=d/"RecordQuery.lean"
    probe.write_text("import Record26\n#print axioms "+target+"\n")
    out=capture([lean,"-j1",probe.name],cwd=d,env=env)
    res={k:[x.strip() for x in s.split(",")] for k,s in AXIOM_RE.findall(out)}
    require(list(res)==[target] and "sorryAx" in res[target],"Expected registry placeholder changed")
    if a.save_evidence:
        write(a.save_evidence/"26-registry.json",{"merge_blob":rec["file_blob"],
            "merge_sha256":digest(raw),"merge_reading":"source inspection only",
            "registered_proof":uri,"apn_fc_commit":CFG["dependencies"]["formal_conjectures"],
            "lean":v,"apn_fc_source_sha256":digest(f),"query":probe.read_text(),
            "expected_placeholder":res,"scope":"APN project registry file. Not the external proof."})
        (a.save_evidence/"26-registry.txt").write_text(data+"\n"+out)
    print("Registry produced expected sorryAx. Not a proof receipt.")
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("nexus","fork","registry","build-directory","read-log","save-evidence"):
        p.add_argument("--"+name,type=Path,required=name in ("nexus","fork"))
    for name in ("fetch","build","lake"):
        p.add_argument("--"+name,action="store_true")
    a=p.parse_args()
    setup(a)
    if a.registry:
        require(a.build_directory is not None,"Select a scratch directory.")
        registry_check(a)
    if a.lake or a.read_log:require(lake_check(a),"Update saved diagnostics before relying on this run.")

