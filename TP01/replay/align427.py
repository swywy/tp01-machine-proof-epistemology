#!/usr/bin/env python3
"""Transport just the OMA witness declarations into the 4.27 Pauzner port.
The official 4.33.1 projects are separate tasks (native741.py)."""
from pathlib import Path
from tempfile import TemporaryDirectory
from public_check import check_root,capture,digest,require,audited_axioms,check_lean_version,HERE,CFG
from native741 import alignment,write
from lineage import compare
import argparse,json,os

def run(o):
    repo=o.nexus.resolve()
    check_root(repo)
    d=o.objects.resolve()
    compare(o.extras)
    receipt=json.loads(o.receipt.read_bytes())
    require(receipt["modules"]["Original"]["source_sha256"]==digest(d/"Original.lean"),
            "Check the 4.27 original object")
    require((d/"Original.olean").is_file(),"Build objects741.py first")
    lean=capture(["lake","env","which","lean"],cwd=repo).strip().splitlines()[-1]
    paths=capture(["lake","env","printenv","LEAN_PATH"],cwd=repo).strip().splitlines()[-1]
    roots=[str((repo/i).resolve()) for i in paths.split(os.pathsep) if i]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d)]+roots),LEAN_NUM_THREADS="1")
    v=capture([lean,"--version"],cwd=d,env=env).strip()
    check_lean_version(v)
    code,info=alignment("origin",o.extras)
    with TemporaryDirectory(prefix="tp01-align-") as t:
        f=Path(t)/"Alignment.lean"
        f.write_text("import Original\nset_option linter.style.copyright false\n"
            "set_option linter.style.ams_attribute false\nset_option linter.style.category_attribute false\n"
            +code,encoding="utf-8")
        raw=capture([lean,"-j","1",f.name],cwd=Path(t),env=env)
        require("error:" not in raw and "warning:" not in raw,raw)
        result=audited_axioms(raw,["TP01.Compared.equal_objects"])
        stamp={"lean":v,"manifest":CFG["lake_manifest_sha256"],
               "imported_file_sha256":digest(d/"Original.lean"),
               "source_sha256":digest(f),"comparison":info,"targets":result}
    write(o.save_evidence/"741-alignment427.json",stamp)
    (o.save_evidence/"741-alignment427.txt").write_text(raw,encoding="utf-8")
    print(raw.strip())
if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for f in ("nexus","extras","objects","save-evidence"):
        cli.add_argument("--"+f,type=Path,required=True)
    cli.add_argument("--receipt",type=Path,default=HERE.parent/"evidence/741-objects.json")
    run(cli.parse_args())
