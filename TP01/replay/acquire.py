#!/usr/bin/env python3
"""Optional acquisition of public, pinned sources. Does not compile or install.

Only writes new files in a fresh directory. With --verify-only, checks a completed
layout without network access. No private credentials or repository writes needed.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, base64, json, os, re, subprocess, hashlib
from urllib.request import urlopen,Request
from urllib.error import URLError
from urllib.parse import quote
from public_check import CFG, check_root
from run_checks import require, digest
from lineage import MAN

PDF = "https://arxiv.org/pdf/2605.22763v2"
PDF_HASH = "d71b78f1ea764ea0489b7fdec3c53d394cf99cd2ac2a22c1d61e744618e9573d"
PDF_V1 = "https://arxiv.org/pdf/2605.22763v1"
PDF_V1_HASH = "1fe6b92bb5eb0b454cd26149d7756c41cd9c48208b85c1fa447770f583e84566"
GH = re.compile(r"https://github.com/[a-zA-Z0-9._-]+/[a-zA-Z0-9._-]+")
SHA = re.compile("[0-9a-f]{40}")

def git(folder, *args):
    p = subprocess.run(["git","-c","credential.helper=","-c","core.autocrlf=false",*args],
        cwd=folder,env=dict(os.environ,GIT_TERMINAL_PROMPT="0"),
        text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=360)
    if p.returncode:
        raise RuntimeError(p.stderr[:640])
    return p.stdout.strip()

def get_repo(folder, url, revision, tag=None, depth=1):
    require(GH.fullmatch(url) and SHA.fullmatch(revision),"Expected public repository and commit")
    folder.mkdir(exist_ok=False,parents=True)
    git(folder,"init","-q")
    git(folder,"remote","add","origin",url)
    ref=revision if not tag else "refs/tags/"+tag+":refs/tags/"+tag
    git(folder,"fetch","--quiet",f"--depth={depth}","--no-tags","origin",ref)
    git(folder,"checkout","--quiet","--detach",revision)
    require(git(folder,"rev-parse","HEAD")==revision,"Unexpected checkout")
    print("git",folder.name,revision,flush=True)

def get_checkout(folder):
    get_repo(folder,CFG["repo"],CFG["commit"],depth=6)
    manifest=folder/"lake-manifest.json"
    require(digest(manifest)==CFG["lake_manifest_sha256"],"Lake manifest mismatch")
    packages=json.loads(manifest.read_bytes())["packages"]
    require({s["name"]:s["rev"] for s in packages}==CFG["dependencies"],"Pin table mismatch")
    for item in packages:
        name=item["name"]
        require(re.fullmatch(r"[a-zA-Z0-9_-]+",name),"Unexpected directory name")
        tag="v0.0.85" if name=="proofwidgets" else None
        get_repo(folder/".lake"/"packages"/name,item["url"],item["rev"],tag)
    check_root(folder)

def raw(url):
    request=Request(url,headers={"User-Agent":"TP01-reproduction/1.0"})
    with urlopen(request,timeout=80) as response:
        data=response.read(32*1024*1024+1)
        require(len(data)<=32*1024*1024,"Unexpected download size")
        return data

def check_and_write(path,data,expected):
    require(hashlib.sha256(data).hexdigest()==expected,"Byte mismatch for "+path.name)
    with path.open("xb") as f: f.write(data)
    print("file",path.name,expected[:12],flush=True)

def github_file(path,url,expected,known_blob=None):
    m=re.fullmatch(r"https://raw.githubusercontent.com/([\w.-]+/[\w.-]+)/([0-9a-f]{40})/([\w./-]+)",url)
    require(m and ".." not in m[3].split("/"),"Expected immutable public GitHub URL")
    repo,rev,rel=m.groups()
    if known_blob is not None:require(SHA.fullmatch(known_blob),"Invalid Git blob")
    api=f"https://api.github.com/repos/{repo}/contents/{quote(rel)}?ref={rev}"
    try:
        data=raw(url)
    except (URLError,TimeoutError):
        try:
            if known_blob is None:
                reply=json.loads(raw(api))
                if reply.get("encoding")=="none":
                    # The contents API omits base64 bodies for large files.
                    known_blob=reply.get("sha","")
                    require(SHA.fullmatch(known_blob),"Missing Git blob")
            if known_blob is not None:
                reply=json.loads(raw(f"https://api.github.com/repos/{repo}/git/blobs/{known_blob}"))
                require(reply.get("sha")==known_blob,"Unexpected blob identity")
            require(reply.get("encoding")=="base64","Unexpected GitHub encoding")
            data=base64.b64decode(reply["content"])
        except (URLError,TimeoutError):
            # A shallow clone of the same exact public revision is an alternative
            # when neither of the individual file endpoints can be used.
            with TemporaryDirectory(prefix="tp01-source-") as tmp:
                dst=Path(tmp)/"repo"
                get_repo(dst,"https://github.com/"+repo,rev)
                resolved=(dst/rel).resolve()
                require(dst in resolved.parents,"Unexpected source path")
                data=resolved.read_bytes()
    check_and_write(path,data,expected)

def extras():
    out={s["path"]:(s["url"],s["sha256"]) for s in CFG["cases"].values()
         if s["location"]=="extras"}
    for s in MAN.values():
        value=(s["url"],s["sha256"])
        require(out.setdefault(s["name"],value)==value,"Inconsistent extra entry")
    return out

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--into",type=Path,required=True,help="New private working folder")
    cli.add_argument("--extras-only",action="store_true",help="Do not fetch APN and its packages")
    cli.add_argument("--with-pdf",action="store_true",help="Also fetch the specified arXiv v1 and v2 PDFs")
    cli.add_argument("--verify-only",action="store_true",help="Local check only, no downloads")
    opt=cli.parse_args()
    base=opt.into.resolve()
    extra=base/"extras"
    if not opt.verify_only:
        require(not base.exists() or (base.is_dir() and not any(base.iterdir())),
                "Use an empty new working directory")
        extra.mkdir(parents=True)
    for name,(url,sha) in extras().items():
        require(Path(name).name==name,"Bad file name")
        if not opt.verify_only:github_file(extra/name,url,sha)
        require(digest(extra/name)==sha,"Wrong bytes: "+name)
    if opt.with_pdf:
        for name,url,sha in [("v1",PDF_V1,PDF_V1_HASH),("v2",PDF,PDF_HASH)]:
            pdf=base/f"tsoukalas-{name}.pdf"
            if not opt.verify_only:check_and_write(pdf,raw(url),sha)
            require(digest(pdf)==sha,"Unexpected PDF "+name)
    if not opt.extras_only:
        if not opt.verify_only:get_checkout(base/"nexus")
        check_root(base/"nexus")
    print("Pinned source verification completed.",flush=True)

if __name__=="__main__":main()
