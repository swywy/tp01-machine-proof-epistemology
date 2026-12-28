#!/usr/bin/env python3
"""Rebuild the 4.27.0 study from a separate working directory. No version switches.

See REPRODUCE.md. Only --fetch activates the two acquisition scripts. As with any
third-party Lake build, review pinned source before executing it. On interruption,
use --resume and rerun in the same configuration. Failed build products are kept.
"""
from __future__ import annotations
from pathlib import Path
import argparse,json,os,subprocess,sys,shlex,datetime
BASE=Path(__file__).resolve().parent
ROOT=BASE.parent

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--input',type=Path,required=True,help='New folder with --fetch, or output of acquire.py --with-pdf')
    p.add_argument('--out',type=Path,required=True,help='Separate fresh working directory')
    p.add_argument('--fetch',action='store_true',help='Acquire missing source trees, fixed PDFs and April registry')
    p.add_argument('--resume',action='store_true',help='Skip completed stages with the same inferred command path')
    p.add_argument('--dry-run',action='store_true',help='Print planned commands only, no writes')
    p.add_argument('--sources-only',action='store_true',help='No Lean invocation. Check APN sources and PDF anchors')
    for k in ('nexus','history','fork','registry'):
        p.add_argument('--'+k,type=Path,help='Existing local pinned '+k+' override')
    x=p.parse_args()
    inp=x.input.resolve()
    out=x.out.resolve()
    if any(loc==ROOT or ROOT in loc.parents for loc in (out,inp)):
        p.error('Use input and output trees outside the distributed evidence package')
    if inp==out or inp in out.parents or out in inp.parents:
        p.error('The two working trees must be separate')
    repo=x.nexus.resolve() if x.nexus else inp/'nexus'
    history=x.history.resolve() if x.history else inp/'nexus'
    fork=x.fork.resolve() if x.fork else inp/'fork26'
    registry=x.registry.resolve() if x.registry else inp/'registry26.lean'
    ext=inp/'extras'
    v1,v2=[inp/('tsoukalas-'+v+'.pdf') for v in ('v1','v2')]
    ev=out/'receipts'
    log=out/'stages'
    exe=[sys.executable,'-B']
    if not x.dry_run:
        if not x.resume and out.exists() and any(out.iterdir()):p.error('Nonempty output folder. Use a new directory or --resume.')
        ev.mkdir(exist_ok=True,parents=True)
        log.mkdir(exist_ok=True)
    def do(label,cmd,cwd=BASE,build=None):
        cmd=list(map(str,cmd))
        desc=dict(cmd=cmd,cwd=str(cwd))
        print(label,shlex.join(cmd),flush=True)
        if x.dry_run:return
        record=log/(label+'.json')
        if record.exists():
            if not x.resume or json.loads(record.read_bytes())['plan']!=desc:
                raise RuntimeError('Conflicting completed stage: '+label)
            print('  reuse earlier stage in this working tree',flush=True)
            return
        if build and build.exists():
            # Any completed stage was handled above. Never erase interrupted products.
            new=build.with_name(build.name+'-partial-'+datetime.datetime.now().strftime('%Y%m%dT%H%M%S%f'))
            build.rename(new)
        subprocess.run(cmd,cwd=cwd,check=True)
        record.write_text(json.dumps(dict(plan=desc,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()),
                                ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    def script(label,file,*args,build=None):
        extra=['--build-directory',build] if build else []
        do(label,[*exe,BASE/(file+'.py'),*args,*extra],build=build)
    n=['--nexus',repo]
    extra=['--extras',ext]
    pdf=['--v1',v1,'--v2',v2]
    save=['--save-evidence',ev]
    if x.fetch and (x.dry_run or not inp.exists() or not any(inp.iterdir())):
        script('01-fetch','acquire','--into',inp,'--with-pdf')
    script('02-pins','acquire','--into',inp,'--with-pdf','--verify-only')
    script('03-byte','public_check',*n,*extra,'--sources-only')
    script('04-pdf','corpus',*n,*pdf,'--history',history,*save)
    script('05-choice','choice',*n,*pdf,*save)
    script('06-article','article26',v1,v2,'--save',ev/'26-article.json')
    script('07-lineage','lineage',*extra,*save)
    script('08-reading','publication',*n,'--pdf',v2,*save)
    if x.sources_only:return
    do('09-stdlib',[*exe,ROOT/'verification/run_checks.py',*save])
    do('10-imports',['lake','build','FormalConjectures.Util.ProblemImports'],cwd=repo)
    script('11-public','public_check',*n,*extra,'--save-evidence',ev/'public')
    obj=out/'objects'
    def deps(keys,plural=False):
        d=[]
        for k in keys.split():
            flag='extension' if k=='extensions' and not plural else k
            d+=['--'+k,out/k,'--'+flag+'-receipt',ev/(k+'.json')]
        return d
    def project(label,name,keys='',args=(),plural=False):
        script(label,name+'_check',*n,*args,*deps(keys,plural),*save,build=out/('extensions' if name=='extension' else name))
    project('12-extension','extension',args=extra)
    script('13-objects','objects741',*n,*extra,*deps('extensions'),*save,build=obj)
    script('14-align','align427',*n,*extra,'--objects',obj,'--receipt',ev/'741-objects.json',*save)
    project('15-edge','edge','extensions',extra)
    project('16-finite','finite','extensions edge',extra)
    project('17-specific','specific','extensions edge')
    project('18-printed','printed','extensions edge specific',pdf)
    project('19-sphere','sphere','extensions edge specific printed',pdf)
    project('20-shifts','shifts','extensions')
    script('21-diagnostic','negative26',*n,'--fork',fork,'--registry',registry,
           *(['--fetch'] if x.fetch else []),'--build','--lake',*save,build=out/'diagnostic')
    project('22-literal','literal','extensions shifts',['--fork',fork,'--april','--apn','--cross'])
    project('23-review','review','extensions',plural=True)
    project('24-consult','consult')
    project('25-disclosure','disclosure')
    project('26-disclosure741','disclosure741','extensions',plural=True)
    project('27-joint741','joint741','extensions',plural=True)
    project('28-joint','joint')
    project('29-naming','naming','extensions joint741',plural=True)
    if not x.dry_run:print('Completed. Compare the newly written receipts with the distributed receipts.',flush=True)
if __name__=='__main__':main()
