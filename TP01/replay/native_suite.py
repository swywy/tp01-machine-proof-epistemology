#!/usr/bin/env python3
"""Recreate the two Lean 4.33.1 projects and check all #741 experiments.

This orchestrator invokes the individual scripts in order. --fetch downloads only
the pinned repositories and metadata. See REPRODUCE.md. For a network-free run,
use verified local projects, packages, catalogue files and --extras.
"""
from pathlib import Path
import argparse,shlex,sys,subprocess
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--workspace',type=Path,required=True,help='Independent working tree (Linux, symlinks)')
    p.add_argument('--extras',type=Path,required=True,help='Extras from acquire.py')
    p.add_argument('--catalog',type=Path,help='Defaults to WORKSPACE/catalogue')
    p.add_argument('--save-evidence',type=Path,required=True,help='New output folder, separate from original evidence')
    p.add_argument('--fetch',action='store_true',help='Download pinned originals and support files. Does not install Lean.')
    p.add_argument('--built',action='store_true',help='Already built both pinned project libraries, skip just these Lake targets')
    p.add_argument('--dry-run',action='store_true',help='Print commands only')
    opt=p.parse_args()
    w=opt.workspace.resolve()
    e=opt.save_evidence.resolve()
    extra=opt.extras.resolve()
    catalog=opt.catalog.resolve() if opt.catalog else w/'catalogue'
    for d in (w,e,catalog,extra):
        if d==ROOT or ROOT in d.parents or d in ROOT.parents:p.error('Use private working directories outside this package')
    if e in (w,extra,catalog) or any(e in d.parents for d in (w,extra,catalog)):p.error('Separate the result path')
    if not opt.dry_run:
        if e.exists() and any(e.iterdir()):p.error('Choose a new folder for receipts')
        if not extra.is_dir():p.error('Acquire extras first')
        e.mkdir(parents=True,exist_ok=True)
    common=['--workspace',w,'--extras',extra,'--catalog',catalog,'--save-evidence',e]
    def step(file,flags):
        cmd=list(map(str,[sys.executable,'-B',HERE/(file+'.py'),*common,*flags]))
        print(shlex.join(cmd),flush=True)
        if not opt.dry_run:subprocess.run(cmd,cwd=HERE,check=True)
    flags=['--fetch'] if opt.fetch else []
    if not opt.built:flags.append('--build')
    step('native741',flags+['--native','--align','--analysis','--compare'])
    step('trace741',['--kernel','--trace','--compare','--audit'])
    step('intervene741',['--matrix','--objects','--upper','--switch','--compare','--audit'])
    step('paired741',['--build','--pair'])
    step('order741',['--run'])
    if not opt.dry_run:print('Complete. Compare your independent run with the distributed records.',flush=True)

if __name__=='__main__':main()
