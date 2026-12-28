#!/usr/bin/env python3
"""Compare a second local run with the archived TP01 receipts, byte for byte.

No toolchain or network required. The two directories must be result directories,
*not* projects. This is a file comparison only. To compile, see REPRODUCE.md.
"""
from pathlib import Path
import gzip,json,argparse,re
from run_checks import require,digest
ROOT=Path(__file__).resolve().parents[1]
E=ROOT/'evidence'
P427='741-alignment427 741-objects consult disclosure disclosure741 edge extensions finite joint joint741 literal-apn literal-april printed review shifts specific sphere 26-controls 26-native-diagnostic 26-registry naming'.split()
S427='26-article.json 26-cross.json 26-pins.json 741-lineage.json choices-12.json corpus.json lean-axioms.txt lean-checks.json publication.json python-checks.json'.split()
def expected(version):
    if version=='4.27.0':
        public=sorted(p.relative_to(E).as_posix() for p in (E/'public').iterdir() if p.suffix in ('.json','.txt'))
        require(len(public)==32,'Expected the 16 pairs in public/')
        files=set(public+S427+[k+'.'+t for k in P427 for t in ['txt','json']])
        require(len(files)==84,'Coverage error')
        return E,files
    require(version=='4.33.1','Version')
    folder=E/'native741'
    files={p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}
    require(len(files)==74,'Coverage error')
    return folder,files

def only_clock(a,b):
    # Never mask warnings, exit code, source, arguments, progress counts or order.
    if a.name!='26-native-diagnostic.txt':return False
    first,sep,rest=a.read_bytes().partition(b'\n')
    again,sep2,new=b.read_bytes().partition(b'\n')
    pattern=r'✖ \[7980/7980\] Building FormalConjectures\.ErdosProblems\.«26» \([0-9]+(?:\.[0-9]+)?(?:ms|s)\)'
    return (sep==sep2==b'\n' and rest==new and first!=again and
            all(re.fullmatch(pattern,x.decode()) for x in [first,again]))

def difference(a,b):
    if only_clock(a,b):return 'elapsed-time-only'
    if a.name.endswith('.gz'):
        if gzip.decompress(a.read_bytes())==gzip.decompress(b.read_bytes()):return 'gzip-container-only'
    elif a.suffix=='.json':
        if json.loads(a.read_bytes())==json.loads(b.read_bytes()):return 'json-serialization-only'
    return 'different-content'

def compare(version,actual):
    base,want=expected(version)
    require(actual.is_dir() and actual.resolve()!=base.resolve(),'Choose a separate result folder')
    found={p.relative_to(actual).as_posix() for p in actual.rglob('*') if p.is_file()}
    require(not found-want,'Unexpected files: '+str(sorted(found-want)))
    pending=sorted(want-found)
    records=[]
    for name in sorted(found):
        a,b=base/name,actual/name
        require(not a.samefile(b),'Provide separate receipts: '+name)
        q,r=digest(a),digest(b)
        row=dict(file=name,reference_sha256=q)
        if q!=r:row.update(repeat_sha256=r,comparison=difference(a,b))
        records.append(row)
    return dict(version=version,expected=len(want),observed=len(found),missing=pending,
        byte_identical=sum('comparison' not in r for r in records),files=records)
def check_record(row,receipt_folder=None,strict=False):
    base,want=expected(row['version'])
    f=row['files']
    require(row['missing']==[] and len(f)==row['expected']==row['observed']==len(want),'Incomplete run')
    require([r['file'] for r in f]==sorted(want),'File list')
    for d in f:
        require(d['reference_sha256']==digest(base/d['file']),'Archived input changed: '+d['file'])
    require(row['byte_identical']==sum('comparison' not in d for d in f),'Mismatches')
    for d in f:
        if 'comparison' not in d:continue
        require(not strict and d['comparison']=='elapsed-time-only' and d['file']=='26-native-diagnostic.txt',
           'Nonidentical content. Read the two versions before accepting them.')
        copy=(receipt_folder or E/'rerun')/d['file']
        require(digest(copy)==d['repeat_sha256'] and only_clock(base/d['file'],copy),'Check elapsed-time record')
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--v427',type=Path,help='suite.py --out directory, subfolder receipts/')
    p.add_argument('--v433',type=Path,help='native_suite.py --save-evidence folder')
    p.add_argument('--strict-bytes',action='store_true',help='Fail even if only the elapsed time of the Lake failure differs')
    p.add_argument('--partial',action='store_true',help='Report pending files, never save a record')
    p.add_argument('--save',type=Path,help='Save a result (both complete versions required)')
    p.add_argument('--audit',type=Path,help='Check the saved report against distributed files, no compilation')
    x=p.parse_args()
    if x.audit:
        require(not (x.v427 or x.v433 or x.save or x.partial),'Use --audit alone')
        a=json.loads(x.audit.read_bytes())
        require([r['version'] for r in a]==['4.27.0','4.33.1'],'Versions')
        for r in a:check_record(r,x.audit.parent/'rerun',strict=x.strict_bytes)
        print('Saved comparison is consistent with all',sum(r['observed'] for r in a),'source records. No Lean invoked.')
        return
    require(x.v427 or x.v433,'Pass at least one version folder')
    runs=[]
    for version,folder in [('4.27.0',x.v427),('4.33.1',x.v433)]:
        if not folder:continue
        result=compare(version,folder)
        runs.append(result)
        print(version,'expected',result['expected'],'files. Read',result['observed'],'byte-identical',result['byte_identical'])
        if result['missing']:print('Pending:',len(result['missing']))
        for r in result['files']:
            if 'comparison' in r:print('Review:',r['file'],r['comparison'])
        if not x.partial:check_record(result,folder,x.strict_bytes)
    if x.save:
        require(not x.partial and len(runs)==2,'Only save a complete comparison')
        if runs[0]['byte_identical']!=runs[0]['expected']:
            name='26-native-diagnostic.txt'
            dup=x.save.parent/'rerun'
            dup.mkdir(exist_ok=True)
            with (dup/name).open('xb') as h:h.write((x.v427/name).read_bytes())
        with x.save.open('x',encoding='utf-8') as f:f.write(json.dumps(runs,indent=2)+'\n')
if __name__=='__main__':main()
