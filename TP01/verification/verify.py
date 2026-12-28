#!/usr/bin/env python3
"""Offline consistency checks for an extracted TP01 research package.

The basic checks require Python 3.12, standard library only. See REPRODUCE.md
for optional model, document and browser checks and for genuine Lean builds.
No downloads, no Lean execution, no baseline writes by this program.
"""
from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
from urllib.parse import urlsplit,unquote
from html import unescape
import argparse,gzip,hashlib,json,re,subprocess,sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
EV=ROOT/'evidence'
AS=ROOT/'assets'
def need(test,detail):
    if not test:raise RuntimeError(str(detail))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return p.read_text(encoding='utf-8')
def get(p):return json.loads(p.read_bytes())
def rows(p):return [json.loads(x) for x in read(p).splitlines()]
def run(file,*params):
    cmd=[sys.executable,'-B',str(ROOT/file),*map(str,params)]
    subprocess.run(cmd,cwd=ROOT,check=True)
def check_manifest():
    seen=set()
    for line in read(ROOT/'MANIFEST.sha256').splitlines():
        m=re.fullmatch(r'([a-f0-9]{64})  (.+)',line)
        need(m,line)
        p=ROOT/m[2]
        need(p.resolve().is_relative_to(ROOT) and not p.is_symlink() and p.is_file(),m[2])
        need(p not in seen and digest(p)==m[1],'Signature mismatch '+m[2])
        seen.add(p)
    required=[ROOT/x for x in ['README.md','REPRODUCE.md','report/TP01.pdf','NOTICE.txt',
             'report/TP01.html','assets/TP01-reader.html','evidence/reproduction.json',
             'assets/sources.jsonl','verification/verify.py','verification/catalog.py','replay/suite.py']]
    need(all(p in seen for p in required),'Missing inventory item')
    fresh=[str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p not in seen
           and '__pycache__' not in p.parts and p!=ROOT/'MANIFEST.sha256']
    if fresh:print('Additional unlisted files present:',fresh[:10])
    print('Files checked:',len(seen),flush=True)

def sections(p):
    v=re.split(r'^# ([\w]+)(?:\.lean)?\s*$',read(p),flags=re.M)
    need(not v[0].strip() and len(v)%2==1,p)
    m={k:t.strip() for k,t in zip(v[1::2],v[2::2])}
    need(2*len(m)+1==len(v),p)
    return m
def history():
    full=get(EV/'extensions.json')['modules']
    core=get(EV/'extensions-core.json')['modules']
    a=sections(EV/'extensions.txt')
    b=sections(EV/'extensions-core.txt')
    h=sections(EV/'history/13-early-logs.txt')
    need(len(full)==159 and len(core)==len(b)==84 and len(h)==13,'Historical coverage')
    need(set(full)==set(a) and set(core)==set(b) and all(core[x]==full[x] and b[x]==a[x] for x in core),
         'Early module evidence absent from full integration')
    need(set(h)=={x for x,r in full.items() if r['from'].startswith('replay/readings/')},'13 file set')
    need(all(a[x]==h[x] for x in h) and sum(v.count('axioms') for v in h.values())==59,'Historical lines')
    need('variable (available12 :' in read(EV/'history/conditional.lean.txt'),'Trial input')
    need('automatically included section variable(s) unused' in read(EV/'history/conditional-warning.txt'),'Trial output')
    target='TP01.Replay.conventions12'
    need(target in get(EV/'public/APN12BUniformOnly.json')['target_axioms'],'Actual integration')
    logs={'427':[7994],'433':[8998],'433-projects':[8992,8987,8977],
          'recheck427':[7989,7979],'recheck427plus':[],'recheck433':[]}
    for key,expected in logs.items():
        s=gzip.decompress((EV/'builds'/(key+'.log.gz')).read_bytes()).decode('utf-8')
        matches=[int(v) for v in re.findall(r'Build completed successfully \((\d+) jobs\)\.',s)]
        need(matches==expected and '/workspace/' not in s and s.strip(),key)
    print('Early outputs recovered in the full receipts. 84-module subset and 13 original logs checked.',flush=True)

def catalog_checks():
    import catalog,reindex
    notes=rows(AS/'notes.jsonl')
    proofs=rows(AS/'proofs.jsonl')
    claims=rows(AS/'claims.jsonl')
    sources=rows(AS/'sources.jsonl')
    need(catalog.axiom_index()==proofs,'Axiom records changed')
    summary=Counter((r['lean'],r['role']) for r in proofs)
    need(summary=={('4.27.0','target'):2432,('4.33.1','target'):373,
           ('4.27.0','placeholder-control'):3,('4.33.1','placeholder-control'):2},summary)
    need(len(claims)==36 and len({r['id'] for r in claims})==36 and len(notes)==61,'Study index totals')
    need(len(sources)==95 and sum('checked_copy' in r for r in sources)==68,'Bibliography totals')
    need(len({r['id'] for r in notes})==len(notes),'Note ID collision')
    note_names={z['id'] for z in notes}
    src_names={z['id'] for z in sources}
    names={(r['log'],r['declaration'],r['role']) for r in proofs}
    for r in notes:
        need(digest(ROOT/r['path'])==r['sha256'],r['id'])
    for c in claims:
        need(set(c['notes'])<=note_names and set(c['sources'])<=src_names and c['limit'],c['id'])
        need(all((q['log'],q['declaration'],q.get('role','target')) in names for q in c['queries']),c['id'])
        need(all((ROOT/f).is_file() for f in c['evidence']),c['id'])
    for side in ('origin','port'):
        ev=EV/'native741'
        main=get(ev/(side+'.json'))
        chk=get(ev/'trace'/(side+'-checker.json'))
        need(main['file_sha256']==chk['tested_input'] and chk['exit_code']==0 and
             chk['command']==['leanchecker','--verbose',main['file'][:-5]],side+' kernel log')
        paired=get(ev/'paired'/(side+'.json'))
        need(main['file_sha256']==paired['root_module_sha256'] and len(paired['inspected_targets'])==61,side+' pair')
        for ident in ('TP01.Interfaces.X_selfsum','TP01.Interfaces.X_forces_zero','TP01.Interfaces.X_partition',
            'TP01.Pair741.named_separation','TP01.Original.exact_lower','TP01.Original.exact_upper'):
            need(ident in paired['inspected_targets'],(side,ident))
    need(get(EV/'naming.json')['joint741_receipt_sha256']==digest(EV/'joint741.json'),'joint input')
    need(get(EV/'reader-tested.json')['sha256']==digest(AS/'TP01-reader.html'),'Reader report')
    need(get(EV/'lab-tested.json')['sha256']==digest(AS/'TP01-lab.html'),'Lab report')
    need(get(EV/'report-layout.json')['pages']==32,'Page count')
    for index in ('TP01.html','../assets/TP01-reader.html'):
        p=ROOT/'report'/index
        for h in re.findall(r'href="([^"]+)"',read(p)):
            h=unescape(h)
            if h.startswith(('#','https://','http://')):continue
            path=(p.parent/unquote(urlsplit(h).path)).resolve()
            need(path.is_relative_to(ROOT) and path.is_file(),index+' '+h)
    reindex.run(False,False)
    print('Note, claim and query indexes consistent. Target queries 2,805. Controls 5.',flush=True)
def docs():
    import fitz
    run('verification/reindex.py','--pandoc')
    run('verification/catalog.py')
    run('report/render.py')
    run('report/reader.py')
    layout=get(EV/'report-layout.json')
    with fitz.open(ROOT/'report/TP01.pdf') as d:
        need(len(d)==len(d.get_toc())==32,'Bookmarks')
        need([x[2] for x in d.get_toc()]==list(range(1,33)),'Bookmark order')
        links=[]
        for i,page in enumerate(d):
            need(len(page.get_text())>55 and '\ufffd' not in page.get_text(),i)
            need(all(g[1]!=0 for run_info in page.get_texttrace() for g in run_info['chars']),('Missing glyph',i))
            links.extend([[i+1,l['kind'],l.get('uri',l.get('page'))] for l in page.get_links()])
        need(links==layout['links'],'Link list')
        need(all(m['gap']>=9 and not m['over'] and m['bottom']>=24 for m in layout['measurements']),'Page geometry')
        need(all(overflow<=1 for _,overflow in layout['screens']),'Mobile report')
        print('Report pages, bookmarks, glyphs and',len(links),'link rectangles checked.',flush=True)
def models():
    run('verification/run_checks.py','--python-only')
    import sphere_example
    need(sphere_example.check()==get(EV/'sphere-example.json'),'Example')
    run('verification/naming_examples.py')
def browser():
    with TemporaryDirectory(prefix='tp01-review-') as temp:
        for k in ['reader','lab']:
            path=Path(temp)/(k+'.json')
            run('verification/'+k+'_test.py','--save',path)
            old,new=get(EV/(k+'-tested.json')),get(path)
            prev=old.pop('browser')
            actual=new.pop('browser')
            need(new==old,(k,'screen test output changed'))
            if actual!=prev:print('Browser version changed:',prev,actual)
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ['models','documents','browser']:cli.add_argument('--'+k,action='store_true')
    opt=cli.parse_args()
    check_manifest()
    history()
    catalog_checks()
    run('verification/compare_receipts.py','--audit','evidence/reproduction.json')
    for f in ('trace741','intervene741','order741'):
        opts=['--audit'] if f!='order741' else []
        run('replay/'+f+'.py','--save-evidence','evidence/native741',*opts)
    if opt.models:models()
    if opt.documents:docs()
    if opt.browser:browser()
    print('PASS. Offline checks only. No Lean invocation and no network requests required.')
if __name__=='__main__':main()
