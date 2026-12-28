#!/usr/bin/env python3
"""Check an extracted bilingual TP01 release without network or Lean."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
from alignment import R, Z, digest, need, table
import alignment
import documents
import inputs
import inventory
import locators
import pages
import results_en


def run(directory, script, *options, capture=False):
    cmd=[sys.executable,'-B']
    if sys.flags.no_site:
        cmd.append('-S')
    cmd.extend([script,*map(str,options)])
    job=subprocess.run(cmd,cwd=directory,check=True,encoding='utf-8',
                       stdout=subprocess.PIPE if capture else None,
                       env=dict(os.environ, PYTHONIOENCODING='utf-8',PYTHONDONTWRITEBYTECODE='1'))
    return job.stdout


def cross_checks():
    text=(Z/'evidence/history/conditional.lean.txt').read_bytes()
    body,marker,_=text.partition(b'\n/- TP01 PUBLIC EDITION. NOTICE OF MODIFICATION')
    need(marker and sha256(body).hexdigest()=='94565ffd58471fe3f657af280ccdd2834dbe867cad3e9cec5b5f6be9a7526006',
         'Historical input changed')
    proof=table(R,'proofs')
    hits=Counter((x['lean'],x['role']) for x in proof)
    need(hits=={('4.27.0','target'):2432, ('4.33.1','target'):373,
                ('4.27.0','placeholder-control'):3, ('4.33.1','placeholder-control'):2}, hits)
    allowed={'Classical.choice','propext','Quot.sound'}
    for x in proof:
        ax=set(x['axioms'])
        need(ax<=allowed if x['role']=='target' else 'sorryAx' in ax,x)
    sources={x['id']:x for x in table(R,'sources')}
    v2=sources['apnv2']
    need('2605.22763v2' in v2['record']['URL'] and
         v2['checked_copy']['sha256']==json.loads((Z/'evidence/publication.json').read_bytes())['pdf_sha256'],
         'Preprint identity')
    sci=sources['science26']['record']
    need(sci['DOI']=='10.1126/science.aej2213' and str(sci['volume'])=='394' and str(sci['issue'])=='6820' and
         sci['page'].replace('–','-')=='234-239', 'Journal identity')
    for k in ('reader','lab'):
        info=json.loads((R/'audit'/(k+'-tested.json')).read_bytes())
        need(info['sha256']==digest(R/'assets'/('TP01-'+k+'.html')), k)
    word='named_separation'
    for root, script in ((R,'scripts/index_en.py'),(Z,'verification/catalog.py')):
        out=run(root,script,'--find',word,capture=True)
        lines=[s for s in out.splitlines() if s.startswith('target ')]
        need(len(lines)==2 and all('TP01.Pair741.named_separation' in s for s in lines) and
             all(any('paired/'+f+'.txt:118' in s for s in lines) for f in ('origin','port')),lines)
    print('PASS. Historical payload, axiom scope, two editions of Tsoukalas et al. and both search commands.')


def browser():
    with TemporaryDirectory(prefix='tp01-en-') as directory:
        for k in ('reader','lab'):
            f=Path(directory)/(k+'.json')
            run(R,'scripts/test_'+k+'_en.py','--save',f)
            old=json.loads((R/'audit'/(k+'-tested.json')).read_bytes())
            new=json.loads(f.read_bytes())
            before, after=old.pop('browser'),new.pop('browser')
            need(old==new, k+' browser metrics differ')
            if before != after:
                print('Different browser version:',before,after)
    run(R,'scripts/check_views.py')


def check(opt):
    inventory.generate()
    inputs.check_inputs()
    alignment.main()
    pages.main()
    locators.check()
    results_en.main()
    cross_checks()
    documents.check(with_pdf=opt.documents)
    print('Markdown links', documents.markdown(), flush=True)
    run(Z,'verification/verify.py',*['--'+x for x in ('models','documents','browser') if getattr(opt,x)])
    run(Z,'verification/compare_receipts.py','--audit',R/'audit/replay.json')
    if opt.documents:
        run(R,'scripts/index_en.py','--pandoc')
        run(R,'scripts/reader_en.py')
        run(R,'paper/render.py')
    if opt.browser:
        browser()
    inventory.generate()
    print('PASS. Offline evidence checks only. See REPRODUCE.md to compile the proofs.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--models',action='store_true',help='Re-run finite models and examples')
    p.add_argument('--documents',action='store_true',help='Verify PDFs, HTML, indexes and bibliography using external packages')
    p.add_argument('--browser',action='store_true',help='Test the two readers and two experiments offline')
    p.add_argument('--full',action='store_true',help='All three groups, still without Lean or downloads')
    opts=p.parse_args()
    if opts.full:
        opts.models=opts.documents=opts.browser=True
    check(opts)
