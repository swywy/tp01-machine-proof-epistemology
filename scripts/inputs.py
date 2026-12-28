#!/usr/bin/env python3
"""Validate pinned inputs. A network connection is used only with --fetch."""
from pathlib import Path
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, build_opener
from hashlib import sha256
import argparse
import csv
import json
import re
from alignment import R, Z, digest, need


def rows():
    with (R / 'audit/upstream.tsv').open(encoding='utf-8',newline='') as f:
        records = list(csv.DictReader(f,delimiter='\t'))
    items={r['key']:r for r in records}
    need(len(items)==len(records)==29 and len({r['url'] for r in records})==28,'Pin count')
    allowed={'google-deepmind/alphaproof-nexus-results','google-deepmind/formal-conjectures',
             'mo271/formal-conjectures','ilpauzner/formal-conjectures','lefttosolve2/open-math-agents'}
    for k,row in items.items():
        u=urlsplit(row['url'])
        org,repo,rev,tail=u.path.lstrip('/').split('/',3)
        need(u.scheme=='https' and u.netloc=='raw.githubusercontent.com' and not u.query and not u.fragment
             and org+'/'+repo in allowed and re.fullmatch('[a-f0-9]{40}',rev)
             and re.fullmatch('[A-Za-z0-9_./-]+',tail) and '..' not in tail
             and re.fullmatch('[a-f0-9]{64}',row['sha256']),k)
        if k.endswith('-licence'):
            need(tail=='LICENSE' and row['sha256']==digest(Z/'LICENSE-Apache-2.0.txt'),k)
    def check(k,u,d):
        need(items[k]['url']==u and items[k]['sha256']==d,k)
    def load(file):
        return json.loads((Z/file).read_bytes())
    cases=load('replay/replay-sources.json')
    lower=load('replay/lower-ledger.json')
    for group in (cases['cases'], lower):
        for k,r in group.items():
            check(k,r['url'],r['sha256'])
    native=load('replay/native741-sources.json')
    for name in ('catalog','client'):
        row=native[name]
        check('OMA-'+name,row['url'],row['sha256'])
    q=native['projects']['registry']
    prefix=q['url'].replace('github.com','raw.githubusercontent.com')+'/'+q['rev']
    check('registry741',prefix+'/FormalConjectures/ErdosProblems/741.lean',native['registry_problem_sha256'])
    pin26=load('evidence/26-pins.json')
    check('April26',pin26['april_source'].replace('github.com','raw.githubusercontent.com').replace('/blob/','/'),
          pin26['source_sha256'])
    check('registry26',load('evidence/26-merge.json')['raw_url'],
          '0e22681ed7b5eecd4e53c728dbda8599f10a82ca3fd1d1005df763fff3e5c1f7')
    return records


class ExactAddress(HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise RuntimeError('Reassess a changed address before fetching the file.')


def check_inputs(folder=None, fetch=False):
    records=rows()
    if folder is None:
        need(not fetch, '--fetch requires --directory outside the archive')
        print('PASS. 29 ledger entries and local replay pins checked. No external files read.')
        return
    root=folder.resolve()
    need(not root.is_relative_to(R) and not root.is_symlink(),'Use an external directory')
    if fetch:
        root.mkdir(exist_ok=True,parents=True)
        client=build_opener(ExactAddress)
    files=set()
    for r in records:
        key=r['key']
        p=root / r['sha256']
        need(not p.is_symlink(), key)
        if not p.exists() and fetch:
            print('Fetching',key,flush=True)
            with client.open(r['url'],timeout=90) as response:
                need(response.geturl()==r['url'] and response.status==200,key)
                data=response.read(16*1024*1024+1)
                need(len(data)<=16*1024*1024, (key, 'Unexpected response size'))
            need(sha256(data).hexdigest()==r['sha256'], (key, 'Changed bytes'))
            with p.open('xb') as out:
                out.write(data)
        need(p.is_file() and digest(p)==r['sha256'], (key,'Supply a copy named by its SHA-256'))
        if r['url'].endswith('.lean'):
            head=p.read_text(encoding='utf-8').split('-/',1)[0]
            need('Licensed under the Apache License, Version 2.0' in head and r['notice_or_limit'] in head, key)
        if r['url'].endswith('/LICENSE'):
            need(p.read_bytes()==(Z/'LICENSE-Apache-2.0.txt').read_bytes(),key)
        files.add(p)
    print('PASS.',len(records),'inputs at 28 unique addresses,',len(files),'different byte sequences.')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,help='Directory of files named by SHA-256')
    p.add_argument('--fetch',action='store_true',help='Download missing files and verify. Never execute them.')
    opt=p.parse_args()
    check_inputs(opt.directory,opt.fetch)
