#!/usr/bin/env python3
"""Verify the source-line and reference-copy ledgers. Optional inputs stay outside the release."""
import argparse
from collections import defaultdict
import csv
from hashlib import sha256
from html import unescape
import json
from pathlib import Path
import re
from urllib.parse import urldefrag
from urllib.request import build_opener
from alignment import R, Z, digest, embedded, need, read, table
from inputs import ExactAddress


def tsv(name):
    with (R/'audit'/name).open(encoding='utf-8',newline='') as handle:
        return list(csv.DictReader(handle,delimiter='\t'))


def links():
    # Collect the actual HTML destinations, including the JSON in each reader.
    urls=set()
    def inspect(text):
        urls.update(unescape(h) for h in re.findall(r'href="(https://[^"]+)"',text))
    for base in (Z,R):
        for text in embedded(base).values():
            inspect(text)
    for path in R.rglob('*.html'):
        inspect(read(path))
    for path in R.rglob('*.md'):
        if '.git' not in path.parts:
            urls.update(re.findall(r'\]\((https://[^\s)]+#(?:L\d+(?:-L\d+)?|page=\d+))\)',read(path)))
    line={u for u in urls if u.startswith('https://github.com/') and '#L' in u}
    pages={u for u in urls if '#page=' in u}
    return line,pages


def code_checks(wanted, folder, fetch):
    rows=tsv('source-lines.tsv')
    need(len(rows)==len(wanted)==63 and wanted=={x['link_as_recorded'] for x in rows},'Line URLs')
    pins={r['url']:r['sha256'] for r in tsv('upstream.tsv')}
    allowed={'google-deepmind/alphaproof-nexus-results','google-deepmind/formal-conjectures',
             'mo271/formal-conjectures','ilpauzner/formal-conjectures','lefttosolve2/open-math-agents','leanprover/lean4'}
    groups=defaultdict(list)
    for entry in rows:
        u,frag=urldefrag(entry['link_as_recorded'])
        raw=entry['raw_source']
        need(raw==u.replace('https://github.com','https://raw.githubusercontent.com').replace('/blob/','/'),u)
        m=re.fullmatch(r'https://raw\.githubusercontent\.com/([\w.-]+/[\w.-]+)/[0-9a-f]{40}/[\w./-]+',raw)
        need(m and m[1] in allowed and '..' not in raw,raw)
        need(re.fullmatch(r'[a-f0-9]{64}',entry['file_sha256']) and
             re.fullmatch(r'[a-f0-9]{64}',entry['lines_sha256']),u)
        if raw in pins:
            need(entry['file_sha256']==pins[raw],u)
        x,y,n=[int(entry[k]) for k in ('first','last','physical_lines')]
        need(1<=x<=y<=n, u)
        if u.endswith('/CollectAxioms.lean') and frag=='L110-L157':
            need((x,y,n)==(110,156,156),'Known archived locator')
        else:
            need(frag=='L'+str(x)+('-L'+str(y) if x!=y else ''), (u,frag))
        groups[raw].append(entry)
    need(len(groups)==26, 'Cited file count')
    if not folder:
        need(not fetch,'Supply --code-directory with --fetch')
        return
    root=folder.resolve()
    need(not root.is_relative_to(R),'Supply a directory outside the release')
    if fetch:
        root.mkdir(parents=True,exist_ok=True)
        opener=build_opener(ExactAddress)
    for raw, records in groups.items():
        keys={d['file_sha256'] for d in records}
        need(len(keys)==1,raw)
        key,=keys
        path=root/key
        need(not path.is_symlink(),key)
        if not path.exists() and fetch:
            with opener.open(raw,timeout=90) as res:
                need(res.status==200 and res.geturl()==raw,raw)
                data=res.read(16*1024*1024+1)
            need(len(data)<=16*1024*1024 and sha256(data).hexdigest()==key,raw)
            with path.open('xb') as f:
                f.write(data)
        need(path.is_file() and digest(path)==key, ('Provide the source named by its digest',key))
        lines=path.read_bytes().splitlines(keepends=True)
        for rec in records:
            a,b=int(rec['first']),int(rec['last'])
            need(len(lines)==int(rec['physical_lines']) and
                 sha256(b''.join(lines[a-1:b])).hexdigest()==rec['lines_sha256'],rec['link_as_recorded'])
    print('PASS. Byte checks for 26 source files and 63 recorded links, with one corrected end line.')


def page_checks(wanted, folder):
    rows=tsv('page-links.tsv')
    need(len(rows)==len(wanted)==24 and wanted=={x['link_as_recorded'] for x in rows}, 'Page URLs')
    refs={r['id']:r for r in table(R,'sources')}
    copies={k:r['checked_copy'] for k,r in refs.items() if 'checked_copy' in r}
    need(len(copies)==68, 'PDF reference count')
    for row in rows:
        url,frag=urldefrag(row['link_as_recorded'])
        k=row['source_id']
        need(frag=='page='+row['physical_page'],frag)
        if k=='trust26':
            need(not row['copy_sha256'] and row['link_as_recorded']==refs[k]['supplementary_url'],k)
            continue
        t=copies[k]
        need(url in {urldefrag(refs[k]['record']['URL'])[0],urldefrag(t['source'])[0]} and
             t['source']==row['checked_url'] and t['sha256']==row['copy_sha256'] and
             t['pages']==int(row['pages'])>=int(row['physical_page'])>=1,k)
    if folder:
        import fitz
        need(not folder.resolve().is_relative_to(R),'Keep papers outside this release')
        for key,t in copies.items():
            need(re.fullmatch('[a-zA-Z0-9_-]+',key),key)
            p=folder/(key+'.pdf')
            need(p.is_file() and p.stat().st_size==t['bytes'] and digest(p)==t['sha256'],key)
            with fitz.open(p) as doc:
                need(len(doc)==t['pages'],key)
        print('PASS. Sizes, SHA-256 and page counts for all 68 original reference copies.')


def check(code=None, papers=None, fetch=False):
    a,b=links()
    code_checks(a,code,fetch)
    page_checks(b,papers)
    print('PASS. Source-line and PDF-page ledgers match the cited URLs. This checks locations, not interpretations.')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--code-directory',type=Path,help='Files named by SHA-256')
    cli.add_argument('--pdf-directory',type=Path,help='Local PDF copies named by citation key and .pdf')
    cli.add_argument('--fetch',action='store_true',help='Download missing pinned code as data only. No article downloads.')
    args=cli.parse_args()
    check(args.code_directory,args.pdf_directory,args.fetch)
