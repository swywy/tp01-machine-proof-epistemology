#!/usr/bin/env python3
"""Verify the complete distribution, ignoring only the top-level Git metadata."""
from pathlib import Path
import argparse
import csv
import io
import os
import re
from alignment import R, Z, need, digest

INDEX='audit/file-inventory.tsv'
MANIFEST='SHA256SUMS'
CHANGED={
    'research-log.md':'administrative omissions',
    'NOTICE.txt':'public-edition note',
    'evidence/history/conditional.lean.txt':'attribution appended to intact historical input',
    'assets/notes.jsonl':'updated log hash',
    'assets/TP01-reader.html':'rebuilt reader',
    'evidence/reader-tested.json':'reader retested',
    'MANIFEST.sha256':'public checksums'
}


def files():
    result=[]
    for root, dirs, names in os.walk(R, followlinks=False):
        root=Path(root)
        if root==R:
            dirs[:]=[d for d in dirs if d!='.git']
        for item in dirs+names:
            p=root/item
            if p==R/'.git':
                continue
            rel=p.relative_to(R).as_posix()
            need(not p.is_symlink() and re.fullmatch(r'[A-Za-z0-9._/-]+',rel) and
                 ('/' not in rel or all(not v.startswith('.') for v in rel.split('/'))) and
                 (not rel.startswith('.') or rel=='.gitattributes') and '__pycache__' not in rel,
                 ('Unexpected path',rel))
            if item in names:
                need(p.is_file() and not (p.stat().st_mode & 0o111) and p.stat().st_size>0,
                     ('Expected non-empty data or script without executable mode',rel))
                result.append(rel)
    need(len({s.casefold() for s in result})==len(result),'Case collision')
    return sorted(result)


def describe(f):
    archived=f.startswith('TP01/')
    t=f.removeprefix('TP01/')
    top=t.split('/')[0]
    path=Path(t)
    name=path.name
    source='TP01 research'
    common='NOTICE.txt and audit/upstream.tsv'
    if f in (INDEX,MANIFEST) or f=='TP01/MANIFEST.sha256' or f=='.gitattributes':
        return 'INDEX','distribution integrity','VERIFY.md'
    if f=='PAGES.md':
        return 'INDEX','page concordance and selected queries','scripts/pages.py'
    if top in ('NOTICE.txt','LICENSE-Apache-2.0.txt','third-party','RIGHTS.md'):
        return 'NOTICE','attribution or terms','RIGHTS.md'
    if top=='audit':
        if t in ('audit/upstream.tsv','audit/source-lines.tsv','audit/page-links.tsv'):
            return 'REFERENCE','pinned inputs and citation locations','RIGHTS.md'
        return 'RECORD','edition checks','VERIFY.md'
    if top in ('paper','report'):
        if path.suffix=='.pdf':
            return 'PDF','research manuscript','third-party/FONTS.txt and assets/sources.md'
        if path.suffix in ('.txt','.html','.json'):
            return 'REFERENCE','paper text or source links','assets/sources.md'
        return 'TP01','document generation',source
    if top=='replay' and archived:
        if path.suffix=='.json':
            return 'REFERENCE','input references','audit/upstream.tsv'
        if path.suffix=='.py':
            return 'MIXED','assembly and replay programs',common
        if path.suffix=='.leaninc':
            return 'MIXED','local checks appended to pinned sources',common
        if path.suffix=='.lean':
            return 'MIXED','formal development with external imports',common
    if top=='evidence' and archived:
        if t=='evidence/history/conditional.lean.txt':
            return 'MIXED','conditional trial using APN12B','audit/upstream.tsv (APN12B)'
        if name in ('26-merge.json','741-records.json','26-pins.json','741-lineage.json','publication.json','corpus.json'):
            return 'REFERENCE','textual checks and version history','cases/ and audit/upstream.tsv'
        return 'RECORD','proof record, check or diagnostic',common
    if top=='verification' and archived:
        if path.suffix=='.json':
            return 'RECORD','model output','TP01/verification/'
        return 'TP01','study check or formal argument','TP01/verification/'
    if top=='assets':
        if name in ('sources.md','sources.jsonl','TP01.bib','TP01.csl.json'):
            return 'REFERENCE','source catalogue','assets/sources.jsonl'
        if name.endswith('-reader.html'):
            return 'MIXED','offline reader with quoted outputs',common
        if name.endswith('-lab.html'):
            return 'TP01','offline experiments','TP01/verification/'
        if t.startswith('assets/outputs/') or t=='assets/labels.json':
            return 'INDEX','result labels','assets/outputs/README.md'
        if name in ('claims.md','claims.jsonl','notes.jsonl','contents.md','proofs.jsonl'):
            return 'INDEX','research catalogue','assets/contents.md'
    if top in ('method','argument','cases','research-log.md','GUIDE.md') or (archived and top in ('README.md','REPRODUCE.md')):
        return 'REFERENCE','research writing or documentation','assets/sources.md and NOTICE.txt'
    if top in ('README.md','REPRODUCE.md','VERIFY.md','CHANGELOG.md','CITATION.cff','scripts'):
        return 'TP01','edition documentation or scripts','README.md'
    raise ValueError('Assign a rights category before release: '+f)


def parallel(f):
    if f.startswith('TP01/'):
        q=f[5:]
        return CHANGED.get(q,'preserved'), ''
    if f.startswith('paper/') and f.split('/')[-1] in ('TP01-en.pdf','TP01-en.html'):
        q=f.replace('paper/TP01-en','TP01/report/TP01')
    elif f.startswith('paper/'):
        q=f.replace('paper/','TP01/report/')
    elif f=='GUIDE.md':
        q='TP01/README.md'
    elif f.startswith('assets/outputs/') and f.endswith('.json'):
        q=('TP01/evidence/' if f.endswith('reader-tested.json') else 'TP01/verification/')+Path(f).name
    elif f.startswith(('cases/','argument/','method/','assets/')) or f in ('NOTICE.txt','research-log.md','REPRODUCE.md'):
        q='TP01/'+f
    else:
        q=''
    if q and (R/q).is_file():
        return ('identical counterpart' if digest(R/q)==digest(R/f) else 'English counterpart'),q
    return 'edition',''


def generate(write=False):
    paths=sorted(set(files())|{INDEX,MANIFEST})
    old={f[5:] for f in paths if f.startswith('TP01/')}
    need(len(old)==666 and set(CHANGED)<=old,'Archived path count')
    info=io.StringIO()
    out=csv.writer(info,delimiter='\t',lineterminator='\n')
    out.writerow(['path','bytes','sha256','rights_group','role','basis','archive_status','corresponding_file'])
    for f in paths:
        p=R/f
        # Including the digest or length of either of these two files here
        # would create a cycle. SHA256SUMS separately covers the inventory.
        size,h=('','') if f in (INDEX,MANIFEST) else (p.stat().st_size,digest(p))
        out.writerow([f,size,h,*describe(f),*parallel(f)])
    data=info.getvalue().encode()
    if write:
        (R/INDEX).write_bytes(data)
    need((R/INDEX).read_bytes()==data,'File inventory mismatch')
    lines=[digest(R/f)+'  '+f+'\n' for f in paths if f!=MANIFEST]
    raw=''.join(lines).encode()
    if write:
        (R/MANIFEST).write_bytes(raw)
    need(raw==(R/MANIFEST).read_bytes() and paths==files(),'Unexpected file or changed digest')
    print('PASS.',len(paths),'regular files and',len(lines),'checksums. Only SHA256SUMS omits its own digest.')


if __name__=='__main__':
    options=argparse.ArgumentParser(description=__doc__)
    options.add_argument('--write',action='store_true',help='For a reviewed new edition only')
    generate(options.parse_args().write)
