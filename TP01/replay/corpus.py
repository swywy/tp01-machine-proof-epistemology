#!/usr/bin/env python3
"""Compare the two pinned paper releases with the *whole* APN ErdosProblems folder.
Mechanical observations here do not judge mathematical adequacy, novelty, or intent.
No live-branch request, no PDF text export, no inference of the public release date.
"""
import argparse, hashlib, json, re
from pathlib import Path
from importlib.metadata import version
from urllib.parse import urlparse
from public_check import CFG,check_root
from acquire import PDF,PDF_HASH,PDF_V1,PDF_V1_HASH,git
from run_checks import require,digest

GROUP = "APNOutputs/ErdosProblems"
TREE = "4e095b735d0afa8a01178d01c771264c1e111133"
FIRST = "42f344cfa9d57154f36e6b9bef1f71760a438c54"
# label, number-matched code, heading marker, (v1 title,link), (v2 title,link)
# These are human readings of the paper's outline and deictic references.
ROWS = [
    ('12(i)','APN12A','#12-(i)',(30,33),(31,34)),
    ('12(ii)','APN12B','#12-(ii)',(31,33),(32,34)),
    ('125','APN125L','#125 Question.',(34,35),(34,35)),
    ('138(difference)','APN138D','#138, Differences Variant',(35,35),(35,36)),
    ('741(i)','APN741N','#741-(i)',(35,37),(36,37)),
    ('741(ii)','APN741B','#741-(ii)',(37,37),(37,38)),
    ('26(variant)','APN26T','#26, More General Variant',(38,39),(38,40)),
    ('846','APN846','#846 Theorem.',(39,41),(40,42)),
    ('152','APN152','#152 Theorem.',(41,42),(42,43))]
PREFIX = CFG['repo']+'/blob/main/'
MARK = {'12(i)':('L','proof discovered for (i)'), '12(ii)':('L','for (ii)'),
        '125':('L','zero lower density'),'741(i)':('L','proof for the upper density variant'),
        '741(ii)':('L','proof for part (ii)'), '26(variant)':('H','upper asymptotic density'),
        '846':('H','with no three on a line'), '152':('H','Sidon set')}
PINS = {1:(PDF_V1,PDF_V1_HASH,59),2:(PDF,PDF_HASH,60)}

def archive(repo,history):
    check_root(repo)
    ref=CFG['commit']
    revisions=git(history,'rev-list','--reverse',ref).splitlines()
    require(len(revisions)==6 and revisions[0]==FIRST and revisions[-1]==ref,
            'Full published ancestry through pinned commit required; acquire with depth six')
    commits=[]
    for sha in revisions:
        tree=git(history,'rev-parse',sha+':'+GROUP)
        require(tree==TREE,'Unexpected repository history')
        commits.append(dict(commit=sha,committer_time=git(history,'show','-s','--format=%cI',sha),tree=tree))
    files={CFG['cases'][r[1]]['path']:r[1] for r in ROWS}
    require(set(files)==set(git(repo,'ls-tree','-r','--name-only',ref,'--',GROUP).splitlines()),
            'Publication corpus size changed')
    sources={}
    for path,key in files.items():
        s=CFG['cases'][key]
        source=repo/path
        require(digest(source)==s['sha256'],'Wrong source '+path)
        data=source.read_text(encoding='utf-8')
        matches=list(re.finditer(r'^theorem target_theorem_0\s*:.*?:= by',data,re.M|re.S))
        require(len(matches)==1,'Review target '+path)
        m=matches[0]
        begin=data.count('\n',0,m.start())+1
        end=data.count('\n',0,m.end())+1
        sig=re.sub(r'--[^\n]*','',m.group())
        flag=re.search(r'answer\(\s*(True|False)\s*\)',sig)
        require(flag,'Unknown answer '+path)
        sources[key]=dict(file=path,raw_sha256=s['sha256'],lines=[begin,end],
            url=CFG['repo']+'/blob/'+ref+'/'+path+'#L'+str(begin)+'-L'+str(end),
            declared_boolean=flag[1]=='True',
            target_source_sha256=hashlib.sha256(m.group().encode()).hexdigest())
    return dict(commits=commits,sources=sources),files

def release(path,num,files):
    import fitz
    url,pin,npage=PINS[num]
    require(digest(path)==pin,'Wrong PDF v'+str(num))
    words={};links={};overall={}
    with fitz.open(path) as doc:
        require(len(doc)==npage,'Wrong page count')
        for page in doc:
            n=page.number+1
            for obj in page.get_links():
                uri=obj.get('uri','')
                parsed=urlparse(uri)
                p=parsed.path.strip('/').split('/')
                if parsed.netloc not in ('github.com','www.github.com') or p[:2]!=['google-deepmind','alphaproof-nexus-results']:continue
                overall.setdefault((n,uri),[]).append(obj)
                if not uri.startswith(PREFIX+GROUP+'/'):continue
                target=uri[len(PREFIX):]
                require(target in files,'Outside selected folder')
                links.setdefault((n,target),[]).append(obj)
            if 29<=n<=44:words[n]=' '.join(page.get_text().split())
    # Merge the fragments of an identical URL on one page, ordered by
    # physical page, then the top-left coordinate of its first fragment.
    def order(pair):
        return (pair[0],min((frag['from'].y0,frag['from'].x0) for frag in links[pair]))
    require(len(links)==len(ROWS),'Do not silently change the population')
    results=[]
    for r,(n,target) in zip(ROWS,sorted(links,key=order)):
        title,key,head=r[:3]
        h,l=r[2+num]
        require(n==l and 'Erdős '+head in words[h],'Check outline '+title)
        if title in MARK:
            use,phrase=MARK[title]
            require(phrase in words[l if use=='L' else h],'Check wording '+title)
        results.append(dict(reading=title,heading_page=h,link_page=n,fragments=len(links[n,target]),
                      same_file_as_number=files[target]==key,expected_by_number=key,
                      actual=files[target],embedded_url=PREFIX+target))
    targets={a['actual'] for a in results}
    unlinked=sorted(set(files.values())-targets)
    return dict(url=url,sha256=pin,pages=npage,
                same_repo_distinct_page_URI_pairs=len(overall),in_scope_fragments=sum(map(len,links.values())),
                in_scope_page_URI_pairs=len(links),distinct_lean_targets=len(targets),
                number_matches=sum(r['same_file_as_number'] for r in results),
                no_in_scope_link=unlinked,links=results)

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for k in ('nexus','v1','v2'):cli.add_argument('--'+k,type=Path,required=True)
    cli.add_argument('--history',type=Path,help="Optional separate Git history of the pinned revision")
    cli.add_argument('--save-evidence',type=Path)
    args=cli.parse_args()
    repo=args.nexus.resolve()
    base,files=archive(repo,(args.history or repo).resolve())
    data=dict(**base,pymupdf=version('pymupdf'),
              scope='All EP theorem files at pinned commit and PDF page–URI pairs. Reading headings manually assigned.',
              v1=release(args.v1,1,files),v2=release(args.v2,2,files))
    def entries(d):return [(v['reading'],v['actual']) for v in d['links']]
    require(entries(data['v1'])==entries(data['v2']),'Version change in targets')
    if args.save_evidence:
        args.save_evidence.mkdir(parents=True,exist_ok=True)
        (args.save_evidence/'corpus.json').write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    print('unchanged trees:',len(data['commits']),'checked sources:',len(data['sources']))
    for field in ('v1','v2'):
        a=data[field]
        print(field, {k:a[k] for k in ('in_scope_fragments','in_scope_page_URI_pairs','distinct_lean_targets','number_matches','no_in_scope_link')})

if __name__=='__main__':main()
