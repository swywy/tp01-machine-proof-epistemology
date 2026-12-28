#!/usr/bin/env python3
"""Build the English offline reader from the Markdown and the four JSONL indexes.

Requires Pandoc for converting TeX to MathML. No external styles, scripts, requests
or installation steps. Build after scripts/index_en.py --write.
"""
from pathlib import Path
from html import escape as esc,unescape
from urllib.parse import unquote,quote,urlsplit
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import json,subprocess,sys,re,argparse
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
A=ROOT/'assets'
BASE=ROOT/'TP01'
sys.path.insert(0,str(BASE/'verification'))
from reindex import year,name
from run_checks import require,AXIOM_RE,digest

def read(p):
    return p.read_text(encoding='utf-8')
def rows(key):
    return list(map(json.loads,read(A/(key+'.jsonl')).splitlines()))
def link(uri,text):
    external=uri.startswith(('https://','http://'))
    require(external or uri.startswith(('#','../')),uri)
    ext=' rel="noreferrer noopener" target="_blank"' if external else ''
    return '<a href="'+esc(uri)+'"'+ext+'>'+esc(text)+'</a>'
def refs(entries,display):
    return '<ul>'+''.join('<li>'+link('#'+id_,display(id_))+'</li>' for id_ in entries)+'</ul>'
def local(path):
    dest=(ROOT/path).resolve()
    require(dest.is_relative_to(ROOT) and dest.exists(),'Broken local file: '+str(path))
    return '../'+quote(str(dest.relative_to(ROOT)))
def render_doc(p,table):
    opts='markdown-raw_html-fancy_lists-smart-superscript-subscript-inline_notes-footnotes+tex_math_dollars'
    r=subprocess.run(['pandoc','-f',opts,'-t','html5','--no-highlight','--wrap','none','--mathml',str(p)],
        text=True,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    require(not r.stderr.strip(),str(p)+'\n'+r.stderr.strip())
    def rewrite(m):
        addr=unescape(m[1])
        parsed=urlsplit(addr)
        if parsed.scheme:
            require(parsed.scheme in ('http','https'),addr)
            return 'href="'+esc(addr)+'" rel="noopener noreferrer" target="_blank"'
        target=(p.parent/unquote(parsed.path)).resolve() if parsed.path else p
        require(not parsed.netloc and not parsed.query and target.is_relative_to(ROOT) and target.exists(),str(p)+' -> '+addr)
        if target in table:
            address='#'+table[target]
            if parsed.fragment:
                frag=unquote(parsed.fragment)
                # Pandoc omits an initial section number. The linked §7 is the
                # only numbered note fragment in the research notes.
                address+='~'+quote(re.sub(r'^\d+[\s.-]*','',frag))
        else:
            address=local(target)
            if parsed.fragment:address+='#'+parsed.fragment
        return 'href="'+esc(address)+'"'
    body=re.sub(r'href="([^"]*)"',rewrite,r.stdout)
    require(not re.search(r'<(script|iframe|embed|style|img|object|base|form)(\s|>)',body,re.I),p)
    body=re.sub(r'<table(?=[ >])', '<div class="wide"><table',body).replace('</table>','</table></div>')
    body=re.sub(r'<math display="block".*?</math>',lambda m:'<span class="wide eq">'+m[0]+'</span>',body,flags=re.S)
    body=re.sub(r'<math display="inline".*?</math>',lambda m:'<span class="mathline">'+m[0]+'</span>',body,flags=re.S)
    return body

@lru_cache(None)
def log_text(f):
    return read(BASE/f).splitlines()
def metadata(entries):
    return '<dl>'+''.join('<dt>'+esc(k)+'</dt><dd>'+esc(str(v))+'</dd>' for k,v in entries if v)+'</dl>'

def model():
    notes=rows('notes')
    sources=rows('sources')
    cards=rows('claims')
    proofs=rows('proofs')
    paths={ROOT/n['path']:n['id'] for n in notes}
    index={n['id']:n['heading'] for n in notes}
    biblio={'S-'+s['id']:s['record']['title'] for s in sources}
    card_titles={c['id']:c['claim'] for c in cards}
    data=[]
    def put(id_,category,title,detail,body,extra=''):
        data.append([id_,category,title,detail,body,extra])
    rev=defaultdict(list)
    loc=defaultdict(list)
    for i,r in enumerate(proofs,1):
        loc[r['log'],r['declaration']].append('Q'+str(i))
    proof_index={'Q'+str(i):r for i,r in enumerate(proofs,1)}
    def display(r):
        return ('[Placeholder control] ' if r['role']=='placeholder-control' else '')+r['declaration']+'  /  '+r['lean']+'  /  '+Path(r['log']).stem+' L'+str(r['line'])
    def related(k):
        if not rev[k]:return ''
        return '<h2>Claims citing this entry</h2>'+refs(rev[k],lambda i:i+' · '+card_titles[i])
    for c in cards:
        key=c['id']
        sn=['S-'+s for s in c['sources']]
        ps=[]
        for p in c['queries']:
            matches=loc[p['log'],p['declaration']]
            require(matches,key)
            ps.extend(matches)
        for identifier in c['notes']+sn+ps:
            if key not in rev[identifier]:rev[identifier].append(key)
        b='<h1>'+esc(c['kind'])+'</h1><p class="lead">'+esc(c['claim'])+'</p>'
        b+='<blockquote><strong>Scope and limitations</strong><br>'+esc(c['limit'])+'</blockquote>'
        b+='<h2>Arguments and cases</h2>'+refs(c['notes'],lambda k:k+' · '+index[k])
        if ps:b+='<h2>Checks by declaration</h2>'+refs(ps,lambda i:display(proof_index[i]))
        if sn:b+='<h2>Literature and primary sources</h2>'+refs(sn,lambda k:k[2:]+' · '+biblio[k])
        if c['evidence']:
            b+='<h2>Open evidence in this package</h2><ul>'+''.join('<li>'+link(local(BASE/s),'TP01/'+s)+'</li>' for s in c['evidence'])+'</ul>'
        put(key,'Claim',c['claim'],c['kind'],b)
    for r in notes:
        p=ROOT/r['path']
        require(digest(p)==r['sha256'],'Rerun scripts/index_en.py --write for '+r['path'])
        k=r['id']
        b=render_doc(p,paths)+related(k)
        if r.get('status'):
            b=b.replace('</h1>','</h1><p class="status">'+esc(r['status'])+'</p>',1)
        links=[]
        for field in ('depends_on','prerequisites','related'):
            links.extend(i for i in r.get(field,[]) if i not in links)
        if links:b+='<h2>Related notes</h2>'+refs(links,lambda i:i+' · '+index[i])
        b+='<p class="foot">Markdown source · '+link(local(p),r['path'])+'</p>'
        tag={'method':'Method','argument':'Argument','cases':'Case'}.get(Path(r['path']).parent.name,'Guide')
        put(k,tag,r['heading'],r['path'],b,' '.join(r.get('keywords',[]))+' '+r.get('status',''))
    for s in sources:
        r=s['record']
        k='S-'+s['id']
        info=[('Authors','  ·  '.join(map(name,r['author']))),('Year',year(r)),('Publication',r.get('container-title')),
              ('Vol. / issue / pp.','  /  '.join(str(r[f]) for f in ['volume','issue','page'] if f in r)),
              ('DOI',r.get('DOI')),('arXiv',s.get('arxiv')),('Scope of check',s['audit']),('Location',s['locator']),('Record',s['catalogue']),('Date note',s.get('date_note'))]
        b='<h1>'+esc(r['title'])+'</h1><p class="lead">'+esc(s['use'])+'</p>'+metadata(info)
        b+='<p>'+link(r['URL'],'Catalogue entry or text ↗')+'</p>'
        copy=s.get('checked_copy')
        if copy:
            b+='<h2>Copy consulted</h2><p>'+link(copy['source'],'Catalogue link ↗' if copy.get('source_label') else 'Source of copy ↗')+'</p>'
            b+=metadata([('Pages',copy['pages']),('Bytes',copy['bytes']),('SHA-256',copy['sha256']),('Copy note',copy.get('source_label'))])
        b+=related(k)
        put(k,'Source',r['title'],s['category']+' · '+str(year(r)),b,s['id'])
    for k,d in proof_index.items():
        target=d['role']=='target'
        tag='Target' if target else 'Placeholder control'
        f=d['log']
        line=d['line']
        log=log_text(f)
        actual=AXIOM_RE.match('\n'.join(log[line-1:line+6])+'\n')
        require(actual and actual[1]==d['declaration'],(k,f,line))
        query=actual[0].strip()
        where=f+' · L'+str(line)
        put(k,'Declaration',d['declaration'],d['lean']+' · '+tag+' · '+Path(f).stem,
            '<h1>'+esc(d['declaration'])+'</h1>'+
            metadata([('Role',tag),('Lean',d['lean']),('Record type',d['mode']),('Module',d['module']),
                      ('Axioms reported',' / '.join(d['axioms']) or 'None')])+
            '<h2>Output excerpt</h2><pre>'+esc(query)+'</pre><p>'+link(local(BASE/f),'TP01/'+where)+'</p>'+
            ('<p>Several records may share a declaration name. Check project, version and printed type first.</p>' if target else
            '<blockquote>This deliberately detects a placeholder. Exclude it from successful target queries.</blockquote>')+related(k))
    ids={x[0] for x in data}
    require(len(ids)==len(data),'ID collision')
    table={d[0]:d[4] for d in data}
    for i,b in table.items():
        for link_id in re.findall('href="#([^"]+)"',b):
            name_,_,section=unquote(link_id).partition('~')
            require(name_ in ids,(i,name_))
            if section:require('id="'+section+'"' in table[name_],(i,link_id,section))
    return data

def generate():
    text=read(HERE/'reader_en.html.in')
    data=model()
    db=json.dumps(data,separators=(',',':'),ensure_ascii=False).replace('<',r'\u003c')
    result=text.replace('REPLACE_TP01_DATA',db)
    require(result.count('<script>')==1 and result.count('</script>')==1,'Unsafe embed')
    return result
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    o=cli.parse_args()
    path=A/'TP01-reader.html'
    raw=generate().encode('utf-8')
    if o.write:path.write_bytes(raw)
    require(raw==path.read_bytes(),'Reader is stale. Rebuild with --write and the documented Pandoc.')
    print('Verified',path.name,'bytes',len(raw),sha256(raw).hexdigest())
