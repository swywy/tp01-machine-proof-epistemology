#!/usr/bin/env python3
"""Compose the English report locally. Print the authored document from memory.
No browser navigation, active scripts, remote resources or uploads."""
from pathlib import Path
import re,html,json,argparse,shutil,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/'TP01'
TITLE="When Does a Machine-Checked Proof Answer the Original Question?"
def read(p):return p.read_text(encoding="utf-8")
def must(value,info):
    if not value:raise RuntimeError(str(info))
def source_map():
    refs={x['id']:x['record']['URL'] for x in map(json.loads,read(ROOT/'assets/sources.jsonl').splitlines())}
    cfg=json.loads(read(ROOT/'replay/replay-sources.json'))
    for case,data in cfg["cases"].items():
        url=data['url'].split('raw.githubusercontent.com/')[1]
        user,repo,rev,path=url.split('/',3)
        refs[case]=f"https://github.com/{user}/{repo}/blob/{rev}/{path}"
    for aux in ('lower-ledger','native741-sources'):
        db=json.loads(read(ROOT/f'replay/{aux}.json'))
        for name,item in db.items():
            if isinstance(item,dict) and item.get("url","").startswith("https://raw.githubusercontent.com/"):
                user,repo,rev,path=item['url'].split('raw.githubusercontent.com/')[1].split('/',3)
                refs[name]=f"https://github.com/{user}/{repo}/blob/{rev}/{path}"
    refs.update(json.loads(read(ROOT/'report/links.json')))
    return refs

def generate():
    links=source_map()
    def resolve(m):
        key,label=m.groups()
        base,_,part=key.partition('#')
        if base.startswith('@'):
            addr='#s'+base[1:]
        elif base.startswith('https://'):
            addr=base
        else:
            addr=links[base]
        if part:addr=addr.split('#')[0]+'#'+part
        must(addr.startswith(('https://','#s')),addr)
        return f'<a href="{html.escape(addr,quote=True)}">{label}</a>'
    docs=[]
    heads=[]
    for fp in sorted((HERE/'text').glob('*.txt')):
        for entry in re.split(r'^@@ ',read(fp),flags=re.M):
            if not entry.strip():continue
            meta,content=entry.strip().split('\n',1)
            no,tag,head,cls=meta.split('|')
            must(no==str(len(docs)+1).zfill(2),f'Order {no}')
            contents,foot=content.split('\n%% ',1)
            if no=='01':
                card=f'<section class="sheet cover" id="s{no}" lang="en-GB"><div class="content">{contents}</div><div class="coverfoot">{foot}</div></section>'
            else:
                card=f'''<section class="sheet {cls.strip()}" id="s{no}" aria-labelledby="h{no}">
<header class="top"><b>TP01 &nbsp; PHILOSOPHY OF TECHNOLOGY</b><span class="right">{tag}<span class="n">{no}</span></span></header>
<h2 id="h{no}">{head}</h2><div class="content">{contents}</div>
<footer class="bottom">{foot}</footer></section>'''
            card=re.sub(r'\[\[([^\]|]+)\|([^\]]+)\]\]',resolve,card)
            must('[[' not in card,no)
            docs.append(card)
            heads.append(head)
    document='''<!doctype html>
<html lang="en-GB"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<title>'''+TITLE+'''</title><style>'''+read(HERE/'style.css')+'''</style></head><body>
<nav class="jumpbar" aria-label="Research package"><span>TP01 &nbsp; English edition</span><a href="#s02">Contents</a><a href="../assets/TP01-reader.html">Evidence reader</a><a href="../assets/TP01-lab.html">Interactive lab</a><a href="../REPRODUCE.md">Reproduction</a></nav>
<main>'''+ '\n'.join(docs)+'''</main></body></html>
'''
    return document,heads

def render(doc,heads,opts):
    from playwright.sync_api import sync_playwright
    import fitz
    with sync_playwright() as w:
        b=w.chromium.launch(executable_path=opts.browser,headless=True)
        ctx=b.new_context(locale='en-GB',offline=True)
        p=ctx.new_page()
        req=[]
        p.on('request',lambda v:req.append(v.url))
        p.set_viewport_size({'width':1050,'height':1220})
        p.emulate_media(media='print')
        p.set_content(doc)
        p.evaluate('document.fonts.ready')
        metrics=p.evaluate("""() => Array.from(document.querySelectorAll('.sheet')).map(x=>{
            const c=x.querySelector('.content').getBoundingClientRect(), f=x.querySelector('.bottom,.coverfoot').getBoundingClientRect();
            const w=x.getBoundingClientRect();
            return {id:x.id, gap:Math.round(f.top-c.bottom),left:Math.round(c.left-w.left),head:x.querySelector('h2')?.offsetHeight||0,
                bottom:Math.round(w.bottom-f.bottom),over:[...x.querySelectorAll('*')].filter(e=>e.clientWidth&&e.scrollWidth>e.clientWidth+2).map(e=>e.tagName+':'+e.className)}
        })""")
        raw=p.pdf(prefer_css_page_size=True,print_background=True,tagged=True,outline=True)
        p.emulate_media(media='screen')
        screens=[]
        for width in (375,800,1280):
            p.set_viewport_size({'width':width,'height':900})
            screens.append([width,p.evaluate("document.body.scrollWidth-window.innerWidth")])
        b.close()
    must(not req,'Unexpected requests')
    bad=[v for v in metrics if v['gap']<9 or v['over'] or v['bottom']<24]
    print('Vertical space above footnotes in pixels:',[m['gap'] for m in metrics],flush=True)
    print('ATTENTION',bad,'screen',screens,flush=True)
    pdf=fitz.open(stream=raw,filetype='pdf')
    must(len(pdf)==len(heads),('Page count',len(pdf),len(heads)))
    pdf.set_metadata(dict(title=TITLE,subject="AI-generated proofs, the transmission of mathematical knowledge, and the identity of witnesses.",
        keywords="philosophy of technology, mathematical practice, AI, machine checking, epistemology, TP01",creator="TP01 research archive"))
    pdf.set_toc([[1,f'{i:02}  {s}',i]for i,s in enumerate(heads,1)])
    refs=[]
    for i,pg in enumerate(pdf):
        s=pg.get_text()
        must(len(s)>55 and '�' not in s,('extraction',i))
        for link in pg.get_links():
            refs.append([i+1,link.get('kind'),link.get('uri',link.get('page'))])
    result={'pages':len(heads),'measurements':metrics,'screens':screens,'links':refs}
    if opts.audit:opts.audit.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    must(opts.preview or not bad and not any(e>1 for _,e in screens),'Layout check')
    if not opts.preview:
        for page,kind,dest in refs:
            must(kind==fitz.LINK_URI and str(dest).startswith("https://") or
                 kind in (fitz.LINK_GOTO,fitz.LINK_NAMED) and isinstance(dest,int) and 0<=dest<len(pdf),('link',page,kind,dest))
        must(all(int(z)<=len(heads) for z in re.findall(r'href="#s(\d+)"',doc)),'Unresolved internal anchor')
    pdf.save(opts.pdf,garbage=4,deflate=True,deflate_fonts=True)
    print('Wrote',opts.pdf,len(heads),'pages,',len(refs),'link rectangles')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--html',type=Path)
    parser.add_argument('--pdf',type=Path)
    parser.add_argument('--audit',type=Path)
    parser.add_argument('--preview',action='store_true',help='Permit draft near margins or unfinished chapters')
    parser.add_argument('--browser',default=shutil.which('chromium'))
    opts=parser.parse_args()
    doc,heads=generate()
    if opts.html:opts.html.write_text(doc,encoding='utf-8')
    if opts.pdf:render(doc,heads,opts)
    if not (opts.pdf or opts.html):
        must(doc==read(HERE/'TP01-en.html'),'Regenerate the standalone HTML')
        print('Current',len(heads),'pages.')
