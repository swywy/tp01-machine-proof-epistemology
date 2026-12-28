#!/usr/bin/env python3
"""Headless local tests for the offline HTML. Playwright plus a local Chromium.
No remote pages, network requests, browser account or user data."""
from pathlib import Path
from itertools import product
import argparse,json,hashlib,shutil
from playwright.sync_api import sync_playwright
base=Path(__file__).resolve().parents[1]
lab=base/"assets/TP01-lab.html"
def must(ok,msg):
    if not ok:raise RuntimeError(msg)
def benchmark(p):
    errors=[]
    p.on("pageerror",lambda x:errors.append(str(x)))
    p.on("request",lambda r:errors.append('unexpected request') if not r.url.startswith('file:') else None)
    p.set_content(lab.read_text(encoding='utf-8'))
    calls=p.evaluate("""() => {
      const set=(n,v)=>{document.querySelector('input[name="'+n+'"][value="'+v+'"]').checked=true};
      const d=(id)=>document.getElementById(id);
      const lines=(id)=>Array.from(d(id).querySelectorAll('.verdict')).map(e=>e.textContent);
      const out={scope:[],object:[],review:[],prices:[],book:[]};
      for(let i=0;i<8;i++)for(const w of ['s','a','x']){
        ['n','l','u'].forEach((id,k)=>d('r'+id).checked=!!(i&(1<<k)));
        d('witness').value=w;scope();out.scope.push([i,w,lines('scopeJudgement')]);
      }
      for(const a of ['x','z'])for(const c of ['data','proof']){
        set('origin',a);set('channel',c);identity();out.object.push([a,c,lines('received')[0],d('models').children.length]);
      }
      for(let i=0;i<8;i++)for(const b of ['-','1','0']){
        [0,1,2].forEach(k=>d('v'+k).value=String(+(!!(i&(1<<k)))));
        set('again',b);review();out.review.push([i,b,Array.from(d('reviewRows').children).map(t=>t.className=='keep'),lines('decide')[0]]);
      }
      for(let n=3;n<=40;n++){d('n').value=n;prices();for(let t=1;t<n;t++){
        d('t').value=t;prices();out.prices.push([n,t,...Array.from(d('cost').children).flatMap(r=>[+r.cells[1].textContent,+r.cells[2].textContent])]);
      }}
      for(let i=0;i<10;i++)for(const op of ['drop','use','mix']){
        d('zeros').value=i;set('rule',op);choose();out.book.push([i,op,Array.from(d('left').children).map(t=>t.cells[0].textContent),d('candidates').children[0].textContent]);
      }
      return out;
    }""")
    for i,w,J in calls["scope"]:
        if i==0: must(J==["Choose a reading first"],J);continue
        sign="Yes" if i==4 else "No"
        must(J[0]==("Separate answers required" if i>4 else "Common answer “"+sign+"”"),(i,J))
        valid=i in {"s":[1],"a":[2],"x":[1,2,3]}[w]
        must(("cannot serve" not in J[1])==valid,(i,w,J))
    for i,w,m,n in calls["object"]:
        must(n==(2 if w=="proof" else 1) and m==("Use of the original is unsettled" if n==2 else ("X can be reused" if i=="x" else "Z cannot be reused")),m)
    for i,w,h,r in calls["review"]:
        vals=[(i>>j)&1 for j in range(3)]
        rows=[[int(i!=j) for j in range(3)]for i in range(3)]
        live=[]
        for truth in rows:
            wrong={k for k,y in enumerate(vals) if y!=truth[k]}
            if w!='-' and int(w)!=truth[1]:wrong.add(0)
            live.append(len(wrong)<=1)
        must(h==live,(i,w,h,live))
        eligible=[k for k,v in enumerate(h) if not v]
        want="Conflicting reports" if not any(h) else ("Can deliver "+", ".join("NGP"[j] for j in eligible) if eligible else "No common judgement available")
        must(want==r,r)
    for n,t,*b in calls["prices"]:
        r=n-t
        opt=lambda a:next(i for i in range(n+1) if r*(2**i)>=a(i))
        c,d,e=opt(lambda i:n+i),opt(lambda i:n+1),opt(lambda i:n)
        must(b==[t+int(n==3 and t==2),t,c,d,e,e],(n,t,b))
    book=json.loads((base/"TP01/verification/disclosure-results.json").read_bytes())["one_cell"]["book"]
    label=lambda o:", ".join(map(str,o["false_at"]))
    for i,m,L,show in calls["book"]:
        a=book[i]
        k,v=a["show"]
        must(label(a) in L and f"Entry {k} is {v}" in show,(i,m,L,show))
        if m=="use":must(L==[label(a)],L)
        if m=="drop":must(L==[label(o) for o in book if int(k not in o["false_at"])==v],L)
        if m=="mix":
            must(len(L)==2,L)
            for o in book:
                if label(o) in L:
                    j,q=o["show"]
                    must(f"Entry {j} is {q}" in show and int(j not in a["false_at"])==q and int(k not in o["false_at"])==v,L)
    must(not errors,errors)
    return {k:len(v) for k,v in calls.items()}
def run(a):
    sizes=[(1366,900),(390,844),(320,640)]
    with sync_playwright() as pw:
        b=pw.chromium.launch(executable_path=a.browser,headless=True)
        ctx=b.new_context(locale="en-GB",offline=True)
        p=ctx.new_page()
        result={"file":lab.name,"sha256":hashlib.sha256(lab.read_bytes()).hexdigest(),"browser":b.version,"mode":"in-memory HTML, offline, no file URL navigation",
                "cases":benchmark(p),"viewports":{}}
        for w,h in sizes:
            p=ctx.new_page()
            p.set_viewport_size({"width":w,"height":h})
            p.set_content(lab.read_text(encoding="utf-8"))
            for section in ("scope","object","trust","choice"):
                p.locator(f'button[data-panel="{section}"]').click()
                must(p.locator('#'+section).is_visible(),section)
                extra=p.evaluate("document.body.scrollWidth - window.innerWidth")
                must(extra<=1,(w,h,section,extra))
                if a.screens:
                    a.screens.mkdir(exist_ok=True,parents=True)
                    p.screenshot(path=str(a.screens/f'{w}-{section}.png'),full_page=True)
            result["viewports"][str(w)]=4
        b.close()
    return result
if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--browser",default=shutil.which("chromium"))
    cli.add_argument("--screens",type=Path)
    cli.add_argument("--save",type=Path)
    a=cli.parse_args()
    report=run(a)
    if a.save:a.save.write_text(json.dumps(report,indent=2)+"\n")
    print(report)
