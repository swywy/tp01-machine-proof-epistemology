#!/usr/bin/env python3
"""Test only our offline reader, loaded in memory. Never navigate to a web or file URL."""
import argparse,hashlib,shutil,json
from pathlib import Path
from playwright.sync_api import sync_playwright
from index_en import digest,require
ROOT=Path(__file__).resolve().parents[1]
html=ROOT/'assets/TP01-reader.html'

def verify(o):
    report=dict(file=html.name,sha256=digest(html),rendering="in-memory offline, local assets only",layout={})
    if o.screens:o.screens.mkdir(exist_ok=True,parents=True)
    with sync_playwright() as pw:
        b=pw.chromium.launch(executable_path=o.browser,headless=True)
        report['browser']=b.version
        s=b.new_context(offline=True,locale='en-GB',viewport={'width':1366,'height':900})
        p=s.new_page()
        p.set_default_timeout(6500)
        errors=[]
        p.on('pageerror',lambda e:errors.append(str(e)))
        p.on('request',lambda r:errors.append('request '+r.url))
        p.set_content(html.read_text(encoding='utf-8'))
        require(not errors,errors)
        stats=p.evaluate(r"""() => {
         let errors=[], internal=0, math=0;
         for(const a of document.querySelectorAll('#jump a'))if(!byId.has(a.hash.slice(1)))errors.push(a.hash);
         const mode={};
         for(const [id,d] of byId) {
           mode[d[1]]=(mode[d[1]]||0)+1;
           const f=document.createElement('template');f.innerHTML=d[4];
           if(!f.content.querySelector('h1'))errors.push(id+' lacks a title');
           for(const a of f.content.querySelectorAll('a')){
             const v=a.getAttribute('href');
             if(v.startsWith('#')){
               internal++;
               if(!byId.has(v.slice(1).split('~')[0]))errors.push(id+' '+v);
             }
             else if(!/^(https?:\/\/|\.\.\/)/.test(v))errors.push(id+' '+v);
           }
           math+=f.content.querySelectorAll('math').length;
         }
         return {mode,internal,math,errors};
        }""")
        require(not stats.pop("errors"),"Broken cross reference")
        require(stats['mode']['Declaration']==2810 and stats['mode']['Claim']==36 and stats['mode']['Source']==95,stats)
        report.update(stats)
        def snap(k):
            if o.screens:p.screenshot(path=str(o.screens/(k+'.png')))
        snap('home')
        p.fill('#q','named_separation')
        p.select_option('#type',label='Declaration · 2810')
        matches=p.locator('#results a')
        require(matches.count()>=2 and 'named_separation' in matches.first.inner_text(),'search results')
        report['matched_named_separation']=matches.count()
        matches.first.click()
        p.wait_for_selector('#article pre')
        require('named_separation' in p.inner_text('#article pre'),'proof follow')
        p.locator('#article a[href="#TP01-K31"]').first.click()
        p.wait_for_function("() => current==='TP01-K31'")
        require('A₀' in p.inner_text('#article'),'backlink to claim')
        snap('case')
        p.click('#reset')
        require(p.locator('#results a').count()==40,'reset')
        p.click('#more')
        require(p.locator('#results a').count()==80,'pagination')
        for word in ('sorryAx Placeholder control','Gács','TP01-T39','CounterexampleA','technological mediation','lower density'):
            p.fill('#q',word)
            require(matches.count()>0,word)
        p.fill('#q','__test_nomatch_TP01__')
        require(matches.count()==0,'No matches expected')
        p.click('#reset')
        for w,h in [(1366,900),(730,900),(375,810),(320,640)]:
            p.set_viewport_size(dict(width=w,height=h))
            data=p.evaluate("""async()=>{
              const failed=[];
              let count=0;
              const units=docs.filter(d=>d[1]!=='Declaration'||['Q1','Q2810'].includes(d[0]));
              for(const d of units){
                if(d[1]==='Guide' && d[0]==='TP01-SOURCES' && innerWidth===730)await document.fonts.ready;
                readItem(d[0],false);
                const diff=document.documentElement.scrollWidth-innerWidth;
                if(diff>1)failed.push([d[0],diff]);
                count++;
              }
              readItem('TP01-C741-X',false);
              scrollTo(0,0);
              return {count,failed};
            }""")
            require(not data['failed'],(w,data))
            report['layout'][str(w)]=data['count']
            snap('x'+str(w))
            if w<900:
                p.click('#mobile')
                require(p.is_visible('#results'),'mobile menu')
                p.fill('#q','TP01-K34')
                p.locator('#results a[href="#TP01-K34"]').first.click()
                p.wait_for_function("() => current==='TP01-K34'")
                require(not p.is_visible('#results'),'collapse after selection')
                p.fill('#q','')
        require(not errors,errors)
        report.update(network_requests=0,page_errors=0)
        b.close()
    return report
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--browser',default=shutil.which('chromium'))
    cli.add_argument('--save',type=Path)
    cli.add_argument('--screens',type=Path)
    opt=cli.parse_args()
    r=verify(opt)
    if opt.save:opt.save.write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(r)
