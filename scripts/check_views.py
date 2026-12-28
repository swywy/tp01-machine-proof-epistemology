#!/usr/bin/env python3
"""Open every reader entry at four widths in an offline Chromium process.

The test measures horizontal page overflow. A mathematical formula or a proof
listing may intentionally scroll within its own container. It does not test
the natural-language interpretation of any text.
"""
from pathlib import Path
import argparse
import json
import shutil
import sys

sys.dont_write_bytecode=True
from alignment import R, Z, digest, need, read
from playwright.sync_api import sync_playwright


def measure(path, browser):
    ctx=browser.new_context(offline=True,locale='en-GB' if path.parent.parent==R else 'zh-CN')
    page=ctx.new_page()
    errors=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.on('request',lambda r:errors.append('Unexpected request'))
    page.set_content(read(path))
    result={'file':path.relative_to(R).as_posix(),'sha256':digest(path),'widths':{}}
    for w,h in [(1366,900),(730,900),(375,810),(320,640)]:
        page.set_viewport_size({'width':w,'height':h})
        stats=page.evaluate("""async () => {
            const seen=new Set(), bad=[];
            await document.fonts.ready;
            for (const row of docs){
                readItem(row[0],false);
                const title=document.querySelector('#article h1');
                const excess=document.documentElement.scrollWidth-innerWidth;
                if(current!==row[0]||!title||!title.textContent.trim()||
                   title.getBoundingClientRect().height<=0||excess>1)
                    bad.push([row[0],excess]);
                seen.add(current);
            }
            return {read:seen.size,bad};
        }""")
        need(stats['read']==3002 and not stats['bad'],(result['file'],w,stats))
        need(not errors,errors)
        result['widths'][str(w)]=stats['read']
        print(result['file'],w,stats['read'],flush=True)
    ctx.close()
    return result


def check(write,exe):
    with sync_playwright() as pw:
        browser=pw.chromium.launch(executable_path=exe,headless=True)
        report={'browser':browser.version,'mode':'In memory, offline. Entry ID, title and horizontal page overflow.',
                'results':[measure(root/'assets/TP01-reader.html',browser) for root in (R,Z)]}
        browser.close()
    path=R/'audit/all-views.json'
    if write:
        path.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    expected=json.loads(path.read_bytes())
    need(report['results']==expected['results'],'Layout records differ')
    print('PASS.',report['browser'],'(reference',expected['browser']+')')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='For a separately reviewed edition only')
    cli.add_argument('--browser',default=shutil.which('chromium'))
    args=cli.parse_args()
    check(args.write,args.browser)
