#!/usr/bin/env python3
"""Build or verify the TP01 note, claim and axiom indexes. Search needs only Python."""
from __future__ import annotations
from pathlib import Path
from collections import Counter,defaultdict
import argparse, json, re, sys, hashlib
from run_checks import AXIOM_RE, ALLOWED, digest, require
import recheck_logs

ROOT=Path(__file__).resolve().parents[1]
AS=ROOT/"assets"
E=ROOT/"evidence"
OUT={'assets/claims.md','assets/contents.md'}
def load(path):
    return json.loads(path.read_bytes())
def rows(name):
    with (AS/name).open(encoding='utf-8') as f:
        for line in f:
            yield json.loads(line)
def key(row):
    return re.sub(r'\d+',lambda m: m[0].zfill(5),row['id'])
def emit(items):
    return ''.join(json.dumps(r,ensure_ascii=False,separators=(',',':'),default=str)+'\n' for r in items)
def document_index():
    import yaml
    notes=[]
    for p in ROOT.rglob('*.md'):
        path=p.relative_to(ROOT).as_posix()
        if path in OUT: continue
        body=p.read_text(encoding='utf-8')
        require(body.startswith('---\n'), 'No metadata: '+path)
        d=yaml.safe_load(body.split('---',2)[1])
        require('id' in d and 'path' not in d,path)
        title=re.search(r'^# (.+)$',body,re.M)
        require(title, 'No title: '+path)
        d.update(path=path,heading=title[1],sha256=digest(p))
        notes.append(d)
    names={r["id"] for r in notes}
    require(len(names)==len(notes),'duplicate id')
    for r in notes:
        for fld in ['depends_on','related','prerequisites']:
            require(not (set(r.get(fld,[]))-names),f'Dangling note ref {r["id"]} {fld}')
    return sorted(notes,key=key)

def inspect_log(file,version,category,expected,controls):
    path=ROOT/file
    raw=path.read_text(encoding="utf-8")
    heads=list(re.finditer(r"^# ([\w]+)(?:\.lean)?\s*$",raw,flags=re.M))
    h=0
    module=None
    actual=[]
    for m in AXIOM_RE.finditer(raw):
        name=m[1]
        while h<len(heads) and heads[h].start()<m.start():
            module=heads[h][1];h+=1
        ax=sorted({x.strip() for x in (m[2] or '').split(',') if x.strip()})
        flag=name in controls
        if flag:
            require("sorryAx" in ax and ax==sorted(controls[name]),'control '+file+' '+name)
        else:
            require(set(ax)<=ALLOWED,'axiom error '+file+' '+name)
        line=raw.count('\n',0,m.start())+1
        actual.append(dict(log=file,line=line,module=module,declaration=name,lean=version,
            mode=category,role="placeholder-control" if flag else "target",axioms=ax))
    require(len(actual)==raw.count("depends on axioms:")+raw.count("does not depend on any axioms"),file)
    require(sum(r['role']=='placeholder-control' for r in actual)==len(controls),file)
    plain=[r for r in actual if r['role']=='target']
    if isinstance(expected,int):
        require(len(plain)==expected,file)
    else:
        require([(r['declaration'],r['axioms']) for r in plain]==list(expected.items()),file)
    return actual

def axiom_index():
    result=[]
    verified=recheck_logs.run()
    require(verified==load(E/'427-rechecked.json'),'Saved 4.27.0 summary mismatch')
    for rep in verified['reports']:
        f=rep['log']
        tag=Path(f).stem
        if f.startswith('evidence/public/'):
            kind='public-'+load((ROOT/f).with_suffix('.json'))['part']
        elif tag=='extensions-core':
            kind='earlier-subset'
        elif tag=='literal-april':
            kind='repaired-source'
        elif tag in ('lean-axioms','consult','disclosure'):
            kind='standalone'
        else:kind=tag
        result.extend(inspect_log(f,'4.27.0',kind,rep['queries'],{}))
    for tag,fld in [('26-controls','expected_failures'),('26-registry','expected_placeholder')]:
        result.extend(inspect_log('evidence/'+tag+'.txt','4.27.0',tag,0,load(E/(tag+'.json'))[fld]))
    for p in sorted((E/'native741').glob('*.txt')):
        saved=load(p.with_suffix('.json'))
        require('version 4.33.1,' in saved['lean'],p.name)
        c=saved.get('control_not_counted')
        ctrl={c['name']:[x.strip() for x in c['reported'].split(',')]} if c else {}
        result.extend(inspect_log(p.relative_to(ROOT).as_posix(),'4.33.1','native-'+p.stem,
            saved['inspected_targets'],ctrl))
    for folder in ('control','paired','order'):
        for p in sorted((E/'native741'/folder).glob('*.txt')):
            receipt=load(p.with_suffix('.json'))
            require('version 4.33.1,' in receipt['lean'] and digest(p)==receipt['log_sha256'],p.name)
            text=p.read_text(encoding='utf-8')
            if p.stem=='switched':
                require(receipt['exit_code']==1 and 'Application type mismatch' in text and not AXIOM_RE.search(text),'Bad negative control')
                continue
            if p.stem=='support':
                groups=receipt['modules']
                require(list(groups)==re.findall(r'^# (\w+)$',text,re.M),'Module order')
                rows=inspect_log(p.relative_to(ROOT).as_posix(),'4.33.1','paired-support',receipt['queries'],{})
                for k,info in groups.items():
                    want=info['inspected_targets']
                    require([(x['declaration'],x['axioms']) for x in rows if x['module']==k]==list(want.items()),'Support: '+k)
            else:
                rows=inspect_log(p.relative_to(ROOT).as_posix(),'4.33.1',folder+'-'+p.stem,receipt["inspected_targets"],{})
            result.extend(rows)
    return result

def build():
    notes=document_index()
    proofs=axiom_index()
    map_notes={r['id']:r for r in notes}
    map_sources={r['id']:r for r in rows('sources.jsonl')}
    links=defaultdict(list)
    for row in proofs:
        links[row['log'],row['declaration']].append(row)
    cards=list(rows('claims.jsonl'))
    require(len({c["id"] for c in cards})==len(cards),'duplicate claim')
    plain=[r for r in proofs if r['role']=='target']
    summary=Counter(r['lean'] for r in plain)
    intro='''---
id: TP01-CLAIMS
type: claim-map
language: zh-CN
---

# 哪些判断可以复查

每条判断分开列出依据与适用范围。声明的链接指向保存的 Lean 输出，行数从 1 开始。公理表只能支持其中的形式部分。规范主张、文献解读和思想实验另看对应段落。文献键可在[书目](sources.md)中检索。

'''
    body=[intro]
    for c in cards:
        body+=['## '+c['id']+'　'+c['kind']+'\n\n', c['claim']+'\n\n','**范围**　'+c['limit']+'\n\n']
        require(c['notes'],c['id'])
        body+=['**论证**　'+'、'.join(f"[{k}](../{map_notes[k]['path']})" for k in c['notes'])+'\n\n']
        if c['sources']:
            require(set(c['sources'])<=map_sources.keys(),c['id'])
            body+=['**文献**　'+'、'.join('`'+k+'`' for k in c['sources'])+'\n\n']
        if c['evidence']:
            for f in c['evidence']:require((ROOT/f).is_file(),f)
            body+=['**材料**　'+'、'.join(f'[{Path(f).name}](../{f})' for f in c['evidence'])+'\n\n']
        for q in c['queries']:
            log,name=q['log'],q['declaration']
            matched=links[log,name]
            require(matched,'Missing declaration '+log+' '+name)
            for r in matched:
                require(r['role']==q.get('role','target'),'Role mismatch in '+c['id'])
                flag='占位对照' if r['role']!='target' else r['lean']
                body.append(f"- [`{name}`](../{log})　{flag}　{Path(log).stem} 第 {r['line']} 行\n")
        if c['queries']:body.append('\n')
    overview=['''---
id: TP01-CONTENTS
type: navigation
language: zh-CN
---

# 研究档案导览

[判断与证据](claims.md)　·　[核读书目](sources.md)　·　[查表实验](TP01-lab.html)

''']
    overview.append(f"下列正文 {len(notes)} 篇，判断 {len(cards)} 条。另有 {len(plain):,} 次目标查询（"+
        '、'.join(f"Lean {v} 为 {n:,} 次" for v,n in sorted(summary.items()))+
        f"），{len(proofs)-len(plain)} 次占位对照另列。计数包含早期子集、跨文件同名和重复检查，不能解释为独立定理数或独立证据数。\n\n")
    overview.append("逐项机器索引见 [notes.jsonl](notes.jsonl)、[claims.jsonl](claims.jsonl) 和 [proofs.jsonl](proofs.jsonl)。用途、限制和检索指令见[复核说明](../REPRODUCE.md)。\n\n")
    for folder,title in [('','起点'),('argument','哲学论证与检验'),('cases','原题、出处与对象'),('method','模型、命题与证明'),('assets','文献')]:
        overview.append('## '+title+'\n\n')
        for r in notes:
            if str(Path(r['path']).parent) != (folder or '.'): continue
            overview.append(f"- [{r['id']}　{r['heading']}](../{r['path']})\n")
        overview.append('\n')
    return {'notes.jsonl':emit(notes),'proofs.jsonl':emit(proofs),'claims.md':''.join(body).rstrip()+'\n',
            'contents.md':''.join(overview).rstrip()+'\n'}

def search(word):
    term=word.casefold()
    for file in ('claims.jsonl','notes.jsonl','sources.jsonl','proofs.jsonl'):
        for r in rows(file):
            if term not in json.dumps(r,ensure_ascii=False).casefold():continue
            if 'declaration' in r:
                print(r['role'],r['lean'],r['log']+':'+str(r['line']),r['declaration'],r['axioms'])
            elif 'claim' in r:
                print(r['id'],r['claim'],r['limit'])
            elif 'heading' in r:print(r['id'],r['path'],r['heading'])
            else:print(r['id'],r['record']['title'])

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument('--find')
    mode.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    if opt.find:
        search(opt.find)
    else:
        for name,body in build().items():
            if opt.write:(AS/name).write_bytes(body.encode('utf-8'))
            require((AS/name).read_bytes()==body.encode('utf-8'),'index mismatch '+name)
            print("OK", name, len(body.splitlines()), "lines")
