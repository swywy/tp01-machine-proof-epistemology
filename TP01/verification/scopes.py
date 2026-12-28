#!/usr/bin/env python3
"""Direct finite experiments for TP01 T8. Only synthetic tables are enumerated."""
from __future__ import annotations
from itertools import product
from pathlib import Path
import argparse
import json

def check(x,why):
    if not x: raise ValueError(why)

def geometry(r):
    n=1<<r
    rows=range(n)
    allrows=(1<<n)-1
    mask=lambda fn:sum(1<<v for v in rows if fn(v))
    # box[v][F] contains all rows agreeing with v on F
    box=[[mask(lambda x:(v&f)==(x&f)) for f in rows] for v in rows]
    return rows,allrows,box

def says(pool,g):
    return bool(pool) and (pool & ~g)==0

def classes(labels,menu,pools):
    return len({tuple(labels[i][u] for i in menu) for u in pools})

def direct(r):
    rows,allrows,box=geometry(r)
    scopes=range(1,1<<r)
    pools=range(allrows+1)
    labels={}
    verify_contexts=0
    for a in scopes:
        good=(box[0][a],box[-1][a])
        for b in range(r+1):
            common={box[x][l] for x in rows for l in rows if (l&a).bit_count()<=b}
            for c in range(-1,r+1):
                # c=-1 means no branching: the old record is the only possible version.
                local={box[x][h] for x in rows for h in rows if h.bit_count()<=max(0,c)}
                checks=set()
                for g in good:
                    for y in common:
                        if not y&g:continue
                        for z in local:
                            test=y&z
                            if not test:continue
                            checks.add((test,g,0))
                            if c>=0:checks.add((test,g,(y&g)&-(y&g)))
                # For two readings compare the two selected contexts with every context.
                if r==2 and c>=0:
                    for g in good:
                        for y in common:
                            for z in local:
                                for u in pools:
                                    for v in pools:
                                        true=says(((u&z)|v)&y,g)
                                        actual=v&y
                                        if actual&~g: predicted=False
                                        elif actual:predicted=not ((u&z&y)&~g)
                                        else:predicted=says(u&z&y,g)
                                        verify_contexts+=1
                                        check(true==predicted,"context agreement")
                mapping={}
                codes=[]
                for u in pools:
                    signature=tuple(says((u&t)|external,g) for t,g,external in checks)
                    codes.append(mapping.setdefault(signature,len(mapping)))
                labels[a,b,c]=codes
    tests=0
    for mask in range(1,1<<len(scopes)):
        menu=[a for a in scopes if mask>>(a-1)&1]
        mono=all(any((v&a) in (0,a) for a in menu) for v in rows)
        fresh=all((1<<i) in menu for i in range(r))
        check((classes(labels,[(a,r,-1) for a in menu],pools)==len(pools))==mono,"T8a")
        check((classes(labels,[(a,0,-1) for a in menu],pools[1:])==len(pools)-1)==fresh,"T8b")
        check(classes(labels,[(a,0,-1) for a in menu],pools)<len(pools),"empty vs full")
        tests+=3
        for b in range(r+1):
            cost=max(min(price(a,x,b) for a in menu) for x in rows)
            for c in range(r+1):
                direct=classes(labels,[(a,b,c) for a in menu],pools)==len(pools)
                check(direct==(c>=cost),("T8c",r,menu,b,c))
                tests+=1
    panel=(list(a for a in scopes if a.bit_count()==2) if r>1 else [1])
    def summarize(group):
        return {"允许范围":[format(i,f"0{r}b") for i in group],
                "不合并_非空档案_逐个共同重用上限":
                    [classes(labels,[(a,b,-1) for a in group],pools[1:]) for b in range(r+1)],
                "可合并_全体档案_行共同重用上限_列局部上限":
                    [[classes(labels,[(a,b,c) for a in group],pools) for c in range(r+1)]
                    for b in range(r+1)]}
    return {"读法":r,"行集数":allrows+1,"非空范围菜单":(1<<len(scopes))-1,
            "分类判断数":tests,"直接核对合并情形":verify_contexts,
            "指定菜单":[summarize(m) for m in (panel,[1],[len(rows)-1],list(scopes))]}

def price(a,x,b):
    m=a.bit_count()
    pos=(a&x).bit_count()
    minority=min(pos,m-pos)
    if m==1:return 0
    if minority==0:return max(0,m-b)
    if minority==1:return max(0,m-b-1)
    return max(minority,m-b)

def single_deletion(r):
    """Test the closed formula against actual full-vs-single-deletion answers."""
    rows,allrows,box=geometry(r)
    n=0
    for a in rows[1:]:
        good=(box[0][a],box[-1][a])
        for x in rows:
            remaining=allrows^(1<<x)
            best=[r+1]*(r+1)
            for y in rows:
                common=box[x][y]
                b=(y&a).bit_count()
                # A passing old row that is good must be the sole survivor,
                # or be the only failing row in a test with a good added version.
                for h in rows:
                    c=h.bit_count()
                    if c>=best[b]:continue
                    u=box[x][h]&common
                    v=u&remaining
                    for g in good:
                        new=common&g
                        if says(u,g)!=says(v,g) or says(u|new,g)!=says(v|new,g):
                            best[b]=c
                            break
            for b in range(r+1):
                cost=min(best[:b+1])
                check(cost==price(a,x,b),("deletion",r,a,x,b,cost,price(a,x,b)))
                n+=1
    return {"读法":r,"逐行单删比较":n,
            "只问全范围_从不能重用到全部可重用的最低局部上限":
            [max(price(len(rows)-1,x,b) for x in rows) for b in range(r+1)]}

def run():
    return {"注":"人工构造，均为行为分类或穷举判断次数，不是项目统计。",
            "全档案全菜单":[direct(r) for r in (1,2,3)],
            "单删判据":[single_deletion(r) for r in range(1,7)]}

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    result=run()
    f=Path(__file__).with_name("scopes-results.json")
    if args.write:
        f.write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    else:
        check(result==json.loads(f.read_text(encoding="utf-8")),"snapshot mismatch")
    print("PASS scopes.py",sum(x["分类判断数"] for x in result["全档案全菜单"]),
          sum(x["逐行单删比较"] for x in result["单删判据"]))
    print(result["全档案全菜单"][-1]["指定菜单"][0])
    print(result["单删判据"][-1])
