#!/usr/bin/env python3
"""Exhaustive 3-reading, 2-source tests of Disjunctions.lean.
Build each shape class by actual intersections of implication truth tables.
The theorem is checked separately by a search over policies and allowed heads.
No packages or network. Use -B to suppress Python bytecode caches.
"""
from itertools import product
from pathlib import Path
import argparse,json
from policies import bits,subset,join,check,policies,maximal,principal,union_rows,observe


def all_shapes(r):
    single=tuple(1<<j for j in range(r))
    more=tuple(v for v in range(1,1<<r) if v not in single)
    for choice in range(1<<len(more)):
        yield tuple(sorted(single+tuple(more[i] for i in bits(choice))))


def allowed_fibres(r,shape):
    """Semantics by *generation* of clauses, not by the separation formula."""
    n=1<<r
    models={(1<<n)-1}
    for body,head in product(range(n),shape):
        if body&head: continue
        cl=sum(1<<v for v in range(n) if not subset(body,v) or v&head)
        models|={m&cl for m in models}
    return models


def all_sigs(shape,r):
    """The two-source lattice is empty,a,b,ab. All compatible triples."""
    rows=sorted(allowed_fibres(r,shape))
    top=1<<((1<<r)-1)
    sigs=[]
    for ab in rows:
        choices=tuple(w for w in rows if subset(w,ab))
        for a,b in product(choices,repeat=2):
            # Policy order is checked in the driver.
            sigs.append((top,a,b,a|b,ab))
    return len(rows),sigs


def direct_bad(sigs,r,t):
    N=len(sigs[0])
    obs={x:observe(r,t,x) for x in {x for row in sigs for x in row}}
    bad=set()
    # Empty-fault is fixed throughout, so it need not enter the grouping key.
    for mask in range(2,1<<N,2):
        ids=tuple(bits(mask))
        chosen=set(tuple(row[i] for i in ids) for row in sigs)
        visible=set(tuple(obs[x] for x in s) for s in chosen)
        if len(visible)<len(chosen):
            bad.update((mask,mask|1))
    return bad


def combinatorial(ps,shape,r,t):
    bad=set()
    probes=[z for z in range(1<<r) if z.bit_count()<=t]
    for y,P in enumerate(ps):
        mx=maximal(P)
        for H in mx:
            if H==0: continue
            for labels in product(shape,repeat=len(mx)):
                eligible=set()
                for j,Q in enumerate(ps):
                    if not subset(Q,P) or not Q>>H&1: continue
                    for z in probes:
                        covered=join(principal(J) for J,l in zip(mx,labels) if subset(l,z))
                        if subset(Q,covered):
                            eligible.add(j)
                            break
                for menu in range(1,1<<len(ps)):
                    if menu>>y&1 and all(not menu>>j&1 for j in eligible):bad.add(menu)
    return bad


def run():
    r=3
    ps=policies(2)
    check(ps==(1,3,5,7,15),ps)
    result=[]
    for shape in all_shapes(r):
        n,sigs=all_sigs(shape,r)
        previous=set(range(1,32))
        counts=[]
        prices=sum(1<<i for i in (0,3,4))
        names=sum(1<<i for i in (0,1,2,4))
        t_price=t_named=3
        for t in (1,2):
            c=combinatorial(ps,shape,r,t)
            d=direct_bad(sigs,r,t)
            check(c==d,(shape,t,c^d))
            check(c<=previous,(shape,t))
            counts.append(len(previous-c))
            previous=c
            if prices not in c:t_price=min(t_price,t)
            if names not in c:t_named=min(t_named,t)
        counts.append(len(previous))
        max_w=max(x.bit_count() for x in shape)
        check(t_named==max_w,("named",shape))
        check(t_price==min(r,2*max_w),("anonymous",shape)) # here r=3, all singletons allowed
        result.append({"可额外用作结论的集合_位掩码":[x for x in shape if x.bit_count()>1],
                       "单情形合格行族数":n,"合格档案数":len(sigs),
                       "最少允许改判前提数_从0开始_菜单频数":counts,
                       "具名政策最少反向前提":t_named-1,"匿名预算最少反向前提":t_price-1})
    return result


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    result=run()
    p=Path(__file__).with_name("alternatives-results.json")
    if args.write:
        p.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:
        check(result==json.loads(p.read_text(encoding="utf-8")),"shape check mismatch")
    print("alternatives.py OK: 16 head dictionaries x 31 menus x 2 nontrivial widths")
    for i in (0,1,7,15):
        print(result[i])
