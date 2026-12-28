#!/usr/bin/env python3
"""Exact finite checks of the public answer after version pooling.
No random sampling. Python 3.10+. Symbols are NOT statements about real error rates.
"""
from itertools import product
from pathlib import Path
from functools import lru_cache
import argparse,json
from policies import bits,subset,join,check
from public import probes
from alternatives import allowed_fibres


def distance(x,y):return (x^y).bit_count()


@lru_cache(None)
def intervals(r,c,sign):
    """Every distinct common + branch-only literal filter that can affect a reply."""
    ask=probes(r)
    return tuple(sorted({local & common for a,z,local in ask if (a|z).bit_count()<=c
                         for _,_,common in ask if common>>sign&1}))


@lru_cache(None)
def individual(r,c,sign):
    """One trace for target sign. Bit 0 encodes presence. Other bits are rival probes.
    Presence is observed at full common information without adding a branch.
    Rival bits are observed with a singleton branch for the target.
    These two observations determine all pooled public responses.
    """
    fam=intervals(r,c,sign)
    rows=range(1<<r)
    mask=[(1 if i==sign else sum(1<<(j+1) for j,w in enumerate(fam) if w>>i&1))
          for i in rows]
    labels=[0]
    for z in mask:
        labels.extend([v|z for v in labels])
    return tuple(labels)


def classify(r,c,S,permitted=None):
    tabs=tuple(individual(r,c,s) for s in bits(S))
    if permitted is None:permitted=range(1<<(1<<r))
    return len({tuple(t[X] for t in tabs) for X in permitted})


def direct_small():
    # Literally enumerate all U, local facts, C, common facts and targets for r=2.
    r=2
    n=1<<r
    ask=probes(r)
    cases=0
    for c,s in product(range(3),range(n)):
        # Test each response, not only the number of classes.
        trace=individual(r,c,s)
        index={f:j for j,f in enumerate(intervals(r,c,s))}
        for U in range(1<<n):
            for a,z,local in ask:
                if (a|z).bit_count()>c:continue
                for C in range(1<<n):
                    for _,_,common in ask:
                        cases+=1
                        direct=(((U&local)|C)&common)==(1<<s)
                        predicted=False
                        if (common>>s)&1:
                            live=(((trace[U]&1) and ((local>>s)&1)) or ((C>>s)&1))
                            rival=(trace[U]>>(1+index[local&common]))&1
                            other=C&common&~(1<<s)
                            predicted=bool(live and not (rival or other))
                        check(direct==predicted,(U,s,a,z,C,common))
    return cases


def binary_codes():
    out=[]
    for r in (1,2,3,4):
        N=1<<(1<<r)
        endpoints=1|(1<<((1<<r)-1))
        counts=[classify(r,c,endpoints) for c in range(r+1)]
        required=next(i for i,x in enumerate(counts) if x==N)
        check(required==(0 if r<=3 else r//2),("threshold",r))
        tested=0
        if r<=3:
            for S in range(1,N):
                radius=max(min(distance(v,s) for s in bits(S)) for v in range(1<<r))
                want=0 if radius<=1 else radius
                for c in range(r+1):
                    observed=classify(r,c,S)==N
                    check(observed==(want<=c),("radius",r,S,c))
                    tested+=1
        out.append({"读法":r,"行集":N,"统一答案_各局部上限的等价类数":counts,
                    "最少局部项":required,"另测候选集与上限组合数":tested})
    return out


def shaped():
    r=4
    top=(1<<r)-1
    endpoints=1|(1<<top)
    out=[]
    for w in range(1,5):
        shape=tuple(h for h in range(1,top+1) if h.bit_count()<=w)
        rows=allowed_fibres(r,shape)
        counts=[classify(r,c,endpoints,rows) for c in range(3)]
        need=next(i for i,x in enumerate(counts) if x==len(rows))
        check(need==min(2,w),("named width",w))
        out.append({"读法":r,"析取至多":w,"极大情形":1,"合格行集":len(rows),
                    "等价类数_局部0至2项":counts,"最少局部项":need})
        if w==1:
            union={a|b for a in rows for b in rows}
            joint=[classify(r,c,endpoints,union) for c in range(3)]
            need=next(i for i,x in enumerate(joint) if x==len(union))
            check(need==2,"anonymous")
            out.append({"读法":r,"析取至多":w,"极大情形":2,
                        "枚举有序对数":len(rows)**2,"合格行集":len(union),
                        "等价类数_局部0至2项":joint,"最少局部项":need})
    return out


def hidden():
    r=4
    v=12 # 1100
    U=(1<<(1<<r))-1
    V=U^(1<<v)
    for c in (0,1):
        for s in (0,15):
            t=individual(r,c,s)
            check(t[U]==t[V],("should be invisible",s,c))
    local=next(q for a,z,q in probes(r) if (a,z)==(12,0))
    common=next(q for a,z,q in probes(r) if (a,z)==(0,3))
    out=[((u&local)|1)&common for u in (U,V)]
    check(out==[1|(1<<v),1],"explicit witness")
    return [[format(w,'04b') for w in bits(row)] for row in out]


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    res={"逐次直接检查的二项交互数":direct_small(),
         "完整二元档案":binary_codes(),"受限规则类":shaped(),"1100反例":hidden()}
    path=Path(__file__).with_name('context-results.json')
    if args.write:
        path.write_text(json.dumps(res,ensure_ascii=False,indent=2)+"\n",encoding='utf-8')
    else:
        check(res==json.loads(path.read_text(encoding='utf-8')),"context snapshot mismatch")
    print('context.py OK',res['逐次直接检查的二项交互数'])
    print([x['统一答案_各局部上限的等价类数'] for x in res['完整二元档案']])
    print([(v['析取至多'],v['极大情形'],v['等价类数_局部0至2项']) for v in res['受限规则类']])
