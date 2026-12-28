#!/usr/bin/env python3
"""Exact public action versus full diagnoses. No coherence flag in public action.
Exhaustive truth-table tests of Public.lean and a cross-policy counterexample."""
from itertools import product
from pathlib import Path
import argparse,json
from policies import bits,subset,join,check,policies,principal,union_rows


def minima(family):
    return tuple(sorted(x for x in family if not any(subset(y,x) and y!=x for y in family)))


def probes(r):
    n=1<<r
    return [(a,z,sum(1<<v for v in range(n) if subset(a,v) and not (z&v)))
            for a in range(n) for z in range(n) if not a&z]


def grant(rowset,filterset,top):
    v=rowset & filterset
    if v==1<<top:return 1  # all positive
    if v==1:return -1      # all negative
    return 0               # abstain


def rivals(s,rowset):
    if not rowset>>s&1:return None
    return minima([s^v for v in bits(rowset) if v!=s])


def all_rows(r):
    n=1<<r
    top=n-1
    ask=probes(r)
    fingerprint={}
    lookup={}
    bounded=[set() for _ in range(r+1)]
    consistency=set()
    arbitrary=set()
    reference=set()
    for U in range(1<<n):
        answers=tuple(grant(U,f,top) for _,_,f in ask)
        rec=(rivals(0,U),rivals(top,U))
        check(fingerprint.setdefault(rec,answers)==answers,(r,U,"insufficient"))
        check(lookup.setdefault(answers,rec)==rec,(r,U,"excess"))
        # Check the hitting-set condition directly, even for absent endpoints.
        for (a,z,f),ans in zip(ask,answers):
            for s,needs,yes in ((0,rec[0],-1),(top,rec[1],1)):
                ok=(f>>s&1 and needs is not None and all((a|z)&x for x in needs))
                check(bool(ok)==(ans==yes),(r,U,a,z,s))
        for t in range(r+1):
            bounded[t].add(tuple(y for y,(a,z,f) in zip(answers,ask) if (a|z).bit_count()<=t))
        consistency.add(tuple(bool(U&f) for _,_,f in ask))
        if r<=3:
            arbitrary.add(tuple(grant(U,T,top) for T in range(1<<n)))
            reference.add(U if U&(1|1<<top) else 0)
    check(len(consistency)==1<<n,"coherence")
    check(len(fingerprint)==len(lookup)==len(bounded[-1]),"front")
    if r<=3:
        check(len(arbitrary)==len(reference)==3*(1<<(n-2))+1,"predicates")
    return {"读法数":r,"任意行集数_含空":1<<n,"带一致性报告的类别":len(consistency),
            "统一结论_反向或正向赋值共至多t项_从0起":[len(z) for z in bounded],
            "统一结论_可用任意谓词":len(arbitrary) if r<=3 else "未枚举"}


def named(r,d):
    ps=policies(d)
    points=[p for p in ps if p==principal(max(bits(p)))]
    budgets=tuple(sum(1<<f for f in range(1<<d) if f.bit_count()<=k) for k in range(d+1))
    none=(1,)
    top=(1<<r)-1
    # The complement of a proper nonempty downward family is the upward
    # set of fault states at which an alternative can appear.
    maximal=(1<<(1<<d))-1
    families=[maximal ^ p for p in ps if p!=maximal]
    rows=range(1<<top,1<<(top+1))
    ask=probes(r)
    index=[{} for _ in range(r+1)]
    confirms={}
    for u in rows:
        for t in range(r+1):
            s=tuple(grant(u,f,top) for a,z,f in ask if (a|z).bit_count()<=t)
            index[t][u]=s
        confirms[u]=tuple(grant(u,f,top) for a,z,f in ask if not z)
    cases=[none,budgets,points,ps]
    tally=[[set() for _ in range(r+1)] for case in cases]
    onlyconf=[set() for _ in cases]
    n=0
    for settings in product(families,repeat=top):
        n+=1
        packet=tuple((1<<top)+sum(1<<v for v,H in enumerate(settings) if H>>F&1)
                     for F in range(1<<d))
        for ci,case in enumerate(cases):
            sig=union_rows(packet,case)
            for t in range(r+1):
                tally[ci][t].add(tuple(index[t][x] for x in sig))
            onlyconf[ci].add(tuple(confirms[x] for x in sig))
    counts=[[len(y) for y in row] for row in tally]
    check(counts[0][0]==1 and counts[1][0]==d and counts[2][0]==counts[3][0]==len(families),
          (d,r,counts))
    return {"读法数":r,"来源数":d,"规范化行表总数":n,"政策组顺序":["无故障","匿名数量","所有单独具名","所有政策"],
            "统一答复_额外固定t项_从0起":counts,"统一答复_只确认":[len(y) for y in onlyconf]}


def example():
    def v(*xs):return sum(1<<int(x,2) for x in xs)
    A=(v('111'),v('111','000'),v('111','110'),255)
    B=(v('111'),v('111','000'),v('111','110','100'),255)
    qs=probes(3)
    for u,w in zip(A,B):
        check(all(grant(u,q,7)==grant(w,q,7) for _,_,q in qs),"principal policy")
    x=A[1]|A[2]
    y=B[1]|B[2]
    filt=next(q for a,z,q in qs if a==0 and z==2)
    check((grant(x,filt,7),grant(y,filt,7))==(-1,0),"joint policy")
    return {"单独四种情形对所有坐标赋值均同答":True,
            "至多一处失效且第二位改为否":[[format(i,'03b') for i in bits(u&filt)] for u in (x,y)]}


if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    result={"单个政策":[all_rows(r) for r in (1,2,3,4)],
            "规范化多政策":[named(r,d) for r,d in [(2,2),(2,3),(3,2)]],"合并反例":example()}
    p=Path(__file__).with_name("public-results.json")
    if args.write:
        p.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:
        check(result==json.loads(p.read_text(encoding="utf-8")),"public snapshot mismatch")
    print('public.py OK')
    print([s['统一结论_反向或正向赋值共至多t项_从0起'] for s in result['单个政策']])
    for s in result['规范化多政策']:
        print(s['读法数'],s['来源数'],s['统一答复_额外固定t项_从0起'],s['统一答复_只确认'])
