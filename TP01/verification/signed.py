#!/usr/bin/env python3
"""Exhaustive comparisons for signed disclosures.
Rows and question menus are bit vectors. A policy is any subset of nonempty
menus. Use exhaustive partitions only at width <= 3 and on the five real rows.
No experiments with people. No inference of density claims from these counts.
"""
import argparse, json
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from policies import check, bits, join
from menus import partitions

def majority_closed(ws):
    return all(ws >> ((x&y)|(x&z)|(y&z)) & 1 for x,y,z in combinations(bits(ws),3))

@lru_cache(None)
def columns(d):
    return [sum(1 << v for v in range(1<<d) if v >> i & 1) for i in range(d)]

@lru_cache(None)
def constant_mask(d,cell):
    return sum(1<<i for i,c in enumerate(columns(d)) if not (cell & c) or not (cell & ~c))

@lru_cache(None)
def allowed(d,mask):
    return sum(1 << (q-1) for q in range(1,1<<d) if q & mask)

def project(ws,J):
    data={}
    for x in bits(ws):
        data[x & J]=data.get(x & J,0)|(1<<x)
    return tuple(sorted(data.values()))

def universe(d):
    return (1<<((1<<d)-1))-1

def supports(d,p):
    """Directly try each choice for each menu in each cell."""
    out=universe(d)
    for cell in p:
        out &= allowed(d,constant_mask(d,cell))
    return out

def local_test(d,ws,parts):
    """At each actual row, test whether joint observations force a new bit."""
    singles=[]
    for i in range(d):
        f={}
        for c in parts[1<<i]:
            for x in bits(c):
                f[x]=constant_mask(d,c)
        singles.append(f)
    for J,p in enumerate(parts):
        if J.bit_count()<2:continue
        for c in p:
            mask=constant_mask(d,c)
            for x in bits(c):
                via_one=join(singles[j][x] for j in bits(J))
                if mask & ~via_one:
                    return [x,J,next(bits(mask & ~via_one))]
    return None

def table(d,ws):
    parts=[project(ws,J) for J in range(1<<d)]
    ok=[supports(d,p) for p in parts]
    g=None
    for J in range(1<<d):
        factor=ok[0] | join(ok[1<<i] for i in bits(J))
        check((ok[J] & factor)==factor,('monotonicity',d,ws,J))
        if factor!=ok[J]:
            g=[J,next(bits(ok[J] & ~factor))+1]
            break
    local=local_test(d,ws,parts)
    closed=majority_closed(ws)
    check((local is None)==closed,('pointwise',d,ws,local))
    check(not closed or g is None,('global',d,ws,g))
    return closed,local,g,parts,ok

def widths(d):
    n=2**(1<<d)-1
    med=glob=0
    first_global_failure=first_weak_converse=None
    for ws in range(1,n+1):
        closed,local,g,_,_=table(d,ws)
        med+=closed
        glob+=g is None
        if local is not None and g is None and first_weak_converse is None:
            first_weak_converse=[list(bits(ws)),local]
        if g is not None and first_global_failure is None:
            first_global_failure=[list(bits(ws)),g]
    return dict(width=d,tables=n,majority_and_pointwise=med,
                all_menus_factor=glob,global_but_not_local=glob-med,
                first_global_but_not_local=first_weak_converse,
                first_failure=first_global_failure)

@lru_cache(None)
def pairs_in(c):
    return sum(1 << (16*x+y) for x,y in combinations(bits(c),2))

def trial(d,ws):
    pp=[(supports(d,p),join(pairs_in(c) for c in p),p) for p in partitions(ws)]
    closed,local,g,parts,ok=table(d,ws)
    # The equivalence test counts complemented and identical columns together.
    forced=[sum(1 << (q-1) for q in range(1,1<<d)
                if all(parts[1<<j]==parts[1<<i] for j in bits(q)))
            for i in range(d)]
    def compare(P):
        good=[(b,p) for M,b,p in pp if not P & ~M]
        all_pairs=join(b for b,p in good)
        gcp=next((p for b,p in good if b==all_pairs),None)
        J=sum(1<<i for i in range(d) if forced[i] & P)
        criterion=ok[0] | join(ok[1<<i] for i in bits(J))
        expected=not P & ~criterion
        actual=gcp is not None
        check(not expected or actual,('necessity without majority',d,ws,P))
        if closed:
            check(actual==expected,('equivalence',d,ws,P))
            check(not actual or tuple(sorted(gcp))==parts[J],('canonical',d,ws,P))
        m=min(len(p) for b,p in good)
        opt=[tuple(sorted(p)) for b,p in good if len(p)==m]
        proj=min(len(parts[j]) for j in range(1<<d) if not P & ~ok[j])
        check(m<=proj,('unrestricted<=projections',d,ws,P))
        return dict(valid=len(good),coarsest=gcp,mandatory_columns=J,criterion=expected,
                    minimum=m,optimal=sorted(opt),best_projection=proj)
    return closed,len(pp),compare

def every_policy(d):
    rowsets=steps=cases=medcases=no_coarse=more_proj=strict_no_med=0
    first_proj=first_no_med=None
    for ws in range(1,1<<(1<<d)):
        med,np,go=trial(d,ws)
        rowsets+=1
        for P in range(1 << ((1<<d)-1)):
            s=go(P)
            cases+=1
            steps+=np
            medcases+=med
            no_coarse+=s["coarsest"] is None
            if not s["criterion"] and s["coarsest"] is not None:
                strict_no_med+=1
                if first_no_med is None:first_no_med=[list(bits(ws)),P]
            if med and s["minimum"]<s["best_projection"]:
                more_proj+=1
                if first_proj is None:
                    first_proj=[list(bits(ws)),P,s["minimum"],s["best_projection"]]
    return dict(width=d,tables=rowsets,policy_tables=cases,
                partition_tests=steps,majority_policy_tables=medcases,
                no_coarsest=no_coarse,majority_projection_costlier=more_proj,
                first_cost_gap=first_proj,outside_majority_criterion_not_necessary=strict_no_med,
                first_failure_of_necessity=first_no_med)

def application():
    names=["all","S","Z","B+","X"]
    # each entry is an actual truth assignment, NOT a list of available answers
    rows=[1,3,5,7,15]
    byrow=dict(zip(rows,names))
    d=4
    ws=sum(1<<x for x in rows)
    med,np,go=trial(d,ws)
    check(med and np==52,"Five actual rows")
    def decode(p):
        return None if p is None else [[byrow[x] for x in bits(c)] for c in p]
    out=[]
    for t in range(5):
        P=sum(1<<(q-1) for q in range(1,1<<d) if q.bit_count()>=d-t)
        stats=go(P)
        stats["coarsest"]=decode(stats["coarsest"])
        stats["optimal"]=[decode(p) for p in stats["optimal"]]
        out.append(dict(t=t,**stats))
    no=gap=cost=0
    ex=None
    for P in range(1<<15):
        s=go(P)
        no+=s["coarsest"] is None
        cost+=s["best_projection"]>s["minimum"]
        if s["minimum"]<s["best_projection"]:
            gap=max(gap,s["best_projection"]-s["minimum"])
            if ex is None:
                ex=dict(menus=[i+1 for i in bits(P)],minimum=s["minimum"],
                        optimum=decode(s["optimal"][0]),projection=s["best_projection"])
    return dict(columns=["U","N","G","L"],rows=byrow,thresholds=out,
                all_policies=1<<15,no_coarsest=no,extra_projection_cost=cost,
                max_difference=gap,example=ex)

def counterexamples():
    # {000,011,101,110} and all triples except 111
    even=sum(1<<x for x in (0,3,5,6))
    wide=127
    cm,lo,g,_,ok=table(3,even)
    check(not cm and g and (ok[3] & (1<<3)) and not ((ok[1]|ok[2])&(1<<3)),"even parity")
    cm2,lo2,g2,_,_=table(3,wide)
    check(not cm2 and lo2 and not g2,"seven rows")
    return {"parity":[lo,g],"all_except_111":[lo2,g2]}

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    opt=cli.parse_args()
    data=dict(counterexamples=counterexamples(),signed741=application(),
              exhaustive=[every_policy(d) for d in range(1,4)],
              single=[widths(d) for d in range(1,5)])
    data=json.loads(json.dumps(data))
    f=Path(__file__).with_name("signed-results.json")
    if opt.write:f.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:check(json.loads(f.read_text(encoding="utf-8"))==data,"Snapshot differs")
    print(data["single"])
    print([(r["t"],r["valid"],r["minimum"],len(r["optimal"]),r["best_projection"])
           for r in data["signed741"]["thresholds"]])
