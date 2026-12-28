#!/usr/bin/env python3
"""Independent finite checks for the changed-scale construction.
A 1 in a row means that the corresponding local forcing step FAILS.
Brute force makes no use of the cap on the number of failures per cell.
"""
import argparse, json
from pathlib import Path
from policies import check
from menus import partitions

def capacity(n):
    # Avoid representing a universe of 2^n possible rows as 2^(2^n) menus.
    # Offsets 0 .. n denote the original row and the changes at 1 .. n.
    addresses=tuple([0]+[1<<i for i in range(n)])
    menus=[q for q in range(1,1<<n)]
    full=(1<<len(menus))-1
    cells=(1<<(n+1))-1
    good=[0]*(cells+1)
    for c in range(1,cells+1):
        values=[a for x,a in enumerate(addresses) if c>>x & 1]
        const=sum(1<<i for i in range(n)
                  if len({v>>i&1 for v in values})==1)
        good[c]=sum(1<<(q-1) for q in menus if const&q)
    def test(p):
        out=full
        for c in p:out &= good[c]
        return out
    parts=[(len(p),test(p)) for p in partitions(cells)]
    projections=[]
    for J in range(1<<n):
        p={}
        for i,v in enumerate(addresses):
            p[v&J]=p.get(v&J,0) | (1<<i)
        check(len(p)==J.bit_count()+1,(n,J))
        projections.append((len(p),test(p.values())))
    result=[]
    for r in range(1,n+1):
        P=sum(1<<(q-1) for q in menus if q.bit_count()>=r)
        m=min(k for k,t in parts if not P & ~t)
        b=min(k for k,t in projections if not P & ~t)
        check(m==(n+r-2)//(r-1) if r>1 else m==n+1,("min",n,r,m))
        check(b==n-r+2,("projection",n,r,b))
        result.append([r,m,b])
    return {"n":n,"partitions":len(parts),"threshold_costs":result}

def finite_sum_check():
    # At scales 0 and 1 inspect every possible nonnegative representation
    # of every integer in the selected forcing interval, with no formula
    # for which step is lost used to select representations.
    out=[]
    holes=[(550*100**i,1100*100**i+i+1,1000*100**i) for i in (0,1)]
    end=holes[-1][1]
    Z={x for x in range(end+1) if all(not (lo<=x<=hi) or x==c for lo,hi,c in holes)}
    for name in (None,0,1):
        A=Z if name is None else Z|{holes[name][0]}
        for j,(l,h,c) in enumerate(holes):
            avoid=[]
            for n in range(2*l,h):
                reps=sum(1 for x in range(n//2+1) if x in A and n-x in A and x!=c and n-x!=c)
                avoid.append(reps)
            check(any(avoid)==(name==j),(name,j,avoid))
            out.append([name,j,avoid])
    return out

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    opt=cli.parse_args()
    data={"direct_representations":finite_sum_check(),"capacities":[capacity(n) for n in range(1,9)]}
    f=Path(__file__).with_name("scales-results.json")
    if opt.write:f.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:check(json.loads(f.read_text(encoding="utf-8"))==data,"Snapshot differs")
    print(data["direct_representations"])
    print([c["threshold_costs"][-1] for c in data["capacities"]])
