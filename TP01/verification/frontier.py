#!/usr/bin/env python3
"""T34 — all delivery sizes. Independent finite checks under one failed source.
These are exhaustive within the stated ranges only. No human participants.
Direct checks enumerate arbitrary answer changes in a single domain. The
small lower-bound search enumerates response sets on the all-yes history."""
from retests import all_reports,must,atomic,worst
from itertools import combinations,combinations_with_replacement,product
from functools import lru_cache
from pathlib import Path
import argparse,json

def bounds(n,r):
    # r objects may remain possible if n-r fixed, jointly correct claims are due.
    a=0
    while n+a>r*(1<<a):a+=1
    b=0
    while n+1>r*(1<<b):b+=1
    c=0
    while n>r*(1<<c):c+=1
    return {"atomic_fixed":n-r+int(n==3 and r==1),"atomic_adapt":n-r,
          "binary_fixed":a,"binary_adapt":b,"extra_domain":c}

def schedule(n,r,kind):
    b=bounds(n,r)[kind]
    if kind=="atomic_fixed":
        m=n if (n==3 and r==1) else n-1 if r==1 else n
        return atomic(n,[((i+1)%m,i) for i in range(b)])
    if kind=="extra_domain":
        return [(n,sum(1<<x for x in range(n) if ((x//r)>>j)&1)) for j in range(b)]
    # Assign a free bit to each of the b queried sources, then fill spare vertices.
    # The vertex budget r is a multiplicity per possible answer string.
    free=[0] if b==1 else ([0,0] if b==2 else [1<<((d+1)%b) for d in range(b)])
    capacity=[r]*(1<<b)
    for d,w in enumerate(free):
        must(not w&(1<<d),d)
        for v in (w,w+(1<<d)):capacity[v]-=1
    must(min(capacity)>=0,"exceeded capacity")
    free.extend([v for v,c in enumerate(capacity) for _ in range(c)][:n-b])
    must(len(free)==n,(n,r,b))
    return [(d,sum(1<<x for x,v in enumerate(free) if v&(1<<d))) for d in range(b)]

def fixed_check(n,r):
    for kind in ("atomic_fixed","binary_fixed","extra_domain"):
        a=schedule(n,r,kind)
        domains=n+int(kind=="extra_domain")
        must(worst(all_reports(n,a,domains))<=r,(n,r,kind))
    return bounds(n,r)

def small_necessary(n,r,kind):
    # Enumerate scheduled binary functions and all-yes histories; fewer checks
    # than the bound suffice only if the next-to-largest size suffices.
    b=bounds(n,r)[kind]-1
    if kind=="atomic_fixed":
        ask=atomic(n,product(range(n),repeat=2))
    else:
        # Complements induce isomorphic answer words. Constants never help.
        ask=list(product(range(n),range(1,1<<(n-1))))
    tested=0
    for a in combinations_with_replacement(ask,b):
        overlap=[0]*(1<<b)
        for x in range(n):
            values=[0]
            for j,(d,s) in enumerate(a):
                if d==x:
                    values += [v|(1<<j) for v in values]
                elif s&(1<<x):
                    values=[v|(1<<j) for v in values]
            for v in values:overlap[v]+=1
        must(max(overlap)>r,(n,r,kind,a))
        tested+=1
    return tested

def online(n,kind):
    domains=n+int(kind=="extra_domain")
    asks=atomic(n,product(range(n),repeat=2)) if kind=="atomic_adapt" else list(product(range(domains),range(1,1<<(n-1))))
    # Compute a whole vector of optima for all r simultaneously.
    @lru_cache(None)
    def opt(C):
        w=len({x for x,f in C})
        best=[0 if w<=r else 999 for r in range(1,n)]
        if w==1:return tuple(best)
        seen=set()
        for d,s in asks:
            left=frozenset((x,f) for x,f in C if d==f or not ((s>>x)&1))
            right=frozenset((x,f) for x,f in C if d==f or (s>>x)&1)
            if C in (left,right) or (left,right) in seen:continue
            seen.add((left,right))
            a,b=opt(left),opt(right)
            best=[min(v,1+max(i,j)) for v,i,j in zip(best,a,b)]
        return tuple(best)
    initial=all_reports(n,[],domains)
    top=[max(vals) for vals in zip(*(opt(frozenset(s)) for s in initial.values()))]
    expect=[bounds(n,r)[kind] for r in range(1,n)]
    must(top==expect,(kind,n,top,expect))
    return top

def run():
    schedules={str(n):[fixed_check(n,r) for r in range(1,n)] for n in range(3,13)}
    lower={str(n):{k:[small_necessary(n,r,k) for r in range(1,n)] for k in ("atomic_fixed","binary_fixed")} for n in range(3,6)}
    online_cost={str(n):{k:online(n,k) for k in ("atomic_adapt","binary_adapt","extra_domain")} for n in range(3,9)}
    return {"order":"Each list reads r=1,...,n-1. Delivery = n-r true claims. One possible failed domain.",
            "fixed_constructed":schedules,"shorter_schedules_rejected":lower,"online_optimum":online_cost}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    out=run()
    dest=Path(__file__).with_name("frontier-results.json")
    if a.write:dest.write_text(json.dumps(out,indent=2)+"\n")
    else:must(json.loads(dest.read_bytes())==out,"Recheck frontier snapshot")
    print("All sizes tested for n=3..12 (fixed upper), 3..5 (shorter plans), 3..8 (adaptive optimum)")

