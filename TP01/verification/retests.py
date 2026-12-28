#!/usr/bin/env python3
"""T33/T34: compare exact decisions with a choice of one true predicate.
No human observations. An extra bit is one binary assessment by a specified source.
The faulty source may answer either way on *each* assessment, including repeats.
No random sampling. The n=3 instance reads (N,G,not-L) in that order."""
from itertools import combinations,product
from collections import defaultdict,Counter
from functools import lru_cache
from pathlib import Path
import argparse,json

def must(test,item):
    if not test:raise AssertionError(item)

def all_reports(n,extra,domains):
    # q=(index of the source, mask of rows where the truth is "yes")
    full=(1<<n)-1
    questions=[(i,full^(1<<i)) for i in range(n)]+list(extra)
    obs=defaultdict(set)
    for x in range(n):
        good=sum(((s>>x)&1)<<i for i,(d,s) in enumerate(questions))
        for f in range(domains+1): # last means no faulty source at all
            flips=[1<<i for i,(d,s) in enumerate(questions) if d==f]
            for b in product([0,1],repeat=len(flips)):
                o=good^sum(k*t for k,t in zip(flips,b))
                obs[o].add((x,f))
    return obs

def worst(obs):
    return max(len({x for x,f in p}) for p in obs.values())

def atomic(n,review):
    return [(d,((1<<n)-1)^(1<<i)) for d,i in review]

def fixed(n):
    # Full schedules for n=3 and n=4, then search up to the proposed optimum.
    pairs=[(d,i) for d in range(n) for i in range(n) if d!=i]
    limit=len(pairs) if n<=4 else n-1
    rows=[]
    for b in range(limit+1):
        totals=Counter()
        for a in combinations(pairs,b):
            obs=all_reports(n,atomic(n,a),n)
            w=worst(obs)
            one=w<n
            full=w==1
            cover=all(any(d!=x and d!=z and i in (x,z) for d,i in a)
                      for x,z in combinations(range(n),2))
            must(one==bool(a) and full==cover,(n,a,w))
            totals.update({"tested":1,"one":int(one),"exact":int(full)})
        rows.append({"cost":b,**totals})
    best=min(d["cost"] for d in rows if d["exact"])
    must(best==(3 if n==3 else n-1),n)
    # Even if check #1 is stored three times by its own source.
    must(worst(all_reports(n,atomic(n,[(0,0)]*3),n))==n,"echo")
    return {"states":n,"min_exact":best,"tested":sum(v["tested"] for v in rows),
      "all_sizes":limit==len(pairs),"counts":rows}

def adaptive(n,kind,track=False):
    # Candidate pairs are retained even if some have the same x.
    # Simultaneously choose a next source d and a deterministic truth function s.
    domains=n+int(kind=="new")
    if kind=="atomic":
        asks=atomic(n,product(range(n),repeat=2))
    else:
        # A predicate and its complement induce the same split. Keep one.
        asks=list(product(range(domains),range(1,1<<(n-1))))
    observations=all_reports(n,[],domains)
    memo={}
    @lru_cache(None)
    def solve(C):
        if len({x for x,f in C})==1:return 0
        best=10**6
        for d,s in asks:
            sides=[frozenset((x,f) for x,f in C if f==d or ((s>>x)&1)==bit)
                   for bit in (0,1)]
            # A question allowing the old candidate set to survive unchanged
            # cannot improve worst-case depth. The unreliable source is unrestricted.
            if any(S==C for S in sides):continue
            cost=1+max(solve(S) for S in sides)
            if cost<best:
                best=cost;memo[C]=(d,s,sides)
        must(best<10**6,(n,kind,C))
        return best
    def tree(C):
        if C not in memo:return {"object":next(iter(C))[0]}
        d,s,sides=memo[C]
        return {"source":d,"yes_on_states":[i for i in range(n) if s&(1<<i)],
                "no":tree(sides[0]),"yes":tree(sides[1])}
    depths={format(r,'0%db'%n)[::-1]:solve(frozenset(C)) for r,C in observations.items()}
    cap=max(depths.values())
    expect={"atomic":n-1,"any":n.bit_length(),"new":(n-1).bit_length()}[kind]
    must(cap==expect,(n,kind,cap,expect))
    out={"worst":cap,"initial_words":len(observations),"dynamic_states":solve.cache_info().currsize}
    if track:
        out["plan"]={format(r,'0%db'%n)[::-1]:tree(frozenset(C)) for r,C in sorted(observations.items())}
    return out

def fixed_binary(n):
    # Explicit truth table, *not* an assertion that each question costs
    # the same mathematical effort as a simple density assertion.
    b=0
    while n+b > 1<<b:b+=1
    must(b<=n and b>=3,(n,b))
    starts=[1<<((i+1)%b) for i in range(b)]
    occupied=set(starts)|{v|(1<<i) for i,v in enumerate(starts)}
    must(len(occupied)==2*b,"disjoint")
    words=starts+[i for i in range(1<<b) if i not in occupied][:n-b]
    must(len(words)==n,(n,b))
    masks=[sum(1<<x for x,row in enumerate(words) if (row>>d)&1) for d in range(b)]
    extra=list(enumerate(masks))
    # Independent pair test: every pair must differ at a third source.
    must(all(any(d not in (x,z) and ((s>>x)^(s>>z))&1 for d,s in extra)
             for x,z in combinations(range(n),2)),(b,n))
    if n<=12:must(worst(all_reports(n,extra,n))==1,("binary plan",n))
    return b

def lower_binary(n):
    # Direct enumeration of *all* schedules, ignoring order and truth-preserving
    # repeats, only for small n. Constant assessments do not restrict any state.
    asks=list(product(range(n),range(1,1<<(n-1))))
    pairs=list(combinations(range(n),2))
    target=(1<<len(pairs))-1
    covers={0}
    for d,s in asks:
        mask=sum(1<<i for i,(x,z) in enumerate(pairs)
                 if d not in (x,z) and ((s>>x)^(s>>z))&1)
        covers.add(mask)
    reached={0}
    data=[1]
    while target not in reached:
        new={a|b for a in reached for b in covers}
        must(new!=reached,"no complete schedule")
        reached=new
        data.append(len(reached))
    must(len(data)-1==fixed_binary(n),"binary minimum mismatch")
    return {"states":n,"min_exact":len(data)-1,"coverage_masks":data}

def run():
    schedules=[fixed(n) for n in range(3,6)]
    binary=[lower_binary(n) for n in range(3,7)]
    adapt={str(n):{k:adaptive(n,k,n==3 and k=="atomic")
           for k in ("atomic","any","new")} for n in range(3,9)}
    capacity=[fixed_binary(n) for n in range(3,129)]
    return {"scope":"Derivations under a stipulated one-source policy. No human data.",
      "example741":{"order":["N","G","not L"],"rows":["Z","S","X"],
                   "truth":["011","101","110"]},
      "fixed_atomic":schedules,"fixed_binary_small":binary,"adaptive":adapt,
      "binary_constructions_n_3_to_128":capacity}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    r=run();path=Path(__file__).with_name("retests-results.json")
    if a.write:path.write_text(json.dumps(r,indent=2,ensure_ascii=False)+"\n")
    else:must(json.loads(path.read_bytes())==r,"Snapshot differs")
    print("Fixed schedules",sum(v["tested"] for v in r["fixed_atomic"]))
    print("Adaptive depths",[[d["worst"] for d in row.values()] for row in r["adaptive"].values()])

