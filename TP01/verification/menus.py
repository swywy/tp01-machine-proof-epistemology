#!/usr/bin/env python3
"""Single-choice disclosures under allowed exclusions, no empirical frequencies.
Full search on <=3 actions and every family of distinct action sets, plus #741.
The #741 input comes from the separate mathematical analysis in the case files.
"""
from functools import lru_cache, reduce
from operator import and_
from pathlib import Path
import argparse, json
from policies import check, bits, policies

@lru_cache(None)
def partitions(mask):
    if not mask: return ((),)
    first=mask&-mask
    rest=mask ^ first
    out=[]
    for p in partitions(rest):
        out.append((first,)+p)
        for i in range(len(p)):
            out.append((p[i]|first,) + p[:i]+p[i+1:])
    return tuple(out)

def unequal(mask):
    return mask & (mask-1)

def literal(cell, ds, k):
    """Try every answer, including a mandatory 'none' exactly on exhaustion."""
    for d in ds:
        usable=[x & ~d for x in bits(cell)]
        if all(not u for u in usable):continue
        if not any(all(v>>i&1 for v in usable) for i in range(k)):return False
    return True

def cell_criterion(cell,P):
    common=reduce(and_,bits(cell))
    return not unequal(cell) or not P>>common&1

def enough(cell_valid,rows):
    return [p for p in partitions(rows) if all(cell_valid[b] for b in p)]

def coarsest(view):
    # Independent literal test. For each x, union every class that any good view
    # lets x share. A candidate is greatest iff it contains all those pairs.
    near={}
    for p in view:
        for b in p:
            for x in bits(b):
                near[x]=near.get(x,0)|b
    successes=[p for p in view if all(all(near[x]&~b==0 for x in bits(b)) for b in p)]
    check(len(successes)<=1,"coarsest must be unique")
    return successes

def neighbors(rows,valid):
    return all(valid[sum(1<<y for y in bits(rows) if valid[1<<x|1<<y])]
               for x in bits(rows))

def full_search():
    summary=[]
    for k in (1,2,3):
        tables=0
        split=0
        checks=0
        has=0
        policies_tested=(0,)+policies(k)
        for P in policies_tested:
            allowed=tuple(bits(P))
            good={c:literal(c,allowed,k) for c in range(1,1<<(1<<k))}
            for c,v in good.items():check(v==cell_criterion(c,P),("cell",k,c,P))
            for rows in good:
                tables+=1
                views=enough(good,rows)
                checks+=len(partitions(rows))
                first=coarsest(views)
                check(bool(first)==neighbors(rows,good),("views",k,rows,P))
                has+=bool(first)
                size=min(map(len,views))
                split+=int(sum(len(p)==size for p in views)>1)
        summary.append(dict(actions=k,policies=len(policies_tested),tables=tables,
                            partitions=checks,has_coarsest=has,multiple_min_size=split))
    return summary

def specialize(with_upper):
    labels='UNGL' if with_upper else 'NGL'
    profiles={'all':'','S':'N','Z':'G','B+':'NG','X':'NGL'}
    source={sum(1<<i for i,a in enumerate(labels) if a in role or a=='U'):name
            for name,role in profiles.items()}
    check(len(source)==5,source)
    rows=sum(1<<v for v in source)
    cells={b for p in partitions(rows) for b in p}
    result=[]
    def show(p):
        return [[source[t] for t in bits(b)] for b in p]
    for t in range(len(labels)+1):
        ds=[d for d in range(1<<len(labels)) if d.bit_count()<=t]
        valid={b:literal(b,ds,len(labels)) for b in cells}
        for b in cells:
            check(valid[b]==cell_criterion(b,sum(1<<d for d in ds)),("role cell",b,t))
        good=enough(valid,rows)
        first=coarsest(good)
        check(bool(first)==neighbors(rows,valid),("role views",t))
        size=min(map(len,good))
        opts=[show(p) for p in good if len(p)==size]
        result.append(dict(t=t,admissible=len(good),minimum=size,
                           coarsest=show(first[0]) if first else None,
                           all_minimum=opts))
    expect=([1,3,4,5,5],[True,False,True,True,True]) if with_upper else (
            [3,4,5,5],[False,True,True,True])
    check([r["minimum"] for r in result]==expect[0],result)
    check([bool(r["coarsest"]) for r in result]==expect[1],result)
    return {"labels":labels,"action_sets":{n:('U' if with_upper else '')+s
                                                for n,s in profiles.items()},
            "partitions":len(partitions(rows)),"policies":result}

def pattern():
    """Arbitrary sets of exceptional budgets via disjoint triples."""
    out=[]
    for mask in range(1,1<<6):
        start=0
        rows=[]
        for j in bits(mask):
            core=((1<<j)-1)<<start
            a=1<<(start+j)
            rows.extend((core|a,core|a|(2*a),core|(2*a)))
            start+=j+2
        fail=0
        for t in range(8):
            near=[[b for b in rows if a==b or (a&b).bit_count()>t] for a in rows]
            if not all(len(v)==1 or reduce(and_,v).bit_count()>t for v in near):
                fail|=1<<t
        check(fail==mask,(mask,fail))
        out.append([list(bits(mask)),len(rows),start])
    return {"tested_failure_sets":len(out),"max_profiles":max(a[1] for a in out),
            "max_actions":max(a[2] for a in out)}

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    opt=cli.parse_args()
    data={"full_search":full_search(),"741_four":specialize(True),
          "741_three":specialize(False),"disjoint_examples":pattern()}
    f=Path(__file__).with_name("menus-results.json")
    if opt.write:f.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:check(json.loads(f.read_text(encoding="utf-8"))==data,"Snapshot differs")
    print(data["full_search"])
    print([(r['t'],r['admissible'],r['minimum'],len(r['all_minimum']))
           for r in data['741_four']['policies']])
