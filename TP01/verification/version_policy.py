#!/usr/bin/env python3
"""Combined test: VersionPolicy.lean versus finite public-response partitions.
r=3 d=2. Covers arbitrary examples of target dictionaries, coordinate menus
and all 31 nonempty choices of source policies. No input or outputs external.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse,json
from policies import policies,maximal,subset,principal,bits,join,check
from alternatives import allowed_fibres
from public import probes

R=3
N=1<<R
FULL=N-1
POL=policies(2)
check(POL==(1,3,5,7,15),POL)
# Ordered policy positions: no failure, <=a, <=b, anonymous 1, <=a,b.


@lru_cache(None)
def visibility(targets,localsets):
    """Trace all literal tests and all candidate signs.
    Arbitrary alternative versions reduce to the empty context for membership
    and a singleton candidate context for competitors, as checked in context.py.
    """
    q=probes(R)
    cuts=[]
    for u in targets:
        cuts.append(1<<u)
        for a,z,f in q:
            if (a|z) not in localsets:continue
            for _,_,g in q:
                if g>>u&1:
                    cuts.append(f & g & ~(1<<u))
    cuts=sorted(set(cuts))
    return tuple(sum(1<<j for j,q in enumerate(cuts) if row&q) for row in range(1<<N))


def direct(fibres,targets,localsets):
    obs=visibility(targets,localsets)
    d0=len({obs[u] for u in fibres})!=len(fibres)
    # The total-failure answer is seen only by the last policy. If its
    # trace loses information, set both other fibers to the baseline and
    # vary just this last fiber. Otherwise it can be read independently.
    # For a counterexample elsewhere choose the last fiber unrestricted.
    # This proves that the following enumeration is exhaustive over menus.
    bad=set()
    if d0:
        bad.update(range(16,32))
    for mask in range(1,8):
        if d0 and mask&3:
            # A single-source failure can be varied with other side unrestricted.
            fail=True
        elif not d0 and ((mask&3)==3 or not mask&4):
            fail=False
        else:
            fail=False
            seen={}
            for a,b in product(fibres,repeat=2):
                c=a|b
                val=(a if mask&1 else 0,b if mask&2 else 0,c if mask&4 else 0)
                key=tuple(obs[k] for k in val)
                if seen.setdefault(key,val)!=val:
                    fail=True
                    break
        if fail:
            bad.update([(mask<<1)|t for t in (0,1,16,17)])
    return bad


def explicit_all(fibres,targets,localsets):
    """Slower direct grouping over full packets as an independent check."""
    obs=visibility(targets,localsets)
    bad=set()
    for menu in range(2,32,2):
        seen={}
        for c in fibres:
            ab=[x for x in fibres if subset(x,c)]
            for a,b in product(ab,repeat=2):
                row=(a if menu&2 else 0,b if menu&4 else 0,
                     a|b if menu&8 else 0,c if menu&16 else 0)
                key=tuple(obs[k] for k in row)
                if seen.setdefault(key,row)!=row:
                    bad.update((menu,menu|1))
                    break
            if menu in bad:break
    return bad


@lru_cache(None)
def rivals(v,targets,localsets):
    """Common coordinates can all be fixed maximally. Enumerate rivals literally."""
    out=set()
    for u in targets:
        for L in localsets:
            ws=tuple(w for w in range(N) if w!=u and not ((w^v)&L)
                     and not ((w^u)&(FULL^(v^u))))
            if all(subset(v,w) for w in ws):out.add(ws)
    return tuple(out)


def screens(shape,targets,localsets):
    blockers=set()
    for i,p in enumerate(POL):
        mx=maximal(p)
        for H in mx:
            if not H:continue
            for v in range(FULL):
                if v in targets:continue
                options=rivals(v,targets,localsets)
                heads=tuple(x for x in shape if not x&v)
                for f in product(heads,repeat=len(mx)):
                    good=0
                    for j,q in enumerate(POL):
                        if not (q>>H&1 and subset(q,p)):continue
                        for ws in options:
                            # Every rival must violate an active marked implication.
                            ok=all(any(subset(F,J) and not w&h for J,h in zip(mx,f))
                                   for F in bits(q) for w in ws)
                            if ok:
                                good|=1<<j
                                break
                    blockers.add((i,good))
    return {m for m in range(1,32) if any((m>>i)&1 and not m&g for i,g in blockers)}


def compute():
    # Targets include non-uniform answers, a singleton and two complementary sets.
    candidate_sets=((0,7),(3,4),(0,),(7,),(1,),(6,),(1,3),(2,4,6))
    local_menus=tuple(tuple(l for l in range(N) if l.bit_count()<=c) for c in range(R+1))
    local_menus+=((0,1),(0,2,4),(1,4),(0,3,5),(2,))
    shapes=[tuple(x for x in range(1,N) if x.bit_count()<=w) for w in (1,2,3)]
    shapes.extend(((1,2,4,6),(1,2,4,7)))
    report=[]
    for family in shapes:
        fibres=sorted(allowed_fibres(R,family))
        fail_counts=[]
        for S in candidate_sets:
            failures=[]
            for K in local_menus:
                a=direct(fibres,S,K)
                b=screens(family,S,K)
                check(a==b,("coverage",family,S,K,a^b))
                if S==(7,) and K==(0,1):
                    check(explicit_all(fibres,S,K)==a,("direct check",family))
                failures.append(len(a))
            fail_counts.append(failures)
        report.append({"允许结论":family,"情形数":len(fibres),"不完备的政策菜单数":fail_counts})
    return {"候选答复集":candidate_sets,"允许局部核实的坐标集":local_menus,
            "各表约定":"位掩码。每张表的行对应候选集，列对应可用局部核实集合。每格为31种非空政策菜单中不完备的数目。",
            "组合判断数":len(shapes)*len(candidate_sets)*len(local_menus)*31,
            "结果":report}


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--write",action="store_true")
    args=cli.parse_args()
    res=json.loads(json.dumps(compute()))
    file=Path(__file__).with_name("version-policy-results.json")
    if args.write:
        file.write_text(json.dumps(res,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:
        check(res==json.loads(file.read_text(encoding="utf-8")),"version policy snapshot")
    print('version_policy.py OK',res['组合判断数'])
    for s in res['结果']:print(s['允许结论'],s['不完备的政策菜单数'][3])
