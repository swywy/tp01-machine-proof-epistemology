#!/usr/bin/env python3
"""TP01. Exhaustive finite checks for Tests.lean, Python 3.10+ standard library.
Positive entries mean agreement with a reference vector. A menu is a nonempty
set of nonempty down-closed policies. Empty policies and menus add no tests.
The all-fault fiber need NOT be unconstrained in these checks.
"""
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pathlib import Path
import argparse, json


def check(flag, witness):
    if not flag: raise AssertionError(witness)


def bits(n):
    while n:
        b=n & -n
        yield b.bit_length()-1
        n-=b


def subset(a,b):
    return a & b == a


def join(seq):
    out=0
    for v in seq: out |= v
    return out


@lru_cache(None)
def policies(d):
    n=1<<d
    return tuple(P for P in range(1,1<<n)
                 if all(P>>j&1 for i in bits(P) for j in range(i) if subset(j,i)))


@lru_cache(None)
def maximal(P):
    return tuple(i for i in bits(P) if not any(j!=i and subset(i,j) for j in bits(P)))


@lru_cache(None)
def principal(i):
    return sum(1<<j for j in range(i+1) if subset(j,i))


def exact_tables(d,r):
    """Generate pointwise meet-closed fibers, testing monotonicity on covers."""
    n=1<<r
    top=1<<(n-1)
    closed=[s for s in range(top,2*top) if all(s>>(v&w)&1 for v in bits(s) for w in bits(s))]
    def build(row):
        F=len(row)
        if F==1<<d:
            yield row
            return
        required=join(row[F^(1<<bit)] for bit in bits(F))
        for s in closed:
            if subset(required,s):
                yield from build(row+(s,))
    yield from build((top,))


@lru_cache(None)
def patterns(r,t):
    # All partial patterns with at most t negative coordinates.
    n=1<<r
    return tuple(sum(1<<v for v in range(n) if v&a==a and v&z==0)
                 for a in range(n) for z in range(n) if not a&z and z.bit_count()<=t)


@lru_cache(None)
def observe(r,t,s):
    return sum(1<<j for j,m in enumerate(patterns(r,t)) if m&s)


def union_rows(tab,policies_):
    return tuple(join(tab[f] for f in bits(p)) for p in policies_)


def direct_small(sigs,r,t):
    """Partition by observation; then check whether the full signature is constant."""
    n=len(sigs[0])
    bad=[False]*(1<<n)
    obs=[tuple(observe(r,t,x) for x in row) for row in sigs]
    for menu in range(1,1<<n):
        idx=tuple(bits(menu))
        seen={}
        for row,o in zip(sigs,obs):
            key=tuple(o[i] for i in idx)
            full=tuple(row[i] for i in idx)
            if seen.setdefault(key,full)!=full:
                bad[menu]=True
                break
    return bad


def down_aggregate(arr,n):
    """Afterwards arr[M] = bitwise union of all original arr[T] with T containing M."""
    for j in range(n):
        step=1<<j
        for lo in range(0,1<<n,2*step):
            for i in range(lo,lo+step):
                arr[i]|=arr[i+step]


def direct_pairs(sigs):
    """All unordered pairs of packets for r=2, t=1. Pack each column as a bit plane."""
    n=len(sigs[0])
    allmask=(1<<n)-1
    # For two readings both full row families and observed classes fit into four bits.
    obs_values={x:observe(2,1,x) for x in range(8,16)}
    codes={x:i for i,x in enumerate(sorted(set(obs_values.values())))}
    def pack(row):
        return sum(1<<(i+n*b) for i,x in enumerate(row) for b in bits(x))
    packed=[(pack(row),pack(tuple(codes[obs_values[x]] for x in row))) for row in sigs]
    bad=[0]*(1<<n)
    for idx,(a,b) in enumerate(packed):
        for j in range(idx):
            x,y=packed[j]
            z=b^y
            z |= z>>(n*2)
            matched=allmask ^ ((z|(z>>n)) & allmask)
            w=a^x
            w |= w>>(n*2)
            diff=matched & (w|(w>>n))
            bad[matched] |= diff
    down_aggregate(bad,n)
    return [bool(v & m) for m,v in enumerate(bad)]


def criterion(d,r,t):
    """Compute coverage combinatorially. Check *every* non-cover witness for r<=3."""
    ps=policies(d)
    n=len(ps)
    allmask=(1<<n)-1
    bad=[0]*(1<<n)
    blockers=set()
    tests=0
    for y,P in enumerate(ps):
        mx=maximal(P)
        for colors in product(range(r),repeat=len(mx)):
            if len(set(colors))<=t:continue # P alone works.
            for H in mx:
                eligible=0
                for j,Q in enumerate(ps):
                    if not subset(Q,P) or not Q>>H&1:continue
                    # Test a union of principal downsets, chosen by reading color.
                    for J in combinations(range(r),t):
                        C=join(principal(a) for a,c in zip(mx,colors) if c in J)
                        if subset(Q,C):
                            eligible |= 1<<j
                            break
                blockers.add((y,eligible))
                # Construct the two tables from the lower-bound proof.
                top=(1<<r)-1
                N=[]
                for F in range(1<<d):
                    req=join(1<<c for a,c in zip(mx,colors) if subset(F,a)) if F else top
                    N.append(sum(1<<v for v in range(top+1) if subset(req,v)))
                M=N.copy()
                M[H]|=1
                for tab in (N,M):
                    check(tab[0]==1<<top,("baseline",tab))
                    for G,rows in enumerate(tab):
                        check(all(rows>>(v&w)&1 for v in bits(rows) for w in bits(rows)),("meet",tab))
                        check(all(subset(tab[F],rows) for F in bits(principal(G))),("up",tab))
                x0=union_rows(N,ps)
                x1=union_rows(M,ps)
                check(x0[y]!=x1[y],("no gap",y,H,colors))
                discovered=sum(1<<i for i in range(n) if observe(r,t,x0[i])!=observe(r,t,x1[i]))
                check(discovered==eligible,("probe mismatch",discovered,eligible))
                tests+=1
    for y,good in blockers:
        bad[allmask^good] |= 1<<y
    down_aggregate(bad,n)
    return [bool(v & m) for m,v in enumerate(bad)],tests


def check_dimension(d,r):
    ps=policies(d)
    n=len(ps)
    empirical=not (d==3 and r==3)
    out={"失效域":d,"读法":r,"非空向下政策数":n,"非空菜单数":(1<<n)-1,
         "验证方式":("全部合格档案与全部菜单" if empirical else "全部菜单与构造性见证，未穷举全部档案")}
    if empirical:
        sigs=[union_rows(tab,ps) for tab in exact_tables(d,r)]
        out["合格档案数"]=len(sigs)
    counts=[]
    unique=[]
    previous=(1<<n)-1
    for t in range(1,r):
        predicted,k=criterion(d,r,t)
        if empirical:
            observed=direct_small(sigs,r,t) if d==2 else direct_pairs(sigs)
            check(predicted==observed,("discrepancy",d,r,t))
        if t==1:
            needed=[sum(1<<ps.index(principal(h)) for h in maximal(p)) for p in ps]
            for menu in range(1,1<<n):
                fail=any(not subset(needed[j],menu) for j in bits(menu))
                check(fail==predicted[menu],("isolation",menu))
        # Directly evaluate the menu that only reports anonymous cardinal budgets.
        prices=sum(1<<i for i,p in enumerate(ps)
                   if any(p==sum(1<<f for f in range(1<<d) if f.bit_count()<=h)
                          for h in range(d+1)))
        check(predicted[prices]==(t<min(r,d)),("budget",d,r,t))
        bad=sum(predicted)
        counts.append(previous-bad)
        previous=bad
        unique.append(k)
    counts.append(previous) # t=r tests include the complete rows themselves.
    check(sum(counts)==(1<<n)-1 and min(counts)>=0,(d,r,counts))
    out["最少允许改判前提数_从0开始_菜单频数"]=counts
    out["逐构造核查见证数_按字面上限从1开始"]=unique
    return out


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    result=[]
    for d,r in ((2,2),(2,3),(3,2),(3,3)):
        row=check_dimension(d,r)
        print(row,flush=True)
        result.append(row)
    path=Path(__file__).with_name("policies-results.json")
    if args.write:
        path.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:
        check(result==json.loads(path.read_text(encoding="utf-8")),"policies snapshot mismatch")
