#!/usr/bin/env python3
"""TP01 · exact counts for case 741(i) by deterministic state-set transitions.
Check the number of OUTPUTS, not the number of representations. Read most-significant
digits first, with unknown carry from the suffix. See cases/741-automaton.md.
Python 3.10+, no network, no third-party packages.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse, json


def ensure(ok, w):
    if not ok:
        raise AssertionError(w)

# Operand: masks 1/2 for still belonging to the two digit sets, plus a block marker.
LEADING=-2
OUTSIDE=-1
START=(3,LEADING)
ALLDIGITS=range(4)
EMPTY=frozenset()
STARTPAIR=frozenset([(START,START,0)])


@lru_cache(None)
def operand(state,digit,now,above,last):
    mask,c=state
    mask &= (3,1,2,0)[digit]
    if c==LEADING and digit:
        if now>=0: c=now
        elif above>=0 and digit==1: c=above
        elif above>=0 and digit==2: c=2+above
        else: c=OUTSIDE
    elif c>=2:
        c=c-2 if digit<2 else OUTSIDE
    if last and mask:
        c=0 if digit==0 else 1
    if (last and c<0) or (not mask and c==OUTSIDE):
        return None
    return (mask,c)


@lru_cache(None)
def transition(pairset,d,now,above,last):
    out=set()
    for x,y,carry in pairset:
        for a,b in product(ALLDIGITS,repeat=2):
            k=4*carry+d-a-b
            if k not in (0,1) or (last and k): continue
            u=operand(x,a,now,above,last)
            v=operand(y,b,now,above,last)
            if u is not None and v is not None:
                # Addition is commutative. At the units place a self-sum needs a common color.
                if last and u[1]!=v[1]: continue
                out.add((min(u,v),max(u,v),k))
    return frozenset(out)


def exact_one(n, color):
    ensure(n>0,n)
    h=(n.bit_length()+1)//2
    where={}
    m,i=1,0
    while m<h:
        # All blocks belonging to the other color are irrelevant here.
        if i%2==color: where[m]=color
        m*=3
        i+=1
    counts=Counter({(STARTPAIR,True):1})
    largest=1
    for p in range(h-1,-1,-1):
        nd=(n>>(2*p)) & 3
        nxt=Counter()
        for (st,tight),mult in counts.items():
            for d in range((nd if tight else 3)+1):
                ns=transition(st,d,where.get(p,-1),where.get(p-1,-1),p==0)
                if ns:
                    nxt[ns,tight and d==nd]+=mult
        counts=nxt
        largest=max(largest,len(counts))
    result=0
    for (st,tight),mult in counts.items():
        if not tight and any(x[1]==color for x,y,k in st):
            result+=mult
    return result,largest


def exact(n):
    a,w=exact_one(n,0)
    b,h=exact_one(n,1)
    return [n,a,b,max(w,h)]


def naive(n):
    def color(z):
        def allowed(x,d):
            while x:
                if x%4 not in (0,d): return False
                x//=4
            return True
        if allowed(z,1) or allowed(z,2):
            return 0 if z%4==0 else 1
        j,x=0,4
        while x<=z:
            if z<10*x: return j%2
            x,j=x**3,j+1
        return -1
    colors=list(map(color,range(n)))
    return [[m for m in range(n) if any(colors[x]==colors[m-x]==i for x in range(m+1))]
            for i in range(2)]


def compute():
    base=naive(1500)
    checkpoints=list(range(1,261))+[300,511,512,638,639,640,641,960,1024,1279,1280,1281,1499]
    for n in checkpoints:
        got=exact(n)[:3]
        expected=[n,*[sum(x<n for x in rows) for rows in base]]
        ensure(got==expected,(n,got,expected))
    prior=json.loads(Path(__file__).with_name("finite-cases.json").read_text(encoding="utf-8"))
    for n,_,_,a,b in prior["741_二色_截止_两组大小_两组和集计数"]:
        ensure(exact(n)[:3]==[n,a,b], (n,a,b,exact(n)))
    rows=[]
    for k in range(7):
        m=3**k
        X=4**m
        lo=exact(X)
        hi=exact(20*X)
        peak=exact(94*X//3)
        after=exact(33*X)
        for i in (0,1):
            c=lo[1+i]
            ensure(c>=X//4,("residue",k,i))
            if k:
                y=10*4**(m//3)
                eps=2*3**m+4*y*2**m+y*y
                ensure(c<=X//4+eps,("cap",k,i))
            if i==k%2:
                miss=2**(m+3)
                ensure(hi[1+i]>=c+max(0,X-i-miss)+max(0,2*(9*X-miss)-1),("dense",k,i))
                if k>=1:
                    # Translate the dense part by 16X+i and (64X-1)/3-(1-i).
                    # In the strips from 20X to 26X, then to floor(94X/3),
                    # at most two copies of the missing-digit bound, plus endpoints.
                    extra=peak[0]-hi[0]
                    ensure(peak[1+i] >= hi[1+i]+extra-2*miss-2, ("extension",k,i))
        rows.append({"k":k,"m":m,"X":lo,"20X":hi,"floor94X3":peak,"33X":after})
    return {"数据含义":"每行列表为 N、第一色自和计数、第二色自和计数、单层最多非空状态组数。"
                      "整数精确记录，非极限证明。", "朴素检验前缀数":len(checkpoints), "数据":rows}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args=p.parse_args()
    result=compute()
    path=Path(__file__).with_name("automaton-counts.json")
    if args.write:
        path.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:
        ensure(result==json.loads(path.read_text(encoding="utf-8")),"automaton mismatch")
    for r in result["数据"]:
        k=r["k"]
        x,y,z,w=r["X"]
        t,u,v,h=r["20X"]
        r0=r['floor94X3']
        r1=r['33X']
        peak=r0[1+k%2]/r0[0]
        after=r1[1+k%2]/r1[0]
        print(k,r['m'],f'{y/x:.10f}',f'{z/x:.10f}',f'{u/t:.10f}',f'{v/t:.10f}',
              f'{peak:.10f}',f'{after:.10f}',w,h)
