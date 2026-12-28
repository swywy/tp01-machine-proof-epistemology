#!/usr/bin/env python3
"""TP01. Independent finite checks of the two cases. No network or packages.
Uses exact integer counts; none of the limits in the dossier follow from these checks.
"""
from pathlib import Path
from itertools import product
from math import factorial
import argparse
import json


def ensure(flag, witness):
    if not flag:
        raise AssertionError(witness)


def digits_set(base, first, cut):
    """All finite sums of distinct powers, starting at first, strictly less than cut."""
    out = {0}
    i = base**first
    while i < cut:
        out |= {a+i for a in out if a+i < cut}
        i *= base
    return out


def powers_sum(cut, start):
    terms = []
    for b in (3, 4):
        t = b**start
        while t < cut:
            terms.append(t)
            t *= b
    # Direct sum over the terms, an independent check on digit sets.
    x = 1
    for t in sorted(terms):
        x |= x << t
    return x & ((1 << cut)-1)


def bits(nums, cut):
    return sum(1 << i for i in set(nums) if 0 <= i < cut)


def by_pair(A, B, cut):
    mask = (1 << cut)-1
    x = bits(B, cut)
    result = 0
    for i in A:
        if 0 <= i < cut:
            result |= x << i
    return result & mask


def prefix(x, n):
    return (x & ((1 << n)-1)).bit_count()


def case125():
    n = 200000
    D = powers_sum(n, 0)
    checks = []
    for s in range(6):
        A, B = [digits_set(i, s, n) for i in (3, 4)]
        S = powers_sum(n, s)
        ensure(by_pair(A, B, n) == S, ("digit expansion",s))
        F = {a+b for a in digits_set(3, 0, 3**s)
                 for b in digits_set(4, 0, 4**s)}
        expanded = 0
        for f in F:
            expanded |= S << f
        ensure((expanded & ((1 << n) - 1)) == D, ("finite translates",s))
        ensure(0 in F and len(F) <= 4**s and S | D == D, ("inclusion",s))
        for b in list(range(1, 201))+[1000,2573,12222,30000,97131,n]:
            ensure(prefix(S,b) <= prefix(D,b) <= len(F)*prefix(S,b), (s,b))
        checks.append(dict(s=s, F=len(F), c_S=S.bit_count(), c_D=D.bit_count()))
    u=v=1
    k=m=0
    bands=[]
    for j in range(1024):
        ensure(3*v <= 4*u and 15*u <= 19*v, ("ratio", j))
        b = min(u,v)
        a = 29*b//30
        ensure((u-1)//2 + (v-1)//3 <= a, ("geometric",j))
        if b <= n:
            ensure(prefix(D,b)==prefix(D,a+1), ("gap", k, m))
            bands.append([k,m,a,b,prefix(D,b)])
        if u <= v:
            u *= 81
            v *= 64
            k+=4
            m+=3
        else:
            u *= 3
            v *= 4
            k+=1
            m+=1
    ensure(u==3**k and v==4**m, "power recursion")
    return {"截止_不含":n,"分解":checks,"递推不等式核查步数":1024,
            "已逐项核对的空档_k_m_a_b_cD":bands}


def alternating():
    # Block endpoints L_m=6m!, m>=1; residues create distinct translated densities.
    n=6*factorial(8)
    S=set(range(0,6,2))
    for m in range(1,8):
        L,R = 6*factorial(m),6*factorial(m+1)
        for j in ((0,2,4) if m%2 else (0,1,2)):
            S.update(range(L+j,R,6))
    T={x+i for x in S for i in range(3)}
    check=[]
    for m in range(1,8):
        L,R=6*factorial(m),6*factorial(m+1)
        cS=sum(x<R for x in S)
        cT=sum(x<R for x in T)
        cnt=sum(L<=x<R for x in T)
        base=(6 if m%2 else 5)*(R-L)//6
        ensure(cS==R//2 and abs(cnt-base)<=2,(m,cS,cT,cnt))
        check.append([m,R,cS,cT,cnt,base])
    other=[]
    w=0
    for j in range(14):
        b=4**j
        ensure(3*w==b-1, ("low",j))
        w+=b
        ensure(3*w==4*b-1, ("high",j))
        if j>0:
            a=2*b+1
            ensure(a<4*b and 30*a<=29*4*b, ("gap with translations",j))
        other.append([j,2*b,w,4*b])
    return {"交替块_m_R_cS_cT_本块数_理想数":check,
            "比例空档但正下密度_j_高点_计数_低点":other}


def split(n):
    x=y=0
    p=1
    while n:
        n,r=divmod(n,4)
        x+=(r & 1)*p
        y+=(r & 2)*p
        p*=4
    return x,y


def reversed_bits(b, h):
    z=0
    for _ in range(h):
        b,e=divmod(b,4)
        ensure(e in (0,1),("digit",e))
        z=2*z+e
    return z


def finite_grid():
    tests=[]
    for h in range(1,9):
        q=2**h
        n=q*q
        B1=digits_set(4,0,n)
        B2={2*x for x in B1}
        seen=set()
        ensure(len(B1)==len(B2)==q and B1 & B2=={0},h)
        for u in range(n):
            x,y=split(u)
            ensure(x+y==u and x in B1 and y in B2, ("split",u))
            seen.add((reversed_bits(x,h),reversed_bits(y//2,h)))
            if u%4==0:
                ensure(x%4==0 and y%4==0, ("zero residue",u))
            if u%4==3:
                ensure(x%4==1 and y%4==2, ("three residue",u))
        ensure(len(seen)==n,h)
        # Non-square rectangles, zero-length sides and three-color examples.
        sides=[(0,1,q),(0,q//2,q),(q//4,q//2,q),(0,0,q)]
        for p,j in product(sides,repeat=2):
            pp=(0,)+p
            jj=(0,)+j
            for i in range(3):
                cnt=sum(pp[i]<=a<pp[i+1] and jj[i]<=b<jj[i+1] for a,b in seen)
                ensure(cnt==(pp[i+1]-pp[i])*(jj[i+1]-jj[i]),(h,p,j,i))
        ensure(len({x+y for x in B1 for y in B1})==3**h,("punctures",h))
        tests.append([h,q,n,48])
    return tests


def two_color(cut):
    B1=digits_set(4,0,cut)
    B2={2*x for x in B1 if 2*x<cut}
    B=B1|B2
    A=[{i for i in B if i%4==0},{i for i in B if i%4 in (1,2)}]
    X=4
    k=0
    while X<cut:
        A[k%2].update(i for i in range(X,min(cut,10*X)) if i not in B)
        k+=1
        X=X**3
    ensure(A[0].isdisjoint(A[1]),("disjoint", cut))
    cells=[by_pair(z,z,cut) for z in A]
    ensure(by_pair(A[0]|A[1],A[0]|A[1],cut)==(1<<cut)-1,("basis",cut))
    for i,w in enumerate(cells):
        mask=bits(range(3*i,cut,4),cut)
        ensure(w & mask==mask,("residue inclusion",cut,i))
        if cut<=1280:
            check=bits((a+b for a in A[i] for b in A[i]),cut)
            ensure(check==w,("independent count",cut,i))
    if cut in (64,262144):
        m=3 if cut==64 else 9
        M=2**m
        Y=10*4**(m//3)
        for i,w in enumerate(cells):
            mixed=len(A[i]&B1)*len(A[i]&B2)
            ensure(mixed==cut//4,("dyadic",cut,i,mixed))
            ensure(w.bit_count()<=mixed+2*3**m+4*Y*M+Y*Y,("cap",cut,i))
    return [cut,*map(len,A),*(w.bit_count() for w in cells)]


def dense_segments():
    rows=[]
    # Bound the three disjoint bands independently. Do not enumerate dense self-sums.
    for k in range(4):
        m=3**k
        X=4**m
        # absolute upper bound |B intersect [0,10 X)| <= 2 * 2^(m+2).
        missing=2**(m+3)
        t=k%2
        lead=X//4
        mid=max(0,X-t-missing)
        tail=max(0,2*(9*X-missing)-1)
        rows.append(dict(k=k,X=X,fixed=t,capB=missing,min_count=lead+mid+tail,at=20*X))
    return rows


def main():
    return {"警告":"有限实例只用于检查推导，不能据此前缀判断极限。",
            "125":case125(),"125_对照":alternating(),
            "741_网格_h_边长_格数_矩形检查数":finite_grid(),
            "741_二色_截止_两组大小_两组和集计数":[two_color(n) for n in
                                      (4,64,80,640,1280,262144)],
            "741_三段解析下界_非实测计数":dense_segments()}


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    write=p.parse_args().write
    path=Path(__file__).with_name("finite-cases.json")
    result=main()
    if write:
        path.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    else:
        ensure(result==json.loads(path.read_text(encoding="utf-8")), "snapshot mismatch")
    print("finite_cases.py OK", result["741_二色_截止_两组大小_两组和集计数"][-1])
