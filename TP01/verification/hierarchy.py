#!/usr/bin/env python3
"""TP-01. A second implementation using sets of labelled rows, not the masks
in audit.py. Enumerate two- and three-reading policies and evidence probes."""
from itertools import combinations, product
from collections import Counter
import argparse, json, math
from pathlib import Path

def subsets(labels):
    return [frozenset(xs) for r in range(len(labels)+1) for xs in combinations(labels,r)]

def require(b):
    if not b:raise AssertionError('hierarchy invariant failed')

def classify(n,d):
    F=subsets('abc'[:d])
    nonconstant=[family for family in subsets(F) if 0<len(family)<len(F)
                 and all(g in family for f in family for g in F if f<=g)]
    one=(1,)*n
    rows=[w for w in product([0,1],repeat=n) if w!=one]
    # Name each upward family by its least-cost cells (minimal by inclusion).
    def frontier(A):
        return tuple(i for i,f in enumerate(F) if f in A and not any(g<f for g in A))
    # Compile all nonempty disjoint coordinate patterns. Ignore a pattern
    # containing positive literals only: 11...1 fits it without any failure.
    queries=[]
    for using in range(1,n+1):
        for indices in combinations(range(n),using):
            for signs in product([0,1],repeat=using):
                if not signs.count(0):continue
                cells=tuple(i for i,w in enumerate(rows) if all(w[j]==b for j,b in zip(indices,signs)))
                queries.append((using, signs.count(0), cells))
    by_size=[Counter() for _ in range(n)]
    confirmations=[Counter() for _ in range(n)]
    bounded_reversal=[Counter() for _ in range(n)]
    order_iso=Counter()
    symmetric=Counter()
    form=dict()
    for union in subsets(F):
        if not union:continue
        form[union]=(frontier(union),min(map(len,union)))
    for packet in product(nonconstant,repeat=len(rows)):
        entries=[]; positive=[]; prices=[]
        # Independent meet-closure computation, one fibre per named fault.
        closure_key=[]
        for fault in F:
            X={one}|{w for w,f in zip(rows,packet) if fault in f}
            new=set(X)
            while True:
                nxt=new|{tuple(a & b for a,b in zip(v,w)) for v in new for w in new}
                if nxt==new:break
                new=nxt
            closure_key.append(tuple(sorted(new)))
        for width,negatives,cells in queries:
            A=frozenset().union(*(packet[i] for i in cells))
            fr,price=form[A]
            entries.append(fr)
            if negatives==1:positive.append(fr)
            if width==1:prices.append(price)
            # End of block is checked below by slicing known lengths.
        symmetric[tuple(prices)]+=1
        order_iso[(tuple(positive),tuple(closure_key))]+=1
        for budget in range(n):
            key=tuple(code for code,(_,z,__) in zip(entries,queries) if z<=budget+1)
            bounded_reversal[budget][key]+=1
        for j in range(n):
            length=sum(math.comb(n,k)*(2**k-1) for k in range(1,j+2))
            conf_length=sum(math.comb(n,k)*k for k in range(1,j+2))
            by_size[j][tuple(entries[:length])]+=1
            confirmations[j][tuple(positive[:conf_length])]+=1
    p=len(nonconstant)
    N=p**(2**n-1)
    require(len(symmetric)==d**n)
    require(len(order_iso)==len(set(y for _,y in order_iso))==len(confirmations[-1]))
    require(bounded_reversal[0]==confirmations[-1] and bounded_reversal[-1]==by_size[-1])
    require(len(by_size[0])==p**n and len(by_size[-1])==N)
    require(all(sum(x.values())==N for x in by_size+confirmations))
    require(all(len(y)>len(x) for x,y in zip(by_size,by_size[1:])))
    require(all(len(y)>len(x) for x,y in zip(confirmations,confirmations[1:])))
    counts=[1,len(symmetric)]+list(map(len,by_size))
    return {'读法数':n,'失效域数':d,'联合表数':N,'非常值向上封闭族数':p,
            '仅当前':1,'按数量':len(symmetric),
            '按来源_额外固定t项':list(map(len,by_size)),
            '按来源_只可确认当前答案t项':list(map(len,confirmations)),
            '至多b项改判_不限制确认项数':list(map(len,bounded_reversal)),
            '逐失效集求交闭包分类数':len(order_iso),
            '每层所需最少定长位数_任意取值':[(c-1).bit_length() for c in counts],
            '最大同类组_任意取值':[max(x.values()) for x in by_size]}

def witness(n):
    # The two packets always agree on every proper projection of the row.
    allrows=set(product([0,1],repeat=n))
    omitted=(1,)*(n-1)+(0,)
    X=allrows-{omitted}
    Y=allrows
    for coords in subsets(tuple(range(n))):
        proj=lambda W: {tuple(w[i] for i in sorted(coords)) for w in W}
        require((proj(X)==proj(Y))==(len(coords)<n))
    question=lambda W:{w[-1] for w in W if all(w[:-1])}
    require(question(X)=={1} and question(Y)=={0,1})
    return 2**n-1

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    models=[classify(2,2),classify(2,3),classify(3,2)]
    require(models[1]['按来源_额外固定t项']==[324,5832])
    out={'说明':'固定有序读法，来源有名称，初始唯一答案全为1。t由0到读法数减1。只做合成枚举。',
         '枚举':models,'区分见证核查的真子集数':{str(n):witness(n) for n in range(2,10)}}
    path=Path(__file__).with_name('hierarchy-results.json')
    text=json.dumps(out,ensure_ascii=False,indent=2)+'\n'
    if args.write:path.write_text(text,encoding='utf-8')
    else:require(text==path.read_text(encoding='utf-8'))
    print(text,end='')
    print('PASS: hierarchy')
if __name__=='__main__':main()
