#!/usr/bin/env python3
"""T36–37. Independent exhaustive decoding of simultaneous-message certificates.

Integer masks encode authorization lists. Message IDs are chain indices.
The fixed certificates need no optimizer. The lower bounds use the proved
component/chain argument; small alternative checks are labelled below.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
import argparse, json

ROOT=Path(__file__).resolve().parent
def check(value,name):
    if not value:raise RuntimeError(name)

def certify(k, partition):
    all_items=(1<<k)-1
    ids={}
    for i,chain in enumerate(partition):
        check(chain,'empty class')
        for j,x in enumerate(chain):
            check(0<x<=all_items and x not in ids,'duplicate or out of range')
            ids[x]=i
            if j:check(chain[j-1]&x==chain[j-1],'incomparable menus')
    check(len(ids)==all_items,'missing menu')
    return ids

def check_pair(k, left, right):
    f,g=[certify(k,t) for t in (left,right)]
    reading={}
    correct=0
    for x,y in product(f,g):
        if not (x&y):continue
        key=(f[x],g[y])
        reading[key]=reading.get(key,(1<<k)-1) & x & y
        check(reading[key],'no jointly licensed object in this message pair')
    table={key:(v & -v) for key,v in reading.items()}
    for x,y in product(f,g):
        if x&y:
            a=table[f[x],g[y]]
            check(a.bit_count()==1 and (x&a) and (y&a),'decode')
            correct+=1
    check(correct==4**k-3**k,'coverage')
    return {'left':len(left),'right':len(right),'input_pairs':correct,'used_message_pairs':len(table)}

def upper(q):
    # A possible nonempty input is an edge, not a free entry of a truth table.
    w=[(a,b) for a,b in product(range(1,4),repeat=2) if a&b]
    def good(messages):
        # Reconstruct the connected components of the public-message refinement.
        pool=set(range(len(w)))
        while pool:
            x=pool.pop()
            todo=[x]
            common=3
            while todo:
                i=todo.pop()
                a,b=w[i]
                common &= a&b
                ns={j for j in pool if messages[i]==messages[j] and (w[j][0]==a or w[j][1]==b)}
                pool-=ns
                todo.extend(ns)
            if not common:return False
        return True
    all_two=list(product(range(2),repeat=3))
    joint=sum(good([ (f[a-1],g[b-1]) for a,b in w]) for f,g in product(all_two,repeat=2))
    direct=sum(good(labels) for labels in product(range(2),repeat=len(w)))
    one=[good([a for a,b in w]),good([b for a,b in w])]
    check(one==[False,False] and not good([0]*len(w)),'one-way')
    check(joint>0 and direct>0,'two-way')
    check(not good([q for _ in w]),'constant')
    return {'admissible_pairs':w,'one_way_full_menu':one,'editor_valid_of_128':direct,
            'simultaneous_valid_of_64':joint}

def certify_5():
    # Check the arithmetic of the hand proof for k=5 at p=10 and p=11.
    # This is deliberately an over-approximation, not exhaustive protocol search.
    F=31
    active=range(1,32)
    short=[x for x in active if x.bit_count()<=2]
    result={}
    for p in [10,11]:
        cases=Counter()
        for d in range(p-10+1):
            for E in combinations(short,d):
                # E contains all small left chain ends. Count possibly non-final right menus.
                maybe={y for y in active if y.bit_count()==1 or (F^y) in E or
                    (y.bit_count()==2 and any(x.bit_count()==2 and not (x&y) for x in E))}
                if d==p-10:
                    # The chain containing the full menu contains a triple T.
                    # At least one singleton outside T must end its right chain.
                    for T in active:
                        if T.bit_count()!=3:continue
                        outside=[y for y in maybe if y.bit_count()==1 and y&T==0]
                        check(len(outside)==2,'complement of triple')
                        cases[31-(len(maybe)-1)]+=1
                else:cases[31-len(maybe)]+=1
        result[str(p)]={'lower':min(cases),'case_counts':{str(i):j for i,j in sorted(cases.items())}}
    check([v['lower'] for v in result.values()]==[27,23],'asymmetric lower')
    return result

def run():
    tests=json.loads((ROOT/'menu-certificates.json').read_bytes())
    tight=certify_5()
    frontiers={}
    rows=[]
    total=0
    for n in range(1,6):
        points=[]
        for p in range(comb(n,n//2),2**(n-1)+1):
            l,r=tests[str(n)+'/'+str(p)]
            check(len(l)==p,'left budget')
            q=max((1<<n)-p,tight[str(p)]['lower'] if n==5 and p<=11 else 0)
            check(len(r)==q,'lower/upper gap')
            for a,b in ([(l,r),(r,l)] if p!=q else [(l,r)]):
                cert=check_pair(n,a,b)
                points.append([len(a),len(b)])
                rows.append({'k':n,**cert})
                total+=cert['input_pairs']
        frontiers[str(n)]=sorted(points)
        check(all(q>t for (_,q),(_,t) in zip(sorted(points),sorted(points)[1:])),'Pareto frontier')
    check(len(tests)==sum(2**(k-1)-comb(k,k//2)+1 for k in range(1,6)),'case count')
    return {'frontiers':frontiers,'two':upper(0),'five_lower_arithmetic':tight,'checks':rows,
        'pairs_rechecked_with_orientations':total,
        'scope':'Upper bounds by explicit decoding. General and k=5 lower bound arguments in method/37-exchange.md, not derived from a solver status.'}

def serial(obj):
    return json.loads(json.dumps(obj))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    data=serial(run())
    dst=ROOT/'exchange-results.json'
    if a.write:dst.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    check(json.loads(dst.read_bytes())==data,'snapshot mismatch')
    print(data['frontiers'],data['two'],data['pairs_rechecked_with_orientations'])
