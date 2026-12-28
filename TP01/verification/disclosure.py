#!/usr/bin/env python3
"""T35. Check all profiles up to 5 positions, fit real #741 labels, and test swaps.
No subjects, model calls, or source-attribution data enter this calculation."""
from itertools import permutations, combinations, product
from math import factorial, prod, comb
from collections import Counter
from functools import lru_cache
import argparse,json
from pathlib import Path
TABLE={"NAT":"000","S":"100","Z":"001","B+":"101","X":"111"}
def need(ok,info):
    if not ok:raise RuntimeError(info)
def choose(n,a):
    return factorial(n)//prod(factorial(e) for e in a)

def parts(n,cap):
    if not n:yield ()
    for i in range(1,min(n,cap)+1):
        for p in parts(n-i,i):
            yield (i,)+p

def histogram(s,b):
    n=sum(s)
    out=Counter()
    for a in product(*(range(t+1) for t in s)):
        if sum(a)!=b:continue
        rest=[x-y for x,y in zip(s,a)]
        out[choose(n-b,rest)]+=comb(n,b)*choose(b,a)
    return out

def graph(s,b):
    n=sum(s)
    pool=sum(([i]*v for i,v in enumerate(s)),[])
    rows=sorted(set(permutations(pool)))
    idx=list(combinations(range(n),b))
    sets=[[tuple((i,x[i]) for i in j) for j in idx] for x in rows]
    msgs=sorted(set(m for t in sets for m in t))
    ids={m:i for i,m in enumerate(msgs)}
    G=[[ids[m] for m in t] for t in sets]
    degree=Counter(m for t in G for m in t)
    return rows,msgs,G,degree

def possible(G,degree,k,r):
    match={}
    if r==0:return not G
    options=[[(m,j)for m in t if degree[m]<=k for j in range(min(r,len(G)))] for t in G]
    def search(i,seen):
        for key in options[i]:
            if key in seen:continue
            seen.add(key)
            if key not in match or search(match[key],seen):
                match[key]=i
                return True
        return False
    return all(search(i,set()) for i in range(len(G)))

def row(s,b):
    words,msgs,G,degree=graph(s,b)
    hist=histogram(s,b)
    count=len(words)
    need(count==choose(sum(s),s),"rows")
    need(Counter(degree.values())==hist,"histogram")
    minimum=min(hist)
    for t in G:
        need(min(degree[m] for m in t)==minimum,"uniform minimum")
    limits=[]
    for k in sorted(set(hist)|{0}):
        size=sum(hist[q] for q in hist if q<=k)
        r=((count+size-1)//size if size else None)
        if r is None:need(not possible(G,degree,k,count),"no eligible messages")
        else:
            need(possible(G,degree,k,r),"missed capacity")
            need(not possible(G,degree,k,r-1),"unpredicted capacity")
        limits.append({"k":k,"messages":size,"min_list":r})
    return {"b":b,"degrees":{str(q):hist[q] for q in sorted(hist)},"without_selector":minimum,
            "trusted_for_exact_min_k":min((l["k"] for l in limits if l["min_list"]==1),default=None),
            "frontier":limits}

def code():
    # Mark the two positions at which the N-role is false.
    rows=tuple(combinations(range(5),2))
    msgs=tuple(product(range(5),range(2)))
    def fit(x,m):return int(m[0] not in x)==m[1]
    def show(x):
        for i in range(5):
            if set(x)=={i,(i+1)%5}:return i,0
            if set(x)=={(i-1)%5,(i+1)%5}:return i,1
        raise RuntimeError(x)
    book={x:show(x) for x in rows}
    need(set(book.values())==set(msgs),"code is not bijective")
    need(all(fit(x,m) for x,m in book.items()),"false publication")
    def clash(i,j,a,b):
        return fit(rows[i],msgs[b]) and fit(rows[j],msgs[a])
    bad=[(rows[i],rows[j]) for i,j in combinations(range(10),2)
         if clash(i,j,msgs.index(book[rows[i]]),msgs.index(book[rows[j]]))]
    need(len(bad)>0,"expected ambiguity under augmentation")
    # Independently count every bijection by dynamic programming, plus every
    # no-clash selection by depth-first search with early rejection.
    options=[[a for a,m in enumerate(msgs) if fit(x,m)] for x in rows]
    @lru_cache(None)
    def count(i,used):
        if i==10:return 1
        return sum(count(i+1,used|(1<<z)) for z in options[i] if not (used>>z)&1)
    def clean(prior):
        i=len(prior)
        if i==10:return 1
        return sum(clean(prior+[a]) for a in options[i] if a not in prior
                    and not any(clash(j,i,u,a) for j,u in enumerate(prior)))
    n=count(0,0)
    nc=clean([])
    need(n>=1 and nc==0,"no-clash obstruction")
    return {"meaning":"N is false at the two listed, zero-based indices. The message is [index, N].",
            "book":[{"false_at":list(x),"show":list(book[x]),"remaining_without_selection":
                          sum(fit(y,book[x]) for y in rows)} for x in rows],
            "clashes_in_book":[[list(x),list(y)] for x,y in bad],
            "all_valid_codes":n,"no_clash_valid_codes":nc}

def run():
    allrows={}
    for n in range(1,6):
        for s in parts(n,n):
            allrows[','.join(map(str,s))]=[row(s,b) for b in range(n+1)]
    use={}
    for z in range(1,8):
        included=[j for j in range(3) if (z>>j)&1]
        key=''.join("NLG"[j] for j in included)
        patterns={k:''.join(v[j] for j in included) for k,v in TABLE.items()}
        s=tuple(sorted(Counter(patterns.values()).values(),reverse=True))
        record=allrows[','.join(map(str,s))]
        first=next(o for o in record if o["trusted_for_exact_min_k"] is not None)
        alone=next(o for o in record if o["without_selector"]==1)
        need(alone["b"]==5-max(s),"literal disclosures")
        use[key]={"labels":patterns,"sizes":list(s),"rows":choose(5,s),
                  "trusted_exact":first["b"],"worst_after_withdrawal_optimum":first["trusted_for_exact_min_k"],
                  "no_reliance":alone["b"]}
    return {"profiles_NLG":TABLE,"histograms":allrows,"applications":use,"one_cell":code()}
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    out=run()
    dest=Path(__file__).with_name("disclosure-results.json")
    if a.write:dest.write_text(json.dumps(out,indent=2)+"\n")
    else:need(json.loads(dest.read_bytes())==out,"Recheck disclosure snapshot")
    print("Histograms",len(out["histograms"]),"n=1..5. Codes",out["one_cell"]["all_valid_codes"],
          "No-clash",out["one_cell"]["no_clash_valid_codes"])
    for title,v in out["applications"].items():
        print(title,v["rows"],v["trusted_exact"],v["worst_after_withdrawal_optimum"],v["no_reliance"])

