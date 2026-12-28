#!/usr/bin/env python3
"""TP-01. Finite, deterministic cross-check. Python >= 3.10, standard library.
A discarded report contributes no constraints. All vector entries are binary.
No result is a probability or a measurement of actual mathematicians.
"""
from itertools import product, combinations
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import argparse, csv, json

ROOT = Path(__file__).resolve().parent
def subsets(xs):
    xs = tuple(xs)
    return tuple(frozenset(v) for n in range(len(xs)+1) for v in combinations(xs,n))

def check(condition, msg):
    if not condition:
        raise AssertionError(msg)

@dataclass(frozen=True)
class Observation:
    key: str
    needs: frozenset
    admits: frozenset

def profile(worlds, reports, domains, project=lambda x:x):
    """Map each visible answer to all exact fault sets permitting that answer."""
    families={project(w):set() for w in worlds}
    for F in subsets(domains):
        for w in worlds:
            if all(e.needs & F or w in e.admits for e in reports):
                families[project(w)].add(F)
    return families

def direct(worlds,reports,domains,policy):
    return {w for F in subsets(domains) if policy(F) for w in worlds
            if all(not e.needs.isdisjoint(F) or w in e.admits for e in reports)}

def minima(family):
    return {F for F in family if not any(G < F for G in family)}

def via_cuts(table, policy):
    """For downward-closed policies. For others first take their downward closure."""
    return {v for v in table if any(policy(F) for F in minima(table[v]))}

def pretty(F):
    return ''.join(sorted(F)) or '∅'

def threshold(family):
    return min(map(len,family),default=float('inf'))

def fmt(x): return '∞' if x==float('inf') else x

def decision(vectors):
    """Classify uniform-answer and separate-answer cases, never grant by emptiness."""
    if not vectors:return '不相容'
    if len(vectors)>1:return '有读法未定'
    v=next(iter(vectors))
    return '各自确定但答案相反' if len(set(v))>1 else ('一致肯定' if '1' in v else '一致否定')

def toy_cases():
    D='abc'
    bits={'0','1'}
    code={'A':'ab','B':'ac','C':'bc','D':'a','E':'a','G':'ab','J':'b'}
    def obs(key,claim='1'):return Observation(key,frozenset(code[key]),frozenset(claim))
    xs=[('triangle','三条证据两两共享依赖',[obs(x) for x in 'ABC'],'A'),
        ('copies','同源复制',[obs(x) for x in 'DE'],'D'),
        ('windows','两条来源相异的相同报告',[obs(x) for x in 'DJ'],'D'),
        ('middle','同一读法的报告冲突',[obs('D'),obs('J','0'),obs('C')],'D'),
        ('star_a','两个报告共享 a',[obs(x) for x in 'AB'],'A'),
        ('star_b','两个报告共享 b',[obs(x) for x in 'AC'],'A')]
    out=[]
    for name,title,es,group in xs:
        p=profile(bits,es,D)
        reduced=profile(bits,[e for e in es if e.key!=group],D)
        alpha=threshold(p['1']|p['0'])
        beta=threshold(p['0'])
        gamma=threshold(reduced['0'])
        labels=[]
        needed=[]
        for k in range(4):
            policy=lambda F:len(F)<=k
            original=direct(bits,es,D,policy)
            post=direct(bits,[e for e in es if e.key!=group],D,policy)
            check(original==via_cuts(p,policy),'cuts')
            check((original=={'1'})==(alpha<=k<beta),'threshold window')
            check((original=={'1'} and post!={'1'})==(max(alpha,gamma)<=k<beta),'dependence window')
            labels.append(decision(original))
            if original=={'1'} and post!={'1'}:needed.append(k)
        record={'id':name,'说明':title,
                '证据':{e.key:{'依赖':pretty(e.needs),'断言':sorted(e.admits)} for e in es},
                '最小失效集':{v:[pretty(F) for F in sorted(minima(f),key=lambda x:(len(x),pretty(x)))] for v,f in sorted(p.items())},
                'α':fmt(alpha),'β':fmt(beta),'移除单项':group,'γ':fmt(gamma),
                'k为0至3':labels,'该单项对肯定结论不可少的k':needed,
                '只容许a失效':decision(via_cuts(p,lambda F:F<=frozenset('a')))}
        out.append(record)
    check(out[0]['β']==2 and out[1]['β']==1 and out[2]['该单项对肯定结论不可少的k']==[1],'examples')
    check(out[-2]['k为0至3']==out[-1]['k为0至3'] and out[-2]['只容许a失效']!=out[-1]['只容许a失效'],'targeted cases')
    return out

def vec_cases():
    W=('00','01','10','11')
    # A report 'not v' is invalidated by any of the domains it uses.
    def neg(v,D):
        return Observation('not '+v,frozenset(D),frozenset(set(W)-{v}))
    packages={'X':[neg('00','a')]+[neg(v,d) for v in ('01','10') for d in 'abc'],
              'Y':[neg('01','a'),neg('10','a')]+[neg('00',d) for d in 'abc']}
    result={}
    for key,es in packages.items():
        p=profile(W,es,'abc')
        result[key]={'联合最小集':{v:sorted(pretty(F) for F in minima(s)) for v,s in p.items()}}
        marg={}
        for i in (0,1):
            for b in '01':
                fam=set().union(*(p[v] for v in W if v[i]==b))
                marg[str(i+1)+'='+b]=sorted(pretty(F) for F in minima(fam))
        result[key]['逐项最小集']=marg
        vals=via_cuts(p,lambda F:F<=frozenset('a'))
        result[key]['容许a失效']=sorted(vals)
        result[key]['再确认第一项为1']=sorted(v for v in vals if v[0]=='1')
    check(result['X']['逐项最小集']==result['Y']['逐项最小集'],'marginal equality')
    check(result['X']['再确认第一项为1']==['11'] and result['Y']['再确认第一项为1']==['10','11'],'joint distinction')
    return result

def exhaustive():
    """Independent encoding with bit masks. Bit F denotes that exact disabled set.
    Fixed domain names and ordered readings; no quotient by renaming.
    """
    U=tuple(range(8))
    powers=tuple(range(256))
    sub=lambda x,y:x&y==x
    contains=lambda t,x:bool(t>>x&1)
    def family(t):return [x for x in U if contains(t,x)]
    upsets=[t for t in powers if all(not sub(x,y) or contains(t,y) for x in family(t) for y in U)]
    nonconstant=[t for t in upsets if t and t!=255]
    check((len(upsets),len(nonconstant))==(20,18),'family counts')
    prices={t:min((f.bit_count() for f in family(t)),default=4) for t in upsets}
    def front(t):
        return tuple(f for f in family(t)
                     if not any(sub(g,f) and g!=f for g in family(t)))
    def closure(xs):
        return sum(1<<g for g in U if any(sub(f,g) for f in xs))
    # Independent reconstruction by reports indexed by the complement of a
    # maximal forbidden fault set. It works for the two constant families too.
    def clauses(t):
        bad=family(255^t)
        return [7^f for f in bad if not any(sub(f,g) and f!=g for g in bad)]
    for t in upsets:
        check(t==closure(front(t)),'frontier')
        check(t==sum(1<<f for f in U if all(d&f for d in clauses(t))),'realizability')
    policies=[p for p in powers if all(not sub(y,x) or contains(p,y) for x in family(p) for y in U)]
    for t in upsets:
        for p in powers:
            # A non-downward policy can use a superset of a minimal fault set.
            can=any(sub(f,g) for f in front(t) for g in family(p))
            check(bool(t&p)==can,'arbitrary policy')
    response={t:tuple(int(bool(t&p)) for p in policies) for t in upsets}
    check(len(set(response.values()))==20,'principal policies separate')
    histogram=Counter()
    joint=set()
    marginal_counts=Counter()
    n=0
    # At F=empty only 11 is possible. When everything fails all four vectors
    # are possible. Each of 00,01,10 can take any of the 18 nonconstant upsets.
    for x,y,z in product(nonconstant,repeat=3):
        tables=(x,y,z,255)   # answers in order 00,01,10,11
        n+=1
        left=x|y
        right=x|z
        costs=(prices[left],prices[right])
        marg=(response[left],response[right])
        histogram[costs]+=1
        marginal_counts[marg]+=1
        # For each vector, a trusted constraint isolating that exact vector
        # tests the cells of this joint response. No larger probe is needed.
        joint.add(tuple(response[t] for t in tables))
        for i,t in enumerate((left,right)):
            for k in range(4):
                actual=any(f.bit_count()<=k for f in family(t))
                check(actual==(costs[i]<=k),'symmetric budget')
            for p in policies:
                check(bool(t&p)==(bool(x&p) or bool((y,z)[i]&p)),'projection')
    check((n,len(histogram),len(marginal_counts),len(joint))==(5832,9,324,5832),'tier counts')
    return {'失效域数':3,'读法数':2,'读法有序':True,'故障子集数':8,
            '单向量向上封闭族数':len(upsets),'非常值族数':len(nonconstant),
            '向下封闭政策数_含空政策':len(policies),'逐族任意政策核验次数':len(upsets)*len(powers),
            '联合表数':n,'无故障状态类别数':1,'仅按失效数量复查类别数':len(histogram),
            '按指定来源复查逐项类别数':len(marginal_counts),
            '再加入可信答案约束的类别数':len(joint),
            '按数量分类的组大小':{f'{i}/{j}':histogram[i,j] for i,j in sorted(histogram)},
            '逐项分类的组大小分布':dict(sorted(Counter(marginal_counts.values()).items()))}

def transfer():
    # Hypothetical states, not estimates or countermodels to the actual theorem.
    # Columns N(S), N(D), L(S)=L(D), U(S)=U(D); 1 means strictly positive.
    valuations=[''.join(map(str,t)) for t in product([0,1],repeat=4)
                if t[0]<=t[2] and t[1]<=t[2]<=t[3]]
    cases=[('no_N_D','只读数字集定理',lambda v:v[1]=='0'),
           ('gap','取得可向子集传递的空区间引理',lambda v:v[0]==v[1]=='0'),
           ('lower','取得下密度为零的结论',lambda v:v[2]=='0')]
    out={}
    for name,title,test in cases:
        surv=[v for v in valuations if test(v)]
        out[name]={'证据':title,'仍未排除的赋值':surv,'原集合结论':{}}
        for code,i in [('自然',0),('下',2),('上',3)]:
            out[name]['原集合结论'][code]=decision({v[i] for v in surv})
    check([entry['原集合结论']['自然'] for entry in out.values()]==['有读法未定','一致否定','一致否定'],'125')
    check(out['gap']['原集合结论']['下']=='有读法未定' and out['lower']['原集合结论']['上']=='有读法未定','125 limits')
    return out

def all_checks():
    return {'模型':'TP-01/1.0','性质':'合成证据枚举，非实际出错率','判定窗口':toy_cases(),
            '信息层级':exhaustive(),'联合反例':vec_cases(),'125条件推理':transfer()}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='Write fresh reference data after a controlled revision')
    args=ap.parse_args()
    report=all_checks()
    path=ROOT/'audit-results.json'
    body=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
    if args.write:path.write_text(body,encoding='utf-8')
    else: check(path.read_text(encoding='utf-8')==body,'output differs from snapshot')
    print(json.dumps(report['信息层级'],ensure_ascii=False))
    print('PASS: all finite audit checks')
if __name__=='__main__':main()
