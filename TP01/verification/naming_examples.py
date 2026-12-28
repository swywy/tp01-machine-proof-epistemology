#!/usr/bin/env python3
"""Finite audit of T40. No theorem prover, solver, random draws or web requests.

The semantic alternatives are two distinct objects. -1 is a failed lookup.
All menus, policies (even empty rows) and functions are labelled.
"""
from itertools import product
from collections import Counter
from pathlib import Path
import argparse,json

def insist(b,context):
    if not b:raise ValueError(context)

def bits(values):
    return sum(1<<i for i in set(values))

def patterns(n):
    return list(product((0,1),repeat=n))

def attainable(observed,menu,targets):
    # Pick one local instruction per observation. Independently check each trace
    # for a common spelling of its object over every observation class.
    m=len(menu[0])
    out=set()
    for rule in product(range(m),repeat=max(observed)+1):
        t=tuple(row[rule[x]] for x,row in zip(observed,menu))
        if -1 not in t:out.add(t)
    check={t for t in targets if all(any(all(menu[r][c]==t[r]
            for r,z in enumerate(observed) if z==x) for c in range(m)) for x in set(observed))}
    insist(out==check,(observed,menu))
    noalias=all(all(row.count(i)<=1 for i in (0,1)) for row in menu)
    return bits(j for j,t in enumerate(targets) if t in out),noalias

def audit(tag,x,y,rows,perm=False):
    n=len(x)
    ts=patterns(n)
    flat=bits(i for i,t in enumerate(ts) if all(
        (x[s]!=x[r] and y[s]!=y[r]) or t[s]==t[r] for s in range(n) for r in range(n)))
    constant=bits([0,len(ts)-1])
    J=list(product(range(4),repeat=n))
    # Masks 0,1,2,3 mean neither, first only, second only, both.
    allowed=[bits(i for i,t in enumerate(ts) if all(a & (1<<b) for a,b in zip(j,t))) for j in J]
    imply=[bits(k for k,j in enumerate(J) if all((a&b)==a for a,b in zip(j,d))) for d in J]
    M=bits(k for k,a in enumerate(allowed) if a & flat)
    sides=list(product(rows,repeat=n))
    left=[attainable(x,menu,ts) for menu in sides]
    right=[attainable(y,menu,ts) for menu in sides]
    classes=Counter()
    summaries=Counter()
    clean=0
    for i,(l,el) in enumerate(left):
        for j,(r,er) in enumerate(right):
            C=l&r
            cov=(C&constant)==constant
            pers=(C&~flat)==0
            N=bits(k for k,a in enumerate(allowed) if a&C)
            insist(cov==((M&~N)==0) and pers==((N&~M)==0),(tag,i,j,C))
            if el and er:
                clean+=1
                insist(not cov or pers,(tag,i,j,'no alias'))
            if perm:
                parity=sum(t[0] for t in sides[i]+sides[j])%2
                insist(bool(C)==(parity==0),(tag,i,j,parity))
            # All refinements, including each trace's singleton profile.
            for k,a in enumerate(allowed):
                insist(((flat^C)&a==0)==((M^N)&imply[k]==0),(i,j,k))
            classes[(cov,pers)]+=1
            summaries.update(dict(both=(M&N).bit_count(),object_only=(M&~N).bit_count(),
                designator_only=(N&~M).bit_count(),neither=len(J)-(M|N).bit_count()))
    ins=len(left)*len(right)
    insist(sum(summaries.values())==ins*len(J),tag)
    return dict(case=tag,local_observations=[x,y],lookup_rows=rows,systems=ins,no_alias_systems=clean,
        rules_per_site=[len(rows[0])**(max(u)+1) for u in (x,y)],policies=len(J),tests=ins*len(J),
        policy_results=dict(summaries),coverage_and_persistence={
          ('yes' if a else 'no')+'_'+('yes' if b else 'no'):classes[a,b] for a,b in patterns(2)})

def run():
    out=[]
    for label,rows in [('partial-two',list(product((-1,0,1),repeat=2))),
                       ('total-three',list(product((0,1),repeat=3)))]:
        for i,j in patterns(2):
            out.append(audit(label,[0,i],[0,j],rows))
    out.append(audit('square-bijections',[0,0,1,1],[0,1,0,1],[(0,1),(1,0)],True))
    # Direct tests of §3 in T40. Both have stable commands and, optionally, an alias.
    ts=patterns(2)
    full=attainable([0,0],[(0,1,0),(0,1,1)],ts)[0]
    rigid=attainable([0,0],[(0,1),(0,1)],ts)[0]
    insist(full==bits([0,1,3]) and full&rigid==bits([0,3]),'alias example')
    return dict(test="TP01-T40",scope="same two objects, labelled counterfactual systems, no participants",
        input_systems=sum(t['systems'] for t in out),tests=sum(t['tests'] for t in out),
        alias_traces=[ts[i] for i in range(4) if full & (1<<i)],
        one_sided_alias_traces=[ts[i] for i in range(4) if (full&rigid) & (1<<i)],groups=out)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--save',type=Path,help="Write a copy. By default compare with archived results.")
    args=cli.parse_args()
    data=json.loads(json.dumps(run()))
    dest=Path(__file__).resolve().parents[1]/'evidence/naming-examples.json'
    if args.save:args.save.write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
    else:insist(data==json.loads(dest.read_bytes()),'Compare with archived T40')
    print('OK',data['input_systems'],'systems',data['tests'],'policies across systems')
