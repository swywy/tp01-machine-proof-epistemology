#!/usr/bin/env python3
"""Prospective power grid only. No observations or inferred participant outcomes.
Both arms have n independently sampled Bernoulli outcomes. Design rates are
integer hundredths, and all test and power comparisons are integer-exact."""
from math import comb
from pathlib import Path
import argparse,json

def rules(n):
    # a = successes with the indexed view. b = successes with the plain view.
    # For fixed s=a+b, under H0 the weight is choose(n,a)*choose(n,s-a).
    cn=[comb(n,i) for i in range(n+1)]
    rejected=[]
    for s in range(2*n+1):
        den=comb(2*n,s)
        acc=0
        for a in range(min(n,s),max(0,s-n)-1,-1):
            b=s-a
            acc+=cn[a]*cn[b]
            if acc*40<=den:rejected.append((a,b))
        if acc!=den: raise ValueError("Conditional probabilities do not sum to one.")
    return rejected

def weight(n,p):
    return [comb(n,i)*p**i*(100-p)**(n-i)for i in range(n+1)]
def test(n,scenarios,details=False):
    rr=rules(n)
    denom=100**(2*n)
    results={}
    for control,indexed in scenarios:
        a=weight(n,indexed)
        b=weight(n,control)
        if sum(a)*sum(b)!=denom: raise ValueError("Probability mass")
        num=sum(a[x]*b[y] for x,y in rr)
        if control==indexed and 40*num>denom: raise ValueError("Size")
        label=f'{control:02d}/{indexed:02d}'
        item={"power":round(num/denom,7),"ge_85":100*num>=85*denom}
        if details:item.update({"numerator":str(num),"denominator":str(denom)})
        results[label]=item
    return results
def build():
    plan=[(45,65)]
    grid={str(n):test(n,plan)["45/65"] for n in range(40,211,10)}
    choice=min(int(n) for n,r in grid.items() if r["ge_85"])
    secondary=[(45,45),(50,50),(35,55),(45,55),(45,60),(45,65),(55,75),(65,85),(60,40)]
    return {"type":"hypothetical design; observed_count=0","primary":"both calls correct; one-sided exact Fisher alpha=1/40",
      "rates":"per 100 control/indexed; the observed percentages are unknown",
      "primary_design_grid":grid,"chosen_n_per_group":choice,"sensitivity":test(choice,secondary,True)}
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    a=p.parse_args()
    result=build()
    path=Path(__file__).with_name("design-results.json")
    if a.write:path.write_text(json.dumps(result,indent=2)+"\n")
    elif result!=json.loads(path.read_bytes()):raise ValueError("Differing design")
    print("Design only",result["chosen_n_per_group"],{k:d['power'] for k,d in result["sensitivity"].items()})

