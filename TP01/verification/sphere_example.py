#!/usr/bin/env python3
"""T30 §5. Exact integer checks. This program instantiates the general
threshold formulas; it is not a computational proof of the limits."""
import argparse,json
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

def need(cond):
    if not cond: raise ValueError("Contradictory exact-integer comparison")

def wins(m,d):
    # log(m)/log(2*m+1) > 1-d, with 0<d<1
    z=1-d
    need(0<z<1 and m>1)
    return m**z.denominator > (2*m+1)**z.numerator

def check():
    c=Q(1,2)
    a=ceil(3/min(c,Q(1,2)))+1
    delta=Q(1,2*a)
    f,g=2**(2*a-1),2**(4*a)
    need((a,f,g)==(7,8192,268435456))
    need(wins(f,c/2) and wins(g,c/2))
    need(9**12>16384*4**12)
    near=delta+Q(1,14*16384)
    need(near==Q(16385,229376))
    rows=[]
    for d,expected in [(c,[True,True,True]),(delta,[False,False,True]),(near,[False,True,True])]:
        values=[wins(f,d),d>delta,wins(g,d)]
        need(values==expected)
        rows.append(dict(d=str(d),F=values[0],U=values[1],G=values[2]))
    return {"id":"TP01-T30-EX","c":str(c),"a":a,"few":f,"many":g,"rows":rows}

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--save',type=Path)
    o=cli.parse_args()
    result=check()
    if o.save:o.save.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(result)

