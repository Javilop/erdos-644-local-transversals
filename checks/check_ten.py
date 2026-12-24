"""Verify all three seven-bin certificates directly from the manuscript. Python 3."""
import re
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from math import comb
from sys import argv

def require(test, *msg):
    if not test:
        raise ValueError(msg)

def det(M):
    if not M:
        return 1
    return sum((-1)**i * c * det([row[:i]+row[i+1:] for row in M[1:]])
               for i,c in enumerate(M[0]))

def vertices(ineq):
    # All inequalities have the form a*x + b*y + c*z <= d.
    V = set()
    for B in combinations(ineq,3):
        D = det([r[:3] for r in B])
        if D == 0:
            continue
        v = tuple(F(det([r[:j]+r[3:]+r[j+1:3] for r in B]),D) for j in range(3))
        if all(sum(a*b for a,b in zip(row,v)) <= row[3] for row in ineq):
            V.add(v)
    return V

def ints(field):
    return [int(v) for v in field.split(',')]

def check(text, name, extra):
    order = [(-1,0,0,0),(1,-1,0,0),(0,1,-1,0)]
    V = vertices(order+[(0,0,1,101),(0,1,1,150),(1,1,1,199)]+extra)
    block = text.split('% BEGIN '+name+'\n')[1].split('% END '+name+'\n')[0]
    rows = [[s.strip() for s in r[:-2].split('&')] for r in block.splitlines()
            if re.match(r'^(Masks|\d+)',r)]
    require(all(len(r)==8 for r in rows),name)
    masks = [ints(f) for f in rows[0][2:]]
    require(all(0<m<128 for f in masks for m in f),name)
    graph = [(0,1),(0,2),(1,2),(0,3),(1,4),(2,5)]
    tests = 0
    for i,j in graph:
        for a,b in product(masks[i],masks[j]):
            require(a&b,name,i,j,a,b)
            tests += 1
    for row in rows[1:]:
        x,y,z = ints(row[0])
        d = int(row[1])
        require(d>0,row)
        V.remove((F(x,d),F(y,d),F(z,d)))
        parts = [ints(f) for f in row[2:]]
        require(list(map(sum,parts))==[x,y,z,150*d-y-z,150*d-x-z,150*d-x-y],row)
        loads = [0]*7
        for Fm,weights in zip(masks,parts):
            require(len(Fm)==len(weights) and min(weights)>=0,row)
            for m,w in zip(Fm,weights):
                for i in range(7):
                    if m>>i&1:
                        loads[i] += w
        require(max(loads)<=101*d,row,loads)
    require(not V,name,V)
    print('Region',name,'passed',len(rows)-1,'vertices and',tests,'mask pairs.')

def diagonals():
    # Four-bit traces in A,B,C,D order, least significant bit first.
    # No point of A and B belongs to either C or D.
    masks = {
        5: (3,5), 10: (1,6), 9: (24,40), 6: (8,48),
        13: (63,), 14: (63,), 12: (7,), 3: (1,2,4),
        1: (1,2,4,8,16,32), 2: (1,2,4,8,16,32)
    }
    possible = [t for t in range(16) if t&3!=3 or t==3]
    n = 0
    for x,y in product(possible,repeat=2):
        if x|y!=15:
            continue
        for a,b in product(masks[x],masks[y]):
            require(a&b,x,y,a,b)
            n += 1
    print('Four-edge masks passed',n,'ordered tests.')

if __name__ == '__main__':
    source = Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1] / 'paper.tex'
    text = source.read_text(encoding='utf-8')
    require(text.count('% PART ten\n') == 1, 'section marker')
    text = text.split('% PART ten\n')[1].split('% CLOSE ten\n')[0]
    check(text,'I',[(0,1,0,50)])
    check(text,'II',[(0,-1,0,-50),(-1,1,0,58),(2,9,0,771)])
    check(text,'III',[(0,-1,0,-58),(0,1,0,65),(1,-1,0,-58),(0,1,2,199)])
    diagonals()
    tails = []
    for m in range(3,7):
        for d in range(3,m+1):
            p = F(d-2,m)
            tails.append(sum(comb(m,j)*p**j*(1-p)**(m-j) for j in range(d,m+1)))
    require(max(tails)==F(7,64) and max(tails)*7<1,tails)
    print('Rounding estimate passed with maximum',max(tails))
