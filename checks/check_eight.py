"""Verify both five-bin certificates directly from the manuscript. Python 3."""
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
    V = vertices(order+extra)
    block = text.split('% BEGIN '+name+'\n')[1].split('% END '+name+'\n')[0]
    rows = [[s.strip() for s in r[:-2].split('&')] for r in block.splitlines()
            if re.match(r'^(Masks|\d+)',r)]
    require(all(len(r)==8 for r in rows),name)
    masks = [ints(f) for f in rows[0][2:]]
    require(all(0<m<32 for f in masks for m in f),name)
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
        require(list(map(sum,parts))==[x,y,z,43*d-y-z,43*d-x-z,43*d-x-y],row)
        loads = [0]*5
        for Fm,weights in zip(masks,parts):
            require(len(Fm)==len(weights) and min(weights)>=0,row)
            for m,w in zip(Fm,weights):
                for i in range(5):
                    if m>>i&1:
                        loads[i] += w
        require(max(loads)<=34*d,row,loads)
    require(not V,name,V)
    print('Region',name,'passed',len(rows)-1,'vertices and',tests,'mask pairs.')

def final_masks(transfer):
    # Bits 0 to 3 record membership in B1,...,B4. Bit 4 records A.
    all_masks = {}
    for y in range(32):
        B = y&15
        if B==15:
            continue
        if not B:
            all_masks[y] = {0}
            continue
        in_a = y&16
        fixed = 0
        if in_a:
            fixed |= B&3
            if B&12:
                fixed |= 4
            if transfer and B&12==12:
                fixed |= 1
        if B&3==3:
            masks = {4}
            if transfer and B==3:
                masks.add(1)
        elif in_a and (B&12 in (4,8)):
            masks = {4}
        else:
            masks = {1<<min(j,2) for j in range(4) if not B>>j&1}
        all_masks[y] = {m|fixed for m in masks}
    n = 0
    for a,y in product(all_masks,repeat=2):
        if a|y != 31:
            continue
        for u,v in product(all_masks[a], all_masks[y]):
            require(u&v,transfer,a,y,u,v)
            n += 1
    print('Five-edge masks passed',n,'ordered tests, transfer',transfer)

def capacity():
    # Rectangle [22,26] x [0,16], split by a=8 and b+a=34.
    domain = [(-1,0,0,-22),(1,0,0,26),(0,-1,0,0),(0,1,0,16),
              (0,0,1,0),(0,0,-1,0)]
    n = 0
    for s,t in product([1,-1],repeat=2):
        V = vertices(domain + [(0,s,0,8*s),(t,t,0,34*t)])
        for b,a,_ in V:
            q = max(0,b+a-34)
            c1 = 26 if t>0 else 44-b
            c2 = 26
            c3 = 34-b-a+q
            if t<0:
                require(q<=34-b and c1+8+16-a+q<=34,b,a)
            require(c1>=43-b and c2>=43-b and c3>=0 and c1+c2>=43,b,a)
            require(c1+c2+c3>=138-4*b-max(0,2*a-16),b,a)
            n+=1
    print('Capacity tests passed at',n,'vertices counting multiplicity.')

if __name__ == '__main__':
    source = Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1] / 'paper.tex'
    text = source.read_text(encoding='utf-8')
    require(text.count('% PART eight\n') == 1, 'section marker')
    text = text.split('% PART eight\n')[1].split('% CLOSE eight\n')[0]
    check(text,'I',[(1,0,0,12),(1,0,1,34),(0,1,1,41),(0,0,1,22),(1,1,1,52)])
    check(text,'II',[(-1,0,0,-12),(1,1,0,31),(0,0,1,21)])
    final_masks(False)
    final_masks(True)
    capacity()
    tails = []
    for m in range(3,7):
        for d in range(3,m+1):
            p = F(d-2,m)
            tails.append(sum(comb(m,j)*p**j*(1-p)**(m-j) for j in range(d,m+1)))
    require(max(tails)==F(7,64) and max(tails)*7<1,tails)
    print('Rounding estimate passed with maximum',max(tails))
