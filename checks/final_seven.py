"""Cross-check masks and integer balancing in Section 2. Python standard library."""
from fractions import Fraction
from itertools import combinations_with_replacement, product


def masks(code):
    return [frozenset(s) for s in code.split('/')] if code else [frozenset()]


def check(name, fourth, forbidden, code):
    atoms = {}
    letters = frozenset('BCE'+fourth)
    for region, base in zip("XYZDUV", ('BE', 'BC', 'CE', 'B', 'C', 'E')):
        for suffix in product((False,True), repeat=len(fourth)):
            key = region + ''.join(c for c,included in zip(fourth,suffix) if included)
            if any(set(f) <= set(key) for f in forbidden.split()):
                continue
            atoms[key] = (set(base+key[1:]), masks(code.get(key,code.get(region,''))))
    checks = 0
    for (a,(sa,ma)),(b,(sb,mb)) in combinations_with_replacement(atoms.items(),2):
        if sa | sb != letters:
            continue
        for i,j in product(ma,mb):
            assert i&j, (name,a,i,b,j)
            checks += 1
    assert checks
    print(name, checks)
    return checks


def covers():
    total=0
    for name,row in [
        ('I', ('123','1','2','3','1/2/3','1','2','3')),
        ('II', ('12','13','1','2','1/2','1/3','1','2')),
        ('III', ('12','13/23','1','2','1/2','3','1','2')),
        ('middle-1', ('123','1','2','3/12','1/2/3','1','2','13/23')),
        ('middle-2', ('123','1','2','2/3','1/2/3','1','2','23'))
    ]:
        total+=check(name,'F','YF ZF',dict(zip('XF Y Z UF U VF DF X'.split(),row)))
    total+=check('separate','F','XF YF ZF',dict(X='12/13',UF='1/23',Y='2',VF='2',Z='3',DF='3'))
    total+=check('min','F','YF ZF DF',dict(XF='123',X='23',Y='1',Z='1/2/3',UF='2/3',U='1/2/3',VF='1'))
    total+=check('r1','GF','YG YF DG XGF ZGF',dict(X='1',Y='2',U='1',ZG='12',ZF='1',VGF='2',DF='1/2'))
    total+=check('r2','F','YF',dict(Y='1',XF='123',ZF='123',VF='1',Z='2',D='2',X='3',U='3'))
    total+=check('AB','F','YF',dict(Y='12/13',VF='1',ZF='123',Z='2',DF='2',XF='23',X='3',U='3',D='1/2/3'))
    for z,d in [('1','1'),('12','1/2')]:
        total+=check('charge-'+z,'GW','YG DG XW UW ZGW',dict(Y='1',YW='12',VG='1',VGW='1',ZG=z,DW=d,XG='2',ZW='2'))
    # Here C plays A, the third member of the local triple B,E,A.
    total+=check('pivot','W','XW',dict(X='2/13',Y='23',Z='12/13',ZW='12',D='1',UW='23',V='2/3'))
    try:
        check('negative','W','XW',dict(X='2/13',Y='23',Z='12/13',ZW='1',D='1',UW='23',V='2/3'))
    except AssertionError:
        pass
    else:
        raise ValueError('mutation accepted')
    print('Products tested',total)


def integers():
    tested=accepted=0
    for k in range(1,7):
        for p in combinations_with_replacement(range(k+1),3):
            if p[1]+p[2]>k:
                continue
            K=3*k-sum(p)
            q=[k-sum(p)+pi for pi in p]
            assert K==sum(q)+sum(p)
            # All increments attainable by splitting the three private parts.
            increments=[]
            for u,v,w in product(*(range(1+x) for x in q)):
                increments.append((v+w,u+q[2]-w,q[0]-u+q[1]-v))
            for h in product(*(range(1+x) for x in p)):
                for a in product(*(range(1+x) for x in q)):
                    s=sum(h)+sum(a)
                    X=[2*h[i]+sum(a)-a[i] for i in range(3)]
                    Y=[s+sum(h)-2*h[i]+a[i]+q[i] for i in range(3)]
                    base=[p[i]-X[i] for i in range(3)]
                    assert sum(base)+sum(q)==K-2*s
                    # Smallest M admitted by all three numerical cuts.
                    M=max((s+K+2)//3,(k+max(X)+1)//2,(2*k+max(Y)+3)//4)
                    # Direct maximum over all integer assignments, without Hall.
                    best=max(min(x+base[0],y+base[1],z+base[2]) for x,y,z in increments)
                    assert M==(K-best+1)//2
                    tested+=1
                    if 2*M>K+1:
                        continue
                    L=K-2*M
                    b=next([x+base[0],y+base[1],z+base[2]] for x,y,z in increments if min(x+base[0],y+base[1],z+base[2])>=L)
                    added=[(x-L)//2 for x in b]
                    assert all(0<=u<=max(v,0) for u,v in zip(added,b))
                    loads=[s+sum(added)+x-2*u for x,u in zip(b,added)]
                    assert max(loads)<=M
                    accepted+=1
    print('Integer profiles',tested,'eligible for marking',accepted)


if __name__=='__main__':
    assert Fraction(157,187)-Fraction(73,87)==Fraction(8,16269)
    assert Fraction(115,137)-Fraction(73,87)==Fraction(4,11919)
    covers()
    integers()
