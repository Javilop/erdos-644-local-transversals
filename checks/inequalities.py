"""Exact independent checks for the new inequalities in Section 2."""
from fractions import Fraction as F
from math import gcd,lcm

class L(tuple):
    def __new__(cls,x):
        if isinstance(x,tuple):return tuple.__new__(cls,x)
        return tuple.__new__(cls,(F(x),)+(F(0),)*7)
    def __add__(a,b):return L(tuple(x+y for x,y in zip(a,L(b))))
    __radd__=__add__
    def __neg__(a):return a*(-1)
    def __sub__(a,b):return a+-L(b)
    def __rsub__(a,b):return L(b)+-a
    def __mul__(a,t):return L(tuple(F(t)*x for x in a))
    __rmul__=__mul__
    def __truediv__(a,t):return a*F(1,t)
    def __lt__(a,b):return (L(b)-a,True)
    def __le__(a,b):return (L(b)-a,False)
    def __gt__(a,b):return (a-b,True)
    def __ge__(a,b):return (a-b,False)

def v(i):return L(tuple(F(i==j) for j in range(8)))
x,y,w,r,s,c,e=[v(i)for i in range(1,8)]
def norm(u):
    m=lcm(*(x.denominator for x in u))
    t=[int(x*m) for x in u];g=gcd(*t) or 1
    return tuple(x//g for x in t)
def impossible(sys):
    H=[(norm(u),t)for u,t in sys]
    while True:
        d={}
        for u,t in H:
            if not any(u[1:]):
                if u[0]<0 or (t and u[0]==0):return True
            else:
                d[u]=d.get(u,False) or t
        if not d:return False
        j=min((sum(u[i]>0 for u in d)*sum(u[i]<0 for u in d),i)
              for i in range(1,8)if any(u[i] for u in d))[1]
        H=[(u,t)for u,t in d.items()if u[j]==0]
        for u,t in d.items():
            if u[j]<=0:continue
            for z,h in d.items():
                if z[j]>=0:continue
                a=[u[j]*zi-z[j]*ui for ui,zi in zip(u,z)]
                g=gcd(*a)or 1
                H.append((tuple(x//g for x in a),t or h))

tests=0
def check(H,*goals):
    global tests
    for u,t in goals:
        assert impossible(H+[(-u,not t)]),(H,u,t)
        tests+=1

base=[w>0,y>w,x>=y,2*x+y<=8,r>=0,s>=0,c>=0,c<=r,c<=8-2*x-y]
A=[3*y>3+w]
B1=[7*y>x+3+4*w+r]
B0=[3*x<5+3*y-3*w]
for branch in (A,B1,B0):
    check(base+branch,x<F(53,15),x-2*y<F(5,3),x- y<3,132+x-7*y>=116)
H=base+[x<F(53,15),x-2*y<F(5,3)]
G4=[r>F(31,2)-x-y];I4=[s>F(31,2)-2*x]
Gweak=[s<-3+4*x-2*y-2*w+r]
IW=[r<-3+4*y-2*x-2*w+s]
joint=[r+s<-3+3*x+4*y-5*w]
I1=[x>3,s>-5+3*x+2*y-w]
rmax=[r<-x+6*y-3*w]
F1a=[r<5-3*x+3*y-4*w]
F1b=[r<2-3*x+5*y-3*w]
Fzero=[s<2+x+y-5*w]
for branch in (F1a,F1b):
    check(H+branch,r<=F(31,2)-x-y)
    check(H+branch+Gweak,s<=F(31,2)-2*x)
check(H+Fzero,s<=F(31,2)-2*x)
for branch in (I1+rmax,I4+joint,IW+Fzero,IW+joint):
    check(H+branch,r<=F(31,2)-x-y)
for maxval in (c,r-3):
    sig=[e>0,e<-3+4*x-2*y-2*w+maxval-s]
    check(H+sig+joint+I4,e<1)
    if maxval==c:
        check(H+sig+I1+[y>=1],2*e<3+y)
        for branch in (A,B1,B0):
            check(H+sig+I1+[y<1]+branch,2*e<3+y)
    else:
        check(H+sig+I1+rmax+[y<=F(5,3)],2*e<3+y)
        for branch in (F1a,F1b,joint,Fzero):
            check(H+sig+I1+[y>F(5,3)]+branch,2*e<3+y)
check(H,2*x+y<=9,6*x-y<=21)
for x0 in (31+x,31+y):
    T=H+[e>0,2*e<3+y,e<3+2*y-x0+31]
    check(T,e<3,115-x0-e>77,59-x0+e<14+(x0+e)/2)
    for m in (14+(x0+e)/2,28+2*e):
        check(T,m<31+y,m>28,x0+14-m>0)
        # r acts as q_B here, with the original r,c bounds dropped.
        U=[w>0,y>w,x>=y,2*x+y<=8]+T[-3:]+[m+r>59]
        check(U,59-x0+e-r<3)
assert F(157,187)-F(73,87)==F(8,16269)
assert F(115,137)-F(73,87)==F(4,11919)
assert F(156977,187000)-F(73,87)==F(5999,16269000)
print(tests,'rational implications passed')
