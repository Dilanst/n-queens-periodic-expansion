from fractions import Fraction as F
from math import comb, factorial as fac
from collections import defaultdict
def add(a,b):
    return [u+v for u,v in zip(len(b)*[0] if not a else a+[0]*max(0,len(b)-len(a)),b+[0]*max(0,len(a)-len(b)))]
def mul(a,b):
    ans=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):ans[i+j]+=x*y
    return ans
def compose(a,u,v):
    return [sum(c*comb(i,j)*u**(i-j)*v**j for i,c in enumerate(a) if i>=j) for j in range(len(a))]
def bern(a):
    return [sum(a[j]*F(comb(i,j),comb(len(a)-1,j)) for j in range(i+1)) for i in range(len(a))]
def upper(a):
    return max(max(bern(compose(a,F(i,16),F(1,16))))for i in range(16))
def prod(A,B):
    c=defaultdict(F)
    for (i,j),x in A.items():
        for (a,b),y in B.items():c[i+a,j+b]+=x*y
    return c
def integ(a,l,r):
    out=[]
    for (i,j),x in a.items():
        L=compose([0]*(j+1)+[1],*l)
        R=compose([0]*(j+1)+[1],*r)
        out=add(out,[0]*i+[x*(t-s)/(2*j+2) for s,t in zip(L,R)])
    return out
leg=[[F(1)],[F(0),F(1)]]
for i in range(2,5):leg.append([z/i for z in add([0]+[(2*i-1)*v for v in leg[-1]],[-(i-1)*v for v in leg[-2]])])
q=defaultdict(F,{(0,0):F(1),(1,0):F(1),(0,1):F(2)})
for i in range(5):
    for j in range(5-i):
        v=sum(a*b*fac(r)*fac(s)/fac(r+s+3)for r,a in enumerate(compose(leg[i],-1,2))for s,b in enumerate(compose(leg[j],-1,1)))*2*(2*i+1)*(2*j+1)
        for r,a in enumerate(leg[i]):
            for s,b in enumerate(leg[j]):q[r,s]+=v*a*b
print(dict(q))
ref={(0,0):F(101,112),(1,0):F(7,8),(0,1):F(29,16),(0,2):F(117,112),
     (0,3):F(-35,48),(1,1):F(81,80),(1,2):F(-9,8),(1,3):F(3,16),
     (2,0):F(33,112),(2,1):F(-3,8),(2,2):F(-15,112),(3,1):F(-1,8)}
assert {k:v for k,v in q.items() if v}==ref
assert sum(map(abs,q.values()))+4<13
for rev in (0,1):
    for lo,hi in ((-1,0),(0,1)):
        f={(j,i)if rev else (i,j):x for (i,j),x in q.items()}
        zero=(-1,-2) if rev and hi==0 else ((-1,0) if rev else (F(-1,2),F(-1,2)))
        val=[[],[]]
        for sign,l,r in ((1,(-1,0),zero),(-1,zero,(1,0))):
            e=f.copy()
            e[0,0]+=sign;e[0,1]+=sign*(1 if rev else 2);e[1,0]+=sign*(2 if rev else 1)
            val[0]=add(val[0],integ(e,l,r))
            val[1]=add(val[1],integ(prod(e,e),l,r))
        print(rev,lo,'mean',val[0],'rms',float(upper(compose(val[1],lo,1)))**.5)
        assert upper(compose(val[1],lo,1))<F(784,10000)
        for sign in [-1,1]:
            assert upper(compose([sign*z for z in val[0]],lo,1)) <= (F(1,20) if rev else 0)

