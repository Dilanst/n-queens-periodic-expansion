"""Tablas de polinomios con radios racionales, sin cálculo de la raíz del perfil."""
from fractions import Fraction as F
import hashlib, math, json,sys
from math import factorial as fac, comb
from pathlib import Path
from functools import lru_cache
import numpy as np
raw=Path('candidato_M16d14.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='25d0bae0401917dc8c165890557ac9c05fd13754e89b2df720b54f06ceb36816'
data=json.loads(raw)
rad={'S':F(3,10**15),'u':F(5,10**16)}
def compose(a,x,y):
    return [sum(c*comb(i,j)*x**(i-j)*y**j for i,c in enumerate(a) if i>=j) for j in range(len(a))]
def bern(a):
    return [sum(a[j]*F(comb(i,j),comb(len(a)-1,j)) for j in range(i+1)) for i in range(len(a))]
@lru_cache(None)
def panel(l,k):
    s=list(map(int,data['valores'][l][14*k:14*k+15]))
    a=[F(0)]*15; b=[1]
    for j in range(15):
        for i,w in enumerate(b): a[i]+=F(w*s[0],int(data['escala'])*fac(j))
        b=[14*y-j*x for x,y in zip(b+[0],[0]+b)]
        s=[u-v for v,u in zip(s,s[1:])]
    return a
def ev(l,x):
    x=np.abs(x)
    if l=='S':x=np.minimum(x,1-x)
    u=16*x
    A=np.array([list(map(float,panel(l,k))) for k in range(8 if l=='S' else 16)])
    i=np.floor(u).astype(int).clip(0,len(A)-1)
    return np.polynomial.polynomial.polyval(u-i,A[i].T,tensor=False)
def bounds(l,center,width,degree,lo,hi):
    lo=max(F(0),lo);hi=min(F(1),hi)
    assert lo<=hi and width>0
    if lo==hi:
        k=min(15,int(lo*16))
        if l=='S' and k>=8:k=15-k;lo=1-lo
        exact=compose(panel(l,k),16*lo-k,0)[0]
        q=[int(exact*(2**45))]+[0]*degree
        return q,rad[l]+F(1,2**45)
    xs=np.cos(np.pi*(np.arange(degree+1)+.5)/(degree+1))
    ys=ev(l,float((hi+lo)/2)+float((hi-lo)/2)*xs)
    poly=np.polynomial.polynomial.polyfit(xs,ys,degree)
    sc=(hi-lo)/2
    v=compose(list(map(float,poly)),float((center-(hi+lo)/2)/sc),float(width/sc))
    q=[round(2**45*z) for z in v]
    assert max(map(abs,q))<2**53
    Y=list(F(x,2**45) for x in q)
    err=0
    for i in range(int(lo*16),math.ceil(hi*16)):
        a=max(lo,F(i,16));b=min(hi,F(i+1,16))
        if b<=a:continue
        co=compose(Y,(a-center)/width,(b-a)/width)
        rev=l=='S' and i>=8
        c=compose(panel(l,15-i if rev else i),16*(1-a)-(15-i) if rev else 16*a-i,(-16 if rev else 16)*(b-a))
        err=max(err,max(map(abs,bern([v-u for v,u in zip(c,co+[0]*(15-len(co)))]))))
    return q,err+rad[l]
if __name__=='__main__':
    m=int(sys.argv[1]);degree=int(sys.argv[2])
    # centre en unités de 1/(2m). Largeur = 1/(2m) ou 1/m
    with open('tab%d_%d.txt'%(m,degree),'w') as file:
        for l in ('S','u'):
            for i in range(2*m+1):
                for b in (1,2,3):
                    q,err=bounds(l,F(i,2*m),F(b,2*m),degree,F(i-b,2*m),F(i+b,2*m))
                    print(*q,math.ceil(err*2**54),file=file)
    print('OK',m,degree)


