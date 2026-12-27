"""Check the input table, without assuming reproducible polynomial fitting."""
from perfil import F,compose,panel,bern,rad
from pathlib import Path
import math
def check():
 lines=iter(Path('tab32_7.txt').read_text().splitlines())
 for l in ('S','u'):
  for i in range(65):
   for b in (1,2,3):
    row=list(map(int,next(lines).split()))
    assert len(row)==9 and max(map(abs,row))<2**53
    q=[F(v,2**45) for v in row[:-1]]+[F(0)]*7
    C,D=F(i,64),F(b,64)
    low,high=max(F(0),C-D),min(F(1),C+D)
    for j in range(int(16*low),math.ceil(16*high)):
     a,c=max(low,F(j,16)),min(high,F(j+1,16))
     assert a<c
     flip=l=='S' and j>=8
     k=15-j if flip else j
     p=compose(panel(l,k),16*(1-a if flip else a)-k,(-16 if flip else 16)*(c-a))
     t=compose(q,(a-C)/D,(c-a)/D)
     error=max(map(abs,bern([x-y for x,y in zip(p,t)])))
     assert error+rad[l]<=F(row[-1],2**54)
 assert not list(lines)
 print('390 checks OK')
if __name__=='__main__':check()

