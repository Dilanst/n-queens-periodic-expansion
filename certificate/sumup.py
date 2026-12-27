"""Enclose the total from the individual printed rows. No external counts."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,floor
import sys
if not __debug__:raise RuntimeError('Assertions must be enabled')
rows=Path(sys.argv[1] if len(sys.argv)>1 else 'rows.txt').read_text(encoding='utf-8-sig').splitlines()
expected=Path('inventory.txt').read_text(encoding='utf-8-sig').splitlines()
assert len(expected)==len(set(expected))==49 and len(rows)==50 and rows[-1].startswith('TOTAL ')
components=[]
for name,line in zip(expected,rows):
 tag,d,c,r,count,_elapsed=line.split()
 assert tag==name and int(d) in (1,2,3,4) and 0<int(count)<10**9
 c=F(c);r=F(r)
 assert abs(c)<100 and 0<=r<1
 components.append((c,r+F(1,10**9)))
def combine(label,a):
 c=sum(x for x,e in a);e=sum(e for x,e in a)
 lo=floor((c-e)*10**6);hi=ceil((c+e)*10**6)
 print('%-15s %+.9f  %.9f  [%+.6f,%+.6f]'%(label,float(c),float(e),lo/1e6,hi/1e6))
 return c-e,c+e
first=0
for name,n in zip(['roots','one','different','middle-O','middle-C','local','J0J1','T2-id','T2-C','T2-D','T3','adjoint'],[1,6,3,2,12,5,1,1,4,5,5,4]):
 combine(name,components[first:first+n])
 first+=n
assert first==len(components)
combine('T1',components[:24]);combine('other',components[24:])
lo,hi=combine('B2',components)
assert lo>F(-128,100) and hi<F(-101,100)
print('PASS: -1.28 < B2 < -1.01')

