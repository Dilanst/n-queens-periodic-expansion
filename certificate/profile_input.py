"""Standalone check of the archived profile input using the original exact integration routines."""
from paneles import Residuo,bernstein,rango_b,Q,F
from pathlib import Path
import json,hashlib
if not __debug__:raise RuntimeError('Enabled assertions required')
raw=Path('candidato_M16d14.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='25d0bae0401917dc8c165890557ac9c05fd13754e89b2df720b54f06ceb36816'
data=json.loads(raw)
assert int(data['escala'])==Q==10**45
M,d,N=16,14,57
vals={k:list(map(int,v)) for k,v in data['valores'].items()}
res=Residuo(vals,M,d,N)
rho=F(0)
for typ,count in [('S',8),('u',16)]:
    assert len(vals[typ])==count*d+1
    for k in range(count):
        a,b=rango_b(bernstein([F(Y,Q) for Y in vals[typ][k*d:k*d+d+1]]),2)
        assert (1<=a<=b<=5 if typ=='S' else F(1,6)<=a<=b<=1)
    assert res.H%(2*M*N)==0
    for k in range(2*count):
        values=[res.valor(typ,(k*N+j)*(res.H//(2*M*N))) for j in range(N+1)]
        a,b=rango_b(bernstein(values),2)
        rho=max(rho,F(abs(a),res.den),F(abs(b),res.den))
print('residual',float(rho))
assert rho<F(85,10**21)
r=F(43,10**17)
assert 5000*40*r<1 and 5000*(rho+20*r*r)<r
assert 5*r/(1-r)<F(3,10**15) and r/(1-r)<F(5,10**16)
print('continuous profile input OK')

