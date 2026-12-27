"""Reproduction of Appendix J. Use the MSVC x64 developer configuration in build.cmd."""
from pathlib import Path
import os, subprocess as sub, sys, time, hashlib
if not __debug__: raise RuntimeError('Enabled assertions required')
here=Path(__file__).resolve().parent
os.chdir(here)
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
start=time.monotonic()
def sha(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()
def run(args,out):
    print(*args,flush=True)
    with open(out,'wb') as dest:
        sub.run(args,stdout=dest,check=True,timeout=540)
run([sys.executable,'hinge.py'],'limites.txt')
if not Path('tab32_7.txt').exists():run([sys.executable,'perfil.py','32','7'],'perfil.log')
else:run([sys.executable,'verify_table.py'],'perfil.log')
for name in ['mean','cubo']:
    run(['cmd.exe','/d','/c','build.cmd',name,'7'],'build_'+name+'.txt')
run(['.\\mean7.exe','32'],'inverse.txt')
print('matrix',sha('matrix32_7.bin'),flush=True)
run(['.\\cubo7.exe','32','1','4','128','64','32','32'],'rows.txt')
run([sys.executable,'sumup.py'],'result.txt')
print(Path('result.txt').read_text(encoding='utf8'))
print(round(time.monotonic()-start),'seconds')

