"""Copy to a fresh directory and run the complete certificate, leaving the supplied files intact."""
from pathlib import Path
import subprocess, sys, shutil, tempfile, hashlib
src=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Assertions are required")
for line in (src/'CHECKSUMS').read_text(encoding='ascii').splitlines():
    h,name=line.split('  ',1)
    assert hashlib.sha256((src/name).read_bytes()).hexdigest()==h,name
dest=Path(tempfile.mkdtemp(prefix="B2_"))
for f in src.iterdir():
    if f.is_file():shutil.copy2(f,dest/f.name)
print('Verification in',dest,flush=True)
for f in ('profile_input.py','run.py'):
    subprocess.run([sys.executable,'-B',f],cwd=dest,check=True)
assert (dest/'result.txt').read_text().rstrip().endswith('PASS: -1.28 < B2 < -1.01')
print('OK',dest/'result.txt')

