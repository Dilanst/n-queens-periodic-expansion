"""Compares the files in fuentes with fuentes.sha256 and checks that every import is in the list."""
import hashlib
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LIBRARY = {"Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible"}

files = {}
for line in (ROOT/"fuentes.sha256").read_text(encoding="utf-8").splitlines():
    digest, name = line.split("  ", 1)
    path = ROOT/name
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, "different file: " + name
    files[name[len("fuentes/"):-len(".lean")].replace("/", ".")] = path
assert set((ROOT/"fuentes").rglob("*.lean")) == set(files.values()), "the list and the folder differ"
for module, path in files.items():
    for names in re.findall(r"^import[ \t]+(.+?)[ \t\r]*$", path.read_text(encoding="utf-8-sig"), re.M):
        for name in names.split():
            assert name.split(".")[0] in LIBRARY or name in files, module + " imports " + name
print(len(files), "modules: fingerprints and imports checked.")
