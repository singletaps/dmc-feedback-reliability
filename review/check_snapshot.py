"""Check a baseline package, the G20 snapshot and the independent DZ fixture.
Usage: python3 review/check_snapshot.py BASELINE_DIR G20_DIR
"""
import json
import re
import sys
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

here = Path(__file__).resolve().parent
revised = here.parent
def digest(f):
    return sha256(f.read_bytes()).hexdigest()

def inventory(d, expected, count, strict=False):
    manifest = d / "SHA256SUMS"
    if digest(manifest) != expected:
        raise ValueError("Unrecognized snapshot of "+d.name)
    hashes = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        hx, name = line.split("  ", 1)
        path = d / name
        if name in hashes or not path.resolve().is_relative_to(d.resolve()) or digest(path) != hx:
            raise ValueError("Mismatch: "+name)
        hashes[name] = hx
    if len(hashes)!=count:
        raise ValueError("Unexpected manifest size")
    if strict:
        actual = {p.relative_to(d).as_posix() for p in d.rglob("*") if p.is_file()}
        if actual!=set(hashes) | {"SHA256SUMS"}:
            raise ValueError("Unexpected baseline paths "+str(actual ^ (set(hashes)|{"SHA256SUMS"})))
    print("Manifest",expected,"verified",len(hashes),"files")
    return hashes

def rate_hashes(d):
    lean = d/"Lean"
    return {p.relative_to(lean).as_posix(): digest(p) for p in
            [lean/"RateChecks.lean", *sorted((lean/"RateChecks").rglob("*.lean"))]}

def main():
    old, g20 = map(Path, sys.argv[1:])
    base=inventory(old, "dd09d1c0727b9511c4af082cef7d4e3f37538a7911633d497617a7355427b0c1", 127, True)
    inventory(g20, "f3c059f93ce2a774ae3e8c4ace0b6e5dbdf40cd44d0ff2314c61d2b235401e8d", 303)
    rates=rate_hashes(g20)
    if len(rates)!=75 or rates != rate_hashes(old) or rates != rate_hashes(revised):
        raise ValueError("RateChecks content mismatch")
    print("75 RateChecks modules byte-identical across all three snapshots")
    for n in (17,18,19):
        earlier=g20.parent/("Asymmetric-DMC-G"+str(n))
        if not earlier.exists(): continue
        overlapping=[p for p in earlier.glob("*.md") if p.name!="README.md" and (g20/p.name).is_file()]
        changes=[p.name for p in overlapping if digest(p)!=digest(g20/p.name)]
        print(f"G{n} / G20 shared Markdown, excluding README.md: {len(overlapping)} files, differences: {changes}")
    dz = json.loads((g20/"asymmetric-47.json").read_text())
    fixture=(revised/"Lean/IndependentReview.lean").read_text(encoding="utf-8")
    numbers=json.loads(fixture.split("def dzTable : List (List ℕ) :=",1)[-1].split("def dzRow",1)[0])
    if len(dz)!=16 or any(len(row)!=13 or sum(map(Fraction,row))!=1 for row in dz):
        raise ValueError("Unexpected G20 matrix")
    if [[94*Fraction(v) for v in row] for row in dz]!=numbers:
        raise ValueError("DZ test data do not match G20")
    print("DZ: 16 x 13 rational entries matched the transcribed test and all 16 row sums equal one")
    sources={p.relative_to(revised).as_posix():digest(p) for p in (revised/"Lean").rglob("*")
             if p.is_file() and ".lake" not in p.parts and "__pycache__" not in p.parts}
    legacy={n: h for n,h in base.items() if n.startswith("Lean/")}
    if set(legacy) - set(sources):
        raise ValueError("Missing files in revision")
    print("New Lean tree files:",sorted(set(sources)-set(legacy)))
    print("Modified Lean tree files:",sorted(n for n in legacy if sources[n]!=legacy[n]))
    print("Unchanged Lean tree files:",sum(sources[n]==legacy[n] for n in legacy))
    oldroots = re.findall(r"^#print axioms (\S+)", (old/"Lean/AuditFeedbackDMC.lean").read_text(), re.M)
    newroots = re.findall(r"^#print axioms (\S+)", (revised/"Lean/AuditFeedbackDMC.lean").read_text(), re.M)
    if len(set(oldroots))!=62 or len(set(newroots))!=79 or newroots[:62]!=oldroots:
        raise ValueError("Named theorem coverage mismatch")
    print("All 62 original roots retained in order. 17 additional roots.")
if __name__=="__main__":
    main()

