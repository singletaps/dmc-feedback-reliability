"""Run after verify.sh. Check the exported proof terms using two checkers."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def exported_roots(path, required):
    names = {0: ""}
    thms = set()
    axioms = set()
    digest = sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":', b'{"meta":')):
                continue
            entry = json.loads(line)
            if "meta" in entry:
                print(entry["meta"], flush=True)
            if "in" in entry:
                data = entry.get("str", entry.get("num"))
                atom = str(data.get("str", data.get("i")))
                pre = names[data["pre"]]
                names[entry["in"]] = pre + ("." if pre else "") + atom
            if "thm" in entry:
                thms.add(names[entry["thm"]["name"]])
            if "axiom" in entry:
                axioms.add(names[entry["axiom"]["name"]])
    if not required.issubset(thms):
        raise ValueError(f"missing theorem roots: {required-thms}")
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"unexpected axiom set: {axioms}")
    print("Export SHA-256", digest.hexdigest(), flush=True)
    print("All", len(required), "named roots found. Axioms", sorted(axioms), flush=True)


def main():
    os.chdir(Path(__file__).resolve().parent)
    os.environ["LEAN_NUM_THREADS"] = "1"
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    tools = Path(prefix) / "bin"
    roots = [s.split()[2] for s in Path("Audit.lean").read_text().splitlines()
             if s.startswith("#print axioms ")]
    prefixes = {"BandCurve": "AllRates.", "Relative": "AllRates.",
                "LeaderTree": "Leader.", "PolarBound": "Leader.", "Pools": "Leader."}
    prefixes.update({name: "Horizon." for name in ['Horizon', 'Regroup', 'ImplicitRoot', 'Curvature', 'MultiStage']})
    prefixes.update({name: "SecondOrder." for name in ['FirstSingleton', 'Layered', 'RightExpansion', 'EntropyTilt', 'Cubic']})
    prefixes.update({name: "LocalCurve." for name in ['LocalCurve', 'LocalHorizon']})
    prefixes.update({name: "Scale." for name in ['RankKernel', 'BlockDual', 'Doubling', 'ScaleBudget', 'Transfer', 'EndpointJump']})
    prefixes.update({name: "Records." for name in ['RecordLimit', 'RecordScalar', 'RecordDepth', 'RecordMatch', 'RecordLayers']})
    prefixes.update({name: "Boundary." for name in ['HiddenRow', 'ClockBudget', 'BoundaryLimit', 'CriticalMix', 'PriceBlocks', 'TwoCliques']})
    prefixes.update({name: "Endpoint." for name in ['EndpointEnergy', 'EndpointLimit', 'EndpointSplit', 'EndpointGain', 'EndpointCopies']})
    declared = {"RateChecks." + prefixes.get(p.stem, "") + name
                for p in Path("RateChecks").glob("*.lean")
                for name in re.findall(r"^(?:theorem|lemma) (\w+)", p.read_text(), re.M)}
    if declared != set(roots) or len(roots) != 513:
        raise ValueError("named theorem manifest mismatch")
    print(subprocess.check_output([tools / "nanoda_bin", "--help"],
                                  text=True).splitlines()[0], flush=True)
    with tempfile.TemporaryDirectory(prefix="rates-") as temp:
        path = Path(temp) / "proofs.ndjson"
        with path.open("wb") as export:
            subprocess.run(["lake", "env", tools / "leanexport", "RateChecks", "--", *roots],
                           stdout=export, check=True)
        exported_roots(path, declared)
        with path.open("rb") as export:
            subprocess.run([tools / "nanoda_bin", "nanoda.json"], stdin=export, check=True)
        subprocess.run([tools / "leanchecker", "--from-export", path], check=True)
    print("PASS")


if __name__ == "__main__":
    main()
