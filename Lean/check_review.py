"""Validate source coverage and the output of three separately elaborated Lean clients."""
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLIENTS = {
    "FeedbackDMC": ("AuditFeedbackDMC.lean", 79),
    "IndependentReview": ("IndependentReview.lean", 21),
    "RateChecks": ("Audit.lean", 513),
}
FLAGS = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "-DautoImplicit=false"]
RISK = re.compile(
    r"\b(sorry|admit|axiom|native_decide|sorryAx|implemented_by|ofReduceBool|ofReduceNat|trustCompiler)\b"
    r"|^\s*(?:@\[[^\]]+\]\s*)?(opaque|constant|unsafe|partial|initialize|builtin_initialize|"
    r"run_cmd|syntax|macro|elab|#eval|#run)\b", re.MULTILINE
)


def source_scan():
    paths = [HERE / file for file, _ in CLIENTS.values()]
    for prefix, count in (("FeedbackDMC", 40), ("RateChecks", 75)):
        files = [HERE / (prefix + ".lean"), *sorted((HERE / prefix).rglob("*.lean"))]
        if len(files) != count or any(not p.is_file() for p in files):
            raise ValueError(f"Unexpected module inventory in {prefix}")
        paths.extend(files)
        print(prefix, len(files), "modules,", sum(len(p.read_bytes().splitlines()) for p in files), "lines")
    for p in paths:
        hit = RISK.search(p.read_text(encoding="utf-8"))
        if hit:
            raise ValueError(f"Inspect {p.name}: {hit.group().strip()}")
    print("Source scan passed for", len(paths), "files. Kernel checks follow.", flush=True)


def check_client(namespace):
    name, count = CLIENTS[namespace]
    names = re.findall(r"^#print axioms (\S+)", (HERE/name).read_text(encoding="utf-8"), re.M)
    names = [n if n.startswith(namespace + ".") else namespace + "." + n for n in names]
    if len(names) != count or len(set(names)) != count:
        raise ValueError(f"Expected {count} distinct names in {name}")
    p = subprocess.run([*FLAGS, name], cwd=HERE, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, file=sys.stderr)
        p.check_returncode()
    seen = {}
    for m in re.finditer(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$", p.stdout, re.M):
        key = m[1]
        deps = {s.strip() for s in (m[2] or "").split(",") if s.strip()}
        if key in seen or not deps <= ALLOWED:
            raise ValueError(f"Duplicate name or unexpected dependencies: {key} {deps}")
        seen[key] = deps
    if set(names) != seen.keys():
        print(p.stdout, file=sys.stderr)
        raise ValueError(f"Axiom coverage mismatch: {set(names) ^ seen.keys()}")
    for key in names:
        print(key, ",".join(sorted(seen[key])) or "(none)")
    print(f"PASS {namespace} | {count} distinct reports | axioms {sorted(set().union(*seen.values()))}",
          flush=True)


if __name__ == "__main__":
    source_scan()
    for client in CLIENTS:
        check_client(client)

