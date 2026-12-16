"""Run after `lake --wfail build`. Export and check FeedbackDMC flagship proof terms
using the independent Rust checker nanoda_bin and Lean's default kernel via leanchecker."""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile


def exported_roots(path: Path, required: set[str]):
    names = {0: ""}
    thms = set()
    axioms = set()
    decl_count = 0
    digest = sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":', b'{"def":', b'{"ind":', b'{"meta":')):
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
                decl_count += 1
            elif "def" in entry or "ind" in entry:
                decl_count += 1
            elif "axiom" in entry:
                axioms.add(names[entry["axiom"]["name"]])
                decl_count += 1
    if not required.issubset(thms):
        raise ValueError(f"missing theorem roots: {sorted(required - thms)}")
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"unexpected axiom set: {sorted(axioms)}")
    print(f"Export SHA-256: {digest.hexdigest()}", flush=True)
    print(f"Exported declarations: {decl_count} ({len(thms)} theorems)", flush=True)
    print(f"All {len(required)} named flagship roots found. Axioms: {sorted(axioms)}", flush=True)


def main():
    os.chdir(Path(__file__).resolve().parent)
    os.environ["LEAN_NUM_THREADS"] = "1"
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    tools = Path(prefix) / "bin"
    roots = [
        s.split()[2]
        for s in Path("AuditFeedbackDMC.lean").read_text(encoding="utf-8").splitlines()
        if s.startswith("#print axioms ")
    ]
    if len(roots) != 79 or len(set(roots)) != 79:
        raise ValueError("expected 79 distinct FeedbackDMC targets")
    print(
        subprocess.check_output([tools / "nanoda_bin", "--help"], text=True).splitlines()[0],
        flush=True,
    )
    with tempfile.TemporaryDirectory(prefix="feedback-dmc-") as temp:
        path = Path(temp) / "proofs.ndjson"
        with path.open("wb") as export:
            subprocess.run(
                ["lake", "env", tools / "leanexport", "FeedbackDMC", "--", *roots],
                stdout=export,
                check=True,
            )
        exported_roots(path, set(roots))
        with path.open("rb") as export:
            subprocess.run([tools / "nanoda_bin", "nanoda_feedback_dmc.json"], stdin=export, check=True)
        print("nanoda_bin: PASS", flush=True)
        subprocess.run([tools / "leanchecker", "--from-export", path], check=True)
        print("leanchecker --from-export: PASS", flush=True)
    print("EXTERNAL CHECK PASS")


if __name__ == "__main__":
    main()
