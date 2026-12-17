"""Verify the three R2 padding lemmas against a local, built R1 Lean project.

Usage from the directory containing the R1 lakefile.toml
    python3 /path/to/checks/verify_padding.py
Use a configured R1 toolchain with leanexport, nanoda_bin and leanchecker.
The export is temporary. No R1 source files are modified.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
project = Path.cwd()
client = Path(__file__).resolve().with_name("PaddingBoundR2.lean")
if not (project / "external_feedback_dmc.py").is_file():
    raise SystemExit("Run this script from the reviewed R1 Lean project directory.")
sys.path.insert(0, str(project))
from external_feedback_dmc import exported_roots

roots = ["Paper1R2.positive_tail_floor", "Paper1R2.positive_tail_log",
         "Paper1R2.coupled_tail_log"]
if [s.split()[2] for s in client.read_text().splitlines()
        if s.startswith("#print axioms ")] != roots:
    raise ValueError("The R2 proof must audit precisely the three expected roots.")
os.environ["LEAN_NUM_THREADS"] = "1"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
print("Paper 1 R2 | Positive unnormalized likelihood tails", flush=True)
print("Client SHA-256:", hashlib.sha256(client.read_bytes()).hexdigest(), flush=True)
subprocess.run(["lean", "--version"], check=True)
print(subprocess.check_output([tools / "nanoda_bin", "--help"], text=True).splitlines()[0],
      flush=True)
with tempfile.TemporaryDirectory(prefix="paper1-r2-") as tmp:
    d = Path(tmp)
    src = d / client.name
    shutil.copyfile(client, src)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                    "-R", d, "-o", src.with_suffix(".olean"), src], check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(d) + os.pathsep + subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    export = d / "proofs.ndjson"
    with export.open("wb") as stream:
        subprocess.run([tools / "leanexport", client.stem, "--", *roots],
                       env=env, stdout=stream, check=True)
    exported_roots(export, set(roots))
    config = json.loads((project / "nanoda_feedback_dmc.json").read_text())
    config["pp_declars"] = roots
    cfg = d / "padding.json"
    cfg.write_text(json.dumps(config))
    with export.open("rb") as stream:
        subprocess.run([tools / "nanoda_bin", cfg], stdin=stream, check=True)
    print("nanoda_bin PASS", flush=True)
    subprocess.run([tools / "leanchecker", "--from-export", export], check=True)
    print("leanchecker --from-export PASS", flush=True)
print("All three R2 roots passed both checks.")

