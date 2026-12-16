#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
lake --wfail build
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean RateChecks
