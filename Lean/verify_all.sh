#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export PYTHONDONTWRITEBYTECODE=1
echo "=== 1. Build RateChecks + FeedbackDMC (--wfail) ==="
lean --version
lake --wfail build
echo "=== 2. Scan sources, check 79 library roots, 21 review results and 513 RateChecks roots ==="
python3 check_review.py
echo "=== 3. Replay FeedbackDMC and audit its transitive axioms ==="
lake env lean -j1 -DwarningAsError=true --run ReplayFeedbackDMC.lean FeedbackDMC
echo "=== 4. Replay RateChecks and audit its transitive axioms ==="
lake env lean -j1 -DwarningAsError=true --run Replay.lean RateChecks
echo "=== 5. Export 79 FeedbackDMC roots and check with NanoDa and the default Lean kernel ==="
python3 external_feedback_dmc.py
echo "=== 6. Export 513 RateChecks roots and check with both implementations ==="
python3 external.py
echo "=== ALL CHECKS PASSED ==="
