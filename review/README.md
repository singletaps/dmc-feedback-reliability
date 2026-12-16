# Rechecking R1

Run the commands in the [project README](../README.md) on a fresh extraction. The project consists of `Lean/FeedbackDMC.lean`, its submodules and the unchanged `RateChecks` base. The independent client is elaborated separately. The tools here help audit the result and are outside both proof libraries.

## What each record covers

| File | Meaning |
|---|---|
| [Original manifest](baseline.SHA256SUMS), [G20 manifest](G20.SHA256SUMS), [snapshot.log](snapshot.log) | SHA-256 identities, exact historical comparisons and the 16×13 matrix fixture. The older manifests name files in their respective original directories. |
| [toolchain.log](toolchain.log) | All nine dependency revisions, tracked-change checks, Lean version and local binary hashes. Each source revision matched the Lake lockfile. The cached dependency oleans were reused. |
| [verify-baseline.log](verify-baseline.log) | Unmodified original script, after a new project build. Includes the nonfatal diagnostic messages from the original DY file. |
| [OriginalGap.lean.txt](OriginalGap.lean.txt), [OriginalGap.log](OriginalGap.log) | Negative control for the **original** definition only. Its conclusion contradicts the repaired definition by design. |
| [rebuild.log](rebuild.log), [verify-final.log](verify-final.log) | Intermediate build changing the delay module, DY and the main theorem. The final script then rebuilds the changed modules again as needed, including the new fixed-message module. The final log is authoritative for R1. |
| [revision.patch](revision.patch) | Unified diff from the original project for the files under `Lean/`. Apply once to an unmodified baseline with `git apply --no-index revision.patch` from its root. The revised README, reviewer material and new checksum manifest are distributed separately from this code diff in the archive. |
| [declarations.tsv](declarations.tsv), [proof_paths.tsv](proof_paths.tsv) | Local dependency inventory and selected shortest paths computed from the compiled declarations. |

## Optional provenance checks

From the extracted R1 root, with the unmodified original source-only directory and the G20 directory available, run

~~~bash
python3 review/check_snapshot.py /path/to/dmc-feedback-reliability /path/to/Asymmetric-DMC-G20
~~~

For the negative control first build a **copy** of the original library. In that copy's `Lean/` run

~~~bash
lake env lean -j1 -DwarningAsError=true -DautoImplicit=false --stdin < /path/to/R1/review/OriginalGap.lean.txt
~~~

For the graph, after a successful R1 build run the following from the R1 root. The second command regenerates the two local TSV files.

~~~bash
(cd Lean && lake env lean -j1 -DwarningAsError=true --run ../review/Trace.lean) > /tmp/dmc-r1-edges.tsv
python3 review/trace_paths.py /tmp/dmc-r1-edges.tsv
~~~

The graph includes the two local libraries, generated entries and private terms. The statement column traverses theorem types and non-theorem bodies, including proof fields bundled in definitions. The full column follows all local type and value edges. Each count includes the starting root. Paths include definition edges, so a path records syntactic reachability, without asserting mathematical necessity. A missing path can result from using a stronger lemma or a different proof. The graph is separate from both the full axiom traversal, which includes outside dependencies, and the checker-specific export counts.

Source scanning is a supplementary check. The stronger checks are eager elaboration with warnings treated as errors, parsed per-theorem axiom lists, local kernel replay with transitive axiom traversal, and checking the same exported roots using NanoDa and Lean's default kernel. The 21 review checks are elaborated and axiom-audited as clients. They are outside the 79-root export. The original and revised logs record successful replays of the G20 base separately.

The patch was applied to another baseline copy and all 130 resulting Lean-tree files matched R1 byte for byte. Git's default whitespace check reported one line ending and two blank lines at end of file. These were retained to preserve the exact compiled snapshot.
