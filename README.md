# Fixed-length feedback reliability of finite discrete memoryless channels

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25298406.svg)](https://doi.org/10.5281/zenodo.25298406)

**Independent review revision R1 · 16 December 2026 · Lean 4.36.0 and Mathlib v4.36.0**

[Full Preprint PDF (54p, R2)](paper/Paper-1-R2-Full.pdf) · [IEEE Review PDF (49p, R2)](paper/Paper-1-R2-IEEE-Review.pdf) · [IEEE Two-Column PDF (22p, R2)](paper/Paper-1-R2-IEEE-Two-Column.pdf) · [Paper Source & R2 Checks](paper/README.md)

[Chinese referee report](review/REPORT.zh-CN.md) · [Paper and code map](PAPER_MAP.md) · [Main theorems](Lean/FeedbackDMC/Main.lean) · [Independent checks](Lean/IndependentReview.lean) · [Verification log](review/verify-final.log)

This is an independently reviewed revision (R1) of the `dmc-feedback-reliability` Lean 4 library accompanying the G20 candidate manuscript. The manuscript was developed with GPT, the end-to-end Lean 4 formalization was constructed with Gemini, and independent cross-audit and R1 revisions were performed with Codex. The manuscript and archive identifiers are recorded in [the snapshot check](review/snapshot.log). This release makes no claim of external peer review, academic priority, or official endorsement. Citation metadata is provided in [CITATION.cff](CITATION.cff); released under the [MIT License](LICENSE).

## Result and conventions

A message and the preceding outputs determine each input. The decoder returns a single message after exactly $n$ uses. We minimize uniform average error and maximum conditional error separately over deterministic codes. All logarithms are natural and the error exponent of a zero error probability is $+\infty$.

For each **fixed** $R>0$ and $M_n=\lceil\exp(nR)\rceil$, both optimal exponents converge to the same extended real number. See `general_finite_dmc_exact_reliability` and `general_finite_dmc_exact_classification`. The convergence is pointwise in the channel and the rate. Let $r$ be the largest number of pairwise disjoint positive row supports, $1/\kappa$ the minimum over input distributions of the largest column support load, and $R_0=\log\kappa$.

| Hypotheses | Limit |
|---|---|
| $r=1$ | The smoothed record-game limit. For a strictly positive table it is the record-game value itself. |
| $r\ge2,\ R<R_0$ | $+\infty$, with zero error eventually. |
| $r\ge2,\ R>R_0$ | $E_{\rm sp}(W,R)$. |
| $r=\kappa\ge2,\ R=R_0$ | $+\infty$, with zero error at every length. |
| $2\le r<\kappa,\ R=R_0$ | The limit of the maximum feasible rational DQ targets. For each admissible bundle of rational accuracy $0<e<1/100$, the error is at most $10e$. |

`critical_rational_limit` states the last conclusion without naming an operational limsup on its right-hand side. It includes existence of admissible parameters, optimality over the finite rational target grid, and convergence along every admissible sequence. The code is a mathematical formalization using classical choices. It does not supply an executable precision-to-LP solver for arbitrary real channels.

**Three conventions require care.**

* Under the literal ceiling at $R=0$ there is one message. R1 sets the exact-count value to $+\infty$ and proves `exact_zero_rate` and `general_finite_dmc_exact_reliability_nonneg`.
* Under DI (2), $M_n\to\infty$ is required at zero. The rate condition is $\liminf_n \log(M_n)/n\ge R$. The theorem gives a sequence attaining the value and a limsup upper bound for every qualifying sequence. It does not assert that every qualifying sequence attains it.
* The smoothing limit uses the strictly positive channel exponent first and then removes the perturbation. For the duplicated 5-cycle at $R_0=\log(5/2)$, the exact-count, smoothing and rate-limit values are $\log32$, $\log4$ and $+\infty$ respectively.

For DM convergence to $E_{\rm sp}(W,R_0)$, require $r\ge2$, $M_n/\kappa^n\to\infty$ **and** $\log M_n/n\to R_0$. The ratio condition alone yields an upper bound. The file `IndependentReview.lean` proves a counterexample to the abbreviated convergence claim. For DY, the equality criterion for the normalized exponent requires a realizable triple and $t<1$. When $t=1$ the normalized value is one. The precise conditions for the static comparison and the scope of the DW example are in [PAPER_MAP.md](PAPER_MAP.md).

## Reproduce

Use a Linux or WSL checkout, Bash, Python 3.10 or later, Git, GNU coreutils and elan. The Lean toolchain must contain `leanexport`, `nanoda_bin` and `leanchecker` under `$(lean --print-prefix)/bin`. Their versions and paths are recorded in [toolchain.log](review/toolchain.log) and the verification logs. Restore the pinned dependencies and Mathlib cache if needed. From the extracted directory run

~~~bash
sha256sum --check --quiet SHA256SUMS
(cd Lean && lake exe cache get)
LEAN_NUM_THREADS=3 bash Lean/verify_all.sh
~~~

The build permits a lower thread count. Replay and external export use a single Lean thread. The script builds both libraries with warnings treated as errors, checks the module inventory and axiom reports for 79 library roots, 21 independent checks and 513 base roots, replays local project declarations, then checks each exported library slice with NanoDa and Lean's default kernel. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Counts of library declarations, theorem entries, exported entries and checker objects have different denominators.

* [Baseline log](review/verify-baseline.log) records the original script run with an empty project build directory and cached external dependencies.
* [Intermediate build](review/rebuild.log) and [final run](review/verify-final.log) used incremental recompilation from that review build. The original supplier's compiled project files were never loaded.
* [Declaration index](review/declarations.tsv) and [dependency paths](review/proof_paths.tsv) support targeted inspection. [The review notes](review/README.md) give commands and explain the files. The original negative test only targets the baseline.

## Review standard

The local review uses the [Google DeepMind statement guide](https://github.com/google-deepmind/formal-conjectures/blob/main/STATEMENTS.md) and [proof guide](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md) for source alignment, edge cases and proof checks. The paper map follows the traceability principles in [Formal Papers](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md). This standalone library retains its own module structure. A canonical publication URL, permissions and any upstream submission metadata are outside this review.
