# Manuscript correspondence and scope

The reference snapshot is the 16 December 2026 local candidate manuscript **G20　有限非对称 DMC 的固定长度反馈可靠性函数**. Its directory is `outputs/Asymmetric-DMC-G20/` in the previous research workspace. The [source manifest](review/G20.SHA256SUMS) identifies the files. The [snapshot comparison](review/snapshot.log) also checks the earlier G17–G19 files with matching names. There is no public manuscript identifier in the supplied material. Line numbers below refer to R1, counting from one. Code paths start at [Lean/FeedbackDMC](Lean/FeedbackDMC/).

## Operational correspondence

| Source | Declaration or file | Scope and review result |
|---|---|---|
| G20 `README.md` 5–29, DP §1 | [FeedbackCode](Lean/FeedbackDMC/FeedbackCode.lean) 42–137, 271–319, 443–457, 622–695, 1156–1188 | Finite real stochastic rows. Inputs are nonempty in the main results. Output nonemptiness follows from a row sum. Zero-based step $t$ sees precisely $t$ previous outputs. The product is over $n$ channel uses. The two minima are attained separately. |
| DP §1, DI 5–15 | [SupportGeom](Lean/FeedbackDMC/SupportGeom.lean) 47–51, 68–172, 198–211, 303–306, 422–434, 491, 557–603, 1283–1296, 1334, 1463, 1966–2023 | The incidence game is rational but has the same minimum over real distributions. The Gallager minimum is attained and positive. Price zero gives zero, permitting use of the nonnegative extended supremum. |
| DP 7 and DD 19 | [IndependentReview](Lean/IndependentReview.lean) 244–282 | The limit theorem works without deleting zero columns. Operational errors, $r$, $\kappa$ and sphere packing are invariant to trimming. Pointwise equality of the two finite-$A$ smoothing tables is not needed. |
| DP §4 and DI §§1–3 | [Main](Lean/FeedbackDMC/Main.lean) 59–98, 108, 170, 245, 401, 510, 531 | The original positive-rate five cases remain. Exact zero gives a single message. DI (2) uses diverging counts and gives an attaining sequence plus a converse. |
| DP §§1,4 | [Main](Lean/FeedbackDMC/Main.lean) 547 and [CriticalMainDP](Lean/FeedbackDMC/TrackD/CriticalMainDP.lean) 46–48, 171–197, 269–312 | The auxiliary real `criticalExp` is an operational limsup. The existence, rational maximum, error and limit assertions are proved separately and collected in `critical_rational_limit`. |

## Proof and example map

The ranges in the first column refer to **ordinal positions** in [the 79-root index](review/declarations.tsv), excluding its header. Every entry lists the source module and the declaration's starting line. File titles are the local manuscript identifiers.

| Entries | Manuscript | Lean correspondence |
|---|---|---|
| 1–4, 63–65 | DP `精确临界消息数的极限公式.md`, DI `零转移的连续性与反馈延迟.md` | Unified exact-count, rate-limit and smoothing results. The extension to literal rate zero is explicit. |
| 5, 10–16 | CT `不含码树的全速率公式.md`, CU `标量更新与时间细分.md`, CV `从有限维博弈构造真实反馈码.md`, CW `任意反馈码给出的博弈下界.md` | [RecordGame](Lean/FeedbackDMC/TrackA/RecordGame.lean) 411, 532, 583, 823–849. The order is reorganization, assignment, then a common output distribution and successors. Take the infimum in time resolution before the supremum in capacity. |
| 17–21, 76–79 | CX `有限网格与误差保证.md`, CY `球形界与有限消息层.md`, P `一般正信道的零速率指数.md` | [GridApproxCX](Lean/FeedbackDMC/TrackA/GridApproxCX.lean) 2345, [LayersCY](Lean/FeedbackDMC/TrackA/LayersCY.lean) 530, 538, 634, 1095, 1760, 2031. [FixedMessages](Lean/FeedbackDMC/TrackA/FixedMessages.lean) 396, 422 proves P (2) and fixed-$m$ convergence for both operational criteria. |
| 6, 22 | CZ `二元信道需要任意多层.md` | [BinaryDepthCZ](Lean/FeedbackDMC/TrackA/BinaryDepthCZ.lean) 74, 1762. For each $K\ge3$ the channel may depend on $K$. |
| 23–29, 8 | DD `两两相交支撑的全速率公式.md`, DH `跨时钟比较与末端还原.md`, DI §5 | [MainTheoremDD](Lean/FeedbackDMC/TrackB/MainTheoremDD.lean). At $r=1$ the supremum along integer smoothing parameters agrees with the real-parameter limit. The error bound requires $0<t\le1/C$ and $A\ge t^{-240}$. |
| 30–37, 40 | CQ `有不交行对的非奇异端点.md`, R `有零转移的正速率逆界.md`, DI | [ZeroError](Lean/FeedbackDMC/TrackC/ZeroError.lean), [SuperCritical](Lean/FeedbackDMC/TrackC/SuperCritical.lean), [Smoothing](Lean/FeedbackDMC/TrackC/Smoothing.lean), [DelayStability](Lean/FeedbackDMC/TrackC/DelayStability.lean). Use the extended value below $R_0$. |
| 38–39, 66 | DI §4 | [DelayedRateLimit](Lean/FeedbackDMC/TrackC/DelayedRateLimit.lean) 30 adds the rate-limit endpoint for $r\ge2$, $1\le\ell_n=o(n)$. Its count can vary. No assertion for the general delayed exact critical count or the $r=1$ delayed case is included. |
| 7, 41–42 | CR `临界速率的严格跳跃.md` | [OddCycleJump](Lean/FeedbackDMC/TrackC/OddCycleJump.lean) 2233, 2332. The independent review client proves separation of the three conventions in extended reals. |
| 43–45, 67 | DM `临界消息数放大后的统一逆界.md` | [MultiConverseDM](Lean/FeedbackDMC/TrackD/MultiConverseDM.lean) 3764, 3906, 3917, 3961. Only the upper estimate follows from divergent count ratio alone. |
| 46–49 | DS `普通段的整数实现.md`, DT `消去预知输出分布的优势.md`, DR `从任意码树提取临界分配.md`, DU `从临界分配还原反馈码.md` | [ExtractDR](Lean/FeedbackDMC/TrackD/ExtractDR.lean) 153, 5253, [RestoreCodeDU](Lean/FeedbackDMC/TrackD/RestoreCodeDU.lean) 4697, 4747, 4759, 6211, 6864. The final encoder takes a prefix of the prescribed length. |
| 50–55, 73–75 | DQ `临界分配的有限线性规划.md`, DP | [PlanLP](Lean/FeedbackDMC/TrackD/PlanLP.lean) 75–135, 199–209, 228–242, 307–314, 678–735, 1172–1209. The terminal cap applies only for fewer than $J$ jumps. Ordinary and jump children use the same allocation. The parameters include a DM estimate, discharged by entry 44. |
| 56–58, 68–71 | DY `公共副本信道的普适比较.md`, DX `双完全图的严格增益.md` | [UniversalComparisonDY](Lean/FeedbackDMC/TrackD/UniversalComparisonDY.lean) defines a realizable triple and compares normalized exponents. For the common-copy hypotheses the formula applies through $t=1$. For $t\ge1$ use the sphere-packing equality. The saturation criterion assumes $t<1$. The strict gain over the indicated static mixture assumes $a<1-1/\kappa$. |
| 9, 59–62, 72 | DZ `十六输入非对称信道的临界公式.md`, DW `双完全图的无量纲公式.md` | `beta4 = universalF 4 (1/2) (1/4)`. The concrete double-$K_4$ and asymmetric families share this coefficient. The 208-entry check is at $\epsilon=1/2$. The general DZ theorem is for every $0<\epsilon<1$. |

## Scope of the claims

The DQ grid is indexed by a finite type, so repeated representatives are permitted. An inactive column with zero probability can remain in the alphabet. The positive-rate classification and independent trimming checks cover these choices. The real-valued convenience definitions must be used in their proved domains. In particular, `spherePackingReal` uses `toReal` and the real error expressions use `Real.log`. Use the public extended versions when an exponent may be infinite.

The repository proves the general DP statement and a quantitative approximation using admissible bundles. It does not certify execution of the Python LP solver in G20, the full DV effective parameter algorithm, the separate DW two-successor sequence $b_N$ for every $k$, or the entire backlog of historical manuscripts. The DX gain theorem is conditional on the relevant base-channel invariants. Concrete instantiation in this library covers $k=4$.
