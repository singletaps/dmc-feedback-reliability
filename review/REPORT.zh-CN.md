# 一般有限 DMC 固定长度因果无噪反馈可靠性函数
## 独立审查与修补报告 R1

**审查日期**　2026 年 12 月 16 日　　**结论**　正速率主定理通过本轮复核。建议采用 R1 继续交叉审查。

[交付说明](../README.md) · [纸稿对应表](../PAPER_MAP.md) · [总定理](../Lean/FeedbackDMC/Main.lean) · [独立测试](../Lean/IndependentReview.lean) · [源码补丁](revision.patch) · [原版日志](verify-baseline.log) · [R1 日志](verify-final.log)

### 一、审查意见

对任意给定的有限离散无记忆信道 $W$ 和每个固定 $R>0$，强制消息数为 $\lceil e^{nR}\rceil$，分别优化均匀平均错误和最大条件错误。**两列最优指数在扩展非负实数中收敛到相同值，且符合 G20 的五分支分类。** 本轮在指定的三个模型与总定理文件中，未发现会推翻这一正速率结论的模型错位、额外可达性假设或关键量词遗漏。

原版核验成功，同时存在一个可以在 Lean 中证明的定义偏差、一个会产生反例的摘要省略，以及两个辅助结论的衔接缺口。R1 已修补。审查建议如下。

| 级别 | 原版问题 | 处理及证据 |
|---|---|---|
| 重要，公开定义 | 原 `Main.lean` 54–69 把精确消息数函数开放到 $R=0$，却先判断 $r=1$，此时返回有限值。 | R1 先处理 $R=0$，给出 $+\infty$。保留正速率定理签名，另证 `exact_zero_rate` 和 `general_finite_dmc_exact_reliability_nonneg`。 |
| 重要，结论外推 | 原 README 将 $M_n/\kappa^n\to\infty$ 简写为两个指数都趋于临界球形界。 | 恢复 $r\ge2$ 和 $\log M_n/n\to R_0$。原 DM 纸稿和 Lean 定理本已写明。新增五环反例 `dm_rate_is_essential`。 |
| 衔接，P 与 CY | 原 `LayersCY.lean` 634、1095、1760 定义并求出固定消息博弈的极限，零速率层等于该值。这里仍需把这个值和固定 $m$ 的真实误差连接。 | 新增 [FixedMessages.lean](../Lean/FeedbackDMC/TrackA/FixedMessages.lean) 396、422，证明 P (2) 的有限块长界和两项操作极限。 |
| 衔接，DI §4 | 原 `DelayStability.lean` 663、807 处理严格高于和低于临界速率的情形。允许自选消息数的临界零差错陈述没有独立入口。 | 新增 [DelayedRateLimit.lean](../Lean/FeedbackDMC/TrackC/DelayedRateLimit.lean) 30，证明 $r\ge2,\ 0\le R\le R_0$ 时，对任意 $1\le\ell_n=o(n)$ 存在合格零差错序列。 |
| 复现与表述 | 摘要没有完整写出 DY 的条件。原脚本打印公理清单，却未逐条核对输出，也未锁定 62 个互异名字。 | 精确列出适用域。R1 对 79、21、513 项逐名核验，并拒绝重复、漏项和非允许公理。独立重放与核验范围见下文。 |

**原版的零速率反例可复现。** 对任意 $r=1$ 的信道，原函数值为 `ENNReal.ofReal (E_smooth …)`，必定不等于 `⊤`。但 $\lceil e^{0}\rceil=1$，唯一消息总能判对。取一个输入、输出概率为 $(1,0)$ 的信道即可实例化。[原版负向测试](OriginalGap.lean.txt) 的 `original_gap` 和 `actual_witness` 已在原版通过 [Lean 检查](OriginalGap.log)。R1 的同名见证同时证明精确口径为 `⊤`、DI 速率口径为有限值。向 $R=0$ 延伸是本轮新增约定，G20 的五分支原命题只要求 $R>0$。

**DM 速率条件确实不可删。** 复制五环有 6 个输出，$\kappa=5/2$。取 $M_n=2\cdot6^n$。每个接收词最多使一条消息判对，成功概率的均匀平均不超过 $6^n/M_n=1/2$。因此两项错误概率均不小于 $1/2$，指数均趋于 0。此时 $M_n/\kappa^n\to\infty$，而临界球形界是 $\ln4>0$。见 [IndependentReview.lean](../Lean/IndependentReview.lean) 120–191。只给出超常数倍条件时，`DM_superconstant_upper` 给出上界。

### 二、模型与量词逐项核对

基准为用户给定旧工作区 `outputs/Asymmetric-DMC-G20/` 中的 `README.md`、DP、DQ、DI、DD、CT 及所链分稿。G20 有 303 项哈希通过。按同名且排除 README 比较，G17、G18、G19 各有 108、119、132 份 Markdown 与 G20 的对应文件逐字节相同。该比较确定文本版本，不等于逐篇审阅。详见 [快照记录](snapshot.log)。

| 对照对象 | 纸稿要求与 Lean 实现 | 判定 |
|---|---|---|
| 信道 | [FeedbackCode](../Lean/FeedbackDMC/FeedbackCode.lean) 81–84 是非负实数矩阵、逐行和为 1。总定理要求输入非空，输出非空由 [SupportGeom](../Lean/FeedbackDMC/SupportGeom.lean) 47–51 推出。 | 符合。允许非对称、零转移、重复行、全零列。 |
| 编码与译码 | `FeedbackCode.lean` 272–319。零基时刻 $t$ 的函数仅接收编号及 `Fin t → Y`，第一个时刻历史为空。译码器接收完整 $n$ 个输出并返回 `Fin M`。路径概率逐时刻相乘。 | 符合。无提前停止、当步输出泄漏、列表终判或独立随机输入。 |
| 优化 | 同文件 418、443–457、622–695。条件错误对全部误判路径求和，平均除以 $M$，最大值在消息上取。分别对整个确定性码取下确界，$M>0$ 时有有限最优码。 | 符合。两种准则允许不同最优码。 |
| 整数与无穷 | 同文件 1157–1183 及独立测试 63–72。实数形式的 `log 0` 不表示无穷，扩展指数在零误差返回 `⊤`。主定理使用后者。 | 已核验 $\lceil e^{n\ln\kappa}\rceil=\lceil\kappa^n\rceil$。$n=0$ 的除法约定不影响趋于无穷的极限。 |
| 支撑几何 | `SupportGeom.lean` 68–172、198–211、303–306、422–434、557–603。独立测试 74–101 将 $r$ 重述为最大不交行数，将 $1/\kappa$ 重述为实概率向量使所有列负载不超过的最小值。 | 对应 DP §1。使用有理鞍点不缩小允许的实输入分布。 |
| 球形界 | `SupportGeom.lean` 1283–1296、1334、1463、1966–2023。先在输入分布上最小化 Gallager 和，再取负对数，最后对 $\rho\ge0$ 取上确界。 | 符合。$\rho=0$ 给 0。低于 $R_0$ 时必须使用扩展形式，不能直接用 `.toReal`。 |
| 全零列 | DP §1 先删列，DD 允许保留。独立测试 256–265 把两种操作指数、$r$、$\kappa$ 与球形界的删列不变性合并。 | 等价推广。平滑时输出数进入混合系数，不声称删列前后每个有限 $A$ 的平滑表相同。 |
| 极限 | R1 `Main.lean` 108、170、245、401。对每个固定 $W,R$ 断言 `Tendsto`。DI (2) 用一个达到值的序列和对所有合格序列的上极限逆界，$M_n\to\infty$ 防止零速率退化。 | 符合。固定参数逐点收敛。“一致收敛”若指对信道或速率的统一收敛则超出已证范围。 |

独立测试用一对裸函数重写发送和判决规则，直接写出误判路径乘积、两种下确界及零错误分支。`literal_model` 把这套表达式与修补后的全非负速率定理相接。该测试独立重写模型接口，仍调用原库的深层数学证明。

### 三、五分支和证明链

| 固定 $R>0$ 的条件 | 两指标的共同极限 | 实际主要依据 |
|---|---|---|
| $r=1$ | DD 平滑极限。严格正表可直接用 CT。 | DD、DH、CV、CW。CT 对记录数取上确界前，先在固定容量取时间网格极限。 |
| $r\ge2,\ R<R_0$ | $+\infty$，最终零差错 | `zero_error_of_lt_R0` |
| $r\ge2,\ R>R_0$ | $E_{\rm sp}(W,R)$ | `superCritical_exactMsgCount_tendsto` |
| $r=\kappa\ge2,\ R=R_0$ | $+\infty$，每个块长零差错 | `zero_error_of_disjoint_eq_kappa` |
| $2\le r<\kappa,\ R=R_0$ | DQ 有理最大可行目标的极限 | `critical_exact_limit_DP`、`critical_rational_limit` |

取两输入无噪信道可得到 $r=\kappa=2$，其临界速率两侧和等号分支都有实例。带全零列的单行信道和复制五环分别见证第一和第五分支。五环在同一个 $R_0=\ln(5/2)$ 下，精确计数、正表平滑、允许自选速率序列这三种口径依次给出 $\ln32,\ln4,+\infty$。R1 的 `five_cycle_conventions` 在扩展实数中证明三者严格有序。

**临界公式为何有实质内容。** `CriticalMainDP.lean` 46–48 的 `criticalExp` 取平均错误实指数的上极限。只展开这个定义不足以证明新公式。实际检查了以下连接。

1. `MultiConverseDM.lean` 3906 从 DM 推出对每个有理 $0<e<1/100$ 都存在 `DQParams W e`。参数中关于真实余码的 `hS_DM` 有证明来源，无须用户额外断言。
2. `PlanLP.lean` 307–314、701–735 实现先退出、后限制容量、同一分配决定普通与所有跳转后继。第 $H$ 段恰好达到第 $J$ 次跳转时不用终端小容量限制。1172–1209 给出有限有理最大值和实数表示的一致性。
3. `ExtractDR.lean` 153、5253 和 `RestoreCodeDU.lean` 4697–4760、6211、6864 分别给出反向和正向比较。编码器使用既有历史，根部类型固定为精确整数消息数。`CriticalMainDP.lean` 224–255 把二者送入通用极限引理，并在错误概率最终为正后切换到扩展指数。
4. R1 `Main.lean` 547 的 `critical_rational_limit` 独立列出非空性、最大可行性、两种操作极限、任意合格网格的 $10e$ 误差及任意趋零精度序列的收敛。其结论直接出现 $\lceil\kappa^n\rceil$ 和 `P_eQ`。

**新补的固定消息证明。** 对严格正表和固定 $m\ge2$，先比较随机算子与细分后的确定性算子。两者对仿射函数取相同的单步值。平滑比较沿用 `LayersCY` 中的估计。删去最大似然后，剩余总和介于第二大似然及其 $m$ 倍之间。再用 $P^*_{\rm av}\le P^*_{\max}\le mP^*_{\rm av}$，得到对两种准则都成立的
$$
|E_n-B_m|\le L\sqrt{2\ln(m)/n}+\ln(m)/n.
$$
这是 P (2) 所要求的误差界。固定 $m$ 的极限、$M_n\to\infty$ 的零速率和 $M_n=1$ 三者应分别表述。

**新补的延迟证明。** 每个块长先给出上限 $\lceil e^{nR}\rceil+n+2$，再选上限内可零差错的最大消息数。一个消息保证集合非空。严格低于 $R_0$ 的可达性给出每个所需的下界，上限控制速率上界。即使 $R=0$，任意固定消息数也最终可达，所选序列发散。此论证没有把自由计数的结论移到精确临界消息数。

### 四、独立复现记录

运行环境为 WSL Ubuntu，Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。9 个依赖的提交均与锁文件一致，未见已跟踪源码修改。原版以空的项目构建目录起步，依赖使用已有缓存副本。R1 复用本次重建的未变化模块，分两轮增量编译后完整运行修补版脚本。日志保留实际耗时和退出码。

| 项目 | 原版 | R1 |
|---|---:|---:|
| FeedbackDMC 模块 / 源码行 | 38 / 94,024 | 40 / 94,649 |
| Lake 构建任务 | 5,407 | 5,411 |
| 库内具名公理检查 | 62 | 79 |
| 独立客户端公理检查 | 另跑原版反例 | 21 |
| 本地重放声明 / 定理条目 | 10,267 / 7,701 | 10,306 / 7,740 |
| 含依赖的公理遍历闭包 | 45,718 | 45,778 |
| 导出声明 / 其中定理 | 40,667 / 31,351 | 40,723 / 31,404 |
| NanoDa 检查对象 | 43,402 | 43,458 |
| Lean 默认内核从导出重放 | 通过 | 通过 |
| 脚本退出码 | 0 | 0 |

两版 `RateChecks` 均为 75 模块，重放 885 条声明、795 条定理条目，闭包 18,976，导出 513 项根，NanoDa 检查 19,343 个对象。两版 FeedbackDMC 均排除 22 个编译器生成辅助项，RateChecks 排除 2 个。闭包中只有 `propext`、`Classical.choice`、`Quot.sound`。未发现项目自设公理、`sorryAx` 或原生判定引入的额外信任。

* 原版 FeedbackDMC 导出 SHA-256 为 `c5ea6a66c8e30a67ce80a8cd472b0f1bceacd4c4f9d06bc749230c736aa5468f`，与原声明相同。
* R1 FeedbackDMC 导出 SHA-256 为 `e10838e22fb423268176d9ae5aa5e88c6a38ede72c538723a33601c422acaa56`。
* 两版 RateChecks 导出 SHA-256 均为 `e571937279e1e9c50674bf2453208da8da7c1099fda1c10cbebf752675a60d49`。

原版构建的 `info` 信息含两组战术诊断，位于 `UniversalComparisonDY.lean` 6345、6594。R1 显式传入参数 `d` 并先化简加减零，再做环等式归一化。重编日志已无对应诊断。原版既有证明本身通过了重放。

**核验强度的边界。** NanoDa 为独立 Rust 类型检查器。[Lean 4.36.0 的 checkExport 实现](https://github.com/leanprover/lean4/blob/v4.36.0/src/LeanChecker.lean) 将导出读入空环境，再调用 Lean 默认内核。这里有两种实现，库内重放和 `leanchecker` 共用 Lean 内核。外部检查针对具名根的传递依赖，不代表 7,740 个本地定理条目都独立做过 NanoDa 重放。

[依赖索引](declarations.tsv) 追踪了 79 项具名根。[路径表](proof_paths.tsv) 列出 456 条代表性本地路径。以正速率主定理为起点，含定义与证明的本地图可达 5,963 个声明。可复查到 CV、CW、DH、DM、DR、DS、DT、DU 和终端极限引理。依赖路径支持定位，不能单独替代数学对照。

### 五、对外表述及剩余边界

* **DY、DZ。** 取等判据用于可实现三元组且 $t<1$。$t=1$ 单独有 $\mathcal F=1$，$t\ge1$ 由球形界分支处理。严格改进指定静态混合需 $a<1-1/\kappa$。R1 还把 `asymmetric-47.json` 在 $\epsilon=1/2$ 的全部 208 项化为分母 94 的整数表，在 Lean 内逐项证明与信道定义相等。一般 DZ 定理保留 $0<\epsilon<1$。
* **未纳入本次完成声明的内容。** 没有把 DW 对任意 $k$ 的专用双后继有理序列 $b_N$、DV 对可计算输入的参数选择算法、G20 Python 求解器、$r=1$ 的延迟反馈或有限反馈次数推广列为本库全部形式化的结论。DX 有条件化的增益定理，双完全图有 $k=4$ 具体实例。对 $2\le r<\kappa$ 的精确临界消息数，DI §4 纸稿本身没有提出一般延迟等式。
* **审查与归属。** 采用 Google DeepMind 的 [陈述审查指南](https://github.com/google-deepmind/formal-conjectures/blob/main/STATEMENTS.md)、[证明核验指南](https://github.com/google-deepmind/formal-conjectures/blob/main/PROOFS.md)、[贡献指南](https://github.com/google-deepmind/formal-conjectures/blob/main/CONTRIBUTING.md) 和 [Formal Papers 的来源与记录做法](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md)。本次为独立项目复审，未冒用版权头、登记号、上游标签或官方认证。纸稿为用户指定的本地候选稿，模型分工按用户说明记录，未核实优先权、作者权属或公开发布许可。
* **建议的复审范围。** 先查 `IndependentReview.literal_model`、`critical_rational_limit`、`fixed_message_error_bound` 与 `delayed_zero_error_rate_limit`，再沿路径表查看核心比较。没有逐行人工审阅 94,649 行证明，也未判定所有伴随稿的数学有效性。复核通过的对象是指定源码、对应定理和本报告说明的语义范围。
