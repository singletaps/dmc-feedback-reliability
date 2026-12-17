# Paper 1 R2 · 英文论文与交叉复审说明

**Fixed-Length Feedback Reliability of Finite Discrete Memoryless Channels**  
2026 年 12 月 17 日 · 工作署名 singletaps

建议首读 [主证明版](Paper-1-R2-Core.pdf)，交叉审稿用 [完整预印本](Paper-1-R2-Full.pdf)。若只复核本轮最有争议的结论，直接读长稿第 37 页的 §14.3、附录 G 第 52 页和 [独立 Lean 客户端](checks/PaddingBoundR2.lean)。本文的页码均指 PDF 页码。

| 版本 | 页数 | 内容 | 入口 |
|---|---:|---|---|
| [完整预印本](Paper-1-R2-Full.pdf) | 54 | 17 节、技术推导、附录 A–G、参考文献 | [main.tex](source/main.tex) |
| [主证明版](Paper-1-R2-Core.pdf) | 37 | 17 节、附录 A、参考文献，含主定理两条完整证明路线 | [core.tex](source/core.tex) |
| [IEEE 单栏](Paper-1-R2-IEEE-Review.pdf) | 49 | 主证明版内容，IEEEtran 11pt、onecolumn、draftclsnofoot | [review.tex](source/review.tex) |
| [IEEE 双栏](Paper-1-R2-IEEE-Two-Column.pdf) | 22 | 主证明版内容，IEEEtran 10pt、twocolumn | [twocolumn.tex](source/twocolumn.tex) |

完整预印本和两个 IEEE 版的目标读者不同。完整预印本把易跳步的代数、条件化及极限推演放在原证明旁边，便于从头核验。期刊两版共用主证明版的内容，省去进一步展开及独立推论。没有为了靠近建议页数而重复证明。

## 对 Gemini 意见的判断

### 1. 第 14 节的原下界成立，原解释过短

令 $G_0(p)=\sum_i p_i-\max_i p_i$，其中 $p_i=W_i(y^n)$ 是给定第 $i$ 条消息时输出整条路径的条件概率。论文第 14 节使用 $g_{\rm r}=n^{-1}\log G_0(p)$。**这里没有先除以消息数。**

- **相对变化。** 选定一次补步时可保持尾和的至少 $w_* /(2m)$。若真实时钟已走 $j$ 步，逐次相乘确实只直接给出 $g_{\rm r}\ge-(j/n)L-(1-j/n)L'\ge-L'$，其中 $L'=L+\log(2m)$。R1 的 `TrackB/SegmentComparison.lean` 第 1195–1235 行在提前结束分支采用这条足够用的界。
- **最终绝对下界。** 补步保证最终尾和严格为正。删去最大项后还有某个正项。每个正项都是 $n$ 个非零转移概率的乘积，每个因子至少是 $w_*$。所以 $G_0(p)\ge w_*^n$，进而 $g_{\rm r}\ge-L$。这一步用到了每一条正路径的下界。它不要求同一对消息在所有补步中始终被指定。
- **使用范围。** 绝对下界不能替代正常结束分支所需的逐步相对比较。若改算除以 $M_n$ 的平均尾和，取对数还要扣除 $(\log M_n)/n$。R2 在 [第 14 节](source/sections/14-clocks.tex) 中写明了定义、两种估计和各自用途。

新增 [PaddingBoundR2.lean](checks/PaddingBoundR2.lean) 以 R1 的 `FeedbackDMC.TrackB.CoupledProcess` 为依赖，不修改主库。

| 新声明，均属于 `Paper1R2` | 证明范围 |
|---|---|
| `positive_tail_floor` | 任意有限信道和反馈编码器，若指定路径的最大似然尾和为正，则至少为 $w_*^n$。 |
| `positive_tail_log` | 在 $n>0$ 时把这个下界转成 $-L$ 的对数形式。 |
| `coupled_tail_log` | 在 R1 的耦合上下文中，对每条耦合轨迹应用该界，包括提前结束与正常结束。 |

[双核检查记录](checks/PaddingBicheck.log) 含客户端和导出摘要。Lean 4.36.0 在警告视为错误的设置下通过。lean4export 3.1.0 导出 28,354 条声明，包含 21,557 条定理，找到三个指定根。NanoDa 0.4.17 检查 30,702 个声明对象，报错为零。Lean 默认内核通过 `leanchecker --from-export` 接受同一导出。公理集合为 `propext`、`Classical.choice`、`Quot.sound`。两个计数来自不同工具。本次只复核新增客户端及其传递依赖，R1 全库的 79 个具名根和当时的统计保持独立。

### 2. 采纳的严谨性建议

| 审阅点 | R2 的处理 |
|---|---|
| 延迟反馈 | [§15](source/sections/15-close.tex) 明写 $\sum_i q_i=n$ 和 $A_j\ge\alpha\kappa^j$。零速率取乘积码与 $\lceil e^{\sqrt n}\rceil$ 中较小的消息数，既发散又有零极限速率。 |
| 定理能否脱离上下文阅读 | 明写定理 4 的 $2\le r<\kappa$ 和目标网格，定理 5 的严格正性与序列条件，定理 6 的两两相交与序列条件，定理 7 的奇环大小和复制参数。定理 3 也补了 $r\ge2$。 |
| [§6](source/sections/06-extraction.tex) 的候选目标 | 在反设下 $P_e+e<P_e+10e<C_{\rm crit}$，且 $P_e$ 是 $e$ 的整数倍。 |
| [§7](source/sections/07-integers.tex) 的账户下界 | 未转入保护的批必须有 $s_0\ge a$，故账户初值至少是 $\eta a/(4d)$。 |
| [§11](source/sections/11-achieve.tex) 的两处压缩 | 明列 $X_i\ge-L$、伙伴分数不正及 $r_G\le R$。$q_G=1$ 时整组使用同一纯行，所有成员的本步增量相同，不需要指数小的单点权重。 |
| [附录 C](source/sections/c-depth.tex) 的过冲 | 从上一个时刻写出 $z_i\ge-(1-p)us-O_W(h)$，再用 $(1-p)/(j-1)=p$ 得出另一个位置的上界。 |

### 3. 采纳的阅读建议

保留五环开场和第二页五分支定理。摘要为 194 个按空白分隔的英文词及数学项。新增五环算例放在完整预印本第 11 页，说明跳转质量和平均代价相同时，两种分配仍会有不同的退出行为。第 13 节新增七参数作用表和双时钟图。第 12 节用 $I_k$ 表示段首前 $k$ 个指标，$A_k$ 保留给零差错消息数。临界规划、记录博弈、平滑比较分别使用 $C_{\rm crit},C_{\rm rec},C_{\rm sm}$。Gallager 幂指数和附录中的时间变量也改为专用记号。

| 预印本页码 | 新增引理 | 要核对的问题 |
|---:|---|---|
| 12 | 6.1 | 参考概率小的历史或权重小的消息路径对，怎样转成活跃质量上界？ |
| 16 | 8.1 | 怎样在未来输出分布未知时选出对所有标签共同有效的混合？ |
| 17 | 8.2 | 每份退出亏损为什么只需计一次？ |
| 19 | 9.1 | 受保护消息与全部列表能否同时装入同一个零差错后缀？ |
| 24 | 11.1 | 最优匹配中哪些个体的权重必须很小？ |
| 25 | 11.2 | 如何把一组个体的移动控制为一个对数均值？ |
| 27 | 12.1 | 真实编码器逐符号调整时，整段比较为什么仍然有效？ |
| 33 | 13.1 | 抽到的输入行与两时钟共同推进事件相关时，如何处理条件熵？ |
| 34 | 14.1 | 三类暂停的总时长如何控制？ |
| 37 | 14.2 | 为什么总能选择一个输出保持严格为正的尾和？ |

新增标签服务于阅读和引用。它们与既有 Lean 证明组件之间没有逐个同名的要求。原有主公式与定理编号保持跨版本一致。详见 [原库 37 项声明索引](checks/Lean-index.tsv) 和 [排版、数据与复现检查](checks/Build-and-audit.txt)。

## 复现与交接

- 在 `source` 目录分别运行 `tectonic --untrusted main.tex`、`tectonic --untrusted core.tex`、`tectonic --untrusted review.tex` 和 `tectonic --untrusted twocolumn.tex`。已有缓存时可加 `-C`，首次运行可能下载 TeX 包。四版的最终构建日志均无未定义引用、字体缺字或超宽公式，使用交付文件在另一个目录离线重编，逐页文字和 72 dpi 渲染完全一致。
- 若已有 R1 工程，从其 `Lean` 目录运行 `lake --wfail build FeedbackDMC.TrackB.CoupledProcess`，再运行 `lake env lean -DwarningAsError=true /path/to/checks/PaddingBoundR2.lean`。完整的双核复核命令为 `python3 /path/to/checks/verify_padding.py`，需 R1 环境中的 `leanexport`、`nanoda_bin`、`leanchecker` 以及项目自带的导出检查脚本。压缩包内保留 [复核脚本](checks/verify_padding.py)，不重复附带整个 Lean 库。
- [论文源码差异](checks/Paper-R2.patch) 相对上版 `DMC-Paper-1` 的 `source/`。独立客户端、日志和本说明另行交付。上版目录、上版 ZIP 和原始 Lean 工程均未被替换。
- 署名沿用 singletaps，AI 使用说明在第 17 节。所有版本均为工作稿，未投稿或发布。形式化只证明相应数学命题，英文论证、动机、文献和优先性仍需人工复审。
