# PAPER-REVIEW-zh — Flyspeck 论文对照与本项目模块族得失

> 零 Lean 研究车道 `kepler-paper-review-w1` 交付稿（2026-12-05）。
> 只读仓库与论文；未运行任何 Lean/`lake`/`git add`；主仓 tracked 零改动。
> 实时数字一律以 `docs/priority-queue.md`（下称 pq）文件头为准；本文引用处标日期/commit。

## 1. 论文元信息

### 1.1 读的是哪一篇、哪一版

| 项 | 值 |
|---|---|
| 标题 | *A Formal Proof of the Kepler Conjecture* |
| 作者 | Thomas Hales, Mark Adams, Gertrud Bauer, Tat Dat Dang, John Harrison, Le Truong Hoang, Cezary Kaliszyk, Victor Magron, Sean McLaughlin, Tat Thang Nguyen, Quang Truong Nguyen, Tobias Nipkow, Steven Obua, Joseph Pleso, Jason Rute, Alexey Solovyev, Thi Hoai An Ta, Nam Trung Tran, Thi Diep Trieu, Josef Urban, Ky Vu, Roland Zumkeller（22 人） |
| 期刊版 | Forum of Mathematics, Pi **5** (2017), e2, **29 页**；DOI `10.1017/fmp.2017.1`；2017-05-29 在线；CC-BY 开放获取；收稿 2014-11-21，接受 2016-12-09（p.1–2） |
| arXiv 版 | `arXiv:1501.02155v1 [math.MG]`，2015-01-09，**21 页**；arXiv 上只有 v1（v2/v3/v4 均 404） |
| 实际读的页数 | 期刊版 **29 页全文**（经 Cambridge Core 的 `r.jina.ai` 文本代理取得，原文 PDF 直连 403）；另读 arXiv v1 **21 页 PDF** 全文作交叉核对。两版章节结构一致，期刊版多出页码、作者单位和少量修订 |
| 本地备份 | `reference/flyspeck/downloads/DenseSpherePackings.pdf`（4,955,815 B，Hales 蓝皮书）与 `FormalVerifier.pdf`（223,139 B，Solovyev 工具论文）均在场，仅作备用，不是本次主读本 |

工作目录中保存：`kepler-v1.pdf`（179,069 B，arXiv v1）、`kepler-fmp-2017.md`（79,322 B，期刊版 29 页代理文本）、`jina.txt`（同一文本的原始抓取）。正文页码均按 **期刊版 2017**；arXiv v1 页码不同处另注。论文没有给出精确代码行数，只说 Flyspeck“might actually set the current record in terms of lines of code”（p.3）；本文不替它编造 LOC。

## 2. 论文摘要与要点

### 2.1 证明架构：从 Kepler 命题到四个计算块

论文的证明链可以压成六步（p.6–10、p.12–16、p.21–24）：

```text
Kepler 命题（packing V 的计数上界，p.6）
  → Marchal cell 分解 + cell-cluster inequality Γ(ε,X)>0（p.8–9）
  → local annulus inequality：Σ f(||v||) ≤ 12，|V|≤15（p.9）
  → contravening packing ⇒ tame planar hypermap（p.9–10）
  → tame 分类（Isabelle：18,762 张 archive，2×10^9 中间/终图，p.19）
  → 每张 tame 图：非线性不等式 → 线性松弛 → 43,078 个 LP 不可行（p.21–24）
  → HOL Light 汇总：the_nonlinear_inequalities ∧ import_tame_classification
       ⇒ the_kepler_conjecture（p.7）
```

论文把“文本部分 + LP”放在同一个 HOL Light session（因此有一个 `the_nonlinear_inequalities ∧ import_tame_classification ⇒ the_kepler_conjecture` 的定理，p.7），而把 `the_nonlinear_inequalities` 与 `import_tame_classification` 分别留给云端 5,000 CPU·h 的并行 session 和 Isabelle 的枚举（p.7、p.15–19）。这个“四块拼装”的边界选择，是理解本项目为何把 `TextCapstone`、`LP`、`Nli`、`Graphs` 分成四个顶层族的关键：论文的 session 边界，在我们这里变成了模块/接口边界。

关键形式陈述是（p.6）：

```text
|- the_kepler_conjecture <=>
     (!V. packing V ==>
        (?c. !r. &1 <= r ==>
           &(CARD(V INTER ball(vec 0,r))) <=
             pi * r pow 3 / sqrt(&18) + c * r pow 2))
```

即：对任意单位球堆积的球心集 `V`，存在只依赖 `V` 的常数 `c`，使半径 `r≥1` 的球内球心数被 `πr³/√18 + cr²` 控制。论文明确只证上界，不含 FCC/HCP 取等与唯一性（p.5–6）。这与本项目 `Kepler/Statement.lean:121-128` 逐项同形，`docs/statement-fidelity.md` 已做逐项对照；本项目 `Kepler/TextCapstone.lean:966-970` 又独立重述同一命题供脊柱消费。

### 2.2 关键定义、算法与数字

| 对象/数字 | 论文原文 | 页码/节 |
|---|---|---|
| 非线性不等式 | “nearly a thousand”；分区后 **>23,000** 条 | p.6、p.15 §5 |
| 非线性验证成本 | Azure 32 核 **约 5,000 CPU·小时**，墙钟 <1 周；Radboud 60 超线程复核 **约 9,370 CPU·小时 / 6 天** | p.15–16 §5 |
| tame 枚举 | 首版 archive **2,771** 图；蓝皮书版 **18,762** 图；枚举经过 **2×10^7**（旧）/**2×10^9**（新）中间与终图，数小时 | p.19 §7.3 |
| LP | **43,078** 个（含 case split 后）；2.4 GHz 机器 **约 15 小时**（不含对偶解生成） | p.24 §9 |
| 主定理脚本 | 直接跑证明脚本 **约 5 小时**（2 GHz CPU）；录制证明回放 **约 40 分钟** | p.3–4 §1、p.12 §4.5 |
| 文本形式化 | 蓝皮书 **84 页**未发表附录补 main estimate、cell-cluster inequality 与两套 planarity 的桥 | p.11–12 §4.4 |
| 证明助手 | HOL Light + Isabelle/HOL；主陈述另在 HOL Zero 回放 | p.4 §2、p.12 §4.5 |

这里要区分三个“页数/规模”口径：论文的 5,000 CPU·h 是**非线性不等式整块**（23,000+ 子不等式）的云端验证，不是单叶成本；15 h 是**43,078 个 LP** 的核验（不含对偶解生成）；5 h/40 min 是**主定理脚本/录制回放**。后文拿它们做 parity 锚时，必须把“整块”“单叶”“含生成/含桥”分开，否则会重演本项目 2026-12-02 已 ERRATA 过的单位错（`docs/taylor-cert-layer.md` §2 开头）。

Taylor 区间方法是论文 §5 的技术核心（p.13–15）：对 `g` 在区间 `[a,b]` 上取中点附近 `y`，用
`g(y)+g'(y)(x−y)+½g''(ξ)(x−y)²` 造二阶 Taylor 区间，比自然区间扩展紧得多；多变量版本按多元 Taylor 定理做。论文还明确写到“informal search 动态寻找所需最小精度”，以及“一次 Taylor 计算只对昂贵的 arctan 求值一次”。这两句是后文对照本项目 NLI 成本时最可直接迁移的工程原则。

### 2.3 HOL Light 工程方法与信任模型

论文 §2（p.4–5）把 HOL Light 的信任模型讲得很清楚：

- **LCF 架构**：10 条原始推理规则、3 条数学公理（无穷、外延、选择）；内核只有几百行 OCaml；所有证明最终由内核原语执行。论文把逻辑不可靠性归约为“内核实现出错”的风险，并引用 Harrison 的自验证工作。
- **无 proof object**：HOL Light 的定理是内存值，证明脚本是 OCaml；这带来极小的信任面，但也意味着跨 session 不能直接传定理。论文 §6（p.16–17）为此专门改造 HOL Light：把定理及常量/类型/公理历史规范化成字符串，用 MD5 做“同历史才可导入”的门禁，只用于汇总并行 session 的 `the_nonlinear_inequalities`。
- **反射/代码生成**：HOL Light 内核不允许反射；Isabelle/HOL 允许把可执行项导出为 ML 求值，再把结果作为定理接收（p.5、p.17）。tame 枚举的 `by eval` 正是这条路径；论文明确说“编程语言只被当作快速重写引擎”。
- **验证工具**：非线性不等式用 Solovyev 的 OCaml+HOL Light 工具（`formal_ineqs`），所有算术在 HOL Light 内以形式化有限精度浮点/自然数完成，不使用本机浮点（p.15）。LP 用 GLPK 找对偶解，再用 C# 程序把对偶解修正成整数/高精度证书，最后由形式化整数算术核验（p.24）。
- **分布式审计**：论文 §10（p.24–25）把最大风险点直接点名——**Isabelle 的 tame 分类陈述手工翻译到 HOL Light**，以及两个系统必须使用同一份 archive 主文件；审计要检查定理是否被正确形式化、是否偷加公理、系统本身是否有问题。论文给出的 SAT 论证（p.20–21）说明该分类陈述可在两系统间传递，但“手工翻译”仍是单点风险。

这套工程方法对本案最有价值的三条是：**同一份数据/同一个陈述必须有跨系统指纹**；**把昂贵计算压成一次内核可复查的证书**；**把并行 session 的汇总做成可审计的导入协议**。后文对 Graphs/LP/NLI 的点评会反复回到这三点。

还要如实说一处理论差异：HOL Light 是 LCF，定理是内存值、证明是脚本，D4“产物字节”几乎为 0；Lean 4 是 DTT，每个声明都落 olean/proof term。`docs/hol-parity-gate.md` 的 SD-1/SD-2 已把这条登记为 `STRUCTURAL-DIFF`，要求用“可实现下界”而不是 HOL 的 0 来比。这意味着我们不可能在“产物字节”上追平 HOL；能追的是**每个证书单位的数值字段位数**与**每叶计算步数**。论文的 5,000 CPU·h/15 h 是 LCF 口径的“重算”，我们的 46.5 CPU·h/269–339 s 是 DTT 口径的“重放+存证”，两者只能按单位成本比，不能按磁盘字节比。

## 3. 对照本项目：按 `lean/Kepler/` 顶层模块族逐个点评

统计口径：`find lean/Kepler -name '*.lean'` + `wc -l`（2026-12-05，HEAD 见 Evidence）。全树 **15,869 个 `.lean` / 3,942,614 行**；下表只列顶层族（`Assembly.lean`、`Final.lean` 等单文件另列）。

| 族 | 文件 | 行数 | 论文对应 | 当前状态（只引用 pq/族文档） |
|---|---:|---:|---|---|
| `Geom` | 10 | 5,574 | §4.1 几何/体积标准库（p.5、p.8–9） | 体积/方位角/立体角小核心，Text 与 NLI 共用 |
| `Graphs` | 950 | 86,763 | §7 tame 分类（p.17–19） | `tame_classification` 已闭；580 分片 + 5 tri，585 native |
| `Interval` | 7,636 | 894,458 | §5 区间/Taylor 证书（p.12–16） | 通用 `IExpr`/`BBTree` + 大量 case 证书 |
| `LP` | 1,141 | 192,524 | §9 线性规划（p.21–24） | checker 已闭；42,889 bound 叶待灌装，189 infeas 已闭 |
| `Nli` | 143 | 153,173 | §5 非线性不等式（p.12–16） | 367 条声明级 sorry（2026-12-03），324 子债 |
| `NliKit` | 23 | 6,021 | §5 的 sqrt/盒树子证书 | wt2A/sqrt8 专用 kit |
| `OxIsland` | 216 | 20,017 | §5 的 leaf 证书（p.14–15） | Mathlib-free 岛 + 批量终端 |
| `Text` | 5,539 | 2,569,824 | §4 文本形式化（p.7–12） | capstone 标准三、Text 0（capstone 口径） |
| `Assembly`（目录） | 206 | 7,542 | §3/§4 组装（p.7） | GoodList 分片 + 接口投影 |
| `Assembly.lean` | 1 | 318 | 同上 | 四接口装配，1 hLP |
| `Final.lean` | 1 | 31 | 终定理（p.6） | `the_kepler_conjecture_e2e`，根面 589 |

### 3.1 `Geom`：薄而清楚的几何/体积核心

**得**

- 10 个文件就把 `azim`、立体角 `sol`、楔体积 `volume_ball_wedge`、球面三角形/月牙体积等核心对象立起来；`sol` 有 `sol_spec` 规格与 `sol_radius_independent` 半径无关性（`lean/Kepler/Geom/Volume.lean:50,164,185`），`WedgeVolume.lean:866` 给出 wedge 体积。对应论文 §4.1 明确点名的“球面三角形面积/角盈”和 §4.2 的 Γ 中立体角/二面角项（p.5、p.8–9）。
- `Azim.lean:46-60` 用 `AzimSpec`（正交标架 + 极坐标存在性）定义 `azim`，避免把 HOL 的 epsilon 定义直接搬成不可读的项；`WedgeVolume` 的测度证明走 Mathlib 的测度论，比 HOL 时代从零建库省力。
- 体积层五件在 2026-09-11 已零 sorry 落库（`docs/module-map.md:38`），是 Text 章少数“先打地基再上楼”的干净层。

**失**

- 论文 §4.1 依赖的 Brouwer、Krein–Milman、Stone–Weierstrass 以及 Harrison 的“不失一般性坐标架”自动化（p.5 [21]）都不在本族；我们靠 Mathlib，但 `azim` 是 `Classical.epsilon` 的非计算定义（`Azim.lean:58-60`），到 NLI 的可计算通道还要另建桥。
- `sol`/`azim` 的规格与 HOL 的 `sol`/`azim` 只做了“同形”对照，缺少逐条 `#print axioms` 的跨定义桥清单；论文 §10 最担心的正是这种“手工翻译”的静默偏差（p.24–25）。
- 本族只有 5.5k 行，球面三角/立体角的覆盖是“按需长出来”的碎片，不是论文所说的统一 spherical trigonometry 层；`Text` 侧又有一套 `SphereKit`，存在两套几何语言的接缝。
- `sol` 的 `if ∃r ...` 形式在不可测/非径向输入上返回 0（`Volume.lean:50-56`），与 HOL 的垃圾值约定同类；这是规格选择，但消费端必须记住。

**未来启发**

- 把 Harrison 的 WLOG 坐标架工具（论文 p.5）移植成 Lean 的 lemma/tactic 库，优先服务 `Geom` 与 NLI 的对称盒；这是论文明确说“对复杂几何极有价值”的工程件。
- 以 `sol`/`azim` 为唯一入口，给 Γ(ε,X) 的立体角、二面角、边长项建可复用接口，避免每个 bank 重证几何桥（论文 p.9 的 Γ 定义）。
- 给 `azim` 补一个可计算的有理区间版本，与 `Text/SphereKit.atan2` 对齐；但不得新增信任类别，只做定义/引理层。

### 3.2 `Graphs`：tame 分类的“数据 + 分片 + 总装”三层

**得**

- 结构非常清楚：`Tame.lean` 167 行逐字移植 AFP 常量与 `tame9a–tame12o` 的 Bool 谓词、`tame13a` 的 weight witness checker（`lean/Kepler/Graphs/Tame.lean:21-51,99-119`）；`TameClassification.lean:23-25` 只有 27 行，把 `RelativeCompleteness.completeness` 与四个种子的证书事实装成 `tame_classification`；580 个 `CertShards/` 文件 + 5 条 tri（`find Kepler/Graphs/CertShards -name '*.lean' | wc -l` = 580）。`Worklist.lean` 的闭包循环 + `frontier_cut` 引理（`lean/Kepler/Graphs/Worklist.lean:1-90`）把“分片如何粘回全树”做成纯内核证明，`CertCheck.lean:1-229` 再把 `check g` 的 archive 同构/镜像分支接上；这与论文“枚举 + archive 同构”的两步（p.17–19）同构，但把“枚举闭包”拆成可并行、可续跑的分片。
- `goodList` 23 条已全部改为 kernel `decide`/符号链，**零公理**，与论文 HOL `good_list_archive` 的零公理真证对齐（`docs/trust-base.md:44`；论文 §7.3 p.19）。这是本项目相对 Isabelle `by eval` 更强的一处。
- 三方指纹：Lean 移植、Python 生成器、Flyspeck/AFP archive 的 19,715 张图双向一致（`docs/architecture.md:177-185`）；archive 数据 4.9 MB（`docs/architecture.md:129`）。论文 §10 最担心的“两系统 archive 不同源”在我们这里有三方对拍。

**失**

- 585 条 `native_decide` 公理（580 shard-range + 5 tri）是可见信任基座；论文的 tame 枚举在 Isabelle 用 8 条 `by eval`（`reference/afp-flyspeck-tame/Computation/ArchComp.thy`；`docs/trust-base.md:45`），HOL 侧则直接跳过分类（`docs/handoff-2026-11-06.md:87-89`）。我们不是“比原版差”，但 **585 条比 8 条更碎**，`#print axioms` 的名单更长；这是“看得见的信任”换来的成本。
- 580 分片带来构建/磁盘/复现成本；AGENTS §4 明确 shard 类禁用裸 `lake build`，重建必须走 precompile 口径（三族 580/580 实测 7.184 h，13.889×）。分片级续跑是优点，但 farm/池事故的运维成本真实存在。
- 论文 archive 是 **18,762** 张（p.19），本仓是 **19,715** 张（`docs/architecture.md:177-185`）。两边都声称来自同一 master file；差异原因本文标 **UNRESOLVED**，不拿邻近数字凑。这是审计上必须钉死的一处口径。

**未来启发**

- 把论文 §10 的审计步骤产品化：archive 主文件 hash、Lean/Python/AFP 三方指纹、`tame_classification` 陈述逐字对照，全部进 CI；这比再证一遍枚举更值钱。
- 保留分片级 replay 与 manifest；不要把 585 合并成 K+5（pq §3.1 的 W2 需用户改裁，且会丢分片续跑）。若要减公理，只走已批的 tri 5 件 kernel 化试点（`docs/trust-base.md:32`），不新增 `native_decide`。
- 给 580 分片建“分片 → 陈述哈希 → olean”三元清单，避免 PR-74 类“陈旧 sorry 体 olean 静默换体”；这和论文的“同历史才可导入”是同一思想。

### 3.3 `Tame`：Tame 文字章与分类层的接缝

这里把 `Graphs/Tame.lean`、`Text/TameLp`、`Text/TameSpine` 合看。

**得**

- `Tame.lean` 把 tameness 的“可执行判定”和“weight 证书”分开：`admissibleCheck`/`tame13aCheck` 接受与 `faces g` 平行的 weight witness（`Tame.lean:89-119`），这比“直接对 ∃w 做 decide”更适合大图；`Text/TameLp` 与 `Text/TameSpine` 把 tame 文字章与 LP 的接口接起来（`Text/TameSpine` 270 文件/74,745 行）。
- Text capstone 的标准三审计表明 `textCapstone` 消费的 tame 接口链已在锥内闭合（`TextCapstone.lean:6033`；文件头 `:10-12` 明说 `#print axioms` 标准三、无 sorryAx）。

**失**

- 论文 §4.4（p.11–12）专门指出 tame graph 的递归 planarity 与 hypermap 库的 Euler-characteristic planarity 是**两套不同定义**，需要附录桥；论文 §10（p.24–25）又把“Isabelle→HOL 手工翻译”列为最大脆弱点。我们的 TameSpine/TameLp 同样存在“capstone 已闭，但章节覆盖不等于全量”的叙事风险：`docs/module-map.md:45` 的 tame 章覆盖仍是 2026-10-12 的旧估计（~15%，stale），不能拿 Text 0 冒充 tame 章全量移植。
- Tame 的 19,715 图与论文 18,762 图的差异（见 3.2）在 Tame 层同样传导；LP/非线性排除的图集若与论文不是逐图同一，需要显式口径说明。
- TameSpine 文件数多、生成/手写混合，单文件职责不如 Graphs 清晰；`rg 'sorry'` 的词命中会混入注释/非锥模块，不能按 grep 计数，这也说明“源码 token 计数”不可作为验收。

**未来启发**

- 按论文 §4.4 的做法，给两套 planarity 建一张显式桥定理清单（每条带 HOL 出处 + `#print axioms`），并把“tame 章覆盖矩阵”而不是行数作为下一轮 Tame 的验收。
- 把论文 §10 的“同 master archive + 逐字翻译检查”写成 Tame 的 gate；任何 TameSpine 新件先过这张 gate，再谈扩章。
- 不重开“把 585 拉进内核重放”的路线（pq/trust-base 已判 NO-GO）；Tame 的优化应集中在数据/分片/审计，而不是再证枚举。

### 3.4 `Interval`：区间/Taylor 证书的“大工厂”

**得**

- 通用层完整：`IExpr` AST（div/sqrt/trans）、`eval` 返回 `Option DInterval`（`lean/Kepler/Interval/Expr.lean:121`），`checkPos` 的可靠性、`BBTree.covers`/`bb_sound`（`Cert.lean:108,152`），以及 `CertG`、`CertMixed`、`CertTM`（`lean/Kepler/Interval/CertTM.lean:1-7310`）、`HullTreeC` 等专用层。`Interval/Cert.lean:44-95` 把 box/mid/splitOK 的语义钉死，`CertTM` 的 Taylor model 叶与 `CertG` 的 sqrt 分支各自有 `covers`/`bb_sound` 出口；这与论文 §5 的“区间扩展 + Taylor 区间 + 细分”结构一一对应（p.13–15），但我们是内核 `decide` 重放，不用本机浮点。
- W3 的 case-swap 是实打实的“换表示不换信任”：`C2125338128M` 从 132 shard/46,099 叶/95,022 行压成 729 系数 x-space Bernstein 单证书/16,275 行，**−82.9%**，公理面不变（pq §3.1）。这证明“证书表示”可以独立于数学路线优化。
- `Interval/Cases` 的 7,614 个 `.lean` 文件把大 case 树拆成可并行/可续跑的小证书；`CertTM` 的 TM-hull 是 Ox/TSK 叶级证书的共同底座。

**失**

- 894k 行/7,636 文件是 Text 之外最大的族；case 树与专用 checker 分叉多（`Cert`/`CertG`/`CertMixed`/`CertTM`/`HullTreeC`），语义漂移和维护成本高。论文的 §5 是**一个**通用 Taylor 验证过程 + 一个 informal search，我们的专用 checker 数量远多于此。
- 单件内存有硬墙：`CertP` 4.36 验收实测 750.92 s / 26.28 GB，需用户特批单槽 `-M 28672`（pq §3）；这与论文“5000 CPU·h 但单核内存可控”的工程画像不同。
- 大量 case 文件是生成物，`grep`/行数/文件数都不能当数学进度；W3 之外仍有四个族未 swap（pq §3.1）。

**未来启发**

- 把论文 §5 的“通用 Taylor 区间 + 最小精度”作为 `Interval` 的默认路径，专用 checker 只保留有明确性能/语义理由的分叉；每新增一个 checker 都附 `#print axioms` 与 soundness manifest。
- 继续用 W3 的方式做“表示替换”而非“信任替换”：先零 Lean 比较证书大小/叶数/op 数，再决定是否落 Lean；不要新开 shard farm。
- 给 `CertTM`/`CertMixed` 建共享的区间运算引理层，减少各 checker 重复证明；这与论文把 Taylor 工具做成通用件的思路一致（p.15）。

### 3.5 `LP`：43,078 条记录与 42,889 条未闭 bound 叶

**得**

- checker 层干净：`LP/Cert.lean:241` 的 `checkDual` 与 `:259` 的 `checkDual_sound` 用整数弱对偶；`ColMajor.lean` 928 行做列主序/分片；`checkDualColShards`/`checkDual_of_shards`（`Cert.lean:409,458`）把大 `decide` 拆成可并行分片。这与论文 §9 的“对偶解 + 整数证书 + 形式化求和”同路线（p.23–24），但我们的 checker 是 Lean 内核重放，论文是 HOL Light 内核重放。
- 数据层完整：`Text/LP/LPIds.lean` 43,078 个 id（42,889 bound + 189 infeas），`Text/LP/LPAll.lean` 的量化装配已内核真证；`lp-dat-fleet-w1` 实测 42,889/42,889、fail=0、46.5–46.6 CPU·h、零 sorryAx（`docs/nli-campaign.md` §1 LP 行）。189 条 infeasible 已闭。
- 体积优化有实测：b2 packed 单叶 395,784 B vs A0 19,404,032 B = **2.04% / 49.0×**；42,889 × 0.396 MB ≈ **17 GB**，不是旧估的 987 GB/1 TB（pq §3）。这使“LP 带入收工”在磁盘上第一次可行。

**失**

- 最大差距不是 checker，而是**闭合度**：`Assembly.lean:222` 的 `lpArchiveCertificatesDebt` 仍是 1 条 hLP，42,889 条 bound 叶仍未逐条接线；`lpArchiveCertificates`（`:232`）只是转发。论文 43,078 个 LP 在 15 小时内全部验证（p.24），我们的数据/检查已跑完但“per-record → ¬Contravening”的覆盖桥仍未完成。
- 成本口径不完全可比：论文 15 h 是 2.4 GHz 单机、不含对偶解生成；我们 46.5–46.6 CPU·h 含数据/检查/生成的一部分，硬件也不同。粗算 **~3.1×** 只能标 ESTIMATE，不能当严格 parity 结论。
- `Text/LP` 205 文件/418,675 行、173 个 leaf 模块是生成物；M-05 长尾、全族语义桥、几何核仍是时间大头。pq 的修正估算是 750–1,250 CPU·h / 2 车道 16–26 天 / 3–4 个月含桥，不是“15 h 的 3 倍”那么简单。

**未来启发**

- 按论文 §9 的路线收线：对偶证书 + case split 已经是我们的路线，**不要重开 dual checker**；优先 M-05 全量、`LpCoverBridge`、全族语义桥，把 42,889 条 bound 叶接到 `¬Contravening V`。
- 用论文的 15 h 作为 D5 锚，但报告时必须带“硬件/是否含生成/是否含桥”的口径；把“46.5 CPU·h”与“750–1,250 CPU·h 全链”分开写，避免拿局部数字冒充全链 parity。

> **2026-12-05 ERRATA（`lp-fullchain-cost-audit-w1`）**：本文与旧 pq 的「750–1,250 CPU·h」是 **lane-hours 口径**（÷2÷24 = 16–26 天），且按 A0/P7 字面叶 60 s/条估；M-05 packed 实测 **7.383 CPU·s/条** ⇒ hLP 增量 **88.0–88.1 CPU·h**，加已花 checker 53.0 + infeasible 3.1 + M-05 已跑 30.3 = **144.2 CPU·h**，旧区间高估 **8.5–14.2×**。代码侧 3,000–5,900 行/9–18 车道周；条件 = 5,500 条 1-shard pilot。实时口径以 pq §3 为准。
- 保持 per-record replay 与 packed b2；不要回到单体 `decide`，也不要把 `LpTerminalCertified` 的索引盲谓词当成已闭（pq/trust-base 的已知缺陷）。

### 3.6 `Nli`：bank 架构成熟，但 per-leaf 成本是主矛盾

**得**

- 债务定位清楚：367 条声明级 sorry = 35 rest + 3 Tsk + 4 直挂 + 324 子债 + 1 hLP；324 子债 = 107 Ox + 117 LP + 75 T11 + 25 Kc（pq 文件头，2026-12-03）。`Nli/Assembly/Nli.lean` 5,942 行把 113 个 NLI 债声明从 `Assembly.lean` 原样搬入（AGENTS §1 的 NLI P4），根面公理输出不变；`Nli/Core/SignCert.lean:69-96` 的 `ofInterval`/`weaken`/`mono`/`glue` 是干净的 glue 层，`CornerTable.lean:70-127` 的 `RowCert`/`checkTable` 是可复用表证书。
- 已有若干真实战果：T11 `4_4_4` packed 1.92 s/叶、2.69× HOL（3× 带内，用户明批）；QITNPEA rad2 3,757 叶 sound 终端 + 4,270 叶 MTree 合并，`nliRestQITNPEA1_1_2` 真证（`c9b00f80c`；`Nli.lean:1407`）；829 的 M4b/aware 把 224,317 叶降到 148,594（−33.76%），f2c ≈4.6 s/叶（`docs/nli-829-hessian.md` §0）；Ox 岛叶 9.96–10.57 s、RSS 2.38 GB，100 叶批量终端标准三（`0065499ce`）。
- 架构上已经把“值证书/区间证书/共享终端/批量终端”分开，`MTree` 四类节点 + `checkTree_sound`、`OxXSpaceBridge` 的 `xOxF_sq`/`solYSum_eq`、`OxPrepCover` 的 `cover_point` 都是跨族复用资产（`docs/nli-campaign.md` §3）。

**失**

- **per-leaf 成本是 75–242× HOL**：HOL 每 pass 叶 1.402–3.606 s，我方 269.61–338.92 CPU·s（`docs/taylor-cert-layer.md` §2.2；论文 p.15 的 5,000 CPU·h 是整块口径）。这不是“再优化一点”的量级，而是 D5 的结构性 OVER-BAND。
- 叶数也不都在带内：Ox 107 条 like-for-like 实测 **995,048 叶**，是 HOL 同 107 个 prep 箱的 **3.27×**（`docs/taylor-cert-layer.md` §2.1），已超 3× 线；T11 只有 `4_4_4` 在 2.69× 带内；829 全量投影 ≈736 CPU·h（urban 1.23×/output 1.61×，但 fleet 未跑）。
- 367 条 sorry 的绝对量仍大；`Nli.lean` 5,942 行、`Kernels` 72 文件/103,355 行、`Banks` 48 文件/37,536 行，生成/胶水比例高；Ox 的 `n1_i30` 全量 660 叶投影 3.56×/4.21×，仍需用户明批。
- 已否路线必须记住：mono/AA、5 节点树、DAG 改写、CSE、Hessian 一阶+界、packed 算术微优化、算术后端 −30% 全部 NO-GO（`docs/nli-ox.md` §2.10–§2.22）；不能再拿这些当“下一轮优化”。
- 与论文的数字对照要特别小心：论文 5,000 CPU·h 覆盖 23,000+ 子不等式，折算到每 pass 叶是 1.402–3.606 s；我们的 269–339 s/叶是同一“叶”口径的 75–242×。但我们的 829 全量投影 736 CPU·h、QITNPEA 三盒 68.93 CPU·h 又说明“并非所有族都 100×”；差距集中在 Ox/T11 的 tag-11 atan 与 449 节点 DAG，而不是整个 NLI。报告时应按族给数，不用一个总倍率概括。

**未来启发**

- **T2 精度阶梯**：论文 §5 明说 informal search 动态找“最小精度”（p.15）；我们 f2 现在全叶固定 2^-256，叶余量分布很宽。先做零 Lean 直方图（每叶闭合所需 2^-32/64/96/128/256），判据 ≥60% 叶在 ≤2^-96 闭合且 op 数同量级，再考虑 Lean A/B。这是最贴论文、未被否的降本路线。
- **T1 跨证书字面量表**：论文 §5 的 Taylor 例子强调“昂贵的 arctan 只求值一次”（p.14）；把 atan/sqrt 在固定网格上的值做成一次内核验证的 `List` 表，叶内查表 + 单调插值。注意这与已被否的 box memo/`let` 项共享不同（survey T1 已区分）；表必须用 `List`，不能用内核不归约的 `Array`。
- **T4 锥组合**：对 RIBCYXU 9 析取、WKGUESB 5 析取做零 Lean 覆盖率审计（LP 找 `a_i≥0` 使 `Σa_i f_i<0`），这是论文“析取/单调性”段落（p.14–15）的自然延伸，且不重开 mono 树；先统计 ≥30% 箱可由单条组合式闭且 op 数 ≤1.3× 再立项。
- 终端层继续用 shared-shape + 岛批量：它已经把终端从 52.15 s/叶降到 ~10.3 s/叶（`docs/nli-ox.md` §2.21），剩余差距在 `pCheckFuseTPS` 的算术/节点数，不在胶水；任何“再压算术 −30%”都要先面对 §2.22 的 NO-GO。

### 3.7 `NliKit`：小而专的 sqrt/盒树 kit

**得**

- 23 文件/6,021 行，`BoxTreeSqrt8S0–S15` + `BoxTreeWt2ARows` + `BoxTreeWt2AS0–S4`，把 sqrt8 与 wt2A 的盒树行证书集中在一个命名空间；`nliCell3QZECFICwt0` 已真证（`dfa7d044`），sqrt8/wt2A/wt1 已全闭（pq `:81`）。它对应论文 §5 的“sqrt 区间 + 盒细分”（p.13–15），只是对象换成了 Lean 的 `Dyadic`/`QI`。
- 行证书（`Rows`）与盒树分片分离，便于按行/按盒续跑；这是 `Nli/Core/CornerTable.lean:70-127` 的 `RowCert`/`checkTable` 思想在具体 bank 上的落地。

**失**

- 范围窄、生成物多，6k 行只服务两族；没有通用 API 文档，复用要靠读生成器。
- `NliKit` 与 `Nli/Kernels/BoxTree` 存在同主题双份（不同 bank/不同时期），命名和入口不统一，新车道容易找错模块。

**未来启发**

- 把 `BoxTree*Rows`/`BoxTree*S*` 的接口抽成 `Nli/Core` 的通用盒树 kit（行证书 + 分片 + 组装），让新 bank 只写数据不写胶水；这与论文把 Taylor 工具做成通用件的思路一致。
- 给 `NliKit` 写一页“哪个 bank 用哪个 kit”的索引，纳入 pq 的公共工具清单，减少重复侦察。

### 3.8 `OxIsland`：Mathlib-free 岛与批量终端

**得**

- `OxIsland/Terminal.lean:28` 的 `island_validA` 把“岛内证书 true”桥成 landed `ValidA`；`Fuse.lean` 的 `c_pRuleWith`/`c_pRuleXWith` 把岛内规则求值与 landed 规则对齐；`Simulate.lean` 的 fold/误差引理（`:97,116,173,180,216`）是岛内算术的 soundness 底座。
- 实测漂亮：岛叶 9.96–10.57 s、RSS 2.38 GB；100 叶批量终端 `0065499ce` 全标准三、零 sorry；`hfold` 单独 50.25 s/8.79 GB，终端 0.054 s/叶、Facts 0.264 s/叶（`docs/nli-ox.md` §2.20）。岛布局把 wall/RSS 压下来，适合 3 并发护栏。
- `PackedFastDefs.lean` 1,104 行 + `FastDataC01` 的 582 B/叶级数据，说明“数据/检查器分离”在 Ox 上已经工程化。

**失**

- 岛叶的 10.68 s 只是 value check；`hfold` 50.25 s 未计入 per-leaf，660 叶投影 3.56×/4.21× 仍是 D5 OVER（§2.21）。岛解决的是 RSS/粒度，不是算术成本。
- tag-11 语义链原本是 showstopper：`semTraceX` 需要 +100–300 行；`QitnpeaTermSoundX.lean` 257 行才把 `pCheckFuseTPS_pos` 接到 `0 < ff x`（§2.19/§2.21）。这类“终端语义桥”容易在批量时变成隐藏债。
- 岛数据 18,283 行/208 文件（100 叶）说明每叶数据仍不小；`hfoldPS` 11.85–13.81 s 也比卡片估计的 5–10 s 差。

**未来启发**

- 把岛布局作为“RSS/并发”标准件，而不是“降 CPU”手段；批量终端 + shared-shape 是当前最优组合，继续用 100 叶级 pilot 定价，不要直接全量。
- 给 tag-11 语义链建一张“哪些 checker 支持 tag-11、哪些只到 tag-10”的矩阵（§2.19 的 S-1），新数据先过矩阵再发射，避免再出现 `hvocab` 不接受 tag-11 的返工。
- 不追算术后端 −30%（§2.22 已 NO-GO）；若要回到 3× 带内，只能换证书语义/信任或用户明批 D5。

### 3.9 `Text`：2.57M 行的文本形式化与生成舰队

`Text` 是全仓最大族：5,539 文件/2,569,824 行，capstone `TextCapstone.lean:6033` 的 `textCapstone` 是标准三、零 sorryAx（文件头 `:10-12`）。论文 §4 的文本部分（p.7–12）在这里被拆成大量章节模块和生成舰队。主要子族：

| 子族 | 文件 | 行数 | 角色/现状 |
|---|---:|---:|---|
| `TaylorCert` | 175 | 66,061 | Variant A/HOL 同形 Taylor 证书；`tmCheckA`/`ValidA` 标准三 |
| `TaylorSecond` | 4,047 | 937,496 | 二阶 Taylor/DC/NLI6 舰队；`NLI6/` 3,670 文件 |
| `PackingAuto*` | 34 | 128,743 | PA21/22/24/25 及 2–25 系列，packing 章主舰队 |
| `Text/LP` | 205 | 418,675 | 43,078 记录 + 173 leaf 模块 + LPIds/LPAll |
| `QitnpeaRad2Fleet` | 235 | 254,542 | rad2 3,757 叶舰队 |
| `QitnpeaTermFleet` | 33 | 247,296 | 4,270 叶终端/合并 |
| `TameSpine` | 270 | 74,745 | tame 文字章迁移层 |
| `Hypermap` | 2 | 11,715 | hypermap 章 100% 移植（module-map） |
| `LocalAuto35`/`LocalConcl` | 9 | 56,728 | local 章自动/结论层 |
| `SphereKit` | 1 | 216 | `atn2`/`deltaX`/`dihY`/`solY`/`taum` 核心定义 |

**得**

- 文本章确实“立起来了”：`textCapstone` 标准三、零 sorryAx，意味着 `TextCapstone` 这条文本/组装链不再有 `sorryAx`；这是相对论文“文本部分 + LP 在一个 HOL session、分类在另一个”的**单内核统一**优势（注意：`Statement.lean` 的占位定理不在 `TextCapstone` 闭包内，见 3.11）。
- 生成舰队对应论文 84 页附录里的 main estimate、cell-cluster inequality 等细节；`SphereKit.lean:41-175` 用 216 行给出 `atn2`、`deltaX`、`dihY`、`solY`、`taum`、`ly` 等 NLI 共用定义，是整个 NLI 的词汇表。
- `TaylorSecond` 的 4,047 文件、`TaylorCert` 的 `tmCheckA`/`ValidA` 已经形成“精确 dyadic + 共享 kit + 标准三”的工程形态；`TaylorCert/Data.lean:54-86` 用 `TaylorData` 把展开点、梯度、Hessian 和 `taylorExpr` 逐项对齐，`TaylorCert/Check.lean:55` 的 `tmCheck_sound` 与 `Affine.lean:141` 的 `tmCheckA_sound` 是干净的语义出口。
- `PackingAuto21/22/24/25` 等把 packing 章的大块推平；`PackingConcl.lean:169,654` 的 `pa25_wire_capstone_w1`/`pa4_wire_capstone_w1` 是章级出口；`Text/LP` 的 43,078 记录与 LPIds 是 LP 收线的数据底座。

**失**

- **体量与维护**：2.57M 行、5,539 文件，绝大多数是生成物；任何“全树重编”都不可行（AGENTS §4），只能岛协议/单模块。生成器的版本、数据源、重生成脚本必须与模块同生命周期，否则就是不可维护的化石。
- **per-leaf 成本**：`TaylorCert` 的 Variant A 是 HOL 同形，但每叶 269.61–338.92 CPU·s vs HOL 1.402–3.606 s（`docs/taylor-cert-layer.md` §2.2），ε_H 33–98 vs 目标 ≤13；这说明“文本章全闭”不等于“计算层对齐”。
- **Text 0 的口径**：pq 明确说 Text 0 指 capstone 证明项零 sorry，不是源码 token 数；源码仍有非锥 stub/历史（如 `Text/LP` 的 leaf skeleton、`TameSpine` 注释命中）。报告时必须带这个限定，否则会误导外部评审；论文的“84 页附录”也提醒我们，文本章的“覆盖”不等于“行数”，而是“capstone 闭包 + 附录桥 + 两套定义对齐”。
- `Statement.lean:121-128` 仍是 Phase-1 `sorry` 占位，`Final` 用 `TextCapstone` 的独立重述（`TextCapstone.lean:966-970`）承载；两份陈述同形但不同源，长期有漂移风险（详见 3.11）。

**未来启发**

- 给每个生成舰队建“生成器版本 + 数据源 hash + 重生成命令 + `#print axioms`”四件套；这与论文 §10 的审计思想一致，也是 Text 这种体量唯一可维护的方式。
- 优先把 `SphereKit` 的 `atn2`/`taum` 与 NLI 的 atan 表示统一，减少 `TaylorCert`、`Interval`、`Nli` 三套 atan 语义的接缝；论文 §5 的 Taylor 例子正是围绕 arctan 的求值次数做文章（p.14）。
- `TaylorCert` 的下一步不要重复 Variant A/Hessian 界/CSE（已否或已定方向）；转到 T2 精度阶梯、T1 字面量表、T4 锥组合这些“外围但未被否”的降本件（见 §3）。

### 3.10 `Nli` 的 bank/Assembly 子层与 `NliKit` 的分工

- `Nli/Banks/Rest` 21 文件/7,912 行、`Banks/Tsk` 8/2,003、`Banks/Cell3` 15/20,339、`Banks/Ztg` 4/7,282；`Nli/Assembly/Nli.lean` 5,942 行。**得**：债的 bank 归属清楚，`nliCell3QZECFICwt0`、`nliTskIYOUOBFsharpv2`、`nliRestQITNPEA1_1_2` 等真证件都能在 `Nli.lean` 找到单一出口（`:190,739,1407`）；`Banks/Rest/A2QITNPEAGlue` 等 glue 文件把“证书 → bank”的最后一公里分开。**失**：5,942 行的 `Nli.lean` 是巨型 dispatch 文件，任何新债都要改它；bank 文件与 `PackingAuto*` 的陈述源存在双份，索引靠注释。**启发**：把 `Nli.lean` 的投影/接线按 bank 生成，保留冻结签名但减少手改；给每个 bank 建“陈述源 → 证书 → 根出口”三元表，和论文的 “same master file” 审计同构。

### 3.11 `Assembly` 与 `Final`：根面 589 与“看得见的债务图”

**得**

- `Assembly.lean:296-306` 的 `assembly`/`the_kepler_conjecture_from_interfaces` 把四个接口装成终定理；`goodListArchive`（`:278`）已闭；`lpArchiveCertificatesDebt`（`:222`）是唯一 hLP，债务定位清楚。`Assembly.lean` 从 1,972 行压到 318 行（AGENTS §1 NLI P4），根面公理输出逐字节不变，这是结构重构的正面样本。
- `Final.lean:22-29` 给出端到端定理并直接 `#print axioms`；根面 **589 = 585 native + 标准三 + sorryAx**（pq `:44,82`）。这个“把债务图直接打印出来”的做法比论文的分布式信任更透明：论文的 tame 信任藏在 Isabelle `by eval`，我们的 585 条在 `#print axioms` 里逐条可见（`docs/trust-base.md:59-61`）。
- `TextCapstone` 单内核标准三（`TextCapstone.lean:6033`；文件头 `:10-12`）意味着文本/组装侧不再跨 HOL Light/Isabelle 两个逻辑，这一点比论文的“两助手 + 手工翻译”更强。

**失**

- 根面仍有 `sorryAx`（367 条声明级 sorry 的传导），不是零 sorry；585 条 native 也不是标准三。论文 HOL 终定理在其 session 内零公理，但把分类信任放在 Isabelle；两边都不能单独宣称“纯标准三终定理”。我们的 589 是诚实的债务图，但离 AGENTS §1 的终局还有 367 条。
- `Statement.lean:121-128` 的 `sorry` 占位与 `TextCapstone` 的 `TheKeplerConjecture`（`TextCapstone.lean:966-970`）重述并存；`Final` 用的是后者。虽然 `docs/statement-fidelity.md` 已把 `packing`、`ncard`、`πr³/√18`、`r≥1` 逐项对照，但“两份同形陈述”是长期漂移风险，且 `Statement` 的占位定理仍在库里；论文 §10 的第一问就是“did the right theorem get formalized”，我们应把这份对照变成自动 gate，而不是只靠文档。
- `Assembly.lean` 仍 import Text/NLI/LP 全链，单模块编译内存/时间大；`#print axioms` 的 `sorryAx` 是一整条，无法从根面区分 367 条债的族分布（要靠 pq/atlas 对账）。

**未来启发**

- 把论文 §10 的审计清单变成 `Final` 的 CI gate：`#print axioms the_kepler_conjecture_e2e` 的集合必须逐项等于 manifest（585 + 标准三 + 当前 `sorryAx`），`sorryAx` 数/族分布与 pq 对账；这比“再跑一遍全树”更可行。
- 退役 `Statement.lean` 的占位定理或把它改为 `Final` 的别名，只保留一个根陈述；这是防“证错定理”的最低成本动作（论文 §10 的第一问就是“did the right theorem get formalized”）。
- 保持 `Assembly.lean` 的接口投影与 `no bare chains` 纪律；新增债只加到具名 debt 点，不要回到匿名 `sorry`。`Assembly.lean:119-194` 的 `proj_nliContrav_*` 投影族就是“每个合取项一个具名出口”的模板，后续 NLI/LP 接线应沿用。

## 4. 结论：3–5 条按优先级排序的建议

以下建议只引用论文可核页与 pq/nli-campaign 的当前路线；**不**重开 mono 树、E2/E3、Variant A、CSE/Hessian 界、DAG 改写、算术后端 −30% 等已否/已定方向。为避免“建议”被误读成“新路线”，先把边界列成表：

| 不做的事 | 依据 |
|---|---|
| 把 585 条 shard 拉进内核全量重放 | pq/`trust-base.md:28-34`：4,450–6,550 核时且内存不可行；只有 tri 5 件试点待批 |
| W2 合并 585→K+5 | pq §3.1：需用户改裁，且丢分片续跑；不是工程自选 |
| mono/AA/5 节点树、DAG 改写、CSE、Hessian 一阶+界 | `docs/nli-ox.md` §2.10–§2.22 全部实测 NO-GO |
| 新 `native_decide` / 新 `axiom` / 新 `sorry` | AGENTS §2；585 是冻结基座，不是可扩额度 |
| 把 `Text 0` 说成“源码零 sorry” | pq 文件头口径：Text 0 = capstone 证明项；源码 stub 不在锥内 |
| 把 46.5 CPU·h 当 LP 全链成本 | pq §3（2026-12-05 audit）：全链 **88.1–144.2 CPU·h**，46.5 只是 checker；750–1,250 是 lane-hours ERRATA |



1. **P0：先做 T2 精度阶梯直方图（零 Lean）。** 论文 §5 明确说 informal search 会“找每个计算所需的最小精度”（p.15），而我们的 f2/Taylor 叶现在固定 2^-256。用现有 829/ Ox 叶集统计每叶闭合所需精度档与 op 数；判据 ≥60% 叶在 ≤2^-96 闭合且 op 数同量级，再发 Lean A/B。这是最贴论文、成本最低、且不触碰信任的降本件。

2. **P0：做 T1 跨证书字面量表（先 1 叶探针）。** 论文 §5 的 Taylor 例子强调“昂贵的 arctan 只求值一次”（p.14），我们的 tag-11 atan 链仍是每叶重算。把 atan/sqrt 在固定网格上的值做成一次内核验证的 `List` 表，叶内查表 + 单调插值；这与已被否的 box memo/`let` 项共享不同（survey T1 已区分），表用 `List`、不用 `Array`。判据：同一声明标准三、零 sorryAx、wall ≤0.7× 基线。

3. **P1：做 T4 锥组合的零 Lean 覆盖率审计。** 对 RIBCYXU 9 析取、WKGUESB 5 析取，用 LP 找 `a_i≥0` 使 `Σa_i f_i<0` 在整箱成立；这是论文析取/单调性段落（p.14–15）的自然延伸，且不重开 mono 树。判据：≥30% 箱可由单条组合式闭且 op 数 ≤1.3× 单支，再考虑 Lean。它直接服务 Ox 的 107/42 债，不动已落库的 split parity。

4. **P1：LP 按论文 §9 收线，不重开 dual checker。** 论文 43,078 个 LP 15 h 验完（p.24）；我们的数据/检查已到 42,889/42,889、46.5 CPU·h，但 `lpArchiveCertificatesDebt` 仍是 1 hLP、42,889 bound 叶未接线。优先级应是 M-05 全量 + `LpCoverBridge` + 全族语义，把 per-record 接到 `¬Contravening V`；报告 D5 时把“46.5 CPU·h 局部”与“88.1–144.2 CPU·h 全链”分开（750–1,250 为 lane-hours ERRATA），并注明硬件/生成口径。

5. **P2：把论文 §10 的审计做法变成 CI/流程。** 具体三件：archive 主文件 hash + Lean/Python/AFP 三方指纹（防 18,762 vs 19,715 类口径漂移）；`Final` 的 `#print axioms` 集合与 585 manifest 逐项对账；退役 `Statement.lean` 的重复占位、只保留一个根陈述。这三件不改变数学，却是“证对定理、信任可见、可外部复核”的最低成本保障；也是本项目相对论文“两助手 + 手工翻译”最应该制度化的优势。

> 一句话：论文教给我们的是“把昂贵计算压成一次可审计的证书 + 同一份数据跨系统对指纹”；本项目已经在 tame/LP/文本章做出比论文更统一的单内核结构，下一步的胜负手不在再证枚举，而在 NLI 的 per-leaf 成本（T2/T1/T4）与 LP 的覆盖桥收线。
