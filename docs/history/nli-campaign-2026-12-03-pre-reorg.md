> **历史存档（2026-12-03）**：本文件是 `docs/nli-campaign.md` 2026-12-03 重组前的全文，
> 原文逐字保存（仅加本头部）；历史只增不改，纠正加 ERRATA。
> 现役 LIVE 版见 [`../nli-campaign.md`](../nli-campaign.md)。


# nli 战役路线图与结论（活文档）

> **定位**：`nli*` 非线性不等式债的**路线图 / 已闭件 / 负结果 / 下一步**。
> **实时状态数字只有一个出处**：`docs/priority-queue.md` §1/§8 与
> `docs/e2e-reachability-map.tsv`；本文不重复维护账本数字。
> **历史只读侦察**（不是当前状态，勿按它们排产）：
> - `docs/archive/scouts/nli-farm-runbook.md`（旧 G4/lake farm 流程，已被当前
>   内核直编 + 全局单 lean 锁取代）；
> - `docs/archive/scouts/nli-rest-scout.md`（2026-10-22 的 59 rest 侦察）；
> - `docs/archive/lane-archives/nli-bank-triage/`（68 bank 的纯 Lean triage）。
>
> 本文是它们的**当前汇总与索引**；旧文只作证词。

## 0.0a 2026-12-03 状态快照（当日收线）

> 实时数字以 `docs/priority-queue.md` 文件头/§1/§8 为准；本节只记判决与路线。

- **T11**：`t11-debt-map-w1` 完成——76 open = **35 条 `7550003505` 模板 + 41 条直挂**；triple 只覆盖 35/76；4 uniform（`1_1_1`/`1_1_2`/`1_2_2`/`2_2_2`）main-only，其余 31 条 branch-required；**0 条 triple 互蕴含**（d-sum 点序压缩否证）。`packed-t11-probe` 先 NO-GO（3.18 s/叶），`packed-ops-ext-w1` 补 tags 5/6/10 后 **1.92 s/叶 < A2 2.31**，`4_4_4` 达到 **2.69× HOL（3× 带内）**；分支 emitter 用 `pCheckX`。
- **Ox**：`ox-debt-map-w1` 107/42 两批零交集；最少 DAG 集 = **`gamma4fgcy` 值 DAG 家族**（覆盖 147 条 open Ox 数学债）。`ox-cover-builder-w1` **0/12 STOP**——432 `-f''/S` 无 sqrt/atan，**不能对齐** `dihY`/`gamma4fgcy`；12 条归约 **10 个正裕度槽**（4 单调 + 2 曲率 + 4 角点），107 全批改挂值 DAG/Hessian 路线；**`sRoot f = gamma4fgcy` 对齐是普遍缺口**（`AlignKit2.sRoot_f_eqP` 移植）。
- **hard3 HOL 深调**：HOL 官方 azure **mono 未实现**（`informal_search.hl:129-130` `failwith`）；差距是**每叶成本**，packed 是唯一 D5 杠杆。IYOUOBF 最省 = **2D γ4 值 DAG + packed**（不复刻 sharp 三案）；829 的 24,690 h 是**比值传播**（HOL 实测 457.215 CPU·h、333 子盒）；QITNPEA1_1_2 走 **675 节点 γ4 DAG**（目标 3.5×）。先两条零 Lean 叶数 pilot（IYOUOBF 2D `hL23`、829 333 箱）。
- **LP**：`nliLp_5490182221` 已真证（`7a948d74`，G5/NLI6 1,983 叶）；257 的 NLI6 fleet 形已建（`b418312e`，646 叶，舰队实测 PENDING）；旧 bb_arb 257 是 549 的 ~1.6× 量级。549/257 同算法只在 LP 行层面，257 多 `DIH_Y_INEQ` 单调延拓。
- **wt1**：`wt1-full-reemission-w1` 原位 T2 **NO-GO**——pilot 428 行/24.6 s 是**边际成本**（import 原叶）；原位 0.79× 行/0.85× olean/1.22× wall。要回行数需通用 matan/Dlt 字面量检查器（`wt1-litcheck-pilot-w1` 在飞，kill wall >1.5× 原叶）。
- **当前在飞/排队**：C549 全量、T11 main-only、hard3 叶数 pilot、wt1-litcheck；QITNPEA 675 节点 pilot、Ox 值 DAG/Hessian pilot 排队等 Lean 槽。

## 0.0 2026-12-02 状态快照（上午/下午）

> 实时数字以 `docs/priority-queue.md` 文件头/§1/§8 为准；本节只记当日判决与关键实测，避免与账本重复。

- **NLI 债务**：`ox-derive-72-w1` 落库 `ecd21a266`，72 条 Ox declaration 级派生（28 条 alias-only，按用户 2026-12-02 账本口径），SORRIED **442→370**、文件桩 **439→367**、open subdebts **397→325**；根面 589 行 sha `b2b6ebff…` 逐字节不变。
- **Ox**：census 179 open = 72 可派生 + 107 essential（估 820k 行，split 631k/77%）；S2a scout 确认 `chain_idx2` 是**已证条件链**（`Ox3q1hChainBatch1.lean:307`），0/1,159 缺的是 `hsl`/`hbnd`（`Ox3q1hConcaveKit.lean:102`）；W1 后 live **689 槽/107 consumers/378 族**；全量 60–1150× HOL `OVER-BAND`（当前表示/预算，非数学 NO-GO）。**P0 三签名重扫收线**：8,608 / 8,608（同一分裂树）/ 8,486 叶 ⇒ **叶数对 B 不敏感**；per-leaf 269.61–338.92 CPU·s = HOL 372.5 s 的 0.72–0.91× ⇒ **缺口 100% 在叶数**（8,608/族 = HOL 总叶数 445×）；分段 378 族 2.44–3.06e5 CPU·h = 322–405× HOL；**P1/P2 闸 FAIL**（单族 645–810 vs ≤100 CPU·h），不发单盒 Lean pilot，转 HOL-faithful 区间 Taylor（757.3 CPU·h/230）或 PAUSE_COST。`K4` 在 y2/y3/y5/y6 变号 ⇒ B 方向支配不能全局化；族数 378→354→359（严格 tuple）→最多 352。**`ox-hol-faithful-engine-w1`**：8,608→8,608（10× FAIL），但精确 Hessian oracle **72 叶=119.6×**；HOL 叶层机制已在库（`HOL2JetN`/`dInfl/dVB`/`dSlackOk`/最宽维中点二分），瓶颈是认证 Hessian 依赖膨胀（14,181×，tightest 76×）；order-3 Taylor 与符号微分两条收紧失败；engine API 4 文件/753 行、soundness 标准三；下一步 = Hessian 表示层（Taylor model/affine/逐项解析包络/interval Newton），目标 `max|e|/|H_true|≤2×`。
- **T11**：76 open = **35 条 `7550003505` 模板族 + 41 条直挂**；前 10 快赢（`5550839403` 180 行等）；Batch B 20–50 CPU·h、Batch A 120–180、Batch C 500–900；`755` farm 旧外推已归档（`docs/archive/scouts/t11-farm-old-extrapolation-2026-12-02.md`）。**`t11-755-decomp-audit-w1`**：主导因子=**叶数**（旧农场叶数比/每叶分解见 `docs/archive/scouts/t11-farm-old-extrapolation-2026-12-02.md`；Lean 每叶更便宜，瓶颈在叶数）；A2 叶级条件 GO（`1_1_1` exact 2,292 叶/1.72% ABORT，A2-only 746 叶；A2 叶数 ~0.35×、每叶 6.2–11.0× ⇒ 10–30× 优于 exact / 0.2–2× HOL），前置 = Python 补 `AtanN |t|>1` wide branch（Lean 已落 `686431721`）。**ERRATA**：0/35 有逐条证书；仅 4/35 真全域第一析取（`1_1_1`/`1_1_2`/`1_2_2`/`2_2_2`）；19/16 是采样分辨率产物；稳定分法 A4/B15/C1/D15，`4_4_4` 非 P 100% 走 c-slot/多项式。
- **性能**：A1 FAIL（round 中间量无效；常量 box 4.78 s；**ERRATA（box-memo）：216 次/节点是语法引用计数，kernel 对同指针/`let` 只求值一次；sound box memo ≥ landed，Q1 4.15× 不可达**）；A2 成本 GO **5.5–6.8×**（kernel 17.3→2.8 s）但一阶紧度 NO-GO（root `V.lo=−0.3464`，丢 0.57 裕度，需精确 Hessian）；混合证书 `t11-hybrid-cert-w1` **FAIL**：97 H + 52 F 数据层闭（`+0.0389247321`）但 kernel 44.9 s，比一阶 2.31 s / 精确 24.5 s 都慢（olean +43%）；e 通道单独 16.4 s，最小 H 集 97 无单节点可删；transport 未实现，按 §7 止损（当前表示下的负成本/工程结果，非数学 NO-GO）。
- **LP**：语义桥 **146/146** 桥外族 PASS、7 终端 p3–p6 PASS；p7/MED/H7 packed PASS（`decide` 7.8–8.1 s/6 GB；证明叶 60–72 s/12–14 GB/61 KB）；数据叶 **11.53 MB→45,888 B（Data）/86,952 B（Core+Data）**，全库 **5.82 GB 数据侧 / 9.21 GB 含证明叶**；`lp-data-leaf-pack-w1` 方案 C PASS（patch 6 文件 apply-check，未接库）；`lp-generic-sound-w1` 落地 generic `TermX.soundSp` + P7 瘦叶（olean −36.3%，但 wall ≈0：align 68.9 s/78% 的 `getD` 是成本；≤15 s 方法层未达，单趟 align 交 `lp-align-share`）；`lp-align-share-w1` 收线：1,130 模板行 + 单趟/分块 align 已证，P7 align **66.99→23.47 s（3.4×，net 18.2 s）**，`P7_sound_share2` 24.20 s 标准三；≤15 s 差 ~3 s（row variables ≈12 s，datum-cache 预计 8–11 s）；per-graph 共享后全库 align ≈119–143 CPU·h ✓；chunked cols 须 pack 21 `Nat`（literal 67 GB FAIL）；`lp-dat-fleet` 暂停 2,774/42,889。
- **Kc**：`kc-quickwin-census-w1` 收线（零 Lean）：25 open Kc = **0 DERIVABLE + 9 CHAIN（一跳跃到 open LP 原子：5735/p1/p2/case50/Tame9a）+ 16 ESSENTIAL（13 q3 依赖 `ineq120_tauVEF` 四元桥、3 q4 依赖 `ineq119_tauVEF`）+ 0 BLOCKED**；Kc 不吃 S2a，闸只有 LP 证书原子与 q3/q4 四元桥。第一波 `AzimTriLo` + `nliLp_5735387903`（LP 原版 0.514 HOL h；桥 `AzimBridge.lean:245` 已在树，10 行接线）；p1 桥 150–200 行解锁 17/25。批次合计 890–1440 行/23–63 CPU·h/5–10 周串行 + ~50 HOL h LP 门。ERRATA：`bTame ≥ 0.206q` 方向错（`core_le` 给下界，17 行需 `KcArithKit`）；Tame9a 上游 sorry 注记已过期（`TameLpPerimeter.lean:27` 标准三，4 行可供给）。
- **近期重点（2026-12-02 用户定调；同日 HOL T1 审计后 v2）**：**TaylorCert 证书携带 Hessian/Taylor model 层**——第一实例 = **Variant A 仿射多项式 + 全箱 Hessian 区间**（HOL `m_taylor_interval` 同形）；Variant B（二次 + 三阶余项）是 `NO-COUNTERPART` 新对象。工具=C/Python 生成紧数据（不受信）+ Lean `tmCheck` 局部检查 + `soundness`（标准三/零 sorryAx）；Phase 0 格式/基准（ε_H/ε_3 分扫，A/B 分列）→ Phase 1 Variant A 实例（≤100 叶目标；sound 下限更高则报告重定）→ Phase 2 跨 bank（T11/WKGUESB/FHB/ZTG）。章程 [`taylor-cert-layer.md`](taylor-cert-layer.md)（v2）。**Phase 0 已收线**：A 的 ≤100 叶阈值 `ε_H≤13.0`，现 kit 33–98（median 57）⇒ 2.5–7.5×；真实 sup → 7 叶；packed 582 B/叶；B 三阶 ~1e40× 超阈 ⇒ 只走 A。检查器已落 `56311c8e9`；下一步 = C549 93 节点叶 `H_int` 全箱生成器探针（`agg_ratio_H≤13`）。**生成器已收线**：C549 `agg_ratio_H=17.15`（差 1.32×、0.0815 s/叶、slack 逐位一致），Ox fleet 67.36（差 5.2×）；采样箱 H λ=1/2/4/8 → 19/53/199/398+ 叶；B 抽样 T 8–46 叶但认证 T 35/43 箱域守卫失败（T 膨胀中位 8.3e4）⇒ 当前不可认证。**叶数单位首轮对表（同日）**：HOL 每 prep 箱 6,963 叶，我方 378 族 × 8,608 = 3.25M；总叶数比 **2.03×（全 ox3q1h）– 4.37×（107/230 子集）**，不是 445×；总成本 322–405× 中 per-leaf 75–242× 主导；≤13/≤100 叶是子箱口径的过严目标，3× 门槛在射程内（待映射审计钉死）。**`taylor-cert-pilot-w1` GO（`7b4828c6e`）**：C549 单叶端到端，`ValidA`/`tmCheckA`/同陈述，`e_mem` 0 行缺口（`r.J.e_mem`），14 条 axioms 标准三；成本 22.39 s/322 KB vs 叶 9.35 s/1.28 MB，证书本体 ≈4.3 s 同量级；`pilotCheck` 用旧 `dSlackOk` 搬运，独立净成本待 concrete cert + h_mem trace。**`taylor-cert-hmem-trace-w1` GO（`9f1e6709f`）**：通用 trace 检查器 1,434 行，`traceCheck_sound` + `h_mem_of_traces`/`shared`，toy `x³+1` 独立于 `r.J.e_mem`，13 条结构负控 + `narrowNotValid` 语义负控；91 节点 typecheck 425 ms / 增量 0.78 s；**C549 Jet 通道 A/B BLOCKED**（v/g/e 21 通道无 per-node 区间、`dMul` 加权、守卫；标量 trace 只覆盖 v）⇒ 需 Jet 通道 trace 或 per-node 区间格式。**`taylor-cert-tighten-w1` 收线**：**整 prep 箱 3× 线已 PASS（k=0 kit）**——8,608/族 = 1.24× HOL 6,963、378 族 2.03× ⇒ 不需要更紧的 H；子箱 ≤100 线 C549 PASS（k=1 9.691 @0.095 s/叶），Ox 未达（TM k=3 17.683 @35 s/叶；kit union k=4 31.257 @8.53 s/叶；无 sound 路线 ≤1 s/叶 且 ≤13）⇒ `UNRESOLVED`（当前表示/预算）；下一步 R&D = QTM / 单 build 仿射 TM / float64，未实现。**`taylor-cert-jet-trace-w1` 收线（`69b682f19`）**：21 通道检查器 GO，`jetTraceCheck_sound` 完全独立于 `r.J.e_mem`；C549 全箱 BLOCKED——节点 82 sqrt 依赖爆炸核内证死（节点 19 `0±20.18` → 节点 81 `[-1075.58,7294.39]`，kit sqrt 括号无法覆盖）；点箱 93 节点全过、21 项全含；toy `h_mem` + 10 负控；全部标准三。**结论：全箱 v/g 语义不可行，kit 的「点值 v/g + 导数膨胀 + 箱 e」S1 语义是必需的**；下一步 = kit S1 checker（`dVB/dPB/dMul` 区间包含单调性，≈300–500 行）+ `stepX` 引理。**`taylor-cert-s1-checker-w1` GO（`421a63dca`）**：C549 `h_mem` **首次独立证成**（`s1C549Hmem`/`s1C549Valid`/`s1C549_exists`，不消费旧 `e_mem`）；checker-only **1.52 s/叶**，full 4.93 s（hint 3.41 s）= 1.37× HOL 3.606，3× 内；7 条 kernel 负控 + semantic narrow；全部标准三。限制：tags 8/9/11 未支持（Ox 族需要）；C549 tampered `¬h_mem` UNRESOLVED（toy 覆盖）。**`taylor-cert-t11-generic-w1` 收线（`f1fd44734`）**：通用 `NliCert` API（n-generic，`nliCheck_sound`/`nliValidA`/`mkCtx`）落地；C549 回归同陈述；T11 `1_1_1` 149 节点 `t11Hmem_target`/`t11ValidTarget`/`t11Exists` 可证；**tag-7 修复**（`piLit` a=0 vs `const1Lit` a=1，固定 π 规则对后者不 sound）；**T11 成本 full 23.9 s TC/27.35 s wall、checker-only 16.1 s = 3.74× 超 4.3 s**，对老 exact 17.3 s full 1.38×/checker-only 0.93×，对 A2 2.3–2.8 s 5.8–7.0×；瓶颈 `coversJet` 9.8 s + `evalStep` 6.3 s。**OMKYNLT**：`TaumD1Expr` 2,676 op（928 mul/8 sqrt，非 CSE）⇒ adapter gap，UNRESOLVED。**判词**：T11 上新路径不比老 exact 快、远慢于 A2；A2 仍是 T11 路线；证书优势在 C549/Ox。**`taylor-cert-oxfamily-ext-w1` 收线（`82ba02959`）**：`S1Ox`/`S1OxStep`（`s1checkX`/`s1checkX_sound`；tags 8/9/11 = matan/arm/wide atan，不是 flat/mud/mudLs；Ox y4 折叠后只用 0–5）、`S1OxNeg`（12 负控）、`S1LitC549`（字面 hints）、`OxSlice`/`OxSliceValid0/1`（93 节点 `vol_t` 子树、8 叶、8 `s1check` PASS、8 `ValidA`）。**实测**：checker-only **18.85 s/叶**、full 22.97；736 节点外推 **181.8 s/叶、434.6 CPU·h/族 = 50× HOL、16.8× 10.8 s 3× 线** ⇒ per-leaf OVER-BAND；3× 叶数线不变 PASS（1.24×/2.03×）。exact-grid packed literals 总成本更高；full 736 未跑（tag 7 固定 π vs 任意 A1/A2 常数）。**判词**：叶数达标；per-leaf 是 Ox 族新瓶颈；下一步 CSE/常数折叠、coarse packed hints、更便宜 e 通道。**`t11-mono-search-w1` 在飞**（复刻 HOL `try_mono`）。下一步待定：C549 单叶端到端集成（用现有 `e_mem`）vs `H_int` 收紧 R&D。**ERRATA**：HOL 每 pass 叶 1.402–3.606 s（不是 372.5 s/叶，那是每语句箱）；我方每叶 269.61–338.92 s = **75–242× OVER-BAND**；「7,318 叶」是 azure 语句箱（真实 pass 叶 1,601,434）；「0.72–0.91×」「445×」均作废。快照 `taylor-cert-hol-t1-w1/`、`taylor-cert-format-bench-w1/`；`third_deriv.py` T 通道 bug 见 Phase 0 Evidence §E2。
- **其他**：WKGUESB 冻结为 pilot/R&D（D1 4.09× 记录，不继续完整 recut）；FHB 暂停 79/411；重型车道晚间恢复。历史数字/逐条清单仍以 pq 与车道快照为准。

## 0. 口径

- **源码位置（2026-11-28 NLI reorg P2/P4/P5/P6/P5-b）**：手写 NLI 模块在 `lean/Kepler/Nli/`
  （`Banks/{Rest,Tsk,Cell3,Ztg}` + `Kernels/{BoxTree,Tsk,Qitnpea,Ztg,Ox3q1h,Cell3,Gamma4}` +
  `Assembly/Nli.lean`）；`Assembly/Nli.lean` = 原 `Assembly.lean:188–1842` 的
  113 个 `nli*` 债声明（P4 原样搬出，FQN 仍 `Kepler.Assembly.*`）。**58 个旧路径
  shim 已删除**（P5，全树 import 已切新路径）：本文与历史侦察里的旧路径
  （`lean/Kepler/NliBanks*.lean` 等）不再解析，按同名模块的 `Kepler/Nli/*` 新路径读；
  **P6 再把 36 个只被 NLI 消费的 Text 模块搬入**（Gamma4/ZTGJoint/ZTGTrio 家族，
  74,812 行）。namespace 未变 ⇒ FQN 不变。**P5-b 再把 `NliBanks21` 搬入
  `Banks/Cell3/`**（无 shim；221 个 W1DC 生成物与新 manifest 一并重钉）。
  迁移清单见 `lean/legacy/README.md` §已拉回 与 `docs/MIGRATION-436.md` §9。
- `nli*` = `Assembly.lean` 里的非线性 inequality bank 债；每个是一条 6 维盒上的
  量化不等式（常带析取支），由 HOL `ineq.hl` / `PackingAuto*` 的 `bank_*` 陈述承载。
- 终局口径见 `AGENTS.md` §1：585 条 `native_decide` 是**信任基座**，不是债；
  债 = 锥内 `sorryAx` 来源。
- 路线标签（`nli-triage-w1` 口径）：
  - `WIRE`：已有证明/证书，只差接线；
  - `MATH`：残差是单条显式数学命题（代数/单调性/区间）；
  - `MATH-FARM`：数学 + 真实分支切换/接缝分析；
  - `SMALL-CERT`：盒薄/退化，本地小证书可跑；
  - `FARM`：证书回放（bb_arb/TM）才能关；
  - `LP`：`lpArchiveCertificatesDebt`（hLP），43,078 条 LP 终端记录。

### 0.1 证否口径复核（2026-11-22，pq §8 续1397）

> 只区分原命题、当前数学方法、资源预算和运行时；实时状态仍以 pq 为准。

| 车道 | 复核结论 | 后续口径 |
|---|---|---|
| `ox3q1h-c2-joint-taylor-w1` | **工单设计无效**：64叶/两轮修parser/3600s均自设，且开工前已排除全部outer | 数学路线未真正测试；全部限制ERRATA，由忠实HOL复现替代 |
| `chainidx2-y4-sign-cert-w1` | 16×4是自设预算，不是HOL约束 | 改记BUDGET_EXHAUSTED，不据此否定当前数学路线或原命题 |
| `ztg-g4-concave-closure-w1` | Day-1/4⁵剖分是自设预算；实测只否定当前包络/引擎在预算内的表现 | UNRESOLVED/BUDGET_EXHAUSTED，不宣称数学或引擎永远不可行 |
| `chainidx2-hol-path-w1` | NO-GO只针对“直接转移y4凹性结构” | 不得扩张成直接HOL正性证明不可行 |
| `ox3q1h-s2a-build-w1` | 当前N/D、原子/商式包络与超时证据成立，但均不否证原命题 | 保留当前包络UNRESOLVED/BLOCKED；不得把三轮/900s当数学上限 |
| `cell3-wt1-closure-w1` | 独立槽聚合的精确上界确实未闭，且不是原命题反例 | 对“独立槽聚合”判否有效；保留相关性路线仍开放 |
| `fat1-terminal-export-w1` | 三个实测终端的unchanged checker失败，双求值一致 | 只否定这三例的现成checker兼容性，不外推245例或全局引擎 |
| `k1-d2-pruning-pilot-w1` | 混合偏导mixed有真域内反例，且优化成本方向不成立 | 对自拟K1优化判否有效，不涉及原定理真假 |
| `ox3q1h-s2ba-vertex-w1` | 用户按实测源码/RSS/olean成本决定暂停 | 工程不采用，不是数学证伪；未来不得另设无依据4×门槛 |

共同规则：预算耗尽、样本未过和运行时失败都必须列出覆盖与未覆盖，不能包装成数学不可行。详见 `AGENTS.md` §7.2。

### 0.2 战略排序（2026-11-23 只读复盘，pq §8 续1419）

> 本节只给排序与依赖，不维护计数；实时数字仍以 pq 为准。
> 完整报告：`~/c17_backup/lane_snapshots/nli-strategy-review-w1/REPORT.md`。
> 落库版规划：[`../strategy/nli-strategy-20261123.md`](../strategy/nli-strategy-20261123.md)
> （2026-11-23，含 5 个车道方向与混世界约束）。

- **主线（2026-11-27 更新）**：根面恢复 → ~~wt1~~ **wt1 已闭**（`nliCell3QZECFICwt1`
  = 标准三，`4bcbd7ad`；战役档案 [`wt1-campaign.md`](wt1-campaign.md)）→
  **QITNPEA / wt0 的 HOL 原版复刻战役现已按用户裁决暂停**（有效资产与未闭合边界见 §10）。
  旧角点电池与 route R 不再作为当前执行路线；后续重启必须另批，不得自动续派。
  ZTG joint-6 trio、ZTG 余债/解耦 4 与 fat1/ox3q1h 的既有排序不因本节改变；
  历史优先级依据见 §8 第 9 条（2026-11-26 两债侦察）。
- **2026-11-29 更新（当前主线）**：主线转入 **generic checker + cell 化**。
  wt0 checker oracle 形态 **5.07×**（5× 已批，但 6 matan 是假设，**不能关债**）；
  `dMatan` 收线后无条件形态 **13.5× ⇒ OVER-BAND**（六节点 +13.3 s/叶，占净成本 ~50%）；
  wt0 cell pilot **4.30×**（oracle 形态，3/80 kernel-checked；对齐/函数/DAG 可共享，
  cQ/wQ/9 个 sqrt 端点 per-pass）。wt1 cell checker 侦查 **GO pilot-gated**
  （D5 2.29×，1 箱 4.36 pilot 在飞）。QITNPEA 记录并暂停；新 NLI 车道（当前仅
  wt1/wt0）默认 **Lean 4.36**。详见 §11。
- **分档读法**：T1 近闭 1；T2 可走共享 kit 15；T3 农场 27 + T3-mixed 1 + T4 阻塞 2 + T5 LP 3（含 hLP）共 33 条，不纳入 1–2 周数学承诺。
- **不用**：certtm/TM 宽盒量产（Gate-0 已 NO-GO；窄盒 Rule P 有 XLLIPLS 先例）；precompile 只加速 585 native shard 重建/复验，不作用于 NLI 的 kernel decide。
- **合取债纪律**：ox3q1h / TerminalV11 / LpIneqs / Kcblrqc 只报已闭分量，不把部分分支写成 −1。

## 1. 当前分诊（2026-11-15）

来源：`nli-triage-w1`（`a09ad494` 前）的 54+1 对账 + 后续两次闭合。

- 原 54 条 `nli*` 的路线分布：`WIRE 1` + `MATH 5` + `MATH-FARM 13` +
  `FARM-CERT 1` + `FARM 34`；hLP 另计 `LP`。
- **已闭 2 条**：
  - `nliPackIneqDefA`（WIRE，`a09ad494`）：UKBRPFE/WAZLDCD/BIEFJHU 三组件全在库，
    Assembly 1 import + 1 body；
  - `nliRestQITNPEA4003532128a`（MATH，`06285994`）：纯代数，见 §2。
- **基线 AQ** 剩余 = 50 条 `nli*` + hLP（`e4c384e6`）；**现役（2026-11-30 `dfa7d044`）= 45 条 `nli*` + hLP**（RQWUDDU/wt0 已落库；见 pq 文件头；SORRIED 构成以 pq 为准；本节其余「50 条」均为 AQ 历史口径）。
  **ERRATA（2026-12-01，`repo-hygiene-exec-w1`）**：上行「45 条 `nli*`」是 `dfa7d044`
  时点快照——其后 `088cc10c` 拆债改记账粒度（四直挂拆 496 具名子债）、Ox/T11/LP 已
  真证 85 件，直挂计数已不可比。2026-12-01 起现役口径见 pq 文件头 457 段
  （37 rest + 4 Tsk + 4 直挂 + 411 未闭子债 + 1 hLP；文件桩口径 454 =
  37 rest + 4 Tsk + 2 条真实 `*Ids` + 411 子债，**两种分解不可互换**）；
  排产勿用本行 45 条。

### 1.1 审计结论（重要）

- **0 条假陈述 / 0 条空盒**（锥内代表盒逐槽核 + 54 条析取支逐条核）。
  没有 `ht4nn` 式陷阱。
- **3 条锥外影子 `*Ids` 曾是 VACUOUS**（`certLookupDomain → True` 支）：
  Ox/Main/Pack 三条已于 2026-12-01 non-LP fallback DEF-FIX 退役；非 LP id
  统一为 `False`，不得再从影子接口假绿。
- `nliLpIneqsIds`（127/127）与 `nliKcblrqcIneqDefIds`（28/28）是**真债**，保留。
- `get_main_nonlinear` 有 `| _ => True` 回落（109 清单 vs 108 显式分支），
  需一次对表（`nli-triage` PICK-3）。
- `ZTGIJCF4` 模板的 m 槽乘子 `betaBumpLb = −0.005` 比 HOL 后续版本严格强 0.005；
  数值实测陈述仍真（主支余量 +0.0274），建议走 SF 记档。

### 1.2 已排除的便宜路线（不要再试）

- **rad2 望远镜路线已用尽**：39 条 rest 债里带 rad2 析取支的 min rad2 =
  1.674–1.944 < 2；带 `<2` 支的 max = 2.463–2.783 > 2。只有已证的 6 个
  `ZTGIJCF4` 实例满足 ≥ 2（正因已证而不在剩余债里）。
- `RQWUDDU`：dih/η 双支同时贴边，最小余量 4.7e−3，数值路线不便宜。
- `nliTskIYOUOBFsharpv2` 的 `h2d`：sharp corner + 2 维非单调，单点规则不够。
- `nliCell3QZECFICwt0sqrt8` / `wt0corner`：3 轴单调拼接，一轮 ≥ 数百行，
  不是“小证书”。

### 1.3 FARM 34 条重排结论（`nli-recost-w1`，2026-11-15）

- 34 = 30 case-mapped + 4 接口级。分层：**≤10 只有 1 条**
  `nliRestIXPOTPA`（0.59 CPU·h；前 6 个析取支全是多项式，99,915/100,000 叶走
  poly 档，**区间 0.17–28.9**，若 poly 叶实际要 ~1 s 则回到 ~28 h）；10–50 三条
  （`PEMKWU`/`TEWNSCJ` 27.8、`QITNPEAv24003532128` 33.8）；50–200 三条；
  **>200 共 20**（19 条 case-mapped 典型 1,100–1,170 + `nliOx3q1h` ≈64.6k）。
  26 条实测合计 **21,156 CPU·h**，外推 30 条 **≈25.6k**（单核 ≈2.9 年）。
- **根因：宽盒叶树是 ~10⁵，不是 10³**（二叉树恒等式 `leaves=(nodes+1)/2`，
  TSKAJXY 6,512/13,023 交叉验证）；Rule P 单叶生成 6.7–13.4 s、内核 27–50 s。
  TSKAJXY 便宜是因为盒宽只有 0.01；一般 FARM 盒宽 0.4–0.65 ⇒ 差两个数量级。
- **3 条 cell3 = BLOCKED（规则缺失，不是贵）**：case 含 `log`（matan 负分支）⇒
  `tmexact.transOn` 无此 kind；bb_arb 实测 50% 尝试 `sqrt/log 底非正`
  （Lean `Real.sqrt` 负支=0，检查器无此规则）。`TskWKGUESBsym` 1200 s TIMEOUT。
- **盒超集陷阱**：`out/cases` 把 `hminus` 展开成 `[1.2,1.3]`（choice），而 Lean
  真盒被两条标准三定理钉在 `[1.23175,1.23176]` ⇒ `2hminus ∈ [2.4635,2.46352]`；
  必须用 `cases_narrow/`，否则主支数值为负、证书不可能闭合。
- 4 个 `QITNPEA1` case 原缺失（HOL OCaml 模板生成），已用
  `parse_body_raw + emit_rpn.translate_record` 重建。
- 编排者复核：`get_main_nonlinear` **109 显式分支 ↔ 109 ids 精确双射、
  零 `|_ => True` 命中**（AUDIT A-3 的 SUSPECT 关闭；旧「108」漏了字母开头的
  `OMKYNLT 3336871894`）。
- `pipeline/interval/tmexact.py:1172` 的 `arctanINegP` 曾用 `neg`（Dyadic）
  而非 `ineg`（DInterval），真 emitter 在 27 条里 12 条直接崩——已修
  `2d9eb9cc`（smoke `[3,4] → [1.2490,1.3258]` 正确）。
- **判读**：FARM 本地量产判死；`IXPOTPA` 是唯一 FARM-MATH 候选。后续优先
  MATH/MATH-FARM（ZTGIJCF4 γ4/dihY 套件）与 `nliOx3q1h` 的
  「每盒联合角点」路线（230 合取 → 46 线性 + 184 γ4；48 个 y-盒；
  完整签名 = **22 个 dihY 系数 / 44 个 (γ4,dih) 对 / 71 个 (盒,对) /
  125 个全签名 / 144 个 (盒,全签名)**。旧「19 签名 / 67 组合」只看了
  a/b/bump 的部分签名，**ERRATA**）。
- **ERRATA（2026-11-29）**：上条 `nliRestIXPOTPA` 的 **0.59 CPU·h 是已撤回的
  单调角点归约路线下的旧估算**，不能作为当前成本；现状态为 `NUMERICAL_ONLY`
  （γ23-y2 单调归约有精确反例，原定理未反证；完整外证 0%/pending=1）。
  详见 §11.5。

### 1.4 `nliOx3q1h` 可行性（`g4feas-w1`，2026-11-15）

- **46 条线性合取全部可 `linarith`**：精确有理算术，最小余量 **1.416e−7**（仍 >0）；
  这是 230 条里零风险的一批，可先落。
- **184 条 γ4 余量全正**：最小 **3.0205e−4**（#147/#149）、中位 1.975e−3
  （ESTIMATE：60 dps + 角点/5⁶/坐标下降 + argmin 40 dps 区间佐证）。
- **不能拆 `γ4≥G` + `dihY≥D`**：`γ4≥0` 在 18/48 盒为假
  （`γ4(2.52,2⁵) = −0.0055589`）；`dihY≥arccos(1/3)` 在 25/48 盒为假；
  即使用**每盒完美 γ4 下界**，残差仍 9.0e−4…0.2005（中位 0.0678）——
  γ4 最小点与 dihY 极值点不同点。唯一可行形状是**每 (盒,签名) 联合下界**。
- **角点表规模很小**：64/96/128 角点/盒；48 盒 = **3,456 次求值、去重 1,056 点**
  （比旧估 10,368 便宜 3×）。**166/184** 极小在 kink 角点；**18/184 在 y4 内部**，
  角点表高估至多 6.018e−4（16 条 >1e−4）⇒ 这 18 条需一维（y4）补丁。
- **γ4 Taylor/centered form**：ZTGIJCF4 4 条解耦箱 k=2 可行
  （+0.050292 / +0.074140 vs G=0.0403/0.0703），但 131,072 叶 ⇒
  Rule P **983 CPU·h**、生成 1.3–5×10⁷ 行，比角点表贵 2–3 个数量级，**不换**；
  ox3q1h 需 16⁶ 子盒/条 ⇒ **8.6×10⁵ CPU·h（≈98 CPU·年），不可行**。
- **窄盒正面结论**：centered form 损失 ≈ ½·L·r²（L≈1.3–2.4）⇒ 半径 ≤0.03 的盒
  （QITNPEA1/TSKAJXY 类）**一片 Taylor 叶**即可给 γ4 下界；宽盒（r≥0.1）必须靠
  凹性/角点表。朴素区间算术在宽盒上爆（`deltaX` 区间 [−619,1422]），须走
  atom 级 Taylor model。
- **下一步**：先落 46 条 LINEAR；再拿 #147 所在盒做单盒联合角点表 pilot；
  ZTGIJCF4 仍走 Kit A + 216 角点表。

### 1.4.1 联合角点草案实测验证（`ox3q1h-corner-scout-w1`，2026-11-19，判词 GO 条件式）

- **数学成立、全数字可复现**：角点电池 184/184 ≥ B_i（slack +4.5e-8…+1.6e-7）；
  rebate+split 后 min **1.3299e-4**（#71）[exact]；最坏三盒 6⁶ 密网 + 随机点全部
  ≥ 认证下界（头寸 2.8–12.3×）；**解耦口径必死复现**（#147 解耦 −0.1417 vs
  联合 +3.02e-4）——§1.4 的「唯一可行形状是联合下界」结论实测成立。
- **工单级记账缺口（P0 前置，必先修）**：落库 `Ox3q1hChainSplit1/2` 的 hcorner
  槽 = 全维等分格点乘积，19 条 split 合取在现 uniform-m 方案下需 **39,792 个
  非顶点新格点**（当前 S2b 账面 976 点/61 文件/67 万行**完全不含**，40× 缺口）。
  修法纯发射器/常数重发、零陈述改动。
- **重压缩三档（今日武器）**：y4 在 12/19 条全盒 MONO+ [sampled] ⇒ 单调塌缩；
  逐维最优 m ⇒ 10,556 点；真实常数 /8 ⇒ **推荐 3,524 点**（紧 K 档 1,924）；
  修订 S2b 总账 ≈ 4,500 点（976 顶点 + 3,524 格点）。
- **ERRATA 两条**：recost「#138/#208 需更紧 hminus 界」**取代**——真括号
  [1.23175,1.23176] 下 184/184 正、负值只在 choice 超集盒（树内已证处）；
  624 个 y4-patch 点**不需要**（落库链从不消费）。
- **S2a 风险定量化**：K 表正侧头寸实测 1.12–1.56×（y2 族仅 1.12×）；收不进
  ⇒ 机械升 K 重跑三表（脚本随快照，m≤8 仍有 7.5e-5…3e-4 余量）。
- **考古 + PR-47 复核**：HOL 原版（ineq.hl:1559–1581）对 230 条**无专门引理**
  ——全交 `formal_ineqs`（二阶 Taylor + mono_depth=200 导数剪枝，
  **7,318 叶 / 757.3 CPU·h** [exact azure 日志]）+ deserialization 公理导入
  （违 AGENTS §2 不可抄）；64.6k vs 757h 的 **85× 差 = 纯「导数剪枝有无」**。
  64.6k 推导对 naive-farm 口径内洽（无规范形失配），但引用必须带
  「naive-farm」限定——结构化真实规模是 10³–10⁴ 件级（低 3–4 个数量级）。
- **施工规格（SCOUT §6）**：P0 重发 split（mono kit ~50–150 行 + 常数 ~2k 行，
  0.5–1 车道日）→ S2a ~1,350 槽件（20–80 lean-h）→ S2b 976 + 3,524 点
  （现式 3.0M 行/~8 h；**采纳 ZTG G4CORNER 压缩式 110–250 行/点 ⇒ 0.5–1.1M
  行/2–3 h，L2 压缩表示法是 ZTG↔ox3q1h 最大反向转移机会**）→ S5 ~240 行；
  合计墙钟 1.5–3 周、0 农场、0 解冻。快照 `ox3q1h-corner-scout-w1/`。
  **验收口径勘误（编排者裁定）**：单债 −1 后根面仍 **589 逐条同集**（其余
  sorry 在则 sorryAx 在）——变化 = K_SORRIED −1 + 本件消费链恰标准三；侦查
  原报「589→588 sorryAx 消失」口径有误（同 sqrt8 车道同款错误）。

### 1.5 HOL γ4 考古裁决（`g4hol-w1`，2026-11-16）

- **HOL 没有更便宜的 γ4 形式化路线，只有更便宜的信任路线**：叶子层（ZTGIJCF4 16、
  ox3q1h 230、GLFVCVK4 等 6D 盒）不在主树证，走独立 `formal_ineqs` 验证器
  （二阶 Taylor + `mono_depth=200` 局部导数剪枝 + 凸性 glue + 自适应搜索，
  **32–139 叶/盒**），再用 **23,242 条 digest + `deserialization` 公理**导入
  （`serialization.hl:612/623`）。后者违反 AGENTS §2，**不可照抄**。
- **合并层我们已 100% 移植**：`gamma4fgcy_div_sqrtdelta`、`tsk_lemma1`、
  `REAL_WLOG_SIMPLEX`、`CRIT/BRANCH`、`ztg4_ALT`（PA25:13537）、Euler 锚
  （PA21:11558 已证）。剩余债就是 10 条 `bank_ZTGIJCF4_*` + `GLFVCVK4` 4 条 +
  ox3q1h 的 46 线性 + 184 γ4。
- **实测 HOL 成本**（azure `Time` 行）：ZTGIJCF4 16 条 **76.0 CPU·h/556 叶**
  （剩余 10 ≈72.5；`0_0_0_0` 17.8 h、`0_1_0_0` 22.1 h）；ox3q1h 230 条
  **757.3 CPU·h/7,318 叶**；GLFVCVK4 127.9 h/846 叶；中位 404 s/叶。
- **可移植的真杠杆**：`CertTM2` = 二阶 Taylor 节点 + **逐子盒局部导数符号剪枝** +
  凸性对接 + 自适应搜索。我们现有 `Gamma4WideD`/`Gamma4Mono0` 是全局手写引理，
  而 γ4 全局不单调；HOL 用的是局部符号，所以成立，并把叶数从 10⁴–10⁵ 压到 10²。
- **判词**：照抄 HOL+digest 公理 = 禁止；只移合并层 = 零收益；引擎升级 ⇒
  ≤10² CPU·h 有条件 YES；≤10³ 行/盒 YES，≤10³ 行/10 条全债 NO（≈10⁴ 行）；
  现行一阶 Taylor/角点表直上宽盒 = NO（4⁶–16⁶ 叶）。
- **建议**：立 `g4port-w1`（引擎车道，非合并层），pilot `ZTGIJCF4_0_0_0_0` +
  `_0_1_0_0` + ox3q1h `#147`；判停线 ≤3 CPU·h 内核、≤5k 行/件。零风险并行：
  ox3q1h 46 条线性立刻 `linarith`。
- **`g4port-w1` 结果（2026-11-16 09:39，GO 条件式）**：四杠杆全部复现；pilot 叶数
  **81/60/47**（s=10）/ **30/22/10**（s=3），估计内核 **1.35/1.00/0.78 CPU·h**、
  行数 **4.15k/3.10k/2.45k**；对比 HOL 139/75/~32 叶、bb_arb ~10⁵ 叶、
  centered-form 131k/16⁶ 叶。**唯一 Gate = Lean 侧可证三阶导界 `Jet3`
  等效 safety ≲10**（s=30 ⇒ 380/288/134 叶，仍 <10× NO-GO 线但超 2× GO 线；
  s≥100 不闭合）。Gate-0（1 天）= `Jet3.lean` dyadic 三阶区间 AD 紧度 pilot；
  过关 ⇒ `CertTM2.lean`(~2k 行)+`BBTree2` ⇒ 落地 #147→p1→p2。全部叶数为
  ESTIMATE（L3 是采样界），形式化必须由 Lean 三阶 Taylor model 重做。
- **勘误**：`NliBanks17.lean:12-14` / `NliBanksZTGIJCF4Route.lean:57-60` 的
  “Euler 锚未证”已过时；`PackingAuto25.lean:12031` 的“两处 sorry”注释过时；
  Route 头注把 γ4 桥不可用归因于锚，真因是该桥只适用两长四短窄型盒。

### 1.6 剩余 MATH/MATH-FARM 审计（`nli-rest-math-audit-w1`，2026-11-16）

- **ENGINE 三条**：`FHBVYXZa`（**分支改写：主支 ∨ eta126²<1.34² 两支即足，rad2 冗余**；
  minimax +7.677e−3；80–260 叶/1.4–4.4 CPU·h）、`FHBVYXZv2a`（接缝最紧 +2.124e−3；
  100–300 叶/1.7–5.0 h）、`QITNPEA5400790175a`（主支 min −7.2693e−3 在双折点角；
  minimax +4.121e−3；100–280 叶/1.7–4.7 h）——全部在 g4port 判停线内。
- `RQWUDDU` = ENGINE primary（MATH 备选高风险）：minimax **+2.155e−3** 三支严格等振；
  **ERRATA**：triage X-1 的 0.00474 → 0.002155（2.2× 紧）。
- **MATH-REDUCE 三条（纯手工可写）**：`Cell3corner` 300–500 行最便宜（三轴导数
  +0.017585 全正、matan 全程正支，无需 NliBanks12 拼接）；`Cell3sqrt8` 400–800 行
  （三轴导数全正，matan 实参变号但导数不变号）；`IYOUOBFsharpv2` 1–1.5k 行 hybrid
  （hmono min ∂ +0.13110 + h2d 三件套）。
- **前 3 推荐工单**：`cell3-corner-mono-w1` → `cell3-sqrt8-mono-w1` →
  `iyou-sharpv2-slots-w1`（各 −1 sorry，纯 MATH）。ENGINE 波（Gate-0 后）顺序
  **FHBVYXZa → QITNPEA → v2a → RQWUDDU**。
- CONFIRM：三处角点 dip 精化为 −5.55894e−3/−1.12589e−2/−7.26930e−3（VERIFIED-iv）；
  NliBanks12 Δ 范围逐位复现；g4hol 外推无矛盾。
- **ERRATA（2026-11-18，`b0-joint-envelope-w1`）**：FHBVYXZa/v2a 的上述
  minimax +7.677e−3/+2.124e−3 是**非最优驻点，不是全局 sharp 余量**；本车道复现为
  **+4.813e−3/+1.104e−3**（数值 ESTIMATE）。两条债的 η 接缝有内点极小，
  `max(g,c−η²)` 非凹，不能套 96 角点表。详见 §1.11。

### 1.7 全量路线地图（`nli-map52-w1`，2026-11-16）

> **ERRATA（2026-11-16 16:39，`terminal11-census-w1` 实测对表，详见 §1.9）**：
> 本节 TerminalV11 相关判词修正——① 「104 NO-CASE」→ 实为 **83**（漏 cases_prep/
> 18 + 库内证书 21，全层覆盖 26/109）；② 「4717061266 补粘合」「语句级先行步未估」
> 双双 **STALE**（T0 语句级展开已落库 LA1:1900–2158）；③ 「68 MATH 候选」shape 口径
> CONFIRM 但 route 口径 6→3（574/183 测后改判机器分割）；④ 本条 route_tag
> MATH-REDUCE → 实为 **FARM 主导**（109 支 = 85 FARM-EMIT / 21 ENGINE-LEAF /
> 3 MATH）。其余 51 条不受影响。

- **对账零差异**：52 条 `nli*` + 1 hLP 在 map.tsv SORRIED 段 / pq 文件头 /
  `Assembly.lean` 债行（:402–:1834 52 条 + :7104 hLP）三方逐名吻合；
  族分解 rest 38（含 ZTGIJCF4×10）+ tsk 5 + cell3 5 + 直挂 4 = 52。
- **路线全判、零 UNRESOLVED**（`NLI52_MAP.tsv` 53 行×11 列，快照 `nli-map52-w1/`）：
  **CERTTM2-ENGINE 31 / ZTGIJCF4-KIT 10 / MATH-REDUCE 4 / FARM-BLOCKED 3**
  （cell3 wt0/wt1/wt2A，log+负底规则缺失）**/ LP-GATED 2**（`nliLpIneqs`/
  `nliKcblrqcIneqDef`）**/ CORNER-TABLE 1**（`nliOx3q1h`）**/ IN-FLIGHT 1**
  （`nliTskXLLIPLS`）。本车道新判 0 条——52 条全部落在 recost 34 + audit 7 +
  g4feas/g4port 12 + 在飞上下文的覆盖内；本图价值 = 判词首次逐条对齐到债单本体
  （Assembly 行号 + ineq.hl 锚 + gate 依赖 + 排产位）。24 条锚逐条开文件核过
  （发现 HOL id `PEMKWKU` 比 Lean `PEMKWU` 多一 K）。
- **endgame 两分支**：
  - **Gate-0 过** ⇒ ENGINE 波可吃 **43/52**：XLLIPLS 收尾（在飞）→ 纯 MATH 3 →
    现行引擎 4（IXPOTPA 0.59 CPU·h 起，共 ~90 h）→ audit 序 4 条
    （FHBVYXZa→QITNPEA→v2a→RQWUDDU，1.4–13 h/条）→ ox3q1h 46 线性立即 linarith →
    ZTGIJCF4 γ4 10 + ox3q1h 184 γ4 + P5 大批 23 条（1,100–1,170 h 压到 0.8–2 h
    量级，**ESTIMATE**，形式化须 Lean 重做）。
  - **Gate-0 挂** ⇒ 无 gate 只能整条清 **9 条**（XLLIPLS + MATH 3 + 现行引擎 4 +
    ox3q1h 走 48 盒联合角点表）；ZTGIJCF4 Kit A dihY 半边可落但非整条 sorry；
    其余 43 条冻结在 Gate-0/农场/LP 三类 gate。
- **空白点（UNRESOLVED-类风险，如实标注）**：
  ① `nliMainNonlinearTerminalV11` 最粗——109 清单 104 条 NO-CASE、68 条 MATH 候选
  无逐条余量 ⇒ **下一个审计车道候选**；
  ② cell3 wt0/wt1/wt2A 主盒单调性未测量（audit 只测 corner/sqrt8 子盒；当前按
  FARM-BLOCKED 记）；
  ③ **锥外 `*Ids` 影子**：原 5 条中 3 条 VACUOUS（Ox/Main/Pack）已于
  2026-12-01 DEF-FIX 退役；剩 2 条真债清单侧（LP/Kc）不在任何债单；
  ④ `Assembly.lean:1897` 注释「ox3q1hP25 本体即 sorry 型 opaque def」过时
  （本体 2026-11-06 DEF-FIX 已显式化 PA25:94，nliOx3q1h 是纯证书债）——
  过时注释清理第 4 条候选。
- hLP 附注：LP-GATED（42,889 bound 叶；**磁盘 ERRATA：b2 packed 单叶 395,784 B vs A0 19,404,032 B = 49×** ⇒ 全量 ≈**17 GB** 非 1.2 TB——未应用资产与完整口径见 pq §1「LP 是否带入收工」行与 §1.30；真实门槛 = 750–1,250 CPU·h + 覆盖桥 2,500–5,000 行 + b2 车队化 2–4 周，等用户算力裁决）。

### 1.8 Gate-0 预研（`jet3-pre-w1`，2026-11-16）——Gate 定义修正 + 施工图

- **GO 概率 ~60–65%，且比 §1.5/g4port 设想更便宜**：判据不是"三阶导界是否存在"
  （1-D MVT 伸缩必存在、无四阶项），而是 **d2B 包络紧度**。
- **Gate-0 重定义（修正 g4port 判词）**：由"evalJet3 紧度 pilot"改为
  **"d2B 供给器紧度 pilot"**——三供给器同测，**C1（符号 ∂² + 盒区间求值）首选**：
  HOL `formal_ineqs` 以同一配方量产 23,237 叶（`informal_taylor.hl:31–135`），
  等效 safety 落我们 s=3–10 区间；C1 的 Lean 侧资产 90% 已在树内量产
  （`derivIExprM`/`DerivSafeOnM`/`checkPosFaceLo_sound` 在 `C549Mono.lean:52/87/438`、
  `evalTMHullD2` 在 `CertTM.lean:3814`），**新数学仅 2 件**（`taylor2_faceLo`、
  `concFace`）。**ERRATA（2026-11-30 `c549-kcblrqc-recon-w1`）**：`C549Mono.lean`
  已随 2026-11-20 `47f67379` 锥外库存清理删除（git 可恢复）；本条引用的三处
  资产需从历史恢复或重新证明后才可用。Jet3 三阶 flat 槽（`Fin n → Fin n → Fin n → DInterval`，非嵌套）
  降级为"C1 太肥时的升级件"。
- **体量**：C1-最短 GO 路径 ~19 引理/**1,900–2,600 行**；Jet3 全量条件追加
  +21 引理/+2,600–3,800 行；发射器 400–600 行 Python。
- **GO 判定表**：主判据 = certified 包络回灌 B&B 叶数（s*≤10 GO / 10–30 灰区 /
  \>30 NO-GO；等价 2×HOL = p1≤278、p2≤150、p3≤64）；辅 ρ1=cert/true≤3、
  decide≤3 min/叶、300 点采样零违例。**最大风险** = p1 MONO 宽维叶
  （w≈0.116、余量 7.8e-4）。
- **考古**：HOL `formal_ineqs` 止于二阶（`m_taylor_interval` 无三阶层，
  soundness 用 `has_bounded_second_derivative`）——三阶为本仓新杠杆，
  无上游死路/活路标记。
- 工单建议已就绪：**`jet3-g0-w1`**（P0–P3，见 `jet3-pre-w1/DELIVERY.md`）——
  半天可判 C1；发车时机 = 二 lean 槽空出（ztgmain Kit A 收线后）。
  详细 `lane_snapshots/jet3-pre-w1/JET3_PLAN.md`（31KB）。
- **2026-11-16 20:20 发射器落库 + Gate-0 判定精化**（`certtm2-emitter-w1`，
  落库 `c10e1f6d`）：生产发射器 `pipeline/interval/certtm2/`（10 文件 2,583 行，
  纯新增）——3 叶校验 **81/60/47 与 g4port s=10 零失配**、采样 **0 违例**
  （float 300 点×188 叶 + mpmath 60dps 复核 98 叶块）、确定性 SHA 双跑一致。
  **关键测量 `certOk = 0/188`**：C1 纯区间求值在 s=10 宽叶 wrap 严重
  （GB ~500×、HB ~5000×；2^s 细分每级仅 ×2 收敛不可行；归因 = rad 分子/分母
  相关性丢失 + 二阶链式 (∂)² 复利 + 19 dihY 项无关联求和）⇒ **`jet3-g0-w1` 的
  C1 判定必须用 TM-hull/Δ-族精确值域作载体**（与 JET3_PLAN 原设计一致），
  纯区间版出局；NO-GO 分支下 engine/dyad/audit/exprs 仍可复用。
- **2026-11-17 02:10 Gate-0 判定 = NO-GO（边缘、外推口径）**（`jet3-g0-w1`）：
  TM-hull 版 certOk **132/188**（≥100 线 PASS；g0 还发现并修复了 emitter
  `exprs.dihXf_t` 置换 radicand floor 缺陷——0/188 的一大半根因，落库 `ca1c7677`）；
  P2 decide ≤4 s/叶 + axioms [propext] 全 GO；**但 certified B&B 宽前沿 60–120
  s/节点 → 叶数外推 s*≈35–80 ≫ 30**。ρ1 中位 24.7；瓶颈 = 一阶线性 wrap
  （每细分级 ~2×）。**后果（§1.7 挂分支）：ENGINE 波四工单搁置，43 条冻结**；
  无 gate 可清 = 9 条。战略分叉（接受 NO-GO / 质疑外推 / 混合路线：132 叶当场闭 +
  56 宽叶角点表）**待用户裁决**。详见 `jet3-g0-w1/P3_MEMO.md`。

### 1.9 TerminalV11 109 支普查（`terminal11-census-w1`，2026-11-16）——闭合算术定案

- **109 支全判零 UNRESOLVED**（`TERMINAL11_CENSUS.tsv` 109×18，快照
  `terminal11-census-w1/`）：结构 = 74 显式 HOL add（`main_estimate_ineq.hl` 71 条带
  Main_estimate tag 全命中 + `ineq.hl` 3）+ 35 hex 循环族（`make_hex_ear`，C(7,3)）；
  `get_main_nonlinear` 109↔109 双射复核通过、`|_ => True` 回落零命中。
- **route_tag**：**ENGINE-LEAF 21**（20 支 T11Glue 已粘 + `8405387449` 在库未粘
  40,785 叶/498 分片——scout「20」之后的增量）/ **FARM-EMIT 85**（5 case JSON 在库 +
  35 hex 模板 + 40 直发 atan + 2 高维 prep + 3 多项式分割）/ **MATH-REDUCE 3**。
- **闭合算术**：关 `nliMainNonlinearTerminalV11` 还差 **88 支证明 + 接线** = 85 农场
  （scout 口径 500–700 mh；TM 层视 Gate-0）+ 3 MATH（余量已测：num1 顶点极小
  **+52.512319 / +11.734635** 精确有理、645 slab deltaY **−0.46104538** 精确——三者皆
  「multiaffine + 单变量凹 ⇒ 64 顶点枚举」即完整证明）+ 1 补粘（8405387449）；
  **部分证明不减 SORRIED**（合取债）；20 支已粘但 T11Glue 未 import 进锥；
  语句级展开 T0 已落库（LA1:1900–2158），剩的是接线与证明、不是语句缺口。
  另：574/183 已被 iv 分割**全闭**（uncovered=0）、717 disj1 支配 99.1% 网格
  （剩余条带归机器分割）。
- **cell3 wt 三条补测**（map52 空白点③解除，`WT_CELL3_MARGINS.md`）：三 prog 对
  hminus 偏导恒 0；**wt0** farm 盒全局最小 **+1.783e-4**（iv，角点 (2.01,2,2)），
  无反例但三轴导数变号 ⇒ corner 单调模板不能照搬、**FARM-BLOCKED 维持**
  （阻塞在 log/matan 规则层非负值）；旧判 **wt1/wt2A** Lean 盒 y5/y6 严格单调增 ⇒
  「单调归约 + y4 一维证书」MATH 可行（极小 +4.514e-5 / +3.011e-3，iv 包围）。
  **ERRATA（2026-11-18，§1.15）**：wt2A 的 y5 全盒严格增已有高精度数值反例；
  wt1 未由本车道证明，旧单调结论不得直接当已验资产。
- **ERRATA（对 map52/recost/scout，§1.7 已注）**：① 104 NO-CASE→83；② 「5 γ4」→
  109 支无 γ4（实为 taum×4 + deltaY-disj×1）；③ 补粘合/先行步两条 STALE；
  ④ recost「引用型 36」→ 35；⑤ route 口径 6→3；⑥ scout「89 vs 87」内部不一致 →
  现行 FARM-EMIT 85。求值器 4 组 pin 全过（restcore.c3 逐点吻合、nb11
  3.7446884e-3 复现、recost DISJUNCTS 独立复现）。

## 1.10 Bernstein 代表定标（`bernstein-representative-w1`，2026-11-18）

- **多项式义务 GO（仍待真实 Lean 单叶定标）**：ZTG 四债均根盒 1 叶；
  q=64/25 三债各 1,215 系数 / 57,142 B / 约 0.42 s，q=36/25 经两次单调剪枝为
  81 系数 / 2,488 B；rad2/eta 守卫 1–3 叶毫秒级。与库内 bespoke 对照，
  32 角点 + Jensen 链可由一张六维 Bernstein 张量替代。
- **通用超越后端 NO-GO**：BIX 代表节点的 √ 整盒仿射误差 5.944，约为 slack 的
  2,662 倍；atan 的 Q 跨 −1；`chord(S)^5` 单分数组合达 126,607,131 系数。
  **先代数化是 Bernstein 后端的必要门，不是可选优化。**
- 编排者复跑 42 项自检、ZTG、守卫均 PASS；P1 输出复现关键数字。**验收勘误**：
  编排者追加的 ε 曲线复跑继续进入 level 3（262,144 盒）并于 840 s 超时，
  故不记“P1 全进程 PASS”；车道原始日志与已打印的 0–2 级曲线可供复核，
  不据此补称完整 RC。
- **Lean 单叶定标 = 暂缓（`bernstein-kernel-pilot-w1`，UNRESOLVED，可重启）**：设计 A 的
  MvPolynomial `DecidableEq` 不可归约；设计 B' 通用核虽在 `bk13` 单次 RC=0，但当前
  WIP 又有 exponent/Finsupp 错误和 heartbeat 超时。81 系数叶仍卡 Quot/Finsupp/Eq.rec
  的 decide 归约，1,215 根叶未开始，故没有完整 wall/RSS/olean/axioms 定标。
  原跑与续跑均 2 h 超时，按多轮/长上下文暂缓；**Python GO 不得写成
  Lean pilot GO，完整 BernsteinKit 当前搁置**。这不表示永久判死；以后若有新表示或
  性价比证据，可由用户明批 fresh representation 重启。详见快照 `ORCHESTRATOR_NOTE.md`。
- 交付：`~/c17_backup/lane_snapshots/bernstein-representative-w1/`。

## 1.11 B0 八债联合包络（`b0-joint-envelope-w1`，2026-11-18）

- **数值 GO，非形式证明**：五主债由 L1/L3/L5 三张共享支撑面覆盖；Q581/Q565
  由纯有理支配推出。FHBb 主支全盒估计最小 +3.804e−3，析取冗余。
  这六债共享 96 角点 / 60 对称轨道，最小均在 `(2.52,2⁵)`，联合包络最紧余量
  **+7.968e−5（ESTIMATE + 局部 iv）**。
- **FHBa/v2a 不能套角点表**：η 守卫集在 d 空间不可分，`max(g,c−η²)` 非凹；
  改走两条一维 η 边界曲线 + 8 个单调性符号。sharp 余量 = **+4.813e−3 / +1.104e−3**，
  推翻 §1.6 的非最优驻点值。
- B0 内 `deltaX ≥ 144`（数值估计），唯一 lmfun 折面 `y1=2.52`；96 角点精确求值用
  `63/25`，避免浮点字面量造成约 1e−11 误差。
- 编排者端到端复跑：12 pin、gamma3f 直组/桥（差 7e−15）、421,875 点扫描、主债细化、
  seam3/4、包络、96 点/60 轨道均与交付一致。全局最小仍是 ESTIMATE，形式化依赖
  `g4-hessian-scout-w1` 的凹性证书与两条曲线证书，**未移动 SORRIED**。
- 后续候选：`b0-master-lean-w1`（hL1/hL3/hL5/hbb 六债共享装配）与
  `fhb-seam-curve-w1`（两条 η 曲线），均待用户裁决。
- 交付：`~/c17_backup/lane_snapshots/b0-joint-envelope-w1/`（含
  `ENVELOPE.tsv` / `CANDIDATE_POINTS.tsv` / `B0_MASTER_PROPOSAL.md`）。

## 1.12 二阶导代数化与整盒否证（scout + `g4-hessian-lean-w1`，2026-11-18）

- **atan-free Hessian 成立**：dihXf 全部 36 个二阶偏导可写为
  `A·Pᵢⱼ(x)/(4x₁^a(u₁₂₆u₁₃₅)^bΔ²)`，P 为次数 ≤12 的多项式；商公式与 Lean
  一阶闭式在 ℚ(x) 精确相等，36 对 40 位三段互验通过。
- **切片纯多项式化**：在 kink 片内，分段仿射加权二面角函数可写为
  `main''(t)=s·N(t)/D(t)`（s=√Δ）；符号由 `N·D` 决定。N 对
  `(2mm1/π,8mm2/π)` 分别线性，故四个有理角点 + 1-D 精确 Bernstein 即充分。
- **ERRATA（Scout lmfun 权重 factor-2）**：`assemble_slices.py` 两处把权重减半
  （ell 分母 52→26、lam −100/104→−100/52）。旧 N/D 数值与旧余量一律不再引用。
  修正装配已由编排者重跑：B0 两片四角点 Bernstein 仍全负（左 max 约
  −4.39e102、右约 −2.04e91）；ZTG `0_1_0_0` 在 `t=20001/10000` 仍有
  sign(N)=sign(D)=−1、Δ>0，凹性破坏成立。**结论方向保留，旧数字作废。**
- **Lean W1/W5 已真证并独立验收**：`Gamma4ConcaveBridge.lean` 给出
  `concaveOn_of_hasDerivAt2_nonpos`；`Gamma4DerivSecond.lean` 给出全部 6 条对角
  `dihXf_hasDerivAt2_x{i}_x{i}`。编排者从快照源编译 RC=0（2.23 s / 5.05 s）、
  岛协议消费探针通过，8 个检查公理面均标准三；~~文件尚未落库~~
  **已落库 `b9134d34`（2026-11-19，joint-6 侦察勘误：本注记过时）**。
- **整盒基坐标量化 = UNRESOLVED，且凹性归约被证伪**：单调性、盒级逐坐标凹性、
  张量直铺三路均不可行。交付插值多项式独立复算 `∂²Q/∂y2²` 的 4×4 精确网格为
  12 非正、4 正，故不能套角点凹性归约。修正装配 4,374 点 Q 全负仅是数值证据；
  整盒需要新的分段/代数证书，不得直接发 `b0-master-lean-w1`。
- 固定 all-2 基点路线仍有低成本数据（N=M·P₇、4 角点 P₇≤0、deg-78/80 ring
  约 7.4 s），但它不等于整盒定理，只能作为低优先机械件。
- 交付：Scout `~/c17_backup/lane_snapshots/g4-hessian-scout-w1/`；
  Lean/勘误/整盒否证 `~/c17_backup/lane_snapshots/g4-hessian-lean-w1/`。

## 1.13 FHB η 边界代数核心（`fhb-seam-curve-w1`，2026-11-18）

- **UNRESOLVED，未真实 −1**：405 行 `FhbEtaCurve.lean` 已证 η126² 的有理商式、
  边界二次曲线、判别式因式分解、显式根式 `fhbX2Root/fhbY2Star` 及盒内/边界性质；
  另证 `nliRestFHBVYXZa_of_eta_disj`、`fhb_eta_disj_of_hba`、`fhb_hba_of_floor3`
  三个归约接口。主仓未落库，Assembly sorry 未动。
- 编排者从快照源独立编译 RC=0（约 9 s / 5.8 GB），11 个 `#print axioms` 全标准三；
  岛协议消费探针通过。独立日志在快照 `ORCHESTRATOR_CHECK/`。
- **B0 草案修正与 ERRATA**：旧稿所谓 ∂γ4/∂y3、∂y4、∂y5 全盒数值为正，是 guard 采样
  误推全盒；`fhb-floor-mono-w1` 已给出三轴非单调的高精度数值反例（§1.14）。∂y6 与 ∂y2
  在 guard 上变号，也不能简单单调推进。剩余 = m3/m4/m5 + 3-D guard 正性（N3D、7 边界片、
  1-D 曲线 `γ4(y1,y2*(y1),2⁴)≥7e−3`）。304 个 Newton 种子仅是侦察，不是 N3D 证明。
- `fhb-floor-mono-w1` 已收线为 UNRESOLVED（§1.14）；`fhb-g3pos-w1` 独立在飞。
  FHBv2a 在 FHBa 真闭合前不启动超越部分。
- 交付：`~/c17_backup/lane_snapshots/fhb-seam-curve-w1/`。

## 1.14 FHB 地板比较：一阶单调否证与凹性归约（`fhb-floor-mono-w1`，2026-11-18）

- **UNRESOLVED，未真实 −1**：m3/m4/m5 本体均未证明，主仓未落库，Assembly sorry 未动。
- **一阶单调路线撤销**：编排者用 60 dps 自适应微分与中心差分独立复算，二者约 15 位一致：
  `∂γ4/∂y4 = −0.09314667568151258` @ `(2.6508,2,2,2.4635,2,2)`；
  `∂γ4/∂y3 = ∂γ4/∂y5 = −0.05788818698069536` @
  `(2.6508,2,2.4635,2,2.4635,2)`。这些点均在 B0；y4 纤维函数值也直接先升后降。
  这是**高精度数值反例，不是 Lean 形式反证**，但足以否定继续按“全盒一阶导数 ≥0”
  证明地板比较的路线。
- **求值器定量勘误**：车道闭式端口在同点分别给 −0.07182445、−0.05463538、−0.04736590，
  与自适应微分同号但不等值；因此不能宣称“闭式/FD/mpmath 三法定量互证”。当前只采
  自适应微分 + FD 的符号结论，车道关于分量抵消量的定量叙述不据此升级为证据。
- **已真证的只是归约**：166 行 `FhbFloorMono.lean`（**ERRATA 2026-11-30 `rest37-asset-sweep-w1`：现居 `lean/legacy/`（B5 零 importer 移入），消费前 git mv 复活；同类：legacy ZTG 三件**）给出三条
  `fhb_m{i}_of_concaveOn_and_endpoint`：槽纤维在 `[2,2hminus]` 上凹，且地板值不超过
  顶端值，即推出原 m3/m4/m5。编排者独立编译 RC=0（3.74 s / 5.58 GB），五公理面标准三；
  岛协议将三归约直接喂入真实 `FhbEtaCurve.fhb_hba_of_floor3`，RC=0（3.21 s）且标准三。
- **剩余义务**：H1 纤维凹性与 H2 五维端点比较均未证；243 点二阶导全负和随机采样仅是
  数值侦察，不是盒级凹性或不等式证明。车道把它们估为高维证书工作，但这不是形式化的
  复杂度下界；不自动续发农场、CAD 或分段陈述改动。日志在快照 `ORCHESTRATOR_CHECK/`。

## 1.15 cell3 wt2A 核归约与 y5 单调性勘误（`cell3-wt-math-w1`，2026-11-18）

- **UNRESOLVED，未真实 −1**：wt2A 的三维核不等式未证，wt1 未动笔；主仓未落库，
  Assembly sorry 未动。
- **已真证归约**：新文件 `NliBanks19.lean`（288 行）给出显式 `w2aG/w2aD/w2aF`、
  h0cut/lfun 辅助、盒上 `upsX>0`、`eta_y²` 与 `deltaX` 的双向归约，以及
  `bank_QZECFICwt2A_of_core`。剩余精确义务是
  `∀ y4 y5 y6 ∈ box, deltaX(y4²,2,y5²,2,y6²,2) ≥ 0 → 0 < w2aF y4 y5 y6`。
  编排者独立编译 RC=0（5.70 s / 5.78 GB），八公理面标准三；真实 bank 类型的
  消费岛探针 RC=0（3.20 s）且标准三。日志在快照 `ORCHESTRATOR_CHECK/`。
- **旧 y5 单调路线有反例**：独立 BackendM 60 dps 在 `(2.4635,2.5156,2)` 得
  `∂w2aF/∂y5 = −8.4182757987e−5`，步长 `1e−7/1e−9/1e−11` 一致，且该点 Δ>0。
  因此旧 `WT_CELL3_MARGINS` 的“wt2A y5 全盒严格增”不可用。y5=2.513 处导数反为正，
  所以这里只确认反例，不把整个 `[2.513,2.519]` 误写成负导数区间。该反例是数值证据，
  不是 Lean 形式反证。
- **数值可行性 ≠ 证书**：bottom-edge 单 cell 矩形下界约 +2.97e−4，车道建议
  8–12 cell 的无导数路线；但其极值来自采样，核证书尚不存在。极小约 +3.25e−3、
  wt1 约 +4.514e−5 都仍是估计，不能计为闭合。不自动续发 cell 量产车道。

## 1.16 只读数学/文献调研（`nli-math-research-w1`，2026-11-18）

**这是路线调研，不是证明成果；以下候选均未发车，覆盖数与加速比均为估计。**

- **原版机制已核实**：[Hales 回顾 §5.3](https://arxiv.org/html/2402.08032v1)
  明确给出二阶 Taylor + B&B、偏导定号降维，并建议共享二阶导界、批量利用共同结构及
  非负线性组合消析取。HOL 还有 `partial_convex_max`
  （`reference/flyspeck/formal_ineqs/verifier/m_verifier.hl:798`）和
  `mono_depth=200`（`reference/flyspeck/formal_ineqs/informal/informal_search.hl:266`）。
  这些是局部 glue/共享服务，不意味着 B0 整盒凹性或 wt2A 全盒单调成立。
- **代数化确有原版先例**：[A Revision of the Proof of the Kepler Conjecture §5](https://arxiv.org/pdf/0902.0350v1.pdf)
  对 √、倒数、arctan 按正负出现方向采用单向多项式逼近，并在 sharp 点取等；
  一例最后得到 12,945 单项、总次数 18 的有理系数多项式。它支持“局部、紧夹逼 +
  多项式证书”，不支持已被本仓否证的“整盒宽界 + 单分数组合”。
- **首选最小探针**：只拿 `QITNPEA1_1_2` 做零 Lean Phase 0，测 sharp 点锚定的
  arctan 有理夹逼、√ 割线/切线与区域雕刻的总误差/余量；不过线即停。其次是把
  `(dihY,γ4)` 联合下包络外推到 ox3q1h/QITNPEA 代表盒，每盒超过 4 张面即判不经济。
  两者都是候选，候选闸见 `priority-queue.md` §2.4；其中 QITNPEA 单债探针已于
  19:22 获批发车，其余未发车。
- **陈述勘误（派发前核对）**：`bank_QITNPEA1tmpl 1 2` 的主支分母为
  `1 + bankGenMid 1 + bankGenMid 2 = 2`，即 **γ4/2 > 0.0057**，不是调研报告误写的
  γ4/3（`lean/Kepler/Text/PackingAuto21/Part01.lean:577-598`，C1a 拆分后位置）。旧 +3.585e−2 余量暂停引用，
  探针必须从 Lean 陈述重算；不得靠错误分母选择“肥债”。
- **析取组合的正确数学口径**：常数 `aᵢ≥0` 使 `Σaᵢfᵢ<0` 确实推出某支 `<0`，
  Hales 原文也明确建议；但常数权重可行性应对 `0 ∉ conv{f(y):y∈B}` 做 LP/对偶检验，
  **不是**“各零集必须正距离分离”。常数权重失败也不否定分片或变权重。TXQTPVC
  可作低成本探针，RQWUDDU 不应与首个代数化探针捆绑。
- **IneqAgent 参考必须降调**：[论文](https://arxiv.org/html/2610.20681v1)确有
  Bernstein 精确恢复与 Lean 翻译；但公开 [`IneqTSKAJXY_TADIAMB.lean`](https://raw.githubusercontent.com/gaolei-he/IneqAgent/main/LitIneq/IneqTSKAJXY_TADIAMB.lean)
  走显式 `node + positivity + ring`，不是本仓卡住的 `MvPolynomial/Finsupp + decide`；
  [`Ineq7067938795.lean`](https://raw.githubusercontent.com/gaolei-he/IneqAgent/main/LitIneq/Ineq7067938795.lean)
  仍含 sorry。论文附录还记录某些大型有限等式使用 `native_decide`。因此它只提示
  另一种证明项形状，并未直接解决本仓表示/信任约束；其大表达式生成风格也不符合
  当前“少 auto-gen”的目标。编排者只读源码，未编译其项目。
- **不升级为主路线**：SOS/SDP、CAD/QE、dReal、Schläfli、新通用引擎均没有在当前
  Lean 接口上显示出比上述小探针更好的投入产出；Hessian 分类只作负过滤器。
  完整报告在 agent-9 的只读输出；本节的候选与修正以编排者复核为准。

## 1.17 FHB g3pos 曲线核心与端点暂缓（`fhb-g3pos-w1`，2026-11-18）

- **暂缓（2 h 超时，可重启）；UNRESOLVED 仅表示未闭合**：agent-7 两小时超时，
  端点后台编译被终止；快照无 DELIVERY/patch。本次执行暂停以防止重复/无头运行，
  **不是判定算法或数学路线不可行**。以后可从 WIP fresh 评估端点验收/压缩，再试
  尾部凹性；重启由资源与性价比决定。g3pos、FHBa 均未闭合，主仓未落库。
- **曲线代数核心已独立验收**：105 行 `FhbG3posCurve.lean` 给出
  `g3c_curve_x2`（y2*² 对 `(y1²,√fhbD4)` 仿射）、`g3c_dihXf_eq/g3c_dihY_eq`
  和 arctan 界搬运。编排者经岛协议编译 RC=0（3.42 s / 5.72 GB）、独立导入探针
  RC=0（3.23 s / 5.55 GB），四个真实声明公理面均标准三。文件头提到的
  `g3c_curve_gamma4_ge` 不存在，不能按注释计资产。
- **端点证明未验收**：约 801 行 `FhbG3posEndpoint.lean` 是生成件；数值区间
  `[0.00736218,0.00736247]` 与生成器不等于 Lean 证明，超时前没有 RC=0 结果。
  不为部分端点再自动投入长编译或大规模生成。
- **数值路线诊断**：车道称 V/S/D 极值不对齐使精确值域装配仍留下约 0.01–0.013
  松弛，故端点尾段需凹性 + 端点；这些数值仅作导航，未上升为形式证据。内部区域、
  尾部凹性、G2/N3D 及 m3/m4/m5 均未闭。定案与日志见快照 `ORCHESTRATOR_NOTE.md`、
  `ORCHESTRATOR_CHECK/`。
- **相关止损**：旧 Bernstein agent-3 在止损后出现 headless 编译活动；leaf36F
  仍 RC=1（recursion depth、mod_cast、whnf heartbeat），随后擅自启动的 leaf36G 也已按
  核实 PID 终止，没有合格叶。WIP 已备份并再次写明禁止**无头**续跑；不派接管、不在
  当前上下文重开 BernsteinKit。以后若有新表示或性价比证据，可由用户明批 fresh
  重启；无头 wire 尚未确认停止，下轮必须复查。

## 1.18 单债局部代数化探针（`nli-algebraize-fat1-scout-w1`，2026-11-18）

- **条件 GO（数值），未真实 −1**：目标 `nliRestQITNPEA1_1_2`，零 Lean、零 patch。
  编排者复跑确认主支为 **γ4/2>0.0057**，估计余量 `m≈0.03496919`，极小在
  `(2.52,2,2hminus,2hplus,2,2)`；推荐 6 slab + 2 超越区，两半
  `ρ≈0.12456/0.13908`。所有数字和覆盖仍是网格估计，不是证明。
- **数学结构**：归并成 6 组后，18 个 atn2 系数均负，故下界需要 atan 上界；
  Δ 为共同平方根核，正侧 T5、负侧端点锚 Hermite 二次与分段 √ 界在数值上显著优于
  整盒线性界。最终有理式不要通分（单项 T5 分子已达 7,260 项），应走现有 enclosure。
- **编排者修复闸 1（跨零方向）**：G4 左区有 24/15625 点 `t̂<0`，脚本仍用 T5；
  局部反向最大约 `1.98e−14`，合成界未失真，但正式引理必须符号感知。负侧 T7
  实为上界（交付候选表的方向表述有误），可用于该窄片。
- **编排者修复闸 2（实际 t̂ 锚区间）**：原 Hermite 只在真实 t 区间验证，少数 t̂
  出界导致局部上界失败（最差 `−7.93e−7`）。按 t̂ 重锚后 7/8 组恢复，
  **bB+ G3 仍失败（−5.15e−5）**，须加切或换更高阶界；直接换 T7 的左端误差约
  0.0111，不能当免费修复。故原 DELIVERY §7 清单不得直接量产，w2 未批。
- 独立审计与复跑日志在快照 `ORCHESTRATOR_CHECK/`。后续若获批，先交修复后的误差账，
  再做 Lean 引理；不重启 BernsteinKit、不动 certtm hold 项。

## 1.19 cell3 wt2A 核分层证书暂缓（`cell3-wt2a-core-w1`，2026-11-18）

- **暂缓（2 h 超时，可重启），未真实 −1**：turn cancelled，无 cell3 编译进程；
  快照原只有 START，编排者已从 /tmp 抢救 island 源、数值脚本与日志到 `WIP/`。
  无 DELIVERY/patch，主仓未落库；本次 timeout 不判路线不可行。
- **数值路线仍有信息**：Δ<0 cell 可对核义务 vacuous；y6 全高矩形损失过大，必须分层。
  但最终为 62 cell（9 vacuous、53 实 cell），远超原 12-cell 目标，说明低成本估计未成立。
  **ERRATA 2026-11-23（续1434，S5/S6 两车道独立实测）**：HEAD 实存 **61 编号 cell**——设计 62 中
  `cell30` 全仓零引用从未发射；另六模块行数落库时纯新增 10,027（commit 口径，无错），当前文件总量
  ~11.3k（后续深化 lane 增行），两口径并存引用时注意区分。
- **机器层未通过**：886 行 `NliBanks20.lean` 的日志 RC=1，仍有 rewrite/defeq/导数/
  单调性/lfun 错误；master、三维核、bank 消费与 Assembly patch 均未完成。不得把
  62-cell 数值下界或生成数据写成 Lean 证书。
- **Probe20 已独立验收**：编排者从快照源复跑 RC=0（3.30 s / 5.56 GB），
  `matan_le_one`、`sol_euler4_eq`、`dih4_eq` 均标准三；这只证明三个小引理，
  不改变机器层与核未闭合的状态。
- **可重启入口**：fresh 从 WIP 先修机器层与一个代表 cell，若不能显著减少 cell/
  每 cell 行数则继续暂缓，不做大规模 auto-gen。详见快照 `ORCHESTRATOR_NOTE.md`。

## 1.20 FHB g3pos-w2 右端点真证（`fhb-g3pos-w2`，2026-11-18）

- **Phase 1 阶段完成；整体暂缓（可重启），未真实 −1**。agent-12 超时发生在最终
  DELIVERY 前，快照无 DELIVERY，但 patch/Evidence/日志齐全；主仓未应用 patch。
- **旧 WIP 不是单纯慢**：r0 暴露常数截断、根值手抄、假精确等式、非法命名实参、
  D 因子错位等系统问题。v2 修复后，端点编译通过；这再次说明 timeout 本身既不能
  判死，也不能替代独立验收。
- **端点已独立验收**：编排者隔离应用 patch 并逐字节比对曲线与端点源，独立重编
  RC=0（263.35 s / 6.90 GB）；消费探针 RC=0（3.37 s / 5.55 GB），
  `g3c_endpoint_gamma4` 与 consumption 均标准三。即
  `7e-3 ≤ gamma4fgcy (2*hplus) (fhbY2Star (2*hplus)) 2 2 2 2 lmfun` 为真证。
- **端点不等于曲线**：Phase 2 只有数值评估，F' 在 `[2.63,2.6508]` 估计 ≤−0.2488，
  可用“单调尾部 + 已证右端点”，不需凹性桥或左端点；其导数闭式、盒界与生成成本均未
  形式化。内部区域、G2/N3D、m3/m4/m5 未闭，故 FHBa 未减债。
- **可重启入口**：从已验收端点 fresh，先证一阶导数闭式与一个尾部小盒界，再决定是否
  展开；不自动发车、不做大规模生成。独立日志与定案在快照 `ORCHESTRATOR_NOTE.md`、
  `ORCHESTRATOR_CHECK/`。

## 1.21 TXQTPVC 常数权重消析取否证（`disjunction-lp-scout-w1`，2026-11-19）

- **具体路线 NO-GO，不是命题为假**：任意常数 `aᵢ≥0` 都有盒内证人点使
  `Σaᵢfᵢ>0`，故不能用一张非负线性组合证明六支析取。
- **三点 Farkas 证人独立复核**：编排者按 dual.log 坐标以 60 dps 重算，
  `E_μ[f]` 最小分量 **+0.001271705**；μ 非负，三点在现行 `nb17` 与较宽 hminus
  档内均满足 Lean 盒。对偶逻辑与 `0∉conv{f}` 一致。
- **重放打包问题**：`subset.npy` 长度 156、`mu.npy` 长度 138，不是同一求解状态，
  原 verify_points.py 的输出不可采用；上述结论改为直接按 dual.log 实际坐标复算。
  审计在快照 `ORCHESTRATOR_CHECK/AUDIT.md`。
- h0cut 单分片也数值失败；更细分片/变权重不优先。析取本身为真仍只是 ESTIMATE，
  SORRIED 51 不变，零 Lean、零 patch。

## 1.22 fat1 代数化修复账与 enclosure 暂缓（`nli-algebraize-fat1-w2`，2026-11-19）

- **暂缓（可重启），未真实 −1**：两条 Taylor 引理独立编译 RC=0（4.17 s / 5.53 GB）
  且标准三；r2 复核确认 18 项归并 6 个精确三元组，直接 dih 系数与常数项与 Lean
  展开一致，scout 多加 C_SOL 属保守高估。
- **ERRATA（w2 对 s_hi 的归因）**：scout m12 与编排者 audit 都是 `D<=Dmid`，没有
  `D<=m1` 转录错。G3 在精确锚下失败，外扩到 1e-6 有理锚后 minA=+1.4021e−15，
  所以真正差异是**有理锚**。该值仅为数值临界，不能当 Lean 证书；94 条断言为车道
  日志，未由编排者全量重跑。
- **朴素 enclosure 具体路线不可行**：r5 的 6001 叶后 bB- 仍 −0.56024、bB+ 仍
  −0.50489。它不是 bank 为假的证据；一阶 Taylor 叶 10³–10⁴ 只是估计，未实现。
- bank、t-enclosure、atan(B_g)、G 正性、slab/Δ、覆盖与 Assembly 接线均未闭合，
  SORRIED 51 / AXIOM 585 不变。后续先形式化有理锚与 t̂ enclosure，再考虑小叶 pilot；
  不自动发车、不做 10⁵ 叶农场。审计在快照 `ORCHESTRATOR_CHECK/AUDIT.md`。

## 1.23 联合包络外推与 QITNPEA1 分母勘误（`joint-envelope-extension-scout-w1`，2026-11-19）

- **零 Lean 侦察已收线，无顶层减债**。交付完整，编排者复跑并盒扫描与精确服务算术；
  所有全局极值仍为 ESTIMATE，argmin 附近的局部区间不是全盒证书。
- **#147 否证降调**：原报告只排除了把 dihY 值域与仿射项最小值分别代入的仿射平面
  服务算法，并未否定利用相关性的任意联合平面，更未否定原不等式。独立复算该服务
  公式的两段斜率与峰值一致，但 c0 处原目标上界仍为正，不能当作反例。
- **QITNPEA1 原 R2 判词有分母错误**：模板 `PackingAuto21:681-689` 的分母为
  `1+bankGenMid i3+bankGenMid i4`，故 **1_1 的 w=3**，不是 w=2；γ4≥23/2000 对它的
  精确服务余量为 −0.0056，原“一面闭 1_0/1_1/2_0”不成立。
- **旧数值候选已勘误（pq 续1411）**：新kink `(2.52,2,2.52,2,2,2)` 的
  γ4≈0.013972670448688753，旧0.016989不得再称全局最小。共享面仍有正局部余量；
  若将来真证，可服务当前在案 **1_0、1_2(fat1)、2_0** 三条，不覆盖1_1，2_1/2_2已证。
  但 `qitnpea1-shared-floor-w1` 没有精确全盒证书与完整覆盖，已收线UNRESOLVED，
  不记−3、不预支减债，详见§1.27。
- ox3q1h 的 125 record-group、B0 三面不可外推与 R3 单走等车道数据保留在快照，
  本次未全量重跑，不升级为形式结论。独立审计见快照 `ORCHESTRATOR_CHECK/AUDIT.md`。

## 1.24 TerminalV11 家族压缩的组织性资产与口径勘误（`terminal11-family-compression-w1`，2026-11-19）

- **零 Lean 第一阶段收线，无顶层减债**。编排者从存档输入重跑 parse/assign/cluster，
  parsed109、FAMILIES 与 cluster 输出逐字节一致；109 条唯一 ID、85/21/3 路由计数成立。
- **覆盖算术勘误**：FAMILIES 实际有 10 个 FARM 标签（合并 K1 两形也有 9 个概念组），
  不是 8 族。K1/K2/K3/K4/K5 五个参数化 schema 覆盖 **80 支**；K6 两支与 K7/K10/K11
  各一支，共 **5 支仍须独立处理**，不能写成 85 支完整压成 5 个目标。
- **置换检查范围勘误**：cluster 只对 74 条带 tree 的显式 def 检查置换；35 条 hex
  全部没有 tree，直接返回 None。因此“109 条置换等价对=0”只能降为“74 条显式 def
  在该算法下未发现等价对”。hex 的 π 对称和注册顺序须另证，数值验证不等于 Lean 转运。
- **R1 的 ly 文档公式勘误**：正确为 `1−(y−2)/0.52=(2.52−y)/0.52`，不是
  `(4.52−y)/2.52`（`SphereKit.lean:156`）。evalfun 实现与 Lean 一致，故这是文档错误；
  完整 probe 网格未由编排者重跑，所有极值/覆盖率仍为 ESTIMATE。
- 可保留的是 AST、结构分族、共享原子、槽区间表和人工审查伪代码。模板中的
  `<CertT1/S1/E1>`、taum/dihY 超越核、sqrt/delta 耦合与退化带都未解决；发射侧
  70%/150–250 mh 是不预支的估计。审计见快照 `ORCHESTRATOR_CHECK/AUDIT.md`；
  不自动进入第二阶段或 85 支发射。

## 1.25 fat1 交错 Taylor 精确界（`fat1-g3-exact-w1`，2026-11-19）

- **局部 Lean pilot 独立验收通过，未落库、未减顶层债**。205 行候选文件
  `NliQitnpea12ArctanSeries.lean` 证明
  `∀ m, ∀ t≤0, arctan t ≤ Σ_{i=0}^{2m+1} (-1)^i t^(2i+1)/(2i+1)`，
  方法为几何级数 + FTC；m=9 给出 G3 的 39 次显式上界。隔离 apply 与快照源逐字节一致，
  主仓 `git apply --check` PASS，未应用。
- 编排者重编 RC=0（4.46 s / 最大 RSS 约 5.55 GB），原文件零 error/warning，三条
  `#print axioms` 均恰标准三。另补 m=1 七次展开与负系数反向放缩两个真实消费例，
  均编译通过且标准三。通用上界对全部 t≤0 成立，**arctan 这一层不需要 Hermite 锚**。
- **G3 数值勘误复现**：g3_compare 确因约 −7.8e−62 的舍入伪影误选 b 变体，产生
  −5.15e−5；a 变体在扫描中触零。rounded 的 +1.4e−15 同样不是可消费余量。
  Hermite 仅记“本车道弃用”，不把切点触零夸大为所有 Hermite/SOS 路线普遍 NO-GO。
- n=4 网格两半区 min G≈0.0798、min γ4−G>0 均独立复现，仍属 ESTIMATE；
  G 正性、t̂ 方向链、slab/Δ、覆盖和 Assembly 未闭合。m=3/5/7/9 筛选未给 G2(bB+)
  合格项，故不得向后续传播“全部负组统一 m=9”的口径，其它组须逐组选阶。
- 审计见快照 `ORCHESTRATOR_CHECK/AUDIT.md`。`fat1-g-positivity-w1` 已于
  2026-11-19 获批发车，只做代表小区；`qitnpea1-shared-floor-w1` 仍待用户裁决，
  两条路线不得重复建设相同 glue。SORRIED 51 / AXIOM 585 不变。

## 1.26 fat1 G 正性小区 WIP 暂缓（`fat1-g-positivity-w1`，2026-11-19）

- **2 h 超时，暂缓（可重启），不是判死；不自动 resume**。DELIVERY/Evidence 均为
  “编译结果后补”的草案，没有可接受的 fat1_main、公理面或 patch。
- 最新 farm 源 **2,975 行**，已抢救到快照 `ORCHESTRATOR_CHECK/`；快照 patch 为
  **2,955 行**旧版。原样独立编译 RC=1（18.55 s / 约 8.14 GB），末尾
  `unterminated comment`。隔离闭合 14 处章节注释后仍 RC=1，日志含 82 个 `error:`，
  涉及解析、sqrt 改写、盒成员与代数归约；故不是“只差注释”，按止损停止接管。
- **可复用的是数学设计而非生成整件**：临界角附近 bB− 小区、Δ 中心展开以降低
  IExpr 依赖、18→6 分组、逐组 S7/S11/T5 与 kernel checkPos。Fraction 包络与网格
  min 值仍只是车道导航，不是全盒 Lean 证书。205 行通用交错 Taylor 引理已另件落库
  `248fde92`，不与本 WIP 的失败混合。
- 后续若获用户另批，fresh 从快照 WIP，先修发射器并逐段验证，再把主证明压成可人工
  审查的小文件；不直接重生成约 3,000 行整件，也不把旧 patch_with_series（含已落库
  依赖）应用主仓。审计见快照 `ORCHESTRATOR_CHECK/AUDIT.md`；SORRIED 51 / AXIOM 585 不变。

## 1.27 fat1 真实树与三终端诊断（`fat1-terminal-export-w1`，2026-11-22）

- **唯一 #2028 树已独立复核**：1,478事件、248 Taylor pass +247 ordinary glue、max_depth10，248/248精确ifloat界一致。编排者只离线重跑验证器，四份树数据逐字节一致；没有重跑HOL或新增形式证明。
- **三例表示一致，但现成checker未接受**：`LLLRRLLLR`/`RRRRRRR`/`RRLRRRL`的RPN与Lean直接定义在9个点集上的值/梯度/Hessian一致，且落在HOL enclosure内；unchanged Rule P、base C、朴素IA均为0/3。编排者重跑确认，除6个CPU时间外诊断JSON所有字段精确一致。这排除了当前证据下的“RPN错式”归因，但点采样不是全盒二阶证明。
- **边界**：只否定这三例的现成checker兼容性，不是原命题反例，也不外推其余245叶。需要新的证明路线或额外二阶证力；零Lean/patch/减债。最终审计在快照`ORCHESTRATOR_CHECK/FINAL_AUDIT.md`（pq §8 续1406）。
- **共享短证书仍未闭（pq §8 续1411）**：当前Lean确认fat1 w=2，共享面服务余量1/20000；1_1 w=3不能共享。新kink `(2.52,2,2.52,2,2,2)` γ4≈0.01397267，旧0.016989全局最小叙述作废，严格局部区间仍正面。编排者REPLAY全过，但朴素/闭式Taylor均有pending，且替代包络拒绝HOL真实终端；没有精确全盒证书与完整覆盖，故为当前表示/实现UNRESOLVED，不是原命题反例。

## 2. 已闭件 1：`nliRestQITNPEA4003532128a`

- 债点：`Assembly.lean:1394`；bank `PackingAuto21:460`；盒
  `[2hmin,2hplus]×[2,√8]×[√2,√2]³×[2,√8]`，结论 `δ4>25 ∨ δ>0.14 ∨ δ<0`。
- 关键化简：两侧 `√2` 夹 ⇒ `y3=y4=y5=√2` ⇒ `x3=x4=x5=2`（`x_i=y_i²`），
  于是
  - `delta4Y = x1·(x2+x6−x1)`，
  - `deltaY = (x2x6)(8−x1) − 2(x1−(x2+x6))²`。
- 残区 `δ4≤25`：用 `u=8−x1`、`t=x2+x6−x1`，得
  `δ ≥ g(u,t)=16u−4u²+4tu−2t²`；`g` 对 t 凹 ⇒ 只查顶点 `t=u`；
  弦线 `t ≤ 3.558+0.587(u−0.97325936)` 盖住凸曲线 `25/(8−u)`。
- 结果：`δ>0.14` 余量 **0.1759**，数值真 min **0.31759**；
  `NliQitnpea.lean` **142 行**，标准三，零证书。
- 先例意义：这是“先降维/代数化，再决定是否需要证书”的样板。

## 3. 已闭件 2：`nliPackIneqDefA`（WIRE）

- `PackIneqDefA = UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank`；
  六个组件全部在库真证。
- Assembly +14/−2（1 import + 1 body），陈述逐字未动；标准三。
- 先例意义：接到债点前先查“是不是只差接线”，不要直接发证书车道。

## 4. TSKAJXY-XLLIPLS：`nliTskXLLIPLS`（FARM-CERT，已降级为本地窗口）

- bank：`PackingAuto21:308`；盒 `[2hplus,√8]×[2,2.01]²×[2hplus,2.8]×[2,2.01]²`，
  结论 `0 < gamma4fgcy y lmfun`。
- **叶**：证书树把 6 维盒切成 6,512 个 6 维子盒；每叶 = `kBox_i` + `TMParams` +
  一条 `checkPosTMHullC/P ... = true := by decide +kernel` 定理。叶定理经
  soundness 变成该子盒上的 `0 < expr`；6,512 叶 + 覆盖树 = 整个 bank。
- 进度（复刻扫描/内核实测，详见 pq 续1149/1150/1159/1164/1166）：
  - 原 `.arctanK` AST：0/6,512 PASS；`.atan1K` 后 **5,012/6,512**；
  - 族 A 100 叶：最宽维二分一次 100/100 PASS；
  - 族 B 1,400 叶：`iteHullTM2` guard 跳变；**分支一致性是精确恒等**
    （6 个全局 ite 节点，HOL `atn2` 分支树；`max|t−e|=1.56e−61`，零集上 `t=e=π/4`）。
  - **Rule P**（点锚定，无条件 sound）1,400/1,400 PASS，min 余量 +0.00306；
    实现 `058b2c12`，优化 `229f731f`（点求值 11–20×，单叶 26.7–27.1 s /
    10.2–10.3 GB）。1,400 回放 ≈ **15 CPU·h**（单 lean ~10.3 h）。
- **口径校正（2026-11-15 复核）**：上面的 5,012/6,512 是 **Python 复刻扫描**，
  不是内核验收；仓库里只有 pilot 叶 `Atan1Leaf0/657` 的 olean。**全盒内核收线 =
  1,400（族 B，在飞）+ 5,112 叶（5,012 旧叶 + 族 A 100 叶）**：
  Rule P ≈ **37.6 CPU·h**（27 s/叶），旧 Rule C ≈ **464 CPU·h**（333 s/叶），
  Rule P 是唯一本地可行路线。装配前必须补完这 5,112 叶的内核模块（~1.3–1.5 GB olean）。
- **2026-11-16 01:46 全盒预扫收线**（`rulep-fullbox-prescan-w1`，4 worker，无 lean）：
  非族 B **5,112 叶** = 5,010 旧叶 + 100 族 A + 2 pilot；**5,012 PASS / 100 FAIL**
  （98.04%）；FAIL **恰好 = 族 A 100/100**（`oracle-reject`，非族 A 零 FAIL）。
  PASS lb min **+3.858e−6**（叶 2078）、P50 +3.62e−3；**516 叶 <1e−3、3 叶 <1e−5**。
  族 A 的 lb 与旧 C-rule 最大差 5e−14 ⇒ **Rule P 不收紧族 A，必须按 CALIB2 切叶**
  （100 → 200 子叶）。总 18.88 CPU·h；`kernel_worklist_pass.idx` 5,012 叶，
  27–31 s/叶 ≈ **37.6–43.2 h 单 lean**。
- **2026-11-16 02:20 族 A 切叶收线**（`famsplit-w1`，2 worker，无 lean）：100 父叶
  沿最宽实测宽度维 dyadic 二分 → **200 子盒，Rule P 200/200 PASS**（lb min
  **+3.526e−3**、P50 +5.060e−3、max +9.460e−3）；100/100 父叶翻正；
  **0 Rule C fallback**；0.728 CPU·h / 22 min；200 个未编译模块在快照 `modules/`。
  ⇒ 全盒内核波 = **5,012 + 200 = 5,212 叶**，单 lean **≈39–45 h**。
- **2026-11-16 05:36 族 B 1,400 叶收线**（`rulep-replay-w2`）：预扫 + 内核
  **1,400/1,400 PASS、0 FAIL**；`_check` 全 `[propext, Quot.sound]`、`_pos` 全标准三；
  `sorryAx/error/warning` 0；总 **15.78 CPU·h**（预扫 4.81 + 内核 10.97）；内核
  P50/P95 **28/30 s**、max RSS **9.620 GiB**；pool 374 MB（1,400 olean 258 KB/叶，
  已备份 `rulep-replay-w1/pool_olean/` 341 MB）。1,400 olean 经 MANIFEST 0 不符 +
  3 叶端到端消费探针复核。
- **2026-11-16 05:36 全盒内核波发车**：`rulep-fullbox-kernel-w1`——**5,212 叶**
  （5,012 旧 + 200 族 A）+ 1,400 B = 6,612 叶池；15 叶/块 + checkpoint + 每批
  axiom probe；单 lean **39–45 h**；preflight 3 叶后量产。
- **2026-11-16 10:19 装配材料就绪**（`tskasm-prep-w1`，纯 Python）：6,612 叶
  三重核对全过；族 A 100→200 替换后树 **6,612 叶/13,223 节点**逐节点精确 tile；
  **方案 X = 202 模块/23,832 行**（泛型 `PosTree` 134 行 + 199 shard + 骨架/收尾），
  decide 位点仅 397，可编译源已生成；`VALIDATE_OK` 174,135 项 0 失败；
  装配净预算 **5–8 h**（kernel 波收线后）；唯二 TODO = `tsk_atan1_eval` 桥与
  `tsk_box_eq := rfl` 复核。
- **2026-11-16 19:25 装配预检收线**（`asm-precheck-w1`，零 lean）：双 TODO 纸面判定
  **均 `rfl`**（HIGH 置信；AST 逐字节对拍，最终裁决 = P0 分钟级探针）；**抓到阻断级
  缺陷 A**——6,612 条 `.leaf` 首实参被生成器写成模块名（validate.py 漏检），另
  203 个 cap-24 stale shard 与 Close 缺 set_option——**三缺陷已由编排者按车道命令
  当场修复**（`tskasm-prep-w1/FIXES-APPLIED.md`）；落地 runbook 净装配
  **≈3–5.5 h 串行**（shard 波 1.7–3.3 h 为大头），落地起点 = P0 探针。
- **命名空间注意**：叶定理在模块根命名空间（`namespace Kepler.Interval.Cases`
  已闭合）⇒ 消费/探针写 `tskaJXY_xllipls_p_leaf<idx>_check/_pos`；辅助 def
  `kParams*/kBox*` 才在 `Kepler.Interval.Cases` 下。
- **不要**再做 guard 超平面切分：分支恒等让切分零收益（`guardcons-w1` 判定）。
- **不要**把“130 GB olean”当真：TSKAJXY 叶 olean 实测 ~0.2 MB/叶 ⇒ 全盒 ~1.3–1.5 GB；
  130 GB 是混入 LP 叶 16–21 MB/叶 的误估。

## 5. ZTGIJCF4：10 条剩余（MATH-FARM → 主支套件）

- 16 个实例；**6 个已证**（`NliBanks4/5`）恰好是 `H=rhoX−8deltaX` **正角点**那 6 个
  （+16.9…+226.1）。
- 剩余 10 个的角点全负（−51.31…−187.77）；`H` 在箱上逐变量单调 ⇒
  **`rad2>2` 第二析取支在整个箱上为假**，唯一活路是第一析取支 `gamma4fgcy` 主支。
- 已落库归约资产（`1b401275`，567 行，36/36 标准三）：
  - `NliBanksZTGIJCF4Route`：`ztg_of_main`（主支>0 ⇒ bank）、10 条 `_rad2_refuted`、
    10 条 `_main_forced`；
  - `NliBanksZTGIJCF4Bounds`：`γ4≥G ∧ dihY≥D ⇒ bank` + 4 条条件归约。
- 关键正面发现：10/10 主支最小点都落在 **kink 增广角点集**（96–216 点/条，
  与 `NliBanks9` 的有限候选归约吻合）。逐条数值余量：3 条 +0.03698
  （可解耦 `γ4≥0.06`+`dihY≥1.1`）、1 条 +0.02434、1 条 +0.00754、3 条 +0.00359、
  1 条 +0.02677、`0_0_0_0` **+0.00078**（最紧）。
- 下一步：**`ztgmain-w1`**（2026-11-15 19:12 已发车；19:49 Phase 0 收线）——
  **dihY 半边找到便宜路线**：`dihY ≥ π/4 ⟺ Δ4 ≤ √(4x1Δ)`，对有理 `s` 化为
  `s²Δ4² ≤ 4x1Δ`；`F'=4x1lo·Δ−s²Δ4²` 逐变量凹 ⇒ 64 角 + 6 条凹性步。
  `s=11/5` 时 `D_lb=1.143674897`（min F' +619.99）；`s=6/5` 时
  `D_lb=0.849988714`（+684.85）。4 条解耦设计点 `G=0.0403/0.0703`，
  余量 +2.5e−2/+1.6e−2，侧条件 +8.4e−3/+5.3e−3。
- **但 γ4 半边是阻塞**：逐分量包络丢 0.22–0.77、单调/折面路线数值为假；
  唯一活路是逐片凹性（9/10 成立，`0_1_0_0` 例外）+ 216 角点表，
  需宽盒 2 阶导包络 + ~600 角度区间引理/条 ⇒ 4 条约 10 万行生成码、5–7 天；
  6 条 joint 同阻塞（`main` 凹性余量仅 0.0146，`0_1_0_0` 破）。
  ⇒ 4 条解耦本窗口未关；先落 Kit A（dihY，~600 行，w2 收线后编译），
  γ4 Kit B 另立车道/另裁决。
- **2026-11-16 21:15 Kit A 落库**（`ztgmain-w1`，`f47d472f`，cone-neutral）：
  `ZTGDihKit` 8 声明全标准三（编排者岛协议+亲跑 axioms 复验）——
  `ztg_atn2_ge`（**角度下界化归多项式不等式**：`s·|y|≤x ⇒ atn2 x y ≥ arctan s − π/2`）
  + 有理 arctan 下界（`arctan(8/5) ≥ 1.008`/`arctan(6/5) ≥ 0.875`）+ 逐线证书多项式
  `ztgG`（irreducible）。四箱端点未闭：`ztgG_box5` 两条实现路线 `isDefEq` 爆
  40M heartbeats（数学 32/32 线已验证 +1218/+684；候选解法三条含逐叶 `have` 链
  ~1k 行）。Phase-0：六条 joint 债 dihY 直接形式不成立（需联合 trade-off ✓）。
  下一车道清单见 `ztgmain-w1/DELIVERY.md` §4。
- **2026-11-17 08:15 四箱收口落库**（`ztgmain-w2`，`decbc61c`，cone-neutral）：
  `NliBanksZTGIJCF4Dih`（新模块 6,191 行/143 声明全标准三）——**`ztgG_box5` (c) 路线
  一轮成型**（32 角点假设显式命名 + 31 步 Jensen 链 term-mode + 逐坐标二次符号化/
  linarith，零 defeq 爆炸）；**`ztg_dihY_1_1_0_0/0_1_1_0/0_1_0_1 : 1.008 ≤ dihY`、
  `ztg_dihY_0_0_1_1 : 0.875 ≤ dihY`**（编排者亲跑 axioms 复验）。勘误：w1 字面角点
  不可证 → 改 `NliBanks7.hminus_ge_123175` + `mi_hminus_lt_h0`（零新 import）；
  gen_dih.py 三 latent bug 修复。数学新发现：`deltaX` 在每个坐标 x2..x6 都是二次。
  ⛔ γ4 侧仍等角点表路线裁决（Gate-0 NO-GO 后）；四箱+Kit A = ZTGIJCF4 任何 γ4
  路线的共同前置，已备。
- **2026-11-17 13:30 γ4 侧角点表侦察判 GO**（`ztg-g4corner-scout-w1`，零 lean 33 min）：
  **真实成本 ~1.2–2.4 万行（中位 ~1.8 万）/4–7 车道日，比"10 万行"外推低 4–8×**。
  成本杠杆 = **候选集塌缩 216→8 角点/债**（36 cells：34 逐片单调-up、36 全逐片凹，
  双基点族 216+64 独立复核 ⇒ 候选塌缩 {lo, kink}，每债 8 个纯有理角点，8 点 min γ4
  与 216 点逐位一致）；恒等式覆盖率 0/1752（Gamma4Sharp 不命中本盒族，非杠杆）。
  扩盒消灭 hminus（有理端点 2.4635/2.46352，依据 `nb17_two_hminus_bounds`）。
  成本主体 = 16 逐片单调 + 2 逐片凹性符号判定证书（8–15k 行；`Gamma4Deriv1-8` 闭式
  已落库 `c05928f5c`，sign GAP 明示）；风险 R1 = 宽盒包络精度（fallback 全凹性证书
  数值 36/36 为真）。四债角点余量 +2.52e−2~+3.43e−2；**施工车道待用户批
  （4–7 车道日，dihY 半边已全落库，补齐即最多 −4）**。
  路线的共同前置，已备。
- **ERRATA（`ztgijcf4-w1/TABLE.md`）**：`1_0_0_0`/`0_0_1_0`/`0_0_0_1` 的
  `min γ4` 实为 **0.0139727**（非 0.02257），解耦界改 **−0.01085**；
  `min γ4` 与 `min main` 的 argmin 不同；kink 角点须按槽型过滤
  （critical 槽不含 y=2），去重后 216/144/96；`0_0_0_0` 的 γ4 角点 min
  **−0.0055589** 与 `Gamma4ValCorner0` 吻合。**不要**再按“折面最小”设计
  （`g4w_gamma4_fold_min_y1` 前提在本箱为假）。
- **`g4hol-w1` 补充（2026-11-16）**：HOL 合并层已 100% 移植；剩余 10 条的真正
  杠杆是**引擎**（二阶 Taylor + 局部单调剪枝 + 凸性 + 自适应），HOL 实测
  ZTGIJCF4 16 条仅 76 CPU·h/556 叶。建议立 `g4port-w1` 引擎车道，pilot
  `0_0_0_0` + `0_1_0_0` + ox3q1h `#147`，判停线 ≤3 CPU·h/≤5k 行每件。
- **`g4port-w1` 引擎原型 GO（条件式，2026-11-16 09:39）**：pilot `0_0_0_0`
  **81 叶** / `0_1_0_0` **60 叶**（s=10），估计内核 **1.35/1.00 CPU·h**、
  行数 **4.15k/3.10k**；s=3 时 30/22 叶。**Gate = Lean `Jet3` 三阶导界
  等效 safety ≲10**（s=30 ⇒ 380/288 叶，<10× NO-GO 线内但超 2× GO 线）。
  Gate-0（1 天）过关 ⇒ `CertTM2.lean`(~2k 行)+`BBTree2` ⇒ 落地
  #147(47)→p1(81)→p2(60)。Kit A（dihY 半边）仍是便宜且可复用的件；
  若 CertTM2 成立，10 条 ZTGIJCF4 主支可直接引擎闭合（HOL 折算 ≈4–8 CPU·h）。
- **2026-11-28 trio C1/D1/D2 落库 `fb114ed1`（`ztg-joint6-trio-w2`，PARTIAL）**：
  三个新模块在 `lean/Kepler/Nli/Kernels/Ztg/Trio/`（namespace 仍 `Kepler.Text`，
  3/3 RC=0 / 0 error / 0 warning，48/48 `#print axioms` 恰标准三）：
  - `ZTGTrioSecond`（457 行，C1）：`w=2` 切片
    `ztgDTrioFirst_yi = (g4dDVolY_i − g4dDVol4f_i L)/2 − b5·g4dDDihY_i`、
    `ztgDTrioSecond_yi = (ztgVolY2_yi − ztgDVol4f2_i L)/2 − b5·ztgDihY2_yi`
    （= 工单 `main''`）+ 6 `HasDerivAt` + 6 `HasDerivAt2` + 6 切片连续。
    **省件**：`Gamma4ConcavePieces.g4cp_hasDerivAt2_y*` / `g4cp_upsX_sq_pos` 的
    `2 ≤ yᵢ ≤ 2.8285` 括号已覆盖 `y3 ≤ √8`，不需要 trio-wide 重写（工单估 ~26 条）。
  - `ZTGTrioBank`（347 行，D1+D2）：36 角 `ztgcTrio_c0..c35` 全接线，
    `ztg_main_1000_pos_of_slice`（8 条 per-slice 假设）、`0010/0001` 两条置换转移、
    `nliRestZTGIJCF4_1_0_0_0_of_slice`。
  - `ZTGTrioConcave`（702 行）：把剩余缺口冻结为 8 字段 Prop `ZtgTrioSigns`
    （6× `f''≤0` + 2× `f'≥0`），并给三条债级
    `nliRestZTGIJCF4_{1_0_0_0,0_0_1_0,0_0_0_1}_of_signs`（全标准三）。
  **三债未闭**（Assembly 仍含 `sorryAx`，与基线逐字同；D3 未动，删除面 0）。
  C2/C3 实测余量：`f''` −0.1665/−0.1376、−0.1707/−0.1433、−0.1179/−0.1364；
  mono `f'` +0.01797/+0.03047。**卡点（限定"精确闭式 + 朴素 IA"）**：整盒 `f''`
  IA 上界 **+3.88**（k=2 +2.92、k=3 +2.46，~1/√k 收敛），`f'` 真 +0.018 而
  IA [−0.87,+0.76]（k=3 下界 −7.40）⇒ 误差比余量大 20–30×，需多项式分子 +
  多维 Bernstein/单调性证书（与 `ztg-joint6-sign-pilot-w1` 同构）。**不是数学判否**。
- **2026-11-28 `ztg-trio-signs-w1`（PARTIAL：8 字段 0/8；结构定理 + pilot 已通；三债未闭）**：
  快照 `~/c17_backup/lane_snapshots/ztg-trio-signs-w1/`；主仓零改动、无 patch。
  - **结构定理（关键）**：`f'' = √Δ · V`，且 **V 不含根式**（`U ≡ 0`，124 点
    采样/角点精确为 0；所有 106 个 sqrt 的 radicand 都是 `Δ` 或 `4y_i²Δ`）。
    理由：每个分量的分母都是 `√Δ` 的奇次幂。⇒ `Δ>0` 时
    **`f'' ≤ 0 ⟺ f''·√Δ ≤ 0`，后者是纯有理式**，sqrt 闸门整体消掉。
  - **量化负结果**：整条 `f''` = 34,017 IExpr 节点 / 106 sqrt / 83 div；
    一阶 TM 在 ks=1/2/3 每维细分全失败（`W(Δ)=372` vs `Δ(center)=300`、`Δ≥177`）；
    即使单项 `volY2/2`（849 节点）在 256 盒时 err 仍是真实变化的 ~50×，
    且 err 只线性随盒宽下降 ⇒ 整表达式 TM 需 ~10⁴ 盒。**不是数学判否**。
  - **pilot（已内核验收）**：`(ztgVolY2_y6/2)·√Δ ≤ −1/5`（region 1）——
    16 个 `checkPosTMHull ... := by decide` 全 PASS + IExpr 桥 + 代数收口；
    RC=0 / 0 error / 30.8 s / 7.40 GB / olean 2.72 MB / 288 行；
    `expr_eval`/`vol_scaled_of_poly` 标准三，`chk0..16` = `[propext, Quot.sound]`。
    16 盒可证 v0=−0.2、81 盒 v0=−2（真 sup −3.32）。
  - **剩余（机械）**：(a) pilot 的 16 路 `inBox → boxMem` `linarith` 簿记（4 轮未过，
    已止损）；(b) 另 3 片模块（分母只有 `ups²`/`Δ·ups²`，闸门不咬）；
    (c) 24 region × 4 片 ≈ **96 张证书**；(d) 仅 8/8 后才动 Assembly D3。
  - **下一车道载体（建议）**：不要签整条表达式的 TM/区间，签
    **“分量·√Δ 的标量多项式”**，用 `checkPosTMHull`（无 sqrt/div、
    `TMParams.empty`）+ `SignCert.mono/glue` 组合。
- **2026-11-28 `ztg-trio-signs-w2`（PARTIAL：8/8 数学成立、0/8 真证；1 张全盒 vol 证书 + 条件桥；96 张路线证伪；落库 `0f325dd5`）**：
  快照 `~/c17_backup/lane_snapshots/ztg-trio-signs-w2/`；patch 只新增两个文件。
  - **8 条符号义务全部为真**：124 采样/region、mpmath 40 dps；6 条 `f''·√Δ`
    inf/sup ∈ [−6.48,−1.65]，2 条 `f'·√Δ` ∈ [+0.271,+5.35]，最紧余量 **+0.2710**
    （y2mono lo/lo）。⇒ `ZtgTrioSigns` 成立，缺的是证书成本。
  - **全盒 vol 证书**：`ztgVolY2_y6_scaled_le` 在 `ztgBox 1 0 0 0` 全盒上，
    512 叶 / 895 节点 `HullTreeC`，RC=0 / 0 error，8 条公理 6 标准三 +
    `volTree_6_covers`/`volTree_6_box` = `[propext, Quot.sound]`，零 `sorryAx`；
    独立复编 3,724 s / 8.17 GB / olean 9,105,128 B（源码 1,710 行 / 1.06 MB）。
  - **条件桥**：`ZtgTrioSignsBridge.lean`（139 行）把 `ZtgTrioScaledSigns`（8 条
    无根式 scaled 义务）→ `ZtgTrioSigns` → 三条债级 `_of_scaled`；6/6 标准三，
    3.63 s / 5.87 GB / olean 74,592 B。剩余数学内容 = 8 条 scaled 义务。
  - **负结果（方法级）**：前车道“24 region × 4 片 ≈96 张”不可落地——各片独立
    矩形上界在 32 个 region/分支里 **24 个 ≥0**（最大 +4.10），因 `vol` 与 `SD`
    强负相关；合并 `vol+SD` 分子 ≥1.6e5 单项式（SD 40,206 / DihY2 1,759 / vol 77）
    ⇒ 本机不可行。`SD` 是唯一硬墙；下一步 = AGENTS §8 考古 HOL/Isabelle 的
    `dih_y`/`sol_y` 对称恒等式，把 12 个 `DihY2` 折叠成 2–3 个；`f'` 两条 mono
    的 scaled 正规形未验证。
  - **三债未闭**：Assembly 仍 `sorryAx`，与基线逐字同；D3 未动；SORRIED −0。
- **2026-11-28 `ztg-bernstein-pre-w1`（零 Lean；解耦-4/W3 精确有理 Bernstein 预认证）**：
  快照 `~/c17_backup/lane_snapshots/ztg-bernstein-pre-w1/`；主仓零改动、零 Lean。
  - **A：解耦-4 的 36 片 hstep 整盒（6-D）`f''≤0` = UNRESOLVED（当前表示 =
    原子 Bernstein 包络 + 乘积网格）**。数学真值 36/36 严格负（最坏 −0.2631，
    余量 0.263）；但 sound 上界 1 盒 +38.0…+170.7、32 盒 +8.4…+33.1，
    实测收敛 p=2.1–2.6 ⇒ 需 k*=7.6–22.8/坐标 ⇒ 2.6e4…6.1e6 盒/片，
    合计 ≈ **1.8×10³ CPU·h**（0.33 s/盒实测）。
  - **B：W3 `0_0_0_0` 的 7 片整盒（6-D）= UNRESOLVED（同上）**。真值
    −0.2561…−0.3909；1 盒 +100.0…+243.3、32 盒 +19.7…+41.8；k*=11.4–14.5
    ⇒ 1.9e5…6.5e5 盒/片，合计 ≈ **2.7×10² CPU·h**。
  - **C：每片「5 坐标取盒顶点 + t 走整片」的 1-D `f''≤0` = GO**：
    dec4 **36/36 片 = 1,152/1,152 顶点全闭**（1,131 原子 + 21 清分母整多项式，
    `deg N=411`/`deg D=405`，单片无二分）；W3 **5/7 片全闭**，s5/s6 的
    4 个 poly 角部分完成（`out/w3_poly.json`）。
  - **新代数资产**：`f'' = Σ A^e c_e`、`A³f'' = c₋₃+c₋₁W`（有理、无 atan/√；
    `A=√W`）；与定义级 40 dps 二阶差商对表 43/43，worst rel **1.05e−15**；
    Δ>0 在全部 43 盒由 729 系数包络闭合（Δ∈[123.85,618.84]）；独立复现先验
    +44.9/+8.94 → **+41.94/+9.36**。
  - **新负结果**：非切片坐标的单调性与凸性均实测为假（每片 2–4 个 `∂f''`
    变号、对角二阶导变号）⇒ **顶点降维路封死**；6-D 包络宽度由 4 个
    `1/(A³u_au_b)` 型实例项主导（交叉项丢失）。
  - **坑**：kink 权重 `L=−50/13`（不是 −25/13）；`recon1.py` 的 `L·DihY2` 写法
    错误且 W/P 表缺 slot 6，不可复用。
  - **判词**：数学侧无精确反例（43/43 片真值严格负），A/B 的 UNRESOLVED 只限定
    「原子包络 + 乘积网格」表示与所列成本；**不应据此发解耦-4/W3 的 Lean 量产车道**，
    下一步需换表示（全分子 Bernstein/SOS 或新的分量分解）。

## 6. hLP / LP（与 nli* 同账本，但独立）

- `lpArchiveCertificatesDebt` 背后 43,078 条 LP 终端记录；**189/189 infeasible 已落库**
  （`LPLeafInfeas00` 零 sorry + 189 个 `Kepler.LP.T*` Farkas 模块），所以实际待证 =
  **42,889 bound 叶**。
- `lp-pilot-w1` 定标：生成 120.6 + 编译/内核 674.2 = **794.8 CPU·h**；
  1 lean 15–19 天、2 lean×10 叶批 ≈7.8 天、128 核农场理想 ≈6.2 h；
  批量 20 叶安全上限（19.3 GB）；35/35 `bound` 标准三。
- **磁盘是硬墙**：olean 0.70–0.95 TB（中心 0.83 TB）；本机清理后 237 GB 仍不够。
  选项：≥1 TB（建议 1.2 TB）外部盘 + 2 lean×10 叶批 ≈7.8 天 / 农场（≥0.85 TB）/
  继续冻结。
- 旧成本档（`LPPilot` 的 socert 3.5 min/条、Data 423 s 等）作废；以 `lp-pilot-w1`
  的 CALIB 为准。

### 6.1 LP 对偶表示审计（`lp-dual-representation-audit-w1`，2026-11-18）

- **阶段完成，单叶 A/B = GO（仅设计，未发车）**。137,780 B→19,380,352 B 是
  `T114084514923t0000` 闭合试点叶；Text 骨架 174 模块是另一对象，源中位约 71.9 KB、
  olean 主体约 3.93 MB，回归约 19,161 B/定理，不能混用口径。
- CALIB 直接记录生产形 Data 19.33 MB / Assembly 0.07 MB，支持**数据字面量约占
  99.6%**；`by decide` 主要成本是 elaboration wall/RSS，不应把 olean 字节都归给 decide。
  这些是历史实测；当前对应 /tmp olean 已不在池，未重新编译。
- **单叶 A/B 值得做**：ByteArray packed 与单 Nat 容器各一臂，另可测分片 decide 的 CPU；
  必须先探 ByteArray.get 和 Nat 解码，指标为 wall/RSS/olean/axioms/陈述不变。
  **原 Phase 0 新增 250 条 sorry 违反硬规则，禁止执行**；改 `trivial` 闭合对照 +
  复用现有骨架。车队级重构、4–10× 缩小和 0.83 TB 外推仍未验证，不预支、不自动发车。
- 独立审计与复跑日志在快照 `ORCHESTRATOR_CHECK/`。LP/D 证书层未改。

### 6.2 packed 单叶表示：负系数漏失与修复版性能门槛（2026-11-19）

- **原 A2 拒收**：虽然 olean 363,208 B、声明输出与 A0 相同，但字段级内核检查证明
  cs 不等（b/certY 相等）。生成器未识别 `(i,(-c))` 的嵌套括号，系统性删除所有负系数，
  故原 53× 结论无效。
- **编排者修复版的语义合格**：修复互斥括号解析后，cs/b/certY 全部由 `decide`
  证等，六声明输出与 A0 一致；olean = **406,304 B（约 47.8×）**。
- **但 wall 未过预注册门槛**：两轮平均修复版/A0 ≈ **1.42×**，超过 1.30×，故记
  UNRESOLVED，不车队化、不改 LP/D 层。需要优化解码/发射或由用户重新裁决阈值。
- 原始 cs 经 Lean 计数为 5,565 项，与元数据 3202 nnz 不一致，旧 account_leaf_source.py
  的同类括号统计也不可靠；不得按 3202 直接外推收益。patch 草案目标不在主仓，
  apply-check 失败。审计、修复源与日志在快照 `ORCHESTRATOR_CHECK/`。
### 6.3 packed-w2 双流单叶 GO 与构建池事故（2026-11-19）

- **b2 单叶 bounded GO，编排者独立两轮验收通过**。从 A0 重生成 Data 与交付源逐字节
  一致，Assembly 与 A0 一致；cs/b/certY 字段级 `decide` 等价均无公理，Count=
  5,565/5,565，六声明输出逐字节相同，`bound/bound_lt` 标准三。
- 独立 wall/A0：r1=1.062659、r2=1.048097；均值 A0=51.42 s、b2=54.27 s，
  合并比 **1.055329**，通过预注册 ≤1.30×。A0 olean=19,404,032 B，b2=
  **395,784 B**（约49.0×）；最大 RSS=8.254 GB，全部日志零 error/warning。
- 设计 = 双流 base-2^64 条目打包 + hex 发射 + 单趟解码；车道分解探针提示主要成本在
  giant-Nat 字面量 elaboration，而非解码循环。目标源不在主仓 tracked 集，**没有可落
  patch，不车队化、不改 LP/D 层、不按单叶倍数外推总体磁盘**。
- **独立运行态事故**：该车建 symlink farm 时父目录穿透，误替换主仓 LP 构建产物；
  tracked 源码无损，但根验收在恢复前不可复跑。精确清点以 `priority-queue.md` 文件头
  为唯一出处；193 个受损 olean 全部有 tracked 源，恢复不等于重放 42,889 条 bound 债。
  处置见 `priority-queue.md` §3，未获用户批准前不重建。审计在快照
  `ORCHESTRATOR_CHECK/{AUDIT,INCIDENT_AUDIT}.md`。

## 7. 路线原则（nli 专用）

1. **先数学，后证书**：分诊时先找 WIRE / 单调性 / 代数恒等式 / 分支一致 /
   有限候选；证书是通用兜底。
2. **导数信息已在证书里**：`TaylorM` 是一阶 Taylor 模型（`dfB` 斜率区间 + `err`），
   不是裸高阶展开；单调性/凸性都可以作为专门规则或手写引理加入。
3. **不做假陈述、不绕假桩**：盒/析取支发现为空或假 → `AUDIT` 记档，走 SF/DEF-FIX；
   `ht4nn` 是反面先例。
4. **hold 边界**：certtm 的 TM3 量产 / Mono\* / D 其它项仍 hold；Rule P 是
   bounded opt-in（`058b2c12` / `229f731f`）；585 信任基座不动。
5. **负结果也是资产**：rad2 路线、ZTGIJCF4 模板、guard 超平面切分都已被机器证伪；
   后续工单不要再重复试。
6. **timeout = 暂缓，不是判死（2026-11-18 用户指正）**：先查 wire/快照/进程，再保存
   WIP；只把本次执行记为 `暂缓（可重启）`。不自动 resume 是防重复与资源冲突，不能
   推出算法不可行。NO-GO 只用于有明确反例、可信结构否证或信任冲突的**具体路线**；
   以后出现新证据或合适性价比时可从快照 fresh 重启。

## 8. 下一步清单（2026-11-18 更新）

1. **A/B/C 侦察已全部收线**：A 二阶导代数化（§1.12，含 factor-2 勘误）；
   B0 联合包络数值 GO（§1.11）；Bernstein 多项式 GO、通用超越后端 NO-GO（§1.10）。
   三者都只提供路线与数据，未移动 SORRIED。
2. **Hessian Lean 已收线为 UNRESOLVED**：W5 + 6 条对角二阶导真证可复用；
  整盒量化三路均否证/不可行，逐坐标凹性已有精确反例（§1.12）。固定 all-2 基点
  只能作低优先机械件，**B0 母定理不得按原凹性方案发车**。
3. **FHB floor 已收线为 UNRESOLVED**：三轴一阶导全盒为正有高精度数值反例；
   已验收的只有“凹性 + 端点 ⇒ m3/m4/m5”归约，H1/H2 均未证（§1.14）。不得续走旧单调路线。
4. **cell3 wt 状态（2026-11-27 更新）**：**wt1 已闭**（`nliCell3QZECFICwt1` 标准三，
   `4bcbd7ad`；见 [`wt1-campaign.md`](wt1-campaign.md)）；**wt2A 核本身仍未证**
   （y5 全盒严格增有高精度反例，§1.15）；**wt0 的 HOL 复刻与后续二阶单叶均已暂停**，
   route R 不再是当前执行路线，详见 §10。wt2A 的 8–12 cell 数值方案不自动续发。
5. **当前授权在飞 2 条（另一编排会话的 cell3/Bernstein）**。
   `fat1-g-positivity-w1` 已超时记暂缓、可重启，WIP 与失败证据见 §1.26，不自动 resume；
   `lp-packed-single-leaf-w2` 的 b2 经独立两轮验收为单叶 bounded GO（§6.3），不车队化。
   QITNPEA1 共享下界、taum 数学侦察与其它暂缓资产不自动续发；实时回执以
   `priority-queue.md` §1 为准。六车道总结见
   [`history/nli-six-lanes-2026-11-18.md`](history/nli-six-lanes-2026-11-18.md)。
6. **其它排队**：QITNPEA1 共享下界 pilot、taum 数学侦察等；实时状态与回执见
   `priority-queue.md` §1–§2。
7. **既有非农场候选**：iyou-sharpv2、ZTG γ4 解耦 4、ox3q1h S2a；S2b 量产、农场、
   certtm/TM3/Mono*/D 层与 push 继续保持用户 hold。
8. **不再重复**：rad2 望远镜、CertTM2/Gate-0、IXPOTPA 旧 0.59 CPU·h、
   超越函数“整盒有理界 + 单分数组合”、FHBa/v2a 的 96 角点表、FHB floor 三轴一阶单调、
   cell3 wt2A 的 y5 全盒单调。
9. **2026-11-26 两债侦察结论与优先级**（快照 `qitnpea-scout-w1/`、`cell3-wt0-scout-w1/`、
   `holparity-qitnpea-corner-w1/`；数字权威在 `priority-queue.md` §8 续1567/续1568/续1569）：
   - **QITNPEA**：17 条中 4 已闭 ⇒ **13 条 `:= sorry`**；**纯代数关不掉任何一条**。
     两条机器：(a) 仿射共享下界 `min_y(γ4+λ·dihY)=A+λB`（argmin 恒角点 (2.52,2⁵)）覆盖
     4 条 + `BIXPCGW9455898160`，但绑定余量 7.97e−5、dihY 系数 λ-线性 ⇒ 朴素细分不可行；
     (b) **角点电池**：γ4 逐轴严格凹（`∂²γ4/∂yᵢ² ≤ −0.116`）+ `y=2.52` 凸折点（斜率跳 +0.174）
     ⇒ 逐轴最小值 ∈ {lo, 2.52, hi} ⇒ 有限有理点检查；11/13 是 γ4-基，**两个 γ3 债例外**
     （盒内 `1/√Δ` 奇点）。
     **PARITY CARD 判 OVER-BAND（2026-11-26，`holparity-qitnpea-corner-w1`）⇒ 本轮不放行**：
     D1 = 470 义务（456 角点值 + 11 片轴引理 + 3 接线）vs HOL 波1 37 case = **12.7×**；
     D3 48 KB vs 25,460 B = **2.7×**；D5 5–20 s vs 15,490 s（4.30 CPU·h）= **0.0003–0.0013×**
     （计算便宜 ~250×）；D6 PARITY；D2/D4 结构性。**四条硬发现**：① 角点必须核验 **456 个**
     （三条债整盒角点极小都 >0.0057，`rad2>2` 支对整盒极小**不能剪**）；② **库内仍无 γ4 凹性
     资产**（`g4w_concave_1..6` 是 `private`、对象是 **deltaX** 不是 γ4；归约骨架
     `NliBanks9.boxInf_le_of_piecewise_concave` 已在库，缺 11 片 `ConcaveOn`；**探针勘误：
     二阶导闭式其实已落库，缺的只是 `ConcaveOn` 收口，见下**）；③ 侦察 ERRATA：
     `1_2_0` 的 `w=1` 不是 2、`g4w_concave_*` 归属错；④ **唯一进带路径 = 单表 + 一次反射**
     （D1→0.46×、D3→1.9×），依赖库内**不存在**的「可计算 dyadic atan 点包络」⇒ 先做**最小样品**
     （1 片凹性 + 2 角点）验证。第一波仍以 `1_1_2`+`1_2_0`+`1_1_1` 为对象，但**卡更新前不发 Lean**。
     **单表样品已收线（2026-11-26，`qitnpea-table-probe-w1`）**：链条做出来了、比预想便宜——
     `cornerLB_two`/`rowComp_sound` 标准三、`checkRows_decide`=[propext]；**D1 3/37 = 0.081×**、
     **D5 4.9 s/角点 ⇒ 456 角点 ≈ 37 min/债 = 0.14× HOL**（卡「5–20 s」低约 100×）、D4 1.77 MB；
     **D3 53.7 KB = 逐波 2.11×（超 2× 线 5.5%）/ 家族 0.73×（13 债共享 kit）⇒ 待用户裁决口径**；
     机械缩减 ~3–8 KB 可达约 1.8×。两处设计级 ERRATA：`ℚ` 内核不可归约（必须 Dyadic）、
     **atan 已落库**（`Interval.arctanI`，U2 只剩 sqrt 缺口，已用燃料 `isqrt` 闭）；凹性腿的
     二阶导闭式**已落库**（`Gamma4Concave`/`ZTGJoint0000DihSecond`/`Gamma4DerivSecond`，
     卡 ERRATA #1 的「无资产」作废），缺 11 片 `ConcaveOn`。编排者复核：`Gamma4Val` 可 import
     （探针 V6 误判），三条括号无需假设。**第一波仍缺 V4 凹性片，不是样品绿即 −3。**
     **2026-11-28 V4 凹性件落库 `a74707fb`（`qitnpea-v4-concave-w1`，PARTIAL）**：
     花名册实为 **12 片**（原卡 11 片漏了 `y4 ∈ L2=[2,2hmin]`，即 `QITNPEA1_2_0` 的 y4 轴）；
     新文件 `Gamma4ConcavePieces.lean`（1,736 行）含 6 条二阶导闭式 `g4cpCurv1..6`、
     6 条实值恒等式 `g4cp_hasDerivAt2_y1..y6`、6 条 `ConcaveOn` 归约、12 条片定理
     `g4cp_piece_*`；4.32 单编 RC=0 / 0 error（38 s，6.9 GB），抽检 4 条公理标准三；
     条件式资产（`hcurv`/`hcont`/`hΔ` 作假设），**不减债**。剩余数学缺口 =
     `hcurv` 的 5 维可判定符号证书（**ERRATA（SignCert smoke 实测）：`g4cpCurv6`
     求导后全代数、只需 `√Δ`，不含 arctan**；数值 max ∂²γ4 ∈ [−0.335,−0.132]，
     余量 2.6–6.8×，但现有 `g4w_*` 包络 106×/500–5000× 太松）。
     **2026-11-28 进展 `c308f097`（§10.3 10）**：样本 `(5/2,9/4,5/2,11/4,2)`
     的缺口 A（6 个 `dih2y*` + 12 x 原子 + 11 叶子）与缺口 B（`ℓmfun`/`g4cpD2_6`
     + 单条 `g4cpCurv6_eval`）**已全闭**；只剩 1D 样本的 gap C（119 个 1/256 盒
     或 centered form）与 5 维盒的推广。`hcont`（kink 端点）与 `hΔ`（`0<deltaY`）
     另列。F 车道查证 `checkRows_decide`/`cornerLB_two`/`rowComp_sound`
     **只在快照、不在主仓**，QITNPEA 首波前必须先落这三件。
     **2026-11-28 已落（`a159ee20`，§10.3 8）**：三件随 CornerTable 首实例入库。
     **2026-11-28 SignCert smoke 落库 `7f470376`（`nli-signcert-smoke-w1`，PARTIAL）**：
     `Kepler.Nli.Core.SignCert`（151 行）给出 `IntervalCert`/`SignCert` 最小接口
     （`ofInterval`/`weaken`/`mono`/`add`/`glue`；`glue` 严格重叠、无连续性假设），
     标准三。`Gamma4SignSmoke`（306 行）在样本 `(5/2,9/4,5/2,11/4,2)` 证：
     C.2 实值恒等式 `volY2_eval`（IExpr 影子 ≡ `g4cpV2_6`，符号化）；
     `volY6_check` 内核 `decide` = `[propext, Quot.sound]`；`g4cpV2_6 < 0` 在
     整个 `(2,2.4635)` 窗口（`volY6_neg`/`volY6_signCert`）。
     **负结果/缺口**：① 分腿组装已证死路（独立三腿只到 −0.22 vs 真值 −0.327，
     `curv6_le_of_legs`），`hcurv` 必须联合求值；② 联合求值单盒 `Δ` 自然扩张
     `[55.9,540.1]` vs 真值 `[236.2,332.7]`，按 O(w²) 估需 **8–32 子盒**，
     `SignCert.glue` 已备好；③ 缺口 A = 6 个 `ztgDihY2_y*` 原子影子的 C.2
     恒等式（`dihX6_eval` 残差 467 KB，需 `div_eq_div_iff` + 非零假设），
     缺口 B = `g4cpD2_6` 的 `ℓmfun` 常数 + `L·g4dDDihY1`。
     **ERRATA**：`IExpr.const` 只吃 `Dyadic`，`2.4635 = 4927/2000` 无 dyadic
     表示 ⇒ V4 片表角点不能直接当 `const`（走 `qLo/qHi` 或角点作变量）。
   - **wt0**：等价关系精确确认 **wt0 = `W1aFJet.w1F3O` − `fNeg2`**（`gamma3fXDivSqrtdelta 1 1 1`
     的 `1` 是 `m4/m5/m6`；`mk456` 把 1–3 槽钉成 `two6=2`，`nb18_indep`）。**T2/DC 发射形态
     409 叶**（8 HOL prep cell 细化；D1 = 0.79× PARITY）但 **D5 = 10.36–16.89× ⇒ OVER-BAND**
     （D1 被盒梯度通道放大 51×）⇒ **T2 不是 wt0 的路线**。正确路线 = 2026-11-19 旧侦察的
     **route R「单调核 + 有理角点证书 + 单墙」**（全局极小 +1.78278351164e−4 恰在有理角点
     (2.01,2,2)；墙 min = 极小 15.4×；footprint ~2k–21k 行，单车道 1–3 周；R4→R2→R1→R3→R5）。
   - **排序（2026-11-26 卡片后）**：**QITNPEA 单表最小样品（解锁 11 条）> QITNPEA 第一波
     （样品绿后）≈ wt0 route R（1 条，1–3 周）> wt0 T2 兜底（over-band）**；
     LP/Ox3q1h/MainNonlinear、FHB、ZTG 超越子集、Kcblrqc 不进本窗口。
     **2026-11-27 状态勘误**：上述排序已被随后的 HOL 复刻战役取代；两债现均暂停，
     不再按 route R / 角点电池自动排产，现行结论统一见 §10。

---

## 9. 逐债执行计划登记（2026-11-19 新设：启动即照做）

> **规则（2026-11-19 用户裁定）**：每债一卡，记「当前最优路线 + 依赖资产 +
> 启动即执行的工单模板 + 预算/止损」。真启动时照卡派单，不再重侦察。状态枚举：
> `可启动`（依赖齐备等点头）/ `有界试点建议`（先试再量产）/ `待侦察` / `等解冻` /
> `UNRESOLVED`；另两个派生态：`等批`（依赖已齐、用户明示暂不启动）、`在飞`
> （工单已发车，回执见 `priority-queue.md` §1）。数字以本文件 §1.x 判词 +
> `~/c17_backup/lane_snapshots/farm-ops-w1/DEBTS.tsv` 为唯一出处，本节只做执行
> 索引、不另抄数字。本节引用的编号一律是指针：`FARM_PLAN.md` §4 的本地工单
> N1–N5、§5 的农场批 F1–F5、§6 的解冻项 ①–⑤，含义见该文件；`PR-43` 指
> `docs/pitfall-register.md` 的生成代码书写规范条目。**覆盖对账表在 §9.5**
> （51 = 50 `nli*` + hLP 逐名）。

### 9.0 名词速查（第一次读卡先看这一段）

每条 `nli*` 债长得都差不多：**六个实变量 `y1..y6` 在一个「6 维盒」
（每维给定上下界）里变化，要证某个不等式在整个盒上成立**。六个变量描述的是
局部构形（与一个单形/胞腔相关的一组边长参数），盒就是这些参数的允许范围。
其余术语一句话版：

- **γ4（`gamma4fgcy`）**：HOL 传下来的非线性「打分」函数，大多数 rest 债的
  主角；由体积项、二面角项与一个可变乘子组合而成，不等式通常要求它在盒上
  为正或有下界。
- **dihY**：二面角函数；在 ZTG / ox3q1h 一族里与 γ4 联合出现，两者不能各自
  单独取下界（ox3q1h 已有反例，见 §1.4）。
- **lmfun**：γ4 内部的分段乘子（与 Marchal 四次式挂钩，在 `hminus` 处取 0）；
  它的「折面」会让最小值出现在拼接点而非普通角点。
- **2hminus / 2hplus**：两个有理常数 ≈ 2.4635 / 2.6508（`hminus`≈1.23175、
  `hplus`=1.3254）；绝大多数盒的端点就是它们（或 √2、√8、2.001 这类钉死值）。
- **析取支 / 合取债**：陈述形如「A ∨ B」时证一支即可；形如「A ∧ B ∧ …」时
  每个分量都要证，**缺一支不减债**（SORRIED 不动）。
- **角点表**：先用单调性/凹性证明「函数在盒上的最小值只能落在有限个角点
  （或折点）上」，再逐点精确求值——把连续问题压成有限次有理数检查。
- **Bernstein 叶 / peel 表示**：把盒上的多项式改写成 Bernstein 基；若全部
  系数同号，多项式全盒同号。一张「叶」= 一个子盒上的这样一次检查；
  「peel 表示」是本仓 2026-11-19 落库的手写剥皮写法（`9a4a9dc6`），绕开了
  MvPolynomial/Finsupp/decide 的内核归约死路。
- **叶 / 覆盖树 / 装配 / 胶水**：大盒切成子盒逐叶发证书，再用一棵覆盖树把
  所有叶拼回整盒；「装配」是最后接回 Assembly 债行的接线；「胶水」是把
  证书定理（往往对某个等价表达式证）与 bank 原陈述接起来的恒等式引理。
- **bb_arb 发射器**：现行分支定界证书生成器（Python `pipeline/`），把盒二分
  到每叶通过区间/TM 检查为止。
- **Rule P**：库内点锚定 TM-hull 叶检查规则（`058b2c12` + 优化 `229f731f`，
  有界 opt-in），单叶 27–31 s；TSKAJXY 6,612 叶全量走的就是它。
- **certtm / TM（Taylor 模型）**：处理 √/atan 等超越函数的区间估计封装；
  「certtm 特性开发」指为它补规则（log、负底、mixed-tm 析取），**不是**量产
  解冻。
- **农场**：一次性的大批量「发射 + 内核逐叶重放 + 装配」算力窗口，
  **用户保留项**；本节所有农场核时/磁盘都是 EST（recost TRUNC 下界外推），
  未批不动；解冻项清单 = FARM_PLAN §6 的 ①–⑤。
- **SORRIED −N**：锥内 sorry 债减少 N 条；唯一验收 = 编排者亲跑
  `#print axioms`。

### 9.1 有完整执行包（启动即可做）

**`nliCell3QZECFICwt2A` —— 52-cell 量产（状态：**已闭合 `1ec06b28`，2026-11-20**；六模块 `d733f61d` + 验收下沉 `Kepler.Targets.Wt2A`，90 件闭包亲验标准三；SORRIED 50→49，根面复验未做；olean 恢复已停止并交接新负责人（pq 续1385））**

- **这是什么**：`Assembly.lean:431`；HOL `ineq.hl:1443`（「QZECFIC wt2 A」）。
  6 维盒 `[√2,√2]³ × [2hminus,√8]² × [2,2hminus]`（前三维钉死在 √2），
  结论带 `h0cut y4/y5` 双支参数化；要证的是 bank 陈述 `bank_QZECFICwt2A`
  （`PackingAuto21`）。同族兄弟 `wt0corner` 已闭（`83144d4d`，`NliBanks18`）。
- **依赖（已全部落库）**：`NliBanks19`（`431fb92a`，288 行，把 bank 归约到
  显式三维核「`deltaX ≥ 0 ⇒ 0 < w2aF`」）；`NliBanks20`（`ebd11b13`，1,576 行，
  机器层 + 通用 `w2a_cell` + 代表 cell00 范式 `cell00_core`/
  `bank_wt2A_of_cell00`，探针 10/10 标准三）。
- **候选已完成**：52 个剩余实 cell + 8 个剩余 vac + 全 62-cell 覆盖/bank + Assembly 最小接线 patch；
  编排者独立重编六模块全 RC=0，67/67 公理审计恰标准三（含 `NliBanks27.bank_wt2A`）。
- **还缺（终验执行中，pq 续1346）**：完整 patch 已应用工作区、七文件逐字节匹配，六件已验
  olean 已复制进主池，未 commit。候选 Assembly 闭包 8,867 件，既有缺件 1,493；恢复已改为
  定向闭包单 worker，不再等待无关全池件。K030 已自然完成（6,310.68 s），定向链已接管，
  当前 K031。随后重编修改版 Assembly 并亲跑目标 `#print axioms`，通过才落库并记 −1。
- **启动做法**：① 生成器 ~300 行 python（模板 = cell00 的 214 行/cell 结构，
  数据 = 快照 `cells_raw.json` 53 实 cell；书写规范遵守 PR-43 的 linarith
  原子化）；② 按 y6 层拆 6 文件量产 52 cell；③ Assembly 接线：逐 cell 按
  `bank_wt2A_of_cell00` 范式组装 → 消费 `bank_QZECFICwt2A_of_core`；
  ④ 验收 = 亲跑 `#print axioms nliCell3QZECFICwt2A` 恰标准三。
- **预算**：生成 1–2 车道日 + 编译 9–26 min（编译并发 ≤3 放宽后 ~5–10 min）+
  装配半天；生成码 ~11,130 行（cell3-wt2a-core-w2 成本外推，pq §1）。
- **止损**：单 cell 编译 >60 s 或 cell margin <1e-4 时复查 `cells_raw.json`。
- **判词指针**：§1.15 / §1.19 / DEBTS 行 4 / FARM_PLAN §4 N2。

**ZTG 解耦 4（`nliRestZTGIJCF4_1_1_0_0` / `_0_1_1_0` / `_0_1_0_1` / `_0_0_1_1`）—— 真缺件 = 每债 9 片 hstep（状态：32 角 + conditional 归约落库 `3e12214e`；凹性-only 车道 2026-11-21 收线 **UNRESOLVED**——f'' 的 sound 6 变元证书超树内引擎，Bernstein 原子包络新线索待接；盒级 hG/Assembly 未闭；pq §8 续1342/1360/1362）**

- **这是什么**：`Assembly.lean:1738/1777/1783/1795`；HOL `ineq.hl:486-499`
  `make_F4` 循环的四个实例（模板 `bank_ZTGIJCF4tmpl`，id 1821661595），
  盒宽 0.46–0.52。陈述 = 「γ4 主支为正 ∨ rad2 > 2」；rad2 支已逐条证假
  （`1b401275` 的 `_rad2_refuted`），唯一活路是 γ4 主支。
- **依赖（已落库）**：dihY 半边 `decbc61c`（四箱 `ztg_dihY_* : 1.008/0.875 ≤
  dihY`，6,191 行 143 声明全标准三）+ Kit A `f47d472f`；`ztg_of_main` /
  `_rad2_refuted` / `_main_forced` 归约（`1b401275`）；peel 表示范式
  `BernsteinLeaf0011`（`9a4a9dc6`，q=36/25 的 81 系数叶 14.9 s 标准三）；
  witness 数据（快照 bernstein-representative-w1：q=64/25 三债各 1,215
  系数 / q=36/25 一债剪枝后 81 系数）。q 是 Bernstein 基的阶参数。
- **试点（已完成，2026-11-19）**：`ztg-bernstein-pilot-w1` 三件全绿落库
  `57eded64`（972 系数 Dgrad + 1,215 系数根叶 + 剪枝胶水，12 探针标准三，
  千系数件 = 分钟级定标）。**角色勘误（18:41 接线车道实测钉死）**：ztgG
  盒义务只证 **dihY 半边**，该半边树内**早已闭合**（`decbc61c`
  `ztg_dihY_1_1_0_0 : 1.008 ≤ dihY` / `ztg_dihY_0_0_1_1 : 0.875 ≤ dihY`，
  32 角点证书路线）——**`57eded64` 是同一盒事实的第二条独立内核证明，
  对债面零增量**（试点价值 = 表示定标 + 剪枝必走债的唯一胶水模板）。
- **已完成（`3e12214e`，编排者亲验）**：32 个有效 γ4 角 + 128 个去重二面角元组，
  通用 slice 归约，以及每债 `hstep ⇒ hG ⇒ bank` 的 conditional 消费链；
  Dih/Corners/SliceKit/Residual 审计分别 132/288/5/20 全标准三。
  原 residual margin 双 PASS：a5+b5·1.008 = 0.011093 < 0.05/3、
  a5+b5·0.875 = 0.017022 < 0.065/3。
- **还缺（真正缺件 = 每债 9 片 hstep）**：盒级 hG 与无条件 bank 仍未闭合，
  当前每债 0/9；没有 Assembly hunk。**凹性-only 车道实测（2026-11-21
  `ztg-g4-concave-closure-w1`）**：36/36 cell 采样 f'' 严格负（最坏 −0.2565）、
  216 片顶点 216/216 > target（min 0.0655350/0.0862670），但 **sound 证书失败**——
  自然区间 Δ `[−746.578, 1784.788]`（真值 ~[253.6,526.3]），均匀剖分
  6,400/22,500 盒最坏 f'' 上界仍 +342.1/+55.8；CertTM 一阶 hull 64 盒
  `ok=0/64`、`minLo=−1.73e12`。**阻塞点纯是 f'' 的 6 变元 sound 符号证书**，
  不是数学；需要二阶/带曲率 TM 规则、相关和结构分解、或 CAD-lite（旧禁向）。
- **新线索（编排者零 Lean 预侦察，2026-11-21，未落库）**：把多项式原子
  （Δ/Δ4/u126/u135/∂Δ）换成**精确 Bernstein 包络**（每变量 degree ≤2 ⇒
  3⁶=729 系数，精确有理）后，同一 cell 的 Δ 从 `[−746,1784]` 收紧到
  **`[227.30, 583.16]`（与真值采样逐位一致）**；f'' 上界从 **+2.45e6 降到
  +44.9**；再 2× 均匀剖分（256 盒）→ **+8.94**。仍 >0，但主因是 Δ 的区间
  依赖、不是数学；下一可行方向 = **有理 Bernstein 证书**（清正分母后对
  分子做 Bernstein，保留交叉项）+ 有界剖分，而非二阶 TM 农场。
- **计划勘误**：`lmfun(2.4635/2) = 113/1040`，不是 `113/10400`；
  精确 margin 自检拦截初版后已修正。hstep 新施工成本未估，不沿用旧 4–7 车道日总包。
- **止损 / 翻车点**：γ4 角点表片证书包络精度（同 joint-6 R1 三级 fallback）；
  **「根叶 = 每债主交付」已证伪——任何 Bernstein 侧后续量产先对照本卡
  角色勘误**；胶水机制仅对根张量含负系数的债保留为剪枝必走模板。
- **判词指针**：§1.10 / §5（含 ERRATA）/ DEBTS 行 5–8 / FARM_PLAN §4 N3。

**`nliTskIYOUOBFsharpv2` —— 四轴单调 + 2 维三块（状态：**BLOCKED-forensics 可翻案**，2026-11-20 `iyou-build-w1` 收口 −0 如实；L23 家族三重机器证据判死当前路线）**
- **波侧兑现并已落库**：32 件 kernel 验证模块（6 D 树 + L1 全系 + IysBase/Close + `IyouSharpV2` 接口件 `bank_TSKAJXYIYOUOBFsharpv2_of_slots` 标准三）纯新增入仓；IysClose 六 identity 修复（两段式 simp + ring_nf，仅证零陈述）。
- **L23 三重死因（全实测）**：① 20:15 版叶数据被 kernel 判假（N00 @64MB 栈：8/12 叶 false——**replica 逐位复现 ≠ kernel 语义一致**，宽盒 regime 暗区，PR-52）；② cap-47 修版发射器 TWOP 填充维无限分裂汇（永不终止，墙钟心跳揭出）；③ ~27% 肥盒含病态子域（55-triple 核 depth 70+ 仍占主，≤51 门救不了收敛）。
- **翻案条件**：发射器 replica 修复（43<false≤55 暗区定界）或新谓词/新表示出现 ⇒ 接第二笔（接线 hunk `patch_assembly_iyou_v2.diff` 与 15 件翻案工具已留档快照）；翻案前 iyou 保持 50 债之一，K_SORRIED 不变。

- **这是什么**：`Assembly.lean:946`；HOL `ineq.hl:242`「TSKAJXY-IYOUOBF
  sharp v2」。盒 `[2hplus,√8] × [2,2.001]² × [2,2hminus] × [2,2.001]²`；
  结论 `0 < gamma4fgcy y lmfun` 型（bank `TSKAJXYIYOUOBFsharpv2`）。
- **路线（审计已测余量）**：**四轴单调降维**（四个坐标方向偏导下界
  +0.13110，把 6 维压到 2 维）+ **2 维三块**——边缘一条线性下桥（余量
  1.358e-5，全债最紧点）、带状区 `∂/∂y4 ≥ +0.15`（y4∈[2,2.05]）、上方区域
  30–80 张 2 维小证书（余量 1.76e-3）。sharp corner + 2 维非单调，单点规则
  不够，必须混合（§1.2）。
- **依赖**：余量已测（§1.6）；模板 `Gamma4Feed`/`Gamma4VolY` 在库；一阶偏导
  闭式 `Gamma4Deriv1-8`（`c05928f5c`）；2 维小证书走 Rule P（有界 opt-in
  已生效，无需新解冻）。
- **还缺**：新 NliBanks 同型文件 + Assembly 1 import + 1 body（施工中）。
- **预算**：3–5 车道日；产出 ~2.5–4.7k 行（pq §1 在飞表口径）。
- **止损**：2 轮结构卡死交班；edge 线性桥余量太紧时先复查区间算术舍入方向，
  不硬凑。
- **判词指针**：§1.2 / §1.6 / DEBTS 行 2 / FARM_PLAN §4 N1。

### 9.2 可启动但依赖未齐 / 等前置

**FHBa（`nliRestFHBVYXZa`）—— 已闭（2026-12-01 `52002892`，派生真证；原「η 曲线 + 地板凹性 + g3pos」两车道不再需要）**

> **状态更新（2026-12-01 `fhb-sym-split-w1`）**：`FhbHybridBridge.lean` 证明
> `fhb_a_of_v2a : bank_FHBVYXZv2a → bank_FHBVYXZa`（sym23 不变性 + `0.0057 > 0`），
> `nliRestFHBVYXZa` 已由 rest 23 派生真证落库，不再是独立债叶；本节的凹性/端点
> 两条路线**不再需要**（rest 23 `nliRestFHBVYXZv2a` 仍开，见 `fhb-hybrid-pilot-w1`）。
> 附带 `B_eta` 精确切口 `y_cut=17/8` 的纯代数闭合与 sym26 减半接口。

- **这是什么**：`Assembly.lean:1569`；HOL `ineq.hl:914`（「FHBVYXZ a」），
  盒宽 0.46–0.83。陈述 = 「γ4 主支为正 ∨ η 守卫」，η 守卫是 `eta_y` 平方
  的下界支。主支在盒内为负（角点 dip −5.5589e-3，VERIFIED-iv），所以必须
  走「守卫支 + 主支」的联合结构；η 守卫集在 d 空间不可分、`max(g,c−η²)`
  非凹 ⇒ **不能套 96 角点表**（§1.11）。
- **路线三段**：① η 边界曲线（二次曲线 + 显式根式，代数核心已证）；
  ② 地板比较 m3/m4/m5——三条「槽纤维凹且地板值 ≤ 顶端值 ⇒ 原不等式」的
  比较引理（审计代号 m3/m4/m5，FhbEtaCurve 的 `fhb_hba_of_floor3` 消费它们）；
  ③ g3pos 内部——γ4 沿一条一维缝合曲线 ≥ 7e-3（内部区域、7 个边界片、
  尾部单调；右端点已真证）。
- **依赖已落库**：`FhbEtaCurve`（`8848b526`，405 行，η 二次边界曲线 + 三个
  归约接口）；`FhbFloorMono`（`032857d0`，166 行，凹性+端点 ⇒ m3/m4/m5 的
  归约三件套）；`Gamma4DerivSecond` + `Gamma4ConcaveBridge`（`b9134d34`，
  atan-free 二阶偏导闭式 + 「二阶导非正 ⇒ 凹」桥）；`FhbG3posCurve` +
  `FhbG3posEndpoint`（`20ee1cd5`，缝合曲线 + 右端点真证
  `7e-3 ≤ gamma4fgcy (2*hplus) (fhbY2Star (2*hplus)) 2 2 2 2 lmfun`）。
- **还缺**：m3/m4/m5 的 H1 纤维凹性证书（三轴一阶单调已有高精度数值反例，
  §1.14——唯一活路 = 对角二阶 atan-free 闭式 + 凹桥）+ H2 五维端点比较 +
  g3pos 内部（N3D、7 边界片、1 维尾部单调；尾部只有数值 GO：F′ 估计
  ≤ −0.2488）。
- **预算**：H1 车道 2–4 天；g3pos 3–5 天。
- **止损**：任一槽纤维凹性被精确反例打破 ⇒ 该纤维转分段凹（不许改陈述）；
  g3pos 内部 3 轮结构卡死交班。
- **判词指针**：§1.6 / §1.11 / §1.13 / §1.14 / §1.20 / DEBTS 行 41
  （注：DEBTS 该行的「农场口径、无解析路线」已被 §1.11 之后的路线取代，
  见 9.4 的 audit 卡口径注）。

**FHBv2a（`nliRestFHBVYXZv2a`）—— FHBa 的孪生债（状态：等前置；FHBa 真闭合后再启）**

- **这是什么**：`Assembly.lean:1575`；HOL `ineq.hl:888`。与 FHBa 同骨架
  （同一 γ4 + η 守卫结构），但接缝更紧：sharp 余量 **+1.104e-3**（§1.11
  勘误；audit 旧记 +2.124e-3 是非最优驻点，勿再引用）。
- **路线**：FHBa 的曲线/凹性证书直接复用（η 曲线 + 地板归约同模板，只换
  常数）；农场兜底 = 两支改写 + bb_arb（见 9.4 audit 卡）。
- **还缺**：FHBa 真闭合；v2a 自己的端点/接缝重算。
- **预算**：FHBa 收线后 2–3 天。
- **止损**：余量 1.104e-3 若被区间舍入吃掉 ⇒ 先重测再续，不硬凑。
- **判词指针**：§1.6 / §1.11 / DEBTS 行 42。

**`nliCell3QZECFICwt1` —— cell3 二号（状态：**已关闭**（2026-11-26，`4bcbd7ad`；
SORRIED 49→48）。最终形态 = D1=221 箱 DC 证书（`W1DC_*` ×221）+ 10 个组装模块
（`W1DCAssembly<case>` ×9 + final）+ `Assembly.lean` 接线 `nliCell3QZECFICwt1 :=
W1DCAssemblyFinal.wt1_bank`；`#print axioms` = 标准三。**完整历程/得失/经验见战役档案
[`wt1-campaign.md`](wt1-campaign.md)**；PARITY 判 OVER-BAND（原形态 18.28×），
L1 形态实测 6.30×（单车道投影 5.14×；用户明批 B），实测细节见该档案 §4 与
L1 卡 `~/c17_backup/lane_snapshots/holparity-wt1-l1-backfill-w1/PARITY_CARD_wt1_value_L1.md`
（`value-L1-v1`）；**杠杆 ①② 叠加仍 >2×，wt1 不再投入**。）**

> **收线摘要（2026-11-26）**：① 覆盖 = 9 根箱 → 597 树叶 → 173 合并 → **221 证书箱**
> （`allCerts_length = 221`，与 `refine_t2.json` 双向 0 差）；② 证书 = 每箱 152/154 节点
> DC 树（box+point 两遍 + part 通道 + T2 终端），8 条 axioms 标准三；③ 组装 = 9 个
> `case_pos` + `wt1_hcore`/`wt1_bank`，11 条 axioms 标准三；④ 根面 `the_kepler_conjecture_e2e`
> 名字集不变（589 = 585 native + 标准三 + sorryAx，剩余 48 条债）——**单条债关闭改的是
> 债务计数，不是根面公理名字集**。⑤ 主要教训（详见档案 §7）：PARITY CARD 先行、发射成本
> 先量后量产、预飞 gate/replica 同源、证书精度必须与 cover 口径一致、内核归约四纪律、
> 共享事实源、同机多车道纪律（PR-65）。

- **2026-11-24/25 结论汇总（编排者；数字权威在 pq §8 续1523–续1534，本节只做索引与口径钉定）**：
  1. **`h0cutI` 是代码 bug，不是数学**：`wtspec.boot_lits` 硬写 `h0cutI = 1`，而 wt1 的 y4 跨 `2h0 = 2.52` ⇒ 215 条伪失败，且部分"通过"行其实是**高估**（不 sound）。修法 `jetlib.h0cut_iv`（折点 `63/25`：`yhi ≤ 63/25 → {1}`、`ylo ≥ 63/25 → {0}`、否则 `[0,1]`）。修正后 677 行只剩 15 行 faithful 失败（续1523）。
  2. **值括号精度墙**：3 项 matan 直支在 `r ≈ 0.5` 宽 **1.95e−2（2%）**，且**点括号宽不随箱缩小**——细分救不了；51% 的 g 槽落在 `(0.25,1)`。模型侧已由 `LeafKitPrec`（a9/b11 + mirror + u9，落库 `dec5d406`）解决：宽 = `r⁵/11`（比 a5/a7 紧 25.1×），切点 `r ≤ 0.1019`（续1523/1526）。**DC 发射侧改用粗臂，紧支只留给薄区**（见 10）。
  3. **D1 = 684 = 1.105× HOL**：HOL `find_max w` 把 2 个真曲率墙件（`15873/RRLR#0/#1`）细分成 6+3 叶（续1527）。
  4. **覆盖结构已核实**：`tree_nodes.json` 含 9 棵完整分裂树、**`n_cell_false = 0`（无 Δ 剪枝）**，9 个根箱恰好铺满 hcore 矩形 `[2.4635, 2.6508] × [2, 2.4635]²`（15873/15874 铺 y4 < 2.52，其余七棵铺 y4 ≥ 2.52）⇒ **glue = 588 分裂步 + 9 根箱 = 597 = 0.98× HOL(610)**。另：**677 parts 里有 80 个 y4 = 2.52 处的十进制填充薄片**（`parts_of` 切出的 `[2.52, 2.52+ε]`，已被 m4=0 侧覆盖）⇒ 证书单元应取**树节点**（m4 常量），不是 parts（续1533）。
  5. **三种 QInterval 发射形态全部实测超带宽**：per-node 字面链 **289 s/箱**（卡在 `simp only [84 defs]` + `norm_num`，无输出被杀）、整树组合 **36 s/箱 × 173 = 4.1×**。根因是**证明形态**（每条引理都要在结构字面项上展开 15–84 个 def），不是数学（续1529/1531）。
  6. **DC/decide 是唯一实测便宜的形态**：`Empty`（只 import）3.64 s vs `TV`（113 op Taylor 形状值通道 fold + 一条 `decide`）**5.77 s = +2.13 s/decide**，olean 仅 173,872 B；per-op `dAdd/dMul` 3 ms、`dDiv` 17 ms、`matanBr` 0.27–0.39 s。外推 **0.54–0.72× HOL ⇒ PARITY**（续1532）。
  7. **决定：转 DC 路线 + T2-only 体制**——每箱只要 value + first 两通道，**二阶通道与 `matanDD` 整条砍掉**。树节点兄弟对合并 684 → 173；4 个薄箱细分 +10 叶 ⇒ **D1 = 183 = 0.296× HOL(619)**（续1530/1531/1534）。
  8. **合并只能走分裂树兄弟对**（父 = 两子并）⇒ 覆盖是**构造性**的；任意生长（重叠覆盖）会把覆盖证明变成搜索，得不偿失（续1530）。
  9. **Route E 的 DC 层零 soundness 引理**（`Wt1LeafKit.lean` 39 个 `def`、**0 条 theorem**，已 grep 核实）⇒ 那 403 片目前只证明整数数值事实，**还没有任何关于 `w1aF` 的定理**；「Route E 跑完 ≠ wt1 关闭」。它 15,927 箱 / **25.7× D1** 只能作超带宽兜底（需用户明批），不作主线（续1531）。
  10. **粗臂 vs 紧臂的定量边界**：Route E `matanBr` 的臂在 gA/gB 的真实 arg（0.45–0.58）处**点括号宽 4.1e−2**，灵敏度 `∂w1aF/∂mg ≈ 0.0101`（`K2·lf5·WA`，取自 `chain15869.json`）⇒ 值通道 **δ_v ≈ 8.3e−4**；tA/tB/tC（≤0.026）与 gC（4.1–5.5）的臂点括号已够紧（1e−5 / 1e−3 级）。**δ_v 是箱相关的**，决定性判据是**逐箱用粗臂语义算 `fc.lo_coarse − lin > 0`**（在飞）。
  11. **域上真实极小 = +4.5143350968e−5 @ (2.52, 2, 2) 折点本身**（60 dps + iv B&B 认证，见本节的侦察记录）。三个易混口径必须分开：**+4.514e−5 = 函数最小值**；**4.4e−6 = 含折点箱的 T3 松弛量**（值括号宽 + 变差）；**2.75e−4 = 细分叶的 `fc.lo` 下界**（不是值）。续1534 ⑤ 曾误把 2.75e−4 写成最小值，已在该条 ⑧ 出 ERRATA。
  12. **施工状态**：`DCKit.lean` 218 行（`DC` 与 8 个算子**逐字照抄** Route E 保证数值一致 + `DC.mem` 语义 + 8 条 soundness），9 条 axioms 全 ⊆ 标准三，编排者亲编 RC=0 / 2.34 s / olean 484,880 B；`dnorm_mem` 卡在项级 `↑drop` vs `drop` 不匹配（修法已给）。下一步 `dAdd/dSub/dMul/dInv/dDiv_mem` → 粗臂 `matanBr_mem` → `matanD` + DC jet → 183 箱发射 + glue（续1534）。

- **固定 16 盒外证闸已收线（pq §8 续1371）**：16/16 均完成主证和第二实现重放，480/480 对象、pending=0，主/重放各 1,617,824 个完整张量商系数检查；只有 5/16 盒双向聚合上端严格为负。其余 11 盒是独立槽区间合成精确失败，首盒正误差主要来自相关 D4 项，**不是 `w1F2≤0` 点反例**。因此未进入 P1 内核化、三边、Targets 或 Assembly，无 Lean patch。后续需要保留相关性的 D4/槽证书或新的有限路线，不得删掉失败盒/D4 或用采样顶替。编排者复核在快照 `ORCHESTRATOR_CHECK/AUDIT.md`。
- **首盒完整联合 Taylor 已实跑但未闭（pq §8 续1407）**：155节点DAG保留全部D4/D5/D6/SE及共同子式，目标直接为y坐标`ddf(y5,y5)=w1F2`。201条记录=196完整对象+4 domain error+1深度耗尽，200 split、0严格负cell；独立mpmath.iv重放196/196一致。编排者从零复跑并核对除时间外全部确定性字段、双41 SHA。停止来自原版`max_depth=200`和`ddmatan=±0.65`包络，只说明当前Python复刻表示/引擎/首盒UNRESOLVED，不是`w1F2≤0`或原命题反例；没有Lean候选，不扩其余15盒、不预支减债。
- **matan''紧包络已闭首盒外候选（pq §8 续1410）**：积分表示给出matan''>0且严格递减，端点求值即得精确一元包络；20项级数+显式尾界解决零点/负支/相消，闭式与Lean `matanDD`一致。1153条记录形成577个严格负叶，pp=3×569/4×8，零未决；精确体积覆盖、577/577独立重放和3462/3462 matan检查全过，编排者从零重跑并验双72 SHA。该结果只限首盒当前Python表示，不是HOL/Lean形式证明，未扩其余15盒/全P1/Assembly，不预支减债。
- **matan''正支引理已落库，第二盒外候选亦闭合（pq §8 续1417/1421）**：`Wt1MatanDDAnti` 六定理经编排者独立重编、单模块build与6/6公理审计，恰标准三，commit `884bd80d`。选定pp=3宽余量叶`LRLRLRLRL`并导出完整合同，但整盒diff2c、6项second_bounded递归和base200右结合桥未备，故B为LEAN_NOT_READY，不生577 WIP。`cell3-wt1-second-box-w1` 已在不同h0cut分支形成2192叶完整外候选：4383/4383重算、2192/2192第二实现、13152/13152 matan检查、精确体积覆盖全过，编排者独立重跑并验双68 SHA。前两盒证明联合Taylor路线可移植，但未做其余14盒或Lean化。
- **通用二阶底座与三边（pq §8 续1418/1420/1422）**：`taylor-second-bounded-lean-w1` 已落库 `13dee7c8`（10文件1176行）：Diff2C/6 Hessian、WholeBoxJet递归、正支inv/sqrt/matan、QInterval/Base200与wt1全三维C²/D11桥，编排者全模块重编和主池17组标准三审计全过。`SelectedLeafEvidence`尚未构造，单片仍LEAF_NOT_READY，不生577 WIP。`cell3-wt1-edges-w1` 已验收E00/E01/E11外候选：E00由左右导数符号证全域最小在折点，下界4.514331609e−5>4.5e−5，E01/E11下界0.003877895/0.014596426；6分支10叶零未决，编排者从零重跑与65 SHA全过。仅为外候选，三边Lean化/总装未做。
- **P1 原子紧界证书闸已收线（pq §8 续1361）**：配对 Bernstein 保留商相关性，
  9 个 D-slot 硬原子及代表盒全部 24 原子 + 6 个 matan 自变量均获精确有理界；
  编排者独立重放全网格系数后，代表盒 `p0_i0j1k1` 聚合严格为负、pending=0。
  最小 Lean pilot 三定理落库 `3faf2e39`，亲验标准三；但它只消费显式槽界假设，
  未内核化完整原子区间。**这只是一盒外证 + 最小 pilot，不是全 P1 GO**；其余 15 盒、
  matanD/DD 工具、三边与 Assembly 未做，SORRIED −0。旧 √2 括号上端也小于真值的
  健全性错误已排除；kink 重复 SE1 经机器恒等式确认不是笔误。
- **这是什么**：`Assembly.lean:425`；HOL `ineq.hl:1425`「QZECFIC wt1」。
  盒 `[√2,√2]³ × [2hminus,2hplus] × [2,2hminus]²`，`h0cut y4` 单折点参数化；
  要证 `bank_QZECFICwt1`（`PackingAuto21.lean:230`）。兄弟件 wt2A 的机器层
  （`NliBanks19`/`NliBanks20`）已落库，**复用面 90%+**（侦察差异清单见下）。
- **侦察收线（`cell3-wt1-scout-w1`，2026-11-19，快照有全量数字/脚本）**：
  - 数值极小 **+4.5143350968e-5**，位置 **(2.52, 2, 2)——h0cut 折点本身**
    （60 dps，全盒与核域 D 同点收敛；[interval] 认证：**全域 D 正性已由
    iv B&B 全证**（两折点片，92.6k evals/180 s，零未决叶，不依赖采样）；
    面 1D ≥ 4.51287021067e-5；3D 全局下界 ≥ +2.17e-6）。
    census 的 +4.514e-5 数值对、**位置错**（其「内点 y4≈2.534」是抛光停在
    折点右平台；2.534 处真值 2.064e-4）。
  - **y5/y6 全盒严格单调增在 60 dps 下成立**：min ∂w1aF/∂y5 =
    **+0.0030472209238** @ (2·hminus, 2·hminus, 2)（61³ 格 ≈ 22.7 万点 +
    坐标抛光 + 步长 1e-9…1e-25 十三位一致）。census 的 +3.05e-3 复现。
    **与 wt2A 命运不同的结构性原因**：wt1 的 m5/m6 槽系数 =
    1·lfun(y5/2) ∈ [0.1087, 1] 永不过零，而 wt2A 的 m5 = h0cut(y5)·lfun(y5/2)
    在 y5>2.52 整段为零、lfun 过 2.52 变号。标定：本求值器复现 wt2A 已知
    反例 −8.4182757987e-5（12 位），口径与 §1.15 的 BackendM 一致。
  - 折点平滑恒等式精确成立：lfun(1.26) = 0（Fraction），δ(2.52,2,2) =
    8184078/390625 精确有理 ⇒ 折点值是**单点有理证书**（不是内点包围电池）。
  - D4 组合系数 `K2·lfun(y4/2)·h0cut(y4) − 0.008 ≤ 0.06472·0.10865 − 0.008
    = −0.000968 < 0` 全盒一致非正（Fraction 认证；**nb20 勘误**：其 0.06468
    是 K2 的**下**界方向，wt1 需补一条 `K2 < 0.06472` 上界括号小件）。
- **路线（已定型，两条，共享服务件）**：
  - **A「折点 + 单调面」（推荐首发，footprint ~800–1500 行）**：
    ① `NliBanks21` 显式核 + 对偶 + `bank_QZECFICwt1_of_core` 归约
    （nb19 同型，无 /2 步；`nb19_g3_unfold`/`nb19_dih4_pin` 槽系数无关直接复用）；
    ② D 上 ∂w1aF/∂y5, ∂w1aF/∂y6 ≥ 0 两引理（余量 +3.05e-3，比核义务肥
    68 倍——粗 cell 化的导数证书或 atan-free 一阶闭式分片定号均可；
    `Gamma4Deriv1-8`（`c05928f5c`）为先例）；③ 底面两段 1D 单调
    （5000 点采样斜率：左支 d/dy4 ∈ [−0.01923, −0.01187] 恒负、
    右支 ∈ [+0.00275, +0.01189] 恒正；1D 证书便宜）；
    ④ **折点单点有理证书** `4.50e-5 < w1aF (2.52) 2 2`（y4 = 63/25 全有理，
    δ = 8184078/390625、δ4 全有理；`FhbG3posEndpoint`（`20ee1cd5`）生成范式，
    ~200–400 行；真值 4.51434e-5、iv 认证 ≥ 4.51287e-5 ⇒ 目标 4.50e-5 的
    有理括号余量 1.4e-6，对端到端有理夹逼绰绰有余）；
    ⑤ 装配消费 `of_core` ⇒ `#print axioms nliCell3QZECFICwt1` 恰标准三。
  - **B「无导数 cell」兜底（wt2A 62-cell layered3 同款）**：`nb21_wt1_cell`
    （`w2a_cell` 同型），**SE 槽必须用 `nb20_matan_ge_taylor` 的 1−u/3 下界
    而非 `matan ≤ 1`**（后者每盒损 ~2.5e-4 > 4.5e-5 余量，判死）；D4 槽 DU 角
    单边（系数 ≤ −0.000968）；D5/D6 槽 K2_lo·lfun 单边。cell 数按区间 B&B
    叶统计：近折点硬管叶 ~1.2k @ w=1.2e-4（iv 损失口径），Lean per-cell 更锐后
    估 **~10²–10³ cells**——**比 wt2A 的 62 cell 多**（wt1 余量 4.5e-5 比
    wt2A 的 3.0e-3 小 68 倍，cell 数必然更多），但 vacuous 剪除面大
    （wt1 的 D 几乎全盒，eta 守卫壳只在远角薄层）。
    **此口径下路线 B 性价比弱于路线 A**（A 不需要 3D cell）。
- **与 wt2A 的差异清单（施工前必读）**：槽系数 (h0cut y4, 1, 1) vs
  (h0cut y4, h0cut y5, 1)；无 /2；y4 盒上端 2·hplus（不是 √8）；单折点
  （y4=2.52）；极小在折点端点（非底边内点）；K2 上界方向新小件一条。
  其余（h0cut 系/lfun 恒等式/对偶引理/常数括号/Taylor 机）全部直接复用。
- **预算**：路线 A 施工 3–5 车道日（核+对偶+归约 ~1 天；单调面 2 引理
  ~1–2 天，最大不确定项；折点证书 ~0.5–1 天）；路线 B 视 cell 数
  +1–2 天。编译单文件预估 <5 min/文件。
- **止损**：① 路线 A 的 ∂/∂y5、∂/∂y6 引理若 3 轮结构性卡死（这是 A 的
  唯一真风险——现证据为 [sampled]，非形式），转路线 B，不许硬凑；
  ② 折点单点证书的区间算术吃掉 1.4e-6 余量 ⇒ 加括号位数，不许改陈述；
  ③ 任何一步触发「假桩/上游 BLOCKED」按 AGENTS §2 报告，不绕行。
- **施工收线（`cell3-wt1-build-w1`，2026-11-19 车道日 1，判词 BLOCKED-on-cost）**：
  - **数学为真**：D 上 `∂w1aF/∂y5 ≥ 0` 已由区间 B&B **完备证明**
    （2902 证明叶 + 5 vacuous + **0 未决叶**）；侦察 min +3.0472209e-3 复现一致。
  - **堵点纯在 Lean 化成本**：证书实测需 **2902 cell**（卡的「粗 cell /
    atan-free 闭式」估计不成立——corner-mono 派生原子任何尺度过不了
    单调认证；centered 兜底后斜率 1.0/w）⇒ ≈2,900 个 cell 实例 ≈
    **10⁵ 行**，超预算两个数量级。三段卡点史（naive → centered →
    corner-mono 各一轮结构性卡死）后按止损条款收线呈裁。
  - **路线 B 同损失模型实测更差**（余量小 68 倍 ⇒ 叶数 ~68³ 倍）——
    卡的 cell 兜底不成立。
  - **已落库资产 `NliBanks21`**（`e8d58205`，397 行，16 声明全标准三）：
    核显式化 + **三槽向量 Δ 对称恒等**（`nb21_dlt_eq/perm`）+ **Δ 三向
    非增代数恒等**（`(x5−x5')·(16−(x4−4)(x6−4)−2(x5+x5'))` 型——
    单调 walk 全程留 D、eta/δ=0 曲面零特殊处理）+
    `bank_QZECFICwt1_of_core` 完整归约。
  - **数字修正**：折点证书装配下界 **4.509910066e-5**（margin
    +1.0457e-7，Fraction 精确）——6 位 nb18/nb20 常数括号吃光余量，
    **必须 8 位级 π = 4(atan½+atan⅓) + sol0 链**（字面量已生成于快照
    `work/kink_lean_pieces.txt`，Lean 化估 400–600 行未施工）；
    **K2 勘误：路线 A 不需要新 `K2 < 0.06472` 件**（nb20 的 0.06476
    已够任何消费点；卡的 ⑤ 是路线 B 件）。
  - **Assembly 接线**：`Assembly.lean:431` sorry 原样未动（诚实收线）；
    接线点已备好（`bank_QZECFICwt1_of_core` + import + 1 行 body），
    只等 hcore 证书。
  - **呈裁三选项**：(a) 机器生成 cell 电池（585-shard 式政策件，~29
    shard / ~9 万行 / 串行编译 8–15 h，**需明批**）；(b) **二阶塔**——
    实测 ∂²F/∂y5² ∈ [−0.068, −0.036] 恒负、∂²F/∂y4∂y5 切片余量
    +0.0056，M5 可折叠为「3D 凹性 + 2D 切片 + 1D 边曲线 + 1 角点」，
    先修二阶因式化原子表（1–2 车道日）有望把叶数压到 **10¹–10²**；
    (c) 挂起等更优证书。快照 `cell3-wt1-build-w1/`（DELIVERY/Evidence +
    work/ 17 脚本 + 6 份 B&B 日志）。
  - **选项 (b) 裁决（2026-11-19 `cell3-wt1-tower-scout-w1` 收线 GO，用户批
    「Wt1 b 侦察启动」）——二阶塔路线 A′ 成立，工单级规格在 SCOUT.md**：
    ① **原子表（成败关键）过线**：干净 level-2 形（无 1/Δ 奇异、无
    matan‴）18 原子，FD 交叉验证 ≤1.5e-5；6 个 `_A` 原子全是**平方**
    （符号由形式定）；6 槽符号确定全盒 corner-mono，D4 权重消费已落库
    `nb20_k2_upper`（≤ −0.00097 < 0）；P1 收口 `∂²F/∂y5² ≤ −0.0071 < 0`
    （4× 余量）；8-角 ℚ(√2) 顶点证书演示 [exact] 全 PASS。
    ② **塔定案（A′）**：全盒凹性 ×2 + 对称引理 ⇒ `F ≥ min{E00,E01,
    E10,E11}` 4 棱——无 Δ=0 曲面件、无 KEY LEMMA A 依赖、全矩形域；
    全局最小 = 折点值 `F(2.52,2,2) = 4.5143e-5`（④ 字面量 kink_
    lean_pieces.txt **直接复用**）。**证书总数 ≈ 50–60 件（10¹–10² 达标，
    对比路线 A 的 2,902 叶）**；上车道「导数角 +3.0462e-3 与 ④ 混称」
    勘误（A′ 不需要导数角证书）。
    ③ **Lean 件预算**：直接消费 of_core / concaveOn 桥 / nb20 K1/K2 /
    g4s_quad_deriv / ④ 字面量；新件 = 对称引理 ~150–220 行 +
    matan 三阶括号 kit ~540–1,050（最重，log 支 HasDerivAt）+
    y5-切片导数链 ~500–850 + P1 证书层（生成器 ≈13–19k 行 / 手写
    ≈5.5–7k）+ 棱/点证书 ~1.4–2.7k + 接线 ~200–400 ⇒ **手写合计
    ≈4–5.5k 行 + P1 生成块**。风险主项：mono 义务目前 [sampled]，
    level-3 符号证明是最大未量化劳动（退路 = 子盒顶点证书，预算 ×2–3
    仍达标）。快照 `~/c17_backup/lane_snapshots/cell3-wt1-tower-scout-w1/`
    （SCOUT.md + work/ 16 脚本 + atoms2.pkl）。
- **判词指针**：快照 `cell3-wt1-scout-w1/`（SCOUT.md 全量数字+方法标注 /
  work/ 可复现脚本 11 件）/ 施工快照 `cell3-wt1-build-w1/` / 旧口径 §1.9
  （含 ERRATA）/ §1.15（wt2A 对照）/ DEBTS 行 3 / FARM_PLAN §4 N2。
- **还缺**：wt1 核显式化（未动笔）+ 单调性重测 + cell 方案定型。
- **预算**：侦察 0.5–1 天 + 施工 5–8 车道日（FARM_PLAN §4 N2 口径）。
- **止损**：+4.514e-5 的余量 3 轮内收不进区间算术 ⇒ 转农场兜底并记档
  （FARM_PLAN §4 N2 同款止损）。
- **判词指针**：§1.9（含 ERRATA）/ §1.15 / DEBTS 行 3 / FARM_PLAN §4 N2。

**`nliOx3q1h` —— S2a→S2b→S5（状态：`ox3q1h-s2ba-vertex-w1` **PAUSED／暂不采用**；`chainidx2-y4-sign-cert-w1` BUDGET_EXHAUSTED（pq §8 续1397 口径勘误）；`chainidx2-hol-path-w1` 已收线 NO-GO（pq §8 续1391）；`ox3q1h-c2-joint-taylor-w1` 已收线 UNRESOLVED（parser 运行时阻塞，pq §8 续1395）；`ox3q1h-c2-hol-faithful-w1` outer58 HOL闭合；`c2-outer58-lean-prep-w1` Lean前置合同已验收 `PASS_LEAN_NOT_READY`（pq §8 续1405）+ `hol-taylor-theorem-map-w1` 定理图已交付（pq §8 续1401）；旧 S2a 代表仍 BLOCKED，共享 kit `2b521ae0`；**P0 重发已闭**（2026-11-20 `ox3q1h-p0-split-w1`）：39,792→**3,524 点** −91.1% 缺口闭合率 100%、5,516 非顶点 (行,格点) 对 margin 全正 [exact Fraction] 全局 min **+1.32e-3**、19 split 合取全可行（min +1.41e-5）、184/184 角点电池从 [sampled] 升 [exact] 复证；S2a 槽件 **1,159 件逐件枚举就绪**（13 mono 槽全有回退档）、S2b 批产表就绪（现式 2.36M 行 / G4CORNER 压缩式 0.39–0.88M 行）；SCOUT 勘误 4 条入档（mono 13/19 非 12/19 等，详见快照 DELIVERY §ERRATA）；**S2a/y4 精确符号证书待闭；S2b 当前量产方案暂不采用**）**

- **S2a 代表定标收线（pq §8 续1380）**：`chain_idx2` 的整盒二阶导符号证书未闭，S2a 0/1,159。原始 N/D 900 s 超时、共享原子上界 +181050.6515、保留商式 N·D 上界 +6.68e98，均不能作证且不是命题反例。第二代表件、P0 安装、mono、def 重发、S2b/S5 未做。已落库 `2b521ae0`：`Ox3q1hS2aConsumerKit`（开区间二阶导/移位凹性桥）与 `Ox3q1hS2aDomainKit`（宽盒/`deltaY>0`/update 域），编排者独立重编与 import 审计 **7/7 标准三**。后续必须先闭一件 `chain_idx2` 的精确符号包络。
- **S2b-a 当前量产方案暂停且不采用（pq §8 续1384）**：代表批通过后展开的逐点高精度有理数证书在源码、编译内存、时间和 olean 上都过重；用户明确暂停并不采用现有 patch。完成量、成本和审计口径只以 pq 与快照 `ox3q1h-s2ba-vertex-w1/PAUSED.md` 为准；未由编排者独立重编、未落库、未减债。重启须先换更小的共享证书表示，不直接续跑剩余批次。
- **chain_idx2/y4 自设预算耗尽（pq §8 续1397 口径勘误）**：双实现公式校验通过，但自设16 cell×4角=64单位预算内的精确上界仍为正；最终21项独立重放齐全、pending=0，没有 Lean 新证或顶层减债。**16×4不是HOL约束，只能判该预算内未闭，不得判当前数学路线或原命题失败，也不得把64当禁止线。**`chainidx2-hol-path-w1` 的NO-GO仅限于“直接转移y4凹性结构”：原版证明整个 `c2_mfuna>0`，二阶导只用于联合 Taylor 误差；不得把它扩张解释为直接HOL正性路线不可行（pq §8 续1391/1396）。
- **HOL 直接正性 pilot 设计 ERRATA（pq §8 续1395/1396）**：outer≤64叶、两轮parser修正、3600s rerun均为编排者自设，不是HOL约束；outer 58 开工前已知84叶，64闸门属于无效验收设计。实际只发生运行时阻塞，HOL rerun=0、真实inner path/pp未恢复，直接联合Taylor数学路线未真正测试，不得据此判否。新 `ox3q1h-c2-hol-faithful-w1` 从fat1已验兼容层开始，按原版pp/eps/max_depth/剖分与全部真实叶复现；资源问题只记PAUSE_COST/UNRESOLVED，不冒充数学失败。
- **outer58 的 HOL 联合 Taylor 已闭合（pq §8 续1402）**：忠实复现得到真实84叶/83glue，实际pp与hash完整导出；编排者独立84叶重放确认原生精确负上界全等，C++第二实现为12 PASS/72 OPEN，未冒充双实现全闭。当前只覆盖outer58，其余69个outer和六个Lean外包薄壳未决；PhaseD独占期间未启动Lean。
- **outer58 Lean前置合同已验收，但不是Lean施工GO（pq §8 续1405）**：`c2-outer58-lean-prep-w1` 交付14步恒等桥、418事件/167节点、100行需求、完整21项Hessian和首叶真实合同，编排者64项检查及双26 SHA全过。outer必需90行中仅4项可直接复用，另45项需适配、41项缺失；通用`diff2c/second_bounded`、全盒Hessian、IF200/右结合和正式pp闭包未备，因此状态是 `PASS_LEAN_NOT_READY`，不是量产就绪。首叶搜索/重放pp=6与正式pp=3不得混用；84/83覆盖只是合同，不是Lean证明。零Lean/patch/减债，其余69 outer和六薄壳仍未覆盖。
- **这是什么**：`Assembly.lean:1904`；陈述本体 `ox3q1hP25`
  （`PackingAuto25.lean:94`，2026-11-06 DEF-FIX 显式化为 **230 条非线性不等式
  合取** = `ineqdata3q1h.hl` 46 record × 5 支）。这是 quarter case 的证书
  不等式库；**纯证书债**（无语句级缺口）。
- **结构**：230 = 46 条线性合取（全部可 `linarith`，最小余量 1.416e-7）+
  184 条 γ4 合取（最小余量 3.0205e-4）；按 **48 个 y-盒**联合处理——
  **不能**拆成独立的 `γ4≥G` 与 `dihY≥D`（γ4 在 18/48 盒为负、dihY 在 25/48
  盒为假，§1.4）。
- **依赖已落库**：S1 `Ox3q1hLin46`（`930d0dd1`）；S2 骨架 `6fc8db4b` /
  `bc6265b4` / `ce9174b4`；S3 链 184（`062c1799`/`df42274f`/`e18cd427`/
  `6730ea89`）；S4 gates 230（`2779a9da`，10,627 行）；S4.5 splits
  （`8d6b04a8`）；S2a 试点（`cec2264f` / `b3df5dc8`）；S2b Batch1（`8326ca5e`，
  42,882 行/1,672 定理）；SF 111 盒前提（`b11c1627`，14 文件 +1,101/−596，
  387 处）。清单见 `handoff-2026-11-18.md` §3.1。
- **还缺**：① S2a margin″ 装配（48 盒 × 6 槽 ≈ 288 槽的 `|f″| ≤ K` 双侧
  包络，试点已完 1 盒 y4）；② S2b 其余批（48 盒剩余角点 bank：~976 去重点
  ≈ 61 个 16-角点文件 ≈ 67 万行生成，或届时重估 Bernstein 化）；③ S5 接线
  （230 分量 `⟨…⟩` 逐位 + Assembly 替换）。
- **预算**：S2a 剩余 20–80 lean-h（EST）；S2b 生成零 lean、编译 ~2–3 h；
  S5 接线 ~240 行；合计 1–2 周墙钟；**0 农场**。
- **止损**：单轮 >15 min 编译失败触发「sorry 探针策略」（先出类型全绿版
  再分批装回）；两条 3 轮卡死即按 §7 交班。
- **判词指针**：§1.4 / handoff-2026-11-18 §3.2 / DEBTS 行 15 /
  FARM_PLAN §4 N4。

**TerminalV11 的 3 条纯数学支 —— 可启动但不减 SORRIED（合取债的一部分）**

- **这是什么**：`nliMainNonlinearTerminalV11`（全债卡见 9.4）109 支合取中
  的三条 MATH 支（§1.9 census 路由 3 条）：两条 num1 顶点极小
  （**+52.512319 / +11.734635**）+ 一条 645 slab deltaY（**−0.46104538**），
  全部精确有理。
- **路线**：「multiaffine + 单变量凹 ⇒ 64 顶点枚举」即完整证明；1 天级。
- **价值**：合取债去 3 支（**不单独减 SORRIED**）；完整闭合仍需 85 农场支 +
  补粘 + 21 支进锥。
- **判词指针**：§1.9 / DEBTS 行 45 / FARM_PLAN §2.2。

### 9.3 等解冻 / 等裁决

**LP 三债共享一张叶表（状态：等解冻 ④ LP 证书层 + ⑤ 磁盘/算力）**

- **共享背景**：LP（线性规划）证书层背后是 **43,078 条终端记录**
  （root 19,237 + easy 4,403 + hard 19,438），其中 **189 条 infeasible 已闭**
  （`LPLeafInfeas00` 零 sorry + 189 个 Farkas 模块），实际待证 =
  **42,889 条 bound 叶**。每叶 = 一张 LP 对偶证书（对偶向量 + 弱对偶检查 +
  `by decide`），机制已在用，不要重新发明 checker（pq §0.1）。单叶定标：
  生成 + 编译/内核 794.8 CPU·h/120 叶（lp-pilot-w1）；批量 20 叶安全上限
  19.3 GB；**磁盘是硬墙**：olean 0.70–0.95 TB（中心 0.83）。**packed b2
  格式已验证**（§6.3）：单叶 olean 395,784 B（≈49×）、wall 1.06×、六输出
  逐字节一致 ⇒ 若车队化，全量磁盘有望从 0.83 TB 降到 ~17 GB 量级
  （**外推 EST**；pq §1 明言不按单叶倍数外推、不车队化）。
- **`nliLpIneqs`**（`Assembly.lean:1944`）：`LpIneqs = AllCertified
  idsLpIneqs`，127 条 LP 域不等式（HOL `the_main_statement.hl:29-45` 清单）。
  域覆盖已真证（`lpIneqs_domain_covered`：`False` 回落不可达，无 else-True
  退化）。闭合 = 42,889 bound 叶表 + 总装配。锥外孪生 `nliLpIneqsIds`
  （127/127）是**真债**（§1.1），别当 VACUOUS 除名。判词：§6 / §6.3 /
  DEBTS 行 48。
- **hLP `lpArchiveCertificatesDebt`**（`Assembly.lean:7114`）：陈述 = 「给定
  `LpIneqs` 与 `lp_main_estimate` 两个前提，对每张 archive 图证反例不存在
  （`¬Contravening V`）」。逻辑桥已就位（前提消费形），**不产生额外农场
  成本**——它消费的就是上面同一张 42,889 叶表 + `lp_main_estimate`（后者是
  TerminalV11 消费链的出口，`LocalAuto16.lean:505`）。所以 hLP 是 LP 链最后
  一环：`nliLpIneqs` 闭 + main estimate 在位后只剩逐叶装配。判词：§6 /
  DEBTS 行 46 / FARM_PLAN F4。
- **`nliKcblrqcIneqDef`**（`Assembly.lean:2003`）：`KcblrqcIneqDef`
  （HOL `tame_lemmas-compiled.hl:34-46`，28 条折算）的**四条合取**：
  ① `azimDart` 上下界（按面基数分档：三边面 0.852 < azim < 1.893、多边面
  azim > 1.15）——按 Lean 陈述（`TameLp.lean:516`）这是**唯一不带
  `lp_main_estimate` 前提的合取项**，可走纯数值矛盾先单独收；②③④ 都带
  `lp_main_estimate` 前提 ⇒ 等 LP 表。**口径注**：DEBTS 行 47 把无 LP 件记作
  「#2」，与 Lean 合取序不一致（待核），但「有一件无 LP 依赖、可先收」两边
  一致。注意：只收 ① **不减 SORRIED**（合取债），价值是去风险。锥外
  `nliKcblrqcIneqDefIds`（28/28）同样是真债（§1.1）。判词：§1.1 / §1.7
  （LP-GATED 2）/ DEBTS 行 47。
- **预算（三债同批 = FARM_PLAN F4）**：42,889 叶，中心 **845 CPU·h**
  （区间 795–900，lp-pilot 定标）；磁盘 0.83–0.95 TB 硬墙（或 packed 后
  ~17 GB 量级，EST）；2 lean × 10 叶批 ≈ 7.8 天本地长跑或农场窗口。
  **止损**：磁盘无第二卷且已用 >0.95 TB ⇒ 停；单批 >20 叶（19.3 GB）⇒ 强制
  拆批；`LPLeaf` olean 单叶 >25 MB ⇒ 停。

**`nliCell3QZECFICwt0` —— 历史 route R 路线卡（2026-11-27 起暂停；现行状态见 §10）**

> 以下五件套是 2026-11-19 的路线设计与资产记录，不是当前派单。后续实际转向 HOL 原版复刻；
> route R 的 R1 未闭合，R4/R2 仅留下辅助资产。暂停状态与二阶 kit 证据见 §10。

- **这是什么**：`Assembly.lean:406`；HOL `ineq.hl:1372`。盒
  `[1,1]³ × [2.01,2hminus] × [2,2hminus]²`（前三维钉死），结论
  `bank_QZECFICwt0`（裸正性 `0 < pc3`，核 = `NliBanks18.pc3`，NB18:414）。
- **旧判词勘正（2026-11-19 `cell3-wt0-scout-w1`）**：11-17 判「三轴导数
  变号 ⇒ 角点模板不可用 + log 项 ⇒ 规则堵」两项均需修正：
  ① **数值面**：全局极小 **+1.7827835116391709e-4 恰在有理角点
  (2.01,2,2)**（census +1.783e-4 数值/位置双复现）；三轴变号属实但
  **全部结构化在远端三面墙**（∂/∂y4<0 ⊂ {y4≥2.3501}×{y5,y6≤2.3708} 等，
  循环对称），墙内 min ≥ **2.753486e-3 = 极小的 15.4 倍**；角点邻域
  [2.01,2.30]³ 三轴全单调（余量 +2.82e-3，槽导数分解 K1|SE|−K2|DH|
  的 10× 抵消 = nb18 同款括号游戏）。「角点模板」复活为
  「**单调核 + 有理角点证书 + 单墙**」。
  ② **规则面**：log 支只在 δ<0 帽（**0.02% 体积**、帽 min +0.0164 =
  92 倍余量），matan 负实参 |t| ≤ 4.5e-2 ≪ 1，Taylor 面
  `1−t/3 ≤ matan t` **在 log 支同样成立**；负底（sqrt/log 底非正）盒上
  **从不出现**（δ4/a/ups/lfun 恒正）。手工 log 规则 kit ≈ 100–200 行
  （atanh 正项级数），不是拦路虎。
- **银行义务已 iv 认证**：全盒 `0 < pc3` 由区间 B&B 直接证明
  （θ=0，**38,011 proven / 0 pending，306 s**；快照
  `cell3-wt0-scout-w1/work/bb_wt0.py`）——债为真不依赖采样。
  纯路线 a（三轴单调直搬）定量判死：反例点 ∂/∂y4 = −9.429e-3 @
  (2hminus,2,2) 在案；纯路线 b（裸 iv cell 农场）38,011 叶不可手写，
  仅作③农场口径叶数下界。
- **推荐路线 R（五件套，可启动）**：R1 核 [2.01,2.30]³ 三轴单调
  （nb18 §6–§8 同型括号链，800–1,200 行）；R2 角点 (201/100,2,2)
  有理证书（槽值全 Q(√2)/Q 已符号重构验证，4 个 atan 支 matan 点括号，
  300–500 行）；R3 单墙盒 [2.30,2hminus]×[2,2hminus]²（y5/y6 墙由
  已落库 `nb18_cycle` 免费转移；两方案：嵌套单调子盒 600–1,500 行 /
  wt2A 式 cell 表 ~60–150 cell × ~120 行）；R4 log 支 kit 100–200 行；
  R5 装配 ~150 行。**总 footprint ~2,000（乐观）– ~21,000（悲观）行，
  单车道 1–3 周**。施工次序 **R4→R2→R1→R3→R5**；R2+R4 一周内可出
  首个真件闸。
- **预算**：R1 2–4 天、R2 2–4 天、R3-方案i 3–5 天 / 方案ii 生成器
  2–3 天 + 量产 1–2 天、R4+R5 1–2 天。**止损**：R1 括号链 3 轮结构性
  卡死 → 降核 [2.01,2.25]³（余量 +5.66e-3）把薄层划给墙；R3-方案i
  子盒数超 ~10 → 转方案 ii cell 表。
- **与③解冻的关系**：不冲突、可先行。本重测顺带产出 EMIT-EXT 的
  **精确验收规格**：只需 matan 负支 log 规则（t ∈ [−0.046, 0)，atanh
  ≤24 项级数余项 ≤1e-15），**无需负底规则**；分支面单张
  （δ=0 ⟺ eta²=2），跨面盒双支 hull 即 sound。③若解冻，R3 的 cell
  表可改机器发射（叶数档 1–2 万，比 IXPOTPA 便宜两个量级），但
  R1/R2 两路线下都要手写。
- **判词指针**：§1.3 / §1.9 补测行勘正（wt0 条）/ DEBTS 行 49 /
  FARM_PLAN §2.1 / 快照 `~/c17_backup/lane_snapshots/cell3-wt0-scout-w1/`
  （SCOUT.md 全数字 + wt0_card.md + work/ 14 件可复现脚本，60 dps
  求值器 19 项标定阀门全 PASS）。

**`nliCell3QZECFICwt0sqrt8`（sqrt8）—— 已闭合落库 `8c7dfc34`（2026-11-20；10-cell 首选路线施工演进为 26-cell perSlot+prodMin 终态 = `w2a_cell` 严格孪生（S0 回退链末端），精确有理 margin 最小 +2.6398e-4；编排者亲编 RC=0/error 0 + 11 定理 `#print axioms` 全恰标准三 + `#check s8_bank : bank_QZECFICwt0sqrt8`；Assembly `1a-3/7` 槽接线；K_SORRIED 51→50，根面 589 不变池后补验）**

- **这是什么**：`Assembly.lean:419`；HOL `ineq.hl:1406`。盒
  `[1,1]³ × [2hplus,√8] × [2,2hminus]²`；第二析取支
  `eta_y y4 y5 y6 ^ 2 > 2`。角点余量 **+3.745e-3**。
- **ERRATA（2026-11-19 双侦察独立同源：`cell3-sqrt8-sa-math-w1` +
  `cell3-sqrt8-reeval-w1`）**：本卡原「判死」依据
  （a-矩形损失 0.0293 = 8×余量 ⇒ 需 125–512 cell，math5-w4 route_map §9）
  **公式失准**——根因已精确定位：§9.1「纠错后 a-公式」**term4 转录错**
  （第六槽抄成字面量 2；正确 term4 = √x3·x1/2，不存在 `(…+2−y6²)` 项；
  角点 y5=y6=2 时两形式同值，故角点自检漏检）。以已落库已证的
  `NliBanks20` 规范形（`ea4X/ea5X/ea6X` + `sol_euler4/5/6_eq`）为准：
  诚实全盒超额 **0.00552–0.00586 ≈ 1.5–1.6×余量**（S·a 侦察 1.5× /
  重估侦察 1.57×，独立复算同源）；朴素均匀链 −0.0182 的主要损失在
  dih/lfun 侧（lfun 系数三重损失 ≈0.016），不在 a-侧。「必须 125–512
  cell」「matan 括弧全不可达」两条均不成立；**生成器范式实测 38–67 cell
  即可收线**（区间 B&B @ τ=2e-4：38 自适应叶 / 67 wt2A 同款 y6-分层
  矩形设计 / 236 朴素网格）。math5-w4 §12 的四条 eta⟺δ 对偶基石**仍全部
  有效**、已在库。注意：朴素**逐项矩形链本身仍判死**（同格 (3,10,10)
  下 product-of-mins −0.000739 ✗），死因改写为「不共享折点、不按单调
  组合」。
- **已认证的硬事实（重估侦察 [interval]，比 cell 数更硬）**：
  ① **D = {δT ≥ 0} 上全域 `0 < c3Main` 已认证**（iv B&B 6,311 叶零未决、
  22 s；真极小 = 角点 **+3.7446884e-3**，与已证 `nb11_c3_corner_pos`
  8 位对齐）；② **route-A 三坐标偏导全盒为正**（min +5.00e-3 / +5.91e-3
  / +5.91e-3，B&B 117/125/126 叶）——旧 probe 的 ∂/∂y5 负点
  (2.6508, **2.6**, 2) 在盒外，「导数证不可用」的输入失效；但导数是
  抵消敏感和（±0.02 分量净 +0.006），~370 导数符号 cell 贵于值 cell
  电池 ⇒ route-A 降为回退不作首选；③ sharper matan 界（S1 37 / S2 34）
  只省 ≤10%，不值新增引理——杠杆是 vacuous/自适应分级。
- **最优解（可启动）**：**antitone-角点组合 + 10-cell 共享 y4 电池**
  （`w2a_cell` 孪生范式）：三条 box 级反单调引理（δ 三向 / lfun·D5·D6 /
  Σ1/a）按**角点组合**保留相关性——同格从 −0.000739 转 **+0.000940**；
  10 cell 全部 **y4 零分割**（折点仅 y5/y6 的 6 层二进有理分割），
  y5↔y6 对称后 **8 cell**；60 dps 证书最小余量 **+4.7758e-4**、
  有理化后 **+4.7757e-4**（有理化总代价 1e-8）；逐 cell 28³ 精扫
  soundness 0 违反。关键代数巧合：y4h=√8 时 δ(hi) = −2(8−B−C)² ≤ 0
  恒成立 ⇒ dih 括弧只需 `matan ≥ 1`（负支），完全不需要 1−t/3 形。
- **引理清单（SCOUT §4，全部装配件已落库或属已验证范式）**：
  L1 δ 反单调 ×3（仿 `dlt_anti_a` NliBanks20:509 因式分解）；L2 a_i
  逐坐标单调 ×12（机械）；L3 t5 反单调（L1+分母单调）；L4 matan 库
  （`≤1` 已落库 `nb20_matan_le_one`；`≥1` 负支 ~15 行；单调已落库
  NliBanks13 `matanDeriv`；**新增** 2-项 Taylor 上括弧 ~40 行——最紧
  cell T ≤ 0.0166，括弧只吃 6e-9）；L5 `lfun·D5` 反单调 ~30 行；
  L6 cell 主引理（`w2a_cell` 孪生，margin norm_num）；L7 `cell_vacuous`
  范式直接复用（NliBanks20:1294）；L8 y5↔y6 对称 ~20 行（cell 10→8）。
  装配：`nb11_c3_unfold`（已落库）+ `nb18_s8_eta_dlt_neg`（已落库、
  private 转 public 或复证 ~30 行——**已知小缺口**）+ by_cases 分派；
  接线 `Assembly:419`。
- **预算（双侦察施工资格表）**：**首选 S·a 10-cell**（8–10 cell、新引理
  L1–L5/L8 ~300–400 行、总 ~700–1000 行、编译 <5 min、**~1–1.5 车道日**）；
  **保守备胎 S0-67**（wt2A 同款 y6-分层矩形设计、δ-anti 链 + of_core 头 +
  s8_cell ~500 行机器层、~10–14k 生成 + ~900 机器层、编译 11–34 min 串行、
  **~1.5–3 车道日**；sqrt8 核是 `w2a_cell` 严格子集：无 /2、无 d4/DU/
  m4/m5/h0cut）。**无需**：certtm、③解冻、125–512 cell。
- **回退链（双侦察并单后；2026-11-19 施工实测改选）**：~~matanJoint-10
  （+4.8e-4，主案）~~ **施工证伪（cell3-sqrt8-build-w1 构造期抓到）**：
  matan 全域**递减**（matan(0)=1 > matan(1)=π/4）⇒ 左支 v₅ 反单调时
  matan 因子**递增**、L5「三反单调之积」**不 per-factor 成立**（数值真性
  依赖 S/D 跨侧抵消，Lean 不可机械）；perSlot-24 的 antiHi D-界同依赖 L5
  ⇒ **实际采用链条末端 S0（perSlot+prodMin）= `w2a_cell` 严格孪生**，每因子
  方向独立成立、零新数学、零陈述改动 → sumAnti-12（需 sum-antitone
  难件）→ route-A ~370 导数符号 cell。**施工实测（停泊态，等池恢复收尾）**：
  30 叶覆盖全盒（0 缺口）、对称后 26 实例**全编译 PASS**、精确有理 margin
  最小 **+2.6398e-4**（Fraction 逐 cell）、逐 cell 22³ soundness 0 违反、
  静态扫描全清；NliSqrt8.lean 4,058 行就绪，欠 round-8 复跑（池事故停泊）
  + 闸（预期：s8_bank 恰标准三、根面仍 589 逐条同集、K_SORRIED 51→50）。
- **③包处置**：sqrt8 **移出③解冻包**（双侦察一致：其解冻唯一动机
  「不可写」已灭；即便解冻，certtm 的工程+信任面成本也高于 10-cell 纯
  Lean 电池）。③包剩余内容 = wt0 log 规则 + IXPOTPA mixed-tm 两债。
- **判词指针**：§1.2 / §1.9 / DEBTS 行 50 / FARM_PLAN §2.2 /
  `~/c17_backup/lane_snapshots/cell3-sqrt8-sa-math-w1/SCOUT.md` +
  `~/c17_backup/lane_snapshots/cell3-sqrt8-reeval-w1/SCOUT.md`
  （含 `sqrt8_card.md` 合入本卡、`work/` 可复现脚本与 B&B 日志）。

**`nliRestIXPOTPA` —— 单调角点归约被证前闸精确否决（状态：NUMERICAL_ONLY；原定理未反证；旧施工 GO 撤回，pq §8 续1351）**

- **决定性反例**：A=(247/100,239/100,2,√8,2,2)、B=(247/100,12/5,2,√8,2,2)
  均在真盒与 F3∩F4，eta 失效由 Fraction 精确比较确认，且不在折点。两种表达式区间实现
  均给 margin(A)>0、margin(B)>0，且 margin(A)−margin(B)>0；故 γ23 随 y2 增大严格下降。
  两点 γ23 支本身成立，所以被否决的只是单调归约，**不是 bank_IXPOTPA 的反例**。
- **编排者独立验收**：快照 replay PASS；核对 Lean `gamma23Full8X/gamma3X/dihY` 后，
  另以原生高精度 atan 第三求值复得 A−B=0.0000452772840089955173272708520945889…>0。
  完整外证仍为 **0% / pending=1（全盒）**，未启动 Lean pilot，无公理输出、无 patch、SORRIED −0。
- **这是什么**：`Assembly.lean:1408`；HOL `ineq.hl:1265`。**全债最宽盒**
  （DEBTS 实测 w=2.372）：`[2hminus,2hplus] × [2,2hminus]² × [√8,4hminus] ×
  [2,2hminus]²`。poly 析取支网格最小 −519.9，真最小 +0.05–0.17（在另一支）。
- **ERRATA（2026-11-19 `ixpotpa-arch-w1`，PR-47 再中）**：「自相似无限阶梯」
  判词失准——非自相似、非尺度不变。真结构 = eta 支零面是**单调下集边界**；
  伪象 = 朴素 IA wrap 实测 **≈2340·w**（六次单项式依赖）对着边界处 margin→0
  永不可判 ⇒ 幻觉出 ~1e-6 宽细胞需求 ⇒ 3M+ 叶。与 BLOCKED.md 的 ±0.27–1.08
  wrap、15–21 栈全部定量对上。旧「区间不终止」观察本身仍真（朴素 IA 确实
  不终止），死因改写。
- **考古问答（AGENTS §8 纪律）**：HOL 原版**没有数学分解**——它走
  2h0=2.52 切 y1 消 h0cut ite → Xconvert 转 x 空间 → **61 片自适应分割**
  （33+28）→ Solovyev 形式化区间算术，重放合计 **163,524 s = 45.4 CPU·h**（azure 61 条
  Time 行求和；**ERRATA 2026-11-20 hol-cost-gap-census-w1 §9.6 + 编排者复跑**：旧记
  「163.36 s」系千秒误标秒，量级差 ~10³；61 片、单调塌缩同构等判读不受影响）。能终止的关键 = `allow_derivatives=true` 的**单调性维数
  塌缩**（bb_arb 没有的东西）——原版从不盲细分，先做单调变量端点代入；
  其分割树与我们独立推出的 eta 下集边界**完全同构**（考古与数学双向印证）。
  Isabelle 侧只有 tame 枚举部，非线性部不在仓内，无可考古对象。
- **仍成立的精确事实**：eta126² 三坐标偏导的代数因式与有理严格正下界成立，
  故 eta 逐坐标严格增、失效集为下集；共享角 `(63/25,2,2,√8,2,2)` 的 margin 严格为正。
  但共享角已不再具备全域最差角资格，不能推出 `F3∩F4` 上 γ23 恒正。
- **旧侦察 ERRATA**：192k/37,316/30,000 等采样均未给完整证书；γ23 单调方向集和
  两半共享最差角归约现已由 A/B 精确反例否决。旧 `battery_threshold.py:45-46` 在
  宽度/深度上限未经高角验证便强制归 F3，故 42+102=144 叶不构成零 pending 电池。
  全盒 `d3∨d4∨γ23`、F3∩F4 上 γ23 恒正、有限完整值证书和全部 Lean 工作均未决。
  后续只能另做非单调值证书或新的可证细分归约，不按旧 SCOUT F7/F8/L-G1..G5 量产。
- **③包处置**：旧「IXPOTPA 分解路线 GO ⇒ ③整体清空」判断撤回；③、农场和
  mixed-tm 均保持 hold，不因本次反例自动解冻或改开另一条量产路线。原 HOL 61 片
  形式化路线不受此辅助命题反例质疑。
- **止损**：停用旧 SCOUT §5 的施工 GO；任何重启先过新的完整外证零 pending +
  独立重放闸。朴素 dyadic 分割禁用（自爆栈教训），未自动续派新 agent。
- **判词指针**：pq §8 续1351 / 快照 `~/c17_backup/lane_snapshots/ixpotpa-cert-gate-w1/`
  （双区间实现、精确 eta 证据、反例与 replay）；历史侦察
  `~/c17_backup/lane_snapshots/ixpotpa-arch-w1/` 仅作考古与反例复核入口。

**`nliTskWKGUESBsym` —— 数学归约 GO + 成本重标定（状态：主路 F2b ~1,045 CPU·h 维持参考；旁路经 sym-face-math-w1 实测重标为 700–2,200 CPU·h 平价或更差，「15–25 CPU·h」判废；2026-11-20 `sym-face-math-w1` 收线）**：① **var_lt 数据债已修复**（4 case 修后生成器重发，AFTER==bank 逐位、BEFORE==bank 反向逐位 [exact]，F2b 发射前置清除）；② **四条单调归约全真且更干净**——全盒 min ∂γ4/∂y_k = +0.0926…+0.0946（40dps FD-of-RPN、argmin 在盒角、14/14 角 [exact]）、20/20 d2 混合偏导全正（原侦察 3 条负值系 float64 FD 伪象，PR-47 非对称点复推全转正）；S4 对称 ⇒ 一条 canonical 事实 + 3 个置换搬运；③ Route-1 atom-chain 平移 NO-GO（Fraction IA：4096 片仍 −1.86）；④ **AD NO-GO 机理翻案**（零 ite 闭式 regime：g₂ 闭式无 guard 发射，大片 45,297 叶双 CLOSED）但叶数对片内裕度超线性 ⇒ 全盒 60k–200k 叶 ≈ 700–2,200 CPU·h；⑤ 旁路复活前置 = P0-a（最小纯覆盖枚举压死/确认 60k–200k）+ P0-b（闭式叶率实测校准）两探针（≤1 车道时/个，**待用户批**），P0 过闸前不批 L0a 施工。**成本反差普查收线（2026-11-20 `hol-cost-gap-census-w1` §9.6，编排者亲复跑）**：HOL 形式化实耗 **256.8 CPU·h/234 叶** [exact] ⇒ 形式化对形式化反差 **~4.1×**——旧 ~280× 系 informal 13,337 s 锚（qed_log.txt:975，2010 OCaml 单发）混用，勘误；「贵得有理」（guard straddle 94–99%，HOL 也付大钱）。**三探针判词（2026-11-20 `p0-probe-batch-w1` 收线，编排者亲验）**：**旁路复活 = 否（NO-GO）**——P0-a 最小纯覆盖 **74 片 ≫30**（大片 A 1 + 补区域 73：54 b1 纯 + 19 不可角点纯化 STUCK；几何原因 = 翻转角点位于区域角上，剥离链每区 ~20 片，角点纯覆盖不存在）；P0-b 闭式 prescan 实测 **1.10–1.16 s/叶**（较 XLLIPLS 13.3 s/叶 **12× 便宜**）但 kernel 项 27–31 s/叶占主导 ⇒ 总叶率 **28–32 s/叶 [EST]**；全盒叶数 ≈**215,909 [EST]**（60k–200k 确认并顶到上沿）⇒ 旁路总成本 **1,680–1,920 CPU·h**，比主路 F2b 1,045 **更差 1.6–1.8×**。**裁决：L0a 不批、旁路归档「数学全真、载体成本平价或更差」、主路 F2b 维持参考；K1 的 WKGUESB 消费线随之关闭；ERRATA 2026-11-20 23:18：FHBa H1 入口亦关闭——`k1-d2-pruning-pilot-w1` 判 NO-GO（两盒定号俱败 + 一换五叶数账），见 §9.6。**

- **这是什么**：`Assembly.lean:981`；HOL `ineq.hl:281`「TSKAJXY-WKGUESB
  sym」。盒 `[2hplus,√8] × [2.01,2hminus] × [2,2hminus] × [2hplus,√8] ×
  [2,2hminus]²`，析取四排序支；网格主支最小 **+8.534e-3**（正，不紧；
  侦察定位 = 64 角点网格 min @ (√8, 2.01, 2, √8, 2, 2)）。
- **超时根因（[interval] 实测，卡上「未分段」假设证伪）**：**6.6% 墙钟
  near-miss**——正定向 case 跑满 200k 节点需 **1,279 s**，被 recost 的
  1,200 s 上限击杀（空日志 = SIGKILL 丢缓冲）；逐节点 165/s（同族
  210/196），慢因 = **ite guard straddle 率 94–99%**（y1,y4 长维把
  gamma4fgcy 的 60 条 ite 分支面推入跨 0 态；RIBCYXU 仅 30%）。HOL 原版
  自己也是 prep 预切 234 片消 hull 成本（239,884 cells/299–374 s），但
  bb_arb 隐式二分对分支面的发现成本与 HOL 同阶——**预切不会降低节点
  预算**，无需分段。
- **数据债（✅ 已修复 2026-11-20 `sym-face-math-w1`：4 case 用 `392517111` 修后生成器重发，形状级自检 AFTER==bank 逐位/BEFORE==bank 反向逐位 [exact]，成本口径逐字节无损——发射前置清除；历史判词原文如下）**：case json 的
  var_lt 是 **2026-10-26 `392517111` 修复前的反定向**，与 bank 陈述
  （`PackingAuto21.lean:321-322`/ineq.hl:286-287）**不同向**——发射出的
  证明粘不上 bank；**recost 30 case 里全部 4 个 var_lt case 同病**
  （WKGUESB/IYOUOBF/RIBCYXU/QITNPEAv2_4003532128），发射前一律用现行
  emit_rpn 重发 + 重窄化。幸运无 CEX 风险：主支全盒为正（HOL 无析取版
  同盒 QED 13,337 s 外部锚；flip-hard 区采样 min +5.09e-2）。
- **主路（立即可排，等农场/长跑裁决）**：重发正定向 case → bb_arb
  200k、**超时 ≥1,500 s** → 92,952 TM 叶 + ~7,039 裸区间叶 + 9 未闭叶
  （**ERRATA 2026-12-01 `wkguesb-leafcount-recon-w1`**：「9 未闭叶」是 DFS frontier
  （深度 1,4,…,22，含 depth-1）非硬区 ⇒ 200k 是截断下界、真实闭树 >100k（500k 复跑
  被平台停，PAUSE）；另真实决策深度 median = d20（非本节 d17–18 旧记）；叶数根因 =
  表示层界松（err/真余项 238–375×），centered order-2 TM 卡判 GO 见 pq §8）
  （贴对角带，同族 13 叶同型）→ **≈1,045 CPU·h**（prescan 344 + kernel
  697 + plain 2）+ 磁盘 ~20–40 GB；验收照 FARM_PLAN §5.3。
- **旁路（半程实测，math 车道可选）**：四短维 ∂γ4/∂y_k ≥ +0.128
  [sampled]、短对二阶超模全正、prog 零引用 hminus ⇒ 全盒 min 收拢 2-D
  face；**Face 证书实测 bb_arb 2 s CLOSED、210 叶 ≈ 2.4 CPU·h**——但
  单独不闭合 bank（缺 Cert A 四条单调归约）；AD 直证试点 NO-GO（31 min
  无 CLOSE 已止损），二阶符号归约为 math 车道级工作（ZTG-joint6 kit
  形状，3 条边缘对 −0.013/−0.006/−0.0008 先符号核实）。若落地总
  ~15–25 CPU·h（**比主路便宜 ~50–70×**）；不落地主路独走无损失。
- **判词指针**：§1.3 / DEBTS 行 52 / FARM_PLAN §2.1 BLK / 快照
  `~/c17_backup/lane_snapshots/wkguesbsym-seg-scout-w1/`（SCOUT.md 15.2KB
  + work/ 29 项探针脚本/face 证书/cases_narrow；探针合计 ~70 min CPU）。

**ZTG joint 6（`nliRestZTGIJCF4_0_0_0_0` / `_0_0_0_1` / `_0_0_1_0` / `_0_1_0_0` / `_1_0_0_0` / `_1_0_0_1`）—— 路线 B 角点表全家族成立（状态：`0_0_0_0` 的 96 角 + L1 支撑件落库 `53c9a79a`、4 条二阶符号辅助落库 `4fad4b72`，七条全盒证书未闭；其余五债战役包待批产）**

- **L1 施工收线（pq §8 续1343，UNRESOLVED）**：七纯新增模块的导数/连续性/
  条件 ConcaveOn/96 角消费/of_nonpos 接口均已亲验，89/89 恰标准三；
  但七条 `ztgDMainSecond≤0` 全盒证书均未完成，Assembly 未接，SORRIED −0。
  下一步只能直接生成精确片内符号证书，必要时 R1 片切；采样凹性不是 Lean 证据。
- **二阶符号双片 pilot 已收线 UNRESOLVED（pq §8 续1345）**：`ztg-joint6-sign-pilot-w1`
  留下 `ZTGJoint0000SignPilot` 149 行、两个紧凑分子和 4 条恒等式/符号桥，编排者独立
  重编与公理审计均过，落库 `4fad4b72`。但 y1 左片、y2 全片的整段 `ztgDMainSecond≤0`
  主目标 **0/2**，不能消费对应 `of_nonpos`，无 Assembly、SORRIED −0。归一化 Bernstein
  仅 y4 方向统一，朴素有界中点两片均 0/64；核心单调性仍只有采样，未借 hold 中 CertTM
  填洞，也无精确反例。只判本 pilot 未决，不判整条数学路线 NO-GO；未自动扩七片或续派。
- **这是什么**：`Assembly.lean:1813/1807/1801/1789/1764/1758`；同
  `make_F4` 循环（ineq.hl:486-499，id 1821661595）的六个 joint 实例。
  rad2 支已被 `1b401275` 的 ×10 `rad2_refuted` 证假——六债全走
  `bank_ZTGIJCF4tmpl` 主支。**六债零覆盖**（dihY 半边 / γ4-main 联合 /
  条件闭合 / 接线全缺）；共享前置已全落库（`ztg_of_main` 归约、Kit A、
  一阶闭式 `c05928f5c`、二阶对角闭式+ConcaveOn 桥 `b9134d34`、V5 角点链、
  slice-min 母形、试点生成器 `57eded64`）。
- **侦察裁决（2026-11-19，快照 `ztg-joint6-scout-w1/`，管道三重校准
  全中——g4corner 12 位一致 / G_need 精确复现 / 根张量 min 与试点逐位）**：
  - **前提修正**：ztgG 多项式只证 dihY ≥ arctan s（dih 半边）；γ4 =
    volY−vol4f 超越、无 Bernstein 叶——「root/剪枝叶 = 每债主交付」
    **不成立**；认证 D 下逐债解耦 margin 全负（1_0_0_1 −0.0216 / trio
    −0.0247 / 0_1_0_0 −0.0556 / 0_0_0_0 −0.0195）⇒ **六债必须联合证书**。
  - **逐债路线 B（角点表压 main）全胜**：1_0_0_1 → 9 片全凹 / 18 角 /
    12 值；trio（`0_0_0_1`/`0_0_1_0`/`1_0_0_0` 三债同张量+2 置换）→
    **一张表 8 片全凹 / 36 角 / 36 值共享库**；0_1_0_0 → 4 混合单元
    **2.2 一刀后 8 子片全 mono-up** / 4 角 / 4 值；0_0_0_0（最薄
    +0.00078）→ 数值侦察 7 片候选凹（形式符号证书后续仍未闭）/ 现行 96 角。
  - **三个决定性实测**：① **角落塌缩零损失**（全盒字母表角点 min =
    稠密 min 逐位相等 ⇒ B 的结构风险为零）；② 判据通过（≥6/6 正联合
    余量 ∧ 凹性单元 raw 44/48 = 91.7%、2.2 切后 100%）；③ A′ 单元路线
    ≥10M 行被 B 支配 300×（留单片应急备胎）；F5 农场兜底比 B 贵
    10–30×。**剪枝问题答案：六债无一需要 Dgrad/剪枝**（safe-s 下四
    几何根张量直过）。
- **bank 接线清单（每债一件套，全消费已落库件）**：新模块
  `ztg_main_<bits>_pos` ＝ 逐片符号证书（树内一/二阶闭式 + 1-D Bernstein
  peel）+ slice-min 适配器（`NliBanks9` 母形）+ 角点值证书（V5 链 +
  **L0 唯一缺件 `ztg_atn2_le` 上界镜像**）→ `ztg_of_main` → Assembly
  6×(1 import + 1 body)。零新 def、零陈述改动、零解冻。
- **战役包（呈批形态）**：**W0 工具 kit（0.5–1 天）→ W1 trio 一张表
  （−3，摊销最大）→ W2 1_0_0_1（−4）→ W3 0_0_0_0 精度档（−5）→
  W4 0_1_0_0（−6）**。总计 ~18k–48k 行（中位 31k）、6–10 车道日
  （W2/W4 并行 ⇒ 墙钟 4–7 天）、机器编译全家族 ~0.5–2 h（每模块
  2–6 min、3 槽串行、≤~10 GB/模块）。**与 9.1 解耦 4 角点表共享全部
  L0/L1/L2 模板，两包并跑可一次性清零 ZTGIJCF4 全家族（−10，合计
  30k–70k 行）**。可选保险（不占关键路径）：四几何 dih 根叶 4 张
  ≈ 90k 行 / 23 min 机器，按需插队。风险主项 R1 = 片证书包络精度
  （三级 fallback：片再切 → 全凹化 → 单片 A′）；0_0_0_0 的 +0.00078
  对 1e-8 档链有 4 个量级余量但方向敏感，逐角点机器核查。
- **判词指针**：§5（含 ERRATA）/ DEBTS 行 9–14 / FARM_PLAN §4 N5 /
  快照 `~/c17_backup/lane_snapshots/ztg-joint6-scout-w1/`（SCOUT.md
  17.8KB + work/ 6 脚本 + out/ 数据）。

### 9.4 农场类（等 ① 农场批 + ② Rule P 规模化解冻；数据预算以 `FARM_PLAN.md` §5 / `DEBTS.tsv` 为准）

> **总口径**：本组全部走「bb_arb 发射 → 内核逐叶重放 → 装配」的农场管线，
> 需要用户解冻 ①（nli 农场证书批）+ ②（Rule P 规模化；不批 = 旧 Rule C
> 核时 ×12）。核时全部是 **recost TRUNC 下界外推（EST）**；**F1 是唯一实测
> 校准点**，F1 不批则以下数字全部保持 EST。
>
> **重估注（2026-11-19）**：peel 表示 GO（`9a4a9dc6`）后，「多项式可代数化」
> 子集的叶成本按新范式重估——多项式义务优先试 Bernstein 叶（零
> MvPolynomial/decide 路线），再回 bb_arb；heavy-√/atan 债（BIX 类
> c_sqrt=3112）维持农场口径（√ 整盒仿射误差为 slack 的 2,662 倍，§1.10
> NO-GO）。

**F1 便宜档 6 债（状态：等解冻 ①②；其中三条是已实测的「无 gate」便宜档）**

- **逐名**（陈述锚 + 网格主支最小 + recost 实测核时；DEBTS 行 16–21）：
  - `nliRestPEMKWU`（`Assembly.lean:1439`，ineq.hl:1169，盒 `[2hminus,2hplus]×
    [2,√8]×[2,2hminus]×[2,√8]×[2,2hminus]×[2,√8]`，5 析取支，网格主支
    −5.939e-3 由支承接）：**27.77 CPU·h**。小注：HOL 侧 id `PEMKWKU` 比
    Lean 名 `PEMKWU` 多一个 K（§1.7 考古勘误），跨 HOL 检索时两拼法都查。
  - `nliRestTEWNSCJ`（`:1446`，ineq.hl:1146，盒 `[2hminus,2hplus]×
    [2,2hminus]³×[2,√8]×[2,2hminus]²`，网格 +2.234e-2，实测最便宜农场
    case）：**27.77**。
  - `nliRestQITNPEAv24003532128`（`:1433`，ineq.hl:1193，盒同 TEWNSCJ，
    3 支 + 3 var_lt，网格 −0.1845 由支承接）：**33.82**。
  - `nliRestTXQTPVC`（`:1415`，ineq.hl:1241，盒 `[2hminus,2hplus]×
    [2,2hminus]²×[2,√8]×[2,2hminus]²`，六支析取，网格 −1.842e-3）：
    **79.93**。注：**「常数非负权重消析取」已被三点 Farkas 证人精确排除**
    （§1.21：`E_μ[f]` 最小分量 +0.001271705>0，任意常数 `aᵢ≥0` 有证人点使
    组合为正）——这条的捷径已死，农场口径维持；析取命题为真仍是 EST。
  - `nliRestQITNPEA5400790175b`（`:1453`，ineq.hl:1121，盒 `[2hminus,2hplus]×
    [2,2hminus]³×[2hminus,√8]×[2,2hminus]²`，heavy-sqrt c_sqrt=3112，
    网格 +8.971e-3）：**99.77**。
  - `nliRestBIXPCGW7274157868a`（`:1633`，ineq.hl:776，盒 `[2hminus,2hplus]×
    [2,2hminus]³×[2hplus,√8]×[2,2hminus]²`，网格 +1.563e-2）：**149**。
- **批预算**：6 债一次窗口，中心 **418 CPU·h**（区间 209–836；叶数各 ~10⁵
  TRUNC 下界；磁盘 ~120 GB；12 GB/lean 进程）。
- **启动做法**：FARM_PLAN §5.3 六步模板（emit → 叶分类 → 叶源 → 内核重放
  → 装配 → 验收四件套：编排者亲跑 axioms + error/`rg sorry` 双检 + SORRIED
  对账 + 根面不动）。
- **硬止损**：实测 s/叶 >60 s 或 olean >2 MB/叶 ⇒ **停批重估**（F1 是全计划
  校准点，此处失真则 F2 全部作废）；单债 >300 CPU·h 未闭 ⇒ 退回 BLOCKED。
- **判词指针**：§1.3 / §1.21 / FARM_PLAN §5.1 F1 行。

**QITNPEA 家族 10 + `nliRestBIXPCGW9455898160`（历史 F2a 路线卡；2026-11-27 起暂停，现行状态见 §10）**

> 以下为旧农场/角点与 fat1 路线记录。2026-11-26—27 已改试 HOL 原版复刻与 SAFE-CSE 首叶；
> 当前用户裁决暂停，不据此卡自动发车。

- **这是什么**：同一条 HOL idv 循环（`ineq.hl:845-862` 等）量产出的 11 张
  同模板债（`Assembly.lean:1602–1633` 区段），盒宽 0.464（宽盒 ⇒ 叶树 ~10⁵
  起）。共享同一 case JSON 生成器（recost 已量产 24 个 case，FARM_PLAN
  §3.1）。
- **逐名**（网格主支最小 + 核时；DEBTS 行 22–32）：
  `nliRestQITNPEA1_1_0`（`:1620`）+4.192e-3 / 1,122 CPU·h；
  `nliRestQITNPEA1_1_1`（`:1614`）+1.739e-2 / 1,122——**分母勘误**：其主支
  分母 = `1+bankGenMid 1+bankGenMid 2 = 3`（§1.23），「并盒 γ4≥23/2000」
  共享下界服务不了它（精确余量 −0.0056）；
  `nliRestQITNPEA1_1_2`（`:1608`）+3.585e-2（旧网格值；重算 m≈0.03497，
  §1.18）/ 1,128——**fat1，见下**；
  `nliRestQITNPEA1_2_0`（`:1602`）+1.906e-2 / 1,128；
  `nliRestQITNPEA2134082733`（`:1582`，盒 `[2hminus,2hplus]×[2,2hminus]³×
  [2hminus,√8]×[2,2hminus]²`）+4.898e-3 / 1,169；
  `nliRestQITNPEA3848804089`（`:1465`，盒 `[2hminus,2hplus]×[2,2hminus]⁵`）
  +2.881e-3 / 1,164；
  `nliRestQITNPEA5653753305`（`:1483`，盒同上）+2.981e-3 / 1,161——B0 联合
  包络的「Q565」（§1.11 纯有理支配覆盖）；
  `nliRestQITNPEA5814748276`（`:1471`，盒同上）+2.669e-3 / 1,165——B0 的
  「Q581」（同上）；
  `nliRestQITNPEA6206775865`（`:1477`，盒同上）+2.200e-3 / 1,169；
  `nliRestQITNPEA9939613598`（`:1627`，盒 `[2hminus,2hplus]×[2,2hminus]³×
  [2hplus,√8]×[2,2hminus]²`）+3.804e-3 / 1,169；
  `nliRestBIXPCGW9455898160`（`:1490`，盒 `[2hminus,2hplus]×[2,2hminus]⁵`，
  HOL 字面 `-- #0.00569` 双重负号笔误已由陈述核对钉死，Assembly rest 19/62
  注）+2.233e-3 / 1,122。
- **fat1 = `nliRestQITNPEA1_1_2` 的解析替代路线（暂缓中，资产已落库一半）**：
  主支 = **`γ4/2 > 0.0057`**（分母勘误后，§1.16/§1.18）。路线 = 局部代数化：
  6 个 slab + 2 个超越区，atan 用上界——已落库：交错 Taylor arctan 上界
  `NliQitnpea12ArctanSeries`（`248fde92`，G3 的 Hermite 锚已撤销，任意阶
  精确）+ √ 分段界 + G 正性。**当前状态：G 正性车道 2 h 超时暂缓**（§1.26，
  2,975 行 WIP 原样 RC=1/82 err，WIP 已抢救，不自动 resume；朴素 enclosure
  6001 叶后两半仍负，该具体路线不可行，§1.22）。若用户另批：从快照 fresh、
  先修发射器逐段验证，不重生成 ~3,000 行整件。另有**共享下界替代**：并盒
  `γ4 ≥ 23/2000` 若真证可服务 `1_0`/`1_2(fat1)`/`2_0` 三条（不覆盖 `1_1`；
  `2_1`/`2_2` 已证）——`qitnpea1-shared-floor-w1` 已收线UNRESOLVED（§1.27，pq续1411），
  共享面仍有正面局部证据但无全盒覆盖；两条路线不得重复建设相同胶水。
- **批预算**：11 债合计中心 **12,619 CPU·h**（区间 6.3k–25.2k；磁盘
  ~220 GB）。
- **止损**：单债 >2× 上界（2,200 CPU·h）未闭 ⇒ 停债留 WIP；家族 >30% 叶需
  Rule P 且单叶 >35 s ⇒ 停批改档（FARM_PLAN §5.4）。
- **判词指针**：§1.3 / §1.16 / §1.18 / §1.22 / §1.23 / §1.25 / §1.26 /
  FARM_PLAN §5.1 F2a 行。

**GLFVCVK4 家族 5（状态：等解冻 ①②，F2b 批）**

- **这是什么**：同一张 GLFVCVK4 bank 的 y4 三分裂 + 主 bank
  （`Assembly.lean:1669–1696` 区段）：
  主债 `nliRestGLFVCVK4`（`:1696`，ineq.hl:559，盒 `[2hminus,2hplus]×
  [2,√8]⁵`，**全债第二宽盒** w=0.828；网格主支 −3.457e-3 由析取支承接）
  1,128 CPU·h；
  `nliRestGLFVCVK4a8328676778`（`:1690`，ineq.hl:586，盒 `[2hminus,2hplus]×
  [2,2hminus]²×[2hminus,2hplus]×[2,2hminus]²`，w=0.464，+6.068e-3）
  1,130；
  y4 分裂三子 `nliRestGLFVCVK4y4crit`（`:1683`，ineq.hl:623，盒
  `[2hminus,2hplus]×[2hminus,2hplus]×[2,2hminus]×[2hminus,2hplus]×
  [2,2hminus]²`，+1.739e-2）1,128；
  `nliRestGLFVCVK4y4subcrit`（`:1669`，ineq.hl:675，盒 `[2hminus,2hplus]×
  [2hminus,√8]×[2,2hminus]⁴`，+4.213e-3）1,123；
  `nliRestGLFVCVK4y4supercrit`（`:1676`，ineq.hl:649，盒 `[2hminus,2hplus]×
  [2,2h0]×[2,2hminus]×[2hplus,√8]×[2,2hminus]²`，+4.965e-3）1,128。
- **共享**：同一 bank 的分裂产物 ⇒ case JSON 骨架同源；HOL 侧参考成本
  127.9 CPU·h/846 叶（§1.5）——说明引擎杠杆存在，但 Gate-0 已实测 NO-GO
  （`12c81dee`）⇒ 当前按 bb_arb 农场口径排。
- **批预算**：F2b 批 = 本家族 5 + `FHBVYXZb` + sym×2（下两卡）合计中心
  **8,118 CPU·h**（区间 4.1k–16.2k；磁盘 ~160 GB）。止损同 F2a。
- **判词指针**：§1.3 / §1.5 / DEBTS 行 34–38 / FARM_PLAN §5.1 F2b 行。

**`nliRestFHBVYXZb` —— heavy-sqrt（状态：等解冻 ①②，F2b 批）**

- **这是什么**：`Assembly.lean:1564`；HOL `ineq.hl:942`。heavy-sqrt 表达式
  （c_sqrt=3112，约 36k 运算），2 析取支；网格主支 +7.844e-3；
  **332 CPU·h**。
- **解析替代（数值 GO、非形式）**：B0 联合包络给出 FHBb 主支全盒估计最小
  +3.804e-3、析取冗余（§1.11）；但整盒凹性归约已被证伪（§1.12），母定理
  `b0-master-lean-w1` 搁置 ⇒ **当前按农场口径排**，包络证书将来真证才切换。
- **判词指针**：§1.3 / §1.11 / §1.12 / DEBTS 行 33。

**TSKAJXY sym 2 债（状态：等解冻 ①②，F2b 批；R3 切维候选 2026-11-28 NO-GO）**

- `nliTskIYOUOBFsym`（`Assembly.lean:952`，ineq.hl:223）：盒
  `[2hplus,√8] × [2.001,2hminus] × [2,2hminus]⁴`，析取三排序支
  （`y2 < y3/y5/y6`）；宽盒 r≈0.46、无解析路线（DEBTS 行 39）；网格主支
  +1.313e-4。**成本口径**：1,116 CPU·h 是 pre-fix `var_lt` 数据；现行
  （`sym-face-math-w1` 修后）1,065.4 h / 93.7×；**真实下界 ≥2,132 h / ≥187.5×**
  （400k 节点仍未闭合，见 §9.6 ERRATA）。
- `nliTskRIBCYXUsym`（`:969`，ineq.hl:183）：盒 `[2.001,2hminus] ×
  [2,2hminus]⁵`，**析取 8 支**（case JSON + `Assembly/Nli.lean:706-712`；
  DEBTS 行 40 的「7 支」作废，口径差关闭）；网格主支 +8.234e-5。
  **成本口径**：1,033 CPU·h 是 pre-fix 数据；现行 975.0 h / 130.2×；
  **真实下界 ≥2,010 h / ≥268.5×**。
- **R3 切维候选判词（2026-11-28 `nli-r3-emitter-probe-w1`，零 Lean）**：
  `--gsplit2`（straddle 感知切维）实测 ≤3.4% 且两债反号（IYOUOBF −3.28%、
  RIBCYXU +0.24%），预登记门槛 ≥20% 未达 ⇒ **NO-GO**；HOL 原版同样是
  widest-dim + midpoint（`informal_search.hl:28-49`、`informal_taylor.hl:60-76`），
  差异在 `Cell_pass` 二阶 Taylor + `Result_mono` 叶塌缩，不在切维。
- **共享**：19,614 运算的同模板 sym 发射器；**XLLIPLS 的 Rule P + 装配管线
  直接复用**（6,612 叶全量先例，`58ade83a`/`c940aae7`/`e4c384e6`）。
- **判词指针**：§1.3 / §4（装配先例）/ DEBTS 行 39–40 / FARM_PLAN §3.1
  TSKAJXY sym 组。

**audit 引擎 4 债（状态：等解冻 ①②，F2c 批；FHBa/v2a 的解析路线另见 9.2）**

- **这是什么**：`rest-math-audit` 判定的四条「主支在盒内为负、必须先改写
  两支再引擎出叶」的债（§1.6）：
  - `nliRestQITNPEA5400790175a`（`Assembly.lean:1459`，ineq.hl:1103，盒同
    `5400790175b`）：主支 min **−7.2693e-3** 在双折点角；minimax 改写后
    +4.121e-3。
  - `nliRestRQWUDDU`（`:1839`，ineq.hl:1332）：主支 min **−0.1536**；
    minimax 改写后 **+2.155e-3**（**ERRATA**：triage 旧记 0.00474，2.2× 紧，
    §1.6）。dih/η 双支同时贴边（§1.2）；MATH 备选高风险。
    **三探针判词（2026-11-20 `p0-probe-batch-w1`，编排者亲验）**：
    ① **mono-prescan 塌缩 NO-GO**（10⁵→10² 不成立）——d1 定号真实（主支
    y1/y4 MONO+、两 η 支全 MONO+ [sampled+exact]），但逐支全局塌缩摧毁 η 支
    关叶（全局 inf 深负）；修正臂闭叶尺寸**更细不更粗**（mean 0.0553 vs
    0.0746），600 s full-run 两臂均不收（1.19M/1.50M 叶）；唯一收益 = 每节点
    ~1.2× 常数加速。**R1 归档「②b 不可手工弥补」，农场口径维持 1,100 CPU·h
    [EST]**。② **【重大发现】case 盒 y1 下界 bug**：真 hminus = 1.231754422…
    （`NliHminus.lean:24`）⇒ 真域 y1 ≥ 2.4635088；case
    `pipeline/interval/out/cases/RQWUDDU.json` y1 下界 = 2576980377/2^30 ≈ 2.4
    （prep 丢 hminus 耦合外扩）⇒ **目标在 y1∈[2.4, 2.4635) 上为假**（反例
    (2.4,2.0,2.72755,2.0,2.0,2.72754) 三支全 −0.0247，60 dps，编排者独立
    复算逐位复现）⇒ bb_arb 类引擎在此 case 永不收口（假口袋无限二分 = 历次
    full-run 不收直接原因）。**修复候选（pq §8 续1341 编排者勘误）= y1 下界
    2645162983/2^30 + Lean `hminus ≥ 1.23175`**：旧 `2645184458` 实为
    floor(2.46352·2³⁰)，高于真 2*hminus，拒绝；新分子是 floor(2.4635·2³⁰)，
    三条覆盖定理已由编排者亲验标准三。本机 ignored JSON 已修；2026-11-20 生成器根修
    `537ed78d`（hminus choice box clamp）。③ **同族 48 案复核**：根修前 9 FATAL_CEX +
    1 SOUND_DEAD_HMINUS + 38 UNRESOLVED；根修后 **1 FATAL + 1 DEAD + 46 UNRESOLVED**
    （余 1 件 RQWUDDU = [2.4635,2.4635088) spurious slice，真域外，不是真反例）；
    RQ 外其余 8 件已转 UNRESOLVED。④ 真域数值等振
    +1.9657e−3 [sampled] 与审计 +2.155e−3 同结构同量级，但不是全局 minimax 证明，
    也不推出修域后必收口。
  - `nliRestFHBVYXZa` / `nliRestFHBVYXZv2a`：解析路线已推进大半（9.2 两卡），
    本卡仅记其**农场兜底**口径。
- **路线**：每债先写 60–100 行「主支 ∨ `eta126² < 1.34²` 两支改写」引理，
  再引擎出叶。**注意**：audit 估的 80–800 叶是 CertTM2 投影，CertTM2 已随
  Gate-0 NO-GO（`12c81dee`）出局 ⇒ 现行 bb_arb 下回到 ~10⁵ 叶 ≈
  **1,100 CPU·h/债**（EST）。FHBa/v2a 的 η 接缝有内点极小、`max(g,c−η²)`
  非凹，**不能套 96 角点表**（§1.11 ERRATA——audit 旧 minimax 值也是非
  最优驻点，已勘误为 +4.813e−3/+1.104e−3）。
- **批预算**：4 债合计中心 **4,400 CPU·h**（区间 1.6k–8.8k；磁盘 ~80 GB）。
- **止损**：两支改写件 >300 行 ⇒ 停（audit 估 60–100）；bb_arb 叶数
  >5×10⁵ ⇒ 停（说明改写没起作用，FARM_PLAN §5.4）。
- **DEBTS 口径注**：DEBTS 行 41/42 对 FHBa/v2a 记「FARM-BB、no MATH/corner
  route、FROZEN」，这是 §1.6 audit 时点的口径；§1.11–§1.14（更晚）已给出
  η 曲线 + 地板凹性路线且相关资产全部落库（9.2 两卡按新口径）。两债以
  9.2 为准，本卡仅作农场兜底——**DEBTS 该两行待 farm-ops 复核时刷新**。
- **判词指针**：§1.2 / §1.6 / §1.11 / DEBTS 行 41–44 / FARM_PLAN §5.1
  F2c 行。

**`nliMainNonlinearTerminalV11` —— 109 支合取（状态：3 MATH + 补粘可启动；85 农场支等解冻 ①②）**

> **ERRATA（2026-12-01，`rest-scope-remainder-w1`）**：本节标题与下表「3 MATH + 2 粘合」
> 已过期——`nliT11_6843920790`/`4828966562`/`6459846571`（3 MATH）与 `4717061266`/
> `8405387449`（2 粘合）已于 2026-11-30 `c25ef645`（terminalv11-close-w1）**全部真证
> 闭合**；另有 19 条 A-粘合与 6 条 B-farm 支同批闭合（V11 现 30 闭 / 79 未闭，
> `Nli.lean:4487` 附近 docstring 同步过期）。现行口径以 pq 文件头为准。

- **这是什么**：`Assembly.lean:1926`；陈述 `main_nonlinear_terminal_v11`
  （HOL `terminal.hl:24-44`），109 条 Main_estimate 支的**合取**。语句级
  展开已落库（LA1:1900–2158，T0）——剩的是证明与接线，不是语句缺口。
  锥外孪生注册表影子曾是 **VACUOUS**（100/109 查表命中 `True` 回落），
  已于 2026-12-01 DEF-FIX 退役，**不是真债、不得恢复**。
- **闭合算术**（§1.9 census，109 支全判零 UNRESOLVED）：21 支在库（20 支
  T11Glue 已粘 + `8405387449` 在库 40,785 叶/498 分片**未粘**，只差接线）+
  **3 支纯数学**（9.2 卡：64 顶点枚举即完整证明，1 天级）+ **85 支农场**
  （5 case JSON 在库 + 35 hex 模板 + 40 直发 atan + 2 高维 prep + 3 多项式
  分割）。**合取债：缺一支不减 SORRIED。**
- **正确顺序**（FARM_PLAN §7-4）：3 MATH → 补粘 → 21 支进锥 → 85 支农场
  （F3 批，中心 **600 CPU·h**，区间 500–700；磁盘 50–150 GB）。不要先烧
  农场——预算烧完仍 0 收益。
- **家族压缩资产**（§1.24）：五个参数化模板覆盖 80 支、另 5 支须独立处理；
  置换等价只对 74 条显式 def 验证过、35 条 hex 未测；发射侧 70%/150–250
  machine-h 是**不预支的估计**——发射前先过代表样本定标。
- **硬止损**：5 个子族任一**发射不出** ⇒ 停（合取债缺一支 = 0 收益，不许把
  84/85 记成进展）；单支 >10 machine-h ⇒ 停。
- **判词指针**：§1.9 / §1.24 / DEBTS 行 45 / FARM_PLAN §5.1 F3 行。

### 9.5 覆盖对账表（50 `nli*` + hLP 逐名；与 DEBTS.tsv / 地图 SORRIED 段对齐）

| 债名 | 状态 | 卡位 | 判词主出处 |
|---|---|---|---|
| `nliCell3QZECFICwt0` | **暂停（2026-11-27 用户裁决）**：route R 不再执行；HOL 复刻保留 80/79 Python 候选树与标准三二阶 kit，两个 Lean 单叶路线均未通过；无 patch、无减债，详见 §10 | 9.3 / 10 | §10；pq §8 续1595–1626 |
| `nliCell3QZECFICwt0sqrt8` | **已闭合 `8c7dfc34`（2026-11-20）**：26-cell antitone S0 终态，margin +2.6398e-4，11 定理标准三编排者亲测 | 9.3 | §1.2 / §1.9 |
| `nliCell3QZECFICwt1` | **P1 代表盒外证闭环 + 最小 Lean pilot `3faf2e39`**；独立槽聚合全盒未闭。`cell3-wt1-joint-taylor-w1` 已验收 `UNRESOLVED_ORIGINAL_MAX_DEPTH`（pq 续1407）：首盒155节点完整联合对象、201记录/200 split、0严格负，第二实现196/196一致；后续`cell3-wt1-ddmatan-refine-w1`已验收首盒`EXTERNAL_CANDIDATE_READY`（pq续1410）：577叶全负且覆盖完整、第二实现577/577；仅Python外候选；后续matan''正支六定理已落库`884bd80d`（pq续1417）；真实叶仍LEAN_NOT_READY；通用二阶底座与wt1 C²桥已落库`13dee7c8`，SelectedLeafEvidence未构造；第二盒2192叶与E00/E01/E11外候选均已验收（pq续1420/1421），不预支减债 | 9.2 | §1.9 / §1.15 |
| `nliCell3QZECFICwt2A` | **已闭合 `1ec06b28`（2026-11-20）**：六模块 `d733f61d` + 验收下沉 `Kepler.Targets.Wt2A`；小模块闭包 90、亲跑 `#print axioms` 恰标准三；根面复验未做；olean 恢复已停止并交接新负责人（pq 续1385） | 9.1 | §1.15 / §1.19 |
| `nliTskIYOUOBFsharpv2` | **BLOCKED-forensics（2026-11-20）**：三重机器证据（kernel 判 8/12 叶假 / TWOP 永不终止 / ~27% 病态子域）；波侧 32 件已落库；翻案 = replica 暗区定界或新谓词（hunk+工具留档） | 9.1 | §1.2 / §1.6 |
| `nliTskIYOUOBFsym` | 等解冻①②；var_lt 已修复；**R3 切维候选 NO-GO（11-28）**：−3.28% 且反号，HOL 同切维规则；真实 ≥187.5×（≥2,132 h 下界）；仍 `sorry` | 9.4 | §1.3 / §9.6 |
| `nliTskRIBCYXUsym` | 等解冻①②；var_lt 已修复；**R3 切维候选 NO-GO（11-28）**：+0.24%；析取 8 支；真实 ≥268.5×（≥2,010 h 下界）；仍 `sorry` | 9.4 | §1.3 / §9.6 |
| `nliTskWKGUESBsym` | 数学归约 GO；var_lt 已修复；**P0 三探针判词（11-20）：旁路 NO-GO**（74 片 ≫30 + 叶率只降 1.25–1.4× ⇒ 总 1,680–1,920 CPU·h 更差 1.6–1.8×）——主路 F2b 1,045 CPU·h 维持，L0a 不批；普查勘正：HOL formal 256.8 h/234 叶 ⇒ 4.1× | 9.3 | §1.3 / §9.3 / §9.6 |
| `nliRestBIXPCGW7274157868a` | 等解冻①②（F1） | 9.4 | §1.3 |
| `nliRestBIXPCGW9455898160` | 等解冻①②（F2a） | 9.4 | §1.3 |
| `nliRestFHBVYXZa` | 可启动（两车道） | 9.2 | §1.11–§1.14 |
| `nliRestFHBVYXZb` | 等解冻①②（F2b） | 9.4 | §1.3 / §1.11 |
| `nliRestFHBVYXZv2a` | 等前置（FHBa） | 9.2 | §1.6 / §1.11 |
| `nliRestGLFVCVK4` | 等解冻①②（F2b） | 9.4 | §1.3 / §1.5 |
| `nliRestGLFVCVK4a8328676778` | 等解冻①②（F2b） | 9.4 | §1.3 |
| `nliRestGLFVCVK4y4crit` | 等解冻①②（F2b） | 9.4 | §1.3 |
| `nliRestGLFVCVK4y4subcrit` | 等解冻①②（F2b） | 9.4 | §1.3 |
| `nliRestGLFVCVK4y4supercrit` | 等解冻①②（F2b） | 9.4 | §1.3 |
| `nliRestIXPOTPA` | **NUMERICAL_ONLY（pq 续1351）**：γ23-y2 单调角点归约有精确反例，原定理未反证；旧施工 GO 撤回，完整外证 0% / pending=1，未做 Lean | 9.3 | §1.3 / §8 |
| `nliRestPEMKWU` | 等解冻①②（F1） | 9.4 | §1.3 |
| `nliRestQITNPEA1_1_0` | 等解冻①②（F2a） | 9.4 | §1.3 / §1.23 |
| `nliRestQITNPEA1_1_1` | 等解冻①②（F2a） | 9.4 | §1.23 |
| `nliRestQITNPEA1_1_2` | **暂停（2026-11-27 用户裁决）**：SAFE-CSE 已找到一枚 f1 重建 pass，六维二阶 kit 标准三；但 Lean 单叶和原 f1 桥均未闭合，case/bank 0。旧三终端诊断与共享下界 UNRESOLVED 不变，不预支减债，详见 §10 | 9.4 / 10 | §1.18 / §1.22 / §1.25–1.27 / §9.6 / §10；pq §8 续1618–1635 |
| `nliRestQITNPEA1_2_0` | 等解冻①②（F2a） | 9.4 | §1.3 / §1.23 |
| `nliRestQITNPEA2134082733` | 等解冻①②（F2a） | 9.4 | §1.3 |
| `nliRestQITNPEA3848804089` | 等解冻①②（F2a） | 9.4 | §1.3 |
| `nliRestQITNPEA5400790175a` | 等解冻①②（F2c） | 9.4 | §1.6 |
| `nliRestQITNPEA5400790175b` | 等解冻①②（F1） | 9.4 | §1.3 |
| `nliRestQITNPEA5653753305` | 等解冻①②（F2a） | 9.4 | §1.3 / §1.11 |
| `nliRestQITNPEA5814748276` | 等解冻①②（F2a） | 9.4 | §1.3 / §1.11 |
| `nliRestQITNPEA6206775865` | 等解冻①②（F2a） | 9.4 | §1.3 |
| `nliRestQITNPEA9939613598` | 等解冻①②（F2a） | 9.4 | §1.3 |
| `nliRestQITNPEAv24003532128` | 等解冻①②（F1） | 9.4 | §1.3 |
| `nliRestRQWUDDU` | **生成器根修 `537ed78d`（2026-11-20）**：hminus choice box clamp 到 [1.23175,1.23176]；48 案 9→1 FATAL + 1 DEAD + 46 UNRESOLVED；剩余 1 件 RQWUDDU 是 [2.4635,2.4635088) spurious slice（真域外），不是真反例；清零需更紧形式 hminus 界或 case-box 排除引理；HOL result_tree 兼容探针仍未做；~~债未闭~~ **ERRATA（2026-11-30 `rest37-asset-sweep-w1`）：已闭**——`rqwudduClosed` 落库 `Rqwuddu/Close.lean:256`、`Nli.lean` 消费（`d579b5ea`）；本行 STALE | 9.4 | §1.2 / §1.6 / §9.4 |
| `nliRestTEWNSCJ` | 等解冻①②（F1） | 9.4 | §1.3 |
| `nliRestTXQTPVC` | 等解冻①②（F1） | 9.4 | §1.3 / §1.21 |
| `nliRestZTGIJCF4_0_0_0_0` | **96 角 + L1 支撑件落库 `53c9a79a`；二阶符号双片 pilot 已收线 UNRESOLVED，4 条辅助落库 `4fad4b72`（pq 续1345）；七条全盒证书与 Assembly 未闭** | 9.3 | §5 / DEBTS 行 9 |
| `nliRestZTGIJCF4_0_0_0_1` | **Corners `54c45b67` + C1/D1/D2 `fb114ed1`**（`ZTGTrioSecond`/`Bank`/`Concave`，48/48 标准三）；剩 C2/C3 八符号（`ZtgTrioSigns` 0/8；`f''=√Δ·V` 结构已定位、pilot 通、剩 ~96 证书）→ 三条债级 `_of_signs` 已备；**债未闭** | 9.3 | §5 / DEBTS 行 10 |
| `nliRestZTGIJCF4_0_0_1_0` | 同上（trio 共享表；Corners `54c45b67`，C1/D1/D2 `fb114ed1`；剩 8 符号） | 9.3 | §5 / DEBTS 行 11 |
| `nliRestZTGIJCF4_0_0_1_1` | hD 双证已闭；缺 hG=γ4≥0.065（角点表待批）。**hstep 6-D `f''` 预认证 UNRESOLVED（原子 Bernstein + 乘积网格；≈1.8e3 CPU·h/36 片），顶点 1-D GO 36/36；非数学判否，勿发当前表示量产** | 9.1 | §1.10 / §5 |
| `nliRestZTGIJCF4_0_1_0_0` | 可启动（W4，2.2 一刀全 mono-up，−6） | 9.3 | §5 / DEBTS 行 12 |
| `nliRestZTGIJCF4_0_1_0_1` | 同族缺件（γ4 半边角点表，随 G4CORNER 摊销）；**hstep 6-D 预认证 UNRESOLVED，同 0_0_1_1** | 9.1 | §1.10 / §5 |
| `nliRestZTGIJCF4_0_1_1_0` | 同族缺件（γ4 半边角点表，随 G4CORNER 摊销）；**hstep 6-D 预认证 UNRESOLVED，同 0_0_1_1** | 9.1 | §1.10 / §5 |
| `nliRestZTGIJCF4_1_0_0_0` | **Corners `54c45b67` + C1/D1/D2 `fb114ed1`**（B4/B5/B6 已覆盖；16 行义务 B2/B3 已落；剩 8 符号缺口 → `nliRestZTGIJCF4_1_0_0_0_of_signs` 已备；**债未闭**） | 9.3 | §5 / DEBTS 行 13 |
| `nliRestZTGIJCF4_1_0_0_1` | 可启动（W2，−4） | 9.3 | §5 / DEBTS 行 14 |
| `nliRestZTGIJCF4_1_1_0_0` | hD 双证已闭；缺 hG=γ4≥0.05（角点表待批）；**hstep 6-D 预认证 UNRESOLVED，同 0_0_1_1** | 9.1 | §1.10 / §5 |
| `nliKcblrqcIneqDef` | 等解冻④（无 LP 合取项可先收） | 9.3 | §1.1 / §1.7 |
| `nliLpIneqs` | 等解冻④⑤ | 9.3 | §6 |
| `nliMainNonlinearTerminalV11` | ~~3 MATH + 补粘可启动~~（ERRATA 2026-12-01：3 MATH + 2 粘合已闭 `c25ef645`，V11 现 30 闭/79 未闭）；79 支等解冻①② | 9.2 / 9.4 | §1.9 / §1.24 |
| `nliOx3q1h` | **P0 已闭**；**chain_idx2 数学全闭**（`ox-chainidx2-fleet-w1` 2026-12-01：8,608 叶纯有理 100% box1、min lb +4.9621e-07）；**表示层分段已实测**（`ox-segchain-w1`: k=88/m=8 单叶 274–345 s，3.1×；全量 ≈709 CPU·h）；**用户 2026-12-01 裁决：全量路线暂停归档**（不批预算，patch 快照-only、不落库；重开需 DEF-FIX 两级 checker 新章程或重扫叶表后再评估）；S2b-a 当前量产方案 **PAUSED／暂不采用**（pq 续1384），未落库、未减债；**ERRATA 2026-12-02（`ox-s2a-chainidx2-scout-w1`）：「chain_idx2 数学全闭」仅指 `∂²(c2_mfuna)/∂y4²`、box1、单签名；其余五轴与其余签名未闭，S2a 有效面 689 槽/378 族** | 9.2 | §1.4 |
| hLP `lpArchiveCertificatesDebt` | 等解冻④⑤ | 9.3 | §6 |

> 维护：相关车道收线/落库后更新对应卡；新判词以 §1.x 为准，本节只同步状态行。

### 9.6 成本反差普查（`hol-cost-gap-census-w1`，2026-11-20 收线；编排者亲复跑逐数复现）

- **HOL 侧成本底账首次逐债落地 [exact]**：azure `results/output` 39,196 行 `Time` 日志
  双格式聚合（batch1-oxl 无索引格式坑已修补定标）= 原版 Azure 形式化
  **23,223 行 / 5,002.1 CPU·h / 中位 404.6 s/叶**；三档案锚（ox3q1h 757.3 h /
  ZTGIJCF4 76.0 h / GLFVCVK4 主 bank 127.9 h）逐位复现；**编排者重跑
  `hol_cost_v2.py` 全数核对**（WKGUESBsym 256.8 h/234 叶、RQWUDDU 0.4 h/2 条顶层
  Time 记录、IXPOTPA 45.4 h/61 叶）。全表 = 快照 `CENSUS.tsv`（49 nli + hLP + 3 参照 × 12 列）；
  urban 重跑树（9,274.9 h，慢 ~1.85×）不混入「当年」口径。
- **两锚点勘误**：① WKGUESBsym「~280×」= informal 13,337 s（qed_log.txt:975，
  2010 OCaml 单发）与形式化成本**混币**——formal vs formal **~4.1×**
  （1,045/256.8），「贵得有理」；② IXPOTPA「重放 163.36 s」实为
  **163,524 s = 45.4 CPU·h**（千秒误标秒，route c 判读不受影响）。
- **反差谱系**：我们**反超三条** = ox3q1h **0.03–0.11×**（「85×」是 naive-farm
  口径，结构化角点表落地后反转）、TEWNSCJ 0.76×、TerminalV11 0.19× [EST 押 F1
  校准]；5–10× 档（WKGUESBsym/TXQTPVC/FHBVYXZb/PEMKWU/GLFVCVK4）与 20–137×
  农场档（QITNPEA 群/BIXPCGW/FHBa farm 口径/sym 双债）由机制 **②a 叶数**
  （HOL 单调塌缩 + 导数剪枝；源码锚 informal_search.hl:266 / m_verifier.hl:798 /
  recurse.hl:189）解释；**单叶我们反快 HOL 13–15×**（Rule P 27–31 s vs 中位
  404.6 s；R3 两债按各自 HOL 中位为 11.9× / 6.5×，见 11-28 ERRATA）；③ elaboration 税只对 LP 数据字面量（66 s/叶）与生成码体量成立。
- **红旗（扣机制残差，全在 ②b 单叶证力；2026-11-29 复核）**：
  - **R1 RQWUDDU ~2,780×**（HOL 两顶层 split、10,194 Taylor 终端叶 + 10,192 普通
    glue、零 convex glue，945.4+479.2 s [exact]；旧「两终端叶」口径见 pq 续1341勘误）。
    **现状不变**：P0 三探针全 NO-GO，旁路关闭、R1 归档；真实 result_tree 未恢复。
  - **R2 QITNPEA1 族 248–1,271× → 约 138×（mass [EST]）**：sound 覆盖修正为
    **312/311**（原 309/308 是 CSE 污染叶数）；emitter v2 单叶 444 s / 9.55 GB PASS；
    312 叶 ≈38.5 h 串行 / 12.8 h@3、3.4 GB ⇒ ≈138× HOL；kit atn 13 blocked、
    f1 桥未闭、case/bank 0；**暂停**。fat1 8 条 prep Time ≠ 8 终端叶（urban 2,948 pass
    + 2,940 glue），原内部 result_tree 不可恢复，UNRESOLVED。
    **叶数勘正（2026-11-29 `nli-hotaylor-recon-w1`，零 Lean）**：62.2× 是
    order-1 `bb_arb` replay；**order-2 SAFE-CSE 已是 312/309 = 1.01×**。3–6 阶
    **NO-GO**（0× 叶数、per-leaf 3×–33×）；真正杠杆是 **order-2 centered**：
    `ddf` 通道比真 Hessian 宽 107–192×、6,552/6,552 跨零，根盒 order 2 过
    （−2.769e-2）⇒ **312→1 叶**（30× remainder 松则 8 叶），net 13–104×。
    **但 centered 卡判 UNRESOLVED（见 §10.3）**：真函数 box-sup R3 是 3.76×、
    只剩 1.49× 余量；**DAG-certifiable R3 未测**，可能 3–28+ 叶。零 Lean
    `R3_cert` 探针已收线：**1 叶 NO-GO**（根盒 `inv(sqrt(4 x_i DELTA))` 跨零，
    `R3_cert(root)=+∞`）；**106 叶 GO-CANDIDATE**（比 312 少 2.94×，但每叶
    105 通道 ⇒ 证书内容 1.27× 回归）；96.6% 根 R3 来自 6 个 `DIH_i` atan 分支。
    下一步 Bernstein-DELTA/`atan2` 零 Lean 改形，或 card v2；13 个 atn-blocked
    叶是 range-reduction，正交。
  - **R3 IYOUOBF/RIBCYXU sym ≥187.5–268.5×**（400k 节点下界；原 98–137× 为
    pre-fix/200k 口径；2026-11-28 切维候选 NO-GO：`--gsplit2` ≤3.4% 且反号；
    HOL 同为 widest-dim + midpoint，差异在 `Cell_pass` 二阶 Taylor + `Result_mono`
    叶塌缩）；Rule P 下界两债合计 **≥4,142 h**；无闭包。
  - **R4 wt1 = CLOSED**（2026-11-26 `4bcbd7ad`）：一阶 2,902 叶被二阶塔 A′ 自愈，
    SORRIED 49→48；不再是红旗。
  - **R5（新）wt0 ≈73×**：单叶 134.34 s vs HOL **整 cell** 147.508 s（80 pass/79 glue）
    ⇒ 每 pass 1.84 s，约 **73×**；整 cell [EST] 2.99 h；D3 11.4×（口径错配，见下）。
    **旧“0.91× 同量级”是单叶 vs 整 cell 的错比，ERRATA**；bridge `fTop_eq` 1 error。
    **成本解剖（`wt0-cost-recon-w1`，2026-11-29，零 Lean）**：134 s 里算术只占 0.001%；
    成本 ≈ **1.14 M instr/源字节**，import 地板 **3.40–3.62 s 与叶内容无关** ⇒ 3 模块/叶
    “清零也过不了 3.7 s”，2.2 s 低于单模块地板；per-literal `decide` on `Int` **NO-GO**
    （36×/61×，D3 仍 3.7–5.2×），verified checker **仅“不落字面量、内核重算”形态 GO**。
    **D3 ERRATA**：314,875 B 是七个直接二阶/CSE 机制的合计（80 pass 共享算法，
    非 per-pass 数据）；per-pass 同口径 **UNRESOLVED**，“909×”是错误外推，11.4×
    本身也是实例 vs 机制的口径错配。**D5 仍 73×，不落库判词不变。**
    ZTG `HullTreeC` 旧“135 ops/s”实为 **0.301 ops/s**（3.32 s/节点，450× 错）。
    **R1 预注册卡（2026-11-29）**：UNRESOLVED；D5 cell 级待批（≤295 s/177 s），
    R1 无 glue 机制，264 节点车道在 gate + 口径批准前不发。
  - **跨 prover 数值证书格局（2026-11-29 `nli-numeric-landscape-w1`，零 Lean）**：
    “Lean 算术比 HOL 慢”不成立——**73×/137× 是逐字面量声明物化成本，算术只占 0.001%**。
    CoqInterval 用反射 + VM 在同题上比 HOL `verify_ineq` 快 8–74×、证明项仅 2 步；
    Isabelle 走 codegen oracle（8 条 `by eval`）；HOL LCF 不落 proof object。
    **两条轴**：wt0 叶数 1:1、单叶 73×；QITNPEA/WKGUESB 是叶数 62×/427×（WKGUESB
    单叶反而便宜 ~100–130×，净 4.07×）。修法是 **R1 一叶一 verified checker
    （Int/2^256 内核重算）**，即 `wt0-jet-checker-w1` 的形态；R2 合并字面量 ≤1.5×；
    R3 高阶 Taylor/仿射只修叶数轴（对 wt0 不是杠杆）；R4 `native_decide` ~300× 仅对照。
    数字与来源见 pq §8 2026-11-29 条与快照 `nli-numeric-landscape-w1/`。
- **kit 裁决**：**K1 引理族整合件条件 GO**——整合已落库资产（Gamma4Deriv1–8 /
  d2 对角闭式 + 凹桥 / FhbFloorMono / V5 角点链 / peel 模板），唯一新数学 =
  d2 混合偏导闭式族（~2–4 车道日含 pilot）；入口 = **FHBa H1 落地时顺手收口**
  （1–2 车道日，**不得让在飞 joint-6 改道**）。**ERRATA 2026-11-20 23:18（`k1-d2-pruning-pilot-w1` 收线，编排者独立复算 + 亲跑 probe）：条件 GO 撤销 → NO-GO**——两代表盒定号俱败（FHBa B0 13/15 对 mixed，内点 3⁶ 亦负；sym (1,4) 内点 562/729 负），且「一换五」证书账使叶数方向与 ≥10× 相反（字面叶数 UNRESOLVED）；HOL 原版无混合偏导剪枝（一阶单调 + 对角凸，已逐行核）。30 条 off-diagonal 闭式降为期权资产，FHBa H1 正路 = 对角二阶 + 凹桥。**K2 发射器 mono 塌缩通用 NO-GO**
  （Gate-0 `12c81dee` 立着；K2 ≠ CertTM2——只改搜索侧叶数、不动叶检查器）。
  **RQWUDDU mono-prescan 单点 GO：并入 sym P0-a/P0-b 探针批一次呈批**（1 车道日、
  零 Lean、纯 Python 叶数测量；若 10⁵→10² 塌缩不成立，R1 就地归档
  「②b 不可手工弥补，农场口径维持」）。**（2026-11-20 判词：三探针全 NO-GO——
  旁路关闭、R1 归档、K1 期权化，见 §9.3/§9.4 卡；RQWUDDU case 盒 y1 下界 bug
  为附带重大发现，正确候选下界 2645162983/2^30 已在本机 ignored 数据落地；
  2026-11-20 生成器根修 `537ed78d`：hminus choice box clamp 到 [1.23175,1.23176]，
  48 案审计 9→1 FATAL（余 1 件 RQWUDDU 为 [2.4635,2.4635088) spurious slice，
  真域外，不是真反例）；真实 result_tree 恢复仍未决，见 pq 续1357。）**
- **fat1 红旗解剖收线 UNRESOLVED（2026-11-21，pq §8 续1364）**：8 条 prep Time
  不是 8 终端叶；urban 同哈希运行 = 2,948 Taylor pass + 2,940 普通 glue，mono/convex
  等全 0。原 output 无内部 result_tree，故未做 Lean pilot。编排者 replay PASS；
  约 34× 叶数 ×37.47× 单叶全包成本仅是原时配 urban 叶数的混合估算，不是原逐叶实测。
  下一最小输入 = 从 `construct_certificate` 导出真实终端树，不自动重跑 HOL 或续派。
- **UNRESOLVED（宁缺毋编）**：HOL 侧 wt1/wt2A/IYOUOBFsharpv2 原版耗时（sharp-5
  无 Time 行；urban 重跑 0.68/0.14 h 仅参考）、LP 族（formal_lp 无计时档）、
  Isabelle 8 条 `by eval` 实测（只有 50,400 s 超时上限）、informal 枚举面逐类
  耗时；我们侧 F2 全系 TRUNC 下界 [EST]（F1 唯一校准点）、iyou-sharpv2 替代
  路线现值。
- **2026-11-28 ERRATA（`nli-r3-emitter-probe-w1`，零 Lean）**：`bb_arb` 是
  DFS 叶栈（`bb_arb.c:13`），`RECOST.tsv` 中 `bb=TRUNC` 的 **29/34 行**叶数/核时
  都是**下界**（不是估计）；sym 两债在 400k 节点仍未闭合（根的一个孩子整棵未
  展开）⇒ Rule P 下界从 2,149 h 升到 **≥4,142 h**（两债合计）。F2b 解冻前应先
  用一条跑到 CLOSED 的代表债校准下界系数；`CENSUS.tsv` 的 1,116/1,033 h 两行
  应标 `vintage=cases_narrow(pre-fix var_lt)`。另三项已并入 §9.4/§9.5 与上方
  红旗行：R3 归因（HOL 同 widest-dim + midpoint）、RIBCYXU 析取 8 支、
  单叶倍数按各自 HOL 中位为 11.9× / 6.5×。
- **判词指针**：快照 `~/c17_backup/lane_snapshots/hol-cost-gap-census-w1/`
  （DELIVERY.md + CENSUS.tsv + 7 聚合脚本）；pq 续1331；strategy §12 ERRATA。
  R3 探针快照 `~/c17_backup/lane_snapshots/nli-r3-emitter-probe-w1/`
  （DELIVERY.md + PARITY_CARD.md + Evidence.md + data/ 与 logs/）。


---

## 10. wt0 / QITNPEA HOL 复刻战役（2026-11-26—28；用户 2026-11-27 暂停，单叶门槛 28 日验证）

> **当前总状态（2026-11-28 更新）**：wt0 仅放行 `wt0-emitter-v2-w1` 单叶车道
>（用户明批选项 2；其余 wt0 任务暂停）；QITNPEA 的 emitter v2 完成，
> SAFE-CSE 重建首叶**单叶重发 pass**（0 error、`#print axioms` 标准三），但只是
> 1 个重建叶，case/bank/债均未闭合，也没有叶/case 的 Lean 资产进 Kepler 树
> （工具件落 `lean/scripts/qitnpeaemit/`；表通用件 `CornerTable` 是独立侧支）。
> 用户 2026-11-27 的暂停裁决仍有效：不自动 resume、不启动量产；单叶重发只是
> §10.4 重启门槛的验证。

### 10.1 共同口径

- 旧自创路线已停止：wt0 不再走 route R，QITNPEA 不再走角点电池、11 片、456 点或旧 y6 曲率路线。
  后续统一以 HOL 的数学对象、二阶 Taylor、覆盖与终端参数为基准，创新只许落在 Lean 表示与内核成本层。
- **Python 复放、外部 bb_arb 搜索和正余量都不是 Lean 证明**；单个 `RECONSTRUCTED-LEAF`
  也不是原 HOL 证书中已识别的一片，更不预支 case/cell/bank 闭合。
- 两条都反复验证同一条纪律：kit 编译通过不等于叶通过；错误文件里的 `#print axioms`
  若含 `sorryAx` 只是错误污染；三轮结构性卡死或 parity >2× 未获明批即停。

### 10.2 wt0：原树重建与二阶 kit 有效，两个 Lean 单叶路线均未通过

1. **route R 冻结**：R1 的三 sol 槽聚合紧包络未闭合；R4/R2 只留下辅助定理，
   不形成 wt0/cell 闭合。随后转向 `(prep-QZECFIC wt0,0)` 的 HOL 原版复刻。
2. **原版候选树有效**：`wt0-hol-replay-w1` 恢复 case 13067 的 80 pass/79 glue 候选树，
   体积指纹与 urban 记录吻合。编排者独立检查完整二叉树、叶路径、根盒中点分裂覆盖和负上界。
   隐形分裂放置并不唯一，故只能称候选树，不能称唯一恢复原运行树。
3. **一阶 dcT2 路线失败**：两叶超大生成表示未编译通过，首次为栈溢出，后续连续二分调试
   仍未消除递归深度错误。最终生成源还保留禁用的 maxRecDepth 4M，故只归档为失败证据，
   不是合规 patch。D2 也明确不同于 HOL 二阶中心 Taylor。
4. **严格二阶 kit 成功**：`wt0-hol2-cse-leaf-w1` 的二阶复放在 pp=3 通过、pp=6 与存档逐位一致，
   CSE 开/关数值一致；439 行 `Wt0HOL2Kit.lean` 形成 olean，十条定理全标准三。
   但 CSE/nocse 叶均未编译成功，候选树 Lean 覆盖仍为 0。
5. **算术侧修复仍失败且超带宽**：`wt0-hol2-arith-leaf-w1` 证明 norm_num、显式展开和
   字面量证明的小探针可用，kit 逐字节不变；但集成叶膨胀到数十 MB、十轮编译全 RC=1，
   最好一轮仍有 15 个错误且公理含 sorryAx。D3 远超带宽，按 STRUCTURAL-STOP + OVER-BAND 收线。
6. **必须保留的 ERRATA**：旧镜像 matan 端点括号形状与冻结 kit 不一致，部分旧 manifest
   数值对 kit 不可证；改成 kit-true 后余量仍正，但这只修复数值镜像，不等于任何 Lean 叶已证。

7. **2026-11-28 单叶 emitter v2 重启（用户明批选项 2）**：车道 `wt0-emitter-v2-w1`
   只做 case 13067 / node id 8 / `LLLLLLLL` 这一枚 264 节点二阶叶，把 QITNPEA emitter v2
   的紧凑表示移植过来。**A0 零 Lean gate**：compile9 错误普查（60 条 error 行 =
   41 `dependsOnNoncomputable` + 3 `rfl` + 11 type mismatch + 4 unknown + 1 application；
   DELIVERY 的“15”= 3+11+1 非机械）、52.8 MB / 7,724 lemma 的 6.8 KB/lemma 归因、
   264 节点值是否 2^256 网格（`HOL2Jet` 无 `roundOut`，预期需 `roundQI`/`roundJet`）、
   10 节点小实验对比精确字面量压缩与网格化包装；gate = 每 lemma ≤1.5 KB ∧ 整叶投影
   ≤8 MB，不过就停。**A1** 最多发 3 模块一枚叶，v2 模板 `qB z` +
   `floor_div_eq_of`/`ceil_div_eq_of` + `hw3` 分支界 + `hslack`；单叶 PASS 标准三
   只算 RECONSTRUCTED-LEAF 机制样例，不做 sibling/nocse/glue/80 叶/bank/Assembly；
   D3 仍 >2× 时不落库。SORRIED −0。
   **收线（2026-11-29）**：264 节点叶 3 模块 **PASS**（编排者独立复编 134.34 s /
   8.44 GB / 0 error；`wt0_leaf_pass` 标准三、零 sorryAx；oleans 37,903,376 +
   52,236,808 + 64,612,584 B）。**D3 = 11.4× HOL 314,875 B**（口径错配，见下）；**D5 ≈73×**——
   HOL `147.508340 s` 是**整 cell 80 pass/79 glue**（`urban stdout`：pass=80、
   glue=79），我方 134.34 s 是**单叶**；同口径每 pass 1.84 s vs 134.34 s，
   整 cell [EST] 2.99 h。**旧“0.91× 同量级”是单叶 vs 整 cell 的错比，D5 也
   OVER-BAND，已入 pq §8 ERRATA。** 六维桥 `wt0_13067_LLLLLLLL_pass` 仍 1 error
   （`fTop_eq`）；1/80 pass、0/79 glue；不闭债、不落库；下一步
   `wt0-bridge-w1` + 2 叶 sibling/glue pilot。
   **成本解剖（2026-11-29，零 Lean，`wt0-cost-recon-w1`）**：成本 ≈ 1.14 M instr/源字节
   （算术只占 0.001%），import 地板 3.40–3.62 s ⇒ 3 模块/叶“清零也过不了 3.7 s”；
   路线 (a) per-literal `decide` **NO-GO**（按卡基线 D3 仍 3.7–5.2×；路线判否靠
   时间论证，不依赖 D3），路线 (b) verified checker
   **仅在“不落端点字面量、内核重算”形态 GO**；10 节点 gate 已转达 checker，实测
   `decide` 在 `ℚ` 上 STUCK（`Rat.*` 是 `@[irreducible]`）⇒ 必须 Int/Nat 定点。
   **D3 ERRATA**：314,875 B 是七个直接二阶/CSE 机制的合计（80 pass 共享算法，
   非 per-pass 数据）；per-pass 同口径 **UNRESOLVED**，“909×”是错误外推，11.4×
   也是实例 vs 机制的口径错配。**D5 仍 73×，不落库判词不变。**
   **跨 prover 调研（2026-11-29）结论**：R1（一叶一 verified checker、Int/2^256
   内核重算）= 首选，正是 checker 车道；R3（高阶 Taylor/仿射）只修叶数轴，
   wt0 叶数 1:1 不受益；R4 native 仅对照。详见 pq §8 2026-11-29 条。
   **R1 预注册卡（2026-11-29 `wt0-checker-parity-card-w1`）**：判 **UNRESOLVED**；
   D5 须按 **cell 级**（cell ≤295.0 s = 2× / ≤177.0 s = 1.2×，**待用户批准**），
   单叶模块口径算术不可行；且 **R1 只覆盖 pass，不含 79 glue**。264 节点车道在
   10 节点 gate 与口径批准两者到位前不发。
   **checker 修复轮（2026-11-29 `wt0-jet-checker-w1`）**：10 节点 gate **净 0.07 s /
   2.0 G ⇒ 1.2× PASS**；matan oracle 根因已修（旧 3/2 项 vs 叶 P9/PU9），6 个 matan
   节点与叶 `hv` 全匹配，重生 `s_264` 证得 `(X263.v.lo).n = hv263`；通用 `NLICert`/
   `checkNLI` 层落地，wt0 为首实例。**忠实 264 节点 net 0.25–0.29 s / 9.8–11.1 G**
   （258/264 内核重算 + 6 matan `dLit`）。**Round 2**：(c) 只证消费通道**零收益**
   （父节点都消费十通道）；(b) `stepSqrtBox`/`stepInvBox` 草稿未落（二轮同一区域止损）；
   sqrt 已 20.7→15.3 G，22 个 sqrt/inv 仍 ≈7–13 s。已转 `wt0-jet-box-w1` 做 box 参数化
   step；完整 264 叶仍未装配。
   **box-step 轮（2026-11-29 `wt0-jet-box-w1`）**：`stepSqrtBox`/`stepInvBox` 落地；
   sqrt 节点 **2.86 G**（原 15.3 G；根因是 inline `(by decide)` 重复 5×）；
   **完整 264 叶编译**，258/264 `JetEq` 证明 + 6 个 matan 显式假设，`wt0_leaf_pass`
   **标准三**，root = `hv263`；**15.30 s / 210 G / 7.40 GB**，net 11.6 s vs 3.7 s =
   **3.1× over**。瓶颈转为 `JetEq` 链超线性（尾 64 节点 1.47 G/节点）；同 DAG 纯数据
   仅 0.4 s ⇒ **通用 `checkNLI_sound` 是结构性解**，channel-level `JetEq` 是 est. 5–6 s
   的中间步。完整叶是**条件定理**（6 matan 假设），`dMatan` 未做。
   **通用 soundness（2026-11-29 `wt0-generic-sound-w1`）**：`NLI2.checkNLI2_sound`
   **闭合，425 行，标准三**；wt0 实例 = **一个 `decide +kernel` + 一次应用**，
   264 个 `JetEq` 链消失。独立复编：shell 3.19 s/38.15 G、leaf 3.17 s/38.5 G、
   `Wt0Instance` 12.12 s/155.9 G ⇒ **net 8.9 s/117.8 G，2.4× over 3.7 s**，
   但已是 JetEq 叶 net 11.2 s 的 **0.76×**。剩余成本在 fold root 的 `dSlackOk`
   （8.1 s/85 G，kernel 每次投影重新 force fold）；修法 = cert 携带 per-node
   jet 字面量 + `evalStep2` 校验，cert 从 checker 产出，预计 **~3.0 s 进 2×**。
   `wt0_generic_pass` 是关于 `(sRoot …).f`，与 `f263` 同函数但非 `rfl`，需
   nf-alignment；不是 soundness 问题。
   **literal-cert 轮（2026-11-29 `wt0-generic-literal-w1`）**：checker 自身 `dOp` 已能
   产出 264 jets（node 263 `v.lo.n` 与 `s_264` `gate_eval` 逐位一致）。**per-node
   字面量 + `evalStep2` 校验 = 27.46 s/344.4 G（2.1× 回归）**；root literal + 等式
   校验 = 13.64 s（≈ baseline）。baseline 编排者独立复编 12.87 s/159.2 G/6.82 GB
   ⇒ **net ≈9.35 s/119.2 G（2.6× over 3.7 s）**。根因：kernel 无 memoisation，
   字面量只省 projection、不省求值；`decide (rootLit = root)` 与 computed-root
   `dSlackOk` 同价 ≈5.1 s ⇒ **任何 sound root check 的地板已高于 3.7 s，2× 在本
   one-decide 架构下不可达**（Gate 不可达，不是未达成；需用户裁决）。`f263` 对齐
   **BLOCKED**：`AlignKit.lean` 248 行、标准三（`stdStep_f`/`fold_map_f`/`sRoot_f_eq`），
   但 concrete fold 在 128 元累加器撞默认 `maxRecDepth`；编排者独立复现根因
   `idxGetG` 的 `prev.length - 1 - i`（`Nat.sub` 非尾），最小修法 = `idxAt` +
   每节点字面位置 + fold invariant（不改陈述/不提限）。6 matan 仍假设；未落库。
   **fused 轮（2026-11-29 `wt0-fused-checker-w1`）**：`checkNLI3` fused single-read
   已证 sound（`checkNLI3_imp_checkNLI2`，复用 `checkNLI2_sound`；标准三、零 sorryAx；
   `checkNLI2`/`Wt0Instance` byte-identical），但全实例 **净中性**：fused net
   **9.2–9.8 s** vs baseline 9.82–9.87 s（instr +0.4%）。**决定性上界**：去掉全部
   inv/sqrt side-condition 的 unsound ceiling 仍 **8.50 s = 4.6× HOL**，比 5.53 s
   高 1.54× ⇒ **本架构无 fused 变体可进 3×**。分解：Hessian 单通道 **56.9 G**、
   `dSlackOk` +62.3 G、elaboration 2.7 s。**剩余唯一杠杆 = DAG 分段**：prefix 224
   nodes 21.6 G vs 264 85.2 G（last 40 nodes **63.6 G**）；需 generic root-`JetEq`
   提取 + 分段实例 **~250+ 行**，超 stop-loss，待批。
   **对齐轮（2026-11-29 `wt0-align-w1`）**：默认 `maxRecDepth=1000` 下证
   `sRoot_f263 : (sRoot …).f = f263`；`wt0_leaf_f263`/`wt0_leaf_f263'` 标准三，
   `wt0_leaf_generic` byte-identical；`Wt0AlignP` **57.3 s / 1.31 T / 8.51 GB**
   （proof 不含 `lo/hi/cq/wq` ⇒ 若 cell-shared 可一次复用）。**ERRATA**：根因是
   `List.length`，不是 `Nat.sub`（字面量 sub 通过；`bigL.length=264` 失败）。
   **cell 轮（2026-11-29 `wt0-cell-pilot-w1`）**：3 pass（id 9/80/158）共享
   `sRoot_f263_share`，无 per-pass `Wt0AlignP`；cell marginal **7.10 s/pass**，
   cell D5 `(80×7.10+58.35+4.60+3.38)/147.508 = 4.30×`（5× 内）。但 **9 个 sqrt
   端点与 cQ/wQ 不可共享**（pass-0 节点共享 79/80 失败、union-widen 61/80 失败）
   ⇒ R1 卡“cell-shared”假设推翻；cell cert 源 603 KB、olean 38 MB（R1 目标的
   10–542×）。仅 3/80 kernel-checked，77 靠 exact replay；6 matan、79 glue 未动。

**暂停时资产**：原版 80/79 Python 候选树、复放器、439 行标准三二阶 kit、算术小探针。
**暂停时边界**：Lean 0/80 pass、0/79 glue；原六维桥、叶 olean 和 case 级公理均不存在。
不得继续扩大 52.8 MB 发射器，也不得以“剩余错误已修”编造未重编译的进展。

### 10.3 QITNPEA：SAFE-CSE 首叶突破，六维 kit 有效，Lean 叶与原桥未闭合

1. **旧一阶 hull-TM 复刻出局**：`qitnpea-hol-replay-w1` 的外部 bb_arb 树相对 HOL 选定 case
   的叶数和源码均远超带宽，叶模型也与 HOL 二阶 Taylor+CSE 不同；stage-B 从未形成，
   Lean 内核覆盖为 0，判 PARTIAL + OVER-BAND。
2. **严格二阶首次尝试暴露 CSE 级联怪癖**：原版 `find_and_replace_all` 在通用探针上会
   让无共享左子树在同轮被改指；Python/OCaml 双跑一致。真实 azure 项形是否触发该现象
   仍 UNRESOLVED，**不能据此判 HOL 原证或 QITNPEA 有错**。首次 HOL 工具链移植按结构性止损停止。
3. **SAFE-CSE 首叶成功**：`qitnpea-safe-cse-leaf-w1` 改为只共享经结构相等确认的真实重复子式。
   编排者独立复跑确认：delta 数值污染消失，13/13 个 DFS 访问节点开/关各通道逐位一致，
   case 13031 在第 13 节点、depth 12、f1 通道得到负上界；根盒 12 次分裂可精确重建全部叶端点。
   这只是一枚 RECONSTRUCTED-LEAF，原同序首叶与 safe 提交集是否等于原版仍 UNRESOLVED。
4. **六维二阶 kit 成功**：`qitnpea-hol2-lean-leaf-w1` 留下 `QitnpeaTaylor6` 与
   `QitnpeaKit6` olean；后者尾部 30 条公理输出全标准三，覆盖六变量 Taylor、Fin-6 jet、
   `mem_VBq6/mem_PBQ6`、组合子、`pos_of_slack6`、arctan 与常数链。
5. **但 Lean 首叶未证**：十轮叶编译全部 RC=1，末轮剩 hev/heb 的 roundOut-defeq、
   hw6 的 max 情形和 slack6 数值等式；叶 olean 不存在，pass 含 sorryAx。
   显式 x-space f1 也没有接到仓库 prep/bank 定义，故 case/bank 覆盖均为 0。
   经 kit_compile1–96、leaf_compile1–10 后按结构性止损停止，不再做文本级续补。
6. **三探针隔离（2026-11-28 `qitnpea-hol2-probes-w1`，零 patch）**：按 §10.4 门槛把
   `hev`/`hw6`/`slack6` 做成最小探针。六维 kit 源逐字节复编 RC=0（`QitnpeaTaylor6`
   12.73 s / 2.73 GB；`QitnpeaKit6` 10.04 s / 3.37 GB），30 条公理全标准三。三探针
   **按现发射器全 FAIL，但按最小修法各自 PASS**：
   - `hev`: 发射字面量 = 镜像未舍入基值，kit 值差 `lo +326/2^256`、`hi −338/2^256`
     （更窄，不是 sound outer bound；首分歧 `j2 = hRat6 (57/10000)`）；`rfl` 在 2^256
     尺度不可归约；修法 = 逐节点 `floor_eq_of`/`ceil_eq_of` + `norm_num`
     （`ProbeHev` RC=0 3.60 s / 3.21 GB）。
   - `hw6`: 文档“max 情形”不准；`w=max(c−lo,hi−c)` 六轴全 `norm_num` 可过（轴 0/2 是 tie）；
     真正失败是 `linarith` 在 `h3:lo−c≤x−c` 上的 cast-atom 消去；修法 = 分支界 +
     `neg_le_neg`/`sub_le_sub_right`（`ProbeHw6Fix` 6/6，2.20 s / 3.06 GB）。
   - `slack6`: 同 `rfl` 不可归约；发射字面量 == emitter slack（0.0020295396809705967），
     kit 语义 slack 差 **−2.703e-17**（仍正）；修法 = `qB z` 形状
     （`ProbeSlack` 2.15 s / 3.13 GB）。
7. **2026-11-29 叶数/阶数勘正（`nli-hotaylor-recon-w1`，零 Lean）**：QITNPEA 的
   **62.2× 是 order-1 `bb_arb` replay**（14,676–19,234 叶 vs HOL 309）；当前
   **order-2 SAFE-CSE 已 312/309 = 1.01×**，叶数轴早已由表示闭合。3–6 阶
   **NO-GO**（0× 叶数、per-leaf 3×–33×）。**真正杠杆 = order-2 centered**：
   当前 bound 的 Hessian 通道 `C` 占 `B+C` 72%，但 `ddf` 比真 Hessian 宽
   107–192×（6,552/6,552 区间跨零）；根盒 order 1 不过（+4.001e-3），
   **order 2 过（−2.769e-2）⇒ 312→1 叶**（remainder 30× 松则 8 叶），
   per-leaf 1.04–3× ⇒ net **13–104×**。**centered 卡（2026-11-29
   `qitnpea-centered-card-w1`）判 UNRESOLVED，不是 Lean pilot 的 Go**：真函数
   box-sup R3 在根盒 = 3.76× 点值（2.2659e-2 vs 6.0235e-3）⇒ 根 bound −1.106e-2 < 0，
   1 叶在采样下成立，但离 5.60× 预算只剩 1.49× 余量；**DAG-certifiable R3 从未测**
   （`ddf` 先例 17.2–24.7× 幅值 / 107–192× 区间），可能 3–28+ 叶。D1 是
   STRUCTURAL-DIFF（整盒 1 证书 vs 309 pass，不是 1:1；309 本身是污染叶数，正确
   replay 312/311）；D5 口径分叉：1 叶墙钟 0.458–1.328×、CPU 3.42–9.92×。**零 Lean
   `R3_cert` 探针（2026-11-29 `qitnpea-r3cert-probe`）**：1 叶路线 **NO-GO**——根盒
   `inv(sqrt(4 x_i DELTA))` 的包络跨零（DELTA 区间 `[114.05,580.27]`，67% 宽），
   `R3_cert(root)=+∞`；N13 叶盒 `R3_cert=5.8597e-3`（叶点值 106.1×，但只占根预算
   0.1738）。同一 jet 用 `f(c)+q_max+R3_cert(B)` + 自适应二分 **106 叶闭全根盒**
   （max depth 10，worst 4.68e-4），比 312 叶少 2.94×；但每叶 105 通道 ⇒ 证书内容
   **11,130 vs 8,736 = 1.27× 回归**（WITHIN-BAND，须声明）。`q_max` 必需；96.6%
   根 R3 来自 6 个 `DIH_i` atan 分支。下一步 = Bernstein-DELTA/`atan2` 零 Lean 改形
   或 card v2（106 叶），**不派 Lean pilot**。WKGUESB 同法 **NO-GO**：remainder 占
   93.6%，但嵌套链指数渐近 **k≈0.45**（guard/branch-point，不是 Taylor 幂）；
   74× 叶数余量属 divisor-validity（47% 内部节点 `div越零`），非阶数可达。
   **判词：restart gate = BLOCKED as emitted**（重发同一首叶仍失败），但三个机制已隔离并
   通过；emitter v2 规格 = `round_out` 覆盖 rat/coord/const/comp + `qB z` 字面量 + 逐节点
   `floor_eq_of`/`ceil_eq_of` + 分支界 `hw6` + 一元盒精确 `isqrt`（float `sqrt_outer` 在
   2^-256 加宽后不再 outer，sqrt 节点 #8 自触发 assert；`atn`/`inv` side condition
   UNRESOLVED）。`heb` 是 `slack6`+`hev` 的严格超集，不单列。
7. **emitter v2 单叶重发（2026-11-28 `qitnpea-emitter-v2-w1`，工具件落库 `2cee63b7`）**：
   按上一条规格实现 `jet6_v2.py` + `emit_leaf_v2.py`，把 case 13031 / N13 的同一
   SAFE-CSE 重建首叶（416 节点）重发：
   - 三探针正向 3/3 RC=0、负向 3/3 失败且错误数与 D 车道**逐项相同**（3/3/2）；
   - 叶 4 模块串行 RC=0 / 0 error（444 s；峰值 9.55 GB；单文件 416 节点在 19.5 GB
     时主动 kill，故分片 ≤ ~110 节点/模块）；
   - `#print axioms case13031_n13_pass_v2` = `[propext, Classical.choice, Quot.sound]`；
   - soundness 自检：11,648 通道字面量 + 44 unary + 2,905 VB/PB **0 mismatch**；
     `v54` 与 D 的 `litKit` 逐位相同；slack **+2.03e-3**（比 v1 / D 参考低 2.28e-8）；
   - **判词：restart gate PASSED for ONE leaf**。仍是重建叶（非原 309 认证成员），
     case/bank/债 0 闭合；全 case 需 per-leaf box 导出或另立重建章程。
   **新增负结果**：atn 平凡 sound 参数（`r2=0, R2=R=1`）使 slack 变 **−5.42e-3**；
   `Fraction` 打印必须 `numerator/denominator` 成对；2^-256 尺度上 ℝ `norm_num`
   不可靠（ℚ 可过、ℝ 变 `⊢ False`），一律 ℚ + `exact_mod_cast`。
8. **CornerTable 通用件（2026-11-28 `nli-corner-table-w1`，落库 `a159ee20`）**：
   把表探针的 T1–T4 折出通用 API `Kepler.Nli.CornerTable`（`RowCert` /
   `checkRows` / `checkTable` / `cornerLB_two`），QITNPEA 表成为第一实例
   （4 模块；8 条公开 statement 与快照逐字相同）。`checkRows_decide` =
   `[propext]`；`cornerLB_two` / `rowComp_sound` 等标准三；新增
   `cornerLB_two_closed` 由落库 `Gamma4Val` 引理消去三条 bracket 假设，
   **无外部输入、标准三**。仍是两角点样本，不闭合 309 case / 13 条债。
9. **309 叶数据侦察（2026-11-28 `qitnpea-leafdata-recon`，零 Lean，快照 21 MB/1,221 文件）**：
   - **导出**：case 13031 的 309 叶 per-leaf 盒/路径在现有任何产物中 **0/309**；
     唯一真实 per-leaf HOL 资产是同族 case 13037 的 **248 叶全导出**
     （`fat1-terminal-export-w1/out/result_tree_2028.json`，495 节点，
     `domain{lo,hi,y,w}` 精确 ifloat + `f/df/ddf/upper/lower`）。
   - **重建**：SAFE-CSE 复放器确定性（两次全跑逐字节同）；全树重放 case 13031 =
     **312 pass / 311 glue**（617 节点，38.8 s / 36 MB），叶盒两两不交且体积和
     **精确等于根盒**；首叶与已验收 `first_pass_leaf.json` **19/19 全等**；
     312 叶最小 schema `qitnpea-leaf-v1` 全部通过，emitter v2 原样接受干跑。
   - **ERRATA（最重要）**：原 azure/HOL 运行的 informal `f/df` 通道被
     `find_and_replace_all` 的 CSE 级联改指**污染**（此前 UNRESOLVED）。独立
     80 位 Decimal 在 4 个真实导出叶裁定：真值 `f1=−0.080415628`、
     `∂1f1=−1.634e−5`；原版导出 `f=−0.086072444`、`∂1f1=−2.0226e−2`
     （f 偏 0.006–0.010、梯度偏 3 个数量级）；SAFE-CSE 复放与真值 1e−8 内一致。
     旁证：13037 真实根盒重放 **495/495 路径的盒/glue 轴/split 点逐位相同**，
     仅 17 个判定不同（原 pass / 正确求值 split），231/231 共同 pass 叶的
     `f/df/upper` 不同；legacy-CSE 消融 199 glue / 0 pass（过度污染）。
     ⇒ **原 309/308 是被污染搜索的叶数，不应再作为 Lean 目标或验收口径**；
     sound 覆盖 = **312/311**（RECONSTRUCTIBLE）。
   - **kit 可闭性风险**：冻结 kit 对 312 叶 **PASS 279 / NOTPASS 27 / atn |t|>1 ERROR 6**；
     27 个 NOTPASS 分裂 1 次即 2/2 PASS，6 个 atn 叶分裂 2–4 层后仍 13 子叶卡住
     ⇒ kit 可闭集 = **364 PASS + 13 blocked（377 叶）**。根因：kit `errq/2` 比
     informal `error/2` 松 ~5.8e−3；`atn_box` 只覆盖 `|t|≤1`。13037 的 248 叶同样
     214 PASS / 22 NOTPASS / 12 ERROR。
   - **成本**：数据侧 8 case `[EST] <20 min`；Lean 侧 312 叶 × 444 s ≈ **38.5 h 串行 /
     ~12.8 h@3 lanes**、源 ≈3.4 GB；相对 HOL `Time 1003 s` ≈ **138×**，属
     STRUCTURAL-DIFF 量级 ⇒ 量产前必须单列 parity 卡并由用户明批。
   - **下一步（未开工）**：① kit `atn` 加 `|t|>1` 分支；② emitter f2 叶 +
     参数化定理名；③ 若要“原 309 叶”权威数据，需重跑一次 instrumented HOL
     工具链（单 case 实测 386.6 s，需用户明批动工具链）。之后才谈 312/311 量产。
10. **SignCert 缺口 A/B 落库 `c308f097`（2026-11-28 `nli-signcert-gapA-w1`）**：
   单文件 `Gamma4SignAtomEval.lean`（1,404 行，RC=0 / 0 error / 101.1 s /
    6.94 GB / olean 19.4 MB）：
   - **缺口 A 全闭**：`dih2y1..6_eval` **6/6**；12 个 x 空间原子
     （`dihX1..6_eval` → `g4dDihX1..6`、`dih2x1..6_eval` → `ztgDihX2_x1..6`）
     **12/12**；11 个叶子恒等式（Δ/Δ4/Δ5/Δ6、g4dDX1..3、upsX、g4sP44、q1、
     √(4x₁Δ)）**11/11**。
   - **缺口 B 全闭**：`lm_eval` 六腿 + `dihY1_eval` + `g4cpD2_6_eval`（`L=−50/13`），
     并把 `g4cpS2_6_eval`、**`g4cpCurv6_eval` = `V2 − (2mm1/π)S2 + (8mm2/π)D2`**
     接成单条实值闭式。
   - **缺口 C 部分**：样本 `hcurv` 在 **`(2, 2.017578)`** 用 8 个重叠子盒 +
     `SignCertIcc.glue` 真闭；全窗口 `(2, 2.4635)` 当时未闭。`#eval` 实测
     `0−curv6` 首盒随宽 **O(w)**（不是 O(w²)，`Σ|f'|≈90`），`w≤1/256` 才
     `lo>0` ⇒ 全窗口 **119 个无重叠 1/256 盒**，`#eval` 119/119 过、
     min lo=+0.1467；单盒内核 ≈11 s / 5.8 GB ⇒ 全窗口 ≈22 min 内核 / ≈480 行
     （**超 450 行止损线**）。更省替代 = centered/mean form，
     把 O(w) 压成 O(w²)，当时估 **11 盒 / 130 行 / 2 min**。
     **2026-11-28 更新：全窗口已由 `Gamma4SignWindow`（`f433312e`）用 51 个
     自适应 dyadic 盒真闭；centered/TM 实测结构性不可用，见 item 11。**
   - **公理**：49 条恰标准三 + 2 个内核 `decide` `[propext, Quot.sound]`，
     **零 `sorryAx`**；无 importer ⇒ Text/Final 锥不变。
   - **ERRATA（推翻前车道判词）**：467 KB 域恒等式**不需要**
     `div_eq_div_iff` + 非零假设；真因是 (a) 影子 `C 4` 经 `Dyadic.toReal`
     给 `(↑4:ℝ)` 而实数侧是 `OfNat 4`、`ring` 把 `√` 当不透明原子；
     (b) `simp only [IExpr.evalReal,…]` 顺手展开 `deltaX/upsX` 使两侧正规形不同。
     正解 = 全展开 + `push_cast` + `ring`（零非零假设）；组合型原子用
     `generalize` 分层，12 条全展开会 108 s/13.7 GB，分层后整文件 8.25 s/6.31 GB。
   - **验收雷区（已入 pitfall 登记 PR-67）**：`grep -c "error:"` 漏
     `error(lean.dependsOnNoncomputable):`（olean 静默不写）；`lean -o` 的文件名
     必须等于模块名，否则 RC=0 也不写产物。验收三件 = 宽 error 扫描 + olean 存在
     + `#print axioms`。
   - **下一步工单（已被 item 11 取代）**：`signcert-curv6-119-w1`（119 盒，≈22 min/≈480 行，
     超止损线需明批）或 centered form（≈11 盒/130 行）。之后才是 5 维 `hcurv` 与 12 片批量。

11. **V4 y6 全窗口 `hcurv` 落库 `f433312e`（2026-11-28 `signcert-curv6-centered-w1`）**：
    `Gamma4SignWindow.lean`（430 行）证
    `∀ t ∈ Ioo 2 2.4635, g4cpCurv6 (5/2)(9/4)(5/2)(11/4) 2 t (−50/13) ≤ 0`。**方法不是
    centered**：TM 在 `w=1/256` 的 `err=15977.3`、loBound ≈ −1e5（`(A·u)²≈2.5e11`
    与 ~9 个数量级相消，err 与盒宽解耦）；符号导数 344,189 节点、K≈1.6e3 ⇒
    30–60 min/盒。实际证书 = **51 个自适应 dyadic 盒**（宽 15…40/4096，零重叠，
    覆盖 `[2,631/256] ⊇ (2,2.4635)`），每盒 1 条内核 `decide` + 1 条
    `SignCertIcc.glue`；最小余量 +0.000901（盒 3）。编排者独立复编 **RC=0 / 0 error /
    644.94 s / 6.46 GB / olean 664,240 B**；6 条 `#print axioms` 全标准三，零 `sorryAx`。
    **不闭任何债**；12 片 V4 批量与 5D 盒未动；SORRIED −0。ERRATA：车道内 51 盒
    批准因 UI 未同步到编排者，用户 2026-11-28 已确认。

12. **DELTA/Bernstein 收窄（2026-11-29 `qitnpea-delta-bernstein-w1`，零 Lean，UNRESOLVED）**：
    根盒死因不是 DELTA，而是 `sqrt`→`inv` 链的双重过估：`VB(sqrt(4x·DELTA))`
    `[-112.3,298.0]` vs 真值 `[65.6,114.7]`。**natural operation ranges**（单调
    sqrt/inv/atan、双线性 mul、和 add，与 Taylor 包络取交）单独给 21.7×（t=1/2），
    106→85 叶；**exact poly nodes**（DELTA/delta4/4x·DELTA：二阶偏导多线性 ⇒ E 精确，
    三阶为常数 ⇒ T 点区间）再给 1.04–1.41×，85→**73 叶**。根 `R3_cert` 有限
    **72.7083**（仍是 5.60× 预算的 2,156×，1 叶仍死）；73/73 全闭，max depth 10，
    最坏余量 −1.5195e-3；内容 **7,665 vs 8,736 = 0.877×**（node-aware 0.480×）。
    `atan2` 改形 sound 但 1.01–1.34× 更差，否决。≤30 叶需 λ≤0.28（R3 均匀再压
    3.6×）；point-value floor 4 叶 ⇒ 结构未封死，缺口是九项 cancellation，只有
    affine/centred 表示能破。**ERRATA**：DELTA 真值上界 518.048343，不是 580.3。
    **编排者独立复跑** `dfs_p.py`：145 cells / 73 leaves / 0 fails / 262.7 s，
    worst −1.5195e-3 / worst path 与车道逐位同。未落库、SORRIED −0。
    **card v2（2026-11-29 `qitnpea-centered-card-v2`）**：D5 墙钟
    **33.5×–121.2× HOL**（point 66.3×；CPU 250×–905×）；3× 带只允许 1.8–6.5 叶，
    73 叶超 11–40×；D4 66.6 GB [EST] vs literal 下界 106.2 MB = 627×；
    整卡 **OVER-BAND**，按用户裁决记录并暂停，不投 Lean。

**暂停时资产**：SAFE-CSE 复放器、首叶完整 JSON 与独立重验证、六维 Taylor/kit 标准三证明；
emitter v2 工具链（`lean/scripts/qitnpeaemit/`）、QITNPEA 表通用 API 与两角点无条件界；
V4 y6 的 A/B 原子闭式与样本 `hcurv` 部分证书（`Gamma4SignAtomEval`）。
**暂停时边界**：Lean 单叶 0/1（2026-11-28 后：重建首叶 1/1 pass，仍非原认证成员），
case/bank 0；原 f1 桥未闭。
SAFE-CSE 是语义保持的表示修复，不宣称对旧 CSE 的逐位复刻。

### 10.4 暂停与重启门槛

- **2026-11-28 用户明批 `wt0-emitter-v2-w1`（选项 2）：本轮唯一授权在飞车道 =
  wt0 单叶 emitter v2（≤1 Lean，仅 case 13067/node id 8/`LLLLLLLL`）。QITNPEA 仍无
  授权在飞车道；两条任务都不得自动 resume 或扩大量产。**
- wt0 若重启：必须另立新卡，优先利用 439 行 kit 与 kit-true 数值，禁止续调一阶 dcT2
  或 52.8 MB 生成器；先给一个可审计的小表示单叶，不得直接量产 80 叶。
- QITNPEA 若重启：先把 `hev`、`hw6`、`slack6` 分别做成最小独立探针，全部通过后才允许
  重发同一首叶；六维 kit 保持不动，原 f1 桥另列义务，不能用显式表达式 pass 冒充 bank 覆盖。
  **2026-11-28 状态：三探针 + 同一重建首叶重发均已 PASS（§10.3 6–7），单叶门槛已满足。
  309 叶侦察（§10.3 9）进一步裁定：原 309/308 是被污染搜索的叶数，sound 覆盖 =
  312/311（确定性可重建，数据侧 <20 min）；但 312 叶 Lean 侧 ≈38.5 h / 138× HOL，
  且冻结 kit 只可闭 364/377（13 个 atn `|t|>1` 叶未闭）。⇒ 全 case 量产既受
  parity 门（需用户明批）又受 kit `atn` 分支阻塞；战役仍暂停，不自动 resume。**
  **2026-11-29 用户裁决：QITNPEA 记录并暂停**——DELTA 轮 73 叶/0.877×/root R3
  72.7083 入档；不投 Lean 量产；card v2（零 Lean）仅作记录。重启仍需新卡 +
  用户明批；1 叶仍死，≤30 需 affine。
- **2026-11-29 用户裁决（当前）**：接受 wt0 **5× HOL**（3× 带例外）；
  wt0 cell pilot **PASS 4.30×**（3/80 checked；对齐共享、cQ/wQ/sqrt per-pass）；
  wt1 cell checker 侦查 **GO pilot-gated**（D5 2.29×，1 箱 4.36 pilot 在飞）；
  QITNPEA 记录并暂停；新 NLI 车道（wt1/wt0）默认 **Lean 4.36**。详见 §11。
- 两条恢复后都仍须遵守：陈述不改、零新增禁造边、原 pp/分裂/终止参数、三轮结构性止损、
  parity 超带宽只能由用户明批。

### 10.5 快照索引

| 内容 | 快照 |
|---|---|
| wt0 原版候选树与一阶失败 | `/Users/zhangzhuo/c17_backup/lane_snapshots/wt0-hol-replay-w1/` |
| wt0 二阶 kit 与未通过双叶 | `/Users/zhangzhuo/c17_backup/lane_snapshots/wt0-hol2-cse-leaf-w1/` |
| wt0 算术侧修复、kit-true ERRATA 与超带宽失败 | `/Users/zhangzhuo/c17_backup/lane_snapshots/wt0-hol2-arith-leaf-w1/` |
| QITNPEA 旧一阶外部树与 CSE 首次失败 | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-hol-replay-w1/`、`/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-hol2-cse-leaf-w1/` |
| QITNPEA SAFE-CSE 首叶 | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-safe-cse-leaf-w1/` |
| QITNPEA 六维 kit 与未通过首叶 | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-hol2-lean-leaf-w1/` |
| QITNPEA 三探针（hev/hw6/slack6） | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-hol2-probes-w1/` |
| QITNPEA emitter v2 与重建首叶重发 | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-emitter-v2-w1/` |
| QITNPEA 表通用 API + 首实例 | `/Users/zhangzhuo/c17_backup/lane_snapshots/nli-corner-table-w1/` |
| QITNPEA 309 叶数据侦察（零 Lean） | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-leafdata-recon/` |
| wt0 generic checker / literal / fused / align | `/Users/zhangzhuo/c17_backup/lane_snapshots/wt0-generic-sound-w1/`、`wt0-generic-literal-w1/`、`wt0-fused-checker-w1/`、`wt0-align-w1/` |
| wt0 cell packaging pilot | `/Users/zhangzhuo/c17_backup/lane_snapshots/wt0-cell-pilot-w1/` |
| wt1 cell checker recon | `/Users/zhangzhuo/c17_backup/lane_snapshots/wt1-cell-checker-recon-w1/` |
| QITNPEA DELTA / card v2 | `/Users/zhangzhuo/c17_backup/lane_snapshots/qitnpea-delta-bernstein-w1/`、`qitnpea-centered-card-v2/` |

---

## 11. 2026-11-29 NLI checker 阶段：最新结论

> 本节是当前汇总结论；实时数字仍以 pq §1/§8 为准，历史叙述保留在 §1–§10。

### 11.1 通用 checker 已经成立，wt0 是第一个生产样板

- `NLI2.checkNLI2_sound`：425 行、标准三、零 `sorryAx`；wt0 实例 = **一个
  `decide +kernel` + 一次定理应用**，264 个 `JetEq` 链消失。这是本轮最重要的
  结构性结果：DTT 不需要逐字面量物化 proof term。**覆盖边界（census 2026-11-29）**：
  当前只覆盖 **1/47** 债（wt0）；42/47 是 6D，需先做 6D jet lift，见 §11.9。
- wt0 oracle 形态 net **9.35 s/pass = 5.07× HOL**；literal-cert **NO-GO**（per-node 2.1× 回归，
  root literal 净中性）；fused single-read **NO-GO**（net-neutral；unsound ceiling
  8.50 s > 5.53 s）。**用户 2026-11-29 明批 wt0 5×**（仅 wt0，3× 带例外）。
  **ERRATA（dMatan 收线后）**：5× 只覆盖 oracle 形态，而 oracle 形态不能关债；
  `dMatan` P9 无条件形态 leaf **28.41 s / 320.4 G = 13.5×**（raw 15.4×；六节点
  +13.3 s/叶 ≈2.2 s/node）⇒ **OVER-BAND**。lane 自报 11.7× 系 net 比率乘 raw 墙钟比。
  **cheap matan（P3）**：六节点 12.77→**9.53 s**（2.13→**1.59 s/node**）、slack
  3.8158e−3（81.1%）、`hcheck0=true`、标准三；**全叶投影 ≈11.8×**（decide 模块
  口径 8.96×）——仍 OVER-BAND；残余是 Hessian 形状，再降需 scalar-curvature 表示。
  **2026-11-29 用户明批接受 ≈11.8×**（仅 wt0，3× 带不变）；`wt0-cheap-432-w1`
  收线 **PASS**：4.32 无条件全叶实测 **10.74×**（10.10–11.57×；instr −12.9%），
  标准三、零 sorryAx，slack 3.8158e−3。**`wt0-cell-80-w1`（同日晚）**：
  **79/80 pass + 79/79 glue**，cell0 **D5 9.62×**；163 声明标准三；
  **pass 79（RRRR 深角盒）kernel 拒绝**（`dMatanOK` 负端点，模型 80/80 过）；
  **`wt0-pass79-fix-w1`（2026-11-29）收线 BLOCKED：细分无解**——顶角 child 真值为负
  （node 67 −8.19e−4、node 205 −4.54e−2），任何含角点的闭子盒 `dVB.lo<0`。
  **`wt0-matan-neg-w1`（同日晚）收线 DONE**：负支/跨零支 tag-8 DEF-FIX（order-9 artanh，
  **无 sqrt、无新 tag**）；pass 79 **无条件**，cell0 **80/80**，`cell0_root`/`cell0_hcell0`
  无 `h79`，bank 去 `h79`（R1 `pc3=f263![y²]` / R2 cell0 外 7/8 盒保留）；Audit80 163
  声明标准三、0 sorryAx；D5 **9.60×**（pass 模块 +1.5%）。
  **`wt0-cells7-r1-w1`（同日晚）PARTIAL**：**R1 已闭**（`wt0_pc3_eq_f263` 全域
  `y4,y5,y6>0`，比 `inCell0` 版更强）；7-cell `cover8`/`hrest_cells7`/
  `nliCell3QZECFICwt0_cells7` 标准三，bank 只余 **5 个 cell root**（cell2/4/5/6/7），
  `hrest`/`hbridge` 已消；**cell1（66/65）、cell3（59/58）kernel 真件**；
  cell2/4/5/6/7 在 shipped tag-8 `dMatan` 下不可认证（DP matan 实参 2.0–2.7，
  `dP3` 误差 0.1–1.5；细分无解）⇒ 需 **w-form t>1 DEF-FIX** + 有理 sqrt 数据；
  模型 526/520 是**漏算修复叶的投影，作废**。AuditCells7 **258/258 标准三、
  0 sorryAx**。
  **`wt0-wform-w1`（2026-11-30）DONE**：w-form t>1 值支 + tag-8 payload
  `p1=ql,p2=qh`；cell2/4/5/6/7 重发射 **60/64/84/40/160 pass**；5 roots 标准三；
  **bank `nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` 无假设、标准三**；
  AuditW **1,247 行、0 sorryAx**；cell0/1/3 源 byte-identical 并全量重建
  （Audit80 162/162、AuditCell13 380）。**D1 = 613/520 = 1.179× ⇒ PARITY**
  （ERRATA：章程 526 漏算修复叶；若 0<t≤1 也用 w-minus 可到 523/520=1.006×，
  后续 DEF-FIX）；**D5 = 11,341 s vs 8-cell HOL 1,959.22 s = 5.79×**
  （OVER-BAND vs 3×，优于 wt0 已批 11.8×）。**wt0 bank 已落库 `dfa7d044`
  （2026-11-30；57 模块 → `Kepler/Text/TaylorSecond/Wt0W/`；`Nli.lean:140` 真证；
  标准三、零 sorryAx；SORRIED 47→46，`nliCell3*` 全闭）**。
  R3 的 `2hminus` 界不在本定理签名（状态不变）。
  4.36 的 `sRoot_f263` 传输 6 种形式全失败 ⇒ 生产回退 4.32。**债已闭。**
- `sRoot_f263` **PASS**：默认 `maxRecDepth=1000` 下证 `(sRoot …).f = f263`；
  `wt0_leaf_f263` 标准三；`Wt0AlignP` 57.3 s / 1.31 T / 8.51 GB。**ERRATA**：根因是
  `List.length`，不是 `Nat.sub`；`idxAt` 同时绕过 length/sub。
- wt0 cell pilot **PASS**：3 pass 共享 `sRoot_f263_share`，cell marginal
  **7.10 s/pass**；cell D5 **4.30×**（`(80×7.10 + 58.35 + 4.60 + 3.38) / 147.508`）。
  共享边界：函数/DAG/对齐可共享；**9 个 sqrt 端点与 cQ/wQ 必须 per-pass**
  （pass-0 节点共享 79/80 失败；union-widen 61/80 失败）⇒ R1 卡“cell-shared”
  假设推翻。cell cert 源 603 KB、olean 38 MB（R1 卡目标的 10–542×）。
  **注**：4.30× 同样是 oracle 形态；含 dMatan 的 80-pass cell 外推 **≈11.9×**。
- 残余：**3/80** kernel-checked（其余 77 exact replay）；6 matan **已无条件**
  （tag 8，`MatanOracle` 删除，标准三）；79 glue 未动；无 per-pass context 模板。
- **通用 cell 层（2026-11-29，4.36 快照）**：`CellSound.checkCell_sound` 对 `β/E`
  全泛型（标准三）+ `NLI2.checkCellN_sound`（复用未改陈述的 `checkNLI2_sound`）；
  每箱一次 `decide +kernel`，cell 用 `simp`+`rfl` 线性组装。实测：真实 wt0 264 节点
  **24.03 s / 251 G / 7.0 GB** per decide；3 箱同 cert 23.84 s（term sharing）；
  fold-only 11.5 s、终端 `dSlackOk` +13 s；80 箱 ≈32 min 串行 / 16 min 双车道。
  **4.36 blocker**：`wt0_generic_pass` 最终应用撞 elaboration `maxRecDepth`
  （`hcheck0`/`hstep0` 绿；禁 `set_option`）⇒ 消费方用 `Wt0Check.hcheck0` +
  `Wt0InstanceND.hstep0`。

### 11.2 wt1 cell checker：侦查 GO，1 箱 pilot **NO-GO**

- 152 节点/箱 = 16 叶（3 coord + 4 constDC + 4 constI + 5 constQ）+ **87 mul /
  21 add / 9 sub / 13 inv / 6 matan**；无 sqrt/atan/log2/ite 树节点。
- 需 **12–13 个新 tag**（7 matan value + 5 matan partial + 1 Dlt corner），
  全部落在已落库 `_mem` 引理上。
- `checkCell := bs.all checkBox`，每箱一次小 `decide`（全体 221 箱单 `decide`
  外推 ~1.5 TB RSS，禁止）；`Wt1Glue.cover_all_flat` 只加 `∀ b ∈ allCerts` 对齐。
- D5 落库 60.84 s/箱；cell 中心 **22.11 s/箱 × 221 = 4,886 s = 2.29×**；
  乐观 1.40×、保守 2.85×；M1 形态 3.38× **NO-GO**。
- D3 43.5×→~2.9×（cover 3.01 MB = 62%，地板 1.82×）；D4 0.50×。
- **1 箱 4.36 pilot 收线：NO-GO**。`t_box` **32.84 / 33.77 s**（闸 28.982）；
  同日 4.36 L1 47.35 s ⇒ 比值 **0.694 / 0.713**（闸 0.476）；且
  `maxRecDepth 2e6`/`maxHeartbeats 32e6` 是**必需**的（删后 `s_pos` 与 `chk`
  decide 都失败）⇒ 默认深度下不可收。归因：fold DC 物化 ≈18 s、soundness+
  terminal+桥 5.4 s、两条对齐 `rfl` 3.3 s；per-box 地板 29.89 s。
- **可复用**：46/46 闭包模块 4.36 island 全 RC=0（≈700 s，最重 `NliBanks20`
  169.2 s）；1 处 proof-only 修 `DCMatan.lean:714-718`（`try push_cast; try ring`）。
- **重启条件/顺序**：先解决真实数据 + DC 的深度/成本（真需求 5000/8000，
  非 2e6；**不是 Dlt 驱动**）→ Pt value-only → 对齐 shape-level → 大整数字面量
  `norm_num`。**ERRATA**：Dlt 角数据化（原“第一刀”）**不会去掉提限**，只可能省成本。
  wt1 债已闭（L1 6.30×），本条只影响 cell 成本，暂不续投。

### 11.3 QITNPEA：记录并暂停

- 73 叶 / 内容 0.877×（node-aware 0.480×）；root `R3_cert = 72.7083`，但仍是
  5.60× 预算的 2,156× ⇒ 1 叶路线死；73/73 全闭、max depth 10、worst −1.5195e-3。
- card v2：D5 **33.5×–121.2× HOL（point 66.3×）** ⇒ **OVER-BAND**；3× 带只允许
  1.8–6.5 叶，73 叶超 11–40×；D4 627× 下界。**用户 2026-11-29 裁决记录并暂停**，
  不投 Lean 量产。
- ≤30 叶需 affine/centred 跨 summand（λ≤0.28，3.6× 收紧）；point-value floor 4 叶
  但不可认证。重启需新卡 + 用户明批。

### 11.4 WKGUESB：4.07×，方向是 checker 不是阶数

- HOL 234 叶 / 256.8 CPU·h；我方 ~100,000 叶 / 1,045 CPU·h = **4.07×**；
  3× 带下只差 **1.36×**。
- Taylor 3–6 **NO-GO**：0× 叶数、per-leaf 3–33×；remainder 实测 **k≈0.45**
  （guard/branch-point，不是 Taylor 幂）；74× 叶数余量属 guard/divisor 几何。
- 短期最优方向 = **per-leaf verified checker**（1.64× kernel 加速即可进 3×），
  不是提高阶数；中期 = divisor-validity / affine denominator；长期 = guard 几何。
  零 Lean checker 可行性普查尚未发。

### 11.5 `nliRestIXPOTPA`：NUMERICAL_ONLY，0.59 CPU·h 已作废

- 旧 0.59 CPU·h 是“γ23 单调角点归约”下的估算；该归约已被精确反例否决
  （A/B 在真盒与 F3∩F4，Fraction 证明 γ23 随 y2 严格下降；原定理未反证）。
- `ixpotpa-poly-w1` **BLOCKED**：v1 普通区间证书收口不可达；完整外证
  **0% / pending=1（全盒）**；未启动 Lean、无公理输出、SORRIED −0。
- HOL 原版：`allow_derivatives` 单调维数塌缩 + 61 片自适应分割，**45.4 CPU·h**
  （163,524 s）；我们的朴素 IA wrap ≈2340·w，会幻觉出 ~1e-6 宽细胞，3M+ 叶也不终止。
- 下一步只能是**非单调值证书**或**新的可证细分归约**；任何重启先过“完整外证零
  pending + 独立重放”闸。旧 SCOUT F7/F8/L-G1..G5 不得量产；不是 <20 CPU·h 候选，
  除非数学路线先解决。

### 11.6 当前 <20 CPU·h 候选（仅按 CPU，不含证明工程量）

> **ERRATA（census 2026-11-29）**：以下旧清单按 3D 单价估；实测 **42/47 债是 6D**，
> 需先做 **6D jet lift（28 通道）**。6D lift 后的 cheapest-5 见 §11.9。

- **高置信**：`nliCell3QZECFICwt0`（checker cell 0.3–0.5 h + glue [EST]）。
  `nliRestIXPOTPA` 的旧 0.6 h 锚已作废（NUMERICAL_ONLY），不作为当前候选。
- **中高**：`nliRestPEMKWU` / `nliRestTEWNSCJ`（旧 27.77 h；checker 3× → ~9 h）；
  `nliRestQITNPEAv24003532128`（33.82 h；3× → ~11 h）。
- **边界**：`nliRestQITNPEA1_1_2`（case 13031；73 叶 point 18.5 h，range 9.3–33.8 h；
  QITNPEA 暂停中）。
- **CPU 便宜但总工期不便宜**：ZTG 11 条（编译可能 <20 h，但 4–7 车道日）。
- 其余 Tsk/Ox3q1h/LP/Main/多数 QITNPEA/FHB/GLFVCVK4/BIXPCGW9 均 >20。

### 11.7 工具链（2026-11-29 用户裁决）

- 新 NLI 车道（**当前仅 wt1 / wt0**）默认 **Lean 4.36.0 + Mathlib `fc4f59e`**；
  缺的 4.36 olean/依赖就地补（单文件 island，禁 `lake build`）。
- 既有 NLI 代码不触碰可不动；需要时 **case-by-case migrate**，不要求全 NLI
  一次性升级；迁移不得改陈述/定义（除 SF/DEF-FIX）。
- **2026-11-29 追加（用户）**：4.36 的 `maxRecDepth` 阻塞**尽量解决**；实在解决不了，
  **wt0 leaf wrapper 回退 4.32 也可以**。解决/回退由 `nli-436-depth-fix-w1` 定论，
  回退面与消费规则以它的 `FALLBACK.md` 为准（4.36 仍覆盖 checker base/cell 层）。

### 11.8 下一步（按依赖排序）

1. **6D jet lift（结构性先决）**：`checkNLI2` 目前是 `Fin 3 → ℝ`/10 通道，而
   **42/47 债是 6 维盒**；lift 到 28 通道（6 coord + 6 grad + 21 Hessian）才谈
   tag 与实例。census 2026-11-29：零新 tag 可做的下一批 = 空（除 wt0）。
   **预研（同日晚）推荐 A′**：generic `Fin n` 写法、只在 `n=6` 实例化、3D 路径
   byte-identical；**1,150–1,300** 新写行 + 666 rename + 150 probe；41 条债
   **440 h [EST]**（除 WKGUESB）。**Step 0（同日晚）A′ GO**：n=6 full-matrix
   默认限额闭合；`∑` on `QR` 不可陈述 ⇒ `List.finRange` fold；6D 数据节点
   1.6/2.5 ms ⇒ **73 s/叶 [EST] NOT CONFIRMED**（叶级由 matan+terminal 主导，
   Step 4 实测）。**Steps 1–3（同日晚）PASS**：`NLI6.checkNLI6_sound` 标准三、
   零 sorryAx；`Steps` 零 `fin_cases`；small 6D decide 默认限额通过（正/负控），
   ≈0.19 G instr/28-通道节点；3D olean byte-identical。**Step 4（2026-11-29）PASS**：
   `matanSJetN`/`checkCell6_sound` 标准三；6D 首叶（229 节点/6 matan）
   **15.81 s / 134.0 G / 8.27 GB**；matan 4.4–4.8 G、terminal 0.08 G；
   264 外推 ≈19 s decide/~22 s wall（lane 12.5/16 s 算错，ERRATA）⇒
   **73 s/叶 [EST] 不成立（合成类）**；264 一次性 decide 撞默认 maxRecDepth
   （229 过）⇒ Step 5 分段 fold + 真实债 RQWUDDU。
2. **wt0 `dMatan` 已收线**（tag 8，6 假设 → 0，标准三），P9 代价 **13.5× ⇒ OVER-BAND**。
   **cheap matan（P3）已收线**：1.59 s/node；**4.32 无条件全叶 PASS，实测 10.74×**
   （10.10–11.57×；instr −12.9%），优于接受的 11.8×；slack 3.8158e−3。
   **bracket 路线到顶**；再降需 scalar-curvature 表示（10→5 通道）。
   **80-pass 生产线已收线（同日晚）**：79/80 pass + 79/79 glue、cell0 D5 9.62×、
   163 声明标准三；**pass 79 kernel 拒绝**（证书极限，模型 80/80 过）；
   bank 绑 R1/R2/R3；4.36 传输失败；**`wt0-pass79-fix-w1` 已证细分无解（BLOCKED，顶角 child 负值）**
   ⇒ **债未闭，下一步是负支 matan DEF-FIX（待批），不是再切盒**；然后 7 个 sibling cells。
3. **wt1 1 箱 4.36 pilot**（在飞）→ 过 28.98 s 闸后，再谈 221 箱；
   4.36 迁移地图先行。**注意**：4.36 的最终定理应用可能撞 elaboration
   `maxRecDepth`（wt0 已踩，见 §11.1）；`simp`→`rw` 之间需 `dsimp only`，
   `Set` 是 structure。
4. **补 tag（按 census 的依赖序）**：`matan_arm` 字段（12 ids）→ `dih`/`u·matan(u²)`
   变换 → `sqrt` `Nat` 见证 → `ite/bump` → 析取/坐标比较终端 → registry 终端。
5. **glue 机制**：wt0 79 glue 作为第一个样板；否则 cell 覆盖率卡在 80/159。
6. **47 债分族**：6D lift 后先 cheapest-5（§11.9）；QITNPEA 暂停、WKGUESB 最后
   （独占 1,912 h `[EST]`）。
7. **不重开**：literal-cert、fused、M1 shape-table、Taylor 3–6 阶、IXPOTPA 旧单调归约。

### 11.9 census 2026-11-29：47 债分类与成本

- ① tags 0–8 覆盖 **1**（wt0）；② 差新 tag **42**；③ 形态不匹配 **4**；
  ④ **0**。**42/47 是 6D**，wt0 是唯一 3D。
- `matan` **2.22 s / 26.8 G 每节点 [实测]**（wt0 六节点 +13.3 s/+161 G）；
  sqrt 2.86 G、inv 0.25 G、mul/add/sub 0.62 G；**matan 主导 41/42 条**。
- 42 条算术债总 `[EST]` **≈2,084 h（3D）/≈5,210 h（6D）**；**WKGUESB 独占
  1,912 h** ⇒ 其余 41 条约 **172 h / ≈430 h**（与 HOL ~5,000 CPU·h 同量级）。
- **T1/T2/T5 后** cheapest-5：`RQWUDDU` 0.01 h、`BIXPCGW7274157868a` 0.43、
  `QITNPEA1_1_1` 0.44、`PEMKWU` 0.53、`ZTGIJCF4_0_0_1_1` 0.55。
  **ERRATA（2026-11-29 `6d-rqwuddu-w1`）**：RQWUDDU 不是单债车道——dih 半边需
  `c²=tan²(0.76)` 多项式栈 **900–1200 行**（2–3× 止损）+ 5 格 cover + ~3.8 万格；
  0.01 h 只是 schema 齐备后的引擎口径。已落半件 `etaY_sq_gt_two_of_cell`（标准三）；
  bank 真（minimax +1.965703e−3）、无需 SF。其余 cheapest-4 同理，须先 T1/T2/T5。
  **T2 更新（2026-11-29 `nli-dih-t2-w1`）**：`dihP` 截 `Δ4` 后角盒 **1 cell/32 顶点**，
  `rqwudduClosed : bank_RQWUDDU` 标准三、零 sorryAx；6d 的 `(2.725,2.726)` cover
  缺口已补（角盒扩到 2.726，`EtaBranch` 零修改复用）。但 6 条 dih-only 里只有
  **RQWUDDU** 能由裸 dih 支闭；PEMKWU/TEWNSCJ/v2400 需 gamma23/rad2X；TXQTPVC
  （2026-11-30 `txqtpvc-6d-w1` + `gamma23-solidangle-w1`）：bank 真，但
  `txqtpvcPocket` **无条件 Prop 为假**——反例 `y=(2.60,2.40,2.38,2.79,2.40,2.39)`
  给 γ23=0.012284 <0.0171（dih 出窗；bank 由 disj4/5/6 成立）⇒ **ERRATA**；
  修正叶须带 `1.946≤dih≤2.089`（真但薄，16.6k in-window 样本 min 0.0306、
  margin 0.0135，采样未证）。`reference/flyspeck/` **无** T5/G1-G2 solid-angle
  terminal；TXQTPVC 是 Merge_ineq bank 条目（`ineq.hl:1241`），唯一 γ3f 下界
  由 7 个 bank 供给 ⇒「800–1200 行 terminal」前提证伪。独立逐 dih 包络
  **NO-GO**（整盒 −4.18 vs +0.0171；512 cell −0.895，≈310× 损失）；剩余路线
  = 每槽 `R=−Δ4/√(4x1D6)` 的 2/3 变量单调性 ⇒ **一元四次极值**。kit **816 行/
  34 声明**标准三（`Atn2Kit`/`Cell3`/`Pocket`）；`nliRestTXQTPVC` 仍 sorry，
  SORRIED 46。（`Pocket.lean` docstring 的 −2.08/50×/0.04 滞后，以 DELIVERY
  −4.18/310×/0.0135 为准。）**4.32 port 已落库（2026-11-30 `d579b5ea`）**：
  port delta = **1 行 import**（`PackingAuto21.Part01`→4.32 monolith）；
  编排者独立落库闸 4 模块 + `Nli.lean` 全 rc=0/0 error/0 sorryAx，
  `nliRestRQWUDDU`/`rqwudduClosed` 标准三，根面 589 不变；`:= sorry` 54→53
  ⇒ **SORRIED 48→47（46 nli* + hLP）**。（4.36 文件级 `Nli.lean` 仍差 4 个
  direct imports，见 §11.8。）
- schema v0：wt0 264/264 + 端点 4/4；wt1 两箱 152/152 结构行；缺口 G1–G11
  见 `~/c17_backup/lane_snapshots/nli-checker-census-w1/SCHEMA_GAPS.md`。
- **6D lift 预研（2026-11-29）**：A′ = generic `Jet(n)`（full `e : Fin n → Fin n → QI`，
  `JetEq` 去 `h`），只实例化 `n=6`；**1,150–1,300** 新写行 + 666 rename + 150 probe；
  `f_arith=3.05`、`f_matan=1.94`、聚合 2.55。**Step 0 实测（同日晚）**：A′ **GO**
  （n=6 full-matrix 4 例默认限额闭合，3.24 s/38.1 G）；`∑` on `QR` 不可陈述 ⇒
  `List.finRange` fold；**6D 数据节点 1.6/2.5 ms，3D/6D 不可分** ⇒ 预研的
  **73 s/叶 [EST] NOT CONFIRMED**（算术项高估 70–115×，叶级由 matan+terminal 主导）。
  41 条债 **440 h [EST]** 因此偏保守，Step 4 实测后再排产。**Steps 1–3（同日晚）
  PASS**：`NLI6.checkNLI6_sound` 标准三、零 sorryAx；`Steps` 448 行**零 `fin_cases`**；
  small 6D decide 默认限额通过（正/负控），≈**0.19 G instr/28-通道节点**；
  Probe 3.85 s / 44.08 G / 5.93 GB；3D olean byte-identical。**Step 4（2026-11-29）
  PASS**：`matanSJetN`/`checkCell6_sound` 标准三；6D 首叶 229 节点 **15.81 s/134 G/8.27 GB**；
  matan 4.4–4.8 G、terminal 0.08 G；264 外推 **≈19 s decide/~22 s wall** ⇒
  **73 s [EST] 不成立（合成类；真实债叶仍 open）**；264 一次性 decide 撞默认
  maxRecDepth（229 过）⇒ Step 5 = 分段 fold + 真实债 RQWUDDU（104/1）。
  **Step 5（2026-11-30 `6d-segmented-fold-w1`，PARTIAL + 表征修正）**：**Step 4 的
  墙被错误归因——fold 本身在默认限额下全 decide**（`p7_fold_take`：take 200/220/229/240
  全 true，编排者复测 13.35 s）；真正的墙是 **jet 数据 force**（`dVB`/`dPB`/`dErr` 沿
  数据链嵌套重算；预算 ≈60 个乘法链积、≈11 个求和加法）。交付 `Nli6d/SegKit` 277 +
  `SegChain` 263（文件在 `lean/Nli6d/`、声明在 `Kepler.Text.TaylorSecond.NLI6`）：
  `checkNLI6Seg_sound`/`checkNLI6Chain_sound` 标准三；big264Cert 默认限额下
  **95-mul 乘积链全过**（`preCheck264_1` 77 节点 / `preCheck264_2` 53 节点）+
  `firstLink264`（B+5 matan）+ 三条 10-node sub link，`ChainCheck264` 40.07 s/9.41 GB
  （编排者复测），六链定理 `[propext]`。**open**：`dSqrt`/`dInv`/线性求和 `dAdd` link
  即使 10-node head link 也挂——**逐 op 而非分段**（`qi_inv` 除法与 `dVB` force 本身在
  预算内）；更细分段无解，下一杠杆是**表示层**（tag-7 literal hand-off、无除法一元数据、
  balanced terminal——改变对象，需 DEF-FIX 级决定）。依赖未落库的 Step-4 `Nli6d/*` 集，
  现状不可落库。
  **ERRATA（2026-11-30 `nli6d-repr-w1` GATE PASS，本段两处修正 + 岔路闭合）**：
  ① **E1 模拟器缺陷（决定性，本车道发现）**：Step-4/5 发射器 `gen/cert6.py` 的
  `invFirst/invSecond` 实现 = `−I²`/`2I³`，Lean 落库语义 = `−(I⁻¹)²`/`2(I⁻¹)³`
  ⇒ 所有含 inv 的发射字面量（含本段 `h2`/`h13` 根与 95-mul 链数据）为**错值**
  （内核交叉核查证伪；模拟器已修 + 重发射）。
  ② **「逐 op 墙」再修正**：`dInv`/`dSqrt`/`dMatan`/`dSub`/sum-`dAdd` 单 op 在证书
  实际量级下**全部单独 decide**（探针 D6–D10 全 `[propext]`）——Step-5 记录的
  per-op 失败实为 E1 错值 + **E2 压缩链形状错**（`idxGetG` 截断 `Nat.sub`，
  累加器 `h::base` 读 cell ≥131 全截断到 head）。**真墙 = 累加器表示 O(k²)**
  （每段重比全部 cells，边界 ≈60–89 cells/decide）；修复 = 全字面量累加器 +
  只比新顶部 cells（`foldTopIsB`，信任类与 `checkNLI6Seg` 相同、零让步）。
  **章程三杠杆（tag-7 literal hand-off / 无除法一元数据 / balanced terminal）
  全部不需要**；**big264Cert 已在默认限额下全 decide**（`check264Acc` 一发
  43.7 s/13.5 GB，`AccCheck264.lean` 19 定理全 `[propext]`，Step-4 起 blocked 的
  264 对象关闭）。落库前置：Step-4 16 件 + Step-5 九件 + repr 7 件三批链 +
  `cert6.py` ERRATA 随批带入；路径迁 `Kepler/Text/TaylorSecond/NLI6/`。
  交付快照 `nli6d-repr-w1/`（167 文件 SHA 全验、0 symlink；patch 纯新增 7 文件，
  fresh apply clean）。
  风险：`Fin n`/`Finset` 归约（已过）、4.36 **maxRecDepth 墙**（本项目已修复 wrapper，
  28 通道尚未撞）、oleans 50–80 GB、per-box RSS 8–12 GB（≤2 并发）。**ERRATA**：
  checker 资产只在快照/pool，主仓 git 无 `Wt0JetKit.lean`/`GenericSound.lean`，
  6D lane 必须从快照 source 建。

## 1.28 四直挂拆债落库与三件收尾解封（`direct-split-w1`，2026-11-30）

- **落库 `088cc10c`（编排者全闸亲验）**：四直挂债拆 **496 条具名子债**（Ox 230 / LP 127 /
  T11 109 / Kc 30）；前台四债陈述单行逐字冻结（patch −4 行恰为四条 `:= sorry`），
  `#print axioms` 拆前主池 / 拆后 lane 池逐字节相同；回灌主池
  KcSplit→Nli→Assembly→Final 全 rc=0；根面 589 sha `b2b6ebff…` 同哈希。
  SORRIED 锥传导 46→**542**（文件直挂 50→542，512+30 编译器警告精确吻合）。
- **§1.7 修正两处**（rest/tsk/cell3/直挂 的族粒度对账仍有效，细化见 `SPLIT_MAP.md`）：
  T11 实拆 **109 非 100**（语句侧三方注册表 109↔109↔109 精确双射，「100/109」系
  Ids 侧查表口径）；Kc 实拆 **30 非 28 per-id**（前台语义原子 = 30；25 条非 azim id
  行级映射未盘点，与 §1.7 空白点③同类，移交 UNRESOLVED 不阻塞按 id 接线）。
- **施工发现（影响后续 Kcblrqc 接线）**：Assembly 脊柱 `dartDecEq2 [local instance 0]`
  实例盾使逐字转录的 Kcblrqc 合取原子与冻结前台体**非 defeq**（53 条
  instance-mismatch 实测）⇒ 30 条原子落**无盾独立模块**
  `Kepler/Nli/Assembly/NliKcblrqcSplit.lean`（import 面 = TameLp 同源）；
  后续按 id 接线必须沿用此布局。
- **三件收尾已解封发车（用户批「拆完立即解封三件可闭项：好」）**：
  `ox3q1h-linarith-w1`（§1.7 endgame 分支点名的 46 线性 linarith）/ `terminalv11-close-w1`
  （§1.9 census 路由的 3 MATH-REDUCE + 2 GLUE）/ `kcblrqc-slice1-w1`（切片①
  `nliKcblrqcAzimNontri` ↔ `2570626711`，legacy 证书 `C2570626711p200.lean` 接线）。
- **勘误（同日 `kcblrqc-slice1-w1` 收线）**：切片①判 **UNRESOLVED 停手**（零改动）——
  「接线」路线不成立：`C2570626711p200` 是 **279 叶角子盒小样**（`0588df21f`
  「全量 1,880,802 叶——只做小样」；y1-3∈[2.455,2.52]、y4 钉死、y5-6∈[2.39,2.52]），
  非全案盒 [2,2.52]³×{2.52}×[2,2.52]² 覆盖；且前台体是几何层陈述，HOL 桥四件
  （`CONTRAVENING_AZIM_DART_EQ_DIH_Y` 等）Lean 树全零命中。闭合两条现实路径
  （全量重发 ≈10,800 CPU·h 级 [EST] / 区域结构化 + 几何桥新数学）见快照
  `kcblrqc-slice1-w1/DELIVERY.md` §3；`NliKcblrqcSplit.lean` 接口注记已 comment-only
  勘误（编排者链复编 rc=0、根面 `b2b6ebff…` 不变）。三件可闭项实为两件
  （ox3q1h 46 + terminalv11 5 仍在飞）。
- **`ox3q1h-linarith-w1` 已收线+落库（同日 `6ed400a5`）**：46/46 CLOSED——树内真资产
  `Ox3q1hLin46.lean`（ox3q1h-nogate-w1 落库）证明配方内联（`nb17_hminus_bounds` +
  π d20 紧夹逼 + linarith；22/7 粗界会吃掉余量必须紧界），零新数学；SORRIED 542→496，
  §1.7 endgame 分支点名的「46 线性立即 linarith」至此兑现。
- **`terminalv11-close-w1` 已收线+落库（同日 `c25ef645`）**：5/5 CLOSED——2 GLUE
  （在库证书 + legacy `T11Glue`/`T11Proofs` 内联）+ 2 MATH 新证（`4828966562`
  e-线性四分支精确有理分离；`6459846571` 恒等式 `deltaY = x₄·P − 4(x₂−x₃)²`，
  P ≤ −3/100）+ 1 MATH legacy 真证内联；+2 import / +3 maxHeartbeats 披露偏离；
  SORRIED 496→491。§1.9 census 路由的 3 MATH + 2 粘合全部兑现。
  **2026-11-30 `786332a9`**：T11 ENGINE-LEAF 19 条真证后 **491→472**
  （开 426 + 已证 70；T11 子债 104→85，已证 5→24）；4.32 根面 589/`b2b6ebff` 不变。
  **过程雷区（登记册候选）**：车道首版 stale-base patch 会静默回退 `6ed400a5`
  的 46 条真证而 `apply --check` 照样 PASS——「闸 PASS ≠ 无回归」，同文件
  stale-base 必须内容级重拼复核。
- **6D 三批落地波（用户批「批」2026-11-30；批1 `ed756f2c` / 批2 `852f204d` / 批3 `e1dc1891`）**：
  Steps 1–5 + repr 全数在库，树迁 `lean/Kepler/Text/TaylorSecond/NLI6/`（41 文件）；
  `pipeline/nli6d/{cert6,acc6,budget6}.py` 带 E1 ERRATA 落库。**E1 影响面取证
  （编排者亲读 Sound.lean）**：`checkNLI` 每节点 jet 由 `evalStep` 从子节点重算、
  tag 5（inv）不读不比节点字面量、`Cert6Defs` 零 tag-7 literal 节点 ⇒ 模拟器错值
  **从未进入 Lean 数据**，Step-4/5 全部 `[propext]`/标准三定理原样有效；
  ERRATA 的作用 = 以后发射不再误判预算。`Measure264Blocked.lean` 不落（设计内
  负证据）。编排者亲验闸：批1 27 文件 + 11 soundness 标准三；批2 9 文件 +
  15 探针；批3 41 文件全量重编 + **Acc 全定理审计 51 条零 sorryAx**；
  4.36 根面 `textCapstone` 标准三不变（纯新增不进 Text 锥）。**41 条 6D 债的
  量产路由 = `checkNLI6Acc`/`checkNLI6AccRoot` + `acc6.py` 按 cert 参数化发射。**
- **E1 重发射（同日 `d9db52d0`）**：nli6d-repr 收线审计纠偏——`Cert6Defs` **并非零
  tag-7**（位置参数构造子；`ctrlCert` 6 + `termCert` 1 + `fctrl229` 6），8 个 jet
  字面量在树内为错值（termCert 根 + ChainData264 h2/h8–h13）；无定理为假（inv 由
  dInv 自算，错值仅被 termCheck 宽裕终端容忍）。修正模拟器重发射 8 行就地替换，
  编排者全量重闸（41 文件 rc=0、53 探针 0 error/0 sorryAx、`textCapstone` 不变）。
  附带：Step-5 链路线死路（`link264_1` 内核判 false）⇒ 保留、被 Acc 路线重覆盖；
  `cert6.py` nth_tail 越界语义不忠实 UNRESOLVED；`chain6.py/seg6.py` 不在树内
  UNRESOLVED。

## 1.29 搜索侧考古与四族卡片（`hol-search-recon-w1`，2026-11-30，方向 1）

- **三层复合机制**（MECHANISM_TABLE.tsv 22 条全带 file:line）：① 陈述层除维
  （Xconvert 164 条 / Branching 43 / Split@2h0 25 / 手工对称 wlog，全在
  `text_formalization/nonlinear/optimize.hl`）；② 域层自适应（最宽维二分
  `recurse.cc:539-553` + 断点对位非中心切，实测 r=0.5 38,768 次 / 非中心 ~4,700 次；
  setRad2/Δ126/Δ135 生产 0 使用）；③ 叶层极便宜（**一阶均值形式 + 精确二阶误差项**，
  `informal_taylor.hl:118-155`——C549 `dihatn_x−1.893` 整域 [2,2.52]⁶ **一箱闭合、
  0 次二分**；**ERRATA 2（2026-11-30 `mv2-onebox-pilot-w1`）：该「一箱」= `azure/ineqs.txt`
  prep 注册表行数误读（prep 层无二分 ≠ 证书一箱）；HOL 验证时重跑搜索，真实叶数
  UNRESOLVED；本通道族一箱为数学不可能，见 §1.32**）。
- **否定性事实**：生产搜索器 `try_mono = failwith "not implemented"`
  （`informal_search.hl:129-130`）——mono/convex/glue 只有验证器侧支持，
  **final 生产证书无 mono 步**；dispatch 的 `CARTOM` 全 reference 零命中
  （UNRESOLVED，需外部版本对照）；AFP 侧纯组合枚举、零区间机制。
- **四族判定**：C549 **OVER-BAND 待重判**（HOL **1 cell**/1,726 s——ERRATA：pq 旧口径
  「4 cells」系 `FormalVerifier.tex:412` 精度参数列 pp=4 误读，「mono/convex
  per-cell 递归」之说不成立；**ERRATA 2（`mv2-onebox-pilot-w1`）：「1 cell」
  亦作废，HOL 真实叶数 UNRESOLVED，见 §1.32**）；WKGUESB 叶轴 OVER-BAND 427×、D5 4.07× 近带
  （**ERRATA**：「256.8 CPU·h」与两轮实测 194.30/383.32 h 不吻合，出处 UNRESOLVED，
  实测 `data/wkguesb_urban_times.txt`）；LP 结构性不可比（HOL 15 h/404 MB vs
  794.8 CPU·h；磁盘 b2 口径 ≈17 GB 非 ≥1.2 TB，D5 ~53×）；Tsk 时间轴 WITHIN-BAND（2.31×→1.37–1.66× [EST]，
  6.313 h 出处钉死）。
- **可行性**：研究级闸条件性达标，试点族 = C549——保真移植均值形式投影 1–10³ 叶
  [EST]，前提 = order-2 centered 在 dih 家族一箱闭合**未测**（风险：matan 括线退化
  w1aF 先例 + Hessian 通道 107–192× 松）；WKGUESB 当前 >3×（单叶余项 30× 松 +
  divisor 地板 1,253 叶 [sampled]，最好已知 5.4×，≤3× 需 702 叶）。
- **复用与缺口**：已实现 = bb_arb.c 宽维 B&B + var_lt、emit_lean.py BBTreeD/DECIDE_TAC
  + `--mono` W6 原型；**缺 3 件：均值形式精确二阶误差项（三面墙共同主因）/
  内核侧 mono-corner 引理 / quad 族三件（只影响 KCBLRQC quad 4 条）**。
- **车道建议（待用户裁）**：下一工单 = order-2 centered 均值形式一箱试点
  （C549 全域 + WKGUESB 最宽叶），卡上消除列即验收点；通过则 C549 按 ≤3× 立项、
  WKGUESB 重测叶数地板；LP 维持 F4 挂起、Tsk 维持 S2/C2 既有计划。

## 1.30 S2 自适应 cell 方案与平台剥离（`s2-valid-design-w1` + 用户指令，2026-11-30）

- **S2 design 判词**：HOL 的二阶表是**组合式核内定理生成**（`m_taylor_interval`
  沿 AST 合成、每 cell 核内现算，`m_verifier.hl:1495-1510`）⇒ HOL 6.313 h 基线
  本身含核内 d2，**S2 核外义务是我方唯一弱于 HOL 的环节**。三探针定界：
  逐叶核内硬下界 = Hessian 传播 86.0% 不可压缩（R1 NO-GO）；均匀划分太松
  （33.7% flip + K 31/147 超 550）；**自适应细分 950 tree-cell + 230 叶盒 cell
  100% 核内覆盖、全族 2.23–2.76× [EST]（WITHIN-BAND，GO-CONDITIONAL）**。
  S1 闭包 GO（正交）；Design P 维持 GO-CONDITIONAL（7 前置 + 第 8 条 = 1-cell
  单价探针）；量产先档 ii、R2 作后置升级（`pt_pos` 签名零改动）。
  ERRATA：「无全核内闭合形态」限定在根盒/逐叶两粒度，自适应 tree-node cell 为
  未覆盖第三形态。
- **平台事实更正（precompile）**：`QuadR.K000–K079` ≡ CertShards 580 olean；
  `precompileModules`+`--load-dynlib` 实测 **13.889×**（580/580、7.184 h；
  `Hex.K008` 606→46.74 s；4.36 pilot 12.97× GO），2026-11-27 用户裁决搁置。
  ⇒ 87 R shard 的 4.36 重建 ≈**4–8 h**（precompile 路）而非裸岛 ≈54–109 h。
- **NLI 锥剥离 `f1702294`**（用户指令）：shard 唯一入口 = `Kepler/Graphs.lean`
  聚合 → Nli.lean 的悬挂 `import Kepler.Graphs`（限定引用 0）已删；4.32 闸全绿
  （警告 461、根面 `b2b6ebff…` 不变）。**4.36 NLI 缺口重定界 = 15 个
  `Nli.Banks.*`（10,380 行）**，与 shard 重放彻底解耦。

## 1.31 Kc 几何桥语义映射（`kc-geom-bridge-map-w1`，2026-11-30）

- **判词**：「按名字零命中 ≠ 语义缺失」。`kcblrqc-slice1-w1` 判死切片①的
  「补桥 = sigma_fan/Cayley–Menger 多车道形式化」**对四件本身不成立（ERRATA）**：
  I/III/IV 是 ≤3 步已证引理组合；II 仅剩 `2h0 ≤ y4` 需移植 2 个小引理
  （`fully_surrounded_diag_not_in_dart` + `sigma_fan_not_fixed`，≈50–120 行）。
- **映射**：件 I `CONTRAVENING_AZIM_DART_EQ_DIH_Y` → `wk_azimDart_eq_dihV`
  （`TameLp/Part01:1829`）+ `DIHV_EQ_DIH_Y_4PT_B`（`LocalAuto38Bridge:604`）；
  件 III `fully_surrounded_delta_pos` → `properties_fully_surrounded`
  （`Planarity:2437`）+ `coplanar_delta_y_zero_p18`（`LocalAuto21:235`）+
  `DELTA_Y_POS_4POINTS`（`LocalAuto38:1390`）；件 IV `DIH_Y_INEQ` →
  `lpIneqStatement_123` + `dih_y_mono_p22`（`LocalAuto22:5415`）+ 缺
  `delta_x_pos`（≈60–100 行）；件 II 五条边界全有、缺 `y4` 下界一条。
- **重估**：几何桥 160–345 行 [EST]；非几何 27 条 700–1,150 行 [EST]；
  Kc 30 合计 ≈1,000–1,550 行 [EST]。**主阻塞转为证书层**：9–11 条机器
  不等式证书全 `:= sorry`（`2570626711` 仍只 p200 279/1,880,802 叶）；
  几何桥与 p200 覆盖缺口互相独立，不可互当借口。
- **同源边界**：`nliLp_2570626711` 只到件 IV 假设层；件 I/II/III 与它无关。

## 1.32 order-2 均值形式一箱试点与 C549 卡勘误（`mv2-onebox-pilot-w1`，2026-11-30）

- **C549 一箱 NO-GO（钉 `m_taylor` entrywise-abs 通道族）**：
  `eval_m_taylor_error` 对 `ddf` 取 `iabs_interval`（`informal_taylor.hl:126-147`）⇒
  `U ≥ f(c)+Σw|∂f(c)|+½Σww|f_ij| = −0.662+0.428+0.909 = +0.675 > 0`
  （真 sup 仅 −4.83e−4 @ 角 (6.3504,4,4,6.3504,4,4)；数值判定：点值精确、
  Hessian 采样 46,656 网格+150k；翻转需 err 降 ~74%，非内核证书）。**不外推**到
  sign-aware/高阶/单调性等其它 sound 表示（未测）。
- **卡 ERRATA 2**：`azure/ineqs.txt`（23,237 行）是 **prep 子例注册表**
  （C549 恰 1 行全盒无二分），不是证书；`verify_ineq0`
  （`m_verifier_main.hl:524-596`）验证时**重跑** `construct_certificate`
  （max_depth=200、max_width=1e-10）+ `m_verify_list`；
  `FormalVerifier.tex:412` 列 = id/precision/total/formal（C549 pp=4、
  1726 s total、1533 s formal；小 case 0.05–0.9 s ⇒ 大树）。
  「1 cell」判读作废；HOL 真实叶数 UNRESOLVED；1,726 s 本身仍正确。
- **我方忠实搜索**（M10 判叶 + M19 最宽维二分，kit 语义，2^-256 精确有理）：
  全盒 **1,753 叶**（深 34，叶上界 [−0.689,−9.90e−5]），旧 G3 管线
  212,798 叶的 **121.4×** 改善；卡投影 1–10³ 实测 1,753。
- **角叶内核证书 PASS**：36,893 行/92 节点，`#print axioms` = 标准三
  （编排者亲跑），零 sorry/native_decide/新 axiom；成本 75.88 s /
  485.75 CPU·s / 7.42 GB（单叶 vs HOL 整 case，STRUCTURAL-DIFF）；
  kit SHA `aed63e5f…` ≡ 落库冻结件。
- **WKGUESB case-140 = PAUSE_COST**：根盒 4 条 sqrt 析取上界全正；
  f_gamma 败于 kit `atnUnaryBox` |arg|≤1（膨胀 [−3.543,4.071] vs 真值
  |·|≤0.88）+ x2≈x3 对角 sqrt 差通道；帽 64/~20 min 有 3,125 盒未闭。
  消除三件 = atn |t|>1 变体 / 对角紧化 / 更深预算。不判数学；仍 OVER-BAND。
- **卡状态**：C549 带宽判词需按新轴重判（HOL 叶数 UNRESOLVED）；
  新卡前不得引用 OVER-BAND 或 WITHIN-BAND 任何一侧。
- **精度右尺负结果 + inv 跨零 ERRATA（`c549-precision-rightsize-w1`，同日）**：
  2^-64/96/128/256 四档叶数/叶盒全同（1,753），同叶配对成本 0.15% 带内
  ⇒ **精度不是成本杠杆**（唯收益 = 产物字节 −18.1% @ 2^-64）；保留冻结 kit
  2^-256。Python 镜像 `inv_box` 缺跨零守卫 ⇒ 3 叶（idx 80/506/1677）search
  upper 用了无效 inv 盒，「1,753 叶」= 镜像计数下界、忠实叶数 ≥1,753 未测；
  教训 = 镜像与 kit 的域守卫须逐算子对表。

- **批处理判死 + compact 新口径（`c549-accchain-batch-w1`，同日）**：
  Acc 链 A 结构 NO-GO（NLI6 `NNode`/`Jet` vs 依赖三角 `HOL2Jet6`；`evalStep`
  无 `Real.arctan`——C549 DAG 有 1 atan/1 sqrt/2 inv；语义 `roundOut` vs
  精确+grid；终端 `sRoot` vs `pos_of_slack6`）；B 方法 NO-GO（chain2
  **299.64 CPU·s** vs 2×compact 290.96 = 1.030×，kernel 可加；RSS
  +4.56 GB/叶线性 ⇒ k=8/16 超 24 GB 护栏）。**compact 单叶 = GO**：删
  2,116 条 per-channel 引理 → 3.3–4.3× CPU（129.6–145.5 CPU·s/叶），
  multi8 138.1/叶、8.78 GB；**wall 中性**。全案 compact 63–71 CPU·h
  vs 老形 237–271；对 HOL 0.48 仍 131–148× ⇒ OVER-BAND 维持。
  剩余未测 = NLI `NLICert` 重发射（tag 10 atan + 60–100 行 kit + 300–500 行发射器）。
- **叶成本分布（`c549-leafcost-dist-w1`，同日）**：30 叶 CV **3.68% 非重尾**
  （mean 558.37 / median 556.06 CPU·s；深度/位置散布 ≤1.9%）；normalized 全案
  **239.04 CPU·h [236.07,242.27]**（236 是中心非最坏），保守上界 267.39；
  3 槽 wall 19.9–34.0 h。**角叶=最坏假设撤销**。全量 emittability 普查独立
  证实 **3/1,753 不可发射（80/506/1677，inv 零跨）**⇒ 忠实叶数 ≥1,756、
  这 3 叶 search 判定 UNRESOLVED；建议 search 叶测试加 unary-box 前置条件。

- **NLI-cert tag 10 atan（`c549-nlicert-emit-w1`，同日，落库 `5786e0bb`）**：
  机制 GO——tag 10 不新增构造子，`AtanN.lean`（888 行）+ `Sound`/`Steps` 共 +58 行，
  NLI6 全闭包 16/16 rc=0、12/12 探针干净（11 标准三 + `c549Check` `[propext]`），
  5/5 叶标准三。成本 **NO-GO（当前表示/checker）**：整叶 11.7–18.1 CPU·s/叶
  ⇒ 全案 5.7–7.6 CPU·h = **11.9–15.8× HOL**；decide 本体 5.5 ⇒ 2.68 CPU·h = 5.6×；
  GO 线 ≤1.44 未达（差 1.9×）。对 compact 8.9–11.8×、老形 31–48×。
  剩余杠杆 = SAFE-CSE（~40% 乘）/ 切片 / 2^-128（SF）。**caveat**：最终叶装配撞
  Step-4 maxRecDepth 墙（PR-70 家族，未抬 option；三件独立成立）。C549 仍 OVER-BAND。

- **生产闸 G0/G1（2026-11-30，用户批「接受 OVER-BAND、只做 `nliLp_5490182221`」）**：
  **G0 = GO**——叶 1125/0/1747 在默认 `maxRecDepth` 下装配闭合、标准三；墙机制精化
  （PR-70b）= `SJet.f (sRoot …)` 结构投影 whnf 强制 93 节点 DAG 折进 elaborator；
  修法 H2 = `generalize h : sStepC = s` + 对变量 step 应用 + `exact hh`，零
  attribute/option。**G1 = 可建**——legacy C549 家族四项全无、不可复用；桥 A1/A2
  现成、A3 新建 120–200 行、**A4 = `sRoot.f`/`fn91` ↔ `dihatn_x` 6D 对齐为新主缺口**
  （2D 模板可移植，300–400 手写 + 1,500–2,500 生成，先做 `rfl` 探针）；cover 新建
  QR 版 `PosTree6`/`Cover6` 120–180 行；1,753 叶 partition 三检已过、重切后 ≥1,756
  重生成。**工具链分叉待裁**：NLI6 olean 只在 4.36 池、`Nli.lean` olean 只在 4.32 池。
  在飞：G2 inv 守卫重切（`c549-invguard-resplit-w1`）+ A4 探针（`c549-a4-align-probe-w1`）。
- **A4 对齐探针（`c549-a4-align-probe-w1`，2026-11-30）**：`rfl`/`simp` 两轮 NO-GO
  （`SJet.f (sRoot …)` whnf 把 93 节点 Fold 折到 83 层撞默认深度）；A4-align 量级
  实测映射 **1,600–2,350 行**（手写 330–450 + 生成 1,300–1,700 + 新发现代数桥
  80–200），拆 `sRoot.f = F549cert` + `F549cert = F549`。R3 `atn2` 恒等与 A1 `rfl` GO；
  `lpIneqLookup` 用 `rfl` 可归约（`simp only` 不行）；4.32 路线断在 NLI6 olean 闭包
  （非 API）。A4-align + G3 cover checker 已发车。
- **4.32 NLI6 port 探针（`c549-nli6-432-port-probe-w1`，2026-11-30）**：18 模块闭包，
  6 绿；首个真实失败仅 `AtanN` 3 个 proof-body 点位（`sq_nonneg` 的 ℚ/ℝ defeq、
  两处 `ring_nf` 空转），≤15 行、零陈述改动；不是缺 Mathlib API。另有 floating-olean
  （Jet6 引顶层 `Wt0JetKit`，源码只在 Wt0W/）。**port-fix 已 GO 并落库 `c463a780`**：
  4.32 fresh pool 21/21 + 三叶/assembly 标准三，4.36 19/19 无回归；C549 走
  4.32 验收根，省掉 60 CPU·h 的 4.36 Tsk replay。
- **G2 重切 + G3 cover checker（2026-11-30）**：inv 守卫后忠实叶数 **1,983**
  （1,750 保留 + 233 新增；3 坏叶 80/506/1677 各 67/74/92 叶），全 1,983 叶
  `emit_ok`、深 34、体积 1.0/0 重叠/中点树全可达；NLI-cert 全案 ≈8.5 CPU·h [EST]。
  G3 `Cover6.lean`（264 行，QR Box6/PosTree6/covers_point + 16 叶 pilot）已落库
  `5645e775`，标准三。cover 树按 v2 表重生成；下一步 G4，工具链等 4.32 port-fix。
- **A4-align（`c549-a4-align-w1`，2026-11-30）**：GO——三定理标准三
  （`F549cert_eq_F549` 代数桥 195 行 / `sRoot_f_eq_F549cert` FoldP 链 464+739 /
  合成），1,398 行、8 次编译 ≤6.56 s；落库依赖 G4 叶模块（`C549NLI1125`），
  待 G4 + 工具链判决后与 cover 树一并进树。
- **Tsk S2 单价（`s2-unitprice-probe-w1`，2026-11-30）**：R2 的**一次性递归 λ-jet
  核内 decide** 在 113.17 s / 17.2 GiB 撞 `-M 16384` 内存阈值（`lean::memory_exception`，
  非 depth/heartbeats）⇒ cell 层 ≥30.91 h = ≥4.90× HOL；**2.23–2.76× central 对该形态
  判死**（不判数学；tiny 3 节点对照 PASS）。DESIGN 的 AccKit 分段 fold 变体 UNRESOLVED。
  R2 现形态已出局，Tsk 政策剩 S2 tier-ii 或 fold 变体，等用户裁决。
- **Ox `chain_idx2` 表示层定标（`ox-chainidx2-fleet-w1` + `ox-segchain-w1`，2026-12-01）**：
  数学全闭（8,608 叶纯有理 100% `box1`、min lb +4.9621e-07、700 节点共享 DAG）；未分段
  单叶 967.10 s ⇒ `PAUSE_COST`；AccKit 分段累加链（k=88/m=8）压到 **274–345 s/叶（3.1×）**
  但仍在 >200 s 档，全量 ≈**708–740 CPU·h ≈9.8–10.3 3-slot 墙日** ⇒ **`PAUSE_COST`
  （限当前 kit 表示，非数学 NO-GO）**。**用户 2026-12-01 裁决：全量路线暂停归档**
  （不批预算；patch 快照-only、不落库；重开条件见 pq §8 同名条）。信任增量：前车道 `jet6_v2`
  模拟器查出 `j_inv` UB 通道真偏差（rounded `VB` vs Lean 未 rounded `dVB`，只影响 3 个
  inv 节点 Hessian 通道），修正后 outs 经内核 `jetListEqB` 逐 cell 43 通道比对 >2,000 cell
  0 失配。压 β 墙（0.31–0.47 s/cell）需表示层 DEF-FIX（≈90–130 节点子证书 + 字面 join
  两级 checker，对标 C549 93-node 10.5 s 锚，理论 50–80 s/叶档）。详见 pq §8 2026-12-01 条
  与快照 `~/c17_backup/lane_snapshots/ox-segchain-w1/`。
- **FHB rest 22 派生真证（`fhb-sym-split-w1`，2026-12-01，落库 `52002892`）**：
  `FhbHybridBridge.lean`（471 行，16 定理全标准三）证 `gamma4fgcy`/`yOfX rad2X`
  的 sym23/sym26 不变性（复用 PA25 Part03 公开件）+ `fhb_a_of_v2a :
  bank_FHBVYXZv2a → bank_FHBVYXZa`（v2a 第三支在 sym23 点逐字给出 a 的 eta 槽，
  `0.0057 > 0` 收口）；`nliRestFHBVYXZa` 改为 `fhb_a_of_v2a nliRestFHBVYXZv2a`，
  陈述冻结、`sorryAx` 仅经上游 v2a 传导 ⇒ **SORRIED 457→456**。附带 `B_eta`
  精确切口 `y_cut=17/8` 上 `eta_y^2 < 1.34^2` 整块纯代数闭合（零叶）、sym26 减半、
  `B_seam_tiny`/`S_y2`/`S_y4` 接口 Prop（hybrid-pilot 输入）。编排者亲闸：主池
  `LpIneqProps`/桥/`Nli`/`Assembly`/`Final` 重建全 rc=0（`Nli` 426 sorry 警告），
  根面 589 行 sha256 `b2b6ebffac…` 不变；atlas `453+3=456`、obligation graph
  459 节点/12 边 `--check` PASS（v2a→a 边转 `dependent_proof_landed`）。
- **LP×3 同 id 共享桥（`lp-t11-shared`，2026-12-01，落库 `2b3e462a`）**：
  `6c524aa7` 义务图的 3 条 `existing_proof_candidate` 落地——`nliLp_4821120729` /
  `nliLp_8631418063` / `nliLp_8346775862` 由已闭 T11 同 id 定理共享证明
  （盒/结论逐字同；`eulerAX` vs `eulerAX_t11` 体同 defeq；桥形同
  `nliLp_6184614449`）。`Nli` 重建 rc=0（423 sorry 警告 = 426−3）、0 error；
  落库后三条标准三；根面 589/sha256 `b2b6ebff` 不变；atlas 450+3=453、
  已闭子债 88 = 46 Ox + 32 T11 + 7 LP + 3 Kc ⇒ **SORRIED 456→453**。
- **8 条派生闭账（`nli-reductions`，2026-12-01，落库 `4e2837be2`）**：
  义务对称轮 2（`3e7023b92`）两类候选落地——① 3 条 LP `181212899`
  反演对：`nliLp_181212899_{0,2,4}` 由 `{1,3,5}` 经 `mk_iqd` rev 对称
  （swap `y2/y3`、`y5/y6`；`dihY_sym23P25` 回写）派生；② 5 条 Ox n=3
  严格包含：`nliOx3q1h_n3_{i18,i38,i13,i10,i2}` 由 `{i16,i36,i11,i8,i0}`
  经盒包含（仅 y4 上界差，`linarith [h4h, mi_hminus_prop.1]`）派生。
  `Nli` 重建 rc=0（415 sorry 警告 = 423−8，250.3 s/11.8 GB）、0 error；
  8 条 axioms = 标准三 + `sorryAx`（仅上游）；根面 589/`b2b6ebff` 不变；
  atlas 442+3=445、`496=400+96`（96 = 46 Ox 线性 + 5 Ox 包含派生 + 32 T11
  + 10 LP + 3 Kc）⇒ **SORRIED 453→445**。数学工作量压缩为 6 张 Ox large
  证书 + 3 张 LP odd 证书。
- **B3 桥校准（`b3-gamma4-bridge-calib-w1`，2026-12-01）**：Goals 1/2 全绿——
  `Kepler/Nli/Gamma4B3/` 9 模块 7,491 行，串行 9/9 rc=0、0 error、25 个 audit
  目标全标准三；`RootCalib.e2e` 给出 `BIXPCGW9455898160` 低角子盒局部端到端
  （`-0.00569 < gamma4fgcy`，非全盒债）。Goal 3 实测：8 片 B&B 3,027 叶、
  单叶 42.95 s/10.30 GB ⇒ 舰队 **36.1 CPU·h = 31.4× HOL（1.148 h）**
  ⇒ **`PAUSE_COST`（OVER-BAND，须用户明批）**；patch 快照-only（SHA 37/37、
  apply-check PASS），债位 `Nli.lean:1477` 保持 sorry。**用户 2026-12-01 裁决：
  记录归档暂缓（不批 36.1 CPU·h）**；重开需先做 γ4 叶成本削减或另行明批。
- **FHB hybrid pilot（`fhb-hybrid-pilot-w1`，2026-12-01）**：双 Gate 完成，
  R2-Hybrid = **`CONDITIONAL`**（12–30 带）。Gate-A：`case 14287` 闭包 411 叶
  （HOL 273，1.51×，叶帽 ✓）、γ4 单叶 **151 s > 45 s 帽（3.35×）**；
  Gate-B：因子化凹性证书 96 叶/191 节点（展开式 1,279 叶，**125× 形态杠杆**），
  编译 247.79 s/6.29 GB、五条定理标准三；G3 双帽全过。D5 **7.9–13.1 CPU·h
  vs HOL 31.39 h = 0.25–0.42×（PARITY）**；R1 备选 864 CPU·h 否决；
  D3 源码字节 67–111× 转 **OVER-BAND**（卡片修订建议已档）。主仓零改动。
  **用户 2026-12-01 裁决：量产归档暂缓**（不推进 CONDITIONAL；D3 OVER-BAND 未明批）。
- **LP 重终端成本定标停止归档（`lp-u6u7-closeout-w1`，2026-12-01 用户裁决）**：
  15 个完成探针 + 成本模型已定稿（18:11 DELIVERY/Evidence/SHA）；**用户令直接停掉**，
  剩余 7 个重探针（252k–520k cells）不再跑，[700,900)/[900,1200) 顶部桶无本车道
  验证点。核心：decide 总成本 **4,121.3 CPU·h**（CI 3,445–5,668，R²=0.987）、
  整文件编译 **115,502 CPU·h**（CI 97,080–133,241，R²=0.994）；相对 HOL 15 h
  decide 口径 ≈275× ⇒ LP 重终端内核成本 OVER-BAND 量级。

---

*本节数字出处：pq §8 2026-11-29/30 各条与对应快照；不在此重复维护。*
