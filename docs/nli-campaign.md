# nli 战役路线图与结论（LIVE 导航）

> **LIVE**（2026-12-03 重组版）：`nli*` 非线性不等式债的**族级路线导航**——
> 当前路线表、已验证负结果、公共工具、下一道闸、证据索引。
> **实时状态数字只有一个出处**：[`priority-queue.md`](priority-queue.md) 文件头与
> §1/§8；本文不手抄计数，引用处标「见 pq」。
> **重组前全文**（旧 §0.0–§1.32 状态快照、wt0/QITNPEA 战役 §10、执行卡 §9.x、
> 旧状态数字）：[`history/nli-campaign-2026-12-03-pre-reorg.md`](history/nli-campaign-2026-12-03-pre-reorg.md)，
> 章节映射见文末。旧文只作证词，勿按它们排产。

## 1. 族级当前路线表

计数一律见 pq 文件头（SORRIED 分解 = rest + Tsk + 直挂 + 未闭子债 + hLP）。

| 族 | 当前路线 | 状态锚点（commit / 车道） | 下一道闸 |
|---|---|---|---|
| **Ox**（γ4 角点子债 + rest-bank atan2） | **`gamma4fgcy` 值 DAG 家族**（413 节点 C0 模板）+ packed 终端；普遍缺口 = 每债 `sRoot f = gamma4fgcy` 对齐（`AlignKit2.sRoot_f_eqP` 移植）；符号槽改挂 TaylorCert Variant A（仿射 + 全箱 Hessian） | 桥 `e2098ddce`；432 packed `084d102f0`；值 DAG pilot `ox-valuedag-pilot-w1`；Variant A 探针 GO `ox-variantA-probe-w1` | `ox-wave0-align-w1`（在飞，RIBCYXU 首件 413 对齐）→ 16 叶 pilot 投影 ≤80 CPU·h 才跑全量 |
| **T11**（`7550003505` 模板 + 直挂） | **分支 portfolio emitter + `pCheckX`**（packed-ops-ext 后 1.92 s/叶；`4_4_4` = 2.69× HOL，3× 带内，用户明批接受）；4 条 uniform main-only；31 条 branch-required；41 条直挂按 Batch A/B/C | `t11-debt-map-w1` / `t11-branch-portfolio-w1`；`packed-ops-ext-w1` `7b9d984ca`；5550839403 真证 `2fb9a8426` | `t11-batchb-quickwin-w1`（排队：cayleytr + `4680581274_2x`；`5550839403` 已闭 `2fb9a8426`，收线行见 pq/lanes-2026-12）→ `t11-boxb-emitter-w1`（可发，零 Lean 生成器扩展）→ Batch A |
| **rest / Tsk** | QITNPEA1_1_2 = 主线样板：**413 节点 γ4 值 DAG + packed-terminal**（delegating `pRuleWith` + `semTrace`；hybrid 12–14 s/叶）；IYOUOBFsharpv2 已闭（halfatn4 + 34 叶 DAG）；8293089898 = LP-gated，先叶数 pilot 再定 D5 | 对齐/桥/装配骨架 `9076aa55d`；rad2 fleet 3,757 叶 `qitnpea-rad2-fleet-w1`；IYOUOBF `f4b39ce9c`；hard3 pilot `hard3-leafcount-pilots-w1` | `qitnpea-packed-terminal-w1`（在飞：513 叶 CoverTree + `g4_cover_pos`；不接线，等 rad2 半边合并） |
| **LP / Kc** | LP：原版 `.dat` 直导 + sparse/packed checker + 语义桥（146 族表驱动）+ per-graph 共享 align；全库量产投影见 pq。Kc：9 条一跳跃（等 open LP 原子：5735/p1/p2/case50/Tame9a）+ 16 条 essential（q3/q4 四元桥） | `.dat` pilot `87eeeaf6e`；sparse/packed `599d72f4f`；语义桥 `c3f532d2f`；align 共享 `ac9690975`；KcArithKit `438474c9a`；azim 桥 `4e77a269d` | `lp-dat-fleet-w1` 恢复（暂停 checkpoint 2,774/42,889，等用户窗口）；Kc 等 LP 原子 |

wt1 / wt0 / cell3 已全闭（战役档案：[`wt1-campaign.md`](wt1-campaign.md)）。

## 2. 已验证负结果 / 不要重复路线

机器证据已关闭的路线；重开需新表示或用户裁决（口径见 AGENTS §7.2）。

- **通用**：HOL 官方 azure `try_mono` **未实现**（`informal_search.hl:129-130` `failwith`）
  ⇒ HOL mono **不是可复刻资产**，不能把「HOL 开了 mono」当立项依据；差距在
  **每叶成本**，packed 是唯一把 D5 拉回 3× 带的杠杆。局部单调 / MVT /
  corner-collapse（如在飞的 `mvt-collapse-checker-w1`、T11 `2_2_2` 的 3.2×
  局部叶数收益）可逐案单独评估，**不作全局禁用**。
- **T11**：triple 互蕴含 **0 条**（1,190 对全测，d-sum 点序压缩否证）；box memo
  无效（kernel 对同指针/`let` 只求值一次）；A1 round 中间量无效；混合证书
  （97 H + 52 F）比一阶/精确两端都慢；**`pCheckX=true` 只是 rule-layer**，
  不能证叶正性——sound 终端 = `checkNLI6M`（exact）或 packed-terminal。
- **Ox**：432 `-f''/S` DAG **无 sqrt/atan，不能对齐** `dihY`/`gamma4fgcy`
  （`ox-cover-builder-w1` 0/12 STOP）；k^4 细分对 H11/H44 有硬地板
  （+0.889/−2.22，`ox-hessian-law-e1e2-w1`）；signed atan'' 只救点盒；
  atan2 窄化（tag-10 整盒 cover）42 条全灭（`Δ4` 盒内变号）。
- **QITNPEA**：order-3 interval jet 根盒不可认证（`R3_cert` 2,156× 预算）；
  naive 三阶 T 与 N/D 代数包络不可用；全 packed `pCheckXTerm` **为假**
  （`PackedJetX.pAtanJet` value 通道常量 `[-1,1]`）⇒ sound 路线 = delegating。
- **rest/其他**：rad2 望远镜路线已用尽；CertTM2/Gate-0 实测 NO-GO（只否定该类
  包络）；ox3q1h 不能拆成独立的 `γ4≥G` 与 `dihY≥D`；IXPOTPA 的
  「γ23 单调增/共享最差角」归约有精确反例；γ23 逐槽独立包络（含一元四次）
  NO-GO（丢槽相关性）；TXQTPVC 常数权重消析取 NO-GO。
- **wt1**：原位 T2 全量重发 NO-GO——pilot 的 0.07× 是**边际成本**假象
  （import 原叶）；原位替换 0.79× 行/1.22× wall。
- **LP**：bound 叶已经是 weak-dual certificate（`Y/D` + `checkDualCMTF`），
  不要把「新增 dual checker」当新收益；内核 `getD` 随机访问 ≈72 µs/cons 步是
  align 成本根因（用单趟/分块 align）。
- **更早的负结果全表**（ZTG/FHB/cell3/fat1/Bernstein 定标等）见重组前全文 §1–§9
  与 pq §4「禁重复项」。

## 3. 当前公共工具（已落库，跨族复用）

- **packed 检查器族**：`PackedExt`/`PackedJetX`/`PackedRuleX`/`PackedT11X`
  （`7b9d984ca`；inv/sqrt/atan packed 规则 + domination soundness；T11 1.92 s/叶）；
  packed-terminal（delegating `pRuleWith` + `semTrace`，QITNPEA 在飞验证）。
- **TaylorCert 层**（章程 [`taylor-cert-layer.md`](taylor-cert-layer.md)）：
  `tmCheckA`/`ValidA`（`56311c8e9`）、S1 检查器（`421a63dca`）、
  通用 `NliCert` API + `NliUnifiedX`（tag 11 + per-cert tag-7，`b1ae49303`）。
- **对齐机械**：`T11Pilot.AlignKit`（tag 0–7/10/11）、`AlignKit2.sRoot_f_eqP`、
  `hfoldPS` 一步 `rfl` + `FoldPS` 平衡树 + `Fcert_eq_target` 模式（QITNPEA `9076aa55d` 定型）。
- **NLI6 kit**：`checkNLI6`/`checkNLI6M`、`Cover6`/`PosTree6`/`covers_point`
  （`5645e775`）、`CoverTree1983`（`d149eaab`）、`MVTCollapse`（`a0fda9446`）。
- **atan 资产**：`AtanN` wide（tag 11，`|t|>1` 倒数分支，`68643172`）、
  halfatn4（`AtanHalf`，IYOUOBF 线）。
- **LP 资产**：`LpSparseCheck`/`LpPackedCheck`（`599d72f4f`）、
  `LpSemFamX` 146 族桥（`c3f532d2f`）、`LpAlign*`/`soundRM2`（`ac9690975`）。
- **机读台账/图**：`scripts/nli_debt_atlas.py`（`--check` 对账 pq）、
  `scripts/nli_obligation_graph.py`（义务归约/复用图 TSV）、
  `scripts/nli_obligation_symmetry.py`。

## 4. 证据索引

- **实时账本**：[`priority-queue.md`](priority-queue.md) 文件头（SORRIED 分解与
  记账链）+ §1（在飞/排队）+ §8（最近日志）；完成车道行在
  [`history/lanes-2026-11.md`](history/lanes-2026-11.md) /
  [`history/lanes-2026-12.md`](history/lanes-2026-12.md)。
- **机读数据**：[`nli-debt-atlas.tsv`](nli-debt-atlas.tsv)、
  [`nli-obligation-nodes.tsv`](nli-obligation-nodes.tsv) /
  [`nli-obligation-edges.tsv`](nli-obligation-edges.tsv)、
  [`nli-original-proof-retriage-2026-12-01.tsv`](nli-original-proof-retriage-2026-12-01.tsv)。
- **车道快照**：`~/c17_backup/lane_snapshots/<lane>/`（DELIVERY/Evidence/SHA256SUMS；
  长实测证据只留快照，不进账本）。
- **关键 commit**（近两周主线，完整链见 pq 文件头记账链）：
  `088cc10c`（四直挂拆债）→ `6ed400a5`（Ox 46 线性）→ `c25ef645`（T11 5）→
  `786332a9`（T11 ENGINE-LEAF 19）→ `4e2837be2`（8 派生）→ `4e77a269d`（Kc azim 桥）→
  `1f3ae93dc`（OMKYNLT 锐角真证）→ `ecd21a266`（Ox 72 派生）→ `2fb9a8426`
  （T11 5550839403）→ `f4b39ce9c`（IYOUOBFsharpv2 闭合）。

## 5. 旧章节 → 历史文件映射

重组前全文（含全部数字与执行卡）在
[`history/nli-campaign-2026-12-03-pre-reorg.md`](history/nli-campaign-2026-12-03-pre-reorg.md)，
章节号不变：

| 旧章节 | 内容 | 去向 |
|---|---|---|
| §0.0a / §0.0 | 2026-12-02/03 状态快照 | 历史文件同号节；现役以 pq 文件头为准 |
| §0 / §0.1 / §0.2 | 口径、证否复核、战略排序 | 历史文件；路线标签口径仍适用于旧文阅读 |
| §1 – §1.32 | 分诊、逐债侦察与负结果（2026-11-15…11-30） | 历史文件同号节 |
| §2 / §3 | 已闭件（QITNPEA4003532128a、PackIneqDefA） | 历史文件 |
| §4 / §5 | TSKAJXY-XLLIPLS、ZTGIJCF4 | 历史文件（XLLIPLS 已闭） |
| §6 | hLP / LP 对偶与 packed 审计 | 历史文件；现役 LP 路线见本文 §1 |
| §7 / §8 | 路线原则、下一步清单（2026-11-18） | 历史文件 |
| §9.0 – §9.6 | 逐债执行卡、覆盖对账、成本普查 | 历史文件（勿按旧卡排产） |
| §10 | wt0 / QITNPEA HOL 复刻战役（2026-11-26…28） | 历史文件 |
| §11 | 2026-11-29 checker 阶段结论 | 历史文件 |
