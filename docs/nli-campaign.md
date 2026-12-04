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
| **Ox**（γ4 角点子债 + rest-bank atan2） | **`gamma4fgcy` 值 DAG 家族**（413 节点 C0 模板）+ packed 终端；普遍缺口 = 每债 `sRoot f = gamma4fgcy` 对齐（`AlignKit2.sRoot_f_eqP` 移植）；符号槽改挂 TaylorCert Variant A（仿射 + 全箱 Hessian） | 桥 `e2098ddce`；432 packed `084d102f0`；值 DAG pilot `ox-valuedag-pilot-w1`；Variant A 探针 GO `ox-variantA-probe-w1`；**wave0 `1a8b8d70b`**（413 对齐 MATCH；exact 172.85 s/叶）；**tag-11 tight B′ `4744a38f1`**（`pCheckXT` 10.96 s vs wide 18.51，`tightOnly` 14/14 packed）；**9 析取 scout `ox-ribcyxu-9disj-scout-w1`**：bank = 96 片 interval 证书、21,133 pass 箱 / 15.6 HOL CPU·h；锥 C 体积 1/24 | **Phase 0 + aware 审计收敛（`ox-cone-aware-w1`，零 Lean，2026-12-04）**：**精确 N_base = 24,211 叶 / N_aware = 13,797 叶**（两战役 `pending=0`、队列为空；60,848 / 28,512 节点）；aware **0.570（−43.0%）**。成本：base **73.7 CPU·h = HOL 4.73×（OVER）**；aware **42.0 CPU·h = HOL 2.69×（WITHIN-BAND ≤3×）**。因子分解 = 叶数因子 base 1.15 / aware **0.65**（已低于 HOL）× per-leaf **4.12×（D5）** ⇒ **瓶颈唯一在 per-leaf**（10.96 s→8 s 即 1.93×、→2.657 s 即 0.65×）。验证 5/5：确定性逐位、160 叶×914 点 60-dps 0 违例、2⁻⁴⁰ 缩盒/错传播负控均抓获、MC C-覆盖 1.000000、drop-in-C=0、x∉B′=0。**ERRATA（收敛取代外推）**：① `cov` 体积和 0.962 vs 实际覆盖率 0.1271；② scout 4,073–5,002 偏低约 **5×**（不是 10×）；③ BUDGET 期 4.6–5.6×10⁴ / aware 2.13–2.44×10⁴ / 65–74 CPU·h **作废**（分层密度外推误差 −0.5%，但 high-first 偏差使 BUDGET 值高约 2×）；level-3 meets-C 43,345 是枚举格数、不是叶数（实际 level-3 叶 20,118）。**Lean 含义**：aware 装配增量 = `coneEnv` def（2 轮扫）+ 16 行 `linarith`，逐叶零新增；退化 B′ 合法（`dBoxOK` 非严格 `≤`）。**16 叶退化 pilot 已收线 NO-GO（2026-12-04）**：真退化 d≥1 只 **10.84%**（**ERRATA**：50.1% 是 `vr<1`、不是 lo=hi），d≥1 中位 9.79 user/叶 vs d=0 10.22（**0.934–0.960×，p=0.098**），1.93× 需 0.749；`pCheckXT` 占 ≥93%，`wq` 清零只省 0.9% ⇒ **per-leaf 降本此路不通**；种群加权投影 **2.513×**（仍 WITHIN ≤3×）。**x-space 侦察 GO（`ox-xspace-prep-recon-w1`）**：HOL 107 条是 x-space `ineqm` prep/Taylor（pass 叶 995,048）；107/107 顶层 x 盒 = Lean y 盒逐坐标平方，`HOL_expr(x=y²) = −LeanLHS(y)` 403 点 ≤3.22e-15；桥缺件 ≈410–720 行/≤2 文件，唯一 gate = checker 值通道 slack；prep 树叶 4,426 ≠ pass 叶 995,048（ERRATA）。**x-space bridge pilot 收线 NO-GO（`ox-xspace-bridge-pilot-w1`）**：桥 306 行 `xOxF_sq` 定理化（标准三），但值通道 `sqrt(4x₂Δ)` dVB `[-1841.6,14001.3]`、`sqrt(Δ)` `err/2=51.54` vs `Σw|g|=5.29`（`dMul` 放大）；≤16 盒全负（max −19），k=5 625 盒 median +0.048 / min −4.47，min 每步 ÷4 ⇒ 全覆盖需 k≈8–10（~1e4 叶，超预算 3 个量级）；钉 x-space 值通道/当前表示/≤16 盒。`21,133` 是 HOL pass 箱不是 Lean 叶；`γ4/2>0.0057` 在 RIBCYXU 盒为假（min 4.1169e-5） |
| **T11**（`7550003505` 模板 + 直挂） | **分支 portfolio emitter + `pCheckX`**（packed-ops-ext 后 1.92 s/叶；`4_4_4` = 2.69× HOL，3× 带内，用户明批接受）；4 条 uniform main-only；31 条 branch-required；41 条直挂按 Batch A/B/C | `t11-debt-map-w1` / `t11-branch-portfolio-w1`；`packed-ops-ext-w1` `7b9d984ca`；5550839403 真证 `2fb9a8426` | `t11-batchb-quickwin-w1`（排队：cayleytr + `4680581274_2x`，Batch B ≈20–50 CPU·h；2x 是 3665919985 的子盒接线，需成对做）→ `t11-boxb-emitter-w1`（可发，零 Lean 生成器扩展）→ **10 条 pure-taum P1 批量 ≈132 CPU·h / ~10,600 叶**（`t11-quickwin-census-w1` §0；`2468307358` 前车道超时被停，估计打折） |
| **rest / Tsk** | **QITNPEA1_1_2 已闭**（rad2 3,757 叶 sound `pCheckTerm` tags 0–5 + g4 513 叶合并 4,270 叶 MTree；`c9b00f80c`）；IYOUOBFsharpv2 已闭（halfatn4 + 34 叶 DAG）；8293089898 = LP-gated，结构化稀疏 Hessian M4b 全 333 箱扫描 333/333 DONE、224,317 叶，研究引擎 1.52 CPU·h（NUMERICAL_ONLY） | 对齐/桥/装配骨架 `9076aa55d`；rad2 fleet 3,757 叶 3.39 s/叶 `qitnpea-rad2-terminal-close-w1`（`c9b00f80c`）；IYOUOBF `f4b39ce9c`；829 Hessian `829-sparse-hessian-w1`；829 f1 T2 `5c4fed224`、根桥 `2ec99a20e`、f2c `3c74c3c8f` | QITNPEA 同族 census 完成：`1_1_1` 3,478 叶/9.88 h **GO**、`2_0` 7,841/17.64 h **GO**、`1_1_0` 12,547/41.46 h **CONDITIONAL**；合计 **23,866 叶/68.93 CPU·h、wall@3 23.08 h**，与 4,270 叶树零重叠，可发 Lean 车道（3 条声明，SORRIED 367→364）；`H_mono` 下角（真实 2hmin∈[2.4635,2.46352]）−68.87/−119.03/−40.93 均负 ⇒ 覆盖必要；829 已完成 M4b/Dyadic `f2`、Taylor-2 `f1`、`RootBridge`/`lpIneq099_of_cover` 与 `f2c` 检查器落库；aware+M4 全 333 箱 **224,317→148,594 叶（−33.76%）**；**全量投影 ≈736 CPU·h ≈ HOL urban 1.23× / output 1.61×**（f2 566 + f1 116 + f2c 54，PROJECTION）；完整 cover/`nliLp` 接线未完成，车队按用户令冻结。数学、算法、成本与代码地图集中见 [`nli-829-hessian.md`](nli-829-hessian.md) |
| **LP / Kc** | LP：原版 `.dat` 直导 + sparse/packed checker + 语义桥（146 族表驱动）+ per-graph 共享 align；全库量产投影见 pq。Kc：9 条一跳跃（等 open LP 原子：5735/p1/p2/case50/Tame9a）+ 16 条 essential（q3/q4 四元桥） | `.dat` pilot `87eeeaf6e`；sparse/packed `599d72f4f`；语义桥 `c3f532d2f`；align 共享 `ac9690975`；KcArithKit `438474c9a`；azim 桥 `4e77a269d` | `lp-dat-fleet-w1` 恢复（暂停 checkpoint 2,774/42,889，等用户窗口）；Kc 等 LP 原子 |

829 的数学命题、M4 算法、Lean 实现、成本实验与代码地图集中见
[`nli-829-hessian.md`](nli-829-hessian.md)。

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
- **Ox / RIBCYXU 单位与常数 ERRATA（2026-12-03 `ox-ribcyxu-9disj-scout-w1`）**：
  **21,133 是 HOL 96 片 interval bank 的 pass 箱数，不是 Lean 覆盖叶**；
  `21,133×10.96 s`、`21,133×172.85 s` 都是单位混乘（58.7 h / 1,014.7 h 作废）。
  真实锥 cert 叶 **收敛精确 = 24,211**（base）/ **13,797**（aware）
  （`ox-cone-aware-w1` phase 2，见 §1 Ox 行；scout 4,073–5,002 偏低约 **5×**，
  BUDGET 外推 4.6–5.6×10⁴ 已作废）；packed B′ base **73.7 CPU·h = 4.73× HOL（OVER）**、
  aware **42.0 = 2.69×（WITHIN）**，per-leaf **4.12×** 仍是唯一主因；
  exact 149–240 h NO-GO（表示）。`γ4/2>0.0057` 在 RIBCYXU 盒 **为假**
  （min 4.1169e-5，与 QITNPEA 常数差 139×）。rcyd V6「19k 叶/127 h」是
  3,600 s 截断快照（18,570 叶仅覆盖 3.666% 体积，全盒 ≥5.06e5 叶 ≈3,370 h）。
  9 析取装配本身 **GO**（250–370 行机械件，无新数学）。
- **QITNPEA**：order-3 interval jet 根盒不可认证（`R3_cert` 2,156× 预算）；
  naive 三阶 T 与 N/D 代数包络不可用；全 packed `pCheckXTerm` **为假**
  （`PackedJetX.pAtanJet` value 通道常量 `[-1,1]`）⇒ sound 路线 = delegating。
  **单调性捷径否证（2026-12-03 编排者核 + `qitnpea-sibling-census-w1`）**：
  `NliBanks3.H_mono_1..6`（`rhoX − 8·deltaX` 逐坐标单调）不能闭 QITNPEA1 盒；
  真实 `2hmin∈[2.4635,2.46352]`（根 2.463508844…，非工作单的 2.4627328）下，
  三盒 `H` 下角均 <0（−68.87 / −119.03 / −40.93，逐盒见 `census.tsv`；
  弱界 `x≥6.0650528` 时 `(1,2)` 也仅 −12.03）；rad2 覆盖是必要的，
  不要重开「单调性一行闭合」（`1_1_2` 已由 rad2 cover 闭，`c9b00f80c`）。
- **rest/其他**：**旧 rest 望远镜归约**已用尽（注意：QITNPEA 的 rad2 析取本身
  已由 3,757 叶 cover 闭，`c9b00f80c`，不要混淆）；CertTM2/Gate-0 实测 NO-GO（只否定该类
  包络）；ox3q1h 不能拆成独立的 `γ4≥G` 与 `dihY≥D`；IXPOTPA 的
  「γ23 单调增/共享最差角」归约有精确反例；γ23 逐槽独立包络（含一元四次）
  NO-GO（丢槽相关性）；TXQTPVC 常数权重消析取 NO-GO。
- **829**：min-range 一阶/二阶 affine + 共享噪声符号在 5 个硬箱上全面劣于
  packed Taylor-2（合计 ≥3.2× 叶），不纳入 829 TaylorCert；f1/Δ 变紧和 guard
  减少不足以抵消 f2 的 `Δ4·rsqrt(4xΔ)` 余项。可另评融合 rsqrt 与「高阶值通道
  +仿射梯度」混合表示（`829-affine-jet-w1`，NUMERICAL_ONLY）。
  对照的正面结果：假设感知约束代入在 4 个硬箱减叶 **27.6%**（sub3 的
  叶/HOL 从 1.120 降至 0.886），增益全部来自 `f1≥0` 收紧 `f2`，不是 guard；
  仍待 Lean 单元件和全 333 箱复核（`829-disj-constraint-w1`）。M2a 紧 atan
  注入现 Taylor 另在 4 箱减叶 **11.7%**、单叶成本持平；剩余主墙是深度前沿
  占宽 **72–79%** 的二阶项，应转结构化稀疏 Hessian，而非继续提高 atan 精度
  （`829-dih-envelope-w1`）。结构化 Hessian M4 经 ups 因子化、E/Q 坍缩与
  Euler 归约，将同箱二阶项缩小 **6.5–37×**，4 箱同树叶数较 M2a 从
  **19,401 降至 1,431（−92.6%）**，M4b 单叶 f2 为 3.9–5.0 ms。
  全 333 箱 M4b 扫描 **333/333 DONE、224,317 叶、研究引擎 1.52 CPU·h**，
  叶/HOL urban pass=0.080；packed 旧标尺投影 119.6–186.9 CPU·h，低于
  HOL 两批基线，但不是已实现 Lean 成本。333/333 体积守恒、29 箱确定性、
  3,753 个新闭箱 50-dps 复核与 126/126 缩 H 负控全过；仍为
  NUMERICAL_ONLY。M4b/Dyadic `f2`、Taylor-2 `f1` 与根桥已落库；
  aware+M4 全 333 箱进一步 **224,317→148,594 叶（−33.76%）**，
  但 `f2c` 检查器与完整 cover 尚待完成（`829-aware-m4-w1` /
  `829-f2c-checker-w1` / `829-root-bridge-w1`）。
  aware+M2a+polysafe 的统一 8 配置 ablation 显示三项弱次可加、零抵消，
  4 箱合计 21,882→13,508（−38.3%）；aware×M2a 增益重叠 0–9.2%，
  不与 M4 的降幅再相加（`829-aware-m2a-polysafe-w1`）。切分上采用 `polysafe`：f1 近闭用梯度轴、
  f2 近闭回退 widest，并在浅层
  尝试 Bernstein；sub278 减叶 7.9%，但朴素梯度选轴会严重退化；M4 的
  gaware 选轴合计也净变差 1.1%，widest 保持默认。Bernstein 只宜做粗层
  闭包，不做逐叶 TM 替代（`829-poly-split-w1`）。**E2 包络烘焙赛
  （`829-envelope-bakeoff-w1`）**：A1 极大点中心 ε_H 2.2–4.8 但叶数
  20.1–42.6×；A2 Bernstein-2 全 333 叶仅 −1.02% 而整叶 ops 1.22×
  （总量 1.208×）；A3 Chebyshev-2 对角同号恒等。M4b 叶级 ε_H 已
  8.9–13.9（33–98 是 Ox/e-通道口径），缺口 = Hessian 区间宽度≈|H|
  而非基 ⇒ 换基无 ~100× 空间，二阶包络路线总体 **NO-GO**。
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
  halfatn4（`AtanHalf`，IYOUOBF 线）；**tight tag-11** `PackedAtanTight`/
  `PackedRuleXTight`（`f≤atan≤g` on `|t|≤1/2`，定向舍入，guard 外回落
  delegated；`pCheckXT` 10.96 s vs wide 18.51；`4744a38f1`）。
- **合并/终端资产**：`pCheckTerm`（rad2 tags 0–5，margin 0）、
  `QitnpeaTermMergeTree`/`MTree` KD-tree（4,270 叶、`covers_point` + `rad2Of`，
  `c9b00f80c`）、`QitnpeaRad2Align.f91_eq_target`（`rad2>2` 桥）。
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
- **普查/侦察**：`t11-quickwin-census-w1/T11-CENSUS.md`（76 条 open T11 的
  P1–P4 分级与成本）、`kc-quickwin-census-w1`（25 条 Kc，0 derivable）、
  `nli-ox-corner-census-w1`（179 → 72 复用 + 107 essential）、
  `ox-debt-map-w1`、`t11-debt-map-w1`、`nli-8293089898-opt-recon-w1`、
  `kepler-citation-survey-w1/SURVEY-KEPLER-CITATIONS.md`（2017 Flyspeck 论文
  10 年引用调研：685 条去重、69 条清单、T1–T7 可迁移思路、E1–E5 零 Lean 提案）。
- **车道快照**：`~/c17_backup/lane_snapshots/<lane>/`（DELIVERY/Evidence/SHA256SUMS；
  长实测证据只留快照，不进账本）。
- **关键 commit**（近两周主线，完整链见 pq 文件头记账链）：
  `088cc10c`（四直挂拆债）→ `6ed400a5`（Ox 46 线性）→ `c25ef645`（T11 5）→
  `786332a9`（T11 ENGINE-LEAF 19）→ `4e2837be2`（8 派生）→ `4e77a269d`（Kc azim 桥）→
  `1f3ae93dc`（OMKYNLT 锐角真证）→ `ecd21a266`（Ox 72 派生）→ `2fb9a8426`
  （T11 5550839403）→ `f4b39ce9c`（IYOUOBFsharpv2 闭合）→ `e59147b83`
  （tag-11 wide soundness）→ `1a8b8d70b`（Ox wave0 413 对齐/exact 叶）→
  `4744a38f1`（tag-11 tight B′）→ `c9b00f80c`（QITNPEA1_1_2 rad2 闭合，SORRIED 367）。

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
