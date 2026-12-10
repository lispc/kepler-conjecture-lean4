# nli 战役路线图与结论（LIVE 导航）

> **LIVE**（2026-12-03 重组版）：`nli*` 非线性不等式债的**族级路线导航**——
> 当前路线表、已验证负结果、公共工具、下一道闸、证据索引。
> **实时状态数字只有一个出处**：[`priority-queue.md`](priority-queue.md) 文件头与
> §1/§8；本文不手抄计数，引用处标「见 pq」。
> **重组前全文**（旧 §0.0–§1.32 状态快照、wt0/QITNPEA 战役 §10、执行卡 §9.x、
> 旧状态数字）：[`history/nli-campaign-2026-12-03-pre-reorg.md`](history/nli-campaign-2026-12-03-pre-reorg.md)，
> 章节映射见文末。旧文只作证词，勿按它们排产。

> **总分结构（2026-12-04 用户定调）**：本文只保留族级概述/路线/下一道闸；
> **★ 算法选型与最佳实践指南（新 NLI 车道开工前必读）→ [`nli-algorithm-playbook.md`](nli-algorithm-playbook.md)**；
> 全库最新耗时重估 → [`nli-recost-2026-12-10.md`](nli-recost-2026-12-10.md)；
> 大战役细节拆到专题文档：**829 → [`nli-829-hessian.md`](nli-829-hessian.md)**、
> **Ox → [`nli-ox.md`](nli-ox.md)**。实时数字仍只引用 pq。

## 1. 族级当前路线表

计数一律见 pq 文件头（SORRIED 分解 = rest + Tsk + 直挂 + 未闭子债 + hLP）。

| 族 | 当前路线 | 状态锚点（commit / 车道） | 下一道闸 |
|---|---|---|---|
| **Ox**（γ4 角点子债 + rest-bank atan2） | 106 γ4 子债（单正性；107 − 1：`n1_i30` 已于 2026-12-05 真证落库 `4fd7a3876`）+ 42 rest/Tsk atan2；**HOL 生产 = 纯 pass/glue 二分树**；split 叶数 1.30–2.27×（带内）；**B′ + residual 实测 c00 9.77 s / c01 9.87 s 都 PASS（27.87→2.85×）；共享 pilot：独立叶模块 14.1–14.4 s，分块 ~10.2 s/叶 ⇒ 107 投影 3,670–6,390 CPU·h（3.6–6.3×）仍 OVER；Mathlib-free 岛 ISLAND-OK 贴线（岛叶 9.96–10.57 s、RSS 2.38 GB）；通用岛桥 BRIDGE-OK 已落库（任意 cert 岛 true ⇒ landed ValidA，批量终端 2.60 s/叶）**；5 节点 mono 树 **AA-NO-GO + REWRITE-NO-GO**；RIBCYXU 9 析取 aware 锥 | 桥 `e2098ddce`；432 packed `084d102f0`；tag-11 tight `4744a38f1`；x-space 桥 `39f7de4e1`；prep cover `ad596d62a`；split parity 1.30–2.27×；岛叶批量终端 BATCH-OK（100 叶、`0065499ce`，`ValidA given hfold`）；channel probe 数值 TWO-LEAF；AA-NO-GO；REWRITE-NO-GO；B′ `PackedAtanNative`/`PackedRuleXFuse`；residual `PackedFusePack`/`PackedAtanTightNative`/`PackedFuseTight`/`PackedAtanTightNeg` | **详见 [`nli-ox.md`](nli-ox.md)** §2.6–§2.22。下一闸 = **shared-shape pilot = `PILOT-OK`**（§2.21：10.32/10.08 s/叶、660 投影 **3.56×/4.21×**，D5 仍 OVER、终端已不是瓶颈）；**算术后端 −30% = `BACKEND-NO-GO`**（§2.22：8.99/9.08 s 在当前 checker/DAG/信任下局部最优，CSE/Hessian 界/packed 微优化全否）⇒ 全 n1_i30 lane（表达式桥 + 660 叶 + 51 auto）只能用户明批 D5，或换证书语义/信任（新 parity card）；**已明批并收线**（2026-12-05 `4fd7a3876`，§2.23）。n1_i30 支持资产 `9650c42fd` + pilot `37feb63ce` 已落库；DAG 改写已收线 NO-GO；`pCheckXT` 10.96 s 是包含性口径（ERRATA）；`n1_i30` **FULL-OK**（660 叶全过、实测 3.82×/4.51×、用户明批 OVER；SORRIED 367→366）。M-05 `lp-m05-pin-fleet-w1` 在飞（1 lean）。WKGUESB 锥审计未批。 |
| **T11**（`7550003505` 模板 + 直挂） | **分支 portfolio emitter + `pCheckX`**（packed-ops-ext 后 1.92 s/叶；`4_4_4` = 2.69× HOL，3× 带内，用户明批接受）；4 条 uniform main-only；31 条 branch-required；41 条直挂按 Batch A/B/C | `t11-debt-map-w1` / `t11-branch-portfolio-w1`；`packed-ops-ext-w1` `7b9d984ca`；5550839403 真证 `2fb9a8426`；`T11Branch755` 首批语句桥（4 uniform+`4_4_4`）标准三 | 先补其余 30 triple 展平桥，再做 ≤400 叶 packed pilot 实测定价；随后 `t11-batchb-quickwin-w1`（cayleytr + `4680581274_2x`）→ `t11-boxb-emitter-w1` → 10 条 pure-taum P1。叶 fleet 未跑，SORRIED 不变 |
| **rest / Tsk** | QITNPEA 同族 census 完成（3 条 23,866 叶/68.93 CPU·h，可发）；8293089898 = M4b/Taylor-2/f2c + aware，全量投影 ≈736 CPU·h（urban 1.23×/output 1.61×），发射器/cover/接线冻结；IYOUOBFsharpv2 已闭 | `9076aa55d`；rad2 `c9b00f80c`；829 M4 `829-sparse-hessian-w1`、f1 T2 `5c4fed224`、根桥 `2ec99a20e`、f2c `3c74c3c8f`；aware+M4 `224,317→148,594 叶（−33.76%）` | **详见 [`nli-829-hessian.md`](nli-829-hessian.md)**：数学 / M4 / Lean / 成本 / E2 NO-GO / 剩余缺口。下一闸 = 用户裁决 829 发射（≈736 CPU·h，2–3 并发 ~10–13 天）或先跑 QITNPEA 三盒（68.93 CPU·h）。实时数字见 pq。 |
| **LP / Kc** | **LP 专题见 [`lp-campaign.md`](lp-campaign.md)**。LP：原版 `.dat` 直导 + sparse/packed checker + 语义桥（146 族表驱动）+ per-graph 共享 align；**`lp-dat-fleet-w1` 已完成 42,889/42,889、fail=0、46.5–46.6 CPU·h、零 sorryAx**，载荷数据就绪；通用覆盖桥 `LPCoverBridge` 已落库，债务本体仍等 M-05 + 几何核 + 全族语义；**2026-12-05 `lp-fullchain-cost-audit-w1`（`LP-COST-CONDITIONAL`）**：750–1,250 是 lane-hours 口径、高估 8.5–14.2×；hLP 增量 **88.0–88.1 CPU·h**（2 lanes 44 h / 3 lanes 29 h wall），加已花 53.0 + 3.1 + 30.3 = **144.2 CPU·h ≤150**；代码 3,000–5,900 行/9–18 车道周，2 BLOCKED（pin 载荷归属、族/下标归属），条件 = 5,500 条 1-shard pilot（**已由 `lp-hlp-pilot-w1` `LP-PILOT-OK` 满足**：22/22 片 5,500 条、master 标准三、无 checker 重展开；173 片外推 assembly 0.13 CPU·h；hLP 总 **88.133 CPU·h**；全 173 片 master 与 2 BLOCKED 仍 residual）。Kc：16 条 essential 中 **13 条 Q3 已闭**（`d0efab176`，2026-12-10；no-hlpineq 管线，13/13 标准三）；剩 3 条 Q4 等 `3862621143 side`（LP #98），2 条再等 p3 `4667071578`；q3/q4 均值桥 `QuadIneqBridge` 已落库。**v10 实为 17 id（非 26），残差 11/11（10 原子 + gate `3287695934`）已全闭** | `.dat` pilot `87eeeaf6e`；sparse/packed `599d72f4f`；语义桥 `c3f532d2f`；align 共享 `ac9690975`；KcArithKit `438474c9a`；azim 桥 `4e77a269d`；LP fleet COMPLETE `f1da1724…`；`LPCoverBridge`/`QuadIneqBridge`/`T11Branch755` 语义链基础资产 | M-05 全量收线 → LP 几何核/全族语义 → `lpArchiveCertificates_of_cover` 接线；Kc Q4 3 行等 side #98/p3；v10 残差 11/11 已全闭；T11 先 30 triple 展平与 ≤400 叶 packed pilot；`qitnpea-fleet-compact-w1` **COMPACT-OK**：两 fleet 501,838→73,072 行（14.6%）、268/268 模块、公开面/陈述不变，落库 `1c714a964`（SORRIED 不变） |

### 1.1 红旗成本快照（2026-12-05，LIVE 派生统计）

判据：AGENTS §7.3，**>3× HOL = OVER-BAND（红）**、1.2–3× = WITHIN、≤1.2× = PARITY。
只收**当前路线**的实测/估计；无 Lean 估计的组单列 UNKNOWN，不冒充红/绿。
底层 CPU·h 数字不在此重复，逐行给出处。

| 组 | 债数 | 当前估计 vs HOL | 判词 | 依据 |
|---|---:|---|---|---|
| hLP 终端 checker | 1 | **3.1× user-only / 3.5× user+sys** | **RED（贴线）** | pq §8 `lp-dat-fleet-w1`（HOL 15 h 不含对偶生成） |
| Ox γ4 | 106 | **3.6–6.3×**；`n1_i30` 实测 3.82×/4.51× | **RED** | `nli-ox.md` §2.21–§2.23 |
| T11 `2_2_2` | 1 | **纯检查器 2.72× / 端到端 3.37×（W2）/ 4.36×（W3 全交付）**：`pCheckFuseSym` 全树 8,530/8,530、纯 kernel 19,347 s = 2.72×、check wall 20,796 s = 2.92×、data 3,183 s、总 23,979 s = 6.66 h = 3.37×（W2）；W3 全交付 354 模块：8,530/8,530、55 RT+`P2Top` 全绿、`P2Top.mainEstimate_..._proved` axioms 标准三、岛协议 101.9 s/14.0 GB、纯 kernel 23,155 s = 3.25×、**总 31,014 s = 8.62 h = 4.36×**；m_taylor 8,530 叶 = 0.890× HOL 9,583；10.4–18× 为 `checkNLI6` 旧口径（ERRATA） | **端到端 OVER-BAND（4.36×，待用户明批、不落库）** | `t11-222-packed-muls-w1` + `t11-222-tree2-w1` + `t11-222-land-w1`（2026-12-07） |
| T11 `4_4_4` | 1 | 3.23×（A2）→ **2.69×（packed）**（15.6k/2.69× 为 89.4% 覆盖截断口径；55 盒 cheap-first 实测 ≥27k，见 `t11-campaign` §8 ERRATA） | 边界（已明批） | `packed-ops-ext-w1` |
| T11 直挂 40 | 40 | census 粗估 4.0×；逐件实测 0.33–2.69× | **待重定价**（`2_2_2` 见上，sound 路线 RED） | `t11-quickwin-census-w1`、`t11-debt-map-w1` |
| T11 triple 35 | 35 | 12 完成级 ≈1.5×；23 未定（3,025 h 量级） | MIXED/UNKNOWN | `t11-debt-map-w1` |
| 829 | 1 | 1.23× urban / 1.61× output（aware+M4 投影；`debt_arch` 的 252.7 h 是另一聚合口径，不混用） | WITHIN | `nli-829-hessian.md` §2/§4 |
| RIBCYXU aware | 2 | 2.4–2.6×（value-check） | WITHIN | `nli-ox.md` §2.18 |
| LP117 | 117 | 无 Lean 估计（HOL 1,136.5 CPU·h） | **UNKNOWN** | `nli-hol-arch-gaps.md` §1.6/§1.7 |
| rest | 35 | 无 Lean 估计（HOL 1,378.7 CPU·h） | **UNKNOWN** | 同上 §1.7 |
| Tsk | 3 | 无 Lean 估计（HOL 394.5 CPU·h；RIBCYXU 已 aware 重定价） | **UNKNOWN** | 同上 |
| Kc | 25 | 无时间模型（R0 行受 LP main estimate gate） | **UNKNOWN** | `kc-quickwin-census-w1` |

**统计（2026-12-05 开放 366 债；2026-12-06 更新）**：确定硬红 **108**（hLP 1 + Ox 106 + T11 `2_2_2` 1）；
已知带内 **5**（829、RIBCYXU aware ×2、T11 `1_1_1`/`1_1_2`）；
其余 **253 未知/待重定价**（T11 72 + LP 116 + rest 35 + Tsk 1 + Kc 25 + 直挂 4）。
  **ERRATA（2026-12-07，`recost-253-sweep-w1`）**：「253」系 12-05 口径；七波定价后未定价池现值 **218**（已定价 144 / 待定价 74 / gate 143），逐债见 pq §1 recost 行与快照 `recost-253-sweep-w1/`。
**红债的估计超额**：Ox 106 占绝大部分（≈2.65k–5.37k CPU·h），hLP 贴线（≈32–38 h），
T11 `2_2_2` sound 路线 ≈19–34 h；合计 ≈2.70k–5.44k CPU·h。**2026-12-06 更新**：`2_2_2`
端到端 packed 实测 ≈9.5 h（4.8×）、降本复刻 ≈5.3 h（2.69×）⇒ 上列 19–34 h 作废，
以 `docs/t11-campaign.md` §3 为准（W1 落定后重算红/带内归属）。
**2026-12-05 ERRATA（`t11-2_2_2-hol-baseline-w1` + `t11-2_2_2-a2-price-w1` + `t11-a2-channel-land-w1`）**：① `2_2_2` 的 38,853 叶 / 12.6× 作废——1,660 叶 @4.27% 前缀外推，且与 HOL 55 外盒不同构；`9,586` 是两次 run 取 max 的混合，同源 batch3 = **9,583 叶 / 0.7423 s/叶**。② 3,580 叶 / 1.41× 的「A2」也作废：`v.hi+Σw|g|` 用中心梯度且丢 `err/2`，**不是 sound 证书**（toy `x1x2` on [1,2]² = 3.75 < 真最大 4；L1 叶 price A2 upper −1.1245，但 sound 一阶 upper **+0.0774**）。③ 落库 A2 通道（10 文件/1,777 行，Phase 0 PASS，soundness 标准三）在两真实叶上 `iaCheck=false`：`certC135` root `V.lo=−38.216`（真值 +78.265）、`certMain` `V.lo=−0.7400`（真值 +1.251）；根因 = `oMul` 用已膨胀 `V` 乘性放大半径，不是括号/守卫。④ **唯一 sound 路线 = m_taylor/checkNLI6**：同盒 **8,530 叶（0.890× HOL）**，两真实叶已内核闭合 24.1 s / 1.92 s；按分支构成估 **≈36–57 CPU·h = 18–29× HOL**（ESTIMATE）。禁止 `iaStepRaw`/放宽守卫/3,580 叶量产。⑤ **2026-12-06 Debug（`t11-222-debug-w1`）**：m_taylor **8,530 叶 / 55 completed / coverage 1.0** 复现；树价 **10.4–18.0× HOL**（ESTIMATE）。**H1 NO-GO**：transcendental e36 仅 **15.5%**，全删只省 **1.18×**；**H2 NO-GO**：c135 精确盒梯度一阶界 **−13.68 < 0**，任何 sound 一阶乘法救不了，首宽 >2× 节点是 **add 43**（不是 mul），sound 一阶细分树 ≈24.4k 叶/5.95×；**H3 UNRESOLVED**（azure 只印 `total_time`）。唯一剩余 no-new-trust 杠杆 = CSE + 21 下三角（静态 qmul 124,926→61,595 = 2.03×），但仍 >3×。

**不要**把已归档的 T11 农场旧外推（99k–179k h）或 TaylorCert pilot 的 75–242× 当作当前红旗：
它们已被 A2/packed/S1 层取代或移出活跃口径（见 pq §8 文档清理与 `packed-ops-ext-w1`）。

829 的数学命题、M4 算法、Lean 实现、成本实验与代码地图集中见
[`nli-829-hessian.md`](nli-829-hessian.md)。
T11 的 755 模板/直挂、HOL 叶数/单叶基线、`2_2_2` 定案与负结果见
[`t11-campaign.md`](t11-campaign.md)。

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
- **Ox**：106 γ4 子债（单正性；`n1_i30` 660 叶已真证 `4fd7a3876`）+ 42 rest/Tsk atan2；**HOL 生产路线已读实 = 纯 `pass`/`glue` 二分树（最宽轴中心切；mono/raw/convex 禁用；urban 23,237 case 实测 mono=0）**；**同规则 split + 我方 kit pass 实测叶数 1.30–2.27× HOL、零失败叶**，但 @10.96 s/叶 CPU 4.52×、@2.43 s/叶 ≈1.02× ⇒ 缺口在 per-leaf；**决定性变量是 atan 表示**（plain 有 ~0.045 常数墙，必须 π/4 range reduction `u=(t+1)/(1−t)`）；mono 树是 beyond-HOL 尝试且被通道宽度挡住（完美余量 +0.0616 vs kit ≈−22，≈170×）；值 DAG 在 `n1_i30` 撞 Δ sqrt guard 与 `dMul` 二阶膨胀；S2a 432 只测过 y4/1 family；x-space 值通道 NO-GO（`sqrt(Δ)` err/2=51.54 vs Σw|g|=5.29）；RIBCYXU 单位/常数 ERRATA（21,133 是 HOL pass 箱、scout 4,073–5,002 偏低 ~5×、BUDGET 4.6–5.6×10⁴ 作废、50.1% 退化实为 `vr<1`）；IYOUOBFsharpv2 已闭（map stale）。
  **全文见 [`nli-ox.md`](nli-ox.md) §5。**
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
- **829**：min-range affine 劣于 packed Taylor-2（≥3.2× 叶）；aware+M4 全 333 224,317→148,594（−33.76%）；E2 包络烘焙赛总体 NO-GO（Bernstein-2 总量 1.208×；M4b 叶级 ε_H 已 8.9–13.9）。
  **全文见 [`nli-829-hessian.md`](nli-829-hessian.md)。**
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
- **证书树 / x-space 桥 / prep 覆盖**：`MTree` 四类节点 + `checkTree_sound`
  （标准三，`8326bf953`）、`OxXSpaceBridge` 的 `xOxF_sq`/`solYSum_eq`/`vol4f_eq`/
  `gchi_eq_lin`（标准三，`39f7de4e1`）、`OxPrepCover` 的 prep 4 op →
  `cover_point`（`n1_i7`/`n1_i30` e2e，`ad596d62a`）。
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

- **专题文档**：[`nli-829-hessian.md`](nli-829-hessian.md)（829 数学/M4/Lean/成本）、[`nli-ox.md`](nli-ox.md)（Ox 107/42/RIBCYXU/WKGUESB/路线/ERRATA）。
- **逐债考古 × Lean 缺口 × 模块优先级**：[`nli-hol-arch-gaps.md`](nli-hol-arch-gaps.md)
  （SNAPSHOT 2026-12-04：367 债全覆盖；36 条缺口，P0 5 = `PrepCoverEmitter` 262 债 /
  `OxXSpaceBridge` 107 / `Gamma4ValueDag` 147 / `LpCoverBridge` / `LpBoundCertData`）。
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
  `4744a38f1`（tag-11 tight B′）→ `c9b00f80c`（QITNPEA1_1_2 rad2 闭合，SORRIED 367）→ `4fd7a3876`（n1_i30 真证，SORRIED 366）。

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

## 6. 2026-12-07 近期结论（指针）

> 详细 handoff：[`handoff-2026-12-07.md`](handoff-2026-12-07.md)；实时数字见 pq §1/§8。

### 6.1 GitHub issues
- Issue #1 trust585：`NO-GO`（当前 Iso-DAG + v1 LP；实测下界 45.56M 节点、R≤41×<100×）；
  585 基座按 `AGENTS.md` §1 维持。
- Issue #2 NLI 非尖锐：`CONDITIONAL`（仅 Ox 层 3 6.88–10.72×；T11/829 负）；
  Phase-1 `n1_i30` 单盒内核对价待用户明批。
- Issue #3 T11-755 共享树：固定 55 盒公共前沿与单根自适应均 `NO-GO`；
  仅 15 条 has-4 簇 `CONDITIONAL`（1.6–2.3×）；不立项 Phase 1。

### 6.2 T11 `2_2_2`
- W1 `bf3a1db90`：2.72× 纯检查器；W2 `TREE2-OK` 8,530/8,530、端到端 3.37×；
  W3 `P2-OK`+`P3-OK`：8,530/8,530、55 RT+Top、axioms 标准三、端到端 **4.36× OVER-BAND**
  （未落库）。
- perfopt `patch-perf.diff` 4.13×、+guards 3.83×；perfopt2 在飞争 ≤3×；
  压缩 `patch-P3-compact.diff` 253,724 行（−61.7%），pilot 后等 perfopt2。

### 6.3 T11 direct / rest35
- `t11-boxb-emitter-w1`（零 Lean，在飞）：10 条 Box B 精确叶数/源；Batch A 早估
  ≈11.6k 叶 / 6–9 CPU·h packed。
- `t11-direct-kitbridge-w1`：30 条 rest35，**19 kit+bridge-ready / 11 no-bridge**；
  QITNPEA1 桥真证，三条 cover **3,478/7,841/12,547 叶**；**SORRIED 不变**。
- `t11-glfvcvk4-scout-w1`：`CONDITIONAL`；82 盒、**395,042** pass 叶（ERRATA 非 406,806）；
  R-a 18.7–38× OVER / R-b 1.2–1.7× WITHIN / R-c 0.1–0.5× PARITY（需新 kit）。
- `t11-cayley-geom-gap-w1`（零 Lean，在飞）：cayleytr/1x/6762/6601/520_a 的
  HOL 专用证明骨架 → Lean kit 映射；不实现/不编译。

### 6.4 已记录、未派（零 Lean 算法缺口）
QITNPEA1 cover、GLF y4crit 定标、ZTG gap、IXPOTPA gap、FHB/Pocket gap；
范围与产出见 pq §2.5。用户 2026-12-07 明确“先记录、暂时不发”。
（2026-12-08 更新：ZTG gap 已由 `t11-ztg-gap-w1` 收线消化；IXPOTPA gap 由
`t11-ixpotpa-gap-w1` 收线；余 FHB/Pocket 一条。）

### 6.5 2026-12-08 近期结论（指针）
详见 [`handoff-2026-12-08.md`](handoff-2026-12-08.md)；要点：
- **LP117**：pilot `LP117-PILOT-CONDITIONAL`（叶数 21.5× 是唯一瓶颈）→ 证书落库
  `8c2c86454`（锥外支持资产、`nliLp_8611785756` 仍 sorry）→ G5 TM-2 叶数 3.64× →
  `G5OPT-CONDITIONAL`（**TM-1-slim 1.55–1.98 s/叶 = 价格解定形**；tag-12 叶数腿证伪，
  G5 pilot 叶数归因 ERRATA 作废）⇒ fleet 维持 NO（除非叶数新杠杆或明批 4.1–5.4×）。
- **ZTG**：K2T pilot 激活（`1_1_0_0`，池内自足）；trio 3 scaled-sign 残差（6.6–28 h）
  仍待批；1100/0000 残差路线停凿维持。
- **γ23**：`G23WRAP-NO-GO`（59-atan 工厂判死）→ `G23TM-CONDITIONAL`（certtm 细胞级
  走通、义务域六支全不触发、D5 7.1–18× 待批）→ reprice 探针排队；certtm 回 hold。
- **triple 33**：`T33REPRICE-CONDITIONAL` 平坦乘数债级被打破（A=3 带内候选 /
  C=1 `1_2_2` OVER / B=29；P0 四 completion run）。
- **Box B Batch A**：f7fix + f0fix ⇒ **9/9 发射链就绪**，落地仅余 D5 明批 + 5546 落库。

### 6.6 可复用高效结构杠杆（2026-12-08 实战沉淀，新 NLI 车道开工前必查）

2026-12-08 晚两条标杆件实测证明，结构降维与平滑化可将 NLI 成本压至 HOL 原版的 **0.004×–0.33×**：
1. **L1 单调降维 + 对称群剪枝（5×–10× 降叶，LP117/T11 常规标配）**：
   - 标杆：`lp-5735-packed-close-w1`（`cd3f70021`）借已落库 `dih_y_mono_p22` 将 6D 降至 `x4=4` 5D 面 + Klein $V_4$ 对称剪枝，叶数从 3,891 压至 **534 叶（0.092× HOL）**，总编译 **0.1696 CPU·h = 0.330× HOL `urban`（`PARITY`）**。
   - 适用面：所有含单调边（常见 `y4`）或 `(y2,y6)↔(y3,y5)` 翼对称 / $V_4$ / $S_3$ 对称的 LP117/T11 债。
2. **L2 精确 $\pi/4$ Cayley 移位 + 公共 `sqrt(D)` 塌缩 + 多态 `PackedFuseSymK2 {n}`（零新 checker，全族通用）**：
   - 标杆：`ixpotpa-g23-e2-packed-w1`（`G23E2-CONDITIONAL`）将 25.4k 含 `ite` 树塌缩为 265 节点平滑 DAG，复用已落库 `34347e56c` `PackedFuseSymK2T`（tags `{0..7,11}`），全 135 细胞 **17,568 叶（0.133× HOL）**，中心 **17.18 CPU·h = 0.38× HOL（`PARITY`）**，较一阶 `CertTM` 省 **540×–820×**。
   - 适用面：几乎所有含 `atn2`/`dihY`/`solY` 的 NLI 债。
3. **L3 加性分离降维（6D → 3D+3D / 低维拼接 + 耦合项下界，100×–1000× 降叶）**：
   - 标杆：`ixpotpa-g23-e1-3d-w1`（`G23E1-GO`）利用 `γ23 = G(y1,y2,y6) + G(y1,y3,y5) + 0.008·dih` 与 `¬b1∧¬b2∧¬b3∧¬b4 ⇒ 0.008·dihY ≥ 0.01556722`，化为 1-`sqrt` 3D 90 节点 DAG + `PackedFuseSymK2 {n:=3}` + 2-Band `b3` 多项式杀灭，全覆盖仅 **612 叶（0.00464× HOL，少 215×）**，预计 **0.18–0.46 CPU·h（0.004–0.010× HOL，`PARITY`）**。
   - 适用面：`rest` / `Tsk` 双翼/多面体拼接类大债与可拆分支；单个四面体强耦合债（Ox 106 / 829）不适用。

全库普查车道 `nli-structural-levers-census-w1`（零 Lean，覆盖全部未闭 + 已闭 NLI 债）已于 2026-12-08 晚收线 `LEVERS-CENSUS-DONE`（全库 352 open 债 17,298 h → Full 3,886 h = 0.63× HOL `PARITY`），并进一步沉淀三条实战经验：
4. **L4 欧氏 Schläfli 恒等式 + Padé [3/2] 零-`sqrt` 零-`atan` 导数消奇点（`tsk-wkguesb-2d-mono-scout-w1`，`WKGUESB-2D-GO`）**：
   - 面对 $\Delta = 0$ 退化角点导致 `1/sqrt(Δ)` 破坏 `dSqrtOK` 的单调导数墙，用欧氏 Schläfli 恒等式 $\sum y_j \partial_2\mathrm{dih}_j = 0$ + 初等 Padé [3/2] 上界 $\arctan(u) \le u(15+4u^2)/(15+9u^2)$ 消去 $\sqrt{\Delta}$ 与 `atan`，得到纯有理无奇点导数下界 $Q(y) > 0$（285 叶，0 `sqrt` 0 `atan`，连 $\Delta=0$ 角点直接过），将 383.32 h 大债 `WKGUESBsym` 压至 **330 叶 / ~8 min（快 HOL 1,840–2,900×）**。
5. **L5 代数 `num1` 单调降维 + `sol0V` 紧化（`lp-batchA-stage0-search-w1`，`BATCHA-S0-GO`）**：
   - `taum` 底边单调性 ⟺ 纯多项式 `num1 > 0`（复用 `Gamma4Deriv2.dihXf_hasDerivAt_x4/x5/x6`，零超越导数）；同时将 `const1·π` 重组为高 500× 精度的 `sol0V`，消除紧角爆炸。Batch A 四债（HOL 67,815 叶 / 29.09 h）压至 **4,267 叶 / 1.30–1.65 h（0.088× HOL `PARITY`）**。
6. **L6 Möbius $\pi/4$ 移位再压 3.7×（`ixpotpa-e1-close-w1`，`da2126d19`）**：
   - `arctan(p/q) = π/4 + arctan((p-q)/(p+q))` 把 `|t|≈1` 移回 `[-0.33, +0.64]`，彻底避免 `pAtanValuePX` 截断退化，将 `IXPOTPA` 3D 叶数从 612 再压至 **164 叶 / 0.0650 h（快 HOL 698×）**。
7. **L7 精确 6D→5D $x_4^*$ 超曲面塌缩 + 单一多项式导数分子（`lp-829-x4star-5d-scout-w1`，`LP829-5D-GO`）**：
   - 由 $4x_1\Delta + \delta_4^2 = U$ 精确等价于 $x_4 \ge x_4^*(c) = (B - \sqrt{U/(c+1)})/(2x_1)$，超曲面上 `dih₁ = arctan√c` 常值（消 1 个 `atan`）且 100% 消去 6D 弯曲墙 `f1=0`；导数经 1 行 `ring` 恒等式 $\delta_4\delta_6 - 2\Delta(a_1{+}a_3{-}a_5) = -\mathrm{upsX}\,\delta_5$ 化为单一多项式分子 `P`（对 $x_5,x_6$ 线性、对 $x_4$ 凹）。五兄弟 HOL 702.70 h → **4,820 叶 / 1.386–2.077 h（快 507×）；单件 `8293089898`（736 h）仅 1,113 叶 / 0.322 h**。
8. **L8 惰性 $V_4$-Orbit 商树（M4b，`ox-v4-sym-pilot-w1`，`OXV4-GO`）**：
   - Ox 106 全族 `(y2,y3,y5,y6)` 盒恒等为 `[2, 2·hminus]^4` 且满足精确 Klein $V_4$ 不变性。**闭盒 `<` 剪枝（M1）与半开右支（M2）都因 $O(1/M)$ 边界壁损失不达标，非对称树直接去重（M3）会真实漏点**；唯一成立的是 **M4b 惰性 orbit 商树**（$V_4$ 两阶段先裂 `(1,2)` 得 3 规范盒、未过者再裂 `(4,5)` 归 7 轨道；Burnside 精确 $(M^4+3M^2)/4$，9/9 体积和 100% 守恒）。实测 `n1_i10` 3.824×、`n1_i30` 3.028×，叠加 11/11 全量 0-`atan` `y4` 单调（再压 4.42×）后 **Ox 106 从 4.95× RED 降为 0.90–1.05× HOL `PARITY`（906–1,056 CPU·h）**。
9. **L9 分板单调 + 共享引理族（`t11-has1-slabmono-scout-w1`，`HAS1-SLAB-GO`）**：
   - `T11-triple33` 15 条 `has-1` 债：在 $y_k \le 3.70$（配 `7823243247` 给 $\Delta>0$）上 $\partial\mathrm{taum}/\partial y_k \ge +0.2867$ 为**纯多项式**（0 `atan`/`sqrt`/`inv`），8 角点可坍缩为 2 角点；把共享引理从 1 条扩成 **4 条**（M1 $y_k\le3.70$ + 相邻短边 ≥2.28 + 对面短边 ≤2.30 + 另一长边 ≥3.40），合计仅需 **13 张 3D 多项式叶**即覆盖全 15 债的分板单调性。15 债 6,006 h → **65,479 叶 / 27.6–40.7 h（0.016–0.024× HOL，比普查估再快 22×）**。

## 7. 2026-12-10 全量 NLI `sorry` 耗时普查与重估（指针）

> 完整报告与逐债机读表：[`nli-recost-2026-12-10.md`](nli-recost-2026-12-10.md)、[`nli-recost-2026-12-10.tsv`](nli-recost-2026-12-10.tsv)（`HEAD 8fa6a2638` 实测，309 条开放 NLI 桩；锥内实时 `SORRIED` 总数仍以 pq 文件头为唯一权威）。

- **双向校准核心结论**：
  1. **向下大幅修正**：`T11-has1` 15 条已重定价至 **`41.7–54.1 h`**（M1234 实测 65,479 叶；**2026-12-10 ERRATA**：原 `has1-slab-reprice-w1` 的 `ext340`「`0_0_1`/`1_4_4` 8 叶」系 `search.py:400` 传整数 `340` 而非 `3.40` 导致的伪框 bug，已撤回）；`Kc` 17 桩因 `af38a30e2` 桥落库降至 **`1.0–3.1 h`**；`7823243247` T1（2,753 叶）借 `ℤ`-scaled `deltaXZ` 已在 `0.79 h` 编完（剩余 `7.9–8.9 h`）；`3508342905` 借 Route B 条件单调 + `TaumSlotKitDirty` 以 **`0.83 h` / 976 叶**落库（`c556dc95e`）。
  2. **向上诚实纠偏（关键红旗）**：`ox-v4-n3i30-close-w1` 与 `ox-v4-fleet-f1-w1` 9 债实测证明，现行 `OxV4` 流水线（`pCheckFuseTPS` `15.5–19 s/cert-leaf` + 逐债 `ShapeG/BridgeG` `0.9–1.4 h`）实际耗时是旧 `OXV4-PILOT` 估计的 **5.3×–6.6×**（高位盒 `n1_i29` 达 **15.8×**）；全 103 条开放 Ox 若沿现行流水线平推需 **`4,978–6,801 CPU·h`**（若接入 `y4-0atan-11` 为 `4,104–5,621 h`）。
- **现行总计与极端集中度**：309 条按现行已落库流水线合计 **`6,829–9,472 CPU·h`**；其中 **`Ox`（103 条）+ `T11-nonhas1`（19 条）= 122 条（39.5%）占去 89.4% 总耗时**，其余 187 条合计仅 `675–1,045 CPU·h`。
- **优化后目标**：通过 6 项零新增信任优化（① Ox 切 `OxIsland`/`PackedFuseSymK2T` + 共享 `OxShapeBank` + 紧凑发射器 + `y4-0atan-11`；② `T11-nonhas1` 推广 `has-4`/`has-0` 分板单调；③ LP Top 25 批量套 `350` Route B + `TaumSlotKit`；④ `782` T3 与 `POLY-ONLY` 全面 `ℤ`-scaled `decide +kernel`；⑤ `Tsk`/`Rest` 推广 L4 Schläfli + Padé [3/2]；⑥ 紧凑代码护栏），全库可压至 **`903–1,984 CPU·h`**（0.17×–0.37× HOL）。




