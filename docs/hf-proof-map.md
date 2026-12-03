# Hales–Ferguson 证明主线 ↔ 我们的 Lean 树 对照

> **路线图（2026-11-09 用户指定）**：本文件是推进的基础。维护规则：
> 行号与正文随落库漂移时，在下方「状态更新」追加带日期的条目，不覆写正文；
> 引用行号对不上时按声明名 grep（名是稳定锚点）。
>
> ## 状态更新
>
> - **2026-12-03（T11/Ox/LP/wt1 四线收线：T11 pCheckX 1.92 s/叶、4_4_4 2.69×；Ox 432 不能对齐、107 改挂值 DAG/Hessian；LP 549 已闭、257 fleet 646 叶；wt1 原位 NO-GO）**：详见 `docs/priority-queue.md` §1/§8 与快照 `t11-debt-map-w1`/`ox-debt-map-w1`/`ox-cover-builder-w1`/`hard3-hol-deepdive-w1`/`wt1-full-reemission-w1`/`packed-ops-ext-w1`。关键判决：T11 分支 emitter 用 `pCheckX`；Ox 107 不再走 432，改值 DAG + `AlignKit2.sRoot_f_eqP`；829 先叶数 pilot；257 的 NLI6 fleet 已建待实测；wt1 要回行数需 `Wt1LitCheck`（DEF-FIX 边界）。
>
> - **2026-12-02（`taylor-cert-oxfamily-ext-w1` 收线：叶数 3× PASS；per-leaf 50× HOL OVER-BAND；tag 8/9/11 = matan）**：落库 `82ba02959`（7 文件/2,378 行）：`S1Ox`/`S1OxStep`（`s1checkX`/`s1checkX_sound`、matan/wide atan；tags 8/9/11 = `matan`/arm b=1/wide `atan`，不是 flat/mud/mudLs；Ox y4 折叠后只用 0–5）、`S1OxNeg`（12 负控）、`S1LitC549`（字面 hints，不 reduce `dataFold`）、`OxSlice`/`OxSliceValid0/1`（93 节点 `vol_t` 子树、8 叶、8 `s1check` PASS、8 `ValidA`）。**实测**：checker-only **18.85 s/叶**、full 22.97（amortized 24.39）；736 节点外推 **181.8 s/叶、434.6 CPU·h/族 = 50× HOL、16.8× 10.8 s 3× 线** ⇒ per-leaf OVER-BAND；3× 叶数线**按旧分母** PASS（1.24×/2.03×）——**ERRATA（`taylor-cert-unit-audit-w1`）**：like-for-like 3.27×（107 箱实测叶和 995,048），3× 线不过；2.03× 分母全 230、分子只 107 consumer。**负结果**：exact-grid packed literals 去 `dataFold` 但总成本更高（C549 literal 15.61 vs landed 8.66 s）；full 736 未跑（tag 7 固定 π vs 任意 A1/A2 常数，constant-literal UNRESOLVED）。**判词**：叶数**按旧口径**达标、按 like-for-like 3.27× 未达 3×；per-leaf 是 Ox 族新瓶颈，下一步 = CSE/常数折叠、coarse packed hints、更便宜的 e 通道检查。实时数字以 pq 为准。
>
> - **2026-12-02（`taylor-cert-t11-generic-w1` 收线：通用 NLI API GO；T11 1_1_1 可证但 16.1 s/叶（3.74× 超 4.3 s）；tag-7 修复；OMKYNLT adapter gap）**：落库 `f1fd44734`（6 文件/1,246 行）：`NliKit`（n-generic `NliCert`/`nliCheck`/`nliCheck_sound`/`nliStep`）、`NliBridge`（`nliValidA`/`mkCtx`）、`NliC549`（回归同陈述）、`NliT11`（`t11Hmem_target`/`t11ValidTarget`/`t11Exists`）、`NliT11Neg`（5 拒绝）、`NliToy3`（3D 维度通用）。**tag-7 修复**：T11 `Leaf0` 有 `piLit`(a=0) 与 `const1Lit`(a=1)；S1 固定 π 规则对后者不 sound，API 改 per-cert 字面表。**T11 成本**：full 23.9 s TC/27.35 s wall/9.09 GB；hint fold 7.81 s；checker-only **16.1 s = 3.74× 超 4.3 s**；对老 exact 17.3 s full 1.38×/checker-only 0.93×；对 A2 2.3–2.8 s **5.8–7.0×**；瓶颈 `coversJet` 9.8 s + `evalStep` 6.3 s（149 节点大有理数）。**OMKYNLT**：`TaumD1Expr` 2,676 op（928 mul/8 sqrt，非 CSE）⇒ adapter gap，UNRESOLVED；接口已文档化。**判词**：T11 上新路径不比老 exact 快、远慢于 A2；A2 仍是 T11 路线；证书优势在 C549/Ox（93 节点 1.52 s）。实时数字以 pq 为准。
>
> - **2026-12-02（`taylor-cert-s1-checker-w1` GO：C549 `h_mem` **首次独立证成**；checker-only 1.52 s/叶；full 1.37× HOL）**：落库 `421a63dca`（6 文件/1,510 行）：`S1Trace`（`S1Encl` 点 v/g + 全箱 e + C²、`s1rule`=kit `evalStep` tags 0–6/10 + π）、`S1Sem`（`dMul`/`dVB`/`dPB`/守卫/`partial2_mul`）、`S1Step`、`S1Sound`（`s1check_sound`）、`S1C549`、`S1Neg`。**C549**：`s1C549Hmem`/`s1C549Valid`/`s1C549_exists`，**不消费 `r.J.e_mem`/`SJet.J.e_mem`/`checkNLI_sound`/`hMulN`/`stepMulN`**；A/B `s1C549Hmem_old` 同一区间、`s1Data root = pilotData r`。**成本**：import floor 3.24 s；full 4.93 s/叶（6.79 GB，1.37× HOL 3.606，3× 内）；hint `dataFold` 3.41 s、**checker-only 1.52 s**；packed literal hints 下 checker 已达标。负控 7 条 kernel + semantic narrow；全部标准三。**限制**：tags 8/9/11 未支持（C549 不用；Ox 族需要）；C549 tampered `¬h_mem` UNRESOLVED（toy 覆盖）。**意义：`Valid.h_mem` 不再是假设**；下一步 = Ox tags 8/9/11 + packed hints + 族 pilot。实时数字以 pq 为准。
>
> - **2026-12-02（`taylor-cert-jet-trace-w1` 收线：21 通道检查器 GO；C549 全箱 BLOCKED（核内证死）；S1 语义是必需）**：落库 `69b682f19`（6 文件/1,637 行）：`JetTrace`/`JetTraceSem`/`JetTraceSound`/`JetTraceCheck`（`jetTraceCheck_sound`，**完全独立于 `r.J.e_mem`**）/`JetTraceC549`/`JetTraceNeg`（toy `h_mem` + 10 负控）。**C549 全箱失败定位节点 82（sqrt）**：节点 19 `0 ± 20.18` → 节点 81 `[-1075.58, 7294.39]`（真值 ≈2719.3），kit sqrt 括号 `[42.15,60.51]` 无法覆盖；`c549BoxFails` 核证。**点箱 93 节点全过**（21 项全含）；A/B `abContain`（点 ⊆ 箱）20.4 s/9.3 GB（probe）。成本 6 模块 3.5–4.2 s/5.7–6.1 GB，C549 两判决 +0.7 s；全部标准三。**结论：全箱 v/g 语义不可行，kit 的「点值 v/g + 导数膨胀 + 箱 e」S1 语义是必需的**；下一步 = kit S1 checker（`dVB/dPB/dMul` 区间包含单调性，≈300–500 行）+ `stepX` 引理。实时数字以 pq 为准。
>
> - **2026-12-02（`taylor-cert-tighten-w1` 收线：整 prep 箱 3× 线 **已 PASS（k=0 kit）**；子箱线 C549 PASS、Ox UNRESOLVED）**：整箱口径 8,608/族 = **1.24×** HOL 6,963；378 族 3.25M vs 1.60M = **2.03×** ⇒ **不需要更紧的 H**。子箱 ≤100 叶线：**C549 PASS**（细分 k=1 **9.691 @0.095 s/叶**，slack 0.253934→0.375281）；**Ox 未达**（TM k=3 17.683/max 25.819 @35.0 s/叶；kit union k=4 31.257 @8.53 s/叶；**无 sound 路线 ≤1 s/叶 且 ≤13**）。naive T 1e3–1e5×、N/D 丢相消 738,654 @16.6 s/叶，均不可用。认证缺口：(b) cover+子箱 `e_mem` < (c) TM replay/manifest < (a) N/D 重放。判词 `UNRESOLVED`（当前表示/引擎/预算；非数学 NO-GO）；下一步 R&D（未实现）= QTM / 单 build 仿射 TM / float64 外向区间。实时数字以 pq 为准。
>
> - **2026-12-02（`taylor-cert-hmem-trace-w1` GO：通用 trace 检查器 1,434 行，91 节点 0.78 s；C549 Jet 通道 A/B BLOCKED）**：落库 `9f1e6709f`：`traceCheck_sound` + `h_mem_of_traces`/`h_mem_of_shared_trace`/`validA_of_traces`；toy `x³+1` 端到端，`h_mem` 独立于 `r.J.e_mem`；13 条 `traceCheck=false` + `narrowNotValid`（一致收窄 H + 同步改 slack，补 pilot 缺口）；91 节点 typecheck 425 ms / 增量 0.78 s / olean 883 KB（`maxRecDepth 8000` 仅 elaboration）；17 条 axioms 标准三。**C549 A/B BLOCKED（精确定位）**：`c549Cert.nodes` 是 Jet v/g/e 21 通道，无 per-node 输出区间证书；`dMul cert.wq` 宽度加权、`inv/sqrt/atan` 带守卫；标量 `Trace` 只覆盖 v ⇒ 需 **Jet 通道 trace** 或生成器 per-node 区间格式。这是下一块拼图；不伪造、不消费旧 `e_mem`。
>
> - **2026-12-02（`taylor-cert-pilot-w1` GO：C549 单叶端到端、零新信任、`e_mem` 0 行缺口；成本与旧叶同量级）**：`PilotC549.lean` 384 行纯新增（落库 `7b4828c6e`）：`ValidA` 从 Lean 侧根 jet 构造，`tmCheckA=true`，`tmCheckA_sound` 得同 `C549NLI0.leaf_pos` 陈述；`e_mem` = `r.J.e_mem`（`fold_sound` / `SJet` 字段，0 行缺口）；`pilotSlack_eq` = `0.25393418331904016`；6 条负控；14 条 axioms 标准三/`[propext]`。成本 22.39 s/6.87 GB/olean 322 KB vs 叶 9.35 s/6.69 GB/1.28 MB；**证书本体 ≈4.3 s 与旧叶同量级；`pilotCheck` 用旧 `dSlackOk` 搬运，不是独立净成本**——净成本要等 concrete cert + h_mem trace。实时数字以 pq 为准。
>
> - **2026-12-02（叶数单位首轮对表：旧 445×/43× 作废；总叶数比 **2.0×–4.4×**，不是数量级；per-leaf 75–242× 才是主因）**：HOL `prep.hl` 230 条 = 1 个不等式 id × 5 个 box 索引 × 46 个 component；每 prep 箱 **6,963 pass 叶**（1,601,434/230），199 叶/语句箱只是 1/31.8 的子箱份额。我方 378 族 × 8,608 = **3.25M**；对全 ox3q1h 1.60M = **2.03×**，对 S2a 的 107/230 子集 ≈745k = **4.37×**。旧「8,608 vs 199=43×」「378×8,608 vs 7,318=445×」均为单位错。总成本 322–405× 的分解 = 叶数 2.0–4.4× × 每叶 75–242× ⇒ **per-leaf 主导**，不是「100% 在叶数」。3× 门槛在射程内；≤13/≤100 叶是子箱口径的过严目标。待做：零 Lean 映射审计（46 box ↔ 5×46 prep；107 ↔ 230 声明；其余五轴叶数实测）。实时数字以 pq 为准。
>
> - **2026-12-02（TaylorCert 生成器收线：C549 `agg_ratio_H=17.15` 差 1.32×；Ox fleet 67.36 差 5.2×；Variant B 认证 T 不可达）**：`taylor-cert-gen-order2-w1`（84 文件、0 symlink、SHA 83/83 OK）：C549 93 节点全箱 `H_int` 到 **17.146**（目标 ≤13，差 **1.32×**），`slack=0.25393418331904016` 与 `C549NLI0` 注释逐位一致，生成 **0.0815 s/叶**；Ox fleet `agg_ratio_H` median **67.36**（49.66–87.38，差 ~5.2×）。认证 kit `e` 在 oracle 72 叶 0/72 pass、fleet 采样 11/11 pass。Variant B 抽样 T 代理 8/15/28/46 叶，但认证 naive T 35/43 箱域守卫失败、T 膨胀中位 8.3e4、8 fleet 叶 0/8 certified ⇒ 当前不可认证。发散通道 = A 的箱 Hessian 宽度 / B 的三阶箱上界，点值与分裂规则都不是。数据：exact-Q JSONL 11.3 KB/叶（A）⇒ 量产必须 packed；adapter 已对齐 `56311c8e9`（91 条 `CertA`，root BLOCKED）。下一步待定：C549 单叶端到端集成 vs `H_int` 收紧 R&D。实时数字以 pq 为准。
>
> - **2026-12-02（TaylorCert Phase 0 收线：≤100 叶阈值实测 `ε_H≤13`，现 kit 33–98 差 2.5–7.5×；B 不可行）**：`taylor-cert-format-bench-w1`（43 文件、0 symlink、SHA 42/42 OK）：Variant A 的 ≤100 叶阈值 **`ε_H ≤13.0`**（13→100、12→77、14→122），现 kit 叶级 **`ε_H=33–98`（median 57）** ⇒ 缺口 2.5–7.5×；真实逐项 sup 包络只需根 ~5.46/叶 ~2 ⇒ **7 叶**；格式 packed **582 B/叶**（1.16× 500 B 下界）。Variant B 需 `ε_3≤50`，但三阶认证 ~1e40× 超阈（HOL 无三阶机制）⇒ Phase 1 只走 A。**关键负控**：一致收窄 `H_int` + 同步改 slack 时算术 checker 无法拒 ⇒ `Valid.e_mem` 是唯一防线。**ERRATA（顺带）**：`ox-hol-faithful-engine-w1/bench/third_deriv.py` T 通道 bug（`mul` 双计 6 交叉项、`inv` 符号错；T 值 4.53×）不可复用，改用 Phase 0 的 `bench/ad3.py`。检查器已落 `56311c8e9`；下一步 = C549 93 节点叶 `H_int` 生成器探针（`agg_ratio_H≤13`）。实时数字以 pq 为准。
>
> - **2026-12-02（ERRATA：HOL 叶层两项单位口径作废；`taylor-cert-hol-t1-w1` 收线）**：① **「HOL 7,318 叶」是 azure 语句箱数，不是叶数**：OXLZLEZ 230 prep 箱 → 7,318 语句箱 → **1,601,434 pass 叶**（中位 199/箱）；旧「8,608/族 = HOL 总叶数 445×」作废。② **「372.5 CPU·s/叶」是每语句箱成本**（757.3 h/7,318）；每 pass 叶 **1.402 s（全量）/ 3.606 s（OXLZLEZ）/ 2.172 s（TSKAJXY）**；我方 269.61–338.92 s/叶 ⇒ **75–242× OVER-BAND**，旧「0.72–0.91×」是单位错（103–266×）。③ **语义修正**：HOL `second_bounded` 是**全箱** `∀x∈[lo,hi], ∂²f(x)∈H_int`（`multivariate_taylor.vhl:2407-2410`）；只有 f(c)、∇f(c) 是点区间；多项式部分**仿射**，二阶只进 `err/2` ⇒ 「order-2 point-center Taylor model」措辞与「二次多项式」路线（Variant B）不是 HOL 同形（`NO-COUNTERPART`）。④ **PARITY CARD**：D1/D3/D6 = PARITY、D2/D4 = STRUCTURAL-DIFF（下界 500 B/叶；最小叶 olean 1,278,992 B = 2,558×）、**D5 OVER-BAND 75–242×**。⑤ 章程 `docs/taylor-cert-layer.md` 升 v2；`SPEC_NOTE` 要求全箱 Hessian 三 sound 路线 + 80 字段 + 分裂/终止口径；三条在飞 lane 已收约束。快照 `~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/`（`PARITY_CARD.md` §E、`SPEC_NOTE.md` §C）。下方 2026-12-02 TaylorCert 定调条目中的 0.72–0.91×/445× 以本条为准。
>
> - **2026-12-02（近期重点定调：TaylorCert 证书携带 Hessian/Taylor model 层）**：Ox S2a **8,608 叶/族**，per-leaf 269.61–338.92 CPU·s = HOL 372.5 s 的 0.72–0.91× ⇒ 缺口 100% 在叶数；精确 Hessian oracle（同分裂/同目标）**72 叶=119.6×**；瓶颈=认证 Hessian 区间依赖膨胀（最坏 14,181×、tightest 76×）；HOL 路线=order-2 point-center Taylor model+interval remainder（`m_taylor_interval`，**不是 oracle**），机制已在库（`HOL2JetN`/`dInfl/dVB`/`dSlackOk`）；工具=C/Python 生成紧数据（不受信）+ Lean `tmCheck` 局部检查 + `soundness`（标准三/零 sorryAx）；Phase 0 格式/基准 → Phase 1 order-2 实例（≤100 叶）→ Phase 2 跨 bank（T11/WKGUESB/FHB/ZTG）。章程 `docs/taylor-cert-layer.md`；实时数字以 pq 为准。**（数字口径见上条 ERRATA；语义按 v2：Variant A 仿射+全箱 Hessian。）**
> - **2026-12-02（`kc-quickwin-census-w1`：25 Kc = 0 派生 + 9 一跳跃 + 16 essential；Kc 只等 LP 原子/四元桥）**：25 open Kc = `NliKcblrqcSplit.lean` 25 桩 = atlas Kc 26 − `nliKcblrqcIneqDefIds`（`Nli.lean:5934`）；atlas `--check` PASS。**DERIVABLE 0 / CHAIN 9（一跳跃到 open LP 原子：5735/p1/p2/case50/Tame9a）/ ESSENTIAL 16（13 q3 依赖 `ineq120_tauVEF` 四元桥 + 3 q4 依赖 `ineq119_tauVEF`）/ BLOCKED 0**；严格「已证中间件」口径 0/0/25。第一波 `AzimTriLo`+`nliLp_5735387903`（LP 原版 0.514 HOL h；桥 `Kc/AzimBridge.lean:245` 已在树，10 行接线）；p1 桥 150–200 行解锁 17/25。批次 890–1440 行/23–63 CPU·h/5–10 周串行 + ~50 HOL h LP 门。ERRATA：`bTame ≥ 0.206q` 方向错（`core_le` 给下界，17 行需 `KcArithKit`）；Tame9a 上游 sorry 注记过期（`TameLpPerimeter.lean:27` 标准三，4 行可供给）。实时数字以 pq 为准。
> - **2026-12-02（T11 性能与快赢：A1 FAIL / A2 成本 GO·紧度 NO-GO / 快赢 census）**：**A1 `t11-checker-defix-w1` FAIL**：同机基线 kernel 19.6 s；round 中间量 A1a 29.5 s（1.51× 更慢）、A1a′ 16.9 s（仅 −14%）、A1b 标量界 473× 不过；Q1 常量 box → 4.78 s；**ERRATA 2026-12-02（box-memo）：216 次/节点是语法引用计数，kernel 对同指针/`let` 只求值一次；Q1 4.15× 是常量 box 同时消灭 4 个 `QI.mul`/入口的上界，不是重复求值；sound box memo ≥ landed**。**A2 `t11-deriv-cert-channel-w1` 成本 GO**：一阶均值证书 kernel **17.3→2.8 s（5.5–6.8×）**、wall 22.2→8.96 s、RSS 7.59→6.1 GB、olean +14%；但紧度 NO-GO：root `V.lo=−0.3464`（需 >0），一阶丢 0.57 裕度、二阶 row-sum −1.547 ⇒ 闭本叶需精确 Hessian（回到 17.3 s）。**混合证书 `t11-hybrid-cert-w1` 收线（数据层闭、成本 FAIL、transport UNRESOLVED）**：同轮交错 A2 一阶 kernel 2.31 s / landed 精确 Hessian 24.5 s / 混合（97 H + 52 F）**44.9 s**（olean +43%）⇒ **比两端都慢**，≤8 s 目标未达；最小 H 集 97（结构 E-cone，无单节点可删），全 F 贪心 62 节点只到 `−0.0901`；e 通道验证单独 16.4 s（≈2× 目标且不 sound），Q1 4.78 s 上界因 lazy `decide` 不 force e 而不适用；`hyPass2_eq` `[propext]`、负控被拒，但 `Leaf0.target_pos` 的 transport（~500–800 行）未实现 ⇒ 按 §7 止损，判当前证书/checker 表示的负成本/工程结果（非数学 NO-GO）。**T11 快赢 census**：76 open = 35 `7550003505` 模板族 + 41 直挂；前 10 快赢（`5550839403` 180 行等）；Batch B 20–50 CPU·h、A 120–180、C 500–900；`755` farm 旧外推已归档（`docs/archive/scouts/t11-farm-old-extrapolation-2026-12-02.md`）。**`t11-755-decomp-audit-w1` 收线**：主导因子=**叶数**（HOL 2,208.47 CPU·h / 6,320 subcases；旧农场外推与叶数分解见 `docs/archive/scouts/t11-farm-old-extrapolation-2026-12-02.md`）；A2 叶级条件 GO（`1_1_1` exact 2,292 叶/1.72% 覆盖 ABORT，A2-only 746 叶；A2 叶数 ~0.35×、每叶 6.2–11.0× ⇒ 10–30× 优于 exact / 0.2–2× HOL），前置 = Python 搜索/发射器补 `AtanN |t|>1` wide branch（Lean 已落 `686431721`）。**ERRATA**：0/35 有逐条证书；仅 4/35 真全域第一析取（`1_1_1`/`1_1_2`/`1_2_2`/`2_2_2`）；19/16 是采样分辨率产物（`0_0_0` 3k 99.869%→60k 99.990%）；稳定分法 A4/B15/C1/D15，`4_4_4` 非 P 100% 走 c-slot/多项式。实时数字以 pq 为准。
> - **2026-12-02（S2a 侦察 + LP 数据叶压缩）**：**S2a**：`chain_idx2` 是已证条件链（`Ox3q1hChainBatch1.lean:307`），0/1,159 缺 `hsl`/`hbnd`（`Ox3q1hConcaveKit.lean:102`）；W1 后 live **689 槽/107 consumers/378 族**；全量 60–1150× HOL **OVER-BAND**（当前表示/预算，非数学 NO-GO）。**P0 三签名重扫收线**：8,608 / 8,608（同一分裂树）/ 8,486 叶 ⇒ 叶数对 B 不敏感；per-leaf 269.61–338.92 CPU·s = HOL 372.5 s 的 0.72–0.91× ⇒ **缺口 100% 在叶数**（8,608/族 = HOL 总叶数 445×）；分段 378 族 = 2.44–3.06e5 CPU·h = 322–405× HOL；**P1/P2 闸 FAIL**（单族 645–810 vs ≤100 CPU·h），不发单盒 Lean pilot，转 HOL-faithful 区间 Taylor（757.3 CPU·h/230）或 PAUSE_COST；8,608 基线 + 4 张叶表已交接 `ox-hol-faithful-engine-w1`；`K4` 在 y2/y3/y5/y6 变号 ⇒ B 方向支配不能全局化；族数 378→354→359→≤352。**`ox-hol-faithful-engine-w1` 收线**：8,608→8,608（10× 闸 FAIL），但同目标精确 Hessian oracle **72 叶=119.6×** ⇒ 10× 可达、需紧认证 Hessian；关键发现：HOL 叶层机制**已在库**（`HOL2JetN`=`m_taylor_interval`、`dInfl/dVB`=`eval_m_taylor_error/bound`、`dSlackOk`=`check_cell`、最宽维中点二分同式），瓶颈是认证 Hessian 区间依赖膨胀（depth-6 最坏 `max|e_kit|` 14,181× 真值、`errq/2` 16,515×；tightest leaf 76×/72×）；order-3 Taylor（2.05e41）与符号微分（1.12–1.58e7）两条收紧均失败；engine API 4 文件/753 行、4 模块 RC=0、soundness 标准三；下一步 = **Hessian 表示层**（Taylor model 高阶多项式/affine/逐项解析包络/interval Newton），目标 `max|e|/|H_true|≤2×`，oracle 72 叶为验收锚。`nli-campaign.md`/`handoff-2026-12-01.md` 的「chain_idx2 数学全闭」已 ERRATA 限定为 `∂²(c2_mfuna)/∂y4²`、box1、单签名。**LP 数据叶**：`lp-packed-bridge-p7-w1` P7/MED/H7 packed PASS（`decide` 7.8–8.1 s/6 GB；证明叶 60–72 s/12–14 GB/61 KB）；`lp-data-leaf-pack-w1` 方案 C PASS，P7 数据叶 **11.53 MB→45,888 B（Data）/86,952 B（Core+Data）**，全库 **5.82 GB 数据侧/9.21 GB 含证明**；语义桥 146/146 族、7 终端 p3–p6 PASS，p7 终端级 dense 仍 RESOURCE-PAUSED。均为纯新增、未接线、SORRIED 不变。**`lp-generic-sound-w1`**：generic `TermX.soundSp` + P7 瘦叶（104 行/olean 50,376 B，−36.3%；wall ≈0，成本 78% 在 align 68.9 s 的 `getD` ≈72 µs/cons 步；强删重放不省时间，全字面数据也救不了 align 且 ≈283 GB 不可量产）⇒ ≤15 s 方法层未达，单趟 align 待 `lp-align-share`；`LpPackedP7.lean` 为 data-leaf-pack 同 FQN 替换件。**`lp-align-share-w1`**：1,130 模板行（226×5）+ 单趟/分块 align 已证；P7 align 66.99→**23.47 s**（net 18.2，3.4×，RSS 13.28→7.06 GB），`P7_sound_share2` 24.20 s 标准三；≤15 s 差 ~3 s（row variables ≈12 s 主导，datum-cache 预计 8–11 s）；per-graph 共享后全库 align ≈119–143 CPU·h ✓；literal chunked cols 1.56 MB/终端 ⇒ 67 GB FAIL，须 pack 21 `Nat`（≈0.9 GB，解码桥未做）。
> - **2026-12-02（`ox-derive-72-w1`：72 条 Ox 派生闭账，六十）**：**SORRIED 442→370（−72；其中 28 条为 alias-only，上游 representative 仍 `:= sorry`，按用户 2026-12-02 账本口径计入；32 DERIVED + 12 CHAIN + 28 ALIAS）**。按 `nli-ox-corner-census-w1` 的 179 行普查：39 EXACT-TWIN + 1 EXACT-CLOSED + 13 BOX-INCL + 2 DOM-SLACK + 17 DOM-BOUND；零新引理/零新 import（19 条 DOM 边 `dihY` 系数差全 0，不需要桥），20 行前向引用用 `mutual` + `maxHeartbeats 2000000`。编排者亲闸：`Nli` 岛编 rc=0/0 error/342 sorry 警告（414→342）→ `Assembly`/`Final` 重编 rc=0 → 根面 589 行 sha256 `b2b6ebffac…` 逐字节不变；atlas `367+3=370`、`496=325+171`；落库 `ecd21a266`。实时数字以 pq 文件头为准。
> - **2026-12-02（`sharp-exact-pilot-w1`：OMKYNLT 真证，五十九）**：**SORRIED 443→442（−1）。** Phase A 全闭：P0 `taum_at_regular : taum 2…2=0`（纯代数；**不需要** recon 预估的 `π·const1=sol0`/`arccos(1/3)` 链）→ P1 `taum_hasDerivAt_y1`（复用 `Gamma4Deriv4.dihY_hasDerivAt_y{1,2,3}` + 线性 `ly`）→ P2 `mainEstimate_OMKYNLT_3336871894_of_mono`（`deltaY_reg_box_pos` + `taum_cycle` + 严格单调）→ P3 144 叶 TM-hull（12 叶模块 + Tree + Slot；单叶 ~24 s/10.76 GB，合计 ≈1.0 CPU·h，kill 线 330 叶/114 s 内）；`nliT11_OMKYNLT_3336871894` 在 `Nli.lean` 以 `Kepler.Text.mainEstimate_..._proof` 接线（+1 import +1 body，陈述冻结）。编排者亲闸：16 模块 + `Nli` 岛编全 RC=0（0 error）→ 4 条探针全标准三、零 sorryAx → 根面 589 行 sha256 `b2b6ebffac…` 不变；atlas `439+3=442`、`496=397+99`；落库 `1f3ae93dc`。**Phase B**（9 文件 669 行，落库 `14f7ad6fd`）：`IysSlotsCond` 的 S1–S6/L1' 7/8 slot + `bank_TSKAJXYIYOUOBFsharpv2_of_l23 (hL23)` 全标准三；唯一缺口 `hL23`（γ4>0 on `[2hplus,√8]×[2.05,2hminus]`）——D2C-faithful replica 逐位复现旧 403 叶数据，但旧叶 kernel 8/12 判假 + 单肥叶 1,097 s/78.7 GB 超 24 GB 护栏 + 无单调捷径（∂γ4/∂y4 变号）⇒ **BLOCKED（当前表示/引擎/资源圈；非数学否证）**；`nliTskIYOUOBFsharpv2` 仍 sorry。D3 OVER-BAND 4.30×（CARD A：手写 20,065 B vs HOL 4,666 B）已如实上报。实时数字以 pq 文件头为准。
> - **2026-12-01（`kc-geom-bridge-w1`：2 条 Kc azim 几何桥真证，五十八）**：**SORRIED 445→443（−2）。** `AzimBridge.lean` 454 行纯新增（`Kepler.Nli.Kc`，零 axiom/sorry/admit/native_decide）：六步几何提取 `Contravening → FullySurrounded`、`wk_fan3` 三元环、`wk_azimDart_eq_dihV`、`dihV→dihY` 公开桥（LocalAuto18/38）、六长度 ∈[2,2.52]（三范数 ← ballAnnulus；三边 ← Packing ≥2 + ESTD ≤2.52）；实例化闭 `nliKcblrqcAzimTriHi`（`5490182221`，`<1.893`）与 `nliKcblrqcAzimNontri`（`2570626711`，`1.15<`）；`kcAzimTriLo_of_lp573` 接口留 wave B。陈述冻结（仅 1 import + 2 处 `:= sorry` 替换）。编排者亲闸：fresh 岛编 AzimBridge/KcSplit/Nli/Assembly/Final 全 0 error（KcSplit sorry 27→25、Nli 415），两原子+桥件探针全标准三，根面 589 行 sha256 `b2b6ebffac…` 不变；atlas `440+3=443`、`496=398+98`；义务图 441 节点/7 边（2 条 Kc 共证边已消费）。落库 `4e77a269d`。实时数字以 pq 文件头为准。
> - **2026-12-01（`nli-reductions`：8 条派生闭账，五十七）**：**SORRIED 453→445（−8）。** 义务对称轮 2（`3e7023b92`）的两类机检候选落地：① `nliLp_181212899_{0,2,4}` 由 `{1,3,5}` 经原版 `mk_iqd` 显式反演（swap `y2/y3`、`y5/y6`；`dihY_sym23P25` 回写）派生；② `nliOx3q1h_n3_{i18,i38,i13,i10,i2}` 由 `{i16,i36,i11,i8,i0}` 经盒严格包含（仅 y4 上界差，`linarith [h4h, mi_hminus_prop.1]`）派生。陈述均冻结；8 条 `#print axioms` = 标准三 + `sorryAx`（仅经上游未闭件）。实际数学工作量压缩为 6 张 Ox large 证书 + 3 张 LP odd 证书。编排者亲闸：`Nli` 重建 rc=0（415 sorry 警告 = 423−8，250.3 s/11.8 GB），`Assembly`/`Final` rc=0，根面 589 行 sha256 `b2b6ebffac…` 不变；atlas `442+3=445`、`496=400+96`。落库 `4e2837be2`。实时数字以 pq 文件头为准。
> - **2026-12-01（`lp-t11-shared`：3 条 LP 债经 T11 同 id 共享证明闭合，五十六）**：**SORRIED 456→453（−3）。** `6c524aa7` 义务图的 3 条 `existing_proof_candidate` 经核为真免费件：`lpIneqStatement_00{1,2,3}` 与 `mainEstimate_<id>`（`4821120729`/`8631418063`/`8346775862`）盒与结论逐字相同（`eulerAX` vs `eulerAX_t11` 体同故 defeq），`Nli.lean` 中三条 LP 声明以在树先例 `nliLp_6184614449` 同款 6 行桥替换 `:= sorry`（陈述零改动）。编排者亲闸：改前探针三桥全标准三；`Nli` 重建 rc=0（423 sorry 警告 = 426−3，249.5 s/10.6 GB）；`Assembly`/`Final` rc=0；落库后三条 `#print axioms` 标准三；根面 589 行 sha256 `b2b6ebffac…` 不变；atlas `450+3=453`、已闭子债 88 = 46 Ox + 32 T11 + **7 LP** + 3 Kc。落库 `2b3e462a`。实时数字以 pq 文件头为准。
> - **2026-12-01（`fhb-sym-split-w1`：`nliRestFHBVYXZa` 派生真证，五十五）**：**SORRIED 457→456（−1，rest 22 不再是独立债叶）。** 新建 `FhbHybridBridge.lean`（471 行，16 定理全标准三）：`gamma4fgcy`/`yOfX rad2X` 的 sym23/sym26 不变性（复用 PA25 Part03 公开件零重证）+ `fhb_a_of_v2a : bank_FHBVYXZv2a → bank_FHBVYXZa`（v2a 第三支在 sym23 点逐字给出 a 的 eta 槽，`0.0057 > 0` 收口）；`nliRestFHBVYXZa := fhb_a_of_v2a nliRestFHBVYXZv2a`（陈述冻结，`sorryAx` 仅经上游 `nliRestFHBVYXZv2a` 传导）。附带纯代数件：精确切口 `y_cut=17/8` 上 `eta_y(y1,y3,y5)^2 < 1.34^2` 整块闭合（`B_eta`）、sym26 减半、`B_seam_tiny`/`S_y2`/`S_y4` 接口 Prop（hybrid-pilot 输入）。编排者亲闸：主池重建 `LpIneqProps`/桥/`Nli`/`Assembly`/`Final` 全 rc=0（`Nli` 426 条 sorry 警告），根面 589 行 sha256 `b2b6ebffac…` 逐字节不变，atlas `453+3=456`、obligation graph 459 节点/12 边 `--check` PASS。落库 `52002892`。实时数字以 pq 文件头为准。
> - **2026-12-01（non-LP fallback DEF-FIX + 义务复用图，五十四）**：**SORRIED 457 不变，语义假闭合面清除。** ① `lpIneqProp` 的非 LP `certLookupDomain → True` 回落移除，表外 id 统一 `False`；三条锥外 VACUOUS 影子 `*Ids`（Ox/Main/Pack）退役，真实 LP/Kc `*Ids` 保留。文件直挂桩口径变为 454，`454 + 3 = 验收锥 457`（4 直挂 + 1 hLP − 2 条保留影子）。② 新增 `scripts/nli_obligation_graph.py` 与 `docs/nli-obligation-{nodes,edges}.tsv`：把开放义务、已闭证明、同 registry 共证候选、LP→Kc 几何桥复用和显式蕴含候选分机读记账；首版 459 节点 / 12 边，含 3 条 T11→LP 已有证明接线候选。③ `nli_debt_atlas.py --check` 改按 454+3=457 刹车；`scripts/sorry_census.py` 的 `ASM_STATIC_EXTRA_ALLOW` 同步只剩 2 条真实 `*Ids`。实时数字仍以 pq 文件头为准。
> - **2026-12-01（`repo-hygiene-exec-w1` 补记，五十三；11-27→12-01 合并段）**：**工具链迁移定格 + 6D NLI6 全链首次端到端闭合 + T11 快赢片开张 + LP R1 转向——SORRIED 声明级记账链 48→46→542→496→491→472→471→466（拆债改记账粒度，债务实体零新增；现行 466 以 pq 文件头为准）。** ① 2026-11-27 工具链迁移（用户裁决）：默认 Lean 4.36.0 + Text-only `KeplerText`（Text 锥 885/885 oleans，`textCapstone` 标准三）；2026-11-28 结构重构 Text 锥 868→892→885、`Kepler.Final` 闭包 9,199→9,165；2026-11-30 用户裁决 NLI 车道默认 4.32.2（`.lake-432` 池）。② **6D NLI6 全链 G0→G5 首次端到端闭合**：C549 1,983 叶 fleet（G4 `226f65f0`）→ cover 树（`d149eaab`）→ StmtBridge（`755c61d7`）→ G5 装配接线 `nliLp_5490182221` 真证（`7a948d74`，472→471，编排者亲跑 `#print axioms` 标准三）——主仓 `Nli.lean` 债务首次由完整「发射→叶验证→装配→桥→接线」链关闭。③ **T11 快赢片切片 A 5 条真证接线**（`t11-fastwin-fleet-w1`，`9d9fc63a`，471→466）：`4821120729`（1 叶）/`5557288534`（42 叶）/`4887115291`（75 叶，首个 wide-atan 全链闭合）/`1348932091`（124 叶）+ pilot `7881254908` 补接线（0 新叶；标定与投影见 pq §1 `t11-bfarm-pilot-w1` 行）。④ **LP R1 转向**（`lp-r1-scale-w1`，2026-12-01 收线，零 Lean + 1 探针）：U-1 keep-last 语义钉死（150/150 复算）+ `emit_recipes.py` 10 终端全过 + 全库精确总账（19,715 图 / 43,078 终端 / **42,889 feasible / 31,993,824 行 / 444.3 MB**）+ 第 2 终端 `by decide` 探针 PASS——R1 量产前置全部就绪（hLP 关闭路线的工程侧无剩余未知数，余量为预算决策）。⑤ 桩机读台账 `docs/nli-debt-atlas.tsv` 同日重钉 466 口径（`--check` 刹车恢复 PASS）。实时数字以 pq 文件头为准。
> - **2026-11-19（18:03，编排者，五十二）**：**下午整波：ZTG Bernstein 试点三件全绿落库 + 五路侦察全 GO（③解冻包整体清空）——SORRIED 51 不变（弹药/接口入库，债面等批产）。** ① `ztg-bernstein-pilot-w1` 收线落库 `57eded64`：`ZTGDgrad0011`（972 系数导数符号证书，166 s/15.9 GB）、`BernsteinRoot1100`（**1,215 系数根叶**，348 s/17.2 GB）、`ZTGPruneGlue0011`（**0_0_1_1 债盒义务 `ztgG_box_0_0_1_1`**，7 s）——编排者亲跑 12 名探针全恰标准三；**定标：千系数 Bernstein 件 = 分钟级**（表示路线量产可行）。② `cell3-wt1-build-w1` 诚实收线 **BLOCKED-on-cost**（数学真/区间完备证明，Lean 化 ~10⁵ 行超预算两数量级；路线 B 实测更差）；归约接口 `NliBanks21` 落库 `e8d58205`（16 探针标准三，一行接线位备好）；选项 b「二阶塔」侦察已发车。③ **五路侦察全 GO**：sqrt8 双侦察收敛（S·a antitone **10-cell 电池** ~700–1,000 行 + 重估 38–67 cell 备胎；math5-w4 §9「8× 余量」**公式转录错 ERRATA** ⇒ PR-47 入册）、wt0 路线 R 五件套（角点极小 +1.78e-4 有理、三面墙结构、log 支仅 0.02% 体积帽）、**IXPOTPA 分解路线**（HOL 原版 61 片 163 s 考古同构印证；「自相似阶梯」= IA wrap 伪象二度 ERRATA；d3∨d4∨γ23 全盒 30,000/30,000 ⇒ decide 重放问题整体消失；~3–6 车道日）——**③包（certtm 解冻）至此无任何债依赖**。④ `ztg-joint6-scout-w1` GO：六债必须**联合证书**（解耦 margin 全负；ztgG 只证 dihY 半边）、路线 B 角点表全胜（角落塌缩零损失）、**W0–W4 战役包**（中位 31k 行/墙钟 4–7 天，与解耦 4 角点表并跑可 −10 清零 ZTGIJCF4 全家族）。⑤ PR-48 入册（语法错误后 parse recovery 假绿——自审计在 error≠0 时作废）。LP 链 A/B 暂停让槽、终局链在飞（夜间 CertPilot + e2e 树重建）。实时数字以 pq 文件头为准。
> - **2026-11-19（12:05，编排者，五十一）**：**封账批六资产 + Bernstein 内核表示 GO 落库（SORRIED 51 不变——债面未动、弹药入库）**。① 六件 11-18 验收资产逐笔落库（每件直编 RC=0 + 亲跑 `#print axioms` 恰标准三）：`FhbEtaCurve`（`8848b526`，FHBa η 曲线代数核心 + 三归约接口）、`Gamma4ConcaveBridge`+`Gamma4DerivSecond`（`b9134d34`，atan-free 二阶闭式 + 凹性桥）、`FhbFloorMono`（`032857d0`，fiber 凹性 ⇒ m3/m4/m5）、`NliBanks19`（`431fb92a`，wt2A 三维核归约 `bank_QZECFICwt2A_of_core`）、`FhbG3posCurve`+`FhbG3posEndpoint`（`20ee1cd5`，`g3c_endpoint_gamma4` 端点真证，332 s 重编）、`NliQitnpea12ArctanSeries`（`248fde92`，交错 Taylor arctan FTC 上界）。② **`bernstein-kernel-representation-w1` GO：81 系数 Bernstein 叶以 peel 表示过 Lean 内核**（`BernsteinLeaf0011`，`9a4a9dc6`，14.9 s / 公理恰标准三 / 零 MvPolynomial/Finsupp/decide）——前代表示的结构性阻塞被 IneqAgent 式 `node+positivity+ring` 变体绕开；ZTG q=36/25 根盒多项式义务 1 叶落地 ⇒ **ZTG 解耦 4 债的 1.2–2.4 万行角点表路线有了「1 叶/债 + 剪枝胶水」替代候选**（两次单调剪枝未形式化、胶水两条在快照 DELIVERY §4；1,215 系数根叶与量产未批不做）。③ 基础设施：LP 构建池事故恢复链发车（193 olean 串行重编，单件实测 522 s ⇒ ETA ~27.5 h，链尾自动接 e2e 树可视化重建）；AGENTS §7.1 重组为 ≤20 条、全文入 `docs/pitfall-register.md`。实时数字以 pq 文件头为准。
> - **2026-11-18（08:50，编排者，五十）**：**基线 AQ——`nliTskXLLIPLS` 真证（SORRIED 52→51），TSKAJXY 全盒装配落地**。`tskasm-land-w1` 三笔 `58ade83a`/`c940aae7`/`e4c384e6`：6,612 leaf 源（与 kernel 波已编源逐字节同）+ 装配层 202 模块/23,832 行（`PosTree` 泛型覆盖树 + 199 shard cap48 + 骨架 + Close）+ Assembly 接线（`sorry` → `Kepler.Text.packIneqTskXLLIPLS`，Assembly sorry 58→57）；两处人拍板位点 `tsk_atan1_eval`/`tsk_box_eq` 均 `rfl` 一次通过。编排者亲验：6,815 文件 sha `-c` 全 OK；从落地源重编装配全链 RC=0/0 err；`#print axioms` `TskXLLIPLS_pos`/`packIneqTskXLLIPLS`/`Assembly.nliTskXLLIPLS` 全标准三；根面 589 = 585 native + 标准三 + `sorryAx` 且与基线 AP 逐条同集（new∖base=∅、base∖new=∅）。地图定档 K_REACH **2,108,657**（+7,459）/ SORRIED **51** = Assembly 51（50 `nli*` + 1 hLP）/ Text 0 / AXIOM 585（0/0）/ MODULES 12,140（+6,818）/ COVERAGE 98.4989%（−0.9213pp，6,612 叶模块入 universe）。
> - **2026-11-17（19:10，编排者，四十九）**：**Gate-0 实测复测收线 = NO-GO 实测确认（p3/p2），CERTTM2-ENGINE 路线出局**。`gate0-measure-w1`（11.7 CPU·h）实测：p3 s*>56.2（N≥248=191 闭+57 开，下界定理）、p2 s*>52.8（N≥548>288 锚）——双双落 jet3-g0 外推带 35–80 内，原判方向与量级证实；p1 灰区（s*>16.7 零闭合，无 GO 证据）。提速落库 `12c81dee`（engine_cert.py ×6.7：T2-dead 预切+sep_early+Hd/Ho 合并；188 叶重放 0 mismatch，证书机器零改动）。后效：43 条 gate 冻结债归口农场/LP 两类；43 条分类计划待排产（与 farm-ops-w1 合流）。§1.3 引擎判定行更新为「NO-GO（实测）」，快照 `gate0-measure-w1/`（MEASURED_VERDICT.md）。

> - **2026-11-17（16:05，编排者，四十八）**：**基线 AP——`nliCell3QZECFICwt0corner` 真证（SORRIED 53→52），math5 五债战役首笔 −1**。`math5-w4` 交付 `NliBanks18.lean`（2,970 行：§8 mega-lemma 拆 15 独立引理，solA/B/C + dihA/dihY×2 六槽 HasDerivAt → 组合 → 单调下界 0.0094；`nb18_dih_swap23` 新引理）+ Assembly 接线（删除面恰= sorry 行）。编排者闸全过（直编 RC=0/0err、Assembly 岛编 RC=0 46.9s、亲跑 `#print axioms` ×3 恰标准三）；地图定档 K_REACH 2,101,198（+113）/ SORRIED **52** = Assembly 52（51 `nli*` + 1 hLP）/ Text 0 / AXIOM 585（0/0）/ COVERAGE 99.420190%。剩余四债 sqrt8→wt2A→wt1→iyou 同套槽件配方续打（件 2 已 resume）。

> - **2026-11-17（08:15，编排者，四十七）**：**`ztgmain-w2` 收线落库 `decbc61c`——`NliBanksZTGIJCF4Dih`（新模块 6,191 行/143 声明全标准三，cone-neutral），ZTGIJCF4 dihY 半边四箱收口**。`ztgG_box5` (c) 路线一轮成型：32 角点假设显式命名 + 31 步 Jensen 链全 term-mode + 逐坐标二次符号化（`unfold deltaX deltaX4; ring`）/linarith 步——零 defeq 爆炸（w1 的 (a)/(b) 两路全灭后 (c) 一次过）。四条 `ztg_dihY_<bits>`：**1.008/0.875 ≤ dihY**（编排者亲跑四箱 axioms 复验恰标准三）。勘误 w1：字面角点不可证 → `NliBanks7.hminus_ge_123175` + `mi_hminus_lt_h0`（零新 import）；gen_dih.py 三 latent bug 修复。数学新发现：deltaX 每坐标 x2..x6 均二次。γ4 侧等角点表裁决；四箱+Kit A 已是任何 γ4 路线共同前置。

> - **2026-11-17（02:10，编排者，四十六）**：**Gate-0 判定 = NO-GO（边缘、外推口径；`jet3-g0-w1` 24 h 内交付）**。PASS 项：TM-hull C1 certOk **132/188**（≥100 线 ✓；并发现修复 emitter `exprs.dihXf_t` 置换 radicand floor 缺陷 = certOk 0/188 的一大半根因，落库 `ca1c7677`）、P2 decide ≤4 s/叶 + axioms [propext]。FAIL 项：certified B&B 宽前沿 60–120 s/节点 → 叶数外推 **s*≈35–80 ≫ 30**（ρ1 中位 24.7；瓶颈 = 一阶线性 wrap ×2/细分）。**后果：CertTM2/ENGINE 路线出局（pre-agreed 判定表），ENGINE 波四工单搁置、43 条冻结**；无 gate 可清 9 条（XLLIPLS 在飞 + 纯 MATH + 现行引擎 4 + ox3q1h 角点表）。战略分叉（A 接受/ B 质疑外推/ C 混合 132+56）待用户裁决。资产：patch `ca1c7677`（exprs 修复+tmcarry+engine_cert 可复用）、P2 模板（decide 位点模式）、188 叶 ρ1 表。详见 `nli-campaign.md` §1.8。

> - **2026-11-16（21:15，编排者，四十五）**：**`ztgmain-w1` 收线落库 `f47d472f`——Kit A `ZTGDihKit` 冻结（新模块 171 行/8 声明全标准三，cone-neutral）**。核心件 `ztg_atn2_ge`：`s·|y|≤x ⇒ atn2 x y ≥ arctan s − π/2`——**角度下界完全化归多项式不等式、无三角常数**；有理 arctan 下界（8/5≥1.008、6/5≥0.875）+ 逐线证书多项式 `ztgG`（irreducible 防 defeq 爆炸）。未闭：`ztgG_box5`（32 角点凹性归约）两实现路线 isDefEq 爆 40M heartbeats，三条候选解法交班（数学 32/32 线 +1218/+684 已验证）；Phase-0 证书：四解耦债 32 线 Bernstein 全过、六 joint 债直接形式不成立（符合预期）。编排者闸三件套全过（apply-check/自编译岛探针/亲跑 8/8 axioms）。下一车道清单 `ztgmain-w1/DELIVERY.md` §4；lean 槽已空（kernel 波唯一 lean）。

> - **2026-11-16（20:25，编排者，四十四）**：**`certtm2-emitter-w1` 收线 + 发射器落库（`c10e1f6d`，pipeline 纯新增 10 文件 2,583 行）**。3 叶校验：叶数 **81/60/47** 与 g4port s=10 零失配（float 逐位一致）、采样 **0 违例**（float 300 点×188 + mpmath 60dps 复核 98 叶块）、确定性 SHA 双跑一致。**关键测量 `certOk = 0/188`**：C1 纯区间求值宽叶 wrap 严重（GB ~500×/HB ~5000×、细分 ×2/级不可行；归因 rad 相关性丢失 + (∂)² 复利 + 19 dihY 无关联求和）⇒ **Gate-0 的 C1 判定必须用 TM-hull/Δ-族精确值域载体**（JET3_PLAN 原设计确认），纯区间版出局；soundness 无恙；NO-GO 分支 engine/dyad/audit/exprs 可复用。快照 `certtm2-emitter-w1/`（DELIVERY/SCHEMA/VALIDATION/out 证书样例）。

> - **2026-11-16（16:45，编排者，四十三）**：**`terminal11-census-w1` 收线——`nliMainNonlinearTerminalV11` 109 支全普查 + cell3 wt 补测（零 lean，CPU ≈1.5h）**。route_tag = **ENGINE-LEAF 21**（20 支 T11Glue 已粘 + `8405387449` 在库未粘 498 分片）/ **FARM-EMIT 85**（5 case JSON + 35 hex 模板 + 40 直发 atan + 2 prep + 3 多项式分割）/ **MATH-REDUCE 3**；零 UNRESOLVED。**闭合算术：关该声明还差 88 支证明 + 接线 = 85 农场（scout 口径 500–700 mh，TM 视 Gate-0）+ 3 MATH（余量精确已测：num1 +52.512319/+11.734635、645 slab −0.46104538，皆「multiaffine+单变量凹 ⇒ 64 顶点枚举」即完整证明）+ 1 补粘**；部分证明不减 SORRIED（合取债）；T0 语句级展开已落库（LA1:1900–2158，map52「未估」STALE）。wt：wt0 FARM-BLOCKED 维持（farm 盒最小 +1.783e-4 但三轴导变号）、**wt1/wt2A MATH 可行**（y5/y6 严格单调 + y4 一维证书；极小 +4.514e-5/+3.011e-3）⇒ cell3 工单族 +2 候选。ERRATA 六条（map52 104→83、γ4 记法、补粘合/先行步 STALE、recost 36→35、route 6→3、scout 89/87→85）。ERRATA 详见 `nli-campaign.md` §1.7 注 + §1.9；快照 `terminal11-census-w1/`。

> - **2026-11-16（14:40，编排者，四十二）**：**`jet3-pre-w1` 收线——Gate-0 预研 + CertTM2 WBS（零 lean 零计算）**。GO 概率 ~60–65%；**Gate-0 重定义 = d2B 供给器紧度 pilot（修正 g4port"evalJet3 紧度"判词）**：C1 供给器首选——HOL formal_ineqs 同配方量产 23,237 叶背书（safety 落 s=3–10），Lean 侧资产 90% 已在树内量产（`derivIExprM`/`DerivSafeOnM`/`checkPosFaceLo_sound` C549Mono:52/87/438、`evalTMHullD2` CertTM:3814），**新数学仅 2 件**（`taylor2_faceLo`/`concFace`）；C1-最短路径 ~19 引理/1,900–2,600 行，Jet3 三阶 flat 槽为升级件（+21 引理/2,600–3,800 行，非嵌套——嵌套 TM 实测 190× 紧度污点）。GO 判定 = 包络回灌 B&B 叶数（s*≤10 GO/10–30 灰区/>30 NO-GO；等价 2×HOL p1≤278/p2≤150/p3≤64）；最大风险 p1 MONO 宽维叶（w≈0.116、余量 7.8e-4）。考古：HOL formal_ineqs 止于二阶，三阶为本仓新杠杆。`jet3-g0-w1` 工单建议就绪（P0–P3，DELIVERY 内），等二 lean 槽空出即发。详细 `nli-campaign.md` §1.8；快照 `jet3-pre-w1/`。

> - **2026-11-16（14:25，编排者，四十一）**：**`nli-map52-w1` 收线——52 条 `nli*` 全量路线地图（纯读码，零 lean，发车 2.2 h 交付）**。对账零差异（map.tsv SORRIED 段 / pq 文件头 / Assembly.lean :402–:1834 + :7104 三方逐名吻合；族分解 rest 38（含 ZTGIJCF4×10）+ tsk 5 + cell3 5 + 直挂 4）。route_tag 分布：**CERTTM2-ENGINE 31 / ZTGIJCF4-KIT 10 / MATH-REDUCE 4 / FARM-BLOCKED 3 / LP-GATED 2 / CORNER-TABLE 1 / IN-FLIGHT 1，零 UNRESOLVED**（本车道新判 0 条，全部落在 recost 34 + audit 7 + g4feas/g4port + 在飞上下文覆盖内；价值 = 判词首次逐条对齐债单本体）。**endgame：Gate-0 过 ⇒ ENGINE 波可吃 43/52；挂 ⇒ 只能整条清 9 条**（其余 43 条冻结 Gate-0/农场/LP 三类 gate）。空白点：TerminalV11 104/109 NO-CASE（下一审计车道候选）、cell3 wt 主盒单调未测、**锥外 5 条 `*Ids` sorry 不在债单（锥扩展 SORRIED +5）**、Assembly:1897 过时注释（清理第 4 条候选）。详细 `nli-campaign.md` §1.7；快照 `lane_snapshots/nli-map52-w1/`。

> - **2026-11-16（10:36，编排者，四十）**：**`nli-rest-math-audit-w1` 收线——7 条 MATH/MATH-FARM 判词**。ENGINE 三条：FHBVYXZa（分支改写：主支 ∨ eta126²<1.34² 两支即足、rad2 冗余；minimax +7.677e−3；80–260 叶/1.4–4.4 CPU·h）、FHBVYXZv2a（+2.124e−3；100–300 叶/1.7–5.0 h）、QITNPEA5400790175a（主支 min −7.2693e−3 在双折点角；+4.121e−3；100–280 叶/1.7–4.7 h）——全在 g4port 判停线内。RQWUDDU = ENGINE primary（minimax +2.155e−3 三支等振；ERRATA triage 0.00474→0.002155）。MATH-REDUCE 三条纯手工可写：Cell3corner 300–500 行（三轴导 +0.017585 全正 + matan 全程正支）、Cell3sqrt8 400–800 行/0 CPU·h、IYOUOBFsharpv2 1–1.5k 行 hybrid。前 3 推荐工单 = cell3-corner-mono-w1 → cell3-sqrt8-mono-w1 → iyou-sharpv2-slots-w1（各 −1）；ENGINE 波（Gate-0 后）FHBVYXZa→QITNPEA→v2a→RQWUDDU。CONFIRM：角点 dip 精化 −5.55894e−3/−1.12589e−2/−7.26930e−3（VERIFIED-iv）。评测器 12 标定 pin 全过；零 lean/零仓库改动。kernel 波同刻 609/5,212（0 FAIL）。

> - **2026-11-16（10:19，编排者，三十九）**：**`tskasm-prep-w1` 收线——TSKAJXY 装配材料全就绪（纯 Python）**。6,612 叶（5,012 old + 200 族 A 子叶 + 1,400 B）三重核对全过（划分=cert 0..6511、`_pos`/`_check` 名逐条命中、盒两路逐 Fraction 相等）；族 A 100→200 替换后 T6612 = 6,612 叶/13,223 节点，逐节点精确 tile + swap 路同构，`SPLIT_COVERAGE.tsv` 100×True。装配方案 X = **202 模块/23,832 行**（134 行泛型 `PosTree` + 199 shard cap 48 + 630 行骨架 + 48 行收尾），decide 位点仅 397，先例 `C1965189142aHull`；可编译源已生成 `assembly_out/`。`VALIDATE_OK` 174,135 项 0 失败；装配净预算 5–8 h（kernel 波收线后；族 A 200 叶内核已含 kernel 波）；唯二 TODO = `tsk_atan1_eval` 桥 + `tsk_box_eq := rfl`。另：w2 快照 `pool_olean` 缺 58 枚 B olean（6385..6442），已备份 `pool_missing58/`。kernel 波同刻 574/5,212（0 FAIL）。

> - **2026-11-16（09:39，编排者，三十八）**：**`g4port-w1` 收线——CertTM2 引擎原型 GO（条件式）**。四杠杆全部复现（二阶 Taylor + 逐子盒局部导数剪枝 + 凹/凸 glue + 自适应 PQ）；pilot 叶数 **81/60/47**（s=10）/ **30/22/10**（s=3），估计内核 **1.35/1.00/0.78 CPU·h**、行数 **4.15k/3.10k/2.45k**；对比 HOL 139/75/~32 叶、bb_arb ~10⁵ 叶/1,100 CPU·h、centered-form 131k/16⁶ 叶；vs HOL CPU 少 ~7×（单叶 27–50s vs 442s）。三点校准逐位一致；逐叶 300 点采样校验全过；全部叶数为 ESTIMATE（L3 三阶导采样界，s=10 时 Hessian 包络 ~1.2% 探针越界）。**唯一 Gate = Lean `Jet3` 三阶导界等效 safety ≲10**；Gate-0（1 天）= `Jet3.lean` dyadic 三阶区间 AD 紧度 pilot；过关 ⇒ `CertTM2.lean`(~2k 行)+`BBTree2` ⇒ 落地 #147(47)→p1(81)→p2(60)，逐件标准三。零 lean、零仓库改动。kernel 波同刻 507/5,212（0 FAIL，ETA ~36.8 h）。

> - **2026-11-16（07:10，编排者，三十七）**：**`g4hol-w1` 收线——HOL 没有更便宜的 γ4 形式化路线，只有更便宜的信任路线；真杠杆是二阶 Taylor + 局部单调 + 凸性引擎**。两层：合并层（`gamma4fgcy_div_sqrtdelta`/`tsk_lemma1`/`REAL_WLOG_SIMPLEX`/`CRIT`/`ztg4_ALT`）**已 100% 移植**（Euler 锚 PA21:11558 已证）；叶子层（ZTGIJCF4/ox3q1h/GLFVCVK4）HOL 主树不证，走独立 `formal_ineqs`（二阶 Taylor + `mono_depth=200` 局部导数剪枝 + 凸性 glue + 自适应搜索，32–139 叶/盒）再用 23,242 条 digest + `deserialization` 公理导入——AGENTS §2 禁用，不可照抄。实测 HOL 成本：全库 5,002.6 CPU·h；ZTGIJCF4 16 条 76.0 h/556 叶（剩余 10 ≈72.5；0_0_0_0 17.8、0_1_0_0 22.1）；ox3q1h 230 条 757.3 h/7,318 叶；GLFVCVK4 127.9 h；中位 404 s/叶。判词：照抄=禁止；只移合并层=零收益；引擎升级⇒≤10² CPU·h 有条件 YES；≤10³ 行/盒 YES、≤10³ 行/10 条 NO（≈10⁴ 行）；现行一阶/角点表直上宽盒=NO。建议立 `g4port-w1` 引擎车道（pilot 0_0_0_0 + 0_1_0_0 + ox3q1h #147；判停 ≤3 CPU·h/≤5k 行每件）；零风险并行 46 条 ox3q1h 线性。勘误：NliBanks17:12-14/Route:57-60 的 Euler 锚“未证”过时；PA25:12031“两处 sorry”注释过时；Route 头注把 γ4 桥归因于锚，真因是窄型盒限定。
>

> - **2026-11-16（05:36，编排者，三十六）**：**`rulep-replay-w2` 收线（族 B 1,400/1,400 PASS）+ 全盒内核波发车**。w2：预扫 1,400/1,400、内核 1,400/1,400、0 FAIL；`_check` = `[propext, Quot.sound]`、`_pos` = 标准三；`sorryAx/error/warning` 0；总 **15.78 CPU·h**（预扫 4.81 + 内核 10.97），内核 P50/P95 28/30 s、max RSS **9.620 GiB**；pool 374 MB（1,400 olean 258 KB/叶），1,400 olean 备份 `rulep-replay-w1/pool_olean/`（341 MB）；MANIFEST 0 不符 + 3 叶端到端探针。勘误：w1 `make_report.py` 字节/GiB 单位 bug 已由 w2 修（测量数据未动）。同刻发车 `rulep-fullbox-kernel-w1`：5,212 叶（5,012 旧 + 200 族 A）+ 1,400 B = 6,612 叶池，15 叶/块 + checkpoint + axiom probe，单 lean 39–45 h，72 h 止损。命名空间注意：叶定理在模块根命名空间，`tskaJXY_xllipls_p_leaf<idx>_check/_pos`；`kParams*/kBox*` 在 `Kepler.Interval.Cases`。
>
> - **2026-11-16（02:20，编排者，三十五）**：**`famsplit-w1` 收线——族 A 100 父叶 → 200 子盒，Rule P 200/200 PASS**。每父叶沿最宽实数宽度维做精确 dyadic 二分（中点约分奇数 mantissa）；`SPLIT_CHECK.tsv` 100/100（非空/并集=父/交集=中点切片/端点 dyadic）。lb min **+3.526061933e−3**（最薄 `1587:0`）、P50 +5.060e−3、max +9.460e−3；父盒原 lb −3.525e−4…−2.372e−6，100/100 翻正（最小增益 +3.617e−3）；0 Rule C fallback。0.728 CPU·h / 2 worker / 22 min，峰值 26.3 MiB；零 lean、主仓干净。`famsplit_worklist_pass.idx` 200 行、`modules/` 200 个未编译 Rule P 模块。⇒ 全盒内核波 = **5,012 + 200 = 5,212 叶**，单 lean 25.5–31 s/叶 ≈ **39–45 h**。w2 同刻 993/1,400（ETA ~05:35）。
>
> - **2026-11-16（01:46，编排者，三十四）**：**`rulep-fullbox-prescan-w1` 收线——全盒非族 B 5,112 叶：5,012 PASS / 100 FAIL，FAIL 恰好=族 A**。构成 5,112 = 5,010 旧叶 + 100 族 A + 2 pilot（0/657）；PASS **5,012（98.04%）**，FAIL **100（1.96%，全部族 A `oracle-reject`）**，非族 A 零 FAIL、0 infra/timeout。PASS lb min **+3.858434e−6**（叶 2078）、P50 +3.620e−3、max +1.908e−2；516 叶 <1e−3、3 叶 <1e−5。族 A lb min −3.525e−4、P50 −6.26e−5，与旧 C-rule 最大差 5.0e−14 ⇒ Rule P 不收紧族 A，需按 CALIB2 切叶（100→200 子叶）。成本 18.88 CPU·h / 4 worker / lane 5.47 h（harness 70 min 上限杀 4 次，checkpoint 零丢失）；零 lean、主仓干净。`kernel_worklist_pass.idx` **5,012 叶**，27–31 s/叶 ≈ **37.6–43.2 h 单 lean**；w2 同刻 919/1,400（ETA ~05:35）。预扫 verdict ≠ 内核验收。
>
> - **2026-11-15（21:06，编排者，三十三）**：**`g4feas-w1` 收线——ox3q1h 46 条线性可全关；γ4 必须走 (盒,签名) 联合角点表；Taylor 对 ox3q1h 不可行**。230 = 46 LINEAR + 184 GAMMA4；48 盒；完整签名 22 dihY 系数 / 44 (γ4,dih) 对 / 71 (盒,对) / 125 全签名 / 144 (盒,全签名)（旧 19/67 是部分签名，ERRATA）。LINEAR 46/46 精确有理、min 1.4156e−7；GAMMA4 184/184 正、min 3.0205e−4、中位 1.975e−3（ESTIMATE）。**不能拆 `γ4≥G`+`dihY≥D`**：`γ4≥0` 在 18/48 盒假（`γ4(2.52,2⁵)=−0.0055589`）、`dihY≥arccos(1/3)` 在 25/48 盒假；完美每盒 γ4 界仍有 9.0e−4…0.2005 亏空。联合角点表：48 盒 / 3,456 求值 / 去重 1,056 点；166/184 角点 + 18 条 y4 内部（高估 ≤6.02e−4，需一维补丁）。γ4 Taylor：ZTGIJCF4 4 箱 k=2 可行（+0.050292/+0.074140）但 131,072 叶/983 CPU·h，比角点表贵 2–3 个数量级，不换；ox3q1h 需 16⁶ 子盒/条 ≈8.6e5 CPU·h，不可行。窄盒 r≤0.03 一片 Taylor 可关；宽盒朴素区间爆（deltaX [−619,1422]），须 atom 级 Taylor model。
>
> - **2026-11-15（19:49，编排者，三十二）**：**`ztgmain-w1` Phase 0——dihY 半边找到便宜可证路线，γ4 半边是阻塞**。新发现：`dihY ≥ π/4 ⟺ Δ4 ≤ √(4x1Δ)`，对有理 `s` 化为纯多项式 `s²Δ4² ≤ 4x1Δ`；`F'=4x1lo·Δ−s²Δ4²` 逐变量凹 ⇒ 64 角 + 6 条凹性步。`s=11/5`：`D_lb=1.143674897`（min F' +619.99）；`s=6/5`：`D_lb=0.849988714`（+684.85）。4 条解耦设计点 `G=0.0403/0.0703`，γ4 余量 +2.52e−2/+1.60e−2，侧条件 +8.39e−3/+5.30e−3；**但 γ4 界未证 ⇒ 4 条未关**。γ4 路线判词：逐分量包络 −0.22…−0.77（死）、单调/折面数值为假（`g4w_gamma4_fold_min_y1` 前提不成立，ERRATA）、唯一活路逐片凹性（9/10；`0_1_0_0` 例外）+ 216 角点表 ⇒ 4 条约 10 万行生成码、5–7 天单车间；TM 对照 ~1,100 CPU·h/条。6 条 joint 同阻塞（`main` 凹性余量仅 0.0146）。ERRATA：`1_0_0_0`/`0_0_1_0`/`0_0_0_1` 的 min γ4 实为 0.0139727（非 0.02257），解耦界 −0.01085。Phase 1 等 w2 收线后先编 Kit A（dihY，~600 行，5–15 min/5–7 GB）。
>
> - **2026-11-15（18:47，编排者，三十一）**：**`nli-recost-w1` 收线——34 条 FARM 新成本重排，FARM 本地量产判死**。实测：`bb_arb` 叶树 **~10⁵**（二叉树恒等式 `leaves=(nodes+1)/2`，TSKAJXY 6,512/13,023 交叉验证；不是 10³）；Rule P 单叶生成 6.7–13.4 s、内核 27–50 s（SCALED ±2×）。分层：**≤10 只有 `nliRestIXPOTPA`（0.59 CPU·h，poly/plain 档，区间 0.17–28.9）**；10–50 三条 27.8–33.8；50–200 三条；**>200 20 条**（19 条 case-mapped 典型 1,100–1,170 + `nliOx3q1h` ≈64,553）；26 条合计 **21,156 CPU·h**，30 条外推 ≈25.6k（单核 ≈2.9 年）。3 条 cell3 **BLOCKED**（`log`/`sqrt` 负底规则缺失）、`TskWKGUESBsym` TIMEOUT；4 个 `QITNPEA1` case 已重建；`out/cases` 的 `hminus` 是超集盒 `[1.2,1.3]`，真盒 `[2.4635,2.46352]`。编排者复核 `get_main_nonlinear` **109/109 双射、零 `True` 回落**（AUDIT A-3 关闭）；`tmexact.arctanINegP` 有 `neg`/`ineg` bug（待修）。判读：TSKAJXY 是薄盒特例，其余 FARM 转 MATH/MATH-FARM + 每盒标量界；`nliOx3q1h` 184 条 γ4 仅 19 签名 / 48 盒 / 67 (盒,签名) 组合。
>
> - **2026-11-15（12:11，编排者，三十）**：**Rule P 点求值降本 11–20×（`rulep-opt-w1`，`229f731f`）**：`twoPi4D` 精确 π/2 + `rungOf` 自适应 rung + π/4 近 1 归约（`arctan y = π/4 + arctan((y−1)/(y+1))`）；4 叶内核 **26.66–27.09 s / 10.24–10.32 GB**（基线 297–550 s/21–28 GB），全部 <20 GB 护栏；旧 checker/旧证书/`transOn` 零改动，旧 leaf657 回归标准三；根面 589 同。1,400 回放从 120–210 CPU·h 降到 **≈15 CPU·h**（内核 10.2–10.5 + 生成 4.6），单 lean **≈10.3 h** ⇒ 一个夜间窗口可做。25 叶抽样 25/25 PASS、rung 全 {32}、余量 +3.15e−4…+9.44e−4。
> - **2026-11-15（11:24，编排者，二十九）**：**ZTGIJCF4 十条 rad2 模板路线被证伪（`ztgijcf4-w1`）**：剩余 10 条 `H=rhoX−8deltaX` 角点均负（−51…−188），`H` 单调 ⇒ `rad2>2` 支在箱上为假；已证 6 条恰为正角点那 6 个。落库主支归约资产 `NliBanksZTGIJCF4Route`（436：`ztg_of_main` + 10 `rad2_refuted` + 10 `main_forced`）+ `NliBanksZTGIJCF4Bounds`（131：`γ4≥G ∧ dihY≥D ⇒ bank` + 4 条件归约），36/36 探针标准三；**零 debt 闭环**（SORRIED 53 不变）。下一步：γ4/dihY 下界套件；10/10 主支最小点在 kink 增广角点集（96–216 点/条）。
> - **2026-11-15（10:48，编排者，二十八）**：**Rule P 落库 `058b2c12`（`guardrule-w1`）——`iteHullTM2` 点锚定 opt-in；4 叶内核 PASS；1,400 回放成本更正 120–210 CPU·h**。`CertTM` +701 纯追加（`TMParamsP`/`iteHullTM2P`/`valid_iteHull2P`/`evalPointTM`/`evalTMHullD2P`/`checkPosTMHullP` + smoke）；新声张全标准三；旧 checker/旧证书零改动，旧叶 657 回归标准三；族 B 叶 4471 内核 292.85 s / 28.74 GB PASS（4 叶全过）；根面 589 同。**ERRATA**：Rule P 单叶 5–9 min（非 25.5 s）⇒ 1,400 回放 **120–210 CPU·h**、单 lean 5–9 天、21–29 GB 必须串行；旧 5,012 叶无需重编。全量前先 Python 预扫（2–3 CPU·h）+ 评估 `pi4D`/自适应 rung。
> - **2026-11-15（08:46，编排者，二十七）**：**族 B guard 一致性 YES（精确恒等）+ Rule P（`guardcons-w1`）**：族 B 只触发 **6 个全局 ite 节点**（HOL `atn2` 分支树，索引 0/9/18/27/37/49；签名 223/223/611），1,400 叶 **7,245/7,245** 个 ite-hull 节点 gate 核内可判；数值 `max|t−e|=1.56e−61`、guard 零集 `t=e=π/4`，反例 0。规则原型（复刻，全 1,400 叶）：base 0/1400；E 1386/1400（min −0.00067）；meet_e/PE/P **1400/1400**；**P（点锚定，无条件 sound、无数学引理，只要 point cert）min +0.00306**。超平面切分零收益。成本：1,400 叶 ≈9.9 CPU·h（+5,012 重编 ≈35）= **~45 CPU·h**（**ERRATA：Rule P 实测 5–9 min/叶 ⇒ 1,400 回放 120–210 CPU·h，见二十八**）；**全盒 olean 实测 ~0.2 MB/叶 ⇒ ~1.3–1.5 GB**（原文 130 GB 是混入 LP 叶 16–21 MB 的误估，ERRATA）⇒ **TSKAJXY 本地可行**。待 bounded certtm 解冻（Rule P opt-in）→ `guardrule-w1`（`2026-11-15 09:25` 已批并发车）。
> - **2026-11-15（08:41，编排者，二十六）**：**LP 43,078 定标（`lp-pilot-w1`）——42,889 bound 叶 ≈795 CPU·h；磁盘 0.83 TB 是硬墙；189/189 infeasible 已闭合（ERRATA）**。实测：26 条样本（20 feasible PASS；socert 中位 root/easy/hard = 8.99/7.84/11.31 s）；批量 5/10/20 叶 = 155/317/602 s，摊销 30–32 s/叶，峰值 RSS 19.3 GB（20 叶安全上限），35/35 `bound` 标准三、`dual_check`=[propext]、sorryAx 0。外推：生成 120.6 + 编译/内核 674.2 = **794.8 CPU·h**；1 lean 15–19 天、2 lean×10 叶批 ≈7.8 天、128 核农场理想 6.2 h。**磁盘：olean 0.70–0.95 TB（中心 0.83 TB）**——本机清理后 237 GB 仍不够。**ERRATA**：189/189 infeasible 已落库（`LPLeafInfeas00` 零 sorry + 189 个 `Kepler.LP.T*` Farkas 模块），全量从 43,078 降为 **42,889 bound 叶**。旧成本档（socert 3.5 min/条等）作废。结论：CPU 可行、存储不可行；≥1 TB 外部盘或农场。
> - **2026-11-15（08:02，编排者，二十五）**：**基线 AO——`nliRestQITNPEA4003532128a` 真证（54→53）**：`qitnpea-w1` 交付 `NliQitnpea.lean` +142（纯代数：`y3=y4=y5=√2 ⇒ x3=x4=x5=2`；`δ4=x1(x2+x6−x1)`、`δ=(x2x6)(8−x1)−2(x1−(x2+x6))²`；u/t 凹二次 + 弦线 cut，δ>0.14 余量 0.1759，真 min 0.31759）+ Assembly 1 import + body。实测：K_REACH 2,101,085（+1）/ **SORRIED 53**（closed 恰 `{nliRestQITNPEA4003532128a}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,318（+1）/ UNIVERSE 2,113,086（+1）/ COVERAGE 99.432063%；口径 II 38,979 / 53 / 585 / 49,423；TSV 5,975 + manifest PASS；根面 589 同。**53 = Assembly 52 `nli*` + 1 hLP，Text 0**。在飞：`guardcons-w1`（族 B `iteHullTM2` 分支一致性/切分原型）+ `lp-pilot-w1`（LP 43k 定标）。
> - **2026-11-15（07:37，编排者，二十四）**：**基线 AN——`nliPackIneqDefA` 接线（55→54）**：`nli-triage-w1` 交付 `Assembly.lean` +14/−2（1 import `PackingAuto22PackIneqA` + body 纯接线；`UKBRPFE`/`WAZLDCD`/`BIEFJHU` 三组件全在库真证；陈述逐字未动、零新增公理）。实测：K_REACH 2,101,084（+412）/ **SORRIED 54**（closed 恰 `{nliPackIneqDefA}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,317（+4）/ UNIVERSE 2,113,085（+425）/ COVERAGE 99.432063%；口径 II 38,978 / 54 / 585 / 49,422；TSV 5,975 行 + manifest PASS；根面 589 逐字节同。**54 = Assembly 53 `nli*` + 1 hLP，Text 0**。同批锥外：`nli-precision-w1` `2fd799ff`（`atan1_box` 两叶内核 PASS；全盒复刻 0→5,012/6,512）、`tmparams-w1` `02839181`（`pipeline/interval` 外部 `TMParams` 生成器 +1,533；生成 5.9 s/叶 = 56×；6,512 叶 650→~58–69 CPU·h）。在飞：`qitnpea-w1`（`nliRestQITNPEA4003532128a`）。
> - **2026-11-14（01:40，编排者，二十三）**：**基线 AM——OCBICBY 收线，Text 清零（56→55）**：`hexfour-w1` 交付——HOL **四项和**路线（`LocalAuto19Four` +804：`r755` 的 `f1/f2` 泛化 + 234/126/135 三层链 + `terminal_hex_taum_four_p19`；`LocalAuto22Close` +462/−4：`empty6T1_hex_bridge_four_p22` + `empty_6T1_p22` + `OCBICBY_6T1_p22` + `OCBICBY_p22` 14 元总装配；删除面恰 2 条 `sorry`）。同批 `hE` `252a9777`（`LocalAuto19Euler` +550）。**ER**：`ht4nn` 箱陈述为假（内核反例 `taum 2 2 2 2 (883/256) 2 < 0`；上游 min≈1.07 是脚本 bug，真下界≈−0.55）⇒ `_of_ht4nn`/`_only` vacuous（不删不用）；6T1 改走 `0.712 ≤ Σ4 tau3`。实测：K_REACH 2,100,672（+299）/ **SORRIED 55**（closed 恰 `{OCBICBY_p22}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,313（+2）/ UNIVERSE 2,112,660（+53）/ COVERAGE 99.4326%（+0.0117pp）；口径 II 38,972 / 55 / 585 / 49,403。根面 589 逐字节同；TSV 5,972 行 + manifest PASS。**55 = Assembly 54 `nli*` + 1 hLP；Text 0**；`JEJTVGB_case_breakdown_p16` 标准三。
> - **2026-11-14（20:05，编排者，二十二）**：**基线 AL——LFLACKU 收线（Text 2→1，57→56）**：`lflacku-w1` 交付——新模块 `LocalAuto23Jotswix` +551/−0（LA1+SphereKit+LA22+LA21+LA38；19 private kit + 3 公开孪生 `TAUM_EXTREMAL_p23'` / `TAUM_STD_POS_p23'` / `LFLACKU_p23'`，全标准三）+ `LocalAuto16` +2/−1 改道；LA23 原四条成文件级孤儿。勘误：LA23 `taum_attains_inf_p23` 缺 HOL `JOTSWIX.hl:9` 六箱、y4 槽不连续；车道以私有 HOL 箱形 `taum_attains_inf_box_jx` 替代（SF 补箱候选）。实测：K_REACH 2,100,373（+22）/ **SORRIED 56**（closed 恰 `{LFLACKU_p23}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,311（+1）/ UNIVERSE 2,112,607（+49）/ COVERAGE 99.4209%；口径 II 38,673 / 56 / 585 / 49,350。根面 589 逐字节同；TSV 5,971 行 + manifest PASS。剩余 56 = Assembly 55（54 `nli*` + 1 hLP）+ Text 1（`OCBICBY_p22`）；在飞 `ocbicby6t4-w1`（4T3 GO / 6T1 条件装配 + LP 义务档）。
> - **2026-11-14（17:30，编排者，二十一）**：**基线 AK——perimeter 收线（Text 3→2，58→57）**：`perimb1-w1` 交付——B1-as-stated 判假（机器证据：B1 ⇒ 轨道落 `span{p,vv1}`）→ SF 批内部槽 → W44 移植 HOL `NKEZBFC.hl:2346-2583` 的 run 内 1_2 + W42V5 零槽链 + TameLpPerimeter（父件'/MQMSMAB'）+ Assembly 2 行，`fully_surrounded_perimeter_bound` 出锥。实测：K_REACH 2,100,351（+1,125）/ **SORRIED 57**（closed 恰 `{TameLp.fully_surrounded_perimeter_bound}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,310（+64）/ UNIVERSE 2,112,558（+943）/ COVERAGE 99.4222%；口径 II 38,651 / 57 / 585 / 49,301。根面 589 逐字节同；TSV 5,971 行 + manifest PASS。剩余 57 = Assembly 55 + Text 2（`LFLACKU_p23` / `OCBICBY_p22`）；同批 OCBICBY 收口汇点 D1 `60ee3305`（cone-neutral）。
> - **2026-11-14（11:55，编排者，二十）**：**基线 AJ——VASYYAU 闸族收线（62→58，终极三目标 3/3）**：V1–V25 + K6/K7/K8 ladder 共 33 笔落库——LA1 四 master kit 4/4（陈述逐字节同形）、`NWDGKXH_p32`/`YOBIMPP_p32`/`MIQMCSN_p32` 全真证、`LocalAuto32` sorry 60→0。实测：K_REACH 2,099,226（+1,212）/ **SORRIED 58**（closed 恰 `{SCS_5M2_IMP_SCS_5T1_p29, NWDGKXH_p32, YOBIMPP_p32, MIQMCSN_p32}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,246（+5）/ UNIVERSE 2,111,615（+879）/ COVERAGE 99.4133%；口径 II 37,526 / 58 / 585 / 48,358。根面 589 逐字节同；TSV 5,908 行 + manifest PASS。剩余 58 = Assembly 55 + Text 3（`LFLACKU_p23` / `OCBICBY_p22` / `Lp.fully_surrounded_perimeter_bound`）。
> - **2026-11-13（14:30，编排者，十九）**：**基线 AG——UAGHHBM_p30 真证（67→66）**：uagbody 战役两笔收官（K14 kit `5f7c511a` + 本体 `156fabf8`，LA30 +171/−18，HOL UAGHHBM.hl:2501-4099）。实测：K_REACH 2,097,639（+83）/ **SORRIED 66**（closed 恰 `{UAGHHBM_p30}`、added ∅）/ AXIOM 585（0/0）/ MODULES 5,241（0）/ UNIVERSE 2,110,397（+14）/ COVERAGE 99.3955%；口径 II 35,939 / 66 / 585 / 47,140。根面 589 逐字节同；TSV 5,911 行 + manifest PASS。剩余 66 = Assembly 55 + Text 11。同批锥外资产：tamelp-door `6a584f6d`（条件形 p21'' 收口 + 挂账销账 ERRATA）。中断潮 15 例零丢失（fresh 接管 + WIP 落盘制全链路生效）；中断潮彻查定性 = provider 流中断被静默吞掉 + resume 僵尸锁次生 bug（已呈用户、建议上报）。在飞：jlxfdmj-w2 / urrcellbody-w6 / tmxllipls-w2 / vasw0-w2。
> - **2026-11-13（11:30，编排者，十八）**：**基线 AF——双台阶（69→67）**：`TFITSKC_p27`（K2 门兑现，tfitskc-w1）+ **`nliRest1965189142a := packIneqABIEFJHUa`（BIEFJHU-a TM pilot 闭环）**——Assembly 56 条 nli* 首条实质清偿，300 叶 `by decide +kernel` 证书入锥（零新增公理、信任类别优于 native_decide）。实测：K_REACH 2,097,556（+9,402）/ **SORRIED 67**（closed 恰 2 件、added ∅）/ AXIOM 585（0/0）/ MODULES 5,241（+20）/ UNIVERSE 2,110,383 / COVERAGE 99.3922%；口径 II 35,856 / 67 / 585 / 47,126。根面 589 逐字节同；TSV 5,912 行 + manifest PASS。剩余 67 = Assembly 55 + Text 12。同批锥外资产：jv23（V2∉+PROPERTIES_GENERIC）、emptykit-3 wave1（8 件）、jkqewgv1 全刀（+360，LA19 无环勘误）、V2∈/V3。机器三次内存崩溃后确立新编译纪律（1-lean 直编、护栏、orphan 保险）。
> - **2026-11-12（14:28，编排者，十七）**：**基线 AE——JCYFMRP_p27 真证（70→69）**：dagcut 解锁边的本体兑现（LA27 +824/−179，4 私件 kit + 370 行主链）。实测：K_REACH 2,096,154（+122）/ **SORRIED 69**（closed 恰 `{JCYFMRP_p27}`、added ∅）/ AXIOM 585（0/0）/ UNIVERSE 2,108,976（+137）/ COVERAGE 99.3920%（分母涨微降）；口径 II 35,731 / 69 / 585 / 46,996。根面 589 逐字节同；TSV 5,894 行 + manifest PASS。剩余 69 = Assembly 56 + Text 13。LA27 剩 TFITSKCv1/TFITSKC/JLXFDMJ 三件；`tfitskcv1-w1`（K2）在飞 = V2/V3 活动边界。
> - **2026-11-12（12:45，编排者，十六）**：**基线 AD——双台阶锥内真还债（72→70）**：`real_model_ox3q1h_merge`（`2b634e5b`，PA25 +800/−4：53 叶 case 树 + 私件装配器；HOL `partial_merge` 的 ML 求值在 Lean 物化为显式树）+ K3 EDGE 簇收口（`cc33026a`，LA33 +452/−14：本体 `MM_4I2_IMP_4T2_4T1_p33`，原始对 = `CUXVZOZ_p21`/`CJBDXXN_p21` 实例，dagcut 解环兑现）。实测：K_REACH 2,096,032（+112）/ **SORRIED 70**（清单 diff closed 恰 2 件、added ∅）/ AXIOM 585（0/0）/ UNIVERSE 2,108,839（+48）/ COVERAGE 99.3927%；口径 II 35,609 / 70 / 585 / 46,859。根面 589 逐字节同；TSV 5,895 行 + manifest PASS。剩余 70 = Assembly 56 + Text 14。中间档：`04ab3cac` DAG 切面四刀（cone-neutral，解锁 JCYFMRP 波/K3 簇/OCBICBY）。在飞：JCYFMRP 波 / urrcell / biefjhu-tm。
> - **2026-11-12（09:15，编排者，十五）**：**wave 18 收工；16 条 Text sorry 闭包矩阵实测（1 GO / 3 PARTIAL / 12 BLOCKED）**。
>   零 intra-list 阻塞，但新增两类硬阻塞：**DAG 反向边**（JCYFMRP/LFLACKU/SCS_6I1/OCBICBY 所在模块
>   不能 import 其上游）与 **VASYYAU 闸**（K6/K7/K8 三条 4M6/4M7/4M8 梯子全继承 LA1 三 master）。
>   唯一 strict GO = `real_model_ox3q1h_merge`（用户保留）。报告归档
>   `archive/scouts/text-closure-matrix-2026-11-12.md`；交接 `handoff-2026-11-12.md`。
>   本轮落库：`general_482`（AA，74→73）、`la22emptykit`（AB，资产）、`VPWSHTO_p15`（AC，73→72）。
> - **2026-11-12（08:44，编排者，十四）**：**`VPWSHTO_p15` 真证落库（`e5a06c77`）——锥内真还债；基线 AC**。
>   实测：cone `K_REACH 2,095,920`（+16 自足证明体入锥）/ **SORRIED 72**（73→72；清单 diff：
>   closed 恰 `{Kepler.Text.VPWSHTO_p15}`、added ∅）/ `K_AXIOM 585`（0/0）/ MODULES 5,221 /
>   UNIVERSE 2,108,791（+16）/ COVERAGE 99.3897%；口径 II 35,497 / 72 / 585 / 46,811。
>   根面 589 **逐字节 IDENTICAL**；TSV 5,897 行 + manifest PASS。剩余 72 = Assembly 56 + Text 16。
>   另 `la22emptykit` 基线 AB 为 **cone-neutral**（SORRIED 73 0/0、K_UNIVERSE +28 私有 helper；
>   文件级 −7 = OCBICBY 资产）。wave 18：`jcyfmrp-w1` / `yobimpp-w1` 在飞 + 1 空位。
> - **2026-11-12（08:11，编排者，十三）**：**`general_482` 真证收口（`0a1ff76d`）——下游集群闸门打开；基线 AA**。
>   实测：cone `K_REACH 2,095,904`（+343，证明体 + w3 kit 入锥）/ **SORRIED 73**（74→73；清单 diff：
>   closed 恰 `{Kepler.Text.general_482_deformation_p21}`、added ∅）/ `K_AXIOM 585`（名单 0/0）/
>   MODULES 5,221（+2）/ UNIVERSE 2,108,747（+70）/ COVERAGE 99.3910%；
>   口径 II 35,481 / 73 / 585 / 46,767。根面 589 **逐字节 IDENTICAL**；TSV 5,898 行 + manifest PASS。
>   派生 `CUXVZOZ_p21`/`CJBDXXN_p21` 同转标准三 ⇒ `JCYFMRP` / `TFITSKCv1` / `TFITSKC` / LA33 三件 / `SCS_6M1`
>   全部解锁。wave 17：`la22emptykit-w1` DELIVERED 7 件（验收中）+ `jcyfmrp-w1`/`vpwshto-w1` 在飞。
> - **2026-11-12（06:50，编排者，十二）**：**`RRCWNSJ_p26` 真证落库（`75ed6d07`）——J 收工后第一条
>   真还债的锥内 sorry；基线 Z**。实测：cone `K_REACH 2,095,561`（+77，证明体 kit 入锥）/
>   **SORRIED 74**（75→74；清单 diff：closed 恰 `{Kepler.Text.RRCWNSJ_p26}`、added ∅）/
>   `K_AXIOM 585`（0/0）/ MODULES 5,219 / UNIVERSE 2,108,677 / COVERAGE 99.3796%；
>   口径 II 35,138 / 74 / 585 / 46,697。根面 589 **逐字节 IDENTICAL**；TSV 5,897 行 + manifest PASS。
>   另 `g482-482-w3` 增量落库（`3d8db02b`，19 条 `g482w3_*` 求和 kit +271 纯新增，全标准三）。
>   wave 12 在飞：`g482-482-w4`（general_482 续写 Body2 511 行 + T2–T8）/ `la7gen`（LA7 复制 W12A 真证）。
> - **2026-11-12（05:59，编排者，十一）**：**四笔落库 + 基线 Y**——`la22mono`（`3ebeecdd`，LA22 两件 +
>   23 条 private taum kit + import Gamma4Deriv2）、`la22aux`（`055dfcea`，xrr 两界 + LOCAL_FAN_AZIM_POS +
>   dih_y_mono）、`SF-108`（`4db35f92`，a/b/azim 7 处 ∃-ε 括号，陈述保真）、`cuxvzozG`（`e56181cb`，
>   Section G 六件）。四笔均不动锥内 sorry：SORRIED 仍 **75**（清单 0/0）、`K_AXIOM 585`（0/0）、
>   K_REACH 2,095,484（0）、K_UNIVERSE 2,108,564（+175 私有 kit，不可达）、COVERAGE 99.3797%。
>   根面 589 逐字节 IDENTICAL；TSV 5,898 行 + manifest PASS。**`general_482` 根路径 7 件 + 2 桥全绿**
>   ⇒ `g482-482-w2` 发车；`la27wire` 判 BLOCKED（`JCYFMRP_p27` 唯一缺口 = general_482；
>   `TFITSKC_p27` 缺 `TFITSKCv1_p27` + LA7 `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`）。
>   池事故与闸例外已入 `handoff §6` pit 16。
> - **2026-11-12（03:00，编排者，十）**：**三笔落库（g482kit `38d64102` / SF-107 `405df55d` /
>   g482 #1–#3 `66e70eb4`）+ 基线 X**——三笔均不动锥内 sorry：SORRIED 仍 **75**（清单 diff 0/0）、
>   `K_AXIOM 585`（名单 0/0）、K_REACH 2,095,484（0）、K_UNIVERSE 2,108,389（+32 = LA21 新增私有
>   helper，不可达）、COVERAGE 99.3879%（分母涨）。根面 589 与基线 W **逐字节 IDENTICAL**；
>   TSV 换装 5,898 行、manifest `--check` PASS。**SF-107**：`TUAPYYU_concl` 补
>   `main_nonlinear_terminal_v11` 前提（HOL `VASYYAU.hl:524-525` 陈述定义本身是条件式），
>   LA1/LA25/LocalConcl/VasTuaKit 链式岛编 0 err。**g482-w1**：#1–#3 全绿（HOL
>   CUXVZOZ.hl:839/:974/:1004），LA21 sorry 17→14。wave 4 在飞：g482no4（#4 本体）/
>   vas-nhx（NEHXMWH_p23）/ cuxvzozF（Section F 四件）；**g482-482 判 BLOCKED**——general_482
>   本体根路径实测 7 件 tainted + 2 桥（LA22:2298 / LA21:2248·2348·2192·2149·2170·2380 /
>   LA18:436 + `NOT_COL_EQ_UPS_X_POS` 无孪生），triage「七条前置」对本体不成立（续1001 ERRATA）。
> - **2026-11-12（02:25，编排者，九）**：**两笔落库 + 基线 W**——`mntdedup`（`1de85f96`）去重
>   `mnt11_anchor`（锥内 SORRIED **76→75**，清单 diff：closed 恰 `_private…mnt11_anchor`、added ∅；
>   **去重非还债**，银行债务 `nliMainNonlinearTerminalV11` 未动）+ `vas-w1`（`fb89790e`）
>   `VasTuaKit` 149 行三件真证（零删除资产；`TUAPYYU_concl` 目标判 BLOCKED）。
>   实测：cone `K_REACH 2,095,484`（−1）/ SORRIED **75** / `K_AXIOM 585`（名单 0/0）/
>   MODULES 5,219 / UNIVERSE 2,108,357（−1）/ COVERAGE 99.3894%；口径 II 35,061 / 75 / 585 / 46,377。
>   根面 589 与改前**逐字节 IDENTICAL**；TSV 换装 5,898 行、manifest `--check` PASS（pins OK）。
>   **SF-107 立案 + SF-102 ERRATA**：HOL `VASYYAU.hl:524` 的 `TUAPYYU_concl` 陈述本身带
>   `main_nonlinear_terminal_v11 ==>` ⇒ SF-102 的「排除项」误判（只读证明脚本漏看陈述定义）。
>   wave 3 在飞：g482-w1（#1）/ sf107-w1（执行 SF-107）/ g482kit-w1（simplex kit 两件）。
> - **2026-11-12（01:40，编排者，八）**：**J4-w1 落库（@`9ac1bc89`）——Text 章级债 21→20，锥总 77→76**。
>   实测：cone `K_REACH 2,095,485` / **SORRIED 76**（清单 diff：closed 恰 `{Kepler.Text.pkLeafRankCriticalEdge}`、
>   added ∅）/ `K_AXIOM 585`（名单 diff 0/0）/ MODULES 5,219 / UNIVERSE 2,108,358 / COVERAGE 99.3883%；
>   口径 II 35,062 / 76 / 585 / 46,378。根面 589 与基线 U **逐字节 IDENTICAL**；TSV 换装 5,899 行、
>   manifest `--check` PASS。**两车道 BLOCKED 判词**：aq13-w1（根 = `general_482_deformation_p21`）、
>   tame-corr-w1（根 = VASYYAU 家族 HOLD(b) ~1,815 HOL 行）；**general_482 前置 4/7 已真证**
>   （编排者探针：`deform_simplex_decrease_edge23_p21`/`deformation_BBs_p21`/`deformation_BBs_ALT_p21`/
>   `tau3_azim_p21` 全标准三；剩 3 kit 件仍 `sorryAx`）⇒ wave 2 三车道发车（g482 / vas / mntdedup）。
> - **2026-11-11（21:38，编排者，七）**：**基线 U 定格（@`64663be3`，J5-9 会师）——hTC Assembly 三件全闭；
>   e2e 剩余债 = 55 `nli*` + 1 hLP + 21 Text 章级**。实测：cone `K_REACH 2,095,443`（较 T +6,474）/
>   **SORRIED 77**（78→77；清单 diff：closed 恰 `{Kepler.Assembly.jcajydu}`、added ∅）/
>   `K_AXIOM 585`（名单 diff 0/0）/ MODULES 5,219（+472）/ UNIVERSE 2,108,348（+7,164）/
>   COVERAGE 99.3879%；口径 II 35,020 / 77 / 585 / 46,368；TSV 已换装（5,900 行）、
>   manifest `--check` PASS。根面 `#print axioms the_kepler_conjecture_e2e` = **589** = 585 native +
>   标准三 + `sorryAx`（fresh compile）。**两条判词**：① 路线图第 0 步「hTC 全闭 ⇒ e2e 只剩 hNL+hLP」
>   **只对 Assembly 侧成立**——`textCapstone` 消费的 Text 章级债 21 条仍在锥（基线 T 就在，非回归），
>   故 §5 行与 §7 行的 Text 层债务应继续按 `SORRY` 读；② **仪器勘误**：Lean 4.32 `#print axioms`
>   对导入声明读 olean 内**预计算公理表**（`CollectAxioms.lean:100-148`），池内旧 `Final.olean`
>   （2026-11-06）会报两条已删 `top_replay` **幻影公理**；已重编回灌，探针纪律见 `e2e-reachability-map.md` 基线 U。
> - **2026-11-09（编排者，六）**：§7 考古——**HOL 原版怎么证 tsk_bank 三条难件**（编排者实读，
>   详证见 pq 续408）：双层机器。前层 = `merge_ineq.hl prove_ineq` 按 tags 拼 tactic
>   （h0 切分 → `BRANCH_TAC` 分段引理 → `X_OF_Y_TAC` y→x 转换 / `SERIES3Q1H_5D_TAC` 6→5 维）
>   归约到 `prepared_nonlinear ==> ineq`；后层 = `mk_all_ineq.hl` 逐 prep 件真证 `|- prepared_nonlinear`
>   （`break_case_exec.prove_prep`：prep.hl 的 x-空间展开形 + `break_case_log.hl` 的 Iarg
>   切面树 + `SERIAL_TAC` 反序列化叶子证明——叶子证明由官方构建农场离线跑区间/TM 验证器
>   生成缓存，严格构建在内核内重放，`new_axiom`/`mk_thm` 已机械禁用）。**三条各自的证法**：
>   XLLIPLS = 1 次切面（x1@0.9501）+1 叶；WKGUESB 非对称版因「slow calculation」**被废弃**，
>   换对称版（析取缩域）——与我们候选方向 2（对称归约）同构；IYOUOBF sharp v2 = Xconvert
>   x-空间路线（Eps 1e-12/Sharp tags；无专用 break 树，走公共 prep 机制）。
>   **关键差异**：HOL 从不做「逐格 D_s 包络」，成本控制 = 对称缩域 + x 转换 + 按件手调切面
>   + 叶级 B&B 序列化重放 —— 即我们候选方向 1（branch-and-bound）+ 2（对称）+ 3（x 空间）。
> - **2026-11-09（编排者，五）**：**信任基座定格（基线 T @`52275a1c`）**——goodList 波四落地：
>   最后 2 条 `{hex,pent}_top_replay` 换 kernel `decide`+符号链，`K_AXIOM` **587→585**（根面 591→589，
>   Δ=2 精确命中）；manifest 再生 PASS，形状定格 **2 种**（shard-range 580 + tri-single-seed 5）。
>   **本文件正文中以下现时数字已被基线 T 取代**：§0 表 §6 行「585+2 native_decide」→「585 native_decide」、
>   §0 表 §9 行「根面 591 未清」→「根面 589 未清」、§10/§11/§12 处的「587 axiom」→ 585
>   （§6 的收尾**已完成**，不再是「在飞」）；SORRIED 78 与各项 sorry 结构不变。
>   本条目与「口径与数字出处」指针为权威，其余 587/591 字样按本条目折算。
> - **2026-11-09（编排者，四）**：§11 #3 拆单定案（jcajydu-scout）——jcajydu 本体是 99 行薄壳，
>   全部数学在前提 `restricted_hypermaps_are_planegraphs_thm`（reduction5.hl:150，
>   传递闭包 ≈20k HOL 行；"全树 0 移植"陈旧：基座/RXOKSKC/DANGEYJ/壳装配件已落，
>   reduction1-4 主体与 `nfgtrans'` 定义层仍零命中）。HOL capstone（the_main_statement.hl:179）
>   拿**真证定理**喂前提 ⇒ jcajydu 可真闭，但直接填 = 吞 17.7k 行链（NO-GO）。
>   路径：C1 壳波（条件形、200–300 行、无悔）→ C2=J0 → J1–J5 战役（20k/60–80 批/数周，立项待用户）。
> - **2026-11-09（编排者，三）**：§11 #9 勘误——`KcblrqcIneqDef` 定义侧**不是**零证书纯数学：
>   HOL `TRIANGULAR_FACE_AZIM_DART_BOUNDS`（tame_general.hl:739）以机器 ineq
>   `5735387903`/`5490182221` 为**显式前件**（`mk_imp`），而 Lean 定义（TameLp:516）
>   无此前件 ⇒ Lean 陈述强于 HOL 形，定义侧被注册表侧挡死
>   （`kcblrqc-defside` BLOCKED，编排者复核通过，见 pq 续402）。
> - **2026-11-09（编排者，二）**：§11 #4 重定义——`fully_surrounded_perimeter_bound` 的真路线**不是**移植三桥
>   （三引理已全覆盖：`Hypermap.face_representation`:2794 / `perimSumFaceArc` TameLp:903 / `yk10_convexLocalFan`:10642；
>   CIZMRRH 已证 LA3:2734；KCHMAMG 2-槽形已落 LA35:24547），而是树内已有的
>   `yk11_perimeterBound_of_core`（TameLp:10960）归约到**全称版 hcore** = WSEWPCH 本体
>   （polar_fan.hl:2213，1,150 HOL 行）——正主 = wsewpch 程序（W6a 任务单已立未跑，W6c 装配一行）。
>   §5 剩余根的拆分因此改为：`jcajydu`（侦察中）+ hcore（wsewpch-w6a/w6c）。
> - **2026-11-09（编排者）**：§7 差异 1 与 §11 #10/#12 的「`lp-registry` 在飞未提交、
>   `idsLpIneqs := []`（恒真）」表述**已被取代**：`60d0f544` DEF-FIX 落库，
>   `idsLpIneqs := lpIneqsIds`（127 条）+ `CertifiedIneqHolds := lpIneqProp`
>   —— `LpIneqs` 从恒真变**真债**（127 条真命题、未证），锥/根面不变
>   （SORRIED 78 / 根面 591）。§7 差异 2 的回落链描述仍准确（五兄弟分量仍 `True`）。
>   §6 收尾在飞：`goodlist-w4`（2 条 `{hex,pent}_top_replay` ⇒ 587→585）。
>
> 生成日期：2026-11-06。车道 `hf-proof-map`。**只读、零编译、主仓零改动。**
>
> ## 行号口径（先读这段）
> 本文件生成时，主仓 HEAD = `26b4f702`（2026-11-06 19:36），但工作树里有**在飞车道
> `lp-registry` 的未提交改动**：`M lean/Kepler/Assembly.lean`（+61/−30）、
> `?? lean/Kepler/Assembly/LpIneqProps.lean`（1714 行）。
> **本文所有 `Assembly.lean` 行号按工作树（含该改动）给**；纯 HEAD 版本里 `Assembly.lean`
> 尾部整体上移约 31 行、头部上移 6 行。引用前请先 `git diff --stat lean/Kepler/Assembly.lean`。
> 其余文件（`Text/`、`Graphs/`、`LP/`、`docs/`）行号 = HEAD。
> 声明**名**是稳定锚点：行号对不上时按名字 grep。
>
> ## 口径与数字出处（本文不自己重算任何指标）
> - 根面/债务/公理数：`docs/priority-queue.md` 文件头（**基线 AI @`f5f96b8b`，2026-11-13**）
>   —— cone SORRIED **62**（= 54 `nli*` + 1 hLP + 7 Text 章级）/ `K_AXIOM` **585** /
>   根面 589 = 585 native + 标准三 + `sorryAx`。基线 AH（`59208114`）为 SORRIED 65 / 根面 589；
>   基线 AG（`156fabf8`）为 SORRIED 66 / 根面 589；
>   基线 Y（`e56181cb`）/ X / W 均为 SORRIED 75 / 根面 589；
>   基线 V（`9ac1bc89`）为 SORRIED 76 / 根面 589；
>   基线 U（`64663be3`）为 SORRIED 77 / 根面 589；基线 T（`52275a1c`）为 SORRIED 78 / 根面 589。
> - 62 的构成（55 Assembly + 7 Text）、585 的构成（580 shard-range + 5 tri-single-seed）：
>   `docs/e2e-reachability-map.md` 基线 AI + `handoff-2026-11-06.md` §0。
> - 信任基座逐类对照（含 `by eval` ↔ `native_decide`）、原版怎么处理 624：`docs/trust-base.md` §2 + `handoff §0.1`。
> - 图数 19,715（Tri 9 / Quad 1253 / Pent 16080 / Hex 2373）：`Kepler/Assembly.lean:7295-7299` docstring。
> - LP 记录 43,078（root 19,237 + easy 4,403 + hard 19,438、infeasible 189）：`Kepler/Text/LP/LPCert.lean:28-35` 文件头（该文件自己的盘点口径）。
> - HOL 源码：`reference/flyspeck/`（commit 1ce0353，见 `Assembly.lean:7`）；AFP：`reference/afp-flyspeck-tame/`。
>
> **完成度词汇**严格用七个：`PROVED` / `AXIOM` / `SORRY` / `MISSING` / `DIFFERS` / `NA` / `UNRESOLVED`。
> 一节拆成两半时写复合标签（例如 `PROVED / MISSING`），不做四舍五入。

---

## 0. 一句话总览表

| § | 这一步在证什么 | 完成度 | 我们这边的承重声明（file:line） |
|---|---|---|---|
| 1 | δ ≤ π/√18；FCC/HCP 取等 | **PROVED / MISSING** | `Kepler.the_kepler_conjecture_e2e`（`Final.lean:22`）；`kcImpTheKc`（`Assembly.lean:7021`）；取等无对象 |
| 2 | Voronoi 把密度变体积；`vol Ω ≥ √32` **不成立** | **PROVED / NA** | `fccCompatible`（`Text/PackingAuto2.lean:298`）；`FCC_COMPATABILITY_FUNC`（`Text/PackingAuto19.lean:590`） |
| 3 | 校正量 `A(v)`：`vol Ω + A ≥ √32`，`Σ A = O(R²)` | **PROVED** | `FCC_COMPATABILITY_FUNC`（PA19:590）+ `NEGLIGIBLE_FUNC`（PA19:754）+ `jgxzygw_p`（`Text/PackingJGXZYGW.lean:610`） |
| 4 | decomposition star `D`；`σ(D)`；`pt`；`σ ≤ 8pt` | **DIFFERS** | `FAN 0 V (ESTD V)`（`Text/Fan.lean:56`）；`sum_tauVEF_upper_bound`（`Text/TameLp.lean:1467`）——常数是 `4π−20sol0`，无 `pt` |
| 5 | contravening ⇒ 平面图 `G(D)` ⇒ tame | **SORRY** | `contraveningFan`（`Assembly.lean:2320`）、`mqmsmab`（`:2469`）、`tameCorrespondenceIso`（`:2521`）真证；`jcajydu`（`:2509`）与 `fully_surrounded_perimeter_bound`（`Text/TameLp.lean:925`）sorry |
| 6 | 枚举有限清单，且**无遗漏** | **AXIOM** | `tame_classification`（`Graphs/TameClassification.lean:23`）= `completeness`（`Graphs/RelativeCompleteness.lean:170`，真证）+ `same_0..3`（585+2 native_decide） |
| 7 | 每图：变量+约束 ⇒ 非线性层 + LP 层 ⇒ 排除 | **SORRY** | `TheNonlinearInequalities`（`Assembly.lean:317`，六分量 5 条 sorry）；`lpArchiveCertificatesDebt`（`:7073`） |
| 8 | 只剩 `G_fcc`/`G_hcp`/`G_pent`；`8pt + 6·0` | **NA / MISSING** | 架构不做三分支：`tameArchiveLists`（`Assembly/GoodListDefs.lean:82`）19715 张全走 LP；`pt`/`quad cluster` 分解无对象 |
| 9 | 局部 ⇒ 全局 ⇒ 密度上界；取等 ⇒ 完成 | **PROVED / SORRY+AXIOM（上游）** | `assembly`（`Assembly.lean:7319`）+ `the_kepler_conjecture_from_interfaces`（`:7327`）真装配；根面 591 未清 |

---

## 1. §1 要证明什么：密度上界 δ ≤ π/√18，FCC/HCP 取等

- **标准证明这一步在做什么**：把「单位球堆积的中心密度」写成 `#(V ∩ B_r) ≤ πr³/√18 + c·r²`，
  常数 π/√18 就是 fcc/hcp 的渐近密度；顺带指出 fcc/hcp 达到等号，所以常数不可改进。
- **HOL 对应物**：
  - `the_kepler_conjecture_def`（`reference/flyspeck/text_formalization/general/the_main_statement.hl:19-24`）
  - `kepler_conjecture`（`.../packing/pack_defs.hl:24`，体积/密度形）
  - `kc_imp_the_kc`（`the_main_statement.hl:82-107`）+ `FLYSPECK_DEVOLUTION` / `CPNKNXN`（`packing/flyspeck_devol.hl:135` 起）
- **我们的对应物**：
  - 陈述：`TheKeplerConjecture`（`lean/Kepler/Assembly.lean:2020-2025`）；
    镜像 `Kepler.the_kepler_conjecture_e2e`（`lean/Kepler/Final.lean:22-27`）；
    Phase-1 陈述占位 `Kepler.Statement.the_kepler_conjecture`（`lean/Kepler/Statement.lean:111`，body 仍 `sorry`，不在锥内）。
  - 体积形：`Kepler.Text.keplerConjecture`（`lean/Kepler/Text/PackingAuto2.lean:301-306`）。
  - 折算链：`kcImpTheKc`（`Assembly.lean:7021`）、`cpnknxn`（`:6810`）、`flyspeckDevolution`（`:6875`）。
- **完成度**：`PROVED / MISSING`
  - 密度**上界**这一步（陈述 + 体积↔计数折算 + saturated 扩张）全真证，`kcImpTheKc` 无 sorry。
  - **FCC/HCP 取等**：`MISSING`——见「差异」。
- **证据**：
  - `grep -n "^theorem kcImpTheKc" lean/Kepler/Assembly.lean` → `7021`，proof body 无 `sorry`。
  - `grep -rn "FCC\|HCP\|fcc\|hcp" lean/Kepler/ docs/` → 只命中定理名 `DAKEFCC`（`tame/tame_list.hl:9360` 的别名）与哈希串；无 fcc/hcp 图/取等陈述。
- **差异 / 风险**：
  - 标准证明的「FCC/HCP 取等」是**关于最优性的陈述**（δ = π/√18 可达）。**我们的根定理与 HOL `the_kepler_conjecture` 都只陈述上界**，
    没有「存在达到等号的堆积」这一条。`MISSING` 不是 bug，是两份形式化共同的范围选择；但读文档的人容易以为「取等」也在树里。
  - `Statement.lean:111` 的 Phase-1 `sorry` 仍在，但 `Final.lean` 走的是 Assembly 侧独立重述，不消费它（`Assembly.lean:2015-2019` 注记）。

---

## 2. §2 Voronoi 胞腔把密度变成局部体积问题；`vol Ω(v) ≥ √32` 单胞不等式**不成立**

- **标准证明这一步在做什么**：用 Voronoi 胞腔把「球覆盖体积」摊到每个中心一个胞腔
  `Ω(v) = voronoi_open V v`，于是密度问题变成 `vol Ω(v)` 的下界问题；
  朴素猜测 `vol Ω(v) ≥ √32`（正四面体胞腔体积）在一般堆积里**是假的**。
- **HOL 对应物**：
  - `voronoi_open` / `voronoi_closed` / `voronoi_set`（`.../general/sphere.hl:304/307/310`；重复于 `packing/pack1.hl:153`）
  - 失败的那条不等式本身在 HOL **没有单独命名**；它只以「被校正后的形态替代」出现：
    `fcc_compatible f S = (!v. v IN S ==> sqrt(&32) <= measure(voronoi_open S v) + f v)`
    （`packing/pack_defs.hl:22`，重复 `pack1.hl:332`）
  - 体积侧支撑：`pack1.hl:476` `ineq_lm5_3_step3`（`√32·#(S∩B) ≤ Σ(A+vol Ω)`）
- **我们的对应物**：
  - `voronoiOpen` / `voronoiClosed` / `voronoiSet` / `voronoiList` / `voronoiNondg`
    （`lean/Kepler/Text/PackingAuto2.lean:192/196/200/203/206`；`PackingAuto5.lean:60` 另有公开副本）
  - `fccCompatible`（`lean/Kepler/Text/PackingAuto2.lean:298-299`）：
    `∀ v ∈ S, Real.sqrt 32 ≤ volume.real (voronoiOpen S v) + f v`
  - 消费：`FCC_COMPATABILITY_FUNC`（`lean/Kepler/Text/PackingAuto19.lean:590-616`，真证）
- **完成度**：`PROVED / NA`
  - 校正形式（`vol + A ≥ √32`）`PROVED`；
  - 「朴素不等式不成立」这一**否定命题**在我们的架构里被 `NA`（消掉）：不需要证伪它，直接把校正项写进 `fccCompatible`。
- **证据**：
  - `grep -rn "sqrt 32" lean/Kepler/` → `PackingAuto2.lean:298`、`PackingAuto19.lean:585/601`、`PackingJGXZYGW.lean:613`。
  - HOL 侧 `grep -rn "SQRT_OF_32_lemma\|sqrt(&32)" reference/flyspeck/text_formalization/packing/` → `UPFZBZM.hl:97` 起（`SQRT_OF_32_lemma`）、`pack_defs.hl:22`。
- **差异 / 风险**：HOL 把 `voronoi_open` 同时定义在 `sphere.hl` 与 `pack1.hl`（两份），
  我们的 `voronoiOpen` 在 `PackingAuto2` 是 `private`、`PackingAuto5` 有公开副本、`PackingAuto16/19` 又各有 `_p16/_p19` 私有副本
  （`PackingAuto19.lean:572`、`PackingAuto16.lean:871`）。文档里出现「Voronoi」时先确认是哪一份；
  `p19_fcc_congr`（`PackingAuto19.lean:580-583`）就是靠「body 相同」做 `exact` 转移的桥。

---

## 3. §3 校正量 `A(v)`：局部 `vol Ω + A ≥ √32`，全局 `Σ A = O(R²)`

- **标准证明这一步在做什么**：构造显式校正函数
  `A(v) = −vol Ω(v) + 8·mm1 − 8·mm2·Σ_{w 邻近 v} lmfun(hl[v,w])`，
  证明它把每个胞腔补到 √32 以上（局部），同时它在球内的总和只增长 `O(R²)`（全局可忽略）。
  两个性质合起来 ⇒ 密度上界（Lemma 5.3 / `JGXZYGW`）。
- **HOL 对应物**：
  - `negligible_fun_p` / `negligible_fun_0`（`pack_defs.hl:18/20`）
  - `FCC_COMPATABILITY_FUNC_concl`（`packing/UPFZBZM.hl:58-64`）、`NEGLIGIBLE_FUNC_concl`（`:66-77`）、装配 `UPFZBZM`（`:227`）
  - `JGXZYGW`（`packing/pack1.hl:519`，Lemma 5.3 本体）；`JGXZYGW_KY`（`packing/RDWKARC.hl:76-91`）
  - 常数：`mm1`/`mm2`（`sphere.hl:511/513`）、`h0`（`:203`）、`lmfun`（`:523`）
- **我们的对应物**：
  - `negligibleFunP`（`lean/Kepler/Text/PackingAuto2.lean:290-292`）、`negligibleFun0`（`:294`）
  - `FCC_COMPATABILITY_FUNC`（`lean/Kepler/Text/PackingAuto19.lean:590`）、`NEGLIGIBLE_FUNC`（`:754`）、装配 `UPFZBZM`（`:915`）
  - 密度链叶子：`jgxzygw_p`（`lean/Kepler/Text/PackingJGXZYGW.lean:610`，**标准三公理**）
  - 消费：`JGXZYGW_p19`（`PackingAuto19.lean:934`，private）、`JGXZYGW_KY`（`:947`）、
    `rdwkarcConcl_pc`（`lean/Kepler/Text/PackingConcl.lean:1331`，`:1349-1350` 调 `UPFZBZM` + `JGXZYGW_KY`）
- **完成度**：`PROVED`
- **证据**：
  - `grep -n "^theorem UPFZBZM" lean/Kepler/Text/PackingAuto19.lean` → `915`；proof body 调
    `NEGLIGIBLE_FUNC`（:920）与 `FCC_COMPATABILITY_FUNC`（:921），两头都无 sorry。
  - `PackingJGXZYGW.lean:6-10` docstring：「the twelve `sorry` items discharged … capstone `jgxzygw_p`」。
  - `PackingConcl.lean:1349-1350`：`obtain ⟨G, hG0, hGf⟩ := UPFZBZM …; exact hden (JGXZYGW_KY …)`。
- **差异 / 风险**：无实质差异。唯一要注明的：`negligibleFunP` 的 `setSum` 对无限集走 `dif_neg` 分支取 0
  （`PackingAuto2.lean:124` 附近的有限支撑折算），与 HOL `sum` 对无限集的约定一致；
  消费点都显式携带 `Finite` 证据（如 `JGXZYGW_p19` 的 `fun r hr hfin => …`）。

---

## 4. §4 `decomposition star` `D`；得分 `σ(D)`；`pt`；核心命题 `σ(D) ≤ 8pt`

- **标准证明这一步在做什么**：把一个中心点周围的局部构型打包成「分解星」`D`（顶点 + 边 + 面 + 立体角），
  定义得分 `σ(D)`（各面 τ 贡献之和），然后证明核心局部不等式：contravening 的星满足 `σ(D) ≤ 8·pt`，
  `pt = 4 arctan(√2/5) − π/3 ≈ 0.0554` 是正四面体贡献的常数。
- **HOL 对应物**：
  - 「分解星」**没有这个名字**。对应物是**扇** `(V,E)` + 组合超映射：
    `fan` 谓词、`hypermap_of_fan`（`.../tame/tame_defs.hl:230`）、`face_set_of_fan`（`:235`）
  - 得分：`tauVEF`（`tame_defs.hl:274`；正文副本 `local/localization.hl:1559`），
    按面求和 = `sum (face_set (hypermap_of_fan (V,E))) (λf. tauVEF (V,E,f))`
  - 核心命题的实际形态：`sum_tauVEF_upper_bound`
    （`tame/ssreflect/tame_lemmas-compiled.hl:529-532`）：
    `&12 <= scriptL V ==> Σ_{f} tauVEF ≤ &4*pi − &20*sol0`
  - `sol0`/`tgt`：`sphere.hl:207`、`local/appendix.hl:106`
- **我们的对应物**：
  - 扇：`FAN 0 V (ESTD V)`（`lean/Kepler/Text/Fan.lean:56`）、`hypermapOfFan`（`:1189`）、
    `hypermapOfFanTl`（`lean/Kepler/Text/TameLp.lean:68`）、`faceSetOfFan`（TameLp:352 起）
  - 得分：`tauVEF_p2`（`lean/Kepler/Text/LocalAuto2.lean:369`），面集求和见
    `TameLp.sum_tauVEF_upper_bound`（`lean/Kepler/Text/TameLp.lean:1467-1471`）
  - `sol0`/`tgt`/`dTame`/`bTame`：`lean/Kepler/Text/LocalAuto1.lean:203/205`、`SphereKit.lean`
  - `squanderTarget = 15410`（= tgt·10⁴）：`lean/Kepler/Graphs/Tame.lean:21`，
    HOL 同值 `tame/import_tame_classification.hl:50`，桥 `tame/OXAXUCS.hl:105-111`
- **完成度**：`DIFFERS`
- **证据**：
  - `grep -rn "decomposition_star\|decomposition star" reference/flyspeck/ lean/Kepler/` → **零命中**。
  - `grep -rn "\bpt\b" reference/flyspeck/text_formalization/ lean/Kepler/ docs/` → `pt` 从未作为常数出现
    （Lean 命中全是 `MonoCorner.lean:712` 等局部变量 `pt : ℕ → …`；HOL 命中全是 `-- #0.055356` 这类系数）。
  - `grep -n "^theorem sum_tauVEF_upper_bound" -A 4 lean/Kepler/Text/TameLp.lean` → `1467`，结论
    `setSum (hypermapOfFanTl V E hfan).faceSet (fun f => tauVEF_p2 V E f) ≤ 4 * Real.pi - 20 * sol0`。
- **差异 / 风险**（必读）：
  1. **「星」被替换成「扇」**：没有独立的 `decomposition_star` 类型；`(V, ESTD V)` 这对数据 +
     `hypermapOfFan` 就是星的全部形式内容。所有「星的性质」都以 `FAN`/`hypermap` 谓词出现。
  2. **`pt` 与 `8pt` 在两棵树里都不存在**。HOL/Lean 实际用的界是 `σ ≤ 4π − 20·sol0`
     （数值 ≈ 1.54066，再放宽成 `tgt = 1.541`）。我核过 `4π − 20·sol0 ≠ 8·(4arctan(√2/5) − π/3)`
     （前者 ≈1.54066，后者 ≈0.4427），所以**不能**把 `sum_tauVEF_upper_bound` 说成「书里的 σ ≤ 8pt」。
     两者是同一层（面得分总和的上界）的不同归一化/不同常数；确切换算关系见 §12 `UNRESOLVED`。
  3. 这一步的**证明**在我们树里真证（`sum_tauVEF_upper_bound` 于 2026-10-23 真证明，见 `TameLp.lean:5-6`），
     但它的下游 `MQMSMAB` 仍经 `fully_surrounded_perimeter_bound` 的 sorry（见 §5）。

---

## 5. §5 反例（contravening star）⇒ 提取平面图 `G(D)` ⇒ `tame plane graph`

- **标准证明这一步在做什么**：若局部不等式失败，就得到一个「反例星」（packing、落在球壳、
  `scriptL > 12`、极大、13/14/15 个点、每点都被邻域包围）；从它的扇结构抽出平面超映射/平面图，
  证明它是 `tame` 的（平面、连通、单、无重边、面度 3–6、点度 3–7、例外面规则、权重和 < tgt）。
- **HOL 对应物**：
  - `contravening`（`.../tame/tame_defs.hl:248-253`）；`ESTD`/`ECTC`（`:191/194`）；`surrounded_node`（`:241`）
  - `FCDJDOT_concl`（`tame/tame_concl.hl:40-41`）：`?W packing ∧ ⊆annulus ∧ scriptL W > 12 ==> ?V. contravening V`
  - `UBHDEUU1/2`（`tame_concl.hl:28/30`，`packing ∧ ⊆annulus ⇒ FAN(…,ESTD/ECTC…)`）
  - `JGTDEBU1..11`（`tame_concl.hl:46-73`）、`CDTETAT`/`SZIPOAS`/`KCBLRQC`/`BDJYFFB1/2`/`CRTTXAT`（`:76-99`）、总装 `MQMSMAB_concl`（`:105`）
  - `tame_planar_hypermap`（`tame_defs.hl:183-186`，12 合取）
  - 反向（镜像支）：`hypermap_of_fan_neg`（`tame/ASFUTBF.hl:1007`）、`contravening_negative`（`:699`）
- **我们的对应物**：
  - `Contravening`（`lean/Kepler/Assembly.lean:129-135`，七合取）+ 具名投影 `proj_nliContrav_*`（`:143-176`）
  - `contraveningFan`（`Assembly.lean:2320`，真证）；`fcdjdot`（`:6746`，2026-11-06 `fcdjdot-body` 真证）
  - `mqmsmabWired`（`:2446`，真证）/ `mqmsmab`（`:2469`，一行转发）
  - `tamePlanarHypermapRestricted`（`:2484`，真证）；`TamePlanarHypermap`（`:2203`，12 合取）
  - `jcajydu`（`:2509`，**sorry**）；`tameCorrespondenceIso`（`:2521`，真证 → `Kepler.Text.TameCorrMain`）
  - `contraveningNegative`（`:4223`，真证）、`hypermapOfFanNeg`（`:4090`，真证）、`elllnyz`（`:3025`，真证）
  - TameLp 侧：`LpFan`（`Text/TameLp.lean:344`）、`contravening_lp_fan`（`:831`）、`JGTDEBU1..11`（`:2217` 起）、
    `SZIPOAS`（`:3012`）、`BDJYFFB1`（`:3110`）、`MQMSMAB`（`:10895`）
- **完成度**：`SORRY`
- **证据**：
  - 唯二 sorry 根：`jcajydu`（`Assembly.lean:2509-2514`，inline `sorry`）与
    `fully_surrounded_perimeter_bound`（`Text/TameLp.lean:925-933`，inline `sorry`；被 `TameLp.MQMSMAB:10900` 消费）。
  - `grep -n "^theorem contraveningFan\|^theorem mqmsmab\|^theorem tamePlanarHypermapRestricted\|^theorem tameCorrespondenceIso\|^theorem contraveningNegative" lean/Kepler/Assembly.lean`
    → `2320 / 2469 / 2484 / 2521 / 4223`，body 内无 `sorry`。
  - `textCapstone` 的消费链在 `Assembly.lean:7185-7218`（`PACKING_CHAPTER_MAIN_CONCLUSION_discharged` → `fcdjdot` →
    `contraveningFan` → `mqmsmab` → `tamePlanarHypermapRestricted` → `jcajydu` → `tameCorrespondenceIso`）。
- **差异 / 风险**：
  - HOL 的 `MQMSMAB` 前提含 `tame_planar_hypermap_calcs`（`tame_concl.hl:105` 一行的前件），
    我们把它拆成 `KcblrqcIneqDef` + `lp_main_estimate` 两个显式前提（`Assembly.lean:2469-2472`）——`DIFFERS`（参数化，不是弱化）。
  - `jcajydu` 是 `restricted hypermap → 平面图 g` 的构造，HOL 原文 `tame/JCAJYDU.hl:43`（调 `DAKEFCC`）。
    这条 sorry 与 §6 的枚举**不**相连（枚举只吃 `tame g`），它是「把超映射落到 Graph 层」的桥。

---

## 6. §6 图枚举：所有 tame 图有限清单，且**枚举无遗漏**

- **标准证明这一步在做什么**：`tame` 条件把图的规模卡死（面度/点度/点数 13–15/权重和），
  于是 tame 图只有有限多；跑一个工作列表式枚举器，把所有 tame 图枚举出来，
  与预先算好的 archive 逐一同构比对，证明「不漏」。
- **HOL 对应物**：
  - `tame`（平面图版）：`tame/import_tame_classification.hl:116-118`（`tame9a∧tame10∧tame11a∧tame11b∧tame12o∧tame13a`）
  - `tame_classification`（`text_formalization/general/the_main_statement.hl:63-68`）
  - `import_tame_classification`（`general/the_kepler_conjecture.hl:44-45`）、`archive`（`:40`）、
    数据 `formal_graph/archive/archive_all.ml`、`tame/good_list_archive.hl`
  - **原版怎么处理**：`tame/tame_concl.hl:26` 原文 `(* WTEMDTA_concl skipped. Tame hypermap classification theorem. *)`
    ——**HOL 把分类定理整条跳过**，`import_tame_classification` 在最终定理里是**前提**；
    枚举那一半由 Isabelle AFP 的 `Computation/ArchComp.thy` 用 8 条 `by eval` 做
    （`docs/handoff-2026-11-06.md` §0.1 实测引文）。
- **我们的对应物**：
  - `tame`（图版，6 合取）：`lean/Kepler/Graphs/Tame.lean:164-165`
  - `TameClassification`（`Assembly.lean:248-249`）：`∀ g, PlaneGraphs g → tame g → inIso g.fgraph {y | y ∈ a}`
  - `tame_classification`（`lean/Kepler/Graphs/TameClassification.lean:23-25`）= `completeness same_0 same_1 same_2 same_3 hpg ht`
  - `completeness`（`lean/Kepler/Graphs/RelativeCompleteness.lean:170-181`，**内核真证**，Isabelle `Relative_Completeness.thy` 的移植）
  - `same_0..same_3`：`Graphs/CertTri.lean:113` / `CertQuad.lean:142` / `CertPent.lean:248` / `CertHex.lean:340`
  - `Archive`（`RelativeCompleteness.lean:110`）= `{x | x ∈ TriData ++ QuadData ++ PentData ++ HexData}`，
    与 `tameArchiveLists`（`Assembly/GoodListDefs.lean:82`）逐字同体
  - 分片执行体：`Graphs/**/*Shard*.lean`（218 个文件）+ `ArchivePre*`/`TopReplay*`/`ReshardDefs.lean`
- **完成度**：`AXIOM`
- **证据**：
  - `grep -c "native_decide" lean/Kepler/Graphs/CertTri.lean` → 命中 `tri_shard_0..4` 段（`:86-106`）。
  - 公理数 587 = 585 shard + 2 `{hex,pent}_top_replay`：`docs/priority-queue.md` 文件头 + `handoff §0`。
  - 「无遗漏」的**结构**部分是真证：`completeness` 消费 `TameEnum_Archive`（`RelativeCompleteness.lean:180`）
    与 `tame5`（`:179`，`p ≤ 3` 的界），无 sorry。
- **差异 / 风险**：
  - **比 HOL 强、比 Isabelle 同类**：HOL 把分类定理跳过了（`import_tame_classification` 是前提），
    我们把它**证了**，代价是 585 条 `native_decide` 公理；这正是 `docs/trust-base.md` §2 的裁决对象
    （「与 `by eval` 同类、同数据」）。
  - 分片合起来**无损**这一点是组合检查（`trust_manifest.py` 的 (b)，`trust-base.md` §3），不是重算。
  - `TameClassification` 在 `TextCapstone` 里是**参数化前提**（`Assembly.lean:2035-2038`），
    在 `assembly` 里才由 `tame_classification` 填实（`:7319-7323`）。读的时候别把
    「`TextCapstone` 有 `TameClassification` 前提」误读成「没证」。
  - `tame13a`（admissible weight 的 LP）在**图版** `tame` 里是 `∃ w, admissible w g ∧ sum < squanderTarget`
    （`Graphs/Tame.lean:155-157`）。它**没有**独立证书通道：`tame13aCheck`（`:160-161`）的 docstring 自述是
    「the intended certificate format for the **future** certificate+checker pipeline」——即当前枚举
    把它烘在生成器/分片的 `native_decide` 里，没有可复算的权重见证文件。风险点，见 §11 #13。

---

## 7. §7 每张图：变量 + 约束 ⇒ 非线性区间算术层 + 线性规划层 ⇒ 排除

- **标准证明这一步在做什么**：对枚举出的每张图，把它的几何量写成有限个变量
  （平方边长 `y_ij`、二面角、立体角、`σ_R`、`τ_R`），在盒约束下导出两类可机器验证的判定：
  (a) **非线性不等式**：`f(y) > 0` 在盒上成立，用区间算术/Taylor 模型验证；
  (b) **线性规划**：把非线性问题线性化/分支后得到 LP，用精确有理对偶证书验证 `γ < 12` 或不可行。
  两类都过 ⇒ 该图不可能出现 contravening 星。
- **HOL 对应物**：
  - 非线性层：`text_formalization/formal_ineqs/`（区间算术、Taylor 模型）；
    不等式库 `nonlinear/ineq.hl`（`ineq_datum = {ineq; idv; doc; tags}`，`types.hl:44-50`）、
    `nonlinear/ineqdata3q1h.hl:265-541`、`nonlinear/main_estimate_ineq.hl`、`merge_ineq.hl`
  - `the_nonlinear_inequalities`（`general/the_main_statement.hl:55-59`，六合取）
  - `main_nonlinear_terminal_v11`（`local/terminal.hl:24-44`，`Main_estimate` 标签过滤）
  - LP 层：`formal_lp/verify_all.hl`（逐图终端证书）、`formal_lp/glpk/binary/{easy,hard}_*.dat`、
    `tame/linear_programming_results.hl:24/40`（`tame_result_lemma`、`linear_programming_results_th`）、
    `local/JEJTVGB.hl:232/236/244`（`lp_main_estimate`、`lp_main_estimate_JEJTVGB`、`nonlinear_imp_lp_main_estimate`）
  - `lp_ineqs` 构造：`general/the_main_statement.hl:29-45`（`Lp`/`Tablelp`/`Lp_aux` 标签 + id `"6170936724"`，剔除 `deprecated_quads`）
- **我们的对应物**：
  - 变量族：`deltaY`/`dihY`/`solY`/`etaY`/`gamma3f`/`gamma4fgcy`/`taum`/`azimDart`
    （`Text/SphereKit.lean:103/109/121/171`、`Text/IneqClosureDefs.lean:620`、`Text/PackingAuto20.lean:123/139`、`Text/Fan.lean:183`）；
    `tauVEF_p2`（`Text/LocalAuto2.lean:369`）
  - 非线性层：`Kepler/Interval/`（`IExpr` `Interval/Expr.lean:98`、`checkPos:428`、`checkPos_sound:435`、
    `CertTM.lean:4009` `checkPosTM`、`MonoCorner.lean` 单调性）；证书 `Kepler/Interval/Cases/`（273 个条目，3.8 GB）
  - 六分量：`TheNonlinearInequalities`（`Assembly.lean:317-320`）=
    `pack_nonlinear_non_ox3q1h ∧ ox3q1hP25 ∧ main_nonlinear_terminal_v11 ∧ LpIneqs ∧ PackIneqDefA ∧ KcblrqcIneqDef`
    - `pack_nonlinear_non_ox3q1h`：`Text/PackingAuto21.lean:968`（81 条）
    - `ox3q1hP25`：`Text/PackingAuto25.lean:94`（**230 条显式合取** = 46 record × 5 支）
    - `main_nonlinear_terminal_v11`：`Text/LocalAuto1.lean:2139`（109 条 ID，清单 `:1902`，长度钉子 `:2015`）
    - `LpIneqs`：`Assembly.lean:299`，注册表 `idsLpIneqs`（`:294`）
    - `PackIneqDefA`：`Assembly.lean:305` → `Text/PackingAuto22.lean:406`
    - `KcblrqcIneqDef`：`Assembly.lean:309` → `Text/TameLp.lean:516`
  - 查表语义：`CertifiedIneqHolds`（`Assembly.lean:286`）→ `lpIneqProp`（`Assembly/LpIneqProps.lean:1632-1636`）
  - LP 层：`checkDualCMTF`（`Kepler/LP/ColMajor.lean:773`，soundness `:809`）、
    `farkasCheck`（`Text/LP/LPFarkas.lean:67`，soundness `:198`）、
    `LpTerminalCertified`（`Text/LP/LPCert.lean:60-66`）、
    43,078 具名叶 `Text/LP/LPLeaf{Root,Easy,Hard,Infeas}*.lean`、装配 `Text/LP/LPAll.lean:190/553`
  - 接口：`lpArchiveCertificatesDebt`（`Assembly.lean:7073-7079`）
- **完成度**：`SORRY`
- **证据**：
  - `grep -n "^theorem nliOx3q1h\b\|^theorem nliMainNonlinearTerminalV11\b\|^theorem nliLpIneqs\b\|^theorem nliPackIneqDefA\b\|^theorem nliKcblrqcIneqDef\b" lean/Kepler/Assembly.lean`
    → `1885 / 1907 / 1925 / 1958 / 1973`，**五条都是 `:= sorry`**。
  - `grep -n "def idsLpIneqs\|def CertifiedIneqHolds" lean/Kepler/Assembly.lean` → `294` / `286`；
    值 `lpIneqsIds`（127 条，钉子 `lpIneqsIds_length = 127`）/ `lpIneqProp`。
  - `grep -c "sorry" lean/Kepler/Text/LP/LPLeafRoot00.lean` → 每叶一 sorry（骨架 deferred-compute）。
  - 唯一端到端闭合的 ineq 样板：`ineq_3397113841`（`Assembly/IneqPilot.lean:50-97`），`#print axioms` = 标准三。
  - 唯一端到端闭合的 LP 样板：`Kepler/LP/PilotCM204880136538/{Data,Bench,Assembly}.lean`
    （915 变量 / 3882 行，`dual_check` + `bound` 全 `decide`）。
- **差异 / 风险**（必读）：
  1. **LP 注册表刚被真化，但只是「从恒真变真债」**。在飞车道 `lp-registry`（**未提交**）把
     `idsLpIneqs := []` 改成 `lpIneqsIds`（127 条），把 `CertifiedIneqHolds := certifiedIneqHolds_pilot`
     改成 `lpIneqProp`（`LpIneqProps.lean:1632`，127 条字面命题按 id 查表）。
     文件头自述：「127 条命题本身是本轮**未证债务**（`nliLpIneqs` 仍是 sorry）；本文件只把它们从
     '空量化恒真' 换成 '真实但未证'」。已提交的 HEAD 仍是 `idsLpIneqs := []`（恒真）。
     **引用数字时务必区分这两个状态**（`docs/trust-base.md` §2 / `priority-queue.md` §1 描述的是 HEAD）。
  2. **`CertifiedIneqHolds` 的回落链仍然退化**：`lpIneqProp` 的四个分支是
     LP 清单内→字面命题；`"3397113841"`→已证试点；`certLookupDomain` 内其余（五个兄弟分量）→ **`True`**；域外→`False`
     （`LpIneqProps.lean:1632-1636`）。`False` 域外分支是相对 HEAD 的**收紧**，但五个非 LP 分量的
     `True` 回落仍是「静默退化」区（`trust-base.md` §2 列为必须修）。
  3. **tag 机制不存在**。HOL 的 `ineq_datum` 带 `tags : tag list`（`types.hl:44-50`），
     其中 `Quad_cluster of float`（`:36`，语义见 `:138-140`：「an ineq on a coupled pair of simplices，
     float 是 breaksapart 的 margin」）、`Dim_red`、`Set_rad2`、`Delta126min/max` 等 20+ 种
     都是给验证器/优化器的**控制提示**。我们的 Lean 树里**没有 `tag`/`Ineq` 记录类型**
     （`grep -rn "Dim_red\|Set_rad2\|Delta126" lean/Kepler/` 零命中），每条 ineq 直接落成
     「`∀ y1..y6, 盒 → 不等式`」的命题；`Quad_cluster` 的「耦合对单纯形」语义只能从
     `ox3q1hP25` 的字面（`y1 y12 y23 y34 y41` 五变量分支）间接读出。
  4. **LP 的 43,078 条记录一条都没有真正重跑/灌装**：只有 1 条 pilot 记录
     （`114084514923_t0000`，`Text/LP/LPPilot.lean:2-31`）与 1 条 pilot LP 实例
     （`PilotCM204880136538`）真的跑过。覆盖桥（per-record 总量 → `¬Contravening V`）自述「真缺口」
     （`Assembly.lean:7272`）。
  5. `TameLp.lean` 文件头仍写「剩余 sorry = `fully_surrounded_perimeter_bound` / `ineq_tauK_tauVEF_std` 群」，
     但 `grep -n "sorry" lean/Kepler/Text/TameLp.lean` 只剩 `:933` 一处 —— `ineq_tauKτ_std` 群已收口
     （`TameLp.lean:10799` 注记「占位行已收口删除」）。**文件头 stale**。

---

## 8. §8 只剩 `G_fcc`、`G_hcp`、`G_pent`；`8·pt + 6·0 = 8pt`；`G_pent` 专门论证

- **标准证明这一步在做什么**：把 §7 的逐图排除法做完后，**只剩三张图**：
  fcc 与 hcp（各由 8 个拟正则四面体贡献 `8·pt`，6 个 quad cluster 贡献 0，合计恰好 `8pt`，故取等）
  和五边形图 `G_pent`（另有一套专门论证）。这一步同时锁定「常数不可改进」。
- **HOL 对应物**：**无同名对象**。最接近的机制是：
  - 归档清单 `tame_archive_lists`（`formal_graph/archive/archive_all.ml`）——19715 张图，无 fcc/hcp/pent 分类标签；
  - `HRXEFDM_concl`（`tame/tame_concl.hl:43-44`）：`contravening V ==> Σ_face tauVEF < 4π − 20·sol0`
    ——但 `HRXEFDM.hl:7` 原文注明「use `Tame_lemmas.sum_tauVEF_upper_bound` because the theorem below
    has unproved assumptions」，实际走 `sum_tauVEF_upper_bound`；
  - 真正的排除是 `lp_ineqs` + 逐图 LP（`linear_programming_results`）。
- **我们的对应物**：
  - 归档：`tameArchiveLists`（`Assembly/GoodListDefs.lean:82`）= `TriData ++ QuadData ++ PentData ++ HexData`；
    `ArchiveData/{Tri,Quad,Pent,Hex}.lean`；`Archive`（`Graphs/RelativeCompleteness.lean:110`）
  - 排除机制：`lpArchiveCertificatesDebt`（`Assembly.lean:7073`）+ 43,078 叶（§7）
  - 取等/极值：**无对象**（`grep -ri "fcc\|hcp" lean/ docs/ reference/flyspeck/` 的命中全是定理名 `DAKEFCC` 或哈希片段）
- **完成度**：`NA / MISSING`
- **证据**：
  - `grep -rn "8 \* pt\|8pt\|quad_cluster" reference/flyspeck/text_formalization/ lean/Kepler/ docs/` →
    唯一命中是 `nonlinear/types.hl:36` 的构造子 `Quad_cluster of float`（tag，见 §7 差异 3）；`8pt` 零命中。
  - `grep -rn "tame_archive_lists" reference/flyspeck/` → 清单本身（`archive_all.ml`），无三图子集。
- **差异 / 风险**（这是最容易「以不同方式实现」的一节，必须说清）：
  1. **我们（以及 HOL）根本不做「只剩三张图」这一步**。形式化把**所有** 19715 张 tame 图
     一视同仁地送进 LP/非线性层，`¬Contravening` 对每张图独立成立；
     「哪张图取等」是**元层面的观察**，不是证明义务。因此没有 `G_fcc`/`G_hcp`/`G_pent` 对象，
     也没有「6 个 quad cluster 贡献 0」这个核算。标记 `NA`。
  2. **`8pt + 6·0` 的算术不在树里**。没有 `pt` 常数（§4），所以 `8·pt + 6·0 = 8pt` 无从写。
     若将来要形式化「常数最优」，需新开一条线（`MISSING`）。
  3. **`G_pent` 的「专门论证」在形式化里被吸收进 LP 记录**：`PentData`（16080 张图）只是 archive 的一段，
     走同一套 `lpArchiveCertificatesDebt`。`pent_hex.hl`
     （`reference/flyspeck/text_formalization/local/pent_hex.hl:1-13`，「Terminal Pent and Hex cases，
     pent with 5 top edges=2」）是**主估计的终端情形章**，不是 §8 的 `G_pent`，别混。

---

## 9. §9 局部结果代回全局 ⇒ 密度上界；FCC/HCP 取等 ⇒ 完成

- **标准证明这一步在做什么**：把 §3 的「局部不等式 + 可忽略」代回 §1 的密度陈述：
  对任意 packing，把球内点数用 Voronoi 体积 + 校正量夹住，得到 `π/√18 + c/r`；
  再指出 fcc/hcp 取等，于是定理与其最优性同时成立。
- **HOL 对应物**：
  - `kc_imp_the_kc`（`general/the_main_statement.hl:82-107`）
  - `reduction_to_local_annulus_inequality`（`:111-139`）：`the_nonlinear_inequalities ∧ (∀V, cell_cluster_inequality V) ∧ (∀V, packing ∧ ⊆annulus ⇒ local_annulus_inequality V) ⇒ the_kepler_conjecture`
  - `kepler_conjecture_with_assumptions`（`:170-251`，80 行 tactic）
  - 总装 `kepler_conjecture_with_assumptions_and_archive`（`general/the_kepler_conjecture.hl:69-85`）
  - `PACKING_CHAPTER_MAIN_CONCLUSION`（`packing/OXLZLEZ3.hl:9019-9039`）：
    `~kepler_conjecture ∧ pnn ∧ ox3q1h ⇒ ∃V, packing ∧ ⊆annulus ∧ ¬local_annulus_inequality V`
- **我们的对应物**：
  - `kcImpTheKc`（`Assembly.lean:7021`）、`cpnknxn`（`:6810`）、`flyspeckDevolution`（`:6875`）
  - `PACKING_CHAPTER_MAIN_CONCLUSION`（`Text/PackingAuto25.lean:16086-16099`）与 `_discharged`（`Text/PackingConcl.lean:1456-1466`）
  - `rdwkarcConcl_pc`（`Text/PackingConcl.lean:1331`）、`OXLZLEZ`（`Text/PackingAuto25.lean:16068`）、
    `CELL_CLUSTER_ESTIMATE_PROPS`（`:16044`）、`GRHIDFA_concl`（`Text/PackingAuto3.lean:3545`，经 `p3k_GRHIDFA`）
  - 接口装配：`nonlinearInequalities`（`:7110`）、`linearProgrammingResults`（`:7119`）、
    `textCapstone`（`:7128`）、`goodListArchive`（`:7301`）、`assembly`（`:7319`）、
    `the_kepler_conjecture_from_interfaces`（`:7327`）
- **完成度**：`PROVED / SORRY+AXIOM（上游）`
  - 「代回全局」这一步本身是**真装配**：`assembly` 只消费三个接口 + 已证的 `tame_classification`。
  - 根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 仍是 **591**（= 587 native + 标准三 + `sorryAx`，
    `docs/priority-queue.md` 文件头实测），所以**根定理不是 PROVED**。
- **证据**：
  - `grep -n "^theorem assembly\|^theorem the_kepler_conjecture_from_interfaces" lean/Kepler/Assembly.lean` → `7319 / 7327`。
  - `Assembly.lean:7321`：`refine hTC tameArchiveLists ⟨?_, ⟨goodListArchive, hLP⟩, hNL⟩`（三个前提都在）。
  - `Assembly.lean:7323`：`exact Kepler.Graphs.tame_classification hpg ht`（枚举真证填 `TameClassification`）。
- **差异 / 风险**：
  - HOL 的总装是 `import_tame_classification ∧ linear_programming_results ∧ the_nonlinear_inequalities ⇒ the_kepler_conjecture`，
    其中 `import_tame_classification` **是自由前提**；我们把它证了（§6），因此根定理的**前提面更小**，
    代价是 585 条 `native_decide` 公理。这是两份形式化最实质的架构差。
  - `Statement.lean:111` 的 `the_kepler_conjecture`（Phase-1 `sorry`）在树里仍在，但**不在锥内**；
    锥走 `Final.lean` → `Assembly.the_kepler_conjecture_from_interfaces`。

---

## 10. 逻辑链总表

用户给的 boxed 链（密度上界 ⟸ 局部不等式 + 可忽略 ⟸ σ≤8pt ⟸ tame 图有限 ⟸ 区间+LP 排除 ⟸ FCC/HCP 取等），逐箭头拆：

| # | 链上的箭头 | 我们这边对应哪一步 | 骨架（sorry/公理） | 已真证 |
|---|---|---|---|---|
| 1 | 密度上界 ⟸ 局部 `vol+A≥√32` + 全局 `ΣA=O(R²)` | `JGXZYGW_KY`（PA19:947）/ `jgxzygw_p`（PackingJGXZYGW:610）⟸ `UPFZBZM`（PA19:915） | 无 | **全部**（§2/§3） |
| 2 | 局部不等式 ⟸ `σ(D)` 上界 | `MQMSMAB`（TameLp:10895）的 `MQMSMAB_tame13a` 分支 ⟸ `sum_tauVEF_upper_bound`（TameLp:1467，`≤ 4π−20sol0 < tgt`） | `fully_surrounded_perimeter_bound`（TameLp:925） | `sum_tauVEF_upper_bound`、`Adm1/2/3` 装配 |
| 3 | `σ≤8pt` ⟸ tame 图有限 | **HOL/我们没有这条箭头**：tame 性是**从 contravening 直接推出**（`MQMSMAB`），不是从 σ 界 + 枚举反推 | — | `mqmsmab` 链（除 #2 的 sorry） |
| 4 | tame 图有限 ⟸ 枚举无遗漏 | `TameClassification`（Assembly:248）⟸ `tame_classification`（Graphs:23）⟸ `completeness`（RelativeCompleteness:170）+ `same_0..3` | **585+2 native_decide 公理** | `completeness`（结构无遗漏）、`TameEnum_Archive`、`tame5` |
| 5 | 排除 ⟸ 区间 + LP | `Contravening V ⇒ ¬Contravening V` 由 `hLPR`（`textCapstone:7185-7218`）给出 ⟸ `lpArchiveCertificatesDebt`（Assembly:7073）；非线性侧由 `TheNonlinearInequalities` 六分量供 `OXLZLEZ`/`TSKAJXY`/`MQMSMAB` 的银行前提 | **`lpArchiveCertificatesDebt` + 43,078 叶；`nli*` 五条 + 57 条 Assembly sorry** | 区间/Taylor 内核（`IExpr`/`checkPos`/`checkPosTM`）、LP 内核检查器（`checkDualCMTF`/`farkasCheck`）、各 1 条 pilot |
| 6 | FCC/HCP 取等 ⟸ 完成 | **无对象**（§8） | — | — |
| — | 总装：局部 ⇒ 全局 | `assembly`（Assembly:7319）→ `the_kepler_conjecture_from_interfaces`（:7327）→ `Final.lean:22` | 上游 78 sorry + 587 axiom | `assembly` 本体、`kcImpTheKc`、`cpnknxn`、`flyspeckDevolution` |

**读法**：链的**算术骨架**（#1、#4、总装）在我们树里是真的；链的**计算内容**（#5）几乎全是 sorry；
链的**最优性尾巴**（#6）不存在。`#3` 是书里的叙事倒装——形式化不需要它。

---

## 11. 缺口清单（按「离根定理最近」排序）

| # | 缺口 | file:line | 完成度 | 一句话为什么还没补上 |
|---|---|---|---|---|
| 1 | `nonlinearInequalities` 的六分量骨架（14 个开放节点，直接是根的三前提之一） | `Assembly.lean:7110` 及其骨架件（`:395`–`:1973`） | `SORRY` | 五条分量本体（`nliOx3q1h:1885`、`nliMainNonlinearTerminalV11:1907`、`nliLpIneqs:1925`、`nliPackIneqDefA:1958`、`nliKcblrqcIneqDef:1973`）+ 81/109/230 条逐条证书灌装；证书农场是用户保留的重型计算项（`AGENTS.md` §4） |
| 2 | `lpArchiveCertificatesDebt`（hLP 的唯一 sorry 根） | `Assembly.lean:7073-7079` | `SORRY` | 43,078 条 LP 终端记录一条都没有重跑/灌入；注册表（127 条）已真化但只是「真命题、未证」；覆盖桥（per-record → `¬Contravening`）自述「真缺口」（`:7272`） |
| 3 | `jcajydu`（hTC 三件之一） | `Assembly.lean:2509-2514` | `SORRY` | `restricted hypermap → 平面图 + GoodGraphV4 + iso` 的构造；HOL 原文 `tame/JCAJYDU.hl`，依赖 `DAKEFCC`（`iso_restricted`）。同章另两件（`fcdjdot`、`tameCorrespondenceIso`）已真证 |
| 4 | `TameLp.fully_surrounded_perimeter_bound` | `Text/TameLp.lean:925-933` | `SORRY` | `MQMSMAB`（TameLp:10895）的 12 合取之一（`tame12o`/`Adm2` 线的周长上界）。缺三座桥：`WSEWPCH`/`FAN_PERIMETER`/`BGMIFTE`（LocalAuto7 周长 lane 仍是 faithful sorry）+ `f_surr_localization_convex_local` 等三件未移植（原位 NEEDS 注记） |
| 5 | `ox3q1hP25` 的 230 条本体 | `Text/PackingAuto25.lean:94`（定义）→ `Assembly.lean:1885`（`:= sorry`） | `SORRY` | DEF-FIX（`b85eaade`）已把 `def := sorry` 换成显式 230 条合取，但**证明**一条都没闭合；需要 46 record × 5 支的区间证书 |
| 6 | `main_nonlinear_terminal_v11` 的 109 条 | `Text/LocalAuto1.lean:2139` → `Assembly.lean:1907` | `SORRY` | 109 条 `Main_estimate` 逐条 `mainEstimate_*` def 已具名，证书未灌装 |
| 7 | `pack_nonlinear_non_ox3q1h` 的 81 条残余（1a–1d 四骨架件） | `Text/PackingAuto21.lean:968` → `Assembly.lean:1828-1874` | `SORRY` | cell3/tsk/grk 多数已真证，`nliPackNonlinearRest`（62 条）等仍是 sorry；A2 车道在飞 |
| 8 | `PackIneqDefA`（3 族 5 条盒式） | `Text/PackingAuto22.lean:406` → `Assembly.lean:1958` | `SORRY` | 真合取本体已真化在 PA22（`UKBRPFE/WAZLDCD/BIEFJHU`），但 `nliPackIneqDefA` 这一跳仍是 sorry |
| 9 | `KcblrqcIneqDef`（azim 界 + `cdTetatPairs`） | `Text/TameLp.lean:516` → `Assembly.lean:1973` | `SORRY` | 定义已是真切片（不再是 `True` 占位），证明未闭合；喂 `MQMSMAB` 的 `KCBLRQC` |
| 10 | `lp_ineqs` 127 条真命题（`lpIneqProp` 正文） | `Assembly/LpIneqProps.lean:1632`（查表）+ 127 条 `lpIneq_*` def | `SORRY` | 在飞 `lp-registry` 只做了「转写」：命题真实但未证。`nliLpIneqs`（`Assembly.lean:1925`）仍是 sorry |
| 11 | 43,078 个 LP 叶 | `Text/LP/LPLeaf*.lean`（各一 sorry） | `SORRY` | 全部 `deferred-compute`：SoPlex 精确主批 + glpsol 精确对偶尾部；只有 1 条 pilot 真的跑了（`LPPilot.lean`） |
| 12 | `CertifiedIneqHolds` 的非 LP `else True` 回落 | `Assembly/LpIneqProps.lean:1632`（2026-12-01 DEF-FIX 后） | `PROVED`（结构清理） | 非 LP id 已统一为 `False`；三条 VACUOUS 影子 `*Ids` 退役，真实 LP/Kc `*Ids` 保留；索引盲 LP 谓词另见 LP pin 章程 |
| 13 | 枚举公理（585 shard + 2 top） | `Graphs/Cert{Shards,Tri,Quad,Pent,Hex,TopReplay*}`；`Graphs/TameClassification.lean:23` | `AXIOM` | **已裁决为信任基座**（`trust-base.md` §1：唯一还算债的是 `sorryAx`）；列为缺口只为排序完整 |
| 14 | `tame13a` 权重见证没有独立证书通道 | `Graphs/Tame.lean:156-161`（`tame13aCheck` 自述「future pipeline」） | `UNRESOLVED` | 当前烘在 shard 的 `native_decide` 里；若将来要求「可复算权重文件」，需新机制 |
| 15 | `pt` / `8pt` / `G_fcc` / `G_hcp` / `G_pent` / `quad cluster` 分解 | — | `MISSING` | 不在证明义务里（§8 `NA`）；只有做「常数最优性」时才需要 |

---

## 12. 我搜过但没找到的

| 关键词 | 搜过的目录 | 结论 |
|---|---|---|
| `decomposition_star` / `decomposition star` / `star_set` | `reference/flyspeck/`（全树）、`lean/Kepler/`（全树）、`docs/` | **零命中**。只有 `decomposition_planar_by_angle_fan`（`local/WJSCPRO.hl:699` 等，平面图论引理）、`FULLY_SURROUNDED_NODE_DECOMPOSITION`（`tame/CDTETAT.hl:198`）、`MEASURE_LUNE_DECOMPOSITION`（我们的 `Geom/SolidAngle.lean:512`）——三者都不是 §4 的星。→ §4 标 `DIFFERS`（星 = 扇 + hypermap） |
| `pt`、`8pt`、`4 * atn (sqrt (&2) / &5)`、`arctan (√2/5)`、`0.0553/0.0554/0.05537` | `reference/flyspeck/`（`.hl`/`.ml`）、`lean/Kepler/`、`docs/*.md` | **作为常数零命中**。HOL 里 `atn` 只出现在数值证书（`local/lp_details.hl:1304` 等）；`#0.055356` 是 `ineqdata3q1h.hl` 的线性系数，不是 `pt`。→ §4/§8 标 `MISSING`/`UNRESOLVED` |
| `4π − 20·sol0` 与 `8pt` 的换算 | `sphere.hl:207`（`sol0`）、`tame_defs.hl:77`（`tgt`）、`local/appendix.hl:106`（`tgt`）、`tame/OXAXUCS.hl:105`（`tgt = squanderTarget/10000`） | **定不下来**。`sol0 = 3·acs(1/3) − π` ⇒ `4π − 20·sol0 ≈ 1.54066`；`8·(4·arctan(√2/5) − π/3) ≈ 0.4427`。两者数值不等，树里也没有 bridge 引理。→ **UNRESOLVED** |
| `fcc` / `hcp`（作为图名） | `reference/flyspeck/`、`reference/afp-flyspeck-tame/`、`lean/Kepler/`、`docs/` | 只有噪声：`DAKEFCC`（`tame/tame_list.hl:9360` 的 `iso_restricted` 别名）、`trig3.hl` 与 `.nb` 里的零散串。**无 fcc/hcp 图对象、无取等陈述** → §1/§8 `MISSING` |
| `quad_cluster` / `QuadCluster` | `reference/flyspeck/text_formalization/nonlinear/`、`lean/Kepler/` | HOL 只有**构造子** `Quad_cluster of float`（`types.hl:36`，语义 `:138-140`）；**Lean 零命中**（整个 `tag`/`Ineq` 记录类型都不存在）→ §7 差异 3、§8 `MISSING` |
| `G_pent` / 「pent graph」/ pent 专门论证 | `reference/flyspeck/text_formalization/local/pent_hex.hl`、`tame/`、`lean/Kepler/` | `pent_hex.hl` 是「Terminal Pent and Hex cases」（主估计终端情形），不是 §8 的 `G_pent`；`PentData`（`ArchiveData/Pent.lean`）只是 archive 的一段。→ §8 `NA` |
| `τ_R` / `σ_R`（书里的记号） | `lean/Kepler/`（`tauV`/`sigma`/`tauR`/`sigmaR`）、`reference/flyspeck/` | 没有叫 `σ_R`/`τ_R` 的对象。按**角色**最近的：`tauVEF`（HOL `tame_defs.hl:274`）/ `tauVEF_p2`（`LocalAuto2.lean:369`）与 `taum`（`sphere.hl:215`）/ `SphereKit.lean:171`。→ 按角色映射，标 `UNRESOLVED`（无逐字对应） |
| `tauV`（`sphere.hl:219`）的 Lean 逐字副本 | `lean/Kepler/`（`\btauV\b`） | **零命中**（只有 `tauVEF`/`tauVEF_p2` 命中子串）。`sphere.hl:219` 的 `tauV` 未逐字移植。→ `UNRESOLVED` |
| `A(v)`（校正量作为具名函数） | HOL + Lean | 没有叫 `A` 的对象；HOL 用 `G`（`UPFZBZM.hl:58-64` 的 `G = λu. −vol + 8mm1 − 8mm2·Σlmfun`），我们用同一个显式 λ（`PackingAuto19.lean:600-602`）。→ 映射成立，但不是「同名对象」 |
| `pt`-型「最优性/取等」定理 | `lean/Kepler/`（`attains`/`equality`/`optimal`）、`docs/` | 根的陈述只有 `≤`；**无取等/最优性定理** → §1 `MISSING` |
| `saturated` 的 Lean 侧「原版语义」 | `Statement.lean`、`PackingAuto2.lean`、`PackingJGXZYGW.lean` | `saturated` 有多个副本（`Statement` / `PackingAuto2` / `PackingJGXZYGW:611` 内联 `∀ x, ∃ y ∈ S, dist x y < 2`）。不是缺口，但引用时要指明副本 |
| `WTEMDTA`（分类定理本体） | HOL + Lean | HOL 明写 skipped（`tame_concl.hl:26`）；Lean 侧**无此名**，对应物是 `Graphs/TameClassification.lean:23`（已证，走 native_decide）。→ 映射成立但要注明「HOL 没证、我们证了」 |
| 最终入口 `Proof.lean` / `Main.lean` | `lean/Kepler/` | 不存在；唯一端到端入口是 `Kepler/Final.lean`。仅供读者定位 |
