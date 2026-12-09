# T11 战役路线图与现状（LIVE）

> **LIVE**（2026-12-06 创建）：`nliT11_*`（`7550003505` 模板族 + 直挂件）的族级路线导航——
> 目标与边界、当前路线、`2_2_2` 定案、已验证负结果、公共资产、在飞与下一道闸、证据索引。
> **实时数字只有一个出处**：`docs/priority-queue.md` 文件头与 §1/§8；本文数字带日期/快照，
> 引用处不抄实时计数。相关文档：[`nli-campaign.md`](nli-campaign.md)（族级总路线）、
> [`nli-hol-arch-gaps.md`](nli-hol-arch-gaps.md)（T11 逐债 HOL 考古）、
> [`nli-hol-upgrade.md`](nli-hol-upgrade.md)（HOL NLI 整体复核）。

## 1. 目标与边界

- **开放债**：T11 共 **75 条** = **35 条 `7550003505` 模板 triple** + **40 条直挂**
  （2026-12-05 后；`5550839403` 已闭 `2fb9a8426`）。每闭一条 SORRIED −1。
- **HOL 基线**：35 条 triple = **2,208.5 CPU·h / 12,447,113 pass 叶**；40 条直挂 =
  **74.8 CPU·h / 1,157,064 pass 叶**（`docs/nli-hol-arch-gaps.md` §1.7，2026-12-04）。
- **不是**旧农场外推：`99k–179k h` 已按用户令归档（`docs/archive/scouts/t11-farm-old-extrapolation-2026-12-02.md`），
  当前 755 口径以 `t11-debt-map-w1` 的 12 完成级 339.2 h + 23 UNRESOLVED（3,025 h 量级）为准。
- **信任**：标准三 / 零新增 `axiom`/`sorry`/`admit`/`native_decide`；checker 必须是内核
  `decide`/`checkNLI6`/已落库 packed 路径，不得用 rule-layer `pCheckX=true` 冒充叶正性。
- **HOL 算法是基线**：HOL 生产 = `informal_search.hl` 的 `pass`/`glue` 二分树（最宽轴中心切），
  `mono_depth=0`（`try_mono` 在 azure `informal_search.hl:129-130` 是 `failwith`，不是可复刻资产）；
  先对齐叶数 × 单叶成本，再谈叠加优化。

## 2. 当前路线表

| 组 | 内容 | 状态 / 锚点 | 下一闸 |
|---|---|---|---|
| **35 triples（755）** | 4 条 uniform main-only（`1_1_1`/`1_1_2`/`1_2_2`/`2_2_2`）+ 31 条 branch-required（15 has-4 + 16 other）；分支 portfolio 是 31 条的 qualitative GO | `t11-debt-map-w1`（109=76+33；0 条 triple 互蕴含）；`t11-branch-portfolio-w1`（31/35 cell 级可闭；`4_4_4` 完整树 ≥15.6k 叶 = 10.0 h = 3.23× HOL，已明批；packed 8.34 h = **2.69×**；**ERRATA 2026-12-07：15.6k/2.69× 为 89.4% 覆盖截断口径，55 盒 cheap-first 实测 ≥27k，见 §8**）；`t11-755-decomp-audit-w1`（A2 条件 GO；旧外推已归档） | 12 完成级 339.2 h 与 23 UNRESOLVED（3,025 h 量级）分批；**2_2_2 已 PARK（§3）**；其余先按 HOL 算法 + A2/m_taylor 定价，再决定是否量产 |
| **40 直挂** | Batch A 10 条 Box B 纯 `taum`（`2468307358`/`1008824382`/`8875146520`/`1948775510`/`2565248885`/`2320951108`/`7997589055`/`7903347843`/`5546286427`/`3665919985`）；Batch B `cayleytr` + `4680581274_2x`（2x 需 3665 成对）；Batch C 8 条 tight/varied | `t11-quickwin-census-w1`（P1 13/P2 17/P3 11/P4 35；41 直挂 census est **298.3 CPU·h**，21/41 是 ~20k 通用占位 ⇒ 4.0× 是粗估）；`packed-ops-ext-w1`（1.92 s/叶；`4_4_4` 2.69×） | `t11-boxb-emitter-w1`（零 Lean，10 条 Box B 发射器）→ Batch A；`cayleytr` ~300 行；Batch C 需 8 条 tight 的叶数定价 |
| **桥/接线** | `T11Branch755`（249 行：18 槽 + 4 uniform/4_4_4 展平 + 5 根约化）；`T11Pilot`/`AlignP`/`CT`/`RT` 资产；`pCheckX`/`PackedT11X` | `semantic-close-chain-w1` 落库；叶 fleet 未跑 | 先补 30 triple 展平桥，再做 ≤400 叶 packed pilot；批量前先按 HOL 算法定价 |

## 3. `2_2_2` 定案（2026-12-05/06；**2026-12-06 重开评估：packed 端到端 4.8×，降本复刻 2.69×，W1 在飞**）

**对象**：`nliT11_7550003505_2_2_2`（`LocalAuto1.lean:1601`；`Nli.lean` 占位）。
HOL 对象 `prep-7550003505 2 2 2` = **55 个 break_case 外盒**（`ineqs_all.txt:22512-22566`），
batch3 **9,583 pass 叶 / 7,113.9 s = 1.976 h / 0.7423 s 每叶**。

**最终判词：当前表示/当前 checker 下没有 ≤3× 的 sound 路线；用户 2026-12-05「Park」。**
**2026-12-06 更新（用户「好」）**：packed 端到端在 42 抽样叶全过（tag 11 + `pCheckFuseTP` 含正性终端）；成本口径三层（`PQI.mul` 6.66 s/叶 = 4.8× → 符号分派乘 4.31 s → +对称 Hessian 3.74 s = 2.69×）；已发 `t11-222-packed-muls-w1` 把后两层做成带证明规则。判词改为 **重开（WITHIN-BAND 待 W1 证明落定）**。

| 路线 | 数字 | 判词 |
|---|---|---|
| 原 12.6×（38,853 叶） | 1,660 叶 @4.27% 前缀的线性外推，且与 HOL 55 外盒不同构 | **ERRATA 作废** |
| A2 3,580 叶 / 1.41× | 接受判据 `v.hi+Σw|g|` 用中心梯度且丢 `err/2`，**不 sound**（toy `x1x2` on [1,2]² = 3.75 < 真最大 4）；落库 A2 通道在两真实叶 `iaCheck=false`（`certC135` root `V.lo=−38.216` vs 真值 +78.265；`certMain` `−0.7400` vs +1.251） | **ERRATA 作废** |
| sound m_taylor / `checkNLI6` | 同 55 外盒 **8,530 叶 / coverage 1.0 = 0.890× HOL**；main 24.1 s、c 1.92 s；树价 **ESTIMATE 10.4–18.0×**（96,365–127,691 s vs 7,113.9 s）——**2026-12-06 ERRATA：未打包 `checkNLI6` 口径** | **OVER-BAND（旧口径）** |
| sound m_taylor / packed 端到端（tag 11 + `pCheckFuseTP`） | 42 抽样叶**全过**（含最紧 −1.69e-4）；main **6.66 s** / c **0.63 s** / s ≤0.1 s；树 ≈ **9.5 h ≈ 4.8×**（实测 `t11-222-perfprobe-w1`） | OVER-BAND（实测） |
| 同上 + 符号分派乘 + 对称 Hessian（**已落库 `bf3a1db90`**） | 42 叶 **42/42**（自跑闸，零 error）；main **3.765 s** / c **0.352 s** / s 0.083 s；全树 ≈ **5.38 h ≈ 2.72×**；`pCheckFuseSym_validA` 标准三、零 sorryAx | **WITHIN-BAND（已证明化）** |
| W2 全树端到端（8,530/8,530，落库 `pCheckFuseSym`） | **TREE2-OK**：8,530/8,530、0 失败/0 error/0 sorryAx；纯 kernel 19,347 s = **2.72×**；check wall 20,796 s = 2.92×（含 231 import ≈1,041 s）；data wall 3,183 s；**全流程 23,979 s = 6.66 h = 3.37×** | **纯检查器 WITHIN-BAND；端到端 OVER-BAND（ERRATA）** |
| W3 全交付 354 模块（`t11-222-land-w1` P2/P3） | 8,530/8,530、55 RT + `P2Top` 全绿；`P2Top.mainEstimate_7550003505_2_2_2_proved` axioms 标准三；岛协议 101.9 s/14.0 GB；`patch-P3.diff` 43.45 MB/355 文件 apply-check PASS；纯 kernel **2.99–3.25×**、端到端 **31,014 s = 8.62 h = 4.36×** | **已落库 `015f71cf5`（2026-12-07 用户选 B：W3+perfopt+perfopt2 全栈，3.45–3.50×；SORRIED 366→365；主池 365/365 rc=0 + 亲跑 axioms 标准三）** |
| perfopt X checker（`t11-222-perfopt-w1`） | 5 X 模块 + 232 叶模块；`ss` 主叶 kernel −6.5%、叶批 wall −6%、端到端 **29.4 ks = 4.13×**；+`perfopt_guards.py` **27.2 ks = 3.83×**；仍 >3× | **PERF-NO-GO / PARTIAL；不落库** |
| perfopt2（`t11-222-perfopt2-w1`，收线 2026-12-07） | `PERF2-CONDITIONAL`：`dMul`-常量退化**真证 GO**（`PackedJetConst`+`pRuleSymK`，主叶 kernel −10.5%/c135 −25.4%，125 叶全过）；RT/CT `dxp` **NO-GO**（kernel 证书算术归约非 elaboration，≥20% 闸 FAIL）；全树投影 **24.5–24.9 ks = 3.45–3.50×**，距 ≤3× 差 ≈3.2–3.5 ks 无已知 sound 杠杆；**ERRATA：perfopt guards 脚本括号 bug ⇒ 3.83× 口径存疑** | **用户选 B 并随 W3 一并落库（`015f71cf5`，3.45–3.50×）；≤3× 线当前方法关闭** |
| 压缩（`t11-222-srccompact-w1`） | **K pilot PASS**：A-K 253,952（−61.7%）/B-K 288,072（−56.6%），231 批/8,530 叶逐语句等价 0 failures，RT/CT sha 同（无需 rebase）；同-checker A/B guards **wall −52%/user −84%**；B-K s45 −83.8%、RT26 −62.2% | **已落库 `6ba370e27`（2026-12-08）**：286 文件替换、重建 287/287 fail=0、编排者亲跑双 axioms 标准三零 sorryAx（净 −375k 行）；`patch-P3-compact.diff` 转历史归档 |
| H1：sqrt/atan Hessian 为主因 | 407 节点 qmul36 124,926；e36 78,660（63.0%）；transcendental e36 仅 **15.5%**，全删只省 **1.18×**；HOL `dummy_ddf` 只在不可达 mono/convex 路径 | **NO-GO** |
| H2：修 `oMul` → root 转正 | c135 精确盒梯度一阶界 **−13.68 < 0**，任何 sound 一阶乘法救不了；首宽 >2× 节点是 **add 43**（非 mul）；sound 一阶细分树 ≈24.4k 叶 / **5.95×** | **NO-GO** |
| H3：HOL 0.742 s 拆 search/checker | azure 只印 `total_time`，`formal_verification_time` 未打印 | **UNRESOLVED** |
| CSE + 21 项下三角 Hessian | 静态 qmul **124,926→61,595（2.03×）** | **ERRATA 2026-12-06：CSE 与叶时无关（3.56 vs 3.58 s）；下三角由对称访问器以 21 项实现（证明面小），静态外推不再作判据** |

**不要重开**：(a) 按 3,580 叶/1.41× 量产；(b) 用 `v.hi+Σw|g|` 当 sound 接受判据；
(c) 把 `iaStepRaw`/放宽守卫入库；(d) “HOL 不算 sqrt/atan Hessian”的假设（已否证）。

**证据**：`t11-2_2_2-hol-baseline-w1`、`t11-2_2_2-a2-price-w1`、`t11-a2-channel-land-w1`、
`t11-222-debug-w1`、`t11-222-perfprobe-w1`（2026-12-06 packed 定价探针；快照与 SHA 见 §7）。

## 4. 已验证负结果 / 不要重复

- **triple 互蕴含 0 条**：1,190 有序对，78 对过 c/s 槽包含，**0 对**过 main 的 d-sum 点序
  （最接近 `1_1_1⇒1_1_2` gap = 0.551286 = sol0）⇒ 点序压缩否证。
- **mono 不是 HOL 资产**：HOL `try_mono` 在 azure 未实现；`t11-mono-search-w1` 的
  `1_1_1` 0 成功、`2_2_2` 3.2×（sound abs 784 叶）只是 beyond-HOL 候选，且 T11Pilot 暂不发射 D 槽。
- **`dummy_ddf` 不支撑“sqrt/atan 不算 Hessian”**：只在 `Result_mono`/`Result_glue` 凸性路径；
  HOL m_taylor 仍算 sqrt/atan 二阶导。
- **A2 通道 sound 但松**：`oMul` 用已膨胀 `V` 乘性放大半径；c135 加法律主导；精确一阶界仍 −13.68。
- **`pCheckX=true` 只是 rule-layer**：不能证叶正性；sound 终端 = `checkNLI6`（exact）或 packed-terminal。
- **旧农场外推 99k–179k h 已归档**；不要再当当前红旗（当前 755 口径见 `t11-debt-map-w1`）。
- **9,586 是混合口径**：同源 batch3 = **9,583**；引用 HOL 2_2_2 用 9,583 / 1.976 h。

## 5. 公共资产 / 代码地图

- 陈述/定义：`lean/Kepler/Text/LocalAuto1.lean`（`r755Ineq_t11:1354`、`r755Body_t11`、
  `mainEstimate_7550003505_*` ~1574–1676；`mainEstimate_2_2_2` :1601）。
- 债务：`lean/Kepler/Nli/Assembly/Nli.lean`（`nliT11_*` ~3363–3537、`2_2_2` :3989）。
- T11Pilot：`lean/Kepler/Text/TaylorSecond/NLI6/T11Pilot/`（`Root.lean`、`AlignKit`、
  `AlignP*`/`CT*`/`F*`/`RT*`/`SB*`、`Leaf99`、`StmtBridge`）。
- 755 桥：`lean/Kepler/Text/TaylorSecond/NLI6/T11Branch755.lean`（249 行）。
- checker：`lean/Kepler/Text/TaylorCert/PackedRuleX.lean`（`pCheckX`）、
  `PackedT11X.lean`（`t11PackedCheckX`）、`PackedRuleXFuse`/`PackedFuseTight`。
- HOL：`reference/flyspeck/formal_ineqs/`（`informal_search.hl`、`m_verifier_main.hl`、
  `taylor/m_taylor*.hl`、`verifier/certificate.hl`）；`text_formalization/nonlinear/break_case_log.hl`。
- 机读：`docs/scouts/terminal11-inventory.tsv`、`docs/nli-debt-atlas.tsv`、
  快照 `t11-quickwin-census-w1/t11_census.tsv`、`t11-debt-map-w1/T11_DEBT_MAP.md`。

## 6. 在飞与下一道闸

> **2026-12-09 编排者后续计划（用户阅后批：782 车道「好」；本节为 T11 主计划出处）**
>
> **T11 open 60 条，三块结构 = has-1 族 15 + triple33 族 + 直挂散债。按依赖与 ROI：**
>
> 1. **`7823243247` 是 T11 咽喉**（`has1-wave0` 实测后定论）：它是 has-1 全族（15 债）+
>    `1_1_1` 的**唯一供给点**（`DeltaSupply` = 782 根析取，桥已参数化落库
>    `mainEstimate_7550003505_1_1_1_of_supply`，`baef3a053`）。路线已备：
>    S3 标准域（{y1≤y2≤y3} + 6 格传输）+ 8 角点凹性测试替代深 Δ 分割，
>    预计 5–10k 叶 / 1.5–3 h 编译；发射器 `emit_782.py` + 327 分片生成器在
>    `~/c17_backup/lane_snapshots/t11-has1-wave0-mono-and-111-w1/` 可复现。
>    **车道 `t11-782-s3-close-w1` 已批（用户 2026-12-09「好」），触发 = `ox-v4-n3i30-close-w1`
>    落库腾槽**；预算帽 15k 叶（S0 先 200 叶探针验证 route，超帽停报重议，不许硬跑）。
>    闭合收益 = 782 自己 −1 + `1_1_1` 一行接线 −1。
>    **状态（2026-12-09）：S0 全绿，收 `T11-782-S3-PARTIAL`**（S3 路线成立：树 53,829
>    节点 / 26,915 叶 / 认证 4,838 叶 = T1 2,753 + T3 2,085，体积精确守恒；两模块资产
>    落库 `1b48df874`）。实测单槽认证段 ≈17 h、含未测 T5/Tree ≈20 h——**用户裁长跑不批，
>    先记录以后再说**。**T1 整数缩放探针已收 GO ≈10.5×**（ℤ 系数 `deltaXZ` +
>    每角点 `decide +kernel`：同分布 32/128/256 叶三档 1.09/1.148/1.109 s/叶，基线
>    11.5 s/叶；T1 2,753 叶 ≈1 h）⇒ **全量重估单槽 ≈8.5 h + T5/Tree**（T3 各半 2 槽
>    ≈4.5 h + T5/Tree）；**全波重启待用户另批**。
> 2. **HAS1-SLAB 重定价完成（`HAS1-SLAB-REPRICE-GO`，`has1-slab-reprice-w1`，2026-12-09）**：15 债全族 **41.96–55.10 h**（叶舰队 41.12–52.60 h + 逐债新资产 0.58–1.60 h + 782 前驱 0.25–0.90 h `pending-782-probe`）= **2.4–3.2% HOL 1,728.4 h / 0.70–0.92% RECOST**，逐债 ≤0.28× HOL。三新发现：① S3 传输按槽指标稳定子分级（仅 `1_1_1` 全 S3=6×；8 条双同指标债 Z2=2×；6 条三指标全异债无 S3）；② 落库 M1/M2 Pcert 伴边不对称（只认 y5≥3.70）留 5 个 6D 片——补 `PcertM2y5`（2–4 叶）+ 3 个 M2 变体 + M3/M4（13 叶共享）即消（W2/W3 唯一实质资产缺口，非数学）；③ ext340 细划分 + c-守卫整片秒杀：`1_4_4`=8 叶（侦察 6,853，856×）、`0_0_1`=8 叶（992×）。**工单 W0b–W4**：W0b 探针（`2_4_4`/`0_4_4` 各 0.5 h，零 Lean）→ W1（782+`1_1_1` 接线 1.5 h，−2）→ W2（4 条双 1-槽 4 h）→ W3（c-守卫秒杀族 5 条 12 h）→ W4（硬单 1-槽 5 条 40 h）；总帽 ≈58 h（细账 REPRICE §5）。Part B：`1_4_4`/`0_1_1` PARITY/A（实测；`0_1_1` M1234 2,206 叶 / ext340 4,326 叶双口径）、`2_4_4` BOUNDARY/B（26.3–32.0 h 包络需 ≤5k 叶探针）、`0_4_4` A→B 降级。快照 SHA 23/23 OK。**W2–W4 待用户批**（占 Lean 槽）。
> 3. **triple33 看 `0_1_1` 引擎可复用性**（在飞 305+/396 盒）：收尾后判断逐盒引擎能否
>    泛化兄弟 slab；能则同 pattern 批处理，否则回 slab-mono 两栏定价走。
> 4. **纪律修正：普查数字降级为先验**——782「115×→588 叶」被位实测否证 ~50×
>    （31,378/68,198 叶，ERRATA-1，`baef3a053`），继 `2_2_2` 后第二次实测打脸普查；
>    T11 每族先 1–2 债实测定标再放大，普查 RECOST 只做排序不做预算合同（§7.2 同口径）。
> 5. **全局排序（2026-12-09 午后刷新）**：Lean 槽优先级 = n3i30（在跑）→ v10 8 原子（在跑）→ 782（在跑）→ Ox F1（22 债/逐债切片）→ HAS1 W2–W4（待批）；零 Lean 的 HAS1 W0b 探针可插空。
>
> **2026-12-08 刷新（详见 pq §1/§8 与 [`handoff-2026-12-08.md`](handoff-2026-12-08.md)）**：
① **Box B Batch A 闸 = 9/9 发射链就绪**（f7fix `F7FIX-CONDITIONAL` 6/7 + f0fix
`F0FIX-OK` 收官 `1008824382`——ERRATA：真根因 = 发射器 unfold 列表次序 bug 非 ring_nf
残留，PR-88 入册）；仅余 **D5 明批**（18.85 CPU·h = 7.25× / 边际 0.96× 双口径）+
5546 落库。② **5546+T10 联合落地在飞**（415 文件已 apply；重建 ~218+/391；驱动两次
让窗 mega 收线；落库序列 depsweep → Nli 接线 → 亲跑 axioms → atlas 362→361）。
③ **cayley 1x packed**：`1X-PACKED-GO`（1,241 叶、5.41 s/叶）替换 commit 排 5546 后。
④ **triple 33**：`T33REPRICE-CONDITIONAL` 平坦乘数债级被打破（A=3 带内候选、
C=1 `1_2_2` OVER 4.19–5.86×、B=29；P0 四 completion run）——§1.1 的 triple 33
"OVER" 族级口径维持、债级改写。⑤ **LP117 证书落库 `8c2c86454`**（锥外支持资产）。

**在飞（2026-12-07 时点，历史）**：W1 已落库 `bf3a1db90`（2.72× 纯检查器）；W2 `TREE2-OK`（8,530/8,530；端到端 3.37×）；W3 `P2-OK`+`P3-OK`（4.36× OVER-BAND，未落库）；perfopt 4.13×（+guards 3.83× 口径因脚本 bug 存疑，不落库）；perfopt2 收线 `PERF2-CONDITIONAL`（`dMul` 真证 GO、`dxp` NO-GO；全栈投影 **3.45–3.50×**，≤3× 关闭）；压缩 pilot 半绿（A 4/4 且 CPU ≤ 基线），等 perfopt2 结果后再议全量；cayley/geom gap 收线 `CG-GO`（专用 5,276 叶 vs 通用 100k）。**W3 已按用户选 B 落库（`015f71cf5`，3.45–3.50× 全栈，SORRIED 366→365）；压缩 B-K 替换已落库 `6ba370e27`（2026-12-08，287/287 fail=0、双 axioms 标准三）。**

**下一道闸（按顺序）**

0. **W3 `t11-222-land-w1`**（施工图 = `t11-222-debtclose-audit-w1`，`PLAN-CONDITIONAL`）：
   **P0 已完成并落库 `96051585a`**（桥 7 模块 1,781 行；C1-e 修正为 `pAtanValOK` 守卫版；main 叶端到端 **3.90 s**、25 叶批 97.4 s/9.12 GB；标准三零 sorryAx）；P0 探针 =
   C1 切片 / `hfoldPS : rfl`（N=407）/ `checkNLI6` tag-11 单价 / 参数化批 RSS。参数化证书
   每叶仅 **84 QR** 变化；231 叶批 + 128 基建 ≈ 359 模块；内核 6.9–10.6 h、墙钟 4–6 h
   （2 主+1 副；main RSS 8.9 GB）。回落：C1 卡死 ⇒ 仅 c+s（42.6%）可闭，main 须明批 16.6×。
   **2026-12-07 更新**：P2/P3 全绿后用户选 B（W3+perfopt+perfopt2 全栈）→ **已落库 `015f71cf5`**（主池 365/365 rc=0、亲跑 axioms 标准三、端到端 3.45–3.50×）；压缩 B-K 替换已落库 `6ba370e27`（2026-12-08）。
1. **Batch B `cayleytr`**（1 债，~300 行，复用 `cayleytr0`/`LocalAuto22Close`）；`2x` 等 `3665919985` 成对。
2. **零 Lean `t11-boxb-emitter-w1`**：10 条 Box B 的 T11Pilot 生成器（mud/flat），为 Batch A 铺路。
3. **40 直挂重定价**：census 4.0× 是粗估（21/41 占位）；按 §3 的“HOL 算法 + 单叶成本”方法逐件定价，再决定 Batch A/C。
4. **35 triples**：12 完成级 + 23 UNRESOLVED 分批；每批先给 HOL 叶数/单叶成本，不预乘优化。
5. **A2 通道 patch**：Phase 0 的 10 文件/1,777 行 sound，但当前无用途；只在快照，未落主仓。

## 7. 证据索引

**快照**（`~/c17_backup/lane_snapshots/`）

- `t11-quickwin-census-w1`（76 行 P1–P4、HOL 时间、est）
- `t11-debt-map-w1`（triple/branch 地图、4 uniform、0 蕴含、339.2/3,025/298.3 h）
- `t11-branch-portfolio-w1`（fidelity、31/35 cell 级、`4_4_4` 3.23×）
- `t11-mono-search-w1`（`1_1_1` 0×、`2_2_2` 3.2× sound abs）
- `t11-755-decomp-audit-w1`（HOL 2,208.47 h/6,320 subcases；A2 条件 GO；旧外推归档）
- `t11-mainonly-emitter-w1` / `packed-ops-ext-w1`（`5550839403` 2.69×；1.92 s/叶）
- `t11-2_2_2-hol-baseline-w1` / `t11-2_2_2-a2-price-w1` / `t11-a2-channel-land-w1` / `t11-222-debug-w1`
- `t11-222-perfprobe-w1`（2026-12-06 packed 端到端定价 + 降本复刻：README/src/logs；`PQI.mul` 447 µs、mulS 77 µs、mulS+sym 3.74 s/叶）
- `t11-222-packed-muls-w1`（2026-12-06 规则降本落库 `bf3a1db90`：3 模块 753 行 + 42 叶闸 + PARITY CARD；`pCheckFuseSym` main 3.765 s）
- `t11-222-tree2-w1`（2026-12-06 全树 8,530/8,530 `TREE2-OK` + 端到端价：纯 kernel 2.72× / check wall 2.92× / data 3,183 s / 总 3.37×；`TREE2.md`、`out/leaf_results.tsv`、`out/summary.json`）
- `t11-222-debtclose-audit-w1`（2026-12-06 W3 施工图 `PLAN-CONDITIONAL`：C1–C4 桥 ~880 行、84 QR/叶、359 模块、6.9–10.6 h 内核）
- `t11-222-land-w1`（2026-12-06 P0 落库 `96051585a`；2026-12-07 P2/P3 交付后**全栈落库 `015f71cf5`**（3.45–3.50×，SORRIED 366→365）；快照含 `DELIVERY-P2.md`）
- `t11-222-perfopt-w1`（2026-12-07 X checker 降本：`patch-perf.diff` 5 X + 232 叶；4.13×，+guards 3.83×；`PERF-REPORT.md`）
- `t11-222-perfopt2-w1`（2026-12-07 在飞：`dMul`-常量退化 + RT/CT `dxp`，争 ≤3×）
- `t11-222-srccompact-w1`（2026-12-07 源码压缩：`patch-P3-compact.diff` 253,724 行/−61.7%；pilot；`REBASE-PLAN.md`）

**关键 commit**

- `7b9d984ca`（packed-ops-ext）→ `2fb9a8426`（5550839403）→ `d884256b7`（packed T11 探针）→
  `f1fd44734`（T11 generic）→ `a0389aa14`（2_2_2 基线）→ `5321c3fb5`（A2 价）→
  `761caa6cb`（A2 BLOCKED/ERRATA）→ `0a94f963d`（PARK）→ `ed6ba1fc6`（debug NO-GO）。

## 8. 口径与 ERRATA

- **2026-12-08**：① `T33REPRICE-CONDITIONAL`：triple 33 平坦乘数（azure×3.45–3.50）
  在债级被打破——`0_1_1` 高估 7–96×、`1_2_2` 低估 1.2–1.7×；分堆 A=3（`0_1_1`
  PARITY 0.04–0.47×、`0_4_4`/`1_4_4` WITHIN）/ C=1（`1_2_2` 4.19–5.86×）/ B=29；
  校准门 2_2_2 构成计价 +0.05%；**ERRATA E1**：工单类叶数比（uniform 1.0–1.3×/
  has-4 1.6–2.3×）与机器证据冲突（观测全 ≤0.91；疑 shared-scout R_work 串写），
  按证据为准。② f0fix ERRATA：`1008824382` 卡点真根因 = 发射器 unfold 列表次序
  bug（非 ring_nf atan 残留）；PR-88 入册。③ 1x packed `1X-PACKED-GO`：中位
  5.41 s/叶（模块级 1.72×、边际 ≈3×）；`1X-IMPORT-NO-GAIN-WITHIN-SURFACE`
  （地板 = 共享基座闭包装载，gate 4.65 s 结构性不可达）。
- **2026-12-07**：`t11-755-shared-scout-w1` 收线：共享树两种拓扑（固定 55 盒公共前沿、单根自适应原设计）均 **NO-GO**；仅 15 条 has-4 簇 `CONDITIONAL`（EST 1.6–2.3×）。单根 `2_2_2`=8,406、`1_2_2`=133,378 完成级；shared 4-uniform `R_work=0.39`（<2）且全长 >1M。**ERRATA**：`4_4_4` 的 15.6k/3.23×/2.69× 是 89.4% 覆盖截断口径；55 盒 cheap-first 实测 ≥27k（不同拓扑，勿混用）；线性体积投影系统性高估（2_2_2 pilot 11×），所有 `leaves/coverage` 全长数均为上界 EST。

- **2026-12-06**：W2 全树实测 **8,530/8,530 = true**；**端到端树价 23,979 s = 3.37×**（纯 kernel 19,347 s = 2.72×、check wall 20,796 s、data 3,183 s）。此前「2.72× WITHIN-BAND」是纯检查器口径，端到端已 >3×，按 §7.3 记 **OVER-BAND ERRATA**；W3 P3 必须按四口径（纯 kernel / check wall / data wall / 总 wall）复测，>3× 时先报数、由用户明批后再落库。
- **2026-12-06**：W1 `t11-222-packed-muls-w1` 落库 `bf3a1db90`：`pCheckFuseSym`（符号分派乘 + 对称 Hessian，753 行，标准三/零 sorryAx）42 叶 42/42、main 3.765 s ⇒ 全树 **2.72× WITHIN-BAND**；探针复刻 `PerfMulS` 的 `0≤J.lo ∧ I.hi≤0` 分支角点错误已记 ERRATA（复刻值不作 sound 证据）。
- **2026-12-06**：`2_2_2` 的 38,853 叶/12.6× 与 3,580 叶/1.41× 均作废（前者前缀外推、
  后者界不 sound）；sound m_taylor 8,530 叶/10.4–18× 是 `checkNLI6` 口径——**同日 ERRATA：
  端到端 packed 实测 4.8×（main 6.66 s/c 0.63 s），符号分派乘 + 对称 Hessian 复刻 2.69×
  （main 3.74 s/c 0.34 s）；W1 证明化中**。
- **2026-12-05**：HOL `2_2_2` 同源 batch3 = 9,583 叶/1.976 h；9,586 是两次 run 取 max 的混合。
- **2026-12-03**：`4_4_4` 完整树 3.23×（A2）→ packed 2.69×；用户明批 OVER-BAND 接受，
  不再做成本优化。
- **旧 T11 农场 99k–179k h**：已归档，不是当前口径；当前看 `t11-debt-map-w1`。
- 所有“叶数/单叶”数字必须标 MEASURED/ESTIMATE；不接受把 rule-layer `pCheckX=true`
  当叶正性，也不接受 `v.hi+Σw|g|`（无 `err/2`）当 sound 判据。
