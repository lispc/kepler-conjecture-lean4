# LP 战役路线图与现状（LIVE）

> **LIVE**（2026-12-05 创建）：`hLP` / LP 证书链的族级路线导航——目标与边界、
> 当前路线、实测账本、已验证负结果、公共资产、在飞与下一道闸、证据索引。
> **实时数字只有一个出处**：`docs/priority-queue.md` 文件头与 §1/§3/§8；
> 本文数字带日期/快照，引用处不抄实时计数。
> 相关文档：[`nli-campaign.md`](nli-campaign.md)（族级总路线）、
> [`nli-hol-arch-gaps.md`](nli-hol-arch-gaps.md)（LP117 与 Lean 缺口）、
> [`wrapup/INTERFACES-LP.md`](wrapup/INTERFACES-LP.md)（收工接口）。

## 1. 目标与边界

- **hLP** = `Kepler.Assembly.lpArchiveCertificatesDebt`
  （`lean/Kepler/Assembly.lean:222`，当前 `sorry`）。闭合它 = SORRIED **−1**
  （历史锚 367→366；**2026-12-10 实时账见 pq 文件头 = 297**，本数只作里程碑引用）。
- **记录规模**：**43,078 终端 = 42,889 bound + 189 infeasible**；19,715 张 tame 图
  （root 19,237 + 多终端 478）；源 = `reference/flyspeck/formal_lp/glpk/binary`
  的 39+1 个 `.dat`。189 infeasible 已闭（`LPLeafInfeas00` 另支）。
- **不是 LP117**：`nliLp_*` 的 **117 条 open**（3,428 语句、6,800,018 pass 叶、
  HOL ≈**1,136.5 CPU·h**）是 **NLI 债**，不由 hLP 自动关闭；
  见 `docs/nli-hol-arch-gaps.md:287,291,296,342`。
- **Kc/T11 联动（2026-12-10 更新）**：Kc 16 条 essential 中 **13 条 Q3 已闭**
  （`d0efab176`，no-hlpineq 管线，13/13 标准三零 sorryAx）；剩 3 条 Q4 等
  `3862621143 side`（LP #98），其中 2 条再等 p3 `4667071578`。
  `quad_nonlinear_v10` 实为 **17 个 id**（非 26），**11/11 残差（10 原子 + gate
  `3287695934`）已于 2026-12-09/10 全部落库**。T11 的 30 triple 展平 +
  ≤400 叶 packed pilot **不依赖 LP**，可并行。
- **信任**：标准三 / 零新增 `axiom`/`sorry`/`admit`/`native_decide`；
  hLP 的 checker 是内核 `decide`（`checkDualCMTF`），不新增信任类别。

## 2. 当前路线表

| 阶段 | 内容 | 状态 / 锚点 | 下一闸 |
|---|---|---|---|
| **0. 数据/checker** | `.dat` 直导 + sparse/packed checker + per-record `checkDualCMTF` | `lp-dat-fleet-w1` **42,889/42,889、fail=0、46.5 CPU·h user-only（53.0 user+sys）、零 sorryAx**；b2 **395,784 B/叶** vs A0 19,404,032（2.04%/49×）；快照 COMPLETE `f1da1724…` | 数据已就绪，不重跑 `.dat`/SoPlex |
| **1. pin/pinned** | 每条记录一个 `T<id>` pin：packed 三段、`dual_check`、`gamma_lt`、`pin`、`pinned : LpTerminalCertifiedPinned id` | `lp-m05-pin-fleet-w1` **完成**：**42,889/42,889**，fail=0（**72.35 CPU·h**、mean 6.07 s/条；源 1.40 GB / olean 3.64 GB）；LP Phase 2 已落库 `55a4a116e`（173 叶 + `LPAllBound`；编排者亲跑 5 条 axioms 标准三零 sorryAx） | 已过；pin 数据不入 git（`.gitignore` 挡 `T*.lean`）。**2026-12-10 用户拍板后续重构（`M-05 v2`，ADR-10）**：冲刺期不动现成池子；等 hLP 闭合 `lpArchiveCertificatesDebt` 落库后（或 4.36+ 升级窗口前），拆出零-Mathlib `Kepler/LP/CertCore.lean` + 合批为 173 文件（~250 条/文件、`noncomputable def` + 批量 `decide`，预计 ~15–22 CPU·h / 墙钟 ~2–3 h / `<1.2 GB` olean）一次替换 42,889 碎文件 |
| **2. 叶装配** | 173 个 `LPLeaf` chunk：`lpAll<Chunk>Pinned` 用 `⟨M05.pin⟩` 转发；`lpAll<Chunk>` 冻结桥 | `lp-hlp-pilot-w1` **`LP-PILOT-OK`**：22/22 片（5,500/42,889）RC=0；master `lpAllPilotPinned` 标准三/零 sorryAx；**无 checker 重展开**（片内 `decide|checkDualCMTF` 0）；4.807 s/3.651 MB 每片；173 片外推 **0.231 h wall / 0.132 CPU·h** | 全 173 片已实编并落库（`55a4a116e`，`LPAllBound` master；主池 173/173 rc=0） |
| **3. 覆盖桥** | `LPCoverBridge.lean`（296 行/7 定理）：`lpArchiveCertificates_of_cover`；两个显式前提 `LpGeoCore`（:251）+ `LpArchiveCertified`（:264） | 落库 `d9e410239`；**WAITING_M05 + WAITING_GEOCORE**；另缺全族语义与 ℝ 版逐终端链 | 供给两个前提后接 `lpArchiveCertificatesDebt` |
| **3a. `LpArchiveCertified`** | 四件：① ℝ 版 `checkDualCMTF` 弱对偶（ℚ 版 `ColMajor.lean:809`）；② 记录↔产物恒等（pin/manifest，`LPCert.lean` NEEDS ①）；③ 模型行→发射整数行（`LPRecipeG5Bridge.lean:201` `emitRow_valid` 的 ℝ 版）；④ 12 阈；加 W6Data 19,715 树 + 逐终端 `Farkas ⇒ TerminalRefuted`。**`lp-code-scope-w1` `LP-CODE-SCOPE-CONDITIONAL`**：`ModelSat` 79 族不够（bound 用 212、90.9% 终端含 out-of-Fam 行）⇒ 需内部 DEF-FIX `ModelSatX`（225 族）；pin 载荷可纯 Int `decide`（0.1–6 CPU·h）；13 文件/4,100–7,900 行/14–24 车道周 | **两条件**：DEF-FIX 批准 + Phase A payload ≤0.5 s 探针 | 第一枪 `lp-archivecert-phaseA-w1`（2026-12-07 收线+落库 `e1b880224`：五模块 rc=0、22/22 探针标准三；gate 实测 `GATE-EXCEEDED`，详见 pq）；并行 `lp-modelsatx-w1`（2–4 周） |
| **3b. `LpGeoCore`** | HOL `lp_ineqs_proofs` 3,162 + `lp_ineqs_proofs2` 1,396 + `lp_main_estimate` 2,179 行；Lean ESTIMATE **2,000–4,000 行**，可复用 legacy `LpSemantics` 1,377（含 `contraveningLpCond`）+ `TameLp` 10,980 + G5 1,316 + FamX 1,454 | WAITING_GEOCORE；`lp-code-scope-w1` 复核复用 | 与 3a 并行；scope 后拆 2–4 个可独立验收车道 |
| **4. 接线** | `lpArchiveCertificates_of_cover` → `lpArchiveCertificatesDebt`；hLP 闭合（SORRIED −1；历史锚 367→366） | 需 3a + 3b + 桥；**2026-12-10：M3/M2.5 路线已把 3a 拆成 `LpArchiveCertifiedR2`/`R2G` + `LpGeoCoreX`/`LpGeoCoreR2`，桥已落库** | 接线 + `#print axioms`；117 LP 子债仍属 NLI |
| **5. Kc** | `QuadIneqBridge` q3/q4 均值 + 16 essential；**v10 实为 17 id（残差 11/11 全闭）** | **13/16 已闭** `d0efab176`（Q3 no-hlpineq 管线，13/13 标准三）；Q4 3 行等 `3862621143 side` #98（2 条再等 p3 `4667071578`） | side/p3 LP 事实落库后接 Q4 3 行 |

### 2.1 2026-12-10 hLP 里程碑状态（实时数字以 pq §1/§8 为准）

| 里程碑 | 状态（2026-12-10） | 关键证据 / 落库 |
|---|---|---|
| **M0 侦察** | GO | 19,715 图 / 43,078 终端；19,237 单终端图 100% V1-infeasible |
| **M1 机制** | 完成 | `LpModelSatR2`/`TreeOKR2`/`treeWalkR2` + `LpGeoCoreR2`（`3f9c4a900`） |
| **M2 109 族** | **103/109 真证 + 6 债全部闭合或带守卫** | ineq118/tau5h/debt 模板 `aabc9111a`；tauB4h `baa2662ae`（Part02 `ineq_tau4_pro_tauVEF`）；perimZ `a8e8960f7`（Ptolemy）；crossdiag `99aeab287`（`LpCrossdiagGuardBridge` 446 行：5 条 HOL guard + `hlpineq` 055 r 形）；yapex `2e437f22d`+`9ff21665b`（`YapexGuardCore₂`：`hE`+`LpIneqs`+`CARD (face d2)=3`+2 条 apex-split） |
| **M2.5 462 face-only** | pins **4,167/4,181 = 99.67%**（4,082 + 85 repair）；树零公理；装配 S0 完成；**中心缺口 = split transport** | `patch_n1_pins.diff`（463 文件/110.3 MB/sha `be7a9d3d…`；**已落库 `71f78f341`**）；14 条 M-05 残差（6 budget + 8 deficit）；每图装配草案与 M4 对齐（`hlp-m25-assembly-s0-w1`）；`LpArchiveCertifiedR2G` 桥 `bf763ab50`；缺口 B2 `TreeOKR2F` 双轨 600–1,200 行 / 1–2 周 / M–H |
| **M3 19,237 单终端** | **S1-GO，全舰队未启动** | `gen_m3.py` + 3 试点（R1/R3/P0）rc=0 全标准三零 sorryAx；覆盖 19,237/19,237 全为 root97/`ineq106`/`ineq119-120`；fleet 形 **12.8 s CPU/记录 ⇒ 68.4 CPU·h / 23 h @3 槽**；全内核形 ≈350 s/rec ⇒ ≈1,870 CPU·h（不采用）；literal payload >13 min/rec **规模化 NO-GO** |
| **M4 切换** | 桥已落库，差本体与逐图证书 | M3 直接喂 `LpArchiveCertifiedR2`（`LpGeoCoreR2.lean:76`）→ `lpCoverBridgeR2` → `Assembly.lean:222` 一行；M2.5 用 `LpArchiveCertifiedR2G` + `LpGeoCoreX`；剩余 = `LpGeoCoreX` 本体、462 逐图 `TreeOKR2` 证书、一行切换 |

**bound 叶的统一路线（M05-REUSE，2026-12-10 关键发现）**：M05 全记录 bound pins
覆盖全部 **42,889** bound 终端（M2.5 4,181 + M3 19,237 + mixed 19,471），
全部 `G < 12D`（M3 max 11.99988），已编译沉没 **94.31 CPU·h**；bound 叶统一走
`TermBound.sound_real`（真实 `.dat` 记录需 `TermBound.sound_real_perm`，见 §8），
**不必消费 wave-1 reduced Farkas pins**（后者 objective=0、含 guard/diag 行，
需额外 Farkas 叶层 + `TermG`）。

**M3 启动前置（未启动）**：① G8——`dartStd4Box` 的 y5/y6 ≤ 2.52 半仍缺
（root `y5_hi/y6_hi` rhs=3；试点以 `hbox119/120` 前提携带）；② `hln` 顺序敏感
已由 `TermBound.sound_real_perm` 解决；③ 用户裁决 fleet 68.4 CPU·h；
④ pins 波资产落库（`patch_n1_pins.diff`，进行中）。

> **189 infeasible（`LPLeafInfeas00`）ERRATA（2026-12-08 `lp-infeas-scoping-w1`）**：189 条
> 自 `7ba6b5b7b`（2026-10-17）起**已内核真闭**（转发 `T<…>.rowCore/row_check`，0 sorry；
> `lpAllInfeas00` 标准三；dense 重编 3.1 CPU·h/4.52 GB olean，OVER-BAND ≈47×）。
> 真实剩余 = L1 记录 pin / L2 语义桥 / L3 全局接线（唯一消费者 `LPAll.lean` 在
> `lean/legacy/`）；路线 C（复用 TermX/farkasCheckSp 等）目标 **0.1–0.4 CPU·h WITHIN-BAND**，
> gate payload ≤0.5 s / sound ≤30 s（详见 pq §8 与快照 `lp-infeas-scoping-w1`）。

**成本账（2026-12-05 实测/审计，详见 §3）**：hLP **增量 88.133 CPU·h**
（pin 88.0 + assembly 0.132；2 lanes 44 h / 3 lanes 29 h wall）；
加已花 checker 53.0 + infeasible 3.1 + M-05 已跑 30.3 = **144.2 CPU·h**。
代码侧 **3,000–5,900 行 / 9–18 车道周**，另有 2 个 BLOCKED（§4）。

> **ERRATA（2026-12-08 `lp-recost-m05-actuals-w1` E-01/E-02）**：上段分解写错——
> 88.1 已含 30.3 sunk，「53.0+3.1+30.3+88.1」字面相加 =174.5；审计原表正确分解 =
> **86.4 sunk + 57.8 remaining = 144.2**（`LP-FULLCHAIN-AUDIT.md:114-120`）。
> M-05 完成态实测 **94.31 CPU·h（user+sys；72.35 是 Σuser）**，同口径 all-in =
> **150.54 不含 payload / 156.5–163.6 含 payload 6–13**；150 h 线越界属
> `PAUSE_COST`，非数学 NO-GO。全 15 条见
> `lp-recost-m05-actuals-w1/LP-RECOST-DELTA.md §4`。

## 3. 实测账本

| 项 | 数字 | 来源 / 日期 |
|---|---:|---|
| LP checker（42,889 bound） | **46.5 CPU·h user-only / 53.0 user+sys**；3.9 s/record；零 sorryAx | `lp-dat-fleet-w1` 2026-12-04；`docs/priority-queue.md` §8 |
| HOL 原版 LP | **43,078 个 / ≈15 h**（2.4 GHz，**不含对偶解生成**） | 2017 Forum Math. Pi §9 p.24；`docs/kepler-paper-review-zh.md` §3.5 |
| 比值 | **3.1× user-only / 3.5× user+sys**（3× 带边缘/略超） | 同上；口径必须写 user-only vs user+sys |
| b2 packed 单叶 | **395,784 B** vs A0 19,404,032 B = **2.04% / 49.0×** | `lp-packed-single-leaf-w2`（2026-11-19） |
| M-05 pin | **7.383 CPU·s/条**（14,750 条，fail=0）；全量 **88.0 CPU·h**；1.5 GB 源 / **3.9 GB olean** | M-05 在飞；`lp-fullchain-cost-audit-w1` 2026-12-05 |
| 叶装配 | 22/22 片 RC=0；**4.807 s / 3.651 MB** 每片；173 片外推 **0.132 CPU·h** | `lp-hlp-pilot-w1` `LP-PILOT-OK` 2026-12-05 |
| **hLP 总增量** | **88.133 CPU·h**（pin 88.0 + assembly 0.13） | 同上；2 lanes 44 h / 3 lanes 29 h wall |
| 含已花总账 | checker 53.0 + infeasible 3.1 + M-05 已跑 30.3 + 增量 88.1 = **144.2 CPU·h** | `lp-fullchain-cost-audit-w1` |
| 代码侧 | **4,100–7,900 行 / 14–24 车道周**（审计 3,000–5,900/9–18 偏乐观，差在 10 型 split + DEF-FIX/TermB）；2–3 lanes wall 8–15 周；payload 0.1–6 CPU·h | `lp-code-scope-w1` 2026-12-05 |
| LP117（另一债） | 117 open / 3,428 语句 / 6,800,018 pass 叶 / HOL ≈1,136.5 h | `docs/nli-hol-arch-gaps.md:287,296,342` |
| **M2.5 pins 波（462 face-only 图）** | 463 模块（462 Pins + PinNegCtl）**rc=0、0 fail**；16,902 CPU·s = **4.69 CPU·h**；mean 36.5 s；覆盖 **4,167/4,181 = 99.67%**；14 条 M-05 残差 | `hlp-m25-faceonly-w1` 2026-12-10（pq §1/§8；已落库 `71f78f341`） |
| **M3 fleet 形（S1 实测）** | **12.8 s CPU/记录 ⇒ 68.4 CPU·h / 23 h @3 槽**；全内核 `RecordFacts` ≈350 s/rec ⇒ ≈1,870 CPU·h（不采用）；literal payload 中位 >13 min/rec ⇒ **规模化 NO-GO** | `hlp-m25-m3-build-w1` 2026-12-10 |
| **M05 全记录 bound pins** | 覆盖全部 42,889 bound 终端（`G < 12D`）；已编译 94.31 CPU·h；bound 叶统一 `TermBound.sound_real`（+`sound_real_perm`） | `hlp-m25-assembly-s0-w1` 2026-12-10 |
| **Kc Q3 切片** | 13 行闭（10 r=0 + 3 False）；13/13 标准三零 sorryAx；下游 Nli 407 s/Assembly 24 s/Final 11 s；SORRIED −13 | `d0efab176` 2026-12-10（pq §8） |

**口径**：HOL 15 h 是 LP checker 的验证步，**不含**对偶解生成、几何/覆盖、主 session；
我们的 46.5/53.0 h 是同一 checker 的 Lean 内核重放；88.1 h 是 hLP 的**增量**
（M-05 pin + 装配），不是“检查器 88 h”。750–1,250 h 的 ERRATA 见 §4。

## 4. 已验证负结果 / 不要重复

- **hLP 的 R 桥证书路线已证伪（2026-12-09 `lp-hlp-x2r-bridge-w1`，`HLP-X2R-NO-GO`）**：
  `LpArchiveCertifiedR` 本身为假——`TreeOKR` 终端义务是自由点上的全称命题，而
  `ModelSatR` 只断言 97 个根族，其余自指族 `famGuard` = 行陈述本身（内核 `rfl`）；
  单终端图 19,237 中 18,508（96.2%）含非根行且 `acc = MainSatX` 无处可供。归档图
  `QuadData[418]`（= `.dat` `204880136538_t0000`）的精确有理见证 P0 满足
  `NonnegX ∧ ModelSatR ∧ MainSatX`（4,347 行 0 违例、最小余量 5.56e-4），经已落库
  `treeWalkR` 直接反驳该证书。**不要再沿 G1–G4 派证书舰队（~280 CPU·h 无数学收益）**。
  证据快照 `~/c17_backup/lane_snapshots/lp-hlp-x2r-bridge-w1/`
  （REPORT 188 行 + `exact_witness.json` + 16 脚本，SHA 21/21 OK）；入档件
  `lean/Kepler/Text/LP/GeoCore/LpModelSatRGap.lean`（92 行，`ceb76084b`，4 axioms 标准三）。
  **ERRATA（2026-12-09 `hlp-strongmodel-scope-w1` 复核后精化）**：①本文初稿写的
  「修复 = `ModelSatR_strong` 全行无守卫」**字面为假**——RHBLO/RHBHI 守卫
  `yn ⋚ 2.18` 是分支条件，在 yn>2.18 的 fan 节点上该行不成立（12 张多终端图必然如此）；
  正确形状 = **真守卫强谓词**（root97=True / ineq106=图条件 / RHB=yn 二分 /
  `ineq119/120`=y-box / 条件族=各自 box），分支族由 `TreeOKR.split` 的 `bc`/`acc`
  沿真路径 discharge（= HOL `verify_lp_case` 形状）。②「geo 与 cert 自毁」说法过强：
  HOL 形状下二者相容且同时为真，矛盾恰是 discharge `Contravening`；真正的障碍只是
  弱 `ModelSatR` ≠ 行集合。③单终端 19,237 图死因**唯一化**在 `ineq119`（11,836 图）+
  `ineq120`（13,961 图）（并集精确），桥已落库（`LpGeoIneq106.lean:331/349`）且 y-box
  前提被根族行逐 dart 蕴含；上游 = v10 残 10 条 + gate `3287695934`（7/17 已闭）。
  重设计裁决 = `MIXED-A+D`（平行件机制 + 真守卫内容），里程碑 M0–M4 见
  `~/c17_backup/lane_snapshots/hlp-strongmodel-scope-w1/REPORT.md` §7（SHA 16/16 OK）。
- **不要新增 dual checker**：bound 叶已经是 weak-dual certificate；
  `checkDualCMTF_sound`（`ColMajor.lean:809`）就是 soundness 出口，
  “新增 dual checker”不是新收益（pq §4）。
- **不要重跑 `.dat`/SoPlex**：`lp-dat-fleet-w1` 42,889/42,889 已完成；
  重跑只烧算力，不改变账本。
- **750–1,250 CPU·h 是 lane-hours 口径且高估 8.5–14.2×**：
  原式 = 42,889 × 60 s（A0/P7 字面叶，78% 在 `align` 68.9 s），
  且“2 车道 16–26 天”= 750–1,250 ÷2÷24；M-05 packed 实测 7.383 s/条。
  不要再拿 750–1,250 当 CPU 下限（2026-12-05 ERRATA）。
- **checker PASS ≠ hLP 闭合**：`LPCert` 的 `LpTerminalCertified` 是 id-insensitive
  存在形；记录↔产物恒等（pin/manifest）与覆盖/几何语义仍是缺口。
- **不要跨记录借 pin**：`LpTerminalPin.idCanonical` 使跨记录的证书借用成为类型错误；
  每个 pin 必须指向自己的 `T<id>`。
- **不要混 LP117**：117 条 `nliLp_*`（6.8M 叶、HOL 1,136.5 h）是 NLI 债，
  不在 hLP、M-05、88 h 里；混写会把 88 h 说成千小时级。
- **不要用 A0 19 MB/叶**：b2 395,784 B/叶；17 GB（旧 b2 口径）已是上限，
  M-05 实际 3.9 GB olean。
- **M3 literal payload 规模化 NO-GO（2026-12-10 `hlp-m25-m3-build-w1`）**：
  `pin.lp = T.coreOfLit` 的 literal payload 中位记录 **>13 min CPU**（全内核 + literal
  实测），不可按 19,237 记录量产；fleet 形（packed + `RecordFacts` 前提）实测
  **12.8 s CPU/记录**。全内核 `RecordFacts` 形 ≈350 s/rec（≈1,870 CPU·h，15.7 GB
  ⇒ 1 并发）也不采用。
- **不要为 bound 叶另造 reduced Farkas 叶层（2026-12-10）**：M05 全记录 pins 已覆盖
  全部 42,889 bound 终端（`G < 12D`）且已编译沉没 94.31 CPU·h；bound 叶走
  `TermBound.sound_real`（真实 `.dat` 记录用 `TermBound.sound_real_perm` 处理
  `hln` 顺序敏感），wave-1 reduced pins 的 objective=0/guard/diag 行不需要。
- **不要新 `native_decide`/axiom/sorry**；585 信任基座冻结。
- **189 infeasible 已闭**，不属于 M-05 bound 波；不要重复开。

## 5. 公共资产 / 文件地图

**checker / 数据**

- `lean/Kepler/LP/ColMajor.lean`：`checkDualCMTF`（:773）、`checkDualCMTF_sound`（:809）。
- `lean/LpSparseCheck.lean`、`lean/LpPackedCheck.lean`（`599d72f4f`）。
- `lean/Kepler/Text/LP/LPIds.lean`（44,528 行，43,078 id）、
  `LPLeaf*.lean`（174 个：173 bound 片 + `LPLeafInfeas00`）、
  `LPSchema.lean`（440）、`LPRecipeG5Bridge.lean`（1,316；`emitRow_valid` :201）、
  `LPRecipeG5Sample00.lean`、`LPFarkas.lean`/`LPFarkasCM.lean`。
- M-05：`lean/Kepler/LP/M05/PinKit.lean` + 42,889 个 `T<id>.lean`（生成物）+
  `manifest.tsv`；`lp-m05-pin-fleet-w1/gen/` 的 `m05gen.py`/`gen_leaves.py`/`compile_leaf.py`。

**语义 / 几何 / 桥**

- `lean/Kepler/Text/LP/LPCert.lean`（89 行；`LpTerminalCertified` :61、
  `LpTerminalCertifiedPinned`、`LpTerminalPin`；NEEDS ①②）。
- `lean/Kepler/Text/LP/LPCoverBridge.lean`（296 行/7 定理；
  `LpGeoCore` :251、`LpArchiveCertified` :264、`lpArchiveCertificates_of_cover` :287）。
- `lean/legacy/Kepler/Text/LP/LpSemantics.lean`（1,377 行，含 `contraveningLpCond`）。
- `lean/LpSemFamX.lean`（1,454 行，146 族）；`lean/Kepler/Text/TameLp/`（10,980 行）。
- `docs/wrapup/INTERFACES-LP.md`、`docs/def-fix-charters/lp-id-binding/charter.md`。

**文档 / 台账**

- `docs/priority-queue.md` §1/§3/§8；`docs/nli-campaign.md` LP/Kc 行；
  `docs/nli-hol-arch-gaps.md` LP117；`docs/scouts/lp-family-census.tsv`；
  `docs/kepler-paper-review-zh.md` §3.5（论文 §9 对照）。

## 6. 在飞与下一道闸

> **2026-12-10 刷新**（详见 pq §1/§8；当前账 SORRIED 297 = pq 文件头）：
> ① **M2**：103/109 真证 + 6 债全部闭合/带守卫——tauB4h `baa2662ae`、perimZ
> `a8e8960f7`、yapex `2e437f22d`+`9ff21665b`（`YapexGuardCore₂`）、crossdiag
> `99aeab287`（5 guard + `hlpineq` 055）。② **M2.5**：462 图 pins **4,167/4,181 =
> 99.67%**；装配 S0 完成（462 树零公理、M05-REUSE、M4 对齐）；中心缺口 =
> **split transport**（B2 `TreeOKR2F` 600–1,200 行/1–2 周/M–H）；`LpArchiveCertifiedR2G`
> 桥 `bf763ab50`。③ **M3**：S1-GO（生成器 + 3 试点全标准三零 sorryAx；覆盖
> 19,237/19,237；fleet 形 **68.4 CPU·h / 23 h @3 槽**；`hln` 顺序敏感由
> `TermBound.sound_real_perm` 修复；**G8 y5/y6 ≤ 2.52 半仍缺**）；**全舰队未启动**。
> ④ **M4**：R2G 桥已落库；剩余 `LpGeoCoreX` 本体 + 462 逐图证书 + 一行切换。
> ⑤ **Kc**：13 条 Q3 行闭 `d0efab176`（10 r=0 + 3 False，13/13 标准三零 sorryAx）；
> Q4 3 行等 `3862621143 side`（#98），2 条再等 p3。
> **下一道闸（按顺序）**：1. M2.5 split transport B2；2. M3 fleet（G8 + 用户批
> 68.4 CPU·h）；3. M4 切换；4. side/p3 的 LP 事实。mixed 16 图重 pin 仍属用户门。
>
> **2026-12-09 刷新**（详见 pq §1/§8）：
> ① `lp-829-wave23-close-w1` 落库 `0afb084b0`（`LP829-W23-GO`）：83 模块 3,522 叶闭 4 债
> （−4 SORRIED），1.42 CPU·h = 0.0063× RECOST；② **hLP 证书路线封死**：
> `lp-hlp-x2r-bridge-w1` 判 `HLP-X2R-NO-GO`——`LpArchiveCertifiedR` 被精确见证反驳（见 §4），
> G1–G4 舰队取消；同日 `hlp-strongmodel-scope-w1` 复核维持 NO-GO 并定出重设计裁决
> `MIXED-A+D`（真守卫强谓词平行件，M0–M4 里程碑），待用户批 M0+M1；③ `829` 家族 5 兄弟已全部落库
> （`8293089898` + wave23 四件），后续只剩非 829 的 LP 子债与 `ineq119/120` 上游 v10 原子
> （10 条 + gate，10:00 后又落 batchA 12 条但非 v10）。
>
> **2026-12-08 刷新**（详见 pq §1/§8 与 [`handoff-2026-12-08.md`](handoff-2026-12-08.md)；
> 下方 12-05 清单保留作历史）：
> ① M-05 fleet **COMPLETE**（42,889/42,889 fail=0）+ LP Phase 2 落库 `55a4a116e`；
> ② WO-1 S1 落库 `e1b880224`、A′ packed `CONCRETE-KEYS-PACKED-GO`（672 批 rc=0、
> 2.35 CPU·h）；**WO-2 `WO2-PACKED-GO` 交付齐**（patch + 658 MB tar + LANDING）——
> **编排者落地闸待跑**（tar 入池 + `LpPackedEq` 编译 + 亲跑 axioms + commit）；
> ③ WO-3 GO 部分落库 `57aede4f7`（X 镜像 8 件；`Assembly.lean:222` 一行不可达 =
> U1 供给定理缺位）；WO-4 落库 `defa624b5`；④ **U2 census 收线**（310/2/3 零真失败）
> + **mega accessor 突破**（B0169 证明面全过、`LpU2Accessor` 结构计数；PR-87/88）——
> **312/312 收满 = mega 收线 + accessor×2 补齐**，随后 U2 落地闸；⑤ U1 CK1d 战役
> 52/199 暂停（CK1 落库 `68282f7d1`），5546 落库后恢复；⑥ **LP117 pilot 证书落库
> `8c2c86454`**（锥外支持资产；G5/G5OPT 两轮把 LP117 价格解定形 TM-1-slim
> 1.55–1.98 s/叶、叶数腿证伪 ⇒ fleet 维持 NO）。

**在飞（2026-12-05，历史）**

- `lp-m05-pin-fleet-w1`：1 lean；14,978/42,889，fail=0；ETA ≈60 h。
- `lp-code-scope-w1`：**完成 `LP-CODE-SCOPE-CONDITIONAL`**；`ModelSatX` DEF-FIX + Phase A payload 探针两条件。

**下一道闸（按顺序）**

1. M-05 收线 + 落库闸：apply-check、174 个 `LPLeaf`、manifest sha、`#print axioms`。
2. 全 173 片 master 装配：22/173 已过；173 路需右嵌套 `List.mem_append`
   （审计模板的 22 路左嵌套已由 pilot 修正）；Hard00–77 与剩余 Root 未实编。
3. `lp-code-scope-w1` 判词 → 先批 DEF-FIX `ModelSatX`，再发第一枪 `lp-archivecert-phaseA-w1`
   （1.5–2.5 周，1 lean；payload ≤0.5 s 探针）；与 `lp-modelsatx-w1`（2–4 周）并行。
4. 2 BLOCKED：pin 载荷归属（Lean 内记录↔payload 绑定）、族/下标归属
   （W6Data light 树约束表 → `ModelSat → pin 行` 数据路径）。
5. 接 `lpArchiveCertificates_of_cover` → `lpArchiveCertificatesDebt`；
   SORRIED 367→366；随后 Kc LP 原子。

**不要**把 88.1 h 的 CPU 账当成代码完成时间；代码侧 9–18 车道周是独立的长 pole。

## 7. 证据索引

**快照**（`~/c17_backup/lane_snapshots/`）

- `lp-dat-fleet-w1`（COMPLETE `f1da1724…`；42,889 done JSON + 8 shard rows）。
- `lp-m05-pin-fleet-w1`（在飞；pin 模块/manifest/logs）。
- `lp-fullchain-cost-audit-w1`（`LP-FULLCHAIN-AUDIT.md`、`Evidence.md`、`gen/`）。
- `lp-hlp-pilot-w1`（`LP-PILOT-OK`；22 片、45 axioms、负控、模板修正）。
- `lp-code-scope-w1`（`LP-CODE-SCOPE-CONDITIONAL`；`LP-CODE-SCOPE.md` 649 行 + Evidence）。
- `lp-semantic-bridge-w1` / `lp-semantic-bridge-full-w1`（146 族 / `LpSemFamX`）。
- `lp-packed-single-leaf-w2`（b2 单叶 395,784 B）。

**关键 commit**

- `87eeeaf6e`（`.dat` pilot）→ `599d72f4f`（sparse/packed）→
  `c3f532d2f`（146 族语义桥）→ `ac9690975`（align 共享）→
  `2ef8cfce7`（LP fleet COMPLETE 文档）→ `d9e410239`（`LPCoverBridge`/Kc/T11 桥）。
- 2026-12-05 文档：`1c714a964`（compact 落库，QITNPEA 相关）、
  `4f88efbab`（LP audit/pilot 落档）、`6e83970d1`（code scope 派单）。

**关联文档**

- [`nli-campaign.md`](nli-campaign.md) §1 LP/Kc 行、§3 公共工具；
- [`nli-hol-arch-gaps.md`](nli-hol-arch-gaps.md) LP117 / `LpCoverBridge` / `LpBoundCertData`；
- [`kepler-paper-review-zh.md`](kepler-paper-review-zh.md) §3.5（HOL §9 15 h 对照）；
- [`wrapup/INTERFACES-LP.md`](wrapup/INTERFACES-LP.md)（收工接口）。

## 8. 口径与 ERRATA

- **2026-12-05**：750–1,250 h 是 **lane-hours**（÷2÷24 = 16–26 天）且按 A0/P7
  字面叶 60 s/条估；M-05 packed 实测 7.383 s/条 ⇒ hLP 增量 **88.0–88.1 CPU·h**，
  高估 **8.5–14.2×**。见 `lp-fullchain-cost-audit-w1`；pq §3 已改。
- **2026-12-05**：checker 的 46.5 CPU·h 是 **user-only**；user+sys = **53.0**
  （3.1× vs 3.5× HOL 15 h）。报告必须写清口径。
- **2026-12-05**：LP pilot 的 `pilot_master.lean.tmpl` 有 2 个模板 bug
  （`lpEasy00Ids`→`lpEasyIds00`；`List.mem_append` 左嵌套导致 22 路 `rcases` 失败）；
  `lp-hlp-pilot-w1` 已本地修正，陈述零变化。
- **2026-12-05**：pilot 只覆盖 **22/173 片**（5,500/42,889 = 12.8%），
  Hard00–77 与剩余 Root 未实编；全 173 片 master 是 residual。
- **2026-12-05**：2 BLOCKED 是**保真**问题（pin 载荷归属、族/下标归属），
  不是 CPU/性能；不要把它们算进 88.1 h。
- **LP117 vs hLP**：117 条 `nliLp_*`（6.8M 叶/HOL 1,136.5 h）是另一债；
  不要把 M-05 的 42,889 叶与 LP117 的 6.8M 叶混写。
- **2026-12-05**：代码侧从审计 **3,000–5,900 行 / 9–18 车道周** 修订为 **4,100–7,900 行 / 14–24 车道周**（`lp-code-scope-w1`；差在 10 型 split `extra_ineqs` 与 DEF-FIX/TermB 通用层）。payload 成本另从审计的 88 h 口径降为 **0.1–6 CPU·h**（`LpLitP` 纯 Int `decide`，不含 pin 88 h）。
- 189 infeasible 已闭；M-05 只覆盖 42,889 bound。
- **2026-12-10**：`quad_nonlinear_v10` 实为 **17 个 id**（HOL `lp_details.hl:33-68`；
  `LpGeoQuadAtoms.lean:485` 亦 17），`QuadIneqBridge.lean:15/29/31` 的「26 条」陈旧；
  v10 残差 **11/11 = 10 原子 + 1 gate `3287695934` 全部已闭**（见 §9 收官快照）。
- **2026-12-10**：Kc 16 口径修正——**13 条 Q3 当前可闭且已闭**（`d0efab176`）；
  3 条 Q4 全等 `3862621143 side`（LP #98，`Nli.lean:5491 := sorry`），其中
  `R0_1_2`/`R0_2_1` 再等 p3 `4667071578`；原「14 可闭 + 2 等 p3」隐含 side 先闭。
- **2026-12-10**：M3 S0 的 0.5–1.1 s/rec 是 packed 口径；S1 实测 fleet 形
  **12.8 s CPU/记录 ⇒ 68.4 CPU·h / 23 h @3 槽**；literal payload 中位 >13 min/rec
  → 规模化 NO-GO。`TermBound.sound_real` 的 `hln` 是顺序敏感等式，真实 `.dat`
  记录需 `TermBound.sound_real_perm`（`List.Perm` + `lsumR_perm`）。
- **2026-12-10**：pq 头 312 的账曾漏记 `e43311785`（另一会话，T11 782/755 −2）；
  本日收盘账 = **297**（312 − 2 T11 − 13 Kc Q3），stubs 294（Nli 291 + KcSplit 3）、
  open 256、closed 240；atlas `--check` PASS。

## 9. v10 残差舰队：十原子 + gate 状态（2026-12-09 快照）

> 对象 = `quad_nonlinear_v10` 残差：**10 原子 + 1 gate**，目标 **−11 SORRIED**。
> 本快照按用户 2026-12-09 指示入档（「十原子状态记录到 LP 战役文档，尤其 350 细节；350 暂缓」）。
> **实时数字仍以 `docs/priority-queue.md` §1/§8 为准**，本节为战役档案。

> **2026-12-10 收官快照（本节以下 2026-12-09 快照只作历史）**：十一目标全部收线——
> 607/325/gate328 `12bafd82f`、838/232/842 `e46905396`、542 `573525962`、
> 989 `963a55222`、161/260 `13ec4ca28`、**350 Route B `c556dc95e`**（976 叶 =
> 57,389 叶 6D 暴力树的 1/58.8；4D 单调性钉扎 + `LP829Res.lp232_proved`；
> 41 模块 12,076 行、49.98 min；编排者独立复核 axioms 标准三、根面 589 逐项相同）。
> `quad_nonlinear_v10` 残差 **11/11 全闭**，SORRIED −11 已入账；hLP M2 的 LP 侧
> 数值核依赖全部就位。

### 9.1 总表（截至 2026-12-09 22:5x）

| # | 原子 / gate | 陈述 | 盒（y4） | 状态 | 判词 / commit | 实测叶数 |
|---|---|---|---|---|---|---|
| 1 | `6078657299` | `LpIneqProps` 纯多项式 5D 归约 | — | **已闭** | `12bafd82f`（`LP-V10-RES-PARTIAL-GO`） | sign 12 + main 713 |
| 2 | `3253650737` | 同族纯多项式 5D | — | **已闭** | `12bafd82f` | sign 6 + main 509 |
| 3 | `3287695934`（gate） | 纯多项式 gate | — | **已闭** | `12bafd82f` | sign 1 + main 24 |
| 4 | `8384429938` | 双条件 6D 空性树 | — | **已闭** | `e46905396`（波 4/5） | 1,556 = A 529 + B 1,027 |
| 5 | `2327525027` | 双条件 6D 树 | — | **已闭** | `e46905396` | 179 = A 140 + B 39 |
| 6 | `8425800388` | 单目标简化（`4.418Δ4²−U` 全盒 ≤0） | — | **已闭** | `e46905396` | 859 |
| 7 | `5429228381` | `_112`（116 节点 6D taum DAG，C1 降维） | — | **已闭** | `573525962`（`LP-V10-RES-542-GO`） | ~1,375（帽 5,000 的 27%） |
| 8 | `9893763499` | `_113`（POLY-ONLY 空性树） | — | **在飞（放量波）** | `LP-V10-989-*` | 8,608 = C2 3,464 + C4 9 + C5 5,135；208 分片 |
| 9 | `2608321088x` | `_108`（`F ∨ (dihY>1.621 ∨ y2<y3)`） | [2.52,3.01] | **GO（发射中）** | `TAUM-KIT-B-GOREF-*` | 3,406 F + 225 free（帽 4,500） |
| 10 | `1611600345x` | `_109`（`F ∨ y2<y3`） | [2.52,3.01] | **GO（探针绿，量产中）** | 同上 | 2,387 F + 190 free（帽 3,000） |
| 11 | `3508342905` | `_111`（`F ∨ delta234X<98`） | [3.01,3.36] | **BLOCKED（用户暂缓）** | `TAUM-KIT-B-GOREF-BLOCKED` | 暴力 6D **57,389**（4.78× 帽） |

**SORRIED 账**：11 目标已落 7（−7，均含于 319）；在飞 989/260/161 若全收 = **−3 ⇒ 316**；350 若日后解封 = −1 ⇒ 315。

### 9.2 350 明细（重点；含全部 ERRATA 与定价证据）

**对象**：`LpIneqProps.lean:1293–1303`（`_111` = HOL `lp_ineqs` 第 111 条 `3508342905`，`ineq.hl:2160`）：
`(taum − 0.07) + 0.7573·dihY − 1.433 > 0 ∨ delta234X((2h0)²,4,4; y) < 98`，
盒 y4∈[3.01,3.36]、其余五维∈[2,2.52]；**b = −0.07 − 1.433 = −1.503**；P 析取阈值 = **98**（`deltaPin`）。

**时间线（全部机器证据）**：

1. **v10 早期 B&B 估价**：F 支 46,198 + P 支 7,403 = **53,601 叶**（原坐标，超 12,000 帽 4.5×）。
2. **2026-12-09 19:5x S0 v2「GO」**（后被证伪的乐观线）：真根因 = atan class-path 截断（π/4 分裂修复）、y1 自由化 → 当时投影 350 = 712 F + P 7,403，看似帽内。
3. **20:5x ERRATA-1（b 常数少 10×）**：S0 脚本 `a4_350_search.py` 用 b = F(−1503,10000) = **−0.1503**，真值 **−1.503**（编排者按 `LpIneqProps.lean:1302` 字节亲核）。typo 让 F 变「易证」：y=2 角点 F_true = **−0.0195088 < 0**（typo 下 +1.333）⇒ **P 支必需**（角点区靠 `delta234X<98`）。修正 b + P-first + halfatn 重搜索 = F 2,804 + P 178 + pruned 174 = **2,982**（当时的候选树）。
4. **21:3x ERRATA-2（y4 钉死前提无效）**：`num1(a=0.7573, y4 槽)` 在 [3.01,3.36] 内**变号**——y=(2.52,2,2,3.36,2,2) 时 num1 = **−1119.4**，同点 y4=3.01 时 **+2616.1**。故 `F(…,3.01,…)>0` 推不出 `F(y4)>0`；**2,982 树作废**（只证了 y4=3.01 平面）。
5. **22:0x 扩展 (a) 被可行性探针证伪**：`y4 端点凹性`路线（num2 型二阶导数分子 DAG ~100–140 节点 + 全盒符号证书 50–500 叶 + 两端点 5D 树 ≈ 5,964 叶）需要「F''≤0 于 F&¬P 区」。2,500 点 6D 采样（seed 20261209）实测：h=0.01 时 F''>0 **121 点（38 在 F 区）**、¬P 上 max **+330.84**；h=0.02 时 201 点（76 在 F 区）、max **+160.95**；端点最小性在 ¬P 区**违反 5 次**（worst gap **0.02367** @ y=(2.4615,2.3801,2.1543,3.0166,2.0229,2.1085)）⇒ **凹性/端点路线不成立**。证据：`logs/probe350_concavity.txt`。
6. **22:5x 无帽 6D 定价（用户批「好」）**：同配方（y4 自由、P-first、halfatn、b=−1.503、exact 2^-96 packed mirror）无叶数帽跑完：
   `leaves=57,389 (F=51,130 / P=6,259) minF=1.415082e-06 minP=6.631956e-04 pruned=1,838 elapsed=759s`
   （里程碑 20k@255s / 30k@385s / 50k@658s，~76 叶/s）⇒ **57,389 认证叶 = 4.78× 12,000 帽**；按 1–3 s/叶编译 ≈ **16–48 h**（单车道 1–2 晚）。
7. **判词**：`TAUM-KIT-B-GOREF-BLOCKED`——**方法级 BLOCKED**（现行证书机器 + 12,000 帽下无快路线），**非原命题 NO-GO**（命题为 HOL 定理；暴力树有效：minF/minP 全正）。用户 2026-12-09 **暂缓**处理；350 已从 161/260 的 patch 排除、单独留债。

**若日后解封，仅两条需重新报批的路线**：
(a) **宽帽 6D 暴力树**：帽 ≥ 60,000，编译 ~16–48 h（1–3 s/叶），预算与收益（−1）需用户裁决；
(b) **num1 符号分片多树**：需对全盒的 **6D num1 符号证书**（y4 符号与其余维耦合），成本 ≥ (a)，风险高。
**不要重复**：π/4 分裂路线（分支条件需逐叶符号证书，已被 halfatn 取代）、y4=3.01 钉死（前提假）、端点凹性证书（探针脏）、`b=−0.1503`（typo）。

**证据索引**：快照 `~/c17_backup/lane_snapshots/taum-kit-b-goref-w1/`——`CONFRONT.md`（三原子陈述常数对表 + `LpIneqProps` 行号）、`HANDOFF.md`（全状态与 ERRATA 1–4）、`out/350_6d_uncapped.json`（92 MB 叶树）、`logs/probe350_concavity.txt`、`logs/350_6d_uncapped.log`。

### 9.3 161/260 当前状态（2026-12-09 22:5x）

- **161**（`_109`，盒 [2.52,3.01]，b = −(0.10−0.0011) = **−0.0989**）：halfatn 重搜索 **2,387 F + 190 free**（帽 3,000）；岛池 `Base/Kit/F0..F4/AF0..AF8/Common` 全绿（9 leafBank axioms 标准三零 sorryAx）；`Shard00` 探针 64 叶 rc=0/err=0（141 s），负控 `_Neg161FullboxF` 真拒后开 66 片量产（~2.5 min/片）。
- **260**（`_108`，盒 [2.52,3.01]，b = 0.10−0.0011−1.433 = **−1.3341**，a=0.7573，线性项 +0.115(y3−2)+0.135(y2−2)）：halfatn 重搜索 **3,406 F + 225 free**（帽 4,500）；y4 num1 10 叶全正（min_slack 157）；待 161 之后发射。
- 常数对表（编排者复核）：`LpIneqProps` 161=_109:1271–1283 / 260=_108:1260–1269 / 350=_111:1293–1303；b 三个值、盒、阈值 98/1.621（1.621 未用）、x3 端点 6.3504/9.0601 全部对上（`CONFRONT.md`）。

### 9.4 989 当前状态（2026-12-09 22:5x）

- 8,608 叶逐字节复现（C2 3,464 + C4 9 + C5 5,135；maxdep 37<44；帽 9,500）；208 分片 + Align989 + Root989res 已发射；分片编译队列 ~60 s/片推进中；负控 `Neg989FullboxA/B` 已就绪；完成后 Root989res → 负控 → Nli 接线岛 → patch。
