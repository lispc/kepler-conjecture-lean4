# NLI 接口与状态（INTERFACES-NLI）

> 状态：**DRAFT / 接口文档**（2026-11-27）。不是账本；实时数字以
> `docs/priority-queue.md` 文件头/§1/§8 为准，路线与判词以
> `docs/nli-campaign.md` 为准（本文只做接手索引）。
> 用途：让未来的农场车道从这一页就能接手 47 条 `nli*`：名字在哪、路线是什么、
> 已有什么资产、哪些负结果不要再试、重启门槛在哪。
> 来源：`nli-campaign.md`（§1–§10）、`Kepler.Assembly` 源、`capstone-probe-w1`
> （2026-11-27，条件 capstone = 585 native + 标准三）。

> **2026-12-02 更新（计数以 pq 为准）**：SORRIED **370**（Assembly 370 + Text 0）、
> 文件桩 **367**、open 子债 **325**（107 Ox + 117 LP + 76 T11 + 25 Kc）、closed **171**；
> `ox-derive-72-w1` 已闭 72 条 Ox（28 alias-only，按用户账本口径）。
> 下文的 **47 条/六分量开放数**是 2026-11-27 时点快照，作为结构索引仍有效，
> **计数勿引用**；Ox 当前结构、S2a 689 槽/378 族、T11 76 open=35 模板+41 直挂、
> 前 10 快赢与 Batch A/B/C 见 `docs/nli-campaign.md` §0.0 与 pq。

---

## 1. NLI 在主定理里的位置

`Assembly.TheNonlinearInequalities`（`lean/Kepler/TextCapstone.lean:938`）是六分量合取：

```lean
def TheNonlinearInequalities : Prop :=
  pack_nonlinear_non_ox3q1h ∧ ox3q1hP25 ∧ main_nonlinear_terminal_v11 ∧ LpIneqs ∧
    PackIneqDefA ∧ KcblrqcIneqDef
```

对应 HOL `mk_all_ineq.hl:92-94` 的六项合取。装配点
`nonlinearInequalities : TheNonlinearInequalities`（`Assembly.lean:259`）逐项给出
（其 113 个 `nli*` 债声明在 `lean/Kepler/Nli/Assembly/Nli.lean`，P4 搬出；FQN 仍是
`Kepler.Assembly.*`）：

| 分量 | Lean 装配件 | 当前状态 |
|---|---|---|
| 1 `pack_nonlinear_non_ox3q1h` | `nliPackNonlinearNonOx3q1h`（四切片：cell3 / tsk / grk / rest） | 开放 43 条（1 + 4 + 38） |
| 2 `ox3q1hP25` | `nliOx3q1h` | 开放 1 条（230 条逐条证书） |
| 3 `main_nonlinear_terminal_v11` | `nliMainNonlinearTerminalV11` | 开放 1 条（109 支） |
| 4 `LpIneqs` | `nliLpIneqs` | 开放 1 条（127 条，与 LP 同批） |
| 5 `PackIneqDefA` | `nliPackIneqDefA` | **已闭**（WIRE，`a09ad494`） |
| 6 `KcblrqcIneqDef` | `nliKcblrqcIneqDef` | 开放 1 条（28 条，等 LP/解冻） |

**47 = 38 rest + 4 tsk + 1 cell3（wt0）+ 4 直挂**（Ox3q1h / TerminalV11 /
LpIneqs / Kcblrqc）；hLP 另计。条件 capstone 的公理面已验证：把这 47 条 + hLP
作为结构字段时，`kepler_of_computational_half` = **585 native + 标准三，无
`sorryAx`**（`capstone-probe-w1`）。根面 589 = 588 + `sorryAx`。

---

## 2. 47 条总表（2026-11-27 口径）

路线含义：**MATH** = 可本地数学/证书；**MATH-FARM** = 数学归约 + 局部农场；
**FARM** = 宽盒叶树量产（需农场授权）；**LP** = 等 LP 证书层。

### 2.1 `nliRest` 开放 38 条（总 62 条，已闭 24 条）

| 债名 | 家族/卡位 | 路线 | 状态与资产/负结果（详见 campaign） |
|---|---|---|---|
| `nliRestQITNPEA1_1_2` | QITNPEA F2a | MATH-FARM | **暂停（2026-11-27）**：SAFE-CSE 首叶 + 六维 kit；**2026-11-28 emitter v2 已把同一重建首叶重发 pass**（416 节点 / 0 error / 标准三 / slack +2.03e-3；工具件 `2cee63b7`），restart gate = PASSED for ONE leaf。**309 叶侦察（2026-11-28）**：原 309/308 是 CSE 污染叶数，sound 覆盖 = **312/311**（确定性重建，数据侧 <20 min）；kit 可闭 364/377（13 个 atn `|t|>1` 叶未闭）；312 叶 Lean ≈38.5 h / 138× HOL，量产需 parity 卡 + 用户明批 |
| `nliRestQITNPEA1_2_0` | QITNPEA F2a | FARM | 等解冻①②；§1.23 分母勘误 |
| `nliRestQITNPEA1_1_0` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA1_1_1` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA2134082733` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA3848804089` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA5653753305` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA5814748276` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA6206775865` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA9939613598` | QITNPEA F2a | FARM | 等解冻①② |
| `nliRestQITNPEA5400790175a` | QITNPEA F2c | FARM | 等解冻①② |
| `nliRestQITNPEA5400790175b` | QITNPEA F1 | FARM | 等解冻①② |
| `nliRestQITNPEAv24003532128` | QITNPEA F1 | FARM | 等解冻①②；33.8 CPU·h 档 |
| `nliRestBIXPCGW7274157868a` | BIXPCGW F1 | FARM | 等解冻①② |
| `nliRestBIXPCGW9455898160` | BIXPCGW F2a | FARM | 等解冻①②；共享下界可覆盖但余量薄 |
| `nliRestFHBVYXZa` | FHB 双车道 | MATH | **已闭（2026-12-01 `52002892`，派生真证）**：经 sym23 归约 `fhb_a_of_v2a : bank_FHBVYXZv2a → bank_FHBVYXZa` 由 `nliRestFHBVYXZv2a` 推导；凹性+端点路线不再需要 |
| `nliRestFHBVYXZv2a` | FHB 等前置 | MATH | 等 FHBa（现为 rest 22 的上游；`fhb-hybrid-pilot-w1` 在飞） |
| `nliRestFHBVYXZb` | FHB F2b | FARM | 等解冻①② |
| `nliRestGLFVCVK4` | GLFVCVK4 F2b | FARM | 等解冻①②；γ4/dihY 套件 |
| `nliRestGLFVCVK4a8328676778` | GLFVCVK4 F2b | FARM | 等解冻①② |
| `nliRestGLFVCVK4y4crit` | GLFVCVK4 F2b | FARM | 等解冻①② |
| `nliRestGLFVCVK4y4subcrit` | GLFVCVK4 F2b | FARM | 等解冻①② |
| `nliRestGLFVCVK4y4supercrit` | GLFVCVK4 F2b | FARM | 等解冻①② |
| `nliRestZTGIJCF4_0_0_0_0` | ZTGIJCF4 W1 | MATH-FARM | 96 角 + L1 支撑落库 `53c9a79a`；二阶符号双片 UNRESOLVED，4 辅助 `4fad4b72`；七条全盒证书未闭 |
| `nliRestZTGIJCF4_0_0_0_1` | ZTGIJCF4 W1 trio | MATH | Corners `54c45b67` + C1/D1/D2 `fb114ed1`（48/48 标准三）；`ZtgTrioSigns` **0/8**；结构 `f''=√Δ·V`（V 无根式）已定位，pilot 16 盒内核 PASS；剩 16 路簿记 + 3 片 + ~96 证书；债未闭 |
| `nliRestZTGIJCF4_0_0_1_0` | ZTGIJCF4 W1 trio | MATH | 同上（共享角点表；0/8，结构路线已定） |
| `nliRestZTGIJCF4_1_0_0_0` | ZTGIJCF4 W1 trio | MATH | 同上（基债；0/8，结构路线已定） |
| `nliRestZTGIJCF4_0_0_1_1` | ZTGIJCF4 G4CORNER | MATH | hD 双证已闭；缺 hG=γ4≥0.065；**hstep 6-D `f''` 当前 Bernstein 表示 UNRESOLVED（≈1.8e3 CPU·h/36 片），顶点 1-D GO 36/36；勿发当前表示量产** |
| `nliRestZTGIJCF4_1_1_0_0` | ZTGIJCF4 G4CORNER | MATH | hD 双证已闭；缺 hG=γ4≥0.05；hstep 6-D 预认证同 0_0_1_1（UNRESOLVED，非数学判否） |
| `nliRestZTGIJCF4_0_1_0_1` | ZTGIJCF4 G4CORNER | MATH | 缺 γ4 半边角点表（摊销）；hstep 6-D 预认证同 0_0_1_1（UNRESOLVED） |
| `nliRestZTGIJCF4_0_1_1_0` | ZTGIJCF4 G4CORNER | MATH | 缺 γ4 半边角点表（摊销）；hstep 6-D 预认证同 0_0_1_1（UNRESOLVED） |
| `nliRestZTGIJCF4_1_0_0_1` | ZTGIJCF4 W2 | MATH | 可启动（−4） |
| `nliRestZTGIJCF4_0_1_0_0` | ZTGIJCF4 W4 | MATH | 可启动（2.2 一刀全 mono-up，−6） |
| `nliRestIXPOTPA` | 单件 | MATH | **NUMERICAL_ONLY**：γ23-y2 角点归约有精确反例；完整外证 0%；旧 0.59 CPU·h 撤回 |
| `nliRestTXQTPVC` | 单件 F1 | FARM | 等解冻①②；常数权重消析取否证（§1.21） |
| `nliRestPEMKWU` | 单件 F1 | FARM | 等解冻①②；27.8 CPU·h 档 |
| `nliRestTEWNSCJ` | 单件 F1 | FARM | 等解冻①②；27.8 CPU·h 档 |
| `nliRestRQWUDDU` | 单件 | FARM | 生成器根修 `537ed78d`；剩 1 件 spurious slice（真域外），债未闭 |

`nliPackNonlinearRest`（`Nli/Assembly/Nli.lean:1587`）是 62 条显式合取装配（真推导）；
上方 38 条的 `sorry` 是唯一债务来源。上方条目的 HOL 出处 = `ineq.hl` 各
bank 行（逐条行号由 W2 manifest 填）。盒超集陷阱：必须用 `cases_narrow/`，
不要用 `out/cases` 的 `hminus` 展开（§1.3）。

### 2.2 `nliTsk` 开放 4 条（总 10 条，已闭 6 条）

| 债名 | 状态 | 说明 |
|---|---|---|
| `nliTskIYOUOBFsharpv2` | **BLOCKED-forensics** | 三重机器证据（kernel 8/12 叶假 / TWOP 不终止 / ~27% 病态子域）；32 件波侧已落库；翻案需 replica 暗区定界或新谓词 |
| `nliTskIYOUOBFsym` | FARM（等解冻①②） | `var_lt` 数据债已修复（`sym-face-math-w1`，11-20） |
| `nliTskRIBCYXUsym` | FARM（等解冻①②） | `var_lt` 同上 |
| `nliTskWKGUESBsym` | FARM（等解冻①②） | 数学归约 GO；旁路 P0 判 NO-GO（74 片 ≫30，总 1,680–1,920 CPU·h，更差 1.6–1.8×）；主路 F2b 1,045 CPU·h |

已闭 6 条：`GXSA`（`NliBanks16.bank_TSKAJXYGXSA_proved`）、
`RIBCYXUsharp`、`TADIAMB`、`XLLIPLS`、`dx4`、`eulerA`。

### 2.3 `nliCell3` 开放 1 条

| 债名 | 状态 | 说明 |
|---|---|---|
| `nliCell3QZECFICwt0` | **暂停（2026-11-27 用户裁决）** | route R 冻结；HOL 复刻保留 80 pass / 79 glue Python 候选树 + 439 行标准三二阶 kit（`Wt0HOL2Kit`）；两个 Lean 单叶路线未过；Lean 0/80、0/79；不得续调一阶 dcT2 或 52.8 MB 发射器（§10.2） |

已闭 6 条：`nliCell3QZECFICwt0corner`、`nliCell3QZECFICwt0sqrt8`（`8c7dfc34`）、
`nliCell3QZECFICwt1`（`4bcbd7ad`）、`nliCell3QZECFICwt2A`（`1ec06b28`）；
`nliCell3CIHTIUM` / `nliCell3CJFZZDW` 亦已闭。根面口径见 pq。

### 2.4 直挂 4 条

| 债名 | 位置（`Nli/Assembly/Nli.lean`） | 状态 | 说明 |
|---|---|---|---|
| `nliOx3q1h` | :1646 | **PAUSED（S2b）** | P0 已闭；S2a 代表仍 BLOCKED，chain_idx2/y4 外证未闭；S2b 量产方案暂不采用（pq 续1384）；完整签名 = 22 dihY / 44 (γ4,dih) / 71 (盒,对) / 125 全签名 / 144 (盒,全签名） |
| `nliMainNonlinearTerminalV11` | :1668 | 3 MATH + 粘合可启动；85 支等农场 | 109 支普查（§1.9）；`get_main_nonlinear` 109 显式分支 ↔ 109 ids（编排者复核） |
| `nliLpIneqs` | :1686 | **LP** | 127 条不等式库；与 `nliKcblrqcIneqDef` 同批等 LP 证书层 |
| `nliKcblrqcIneqDef` | :1745 | **LP/解冻④** | 28 条（`tame_lemmas-compiled.hl:45-46`）；无 LP 合取项可先收 |

---

## 3. 已闭件与排除项（不要重复劳动）

- `nliPackIneqDefA`（WIRE，`a09ad494`）：三组件全在库。
- `nliRestQITNPEA4003532128a`（MATH，`06285994`）。
- 24 条 rest 已闭（含 `6096597438a/b`、`1965189142a/x34`、`JSPEVYT`、
  `QITNPEA3725403817`、`FWGKMBZ`、`BIXPCGWb`、`MKFKQWU` 等）。
- 6 条 tsk、4 条 cell3（见 §2.2/§2.3）。
- `GRKIBMP A V2` / `B V2` 两半已 PA21 手证闭合（`nliGrkBank` 一行装配）。
- **三条锥外影子 `*Ids` 曾是 VACUOUS**（Ox/Main/Pack，`certLookupDomain → True`
  支）：已于 2026-12-01 non-LP fallback DEF-FIX 退役，非 LP id 统一为 `False`；
  不得恢复或接进主波。`nliLpIneqsIds`（127/127）与
  `nliKcblrqcIneqDefIds`（28/28）是真债。

---

## 4. 成本与农场门槛

- **34 条 FARM = 30 case-mapped + 4 接口级**；≤10 CPU·h 只有 1 条
  （`IXPOTPA` 0.59，且已被 NUMERICAL_ONLY 撤回），10–50 三条
  （`PEMKWU`/`TEWNSCJ` 27.8、`QITNPEAv24003532128` 33.8），50–200 三条，
  **>200 共 20 条**（19 条 case-mapped 典型 1,100–1,170 + `Ox3q1h` ≈64.6k）。
- 26 条实测合计 **21,156 CPU·h**；外推 30 条 **≈25.6k**（单核 ≈2.9 年）。
- 根因：宽盒叶树是 **~10⁵ 量级**，不是 10³（二叉树 `leaves=(nodes+1)/2`，
  TSKAJXY 6,512/13,023 交叉验证）。Rule P 单叶生成 6.7–13.4 s、内核 27–50 s。
  TSKAJXY 便宜只因盒宽 0.01；一般 FARM 盒宽 0.4–0.65 ⇒ 差两个数量级。
- **3 条 cell3 曾判 BLOCKED（规则缺失，不是贵）**：`log` 负分支无
  `tmexact.transOn` kind；`bb_arb` ~50% `sqrt/log` 底非正；`TskWKGUESBsym`
  1200 s TIMEOUT。这些是当前引擎边界，不是数学否证（§7.2 口径）。

---

## 5. 资产索引（可直接复用）

> **位置口径（2026-11-28 NLI reorg P2+P4+P5+P6+P5-b）**：手写 NLI 源码已搬入 `lean/Kepler/Nli/`
> （`Banks/{Rest,Tsk,Cell3,Ztg}` + `Kernels/{BoxTree,Tsk,Qitnpea,Ztg,Ox3q1h,Cell3,Gamma4}` +
> `Assembly/Nli.lean` = 原 `Assembly.lean:188–1842` 的 113 个 `nli*` 债声明，P4）；
> **58 个旧路径 shim 已删除**（P5，全树 import 已切到新路径；旧路径不再解析，
> 历史文档里的旧路径按 `Kepler/Nli/*` 新路径读）；**P6 再把 36 个只被 NLI 消费、
> 不在 Text 锥的 Text 模块搬入** `Kernels/Gamma4|Ztg|Ztg/Trio` + `Banks/Tsk|Cell3`
> （74,812 行；namespace 不变 ⇒ 所有声明 FQN 不变）。**P5-b 再把 `NliBanks21`
> 搬入 `Banks/Cell3/`**（无 shim；221 个 W1DC 生成物与新 manifest 一并重钉）。
> 未搬：`Text.Gamma4SharpRoute`（永久留 Text）、51 个生成物。
> `Kepler.Final` 闭包 **9,165**（主仓）/ 8,932（fresh checkout）。

| 资产 | 位置 | 用途/状态 |
|---|---|---|
| `NliBanks1..27` | `lean/Kepler/Nli/Banks/{Rest,Cell3,Tsk}/`（`NliBanks21` 在 `Banks/Cell3/NliBanks21.lean`，P5-b 搬入） | 24 条已闭 rest + 6 条已闭 tsk 的证明主体；新波先复用 |
| `NliBanksZTGIJCF4{Dih,G4Residual,Bounds}` | `lean/Kepler/Nli/Banks/Ztg/` | ZTGIJCF4 角点/二阶/界套件 |
| `ZTGJoint0000*` | `lean/Kepler/Nli/Kernels/Ztg/`（Bank/Box/Concave/Continuous/Corners/CornersHM/CornersK/CornersP/MainSecond/Kit；P6 搬入）+ `lean/Kepler/Text/`（`DihSecond` 等未搬件） | γ4/dihY 联合对象；96 角 + L1 支撑已落库 |
| `ZTGTrioCorners`（trio 角层） | `lean/Kepler/Nli/Kernels/Ztg/Trio/ZTGTrioCorners.lean` | 36 角 + 144 项式 + 329 转移（509 decl；`54c45b67`）；176 rep 正确、199 代作废 |
| `ZTGTrioSecond` / `ZTGTrioBank` / `ZTGTrioConcave`（trio 导数与装配） | `lean/Kepler/Nli/Kernels/Ztg/Trio/` | C1 `w=2` 一/二阶导 + 连续（457 行）；36 角条件式 bank + 置换转移（347 行）；`ZtgTrioSigns` 8 字段与三条债级 `_of_signs`（702 行）；48/48 标准三（`fb114ed1`）；8 符号未证；**`ZTGTrioSignsCert`（1,710 行/1.06 MB，512 叶 `HullTreeC`，`ztgVolY2_y6_scaled_le` 全盒，独立复编 3,724 s/8.17 GB/olean 9,105,128 B）与 `ZTGTrioSignsBridge`（139 行，`ZtgTrioScaledSigns`→`ZtgTrioSigns`→3 债，6/6 标准三）落库 `0f325dd5`；8/8 数学成立、0/8 真证；96 张路线被 24/32 负界证伪** |
| `NliBanks9.boxInf_le_of_piecewise_concave` | `lean/Kepler/Nli/Banks/Rest/NliBanks9.lean:221` | 逐片凹性 → 盒下界归约骨架；`#print axioms` 标准三（:265） |
| `Gamma4Concave` / `Gamma4DerivSecond` / `ZTGJoint0000DihSecond` | `lean/Kepler/Nli/Kernels/Gamma4/Gamma4Concave.lean` / `lean/Kepler/Text/`（后两件未搬） | γ4 二阶导闭式已落库；12 片 `ConcaveOn` 资产见下（卡 ERRATA #1 已作废） |
| `Gamma4ConcavePieces`（V4） | `lean/Kepler/Nli/Kernels/Gamma4/Gamma4ConcavePieces.lean` | QITNPEA 12 片条件式 `ConcaveOn`（6 闭式 + 6 恒等式 + 6 归约 + 12 片定理；`a74707fb`）；剩 `hcurv` 符号证书 |
| `CornerTable`（通用角点表） | `lean/Kepler/Nli/Core/CornerTable.lean` | `RowCert`/`checkRows`/`checkTable`/`cornerLB_two`（163 行，零 QITNPEA 依赖；`a159ee20`）；QITNPEA 首实例 `Nli/Kernels/Qitnpea/QitnpeaTable{,Core,Poly,Row}.lean`，`cornerLB_two_closed` 无外部输入、标准三；ox3q1h/ZTG 复用需自备行级引理 |
| `SignCert`（符号/区间证书接口） | `lean/Kepler/Nli/Core/SignCert.lean` | `IntervalCert`/`SignCert` + `ofInterval`/`weaken`/`mono`/`add`/`glue`（151 行，标准三；`7f470376`）；`Gamma4SignSmoke` 提供 V4 y6 的 1D `√Δ` 腿样本；**`Gamma4SignAtomEval`（1,404 行，`c308f097`）闭缺口 A 6/6 + 12 x 原子 + 11 叶子、缺口 B 单条 `g4cpCurv6_eval`；样本 `hcurv` (2,2.017578) 真闭；**`Gamma4SignWindow`（430 行，`f433312e`）用 51 个自适应 dyadic 盒全窗口 (2,2.4635) 真闭，`curv6_nonpos_window` 及 5 条支撑声明全标准三、零 `sorryAx`（独立复编 644.94 s / 6.46 GB / olean 664,240 B）；centered/TM 实测结构性不可用** |
| `qitnpeaemit`（emitter v2） | `lean/scripts/qitnpeaemit/` | Python 工具件：`jet6_v2.py`（kit 语义镜像）+ `emit_leaf_v2.py`（qB 字面量 / floor-ceil / 分支 hw6 / 精确 isqrt）+ `soundness_check.py` + 三探针生成器 + 冻结 kit 副本；单叶重发逐字节复验（`2cee63b7`） |
| `qitnpea-leaf-v1`（叶数据/replay） | `~/c17_backup/lane_snapshots/qitnpea-leafdata-recon/` | SAFE-CSE 全树 replay（13031 = 312 pass/311 glue，确定性、精确分割根盒）；最小 per-leaf schema + 312/312 校验 + emitter 干跑；真实 13037 248 叶导出转换；**309 是污染叶数（ERRATA）** |
| `PilotPin`（LP 单叶 pin） | `lean/Kepler/LP/PilotCM204880136538/PilotPin.lean` | `LpTerminalPin "204880136538_t0000"` 样板 + `pilotPinned`/`pilotCertified`（标准三；`b28f85ac`）；模板 `lean/scripts/lppin/`；章程 `docs/def-fix-charters/lp-id-binding/` |
| `Ox3q1hS2aSupplyKit` / `Ox3q1hConcaveKit` / `Ox3q1hSliceRebate` | `lean/Kepler/Nli/Kernels/Ox3q1h/` | S2a/S2b 供给与凹性/切片工具 |
| `NliWt0Corner` / `NliWt0LogKit` / `NliHminus` | `lean/Kepler/Nli/Kernels/Cell3/Wt0.lean`（两 namespace 合并）/ `lean/Kepler/Nli/Banks/Rest/NliHminus.lean` | wt0 角点/log 工具；`hminus` 窄盒 |
| `QitnpeaTaylor6` / `QitnpeaKit6` | `lean/Kepler/Text/TaylorSecond/` | 六变量 Taylor/Fin-6 jet/`mem_VBq6`/`pos_of_slack6`，30 条公理输出全标准三；**已入仓 `3f8442149`**（`QitnpeaKit6` 为 1,693 行 wide arctan 版；快照 `qitnpea-hol2-lean-leaf-w1/` 是 1,311 行旧版） |
| `Wt0HOL2Kit`（439 行） | 快照 `wt0-hol2-cse-leaf-w1/` | 二阶复放 pp=3 与存档逐位一致；10 定理标准三；**未入仓** |
| `PackingAuto25/Part01.lean` | `lean/Kepler/Text/PackingAuto25/` | `ox3q1hP25` = 230 条合取（DEF-FIX `b85eaade`；C1a 拆分后） |
| HOL 侧 | `reference/flyspeck/text_formalization/nonlinear/` | `mk_all_ineq.hl:92-94`（六项）、`:157`（TerminalV11）、`:192`（pack）、`:214`（lp_ineqs）；`merge_ineq.hl:92`（ox3q1h=230）；`ineq.hl` 逐 bank；`ineqdata3q1h.hl` 46×5；`YSSKQOY.hl:31`（pack_ineq_def_a）；`tame_lemmas-compiled.hl:45-46`（kcblrqc） |

---

## 6. 负结果索引（不要再试）

- **rad2 望远镜**已用尽：39 条 rest 中带 rad2 析取支的 min rad2 1.674–1.944 < 2；
  带 `<2` 支的 max 2.463–2.783 > 2（§1.2）。
- `RQWUDDU` dih/η 双支贴边（最小余量 4.7e−3），数值路线不便宜。
- `IYOUOBFsharpv2` 的 `h2d`：sharp corner + 2 维非单调，单点规则不够。
- `IXPOTPA`：γ23-y2 单调角点归约有精确反例（原定理未反证，但旧施工 GO 撤回）。
- FHB floor：三轴一阶导全盒为正有高精度数值反例；不得续走旧单调路线。
- Hessian 整盒量化三路均否证/不可行；逐坐标凹性有精确反例。
- QITNPEA 角点电池：OVER-BAND（D1 12.7×；456 角点不可剪），未获明批不放行；
  单表样品已收线（D1 3/37、D5 0.14× HOL、D3 2.11× 待口径裁决）。
- wt0：一阶 dcT2 栈溢出/递归深度失败；T2 发射形态 D5 10.36–16.89×
  OVER-BAND；route R 已冻结。
- 旧「0.59 CPU·h」、旧「108 分支」、旧「19 签名/67 组合」均为勘误对象
  （§1.3、§1.9、§1.3 ERRATA）。

---

## 7. 未来重启入口（不在本次收工内）

### 7.1 先做哪条

1. **ZTGIJCF4 W1 trio**（`0_0_0_1` / `0_0_1_0` / `1_0_0_0`）：共享角点表，
   预计一次 −3；资产最全（96 角 + L1 + `NliBanks9` 骨架 + γ4 二阶闭式）。
   **2026-11-28 状态：Corners `54c45b67` + C1/D1/D2 `fb114ed1` 已落；
   剩余 = `ZtgTrioSigns` 8 符号（C2/C3），证掉即三债闭合。**
2. **ZTGIJCF4 W2/W4/G4CORNER**：`1_0_0_1`（−4）、`0_1_0_0`（−6）、
   `0_0_1_1` / `1_1_0_0` / `0_1_0_1` / `0_1_1_0`（角点表摊销）。
3. **FHBVYXZa → v2a**：两车道可启动；先 FHBa 再 v2a。
4. **MainNonlinearTerminalV11 的 3 MATH + 粘合**：109 支里先收非农场件。
5. 其余 34 条 FARM：**必须农场**，按 `FARM_PLAN`/`DEBTS` 排产；没有农场授权
   不要起本地量产。

### 7.2 必须农场 / 不要本地硬跑

- QITNPEA 11 条（除 1_1_2 暂停）、BIXPCGW 2、FHBVYXZb、GLFVCVK4 5、
  PEMKWU / TEWNSCJ / TXQTPVC / RQWUDDU、Tsk sym 3、TerminalV11 85 支。
- 宽盒叶树 ~10⁵；本地 1–3 条 Lean 进程做不到，且会顶破 24 GB 护栏。

### 7.3 重启门槛（硬）

- **wt0**：另立新卡；先给一个可审计的小表示单叶；优先用 439 行 kit 与
  kit-true 数值；**禁止**续调一阶 dcT2 / 52.8 MB 生成器；不得直接量产 80 叶。
- **QITNPEA**：先把 `hev`、`hw6`、`slack6` 分别做成最小独立探针，全部通过后
  才允许重发同一首叶；六维 kit 不动；原 f1 桥另列义务。
  **2026-11-28 状态：三探针与单叶重发均已 PASS（§10.3 6–7）；309 叶侦察裁定
  sound 覆盖 = 312/311（原 309 为污染叶数），数据侧可重建；但 Lean 312 叶
  ≈38.5 h / 138× HOL，且 kit 只可闭 364/377。仍不自动 resume；全 case 量产
  需 kit atn 分支 + parity 卡 + 用户明批。**
- 两条都遵守：陈述不改、零新增禁造边、原 pp/分裂/终止参数、三轮结构性止损、
  parity 超带宽只能用户明批（§7.3）。
- **当前没有这两条的授权在飞车道；不自动 resume**（§10.4）。

### 7.4 替代路线

把 48 条按 Flyspeck 同信任类别（LCF/求值）进基座 ⇒ 根面 636 = 585 + 48 +
标准三（改 `AGENTS.md` §1 验收式，需用户明批）。这是“不做农场”的另一条
显式信任路线，不是零公理。

---

## 8. 停止条件（硬）

- 任一 `nli*` 叶出现 `sorryAx` / `native_decide` / `ofReduceBool` → 停，保日志。
- 盒形状对不上（`out/cases` 超集 vs `cases_narrow`）→ 停，先修数据，不要硬证。
- 陈述需要改动 → 走 SF 通道；定义需要改动 → 走 DEF-FIX 通道；不许就地改。
- `get_main_nonlinear` 出现 `| _ => True` 命中 → 停，先对表（109 分支）。
- kit 编译通过 ≠ 叶通过；错误文件里的 `#print axioms` 含 `sorryAx` 只是错误污染。
- parity >2× 且未获用户明批 → 停，不量产。

---

## 9. 未决 / 口径

| 项 | 状态 |
|---|---|
| 当前 47 条精确名单 | 已按 `Assembly.lean` 源核对；2026-11-27 仪器重跑 SORRIED=48，与 `docs/obligations.tsv` 48 行精确相等 |
| ZTGIJCF4 七条全盒证书 | 未闭；角点表待批 |
| QITNPEA 单表 D3 2.11× | 待用户裁决口径（逐波/家族） |
| wt0 原树唯一性 | 隐形分裂放置不唯一，只能称候选树 |
| SAFE-CSE 是否等于原版 CSE | UNRESOLVED；只保证语义保持 |
| 3 条 `*Ids` 影子 | VACUOUS，已排除出主波 |
| 48 条进基座的 636 版 | 未批 |
