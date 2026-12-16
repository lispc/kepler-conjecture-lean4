# DELIVERY — 车道 `la34-w9`（LA34：INTERIOR_ANGLE_SAME×2 + LUNAR/CONVEX 侦察）

- 日期：2026-11-05 · 工作区：`/tmp/la34-w9/` · 产物：`~/c17_backup/lane_snapshots/la34-w9/`
- 基线：开工 `git rev-parse HEAD` = `64959a80a29ee437d68ca542342de37c8a7036aa`；收工前主仓 HEAD 已推进到
  `f507e34ec19f1f9b6e47ae93fdd7aaf6df5e7bdd`，但 `git show HEAD:lean/Kepler/Text/LocalAuto34.lean`
  与开工拷贝 `cmp` 静默 ⇒ kit base 在新 HEAD 上仍成立。base 文件 sha256
  `45a8c114…3ab149cf`；Work.lean sha256 `dc14a17f…ceda7f81`。
- kit：`kit.diff`（157 行，**+132 / −2**，3 hunks）apply-check PASS：干净 base 上 `patch -p1`
  后与 `Work.lean` 逐字节一致（`cmp` 静默）。
- 纪律：零主仓 tracked/untracked 改动（全程只读）；只用 standalone `nice -n 19 lake env lean`
  （并发 1，共 5 次）；零 `lake build` / `auto_gate.sh` / 官方地图仪器；零新 sorry、零 sorry 搬移、
  零陈述修正、零 import 变更。

## 0. 一句话结论

**2 件全闭**：`INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` 与 `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34`；
LA34 own-sorry **10 → 8**；两件 `#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`。
两件都只差 rho-orbit 迭代链，已在 LA34 内本地补齐（4 条 private 助件，~75 行），未消费任何
仍 sorry 的件。本轮零陈述修正、零 import 变更。

## 1. 闭件表

| # | 件 | 证明一句 | axioms |
|---:|---|---|---|
| 1 | `INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` | 原扇 orbit `(rhoNode1 FF)^[i] (w (l%k)) = w (i+l%k)`（`MMs_periodic_p34`+`w_inj_p34`+`w9_rhoNode1_range_p34`），变形扇 orbit 同式（`hBBd` 的 `BBsV39` 给周期/注入，`w9_bbs_inj_p34`+`w9_deformedFF_range_p34`）；再对 `v = w (i+l%k)` 用 w8 已闭的 `DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34`，取 `e = min e e1` | 恰标准三 |
| 2 | `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34` | 同 #1，改用已闭的 `DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34`（多一个 `hlk` 仅传参） | 恰标准三 |

新增 75 行 = 4 条 private 助件：
`w9_rhoNode1_range_p34`（抽象周期/注入序列的 range-face rho 后继，~24 行）、
`w9_rhoOrbit_p34`（orbit 迭代，~15 行）、
`w9_bbs_inj_p34`（`BBs` 版 residue 注入，~24 行；`w_inj_p34` 只吃 `MMs`，变形序列只有 `BBs`）、
`w9_deformedFF_range_p34`（变形序列的 face = `deformedFF4` 像，~8 行）。
证明体 2×~27 行。无 docstring/陈述行改动；无 import 变更。

## 2. kit 删除面核对（逐行；base 行号 = `64959a80` 的 `lean/Kepler/Text/LocalAuto34.lean`）

恰 **2 行**，全部为被闭件的 `sorry` 行，无其他删除：

```
base:5278  -  sorry   (INTERIOR_ANGLE_SAME_V3_DEFOR1_p34)
base:7015  -  sorry   (INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34)
```

`kit.diff` 的 3 个 hunk 对应：在 `INTERIOR_ANGLE_SAME_V3_DEFOR1_p34` 前插入 4 条助件、
替换 @5278 的 sorry、替换 @7015 的 sorry。除上述两行外全部是新增行；被闭件陈述逐字未动。

## 3. LUNAR 侦察工单（3 件：`DEFORMATION_LUNAR_AFFINE_HULL_p34` @4954、
`..._V1_p34` @4972、`..._V1_TWO_CASES_p34` @6944）

**HOL 锚（`lean/scripts/local/IMJXPHR.hl`）**：5233–5342（非 twin，~109 行）、5343–5463（V1，
~120 行）、9013–9134（V1_TWO_CASES，~121 行）。三件同一证明骨架（V1 只把窗口换成
`t ∈ Icc (-e) e`，twin 只把邻居 `SUC l` 换成 `l+k-1`）。

**证明需要的件与 Lean 现状**：

| HOL 依赖 | Lean 现状 |
|---|---|
| `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ(_V1)(_TWO_CASES)` | LA34 已闭（2697 / 2713 / 5963） |
| `HYPER_MM_COLLINEAR(_TWO_CASES)` | LA34 已闭（1232 / 5295） |
| `V3_DEFOR_IN_AFF_GT(_V1)` | LA34 已闭（1772 / 1822） |
| `BBS_IMP_CONVEX_LOCAL_FAN` | LA34 已闭（1021） |
| `CVLF_LF_F` | 仅 LA5:6740；twin ≈ 4 行（`ConvexLocalFan.1.1` 给 FAN） |
| `IVS_RHO_NODE1_DETE` / `DETER_RHO_NODE` | 仅 LA5:6411/5598；但 LA34 已有本扇特值 `w5cC4_rhoNode1_range_p34`(3567) / `w5cC4_ivsRhoNode1_range_p34`(3592)，可不引入 |
| **`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`（ll:4222）** | **全仓唯一实现在 LA5:6766（~174 行，内部吃 `OZQVSFF` LA5:3772 ~330 行 + LA5 lunar/circularity kit）；LA34 无 twin。这是唯一硬缺口**：它给 `v1 = rhoNode1 FF v2` 与 `w(l+k-1) = ivsRhoNode1 FF v2` 落在 `aff{v2,v,w1}` |
| `THREE_GEN_POINTS_IN_AFF3`（collect_geom2.hl:1493） | 无 Lean 同名件；语义只是 `a,b,c ∈ aff{a,b,c}`，`subset_affineSpan`/`mem_affineSpan` 约 4 行 |
| `CONV02_SUBSET_AFF2`（local_lemmas.hl:2574） | 无 Lean 同名件；`conv0 {a,b} ⊆ aff{a,b}`，Mathlib `convexHull_subset_affineSpan` 约 3 行（LA2 有 `conv0_p2` 定义，376） |
| `S_SUBSET_IMP_AFF_S_TOO` | LA5:4714 已证；Lean twin 就是 `affineSpan_mono`（约 2 行） |
| `AFF_GT_SUB_AFF_UNION` | LA5:7766 已证（~50 行）；或本地直接证 `affGt X Y ⊆ affineSpan (X ∪ Y)` |
| `AFFINE_SUBSET_KY_LEMMA`（marchal2.hl:3065） | Mathlib `affineSpan_mono`（1 行） |

**关键正面发现**：HOL 里 `LUNAR_IMP...` 的角值分量（`interiorAngle1 0 FF v2 = π`）在 LA34 内
**已经免费**：`haz` + `w5cC4_rhoNode1_range_p34` + `w5cC4_ivsRhoNode1_range_p34` 就是它；
真正缺的只是两个邻居的 **aff 成员**（`v1, w(l+k-1) ∈ aff{v2,v,w1}`）与 `0 ∈ conv{v,w1}`。
`ConvexLocalFan`(LA1) → `convexLocalFan_p2`(LA2) 的桥已有现成 45 行代码
（`CircularSolKit.kcs_clf2`，private；同体公开副本在 LA26:535，但 LA26→LA27→LA35→LA34 成环、
不可 import，只能拷贝）。

**两条路与量级**：
- **路 A（import 决策，推荐）**：`import Kepler.Text.CircularSolKit`（闭包 {AzimBridge, LA5, LA9}，
  与 LA34 无环；LA34 只被 LA28/LocalConcl import）或 `import Kepler.Text.LocalAuto23`（顺带拿
  下 CONVEX 要的 JKQEWGV2/3，见 §4）。拷贝 `kcs_clf2` 桥（含 2 条 private 前置，~45 行）→
  LA5 `LUNAR_IMP...` → `_p2` 词汇换算（`rhoNode1_p2`/`rhoNode1` 同体，`rfl`；`interiorAngle1_p2`
  同构）+ 上面 4 条 affine 桥（~20 行）+ 3 段 ~110 行 HOL 证明的 Lean 移植。**估 150–220 行**。
  **风险**：LA5 无 sorry 声明（仅 1 处 docstring 提及），但其 import 的 LA2/LA3 分别有 31/8 条 sorry 行；
  施工车道必须 `#print axioms LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` 复核恰标准三后才可消费。
- **路 B（零 import，本地重证）**：在 LA1 词汇内重做 `OZQVSFF` 级 lunar 平面几何；**估 400–600 行**，
  属专用长车道。三件共享同一证明，建议一次车道全收。

## 4. CONVEX 侦察工单（2 件：`V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34` @5001、
`..._TWO_CASES_p34` @6970）

**HOL 锚**：5535–5801（非 twin，~267 行）、9171–9395（twin，~225 行）。

**证明需要的件与 Lean 现状**：

| HOL 依赖 | Lean 现状 |
|---|---|
| `JKQEWGV2`（`¬Circular`） | LA1:2203 `JKQEWGV2_concl` = **sorry**；LA23:4759 `JKQEWGV2_p23` 已证（LA23 自身 38 条 sorry 行，须逐件 axioms 复核） |
| `JKQEWGV3`（lunar 顶点 `interiorAngle1 < π/2`） | LA1:2209 `JKQEWGV3_concl` = **sorry**；LA23:5165 `JKQEWGV3_p23` 已证（同上） |
| `WW_DEFOR_DEFORMATION` | 仅 LA31:120。**LA31 不可 import**（LA31→LA18→LA27→LA35→LA34 成环）⇒ 需本地拷贝 `wwDefor_p31`(LA31:96) + `wwDefor_apply_p31`(100) + 该引理证明（~40 行），**约 60–80 行** |
| `CIZMRRH`（generic/circular/lunar 三分） | LA3:2175（LA3 有 8 条 sorry 行，须逐件复核）；LA3 在 LA5 闭包内，import 路可及 |
| `CVLF_LF_F` / `LOCAL_FAN_IN_FF_NOT_COLLINEAR` / `LUNAR_COMM` | LA5:6740 / 868 / 8154；仅 import 路可及 |
| `DEFORMATION_LUNAR_AFFINE_HULL_V1` | **本工单 §3 的 LUNAR 件** ⇒ CONVEX 在 LUNAR 之后 |
| `XRECQNS` | LA17:3041，LA34 已 import |
| `V3_DEFOR_DEFORMATION` / `V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION` / `UPS_X_POS_SEG` / `DEFORMATION_SMALL_INTERVAL` / `V/E/F_DEFORMATION_V3_DEFOR` | LA34 全部已闭（1092/1125/1031/2535/4903/4909/4924） |

**结论**：CONVEX×2 不是单纯“缺 `WW_DEFOR` + 长几何”，实际是 **三重阻塞**：
(1) LA1 的 `JKQEWGV2_concl`/`JKQEWGV3_concl` 仍 sorry（纪律禁消费），唯一已证替代在 LA23，
须 import + 逐件 axioms 复核；(2) `WW_DEFOR_DEFORMATION` 所在 LA31 成环、只能本地拷贝；
(3) 依赖 LUNAR `_V1`（§3）先闭。量级：HOL 本体 ~225–267 行/件，Lean 移植 **约 300–450 行/件**
+ WW kit 60–80 行 + LA5/LA3 词汇桥；建议排在 LUNAR 车道之后。

## 5. 预算自报

- 工具调用 ~80 / 上限 120；墙钟 ~11 min（02:18:38 → 02:29）/ 上限 3 h。
- standalone `lake env lean` 共 **5** 次（全部 `nice -n 19`，自有并发 1）：
  P1/P2 探针（2 次，秒级）；round1（2 处错：`res_succ_congr` 需 `1<k` 而非 `0<k`；`Set.range_comp`
  方向用反，见 logs/r1.log）；round2（RC=0，0 error，恰 8 条 `declaration uses sorry`）；
  axioms 探针（Work.lean + 5 条 `#print axioms`，RC=0）。
- 终态：`Work.lean` RC=0、**0 error**、恰 **8** 条 sorry warning（= 剩余 own-sorry：
  LUNAR×3 + CONVEX×2 + TAUSTAR×2 + IMJXPHR）。
- 主仓 tracked/untracked **零改动**（收工时他车道的 LocalAuto16 改动与本车道无关；
  `git status --porcelain lean/Kepler/Text/LocalAuto34.lean` 为空）。

## 6. 风险 / 诚实边界

1. **kit base 口径**：开工 HEAD `64959a80`；收工 HEAD 已推进到 `f507e34e`，但 LocalAuto34
   在 HEAD 中与 base 逐字节一致（`cmp` 静默），apply-check 在新 HEAD 上仍 PASS。若主控再动
   LocalAuto34，需重跑 apply-check。
2. **新增 4 条 private 助件**：`w9_rhoNode1_range_p34` 与 `w9_rhoOrbit_p34` 是 LA35
   `vvRhoDet/vvOrbit` 的 LA34 内本地化（LA35 依赖 LA34，不可回头 import）；`w9_bbs_inj_p34`
   是 `w_inj_p34` 的 BBs 版（变形序列只有 `BBsV39`）。均无陈述变更。
3. **hBBd 是本质前提**：变形 orbit 的周期/注入完全来自 `hBBd`（`BBsV39`），未使用任何
   未证件；两闭件 `#print axioms` 恰标准三即为其消费面干净的证据。
4. **公理面为 standalone `#print axioms`（内核口径）**，非 `lake build`；本车道不对 e2e /
   K_REACH / ORPHANS 做承诺。
5. **侦察量级为估算**：LUNAR 路 A 150–220 行、路 B 400–600 行；CONVEX 300–450 行/件。
   施工车道须以 `#print axioms` 复核 LA5/LA3/LA23 的消费件（这些模块的 import 闭包仍带
   LA2/LA3/LA23 自有 sorry 行），任一污染则路 A 不可用、回退路 B。
6. 本轮零 import 决策：LUNAR/CONVEX 的 import 属主控决策，本车道只侦察、未改依赖图。
