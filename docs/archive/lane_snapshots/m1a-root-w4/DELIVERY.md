# DELIVERY — 车道 `m1a-root-w4`（M1a 第四波：LA33/LA29/LA32/LA15/PA13/LA36 根件）

- 开工 HEAD：`befe71cd60784f3baefb921f0b165217ec612dbb`
- **收工 HEAD：`e81907dd48083c5c1840c2151887bd7dee58546d`**（飞行中 HEAD 推进 4 次：`befe71cd` → `cbfad0cd`（capstone-w3）→ `122c1b2d`（la34-w6）→ `0c1d5a60` → `e81907dd`）
- **kit 基座 = `befe71cd`**；`befe71cd..e81907dd` 之间 `LocalAuto15.lean` 与 `LocalAuto33.lean` **均零改动**（`git log --oneline befe71cd..HEAD -- <file>` 为空），两份 kit 在 `0c1d5a60` 与 `e81907dd` 上 `git apply --check -p1` 全过
- 施工目录 `/tmp/m1a-root-w4/`；主仓零写入；只用 standalone `nice -n 19 lake env lean`（自有并发 = 1）；未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；未消费假孪生

---

## 0. 一句话结论

**闭 2 个真实 sorry 声明：① 地图直源根件 `POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15`（LA15，Stewart/方差恒等式），并连带把其下游已证件 `POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR2_p15` 转为真正标准三；② LA33 终端链支撑件 `ear_acute_p33`（`main_nonlinear_terminal_v11` 的 `2485876245a` 注册实例 + Heron 分解 + atn2 渲染）。两件 `#print axioms` 均恰 `[propext, Classical.choice, Quot.sound]`。其余点名根件（LA33 三叶、LA29 一件、LA32 三件、`VPWSHTO_p15`、PA13 `URRPHBZ2`、LA36 `XWITCCN`）侦察后全部证据性阻断在具名未证引擎/巨人上，无一可在「禁 sorry 搬移」纪律下于本波闭。交付 2 份 per-file kit（+108/−4、+72/−4），零新 kernel。**

---

## 1. 闭件表

| # | 件名 | 文件:行（基座 → 收工工作文件） | 证明路径 | axioms（实测） |
|---|---|---|---|---|
| 1 | `POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15`（**地图直源行**） | `lean/Kepler/Text/LocalAuto15.lean:413`（sorry :418）→ 工作文件 :420 | 线段仿射分解 `v = p•u + q•w`（`mem_segment_iff_div`；`p,q ≥ 0`，`p+q = 1`）+ 方差（Stewart）恒等式 `‖v‖² = p‖u‖² + q‖w‖² − p q ‖u−w‖²`；`Packing.dist_ge_two` 给 `p‖u−w‖ ≥ 2`、`q‖u−w‖ ≥ 2` ⇒ `p q ‖u−w‖² ≥ 4`；annulus 上界 `‖u‖,‖w‖ ≤ 2h0 = 2.52` ⇒ `‖v‖² ≤ (2h0)² − 4 = 2.3504 < 4 ≤ ‖v‖²`。矛盾。 | `[propext, Classical.choice, Quot.sound]` |
| 2 | `POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR2_p15`（**连带转净，非独立 kit**） | `lean/Kepler/Text/LocalAuto15.lean:451` | 原 body 不变（`wbtw_or_wbtw_or_wbtw` 三分支 + 轮换）；#1 落地后自动 standard-three | `[propext, Classical.choice, Quot.sound]` |
| 3 | `ear_acute_p33`（LA33 终端链支撑，非地图行） | `lean/Kepler/Text/LocalAuto33.lean:1965`（sorry 同行）→ 工作文件 :2002 | `_hmn "2485876245a"` 取注册实例 `mainEstimate_2485876245a`（要求 y5 ≤ 2·2.52）→ `delta4Y > 0`；`upsX` 的 Heron 分解 `(a+b+c)(−a+b+c)(a−b+c)(a+b−c)` + `0 < upsX` ⇒ 三角不等式 `y5 < y1 + y3 ≤ 5.04`（补上注册实例缺的 y5 上界）；`dihY = π/2 + atn2(√…)(−delta4Y)`，`delta4Y > 0 ⇒ atn2(…) < 0` ⇒ `dihY < π/2`。新增 3 个 private 辅助件（`atn2_neg_of_y_neg_p33` / `upsX_factor_p33` / `ups_triangle_p33`）。 | `[propext, Classical.choice, Quot.sound]` |

计数：**地图直源 SORRIED 135 → 134（−1，待仪器确认）**；LA15 own-sorry 12 → 11（+下游 #2 转净）；LA33 own-sorry 12 → 11（编译口径 `declaration uses sorry`）。**零新增 sorry、零 sorry 搬移**（#3 只消费 `main_nonlinear_terminal_v11` 的注册表实例，该实例是假设内容，不是 sorry 声明）。

---

## 2. 新 kernel 清单与搬运范围

**无。** 两件闭件均在原文件内完成；未新建 kernel、未改 import、未复制任何声明。

---

## 3. 失败件与原因（逐件，含阻断引擎的实测状态）

所有状态在开工 HEAD `befe71cd` 与收工前（olean 可用时）两次用 `lake env lean` 探针实测；`#print axioms` 见 Evidence §5。

### 3.1 LA33 三叶（根 = 同一组终端引擎）

| 件 | HOL 路线（ARDBZYE.hl） | Lean 阻断 |
|---|---|---|
| `SCS_4I2_IMP_SCS_4T1_p33` (:1803) | `RRCWNSJ` → `JCYFMRP_V3` → `JLXFDMJ` → `XWNHLMD_MM`（s'=4T1） | `RRCWNSJ_p26`（LA26:829 `:= by sorry`）、`JCYFMRP_V3_p29`（LA29:3601 sorry；上游 `JCYFMRP_p27` LA27:490 sorry ← `CUXVZOZ` 巨人）、`JLXFDMJ_p27`（LA27:554 sorry ← `CQAOQLR_p16` LA16:1001 sorry + `P_BBQUESTION` 边变分）三者全 sorry |
| `MM_4I2_IMP_4T2_4T1_p33` (:2058) | `ASSUME_MIN_DIAG` → `SCS_4I2_STRAIGHT_ALL` → `DIST_DIAG_2_CASES_EQ_3` → `XWNHLMD_MM`（s'=4T2） | `ASSUME_MIN_DIAG_p33`(:1926)/`DIST_DIAG_2_CASES_EQ_3_p33`(:1900)/`XWNHLMD_MM_p33` 均已证标准三；**本波已闭其 `ear_acute_p33` 前置**；仍阻于 `SCS_4I2_STRAIGHT_p33`(:1991)/`_ALL`(:1997) 本体：其关键桥 `azim_dih_y_p18`（LA18:1374，已在 LA33 闭包内）**本身即 sorry 巨人**（需 `AZIM_DIHV_SAME_STRONG` + `DIHV_DIH_X` + upsX 正性），另有 `BBS_IMP_CONVEX_LOCAL_FAN`（LA34）/`vv_split_azim_generic`（LA38）需补 import + 后续 `BBs 4T2` 逐槽验证 |
| `SCS_4I1_IMP_SCS_4I2_p33` (:2095) | 同第一行（目标 4I2） | 同 `RRCWNSJ`/`JCYFMRP_V3`/`JLXFDMJ` 三引擎全 sorry |

补充分析（供编排者裁账）：**`BBsV39 scs4T1` 可证为空** —— 4T1 表强制四边全 = 2（`a_adj = b_adj = 2`）且两对角 ≥ `a_diag = 3`；四边形 Euler 恒等式 `p² + q² = Σ边² − 4m² ≤ 16` 与 `p,q ≥ 3 ⇒ p²+q² ≥ 18` 矛盾。因此 `SCS_4I2_IMP_SCS_4T1_p33` 的结论 `MMs 4T1 ≠ ∅` 只能是**空真**：其真值等价于「假设不可满足」（extremal MMs 4I2 必有某对角 ≤ cstab），这正是 `JCYFMRP` 系巨人的内容，**不存在构造见证的捷径**；不建议再按「浅装配」挂账。

### 3.2 LA29 `SCS_5M2_IMP_SCS_5T1_p29` (:3651)

HOL（HIJQAHA.hl:3579）同用 `RRCWNSJ` + `JCYFMRP_V3` + `JLXFDMJ`，另需 `xrr_le_1553_p29`(:3627)/`xrr_le_1553_BB_p29`(:3636)（均 sorry）。与 3.1 同一堵墙，且多两件 xrr 几何件。`HIJ_STEP_1_p29` 为假孪生（消费本件），未碰。

### 3.3 LA32 `MIQMCSN_p32` / `NWDGKXH_p32` / `YOBIMPP_p32`

均为 `FZIOTEF_TRANS` 装配，所需中间箭头**只在本文件**且全 sorry、全仓无已证孪生（逐一 grep 无输出）：
- `NWDGKXH_p32` ← `SCS_4M6_ARROW_SCS_4T3_STAB_4M6_p32`(:1020 sorry) + `EXTREMAL_SCS_4M6_p32`(:993)；
- `YOBIMPP_p32` ← `SCS_4M7_ARROW_STAB_4M7_4M6_p32`(:1162) + `STAB_SCS_4M7_ARROW_3T3_3M1_3T4_p32`(:680) + `MM_4M7_IMP_MM_4M6_*`；
- `MIQMCSN_p32` ← `SCS_4M8_ARROW_STEP_ONE_p32` + `SET_STAB_4M8_ARROW_3T4_p32`(:896) + `SCS_4M8_02_ARROW_3T7_p32`。

文件内 ~60 个 sorried 声明（VASYYAU/EXTREMAL/终端箭头库），本波不可闭；`_discharged` 已确认是 shim（消费本件），未消费。

### 3.4 LA15 `VPWSHTO_p15` (:393)

keystone；HOL（VPWSHTO.hl:1978）经 `VPWSHTO2`（×5 轮换）→ `VPWSHTO200` → `VPWSHTO1`，并依赖 `MAX_IF_COPLANAR(1)`、`TWO_DIAGONAL_AT_MOST(1)`、`MAX_COPLANAR_4POINT`、`SUM_4ANGLE_4POINT_EQ_2PI`、`EQ_DIAGONAL_MIN` 共 ~10 件、HOL 源 ~2000 行。本波已闭的 #1 只清掉 `VPWSHTO_PRIME` 的非共线输入腿，**不能**推进 `VPWSHTO_p15` 本体。`VPWSHTO_PRIME_p15` 实测仍 sorryAx（消费 `VPWSHTO_p15`），假孪生纪律维持。

### 3.5 PA13 `URRPHBZ2` (:361)

PA13 全文件唯一 sorry；其余 PA13 声明已证。阻断 = `PackingAuto12.CLOSED_MCELL`(:797，仅 k=2 的 `affGe` 闭性缺口) + `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS`(:1060，几何巨人)；其余 `EVENTUALLY_RADIAL_*`/`ROGERS_INTER_V_LEMMA`/`MXI_EXPLICIT`/`SIMPLEX_FURTHEST_LT_2` 均已证。本体为 HOL 215–972 行巨人，本波不可闭。

### 3.6 LA36 `XWITCCN` (:2644)

地图行；需 8 个 `XWITCCN_CASE_*` + `XWITCCN_TYPE` + 主件。**本波新勘（已实测）**：其最小化器缺口的数学已在库——LA23 的 HDPLYGY kit（`HDPLYGY_p23`、`continuousOn_tauFun_p23`、`continuous_dFun_p23`、`bodyClosed_p23`、`bodyBounded_p23`、`B_SY1_p4_compact_of_fan_p23`、`continuousOn_tauStar_p23`）与 LA24 的同形真证 `HDPLYGY_CASE_30_p24` **全部 standard-three**（后者本波补测确认）。阻点纯粹是 **LA24 import LA36 的环**：LA24 的私有 `w1*` kit（`w1ab3_of_isScs`/`w1not_collinear3`/`w1continuousAt_tau3`/`w1continuousAt_dihV_map`/`w1setClosed`/`w1setBounded`/`w1continuous_dFun3`，LA24:2522–2900）不能 import，须作 kernel 式上游复制（约 380 行）+ 移植 `HDPLYGY_CASE_30`。属**下一波 XWITCCN 专项**（8 案 + 总装），本波预算内不可完成；文件内 “HDPLYGY untouched analysis giant” 的注记已过时。

---

## 4. kit 与删除面核对

| kit | 增/删（非表头行） | 删除面逐行 | apply-check |
|---|---|---|---|
| `kit-LocalAuto15.diff` | **+108 / −4** | ① `-  sorry`（#1 body 行）；② `-packing point lies on the closed segment between two others. -/`（docstring 末行，替换为同句 + PROVED 注记）；③ `-  VPWSHTO200_p15, VPWSHTO2_p15, VPWSHTO_p15,`（FILL LEDGER 剩余清单，改为句号结尾）；④ `-  POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15.`（从剩余 sorry 清单删除）。**无其它删除** | ✅ `git apply --check -p1` @ `cbfad0cd` / `122c1b2d` / `0c1d5a60` / `e81907dd` |
| `kit-LocalAuto33.diff` | **+72 / −4** | ① `-      dihY … < Real.pi / 2 := sorry`（#3 body 行）；② `-  -- DISCHARGES: NEEDS ARDBZYE.hl ear_acute …`（过时注释）；③–④ 旧 docstring 2 行（替换为 PROVED 注记；3 个 private 辅助件为纯新增）。**无其它删除** | ✅ `git apply --check -p1` @ `0c1d5a60` / `e81907dd` |

- roundtrip：两份 kit 分别应用到基座原件 → 与 `Work_LocalAuto15.lean` / `Work_LocalAuto33.lean` **逐字节相同**（Evidence §6）。
- 新增 `sorry` = 0；LA15 编译器 sorry 警告 12→11、LA33 12→11（减少量 = 闭件数）。
- statement 冻结：两件签名逐字未动；`#check` 输出新旧**逐字节相同**（LA15 两行、LA33 十五行，diff 为空；Evidence §4）。
- LA33 新增 3 个 `private` 辅助件，无公共名污染；无 import 变更。

---

## 5. 预算自报

- 工具调用：约 **115 次**（只读 grep/Read ~45，探针/standalone lean ~22，kit/roundtrip/拷贝 ~26，写文档 ~8，其它 ~14），接近但低于 ~120 上限。
- 墙钟：约 **58 分钟**（00:02–01:00 CST）。
- 自有并发：1（lean 前台串行）；2-strike：**0 次**（两个证明均一次过；其余为侦察）。

---

## 6. 风险与交班

1. **HEAD / olean 在飞**：收工 HEAD `e81907dd`（期间 capstone-w3 / la34-w6 等 4 笔落库）。主仓 `.lake` 处于增量重建态，施工中曾分别缺失 `LocalAuto35.olean` / `LocalAuto28.olean`，导致 LA24/LA33 探针短时不可加载（均在 00:31/00:43 由并发车道重建恢复）；本车道全部 axioms/编译证据均在 olean 可用时测得并二次复测。集成者应在 `e81907dd`+ 上重跑两份 kit 的编译与 axioms。
2. **`SCS_4I2_IMP_SCS_4T1_p33` 的空真性**（§3.1 末）：建议账本标注「vacuous leaf / 等价于 ¬hyp」，真证只能来自 `JCYFMRP` 系 extremal 论证，不要派浅件波。
3. **假孪生纪律未破**：未消费 `VPWSHTO_PRIME_p15` / `HIJ_STEP_1_p29` / `ARDBZYE_p33` / `CUXVZOZ_p21` 等；`XWNHLMD_MM_p33` 虽标准三但本波未用作三叶的替代输入（不构成充分前提）。
4. **XWITCCN 勘误**：HDPLYGY 分析巨人已闭（LA23 七件 + LA24 `HDPLYGY_CASE_30_p24` 均标准三），真正缺口是 **LA24→LA36 的 import 方向 + 私有 w1* kit 复制**；下波建议 kernel 复制 `w1*` 子集 + 移植 `HDPLYGY_CASE_30`，再逐案 3/4/5。
5. **LA33 后续**：`ear_acute_p33` 已闭，`SCS_4I2_STRAIGHT` 的阻断面缩减为跨章 fan/azim 桥（LA9/LA34/LA38）+ `NOT_COL_EQ_UPS_X_POS`（upsX>0 ⇔ 非共线，可仿 `ups_triangle_p33` 的 Heron 路线补）；`MM_4I2_IMP_4T2_4T1_p33` 仍差 `BBs 4T2` 逐槽验证。下波 LA33 车道可先补这些桥，再攻 3.1 三叶。
6. **本波净收益**：地图直源 −1（`POINTS_IN_BALL_ANNULUS_NOT_COLLINEAR_p15`）；非直源声明 −2（`..._COLLINEAR2_p15` 转净、`ear_acute_p33` 闭）。若仪器口径只认直源行，预期 SORRIED 135→134。
