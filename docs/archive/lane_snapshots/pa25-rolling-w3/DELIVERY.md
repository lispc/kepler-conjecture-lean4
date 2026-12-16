# DELIVERY — lane pa25-rolling-w3

- 日期：2026-11-05
- 基线：主仓 HEAD `3ece5c55`（PA25 **13,777 行 / 30 裸 `sorry` / 31 条编译器
  `declaration uses 'sorry'` 警告**；基线文件 MD5 `fc6774a5d0a6cb7361fdd328ea909e7a`，
  与 w2 交付 MD5 一致）
- 工作副本：`/tmp/pa25-rolling-w3/repo`（主仓拷贝，含 `.lake`；主仓 tracked
  文件零改动）
- 终稿：`lean/Kepler/Text/PackingAuto25.lean`，**MD5 `ca2eaedb3d421951635dd07119dbde9e`**，
  **14,393 行 / 25 裸 `sorry` / 26 条编译器 sorry 警告**
- patch：`patch.diff`（相对 `3ece5c55`，只含 PA25），**+621 / −5**

## 1. 本波闭合 5 件（全部 `#print axioms` = 标准三，零 `sorryAx`）

| # | 定理 | 终稿行 | 证明块行数 | 锥内 | hnl 消费 | 证法一句话 |
|---|---|---|---|---|---|---|
| 1 | `MCELL_WEDGE_UNIQUE` | 2649 | 50（+ 支撑 kit 201） | N | **free** | 移植 PA22 `WEDGE_ORDER_DISJOINT` 私件链（5 个 `p25w3_wedge_*` 私有孪生）得不同叶开楔不交；配公开已证 `WEDGE_WEDGE_GE`（PA18:2074）把两个闭楔拆成开楔 + 两个边界半平面，X ⊆ 4 个 `affGe` 之并 ⇒ 零测，撞 `¬ nullSet X` |
| 2 | `LEAF_RANK_BIJ` | 2987 | 33 | N | **free** | `MapsTo` 平凡；`InjOn` 逐对调 `MCELL_WEDGE_UNIQUE`（域内茎边 ⇒ `VX = ∅` on null 胞 ⇒ 非零测）；`SurjOn` 由已证 `MCELL_IN_WEDGE`（:2810）给 `∃ i < n` |
| 3 | `LEAF_RANK_GG_SUM` | 3022 | 121 | N | **free** | 对 `Icc 0 (n-1)` 做 `Finset.induction_on`：局部证 `setSum (A∪B) = setSum A + setSum B`（有限 + 不交）；分块互不交由 `MCELL_WEDGE_UNIQUE`，覆盖 `⋃ᵢ Sᵢ = S` 由 `MCELL_IN_WEDGE`；末 `hind ▸ hcover` |
| 4 | `CC_3_AZIM_LT_PI_COPLANAR` | 13504 | 31（+ 支撑 kit 205） | N | 语句带 hnl，**证明零消费**（`have _ := hnl`） | 移植 `Planarity.lean:2272` 私件 `azim_eq_0_or_pi_of_coplanar`（+3 个私件孪生，含 `cexp_sin_im`）：共面 ⇒ `azim ∈ {0, π}`；`azim ≠ 0` 由 `LEAF_RANK_AZIM_NZ`，`azim = π` 撞 `hapi < π` |
| 5 | `leaf_CIHTIUM` | 12045 | 22 | N | 语句带 hnl，消费 `hnl.1`（`bank_CIHTIUM`，bank 条件件） | `bank_CIHTIUM` 取 `(1,1,1,d01,d02,d12)` 得 `eta_y² > 2`；`LEAF_DOMAIN` + `mi_sqrt8_eq` 给盒界并给 `eta_y d01 d02 d12 < √2`；`Real.sq_sqrt` + `nlinarith` 相撞 |

> 说明：第 5 件是 bank 条件件（语句本身带 `hnl`，消费 `bank_CIHTIUM`），**不是
> hnl-free 结果**；第 4 件语句虽带 `hnl`，证明**未触碰其内容**（与 w2 `CC_2_PROPS`
> 同类）。第 1/2/3 件语句与证明均 hnl-free。

### 新增私有支撑件（9 个，全部真证、全部 `private`）

| 组 | 私有件 | 行区间 | 行数 |
|---|---|---|---|
| wedge 序不相交 kit | `p25w3_y_ne_x`、`p25w3_wedge_bounds`、`p25w3_wedge_disjoint_aux`、`p25w3_wedge_order_disjoint`、`p25w3_wedge_disjoint_leaves` | 2446–2646 | 201 |
| 共面⇒azim∈{0,π} kit | `p25w3_cexp_sin_im`、`p25w3_exists_combo_of_mem_affineSpan3`、`p25w3_complex_mul_of_span_two`、`p25w3_azim_eq_0_or_pi_of_coplanar` | 13298–13502 | 205 |

- wedge kit 是 PA22 `p22_y_ne_x` / `p22_wedge_bounds` / `p22_wedge_disjoint_aux`
  的**逐字孪生**（PA22 不在本文件 import 闭包内；`WEDGE_ORDER_DISJOINT` 本体亦在
  PA22）。全部改写为 `p25w3_` 前缀，公理闭包同源。
- 共面 kit 是 `Planarity.lean:2178/2209/2272` 三个私件的**逐字孪生**；`cexp_sin_im`
  原为 `LuneVolume.lean:78` 私件，改用 Mathlib 的
  `Complex.exp_ofReal_mul_I_im` 一行（`DONE`，无需 15 行平方和证明）。

### 探针（`logs/probe_w3_items.log`，EXIT=0）

```
'Kepler.Text.MCELL_WEDGE_UNIQUE' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEAF_RANK_BIJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LEAF_RANK_GG_SUM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.leaf_CIHTIUM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CC_3_AZIM_LT_PI_COPLANAR' depends on axioms: [propext, Classical.choice, Quot.sound]
```

另探 7 个被消费上游件（`LEAF_RANK_AZIM_NZ`/`LEAF_RANK_COLLINEAR`/`LEAF_DOMAIN`/
`WEDGE_WEDGE_GE`/`MCELL_IN_WEDGE`/`FINITE_EDGE_X2`/`NULLSET_AFF_2_1`），全部标准三
（同日志）。

## 2. PA25 own-sorry before/after（两个口径）

| 口径 | before（`3ece5c55`） | after | Δ |
|---|---|---|---|
| `grep -cE '^\s+sorry\s*$'`（裸 sorry 行） | **30** | **25** | −5 |
| 编译器 `declaration uses 'sorry'` 警告（含 `def ox3q1hP25 : Prop := sorry`） | **31** | **26** | −5 |
| 文件行数 | 13,777 | 14,393 | +616 |

（两口径恒差 1 = `ox3q1hP25` 的 `def ... := sorry`，章程冻结，未动。）

剩余 25 条裸 `sorry` 的声明：
`CELL_CLUSTER_ESTIMATE_REDUCE`、`cc_prep_model_data`、`CELL_CLUSTER_N_LE_1`、
`real_model_gckb`、`real_model_sum_azim`、`pkLeafRankCriticalEdge`、
`real_model_ox3q1h_merge`、`real_model_quqy`、`real_model_quqy_sym`、
`real_model_gamma10`、`real_model_gamma11`、`gamma4fgcy_POS`、`real_model_gamma8`、
`real_model_gamma8b`、`EDGE_IMP_K23`、`MCELL3_008`、`real_model_008`、
`real_model_cell23_008`、`GAMMAX_008a`、`GAMMAX_008b`、`real_model_gr`、
`real_model_pema`、`real_model_pemb`、`real_model_txq`、`real_model_tew`
（+ `ox3q1hP25` 定义体 = 编译器口径第 26 条）。

## 3. 锥内进度（17 → 17）

本波五件**全部锥外**（INVENTORY `in_cone = N`），锥内计数不变：

| 状态 | 件 |
|---|---|
| 剩（15） | `cc_prep_model_data`、`pkLeafRankCriticalEdge`、`real_model_gckb`、`real_model_sum_azim`、`real_model_quqy`、`real_model_quqy_sym`、`real_model_gamma10`、`real_model_gamma11`、`real_model_gamma8`、`real_model_gamma8b`、`real_model_gr`、`real_model_pema`、`real_model_pemb`、`real_model_txq`、`real_model_tew` |
| ⛔ 阻塞 | `real_model_ox3q1h_merge`（语句引用 `ox3q1hP25 := sorry` 定义） |
| ⛔ DEF-FIX | `ox3q1hP25`（`:90` 定义体 sorry；章程冻结） |

锥外本波闭 5 件（不计锥）：`MCELL_WEDGE_UNIQUE`、`LEAF_RANK_BIJ`、
`LEAF_RANK_GG_SUM`、`leaf_CIHTIUM`、`CC_3_AZIM_LT_PI_COPLANAR`。
其中 `LEAF_RANK_BIJ` + `LEAF_RANK_GG_SUM` 是整条 leaf-rank 记账链的最后两件，
锥内 `pkLeafRankCriticalEdge`/`cc_prep_model_data` 的楔划分性本波起可直接消费。

## 4. patch 面（`patch.diff`）

- 范围：仅 `lean/Kepler/Text/PackingAuto25.lean`；**+621 / −5**。
- 删除面 = **5 行裸 `sorry`**（五件体位），零结构行删除、零陈述变更。
- 新增行禁词扫描：`sorry|admit|native_decide|axiom` **0 命中**。
- 正向可应用：`git apply --check` 于主仓 HEAD `3ece5c55` 干净通过；应用到 HEAD
  字节后 MD5 = `ca2eaedb…`（`logs/patch_checks.log`）。
- 可逆校验：应用后 `git apply --check --reverse` → `REVERSE_OK`（同上）。

## 5. 陈述冻结（`logs/statement_cmp.log`）

对 5 件逐字比对 `PackingAuto25.orig.lean`（= HEAD 字节）vs 终稿：

```
MCELL_WEDGE_UNIQUE: IDENTICAL
LEAF_RANK_BIJ: IDENTICAL
LEAF_RANK_GG_SUM: IDENTICAL
leaf_CIHTIUM: IDENTICAL
CC_3_AZIM_LT_PI_COPLANAR: IDENTICAL
RESULT=PASS
```

## 6. 编译验证（整文件、逐波打绿）

| 日志 | 内容 | EXIT | error | sorry 警告 |
|---|---|---|---|---|
| `logs/baseline.log` | HEAD 字节基线 | 0 | 0 | 31 |
| `logs/check1.log` | +`MCELL_WEDGE_UNIQUE` +`LEAF_RANK_BIJ` | 0 | 0 | 29 |
| `logs/check2.log` | +`leaf_CIHTIUM` +`CC_3_AZIM_LT_PI_COPLANAR` | 0 | 0 | 27 |
| `logs/check3.log` | +`LEAF_RANK_GG_SUM` | 0 | 0 | 26 |
| `logs/check_final.log` | 终稿字节（清空 scratch 后重编，MD5 `ca2eaedb…`） | 0 | 0 | 26 |

全程 `nice -n 19 lake env lean`，单进程；未跑 `lake build`、未跑闸、未跑地图仪器；
主仓零改动（`.lake` 仅在 w3 工作副本内更新 olean 供探针）。

外部件取证（仅编译，不落 patch）：

| 日志 | 内容 | EXIT |
|---|---|---|
| `logs/recon_gamma4fgcy_POS.log` | w4 侦察：`gamma4fgcy_POS` 的 ~20 行 bank 投影路线实测通过（test 名，不落库） | 0 |

## 7. 关键侦察结论（给 w4）

1. **`WEDGE_WEDGE_GE`（PA18:2074）已真证且公开**（探针标准三）。w2 曾记 PA18
   公共孪生仍 sorry —— 那是 `WEDGE_GE_ALMOST_DISJOINT`（PA18:2095），
   `WEDGE_WEDGE_GE` 本身可用；`MCELL_WEDGE_UNIQUE` 正是靠它闭合。
2. **`WEDGE_ORDER_DISJOINT` 在 PA22，不在 PA25 闭包**；本波以 5 个私有孪生移植
   （`p25w3_wedge_*`）。w4 若在同一文件继续用，私件可见；若另开文件需再移植。
3. **`VX` 在 null 胞上为 `∅`** ⇒ `{u0,u1} ∈ edgeX V X` 蕴含 `¬ nullSet X`。这是
   `LEAF_RANK_BIJ` 注入性证明的关键一行（`rw [VX, if_pos hnull] at ha`）。
4. **`setSum` 无在库的「不交并」加法引理**（闭包内 `FanBaseKit`/`LocalAuto*` 的
   `setSum_union*` 均 private 且不在 PA25 闭包）。w3 在 `LEAF_RANK_GG_SUM` 证明体内
   内联了 `hsum_union`（~15 行）；w4 若还要拆并集，建议抽成私有件。
5. **`gamma4fgcy_POS` 已实测 20 行可闭**（`proj_bank_GLFVCVK4` + `ztg4w1_quarter_norm2hh`
   + `rad2YP25 = yOfX rad2X` 的 `rfl`）；因属 hnl 条件件且 w3 额外名额已用
   `LEAF_RANK_GG_SUM`（非 hnl），留给 w4 直取。
6. **`CC_3_AZIM_LT_PI_COPLANAR` 的整套语句前提（hnl/hsize/u0∈V/hper/hcey/hno4）
   证明不需要**：`leaf_rank` 的严格 azim 序 + `hapi` 已足够。w4 若见同类
   "几何事实被 bank 前提包裹" 的项，先试纯几何路线，往往比走 CC_3_PROPS 便宜一个量级。

## 8. 一段话结论

PA25 由 13,777 行 / 30 裸 sorry 降至 14,393 行 / 25 裸 sorry（编译器口径 31→26），
本波闭合五件且全部零 `sorryAx`：`MCELL_WEDGE_UNIQUE`（移植 PA22 wedge-order 互不交
私件链 + PA18 已证 `WEDGE_WEDGE_GE` 的闭楔拆分，零测收口）、
`LEAF_RANK_BIJ`（`InjOn` 由前者、`SurjOn` 由 `MCELL_IN_WEDGE`，33 行）、
`LEAF_RANK_GG_SUM`（`Finset` 归纳 + 内联 `setSum` 不交并加法，121 行，非 hnl 额外件）、
`leaf_CIHTIUM`（`bank_CIHTIUM` 22 行投影）、`CC_3_AZIM_LT_PI_COPLANAR`
（移植 `Planarity` 共面⇒azim∈{0,π} 私件 + `LEAF_RANK_AZIM_NZ`，证明 hnl 零消费）；
陈述切片逐字一致（`RESULT=PASS`），patch +621/−5 且新增行零禁词、正反向可应用，
五项 `#print axioms` 均为标准三。锥内计数 17→17（本波全为锥外 leaf-rank/几何
记账件），但整条 leaf-rank 链（BIJ + GG_SUM）自此齐备，w4 可回锥内重件。
