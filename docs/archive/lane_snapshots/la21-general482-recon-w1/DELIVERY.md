# DELIVERY.md — `la21-general482-recon-w1`

**一段话结论。** `general_482_deformation_p21`（`LocalAuto21.lean:1178` / `CUXVZOZ.hl:3649`，HOL 640 行）
的 8 件（本体 + 背景列的 7 条前置）实测**全部 TAINTED**（13 件含 `_exists` 包装与 `CUXVZOZ_p21`/`CJBDXXN_p21`
一律带 `sorryAx`，其中 6 件源码里根本没有 `sorry` 字面，债从被引用件流入）；按 Lean 行数估算
（HOL×1.35）分布是 **S 2 件 / M 3 件 / L 1 件 / BLOCKED 2 件 / DEFHOLE 0 件**，最大单件就是本体
**864 行（L）**；但结构性侦察推翻了原假设——HOL 侧反向引用扫描显示 `deform_simplex_684_pent`、
`deform_planar`、`deform_planar_second_version` 这 3 条"前置"**根本不在根的路径上**（它们是死胡同，
唯一下游 `*_exists` 无人引用），而路径上另有 **11 条背景未列的 sorry 件**（真实施工面 19 件、约 2253 Lean 行），
其中 `WNWSHJT_ALT_p21` 因 `REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE` 全库缺失而是 **DEFHOLE**；
更关键的是 **`mainNonlinearTerminalV11_p21`（`LA21:140`）是可反驳的假命题**（探针 `not_p21_anchor`
以标准三 axioms 得证），因此本体当前**只需 5 行 `ex falso` 就能"转绿"但完全空真**——这必须先由编排者裁决，
否则整个 2-β 施工要么空转、要么白做；在此前提下唯一无争议的产出是 **W1 = `tau3_azim_p21` +
`tau3_taum_nonplanar_p21` + `azim_dominated_split_p21` 三件小簇（HOL 61 行 → 约 82 Lean 行，
其中 2 件已用探针编译通过、输入全绿）**，可在一条车道 1.5–2h / 25–40 调用内独立交付并落库。

---

## 1. 分布（8 件，按 class）

| class | 件数 | 件 |
|---|---|---|
| **S**（≤150 Lean 行） | **2** | `deformation_BBs_ALT_p21`(123)、`tau3_azim_p21`(27) |
| **M**（150–450） | **3** | `deform_simplex_decrease_edge23_p21`(251)、`deform_simplex_684_pent_p21`(367)、`deformation_BBs_p21`(234) |
| **L**（>450） | **1** | `general_482_deformation_p21`(864) ← **最大单件** |
| **BLOCKED** | **2** | `deform_planar_p21`(~463，需 3 件本文件内 sorried kit)、`deform_planar_second_version_p21`(~471，同) |
| **DEFHOLE** | **0** | （注：路径上的 `WNWSHJT_ALT_p21` 是 DEFHOLE，但不在 8 件内） |

- 最大单件：**`general_482_deformation_p21`，Lean 估 864 行**（`LocalAuto21.lean:1178`，HOL 640 行）。
- 次大：`deform_planar_second_version_p21` 471 行（但 BLOCKED 且**不在路径上**）。

## 2. 第一波建议

**W1 = `tau3`/azim 小件簇（3 件，全部在根路径上）**

| 件 | Lean 锚 | HOL | Lean est | 状态 |
|---|---|---|---|---|
| `tau3_azim_p21` | LA21:1164 | 20 | ~27（实测 15 行） | **探针编译通过** |
| `tau3_taum_nonplanar_p21` | LA21:1152 | 21 | ~30 | 输入全绿（未端到端实测） |
| `azim_dominated_split_p21` | LA21:665 | 20 | ~27（实测 12 行） | **探针编译通过** |

- 合计 **HOL 61 行 → Lean ≈ 82 行**（1.35×）。
- 预估 **1.5–2 小时 / 25–40 调用**（远低于 3h / 120 调用上限）。
- 验收：`LocalAuto21` own-sorry **29 → 26**；三件 `#print axioms` = `[propext, Classical.choice, Quot.sound]`。
- 波间前置：**无**（三件不引用任何其它 sorry 件，也都不使用 `h : mainNonlinearTerminalV11_p21`）。
- 止损：`tau3_taum_nonplanar` 若 60 调用未闭，W1 降为 2 件（40 HOL / ~55 行），仍可独立落库。

## 3. 闭本体后"只差它"的锥内件

**严格意义：0 条。**

6 条被解锁件里，没有一条在闭了 `general_482` 后能自动转绿：
- `JCYFMRP_p27`（LA27:495）：**最接近**——第二前置 `SCS_M_LE_1_p27` 实测 GREEN，但还差
  ① `LocalAuto27` 目前 **不 import `LocalAuto21`**；② `p21_anchor`（`LocalConcl.lean:1994`，本身 sorry）。
- `MM_4I2_IMP_4T2_4T1_p33`（LA33:2450）：还差 `EDGE_EQ_2_4I2_ALL` 等 4 件自己的子链（全 sorry）
  + LA33 不 import LA21（实测 `CJBDXXN_p21` unknown identifier）。
- `TFITSKC_p27`：还差 `TFITSKCv1_p27`（实测 TAINTED，与根本体无关）。
- `SCS_4I2_IMP_SCS_4T1_p33` / `SCS_4I1_IMP_SCS_4I2_p33`：各差独立 case bank / b-table 论证。
- `CQAOQLR_p16`：差 TFITSKC + MM_SCS_OPP/OPP_IS_SCS/CHANGE_*_SCS_MOD 整条装配链。

"差根一件 + 接线/anchor" 的：**1 条（`JCYFMRP_p27`）**。

## 4. 前置可并行性

- **可并行（两波同时开）**：`tau3_azim` 与 `deformation_BBs`/`deformation_BBs_ALT` 链**零交叉引用**
  （`tau3_azim` 的 HOL 体不引用任何 `let`）；`deform_simplex_decrease_edge23` 与 BBs 链也独立。
- **串联（不可并行）**：`deformation_BBs` → `deformation_BBs_ALT`（HOL:2270 `MATCH_MP_TAC deformation_BBs`，
  **是串联不是互替**）；`simplex_unique` → `mk_simplex_uniq` → `decrease_edge23`。
- `deform_planar` 与 `deform_planar_second_version` 共用同一套 3 个 sorried kit 件，并行无收益。

## 5. 三个必须上报的前置事实

1. **编码地雷（最高优先）**：`mainNonlinearTerminalV11_p21` 可反驳（`not_p21_anchor` GREEN）。
   → 本体可 5 行 `ex falso` 转绿但空真；`LocalConcl.lean:1994` 的 `p21_anchor := sorry` 会成为
   "已证矛盾"；`_p18` twin 同病。**需裁决 R-ex（跳施工，承认空真）还是 R-fix（先重编码）**。
2. **路径比背景描述大**：真实 gating = **19 件 / ~2253 Lean 行**，不是 7 件；其中 3 条"前置"是死胡同。
3. **`WNWSHJT_ALT` 是 DEFHOLE**：`REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE` 全库不存在，
   堵死 `azim_assumption_reduction`（380 HOL 行）。补这条引理是 W4 的隐藏前置。

## 6. 交付物

- `PIECES.tsv` — 8 件 × 10 列台账（Lean 行 / HOL 锚+块行数 / Lean 估算 / 当前 axioms / 自身依赖 / class / 是否在路径 / 备注）
- `WAVES.md` — W1–W5 波次切分、真实 19 件 gating 表、并行性、止损点
- `UNLOCK.md` — 6 条解锁件逐件判定
- `EVIDENCE.md` — 全部探针源码与原文输出（含 2 条**编译通过**的可行性证明骨架）
- `DELIVERY.md` — 本文件
