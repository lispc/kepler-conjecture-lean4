# DELIVERY — k4c5m2-w1（L4：SCS_5M2_IMP_5T1 主目标 + K4c LA18 装配备选）

车道：k4c5m2-w1 ｜ 日期：2026-11-13 ｜ 基线 HEAD `65b64256ffe8bfda26ef0d4875e42bfc20bcb4ff`
工作区：`/tmp/k4c5m2-w1/` ｜ 产物：本目录 ｜ 改动文件：仅
`lean/Kepler/Text/LocalAuto18.lean`（`patch.diff`，+184/−11，4 hunks，`git apply --check` RC=0）

**基线漂移注**：施工期间 HEAD 前进两格（`a7e699d1` sc6i1close-w1、`24725045` la33keys-w1，
均锥内 LA33/LocalConcl 落库）。`git diff 65b64256 HEAD -- lean/Kepler/Text/LocalAuto18.lean`
为**空**，patch 在新 HEAD `24725045` 上 `git apply --check` 仍 RC=0。

## 判词

- **主目标 `SCS_5M2_IMP_SCS_5T1_p29`（LA29:3745）：BLOCKED**（单点阻塞在 `IUNBUIG_p18`，
  其外部卡点 `vv_split_azim_generic` / `LEMMA_6843920790_p22` 不在本车道范围；详见 §2、§4）。
  **`JLXFDMJ` 缺口确实已被 `c8172dd0` 的 `JLXFDMJ_ge4_p27` 补上**，但它不是 5T1 链的最后一块。
- **备选（K4c LA18 内部装配件）：3 件真证，标准三**：
  `ARCV_ADD_AFF_GE_p18` / `planar_deform_dist_p18` / `azim_dih_y_p18`。
  LA18 in-file sorry **7 → 4**，删除面恰等于被真证的三条声明（3 个 `sorry` 体 + 8 行注释）。
- 余 4 件判 BLOCKED（精确到行，§4）：`deform_pent_exists_p18` / `coplanar_cross_reduction_p18` /
  `azim5_reduction_p18` / `IUNBUIG_p18`。

## 1. 主目标 `SCS_5M2_IMP_SCS_5T1_p29` 侦察结论（机器证据）

定理（LA29:3745，陈述零改动，body `sorry` 原状）：

```lean
theorem SCS_5M2_IMP_SCS_5T1_p29 : main_nonlinear_terminal_v11 →
    ∀ v : ℕ → V3, v ∈ MMsV39 scs5M2 →
      (∀ i j, scsDiag 5 i j → cstab < dist (v i) (v j)) → MMsV39 scs5T1 ≠ ∅
```

HOL 正本 `lean/scripts/local/HIJQAHA.hl:3579-3945`（~370 行）的 Lean 侧逐件状态
（`#print axioms` 实测，见 `Evidence.md`）：

| HOL 步 | Lean 件 | 状态 |
|---|---|---|
| `SCS_5M2_IS_SCS/BASIC/K`、`SCS_5T1_IS_SCS/BASIC/K` | LA29/LA20 `*_p29` | ✅ 标准三 |
| `MMS_IMP_BBS`、`BBs_inj`、`CARD_V_EQ_SCS_K1`、`ITER_vv_rho_node1` | LA21/LA31/LA38 | ✅ 标准三 |
| `RRCWNSJ` | `RRCWNSJ_p26`（LA26:1343） | ✅ 标准三 |
| `JCYFMRP_V3` | `JCYFMRP_V3_p29`（LA29:3665） | ✅ 标准三 |
| `JLXFDMJ` | **`JLXFDMJ_ge4_p27`**（LA27:3042，`c8172dd0`） | ✅ 标准三（k=5 用 `norm_num` 供 `3<5`） |
| `h0_LT_B/B_LE_CSTAB/CARD_SCS_M/SCS_M/…` | LA29 `*_p29` | ✅ 标准三 |
| `PROPERTIES_GENERIC` | `PROPERTIES_GENERIC_p29`（LA29:3728） | ✅ 标准三 |
| `coplanar_aff_gt_simple` | `coplanar_aff_gt_simple_p18`（`8231788d`） | ✅ 标准三 |
| `EGHNAVX_SCS` | `EGHNAVX_SCS_p18`（`8231788d`） | ✅ 标准三 |
| `XWNHLMD_MM` | `XWNHLMD_MM_p26`（LA26:2523） | ✅ 标准三 |
| `BB_RHO_NODE_IVS`/`IN_V_IMP_AZIM_LESS_PI`/`AZIM_COND_FOR_COPLANAR`/`MMS_IMP_BBPRIME`/`JKQEWGV2`/`CIZMRRH`/`NUXCOEAv2` | LA3/LA5/LA6/LA22/LA26/LA28 | ✅ 探针抽检标准三 |
| **`Iunbuig.IUNBUIG`**（HOL:3738） | `IUNBUIG_p18`（LA18:1693） | ❌ **sorry**（BLOCKED，§4） |
| **`xrr_le_1553`**（HOL:3765,3800） | `xrr_le_1553_p29`（LA29:3699） | ❌ **sorry** |
| **`xrr_le_1553_BB`**（HOL:3763,3766） | `xrr_le_1553_BB_p29`（LA29:3708） | ❌ **sorry** |

⇒ 主目标**不是**「只缺 JLXFDMJ」。它的最后两步（IUNBUIG 收边 0、xrr 的 LP 界）
在 HEAD 仍为 sorry；`IUNBUIG_p18` 又是本波备选链的顶点。按工单「主目标被卡 → 转 LA18」
执行。**勘误（对工单/对 pq §9 行的补充）**：pq:163 记 5T1 依赖面「V3 + JLXFDMJ + IUNBUIG
+ xrr + EGHNAVX」中，V3/EGHNAVX/JLXFDMJ 三腿已全绿，剩余两腿是 IUNBUIG 与 xrr；
xrr 两件本身又是一条独立实数分析链（`ARCV_INEQUALTY`/`arcVarc`/`ACS_MONO_LE_EQ`/
`NOT_COL_EQ_UPS_X_POS` 在 Lean 树内均无同名件，需先立 4~6 条桥），故未在本波开）。

## 2. 本波交付（3 件真证，K4c LA18 内部装配件）

1. **`ARCV_ADD_AFF_GE_p18`**（HOL `IUNBUIG.hl:44`；LA18:426）
   `arcV u v x + arcV u x w = arcV u v w`（`x ∈ affGe {u} {v,w}`）。
   路线：新私有桥 `p18_arcV_eq_angle`（`arcV` = Mathlib `EuclideanGeometry.angle`，
   与 PackingAuto7 `ARCV_ANGLE` 同款 4 行）+ 闭锥三分解：
   严格内点走 `ANGLES_ADD_AFF_GE`（LA7:767），两条边界射线各用
   `angle_smul_right/left_of_pos` 让一个加项归零。**无需新公理/新假设。**
2. **`planar_deform_dist_p18`**（HOL `IUNBUIG.hl:191`；LA18:457）
   平面变形保 `v₁v₂` 距离。路线（HOL 同构）：`coplanar_delta_y_zero_p18` 把共面
   转成 `deltaY = 0`；在保留的四条距离下 `deltaY` 展开成 `dist(f v₁t)(f v₂t)²`
   的非零二次（`deltaY/deltaX` 展开 + `ring`）；`quadratic_at_most_2_roots_p18`
   ⇒ 平方距离至多两个值；`Deformation` 的逐点连续性 ⇒ `ContinuousOn`，
   `real_continuous_finite_range_constant_p18` ⇒ 常值；`t=0` 处 `f v 0 = v` 定值。
3. **`azim_dih_y_p18`**（HOL `IUNBUIG.hl:1088`；LA18:1420）
   `azim = dihY(六距离)`。路线：`AZIM_DIHV_SAME_STRONG`（LA7:592）转 `dihV`，
   `DIHV_EQ_DIH_Y_4PT`（LA38:1455）转 `dihY`（后者自带 `ups_x` 正性）。
   `Collinear3` 前提与 `Collinear ℝ {…}` 定义等价，直接复用。

三件的 `#print axioms`（同文件内实测，原文见 `Evidence.md`）：

```
'Kepler.Text.azim_dih_y_p18'       depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.planar_deform_dist_p18' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.ARCV_ADD_AFF_GE_p18'  depends on axioms: [propext, choice, Quot.sound]
```

（`choice` = `Classical.choice`，标准三。）

## 3. 为什么这三件对 K4c 有杠杆

`IUNBUIG_p18` 的 DISCHARGES 面 = `azim5_reduction` / `deform_pent_exists` /
`a5,b5` 缩减 / `azim_dih_y` / `xrr` 单调 LP / `L13_LEMMA`。本波把其中三条
LA18 in-file sorry 摘掉（`azim_dih_y`、`planar_deform_dist`（`deform_pent_exists`
的胶合件）、`ARCV_ADD_AFF_GE`（IUNBUIG 内部角度加法律））。**LA18 sorry 7 → 4。**

## 4. BLOCKED 清单（逐件精确到行，全部现场复核）

| 件 | 位置 | 卡点（机器证据） |
|---|---|---|
| `deform_pent_exists_p18` | LA18:641 | 非共面支走 `deform_684_pent_exists_p21`（✅ 标准三）；**共面支必须走 `deform_planar_p21`（LA21:1799 body `sorry`）**——`deform_planar_exists_p21`（LA21:1799 起）虽是项证明，但探针实测 **带 `sorryAx`**（搬债，不洁净）。⇒ 需先真证 `deform_planar_p21`（HOL `CUXVZOZ.hl:1030`，340 行 giant，含 `mk_planar_unique`） |
| `coplanar_cross_reduction_p18` | LA18:790 | 未做。HOL `IUNBUIG.hl:477-660` 两分支：`azim=0` 支可走 `EGHNAVX_SCS_p18` 结论 4 + 重心式 + `CROSS_LMUL/DOT_POS_LT`（可行）；**`azim=π` 支是全局矛盾论证**（`V ⊆ affine hull {0, v i, v(i+k-1)}` vs `FEKTYIY`），需 `PERIODIC_IMAGE_EQUAL`/`IN_AFFINE_KY_LEMMA1`/`AFFINE_HULL_3_GENERATED` 的 Lean 对应件（树内未见同名），估 200-300 行 + 高结构风险 |
| `azim5_reduction_p18` | LA18:1602 | 外部 `vv_split_azim_generic`（LA38:2669 body `sorry`，注记 BLOCKED：需 `EGHNAVX1_ALT` + `sum4_azim_fan` TopologyFan 车道）；**不在本车道范围** |
| `IUNBUIG_p18` | LA18:1707 | 顶点：= `azim5_reduction` + `coplanar_cross_reduction` + `deform_pent_exists` + `L13_LEMMA`（✅）+ 本波三件（✅）+ `xrr` LP 界。前三条 BLOCKED ⇒ IUNBUIG BLOCKED（同 k4cprep-w3 判词，未变） |
| `LEMMA_6843920790_p22` | LA22:3916 | body `sorry`（同族 `LEMMA_4828966562_p22` 已证可照抄）。**外部**，报告即可 |
| `vv_split_azim_generic` | LA38:2669 | body `sorry`。**外部**，报告即可 |
| `xrr_le_1553_p29` / `xrr_le_1553_BB_p29` | LA29:3699 / 3708 | 主目标最后两输入，body `sorry`。核心件依赖 `ARCV_INEQUALTY`/`arcVarc`/`ACS_MONO_LE_EQ`/`ACS_NEG`/`NOT_COL_EQ_UPS_X_POS`，Lean 树内均无同名件（`#check` 全树 rg 无命中），需先立桥。**建议单独立 lane** |

## 5. 建议编排动作

1. **落库本 patch**（LA18 +184/−11，纯证明体 + 3 行 `#print axioms`，陈述零改动；
   删除面 = 3 条被真证声明的 `sorry`）。
2. `deform_planar_p21`（LA21，HOL CUXVZOZ.hl:1030）单独立 wave——它同时解除
   `deform_pent_exists_p18` 与 IUNBUIG 的一条腿；`deform_planar_exists_p21` 的
   「已证」判词需加 **「`sorryAx` 搬债」** 限定（本次实测）。
3. `coplanar_cross_reduction_p18` 另立 wave（含 `azim=π` 全局矛盾支的 Lean 桥）。
4. 主目标 5T1 要真正收口，仍需：IUNBUIG（上面三 wave）+ `xrr_le_1553` 链（独立 wave）。
   `JLXFDMJ_ge4_p27` 已就位，不再是卡点。

## 6. 环境与方法（新规全守）

- 同时 ≤1 lean/本车道（每轮 `guard_wait`，`GUARD_LEAN_MAX=1 GUARD_MEM_MAX_GB=20`；
  期间他车道占用时自动等待，未杀任何进程）；`lake env lean --root=/tmp/k4c5m2-w1/src -o …`
  单文件岛编（零 `lake build`、零 `auto_gate`、零地图仪器）。
- 编译 8 轮，单轮 ~14-20 s，pressure 全程 1。产物：`patch.diff`、`DELIVERY.md`、
  `Evidence.md`、`b/`（起点副本 + 最终文件副本）、`logs/`（各轮 compile/probe 原文）。
- 主仓 tracked 零改动、零 commit/push。
