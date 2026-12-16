# DELIVERY — lane `la14-tower-w6`（LA14 塔波 6：ZLZTHIC 主箭头）

- 基线 HEAD：`66b40092`（`git log -1`；`Head.lean` sha256
  `70f2f23ccfb1c7096672e52d287a8a11c9d75fdc647d0f63dc2aecaac524e0d9`，与波 5 的
  `Work.lean` 逐字节相同 = HEAD 态）。
- 工作区 `/tmp/la14-tower-w6/`；主仓 **tracked 零改动**（`git status --porcelain` 空）。
- 全程 standalone `lean`（禁 `lake build` / `auto_gate.sh` / 官方地图）；`nice -n 19`；
  自有 lean 并发 = 1。`LEAN_PATH` 取自 `lake env printenv LEAN_PATH`（含 Mathlib 缓存 +
  `V3Coe.olean`）。
- 交付物落 `~/c17_backup/lane_snapshots/la14-tower-w6/`。

## 0. 一句话结论

**主箭头 `ZLZTHIC_p14` 未闭**：其 HOL 正本证法是一次 5 件组装
（`zlz_reduction` ← `zlz_generic` / `zlz_wedge_skolem` / `zlz_wedge_boundary` / `zlz_azim`），
5 件在 HEAD 全是 `sorry`，本波**只闭掉其中 1 件**（`zlz_wedge_skolem_p14`，纯有限性/Skolem，
主箭头直接前置）；其余 4 件是 155–612 行 HOL 的几何巨人，且其外部债主要卡在
**扇词汇表（LocalAuto1 `LocalFan` ≠ LocalAuto5/6/9 的 `localFan_p2`）** 未搭桥。
组装本身已实证可编译（探针 `logs/p2_mainarrow_axioms.log`：RC=0，但
`#print axioms ZLZTHIC_p14` = `[propext, sorryAx, Classical.choice, Quot.sound]`），
按「禁 sorry 搬移 + 每件恰标准三」纪律**不入库、不计闭**。

**本波实际闭合 3 件（own-sorry 29 → 26）**：
`zlz_wedge_skolem_p14`（主箭头直接前置）、`azim_lt_pi_cross_p14`、`vuy4_p14`
（后两件为 XIV 链根层依赖对）。三件 `#print axioms` 均恰标准三。

## 1. 只读侦察：29 条 own-sorry 台账（HEAD `66b40092`）

记号：`✅w6` = 本波闭；`✗` = 仍 sorry；`++` = 本波之前已闭（非 sorry）。
「依赖」= 正本 HOL 证明里出现、且在本文件有对应 `_p14` 的定理（HOL 正本行号见括号）。

| # | Lean 定理（HEAD 行号） | HOL 锚 | 本文件内直接依赖 | 外部/跨文件债（关键） | 状态 |
|---|---|---|---|---|---|
| 1 | `wedge_ge_cross_p14` (894) | hl:85 | `COLL_IFF_COLL_CROSS2` ++ | `WEDGE_GE_EQ_AFF_GE`（LA5，`_p2` 词汇表）、sin-AZIM 恒等 | ✗ |
| 2 | `azim_lt_pi_cross_p14` (899) | hl:107 | 无 | `JBDNJJB`（Planarity，已可用）、`sin_azim_pos` 私孪生 | **✅w6** |
| 3 | `generic_alt_p14` (905) | hl:142 | `azim_cross_0` ++、`wedge_ge_cross` ✗ | `WEDGE`/`aff` 展开 | ✗ |
| 4 | `vuy4_p14` (969) | hl:319 | `azim_lt_pi_cross` ✅w6、`vuy1` ++ | 三重积恒等（Mathlib `triple_product_permutation`） | **✅w6** |
| 5 | `ybt_inj_p14` (990) | hl:358 | `cross_independent`/`vuy1`/`vuy3` ++ | `Topology.th`（≈ `azim_eq_azim_iff` ++）、`AFF_GT/GE_2_1` 展开 | ✗ |
| 6 | `YBTASCZ1_p14` (1108) | hl:516 | `ECAU_aff_ge`/`collinear_cross`/`ybt_inj_0` ++、`ybt_inj` ✗ | `AZIM_BASE_SHIFT_LE`/`AZIM_CYCLE_PROPERTIES`/`AZIM_RANGE`（`azim` 周期套件） | ✗ |
| 7 | `YBTASCZ2_p14` (1119) | hl:624 | `YBTASCZ1` ✗、`vuy4` ✅w6、`collinear_cross` ++ | 同上 | ✗ |
| 8 | `YBTASCZ3_p14` (1129) | hl:656 | `YBTASCZ1` ✗、`collinear_cross` ++ | 同上 | ✗ |
| 9 | `KCZXLLE_p14` (1139) | hl:681 | `ECAU_aff_ge`/`vuy1`/`vuy3` ++、`YBTASCZ2`/`YBTASCZ3` ✗ | 同上 | ✗ |
| 10 | `KCZXLLE_SYM_p14` (1150) | hl:931 | `KCZXLLE` ✗ | — | ✗ |
| 11 | `NHCXLRV_p14` (2172) | hl:1209 | `azim_pos_iff_nz` ++、`azim_real_continuous_on` ++w5 | `WEDGE_SIMPLE`（wedge↔azim）、`continuous_preimage_open` | ✗ |
| 12 | `NHCXLRV_ALT_p14` (2184) | hl:1268 | `NHCXLRV` ✗ | `f _ 0 = _`（`Deformation` 直接可给） | ✗ |
| 13 | `WNWSHJT_p14` (2195) | hl:1295 | `azim_pos_iff_nz` ++、`azim_real_continuous_on` ++w5 | `continuous_preimage_open` | ✗ |
| 14 | `LOFA_IMP_INANGLE_EQ_AZIM_p14` (2206) | hl:1325 | 无（纯扇结构） | `EXISTS_INVERSE_OF_V`/`IVS_RHO_IDD`/`LOCAL_FAN_RHO_NODE_PROS2`/`LOFA_IMP_EE_TWO_ELMS`（LA5/6，`_p2` 词汇表） | ✗ |
| 15 | `deformation_rho_node1_equivariant1_p14` (2213) | hl:1353 | 无 | `DETER_RHO_NODE`（LA5/8，`_p2`）、`LOCAL_FAN_RHO_NODE_PROS2` | ✗ |
| 16 | `deformation_ivs_rho_node1_equivariant1_p14` (2224) | hl:1381 | 无 | `IVS_RHO_NODE1_DETE`/`IVS_RHO_NODE_V_IN_FF`（`_p2`） | ✗ |
| 17 | `zlz_reduction_p14` (2241) | hl:1418 | 无（h5/h6/h7 已提参） | `LOCAL_FAN_FINITE_FF`/`LOCAL_FAN_IMP_FAN`/`LOFA_IN_E_IMP_IN_FF`/`HAS_SIZE_2_EXISTS2`（扇组合学，`_p2`） | ✗ |
| 18 | `zlz_azim_p14` (2283) | hl:1664 | `LOFA_IMP_INANGLE_EQ_AZIM`/`WNWSHJT`/`deformation_{rho,ivs}_*` ✗、`deformation_subset`/`real_interval_contains_0_ball` ++ | `AZIM_IN_FAN_RHOND_IVS_RHOND`/`INTERIOR_ANGLE1_POS`/`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`/`LOFA_IMP_NOT_COLL_IVS`（`_p2`） | ✗ |
| 19 | `zlz_generic_p14` (2294) | hl:1852 | `NHCXLRV`/`generic_alt` ✗、`COLL_IFF_COLL_CROSS2`/`NONPLANAR_OPEN` ++ | `LOCAL_FAN_CHARACTER_OF_RHO_NODE2`/`LOFA_IMP_V_DIFF`（`_p2`）、`CONTINUOUS_CROSS` | ✗ |
| 20 | `zlz_wedge_skolem_p14` (2305) | hl:2007 | 无（`fan1` 给 `V.Finite ∧ V ≠ ∅`） | 无（本波自足） | **✅w6** |
| 21 | `zlz_wedge_refl_p14` (2332) | hl:2085 | `deformation_{rho,ivs}_*` ✗、`wedge_ge_refl` ++ | `FST_LST_IN_WEDGE_GE`/`WEDGE_IN_FAN_RHOND_IVS_RHOND`/`XRECQNS_UPDATE` | ✗ |
| 22 | `zlz_wedge_open_p14` (2344) | hl:2133 | `NHCXLRV_ALT`/`zlz_wedge_refl` ✗、`deformation_*`/`deformation_subset` | `WEDGE_SUBSET_WEDGE_GE`/`Nkezbfc_local` 等 | ✗ |
| 23 | `PROPERTIES_GENERIC_LOCAL_FAN_ALT_p14` (2358) | hl:2217 | 无（HOL 一行引用外部件） | `Nkezbfc.PROPERTIES_GENERIC_LOCAL_FAN`：仓库有 `PROPERTIES_GENERIC_LOCAL_FAN_p9`（LA9），但陈述用 `localFan_p2`/`generic_p2` ≠ 本文件 `LocalFan`/`Generic` | ✗ |
| 24 | `XIV_DEFORMATION_p14` (2396) | hl:2259 | `SKOLEM_EPSILON`/`azim_pos_iff_nz` ++ | `NONCOLLINEAR_OPEN`（≈ `NONPLANAR_OPEN` ++）、`REAL_CONTINUOUS_ATREAL_{AZIM,DIHV}_COMPOSE`（**ABSENT**）、`AZIM_EQ_0_GE_ALT2` | ✗ |
| 25 | `XIV_ECAU_p14` (2420) | hl:2562 | `KCZXLLE_SYM` ✗、`XIV_DEFORMATION` ✗ | `AZIM_DIHV_SAME_STRONG`（LA7）、`Polar_fan` | ✗ |
| 26 | `coplanar_cross_scale_p14` (2647) | hl:2745 | `coplanar_in_affine_hull` ++ | 平面/维数理论（本文件 kit 内可望自足） | ✗ |
| 27 | `XIV_ECAU_BACK_p14` (3020) | hl:2938 | `KCZXLLE_SYM`/`XIV_DEFORMATION`/`coplanar_cross_scale` ✗、`azim_cycle_neg`/`azim_cycle_scale`/`cyclic_set_scale` ++w5 | `AZIM_DIHV_SAME_STRONG`、`AFF_GT_2_1` | ✗ |
| 28 | `zlz_wedge_boundary_p14` (3046) | hl:3130 | `PROPERTIES_GENERIC_LOCAL_FAN_ALT`/`XIV_ECAU`/`XIV_ECAU_BACK`/`zlz_azim`/`zlz_wedge_open`/`zlz_wedge_refl`/`deformation_*` ✗ | `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM_IVS`/`IN_AFFINE_KY_LEMMA1`/`EGHNAVX`（**ABSENT**） | ✗ |
| 29 | **`ZLZTHIC_p14`（主箭头）** (3061) | hl:3742 | `zlz_azim` ✗、`zlz_generic` ✗、`zlz_reduction` ✗、`zlz_wedge_boundary` ✗、`zlz_wedge_skolem` ✅w6 | 见 §2 | ✗ |

（HEAD 全部 own-sorry = 29，`grep -cE '^ *sorry *$'`；`wedge_ge_refl`、`SKOLEM_EPSILON`、
`deformation_subset`、`real_interval_contains_0_ball`、`azim_0_as_closed`、`azim_pos_open`、
`azim_real_continuous_on`、`azim_cycle_neg`、`coplanar_in_affine_hull`、`NONPLANAR_OPEN`、
`COLL_IFF_COLL_CROSS2`、`cyclic_set_scale`、`projection_scale`、`azim_cycle_scale`、
`IDENTIFY_AZIM_CYCLE_SIMPLE`、`azim_cycle_distinct` 等在 HEAD 已闭。）

### 1.1 `ZLZTHIC_p14` 主箭头与直接前置

源码核实（勘误：注记与实际一致，无名字/位置偏差）：`ZLZTHIC_p14` 在
`lean/Kepler/Text/LocalAuto14.lean:3061`，陈述逐字形匹配
`LocalAuto1.ZLZTHIC_concl`（`LocalConcl.ZLZTHIC_discharged` 已接线）。

HOL 正本证法（`ZLZTHIC.hl:3742-3776`，39 行）就是一次组装：

```
ZLZTHIC  ←  zlz_reduction (h5 := zlz_generic, h6 := zlz_wedge_skolem(zlz_wedge_boundary), h7 := zlz_azim)
```

**直接前置 5 件的 HEAD 状态**：

| 前置 | HEAD 状态 | HOL 体量 | 本波 |
|---|---|---|---|
| `zlz_reduction_p14` | sorry | hl:1418-1664（246 行） | ✗ |
| `zlz_generic_p14` | sorry | hl:1852-2007（155 行） | ✗ |
| `zlz_wedge_skolem_p14` | sorry | hl:2007-2085（78 行） | **✅ 闭** |
| `zlz_wedge_boundary_p14` | sorry | hl:3130-3742（**612 行**） | ✗ |
| `zlz_azim_p14` | sorry | hl:1664-1852（188 行） | ✗ |

### 1.2 本波可闭集合与依赖序

本波只读盘点后的**分层依赖序**（同层可并行；箭头 = 需要先闭）：

- **L0（陈述级不依赖任何 sorry 件）**：`azim_lt_pi_cross`（✅w6）、`zlz_wedge_skolem`（✅w6）、
  `ybt_inj`、`wedge_ge_cross`、`NHCXLRV`、`WNWSHJT`、`LOFA_IMP_INANGLE_EQ_AZIM`、
  `deformation_rho_node1_equivariant1`、`deformation_ivs_rho_node1_equivariant1`、
  `zlz_reduction`、`PROPERTIES_GENERIC_LOCAL_FAN_ALT`、`XIV_DEFORMATION`、`coplanar_cross_scale`。
  *其中真正「预算内可闭」的只有前三件*；其余 L0 件的 L0 性是**表面**的——它们全部依赖
  本文件之外的扇/连续性引理（见 §1 外部债列），且多数只存在 `_p2` 词汇表版本。
- **L1**：`vuy4`（✅w6，← `azim_lt_pi_cross`）、`generic_alt`（← `wedge_ge_cross`）、
  `YBTASCZ1`（← `ybt_inj`）、`zlz_generic`（← `NHCXLRV`,`generic_alt`）、
  `zlz_azim`（← `WNWSHJT`,`LOFA_IMP_INANGLE_EQ_AZIM`,`deformation_*`）、
  `zlz_wedge_refl`（← `deformation_*`）。
- **L2**：`YBTASCZ2`（← `YBTASCZ1`,`vuy4`）、`zlz_wedge_open`（← `NHCXLRV_ALT`,`zlz_wedge_refl`）。
- **L3**：`YBTASCZ3`（← `YBTASCZ1`）、`KCZXLLE`（← `YBTASCZ2`,`YBTASCZ3`）。
- **L4**：`KCZXLLE_SYM`（← `KCZXLLE`）。
- **L5**：`XIV_ECAU`（← `KCZXLLE_SYM`,`XIV_DEFORMATION`）、
  `XIV_ECAU_BACK`（← `KCZXLLE_SYM`,`XIV_DEFORMATION`,`coplanar_cross_scale`）。
- **L6**：`zlz_wedge_boundary`（← L1 的 `zlz_azim`/`zlz_wedge_refl` + L2 `zlz_wedge_open` +
  L5 两件 + `PROPERTIES_GENERIC_LOCAL_FAN_ALT`）。
- **L7**：`ZLZTHIC`（← L6 `zlz_wedge_boundary` + L1 `zlz_azim`/`zlz_generic` + L0
  `zlz_reduction`/`zlz_wedge_skolem`）。

即：**主箭头最短闭合路径还需先闭 13 件**（含 4 个巨人 + 1 个 612 行边界巨人），
且 L0 中 7 件的外部债（`_p2` 词汇表桥 + `REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE`/`EGHNAVX`
未移植）是**前置工程**。

## 2. 主目标 `ZLZTHIC_p14`：状态 = 未闭（根因逐条）

1. **组装可行，但公理面脏**。把 HOL 的 39 行组装逐字翻译成 Lean 后，`Work.lean` 整文件
   RC=0 / 0 error，`ZLZTHIC_p14` 不再有 `sorry` 体，但：
   `#print axioms Kepler.Text.ZLZTHIC_p14` =
   `[propext, sorryAx, Classical.choice, Quot.sound]`
   （`logs/p2_mainarrow_axioms.log`）。按工单铁律 4（每闭一件恰标准三）**不能计闭**，
   故该体**未进入 kit**（避免 sorry 搬移/洗白）。探针文件保留为
   `probes/mainarrow_axioms.lean`。
2. **5 个直接前置中 4 个仍是巨人**：`zlz_reduction`(246)/`zlz_generic`(155)/
   `zlz_azim`(188)/`zlz_wedge_boundary`(612) 行 HOL；均非 50 行级小件。
3. **更深的根因是词汇表未搭桥**：这 4 件的外部 HOL 引理（`LOCAL_FAN_*`、`LOFA_*`、
   `WEDGE_IN_FAN_*`、`DETER_RHO_NODE`、`AXIM_IN_FAN_*` …）在本仓多数**已移植**，
   但落在 LocalAuto5/6/7/9 的 `localFan_p2`/`generic_p2` 词汇表；本文件用的是
   LocalAuto1 的 `LocalFan`（`hypermapOfFan` 编码）。仓库里已有的桥
   （`LocalAuto31:892`、`LocalAuto37:696` 的 `LocalFan → localFan_p2`）都不在本文件
   的 import 锥内（LA31 不 import LA14，可 import 但体量/风险大）。
   **建议下波先做**：把该桥以 `private` 形式落进 LA14（或把 LA14 的扇结构下沉到 LA5 词汇表），
   这是 4 个巨人共同的前置，一次投入解锁全部。
4. **另有 3 件外部引理全仓 ABSENT**：`REAL_CONTINUOUS_ATREAL_AZIM_COMPOSE`（`XIV_DEFORMATION`）、
   `EGHNAVX`（`zlz_wedge_boundary`）、`LOCAL_FAN_IMP_FAN`（`zlz_reduction`）——
   需就地补证或找等价件。

## 3. 本波闭件（3 件，逐件标准三）

| # | 件（Work.lean 行号） | 证明要点 | 体量 | `#print axioms` |
|---|---|---|---|---|
| 1 | `zlz_wedge_skolem_p14` (2407) | `ConvexLocalFan → LocalFan → FAN.fan1` 取 `V.Finite ∧ V ≠ ∅`；`choose` 出逐点 `e3 : V → ℝ`；`Set.exists_min_image` 在有限非空 `V` 上取 `e3` 最小值 `e3 v₀`；`-e3 v₀ < t < e3 v₀` 与 `e3 v₀ ≤ e3 v` 夹出每个 `v` 的 `e3 v` 窗口；x ∉ FF 支用 `⟨1, absurd⟩`。**纯有限性/Skolem，零新几何** | 22 行（含注释） | 标准三 |
| 2 | `azim_lt_pi_cross_p14` (927) | 退化支（`u1,u2` 或 `u1,u3` 共线）证 `azim = 0` 且混合积 `= 0`（`w5cA_collinear_cross3_eq` + `cross3_dotL`）；非退化支用 `JBDNJJB`（Planarity：`sin(azim) = t·((u1×u2)·u3)`，`t>0`）双向换算 `pos_of_mul_pos_right` ↔ `sin_pos_of_pos_of_lt_pi`；`0<sin ↔ azim∈(0,π)` 用私孪生 `w5cA6_sin_azim_pos`（LA21 `sin_azim_pos_p21` 的私有副本，避免重 import） | 33 行 + 私助件 31 行 | 标准三 |
| 3 | `vuy4_p14` (1053) | 消费 `vuy1`（`v = t0•u0 + t1•u1`，`t1>0`）；证 `((u0×u1)×u0)·u1 = (u0×u1)·(u0×u1) > 0`（`triple_product_permutation` + `inner_cross3_self_pos`）；展开得 `((u0×u1)×u0)·v = t1·‖u0×u1‖² > 0`；由 `azim_lt_pi_cross` 反推 `azim … < π` | 23 行 | 标准三 |

- own-sorry：**29 → 26**（`grep -cE '^ *sorry *$'`）。
- 私助件前缀：新增 1 件 `w5cA6_sin_azim_pos`（`private`，无公开 API 变更、无新 import）。

## 4. 公理面原文（`logs/r8_axioms.log`）

```
'Kepler.Text.zlz_wedge_skolem_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.azim_lt_pi_cross_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.vuy4_p14' depends on axioms: [propext, Classical.choice, Quot.sound]
```

（`probes/axioms.lean` = `Work.lean` + 三行 `#print axioms`；RC=0 / 0 error。）

主箭头探针（不入库，仅证据）：

```
'Kepler.Text.ZLZTHIC_p14' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

## 5. 交付物与验证底线

| 件 | 说明 |
|---|---|
| `kit-w6.diff` | kit 正本（对 `lean/Kepler/Text/LocalAuto14.lean`；**+121 / −3**，3 hunk：`azim_lt_pi_cross` 私助件+证明体、`vuy4` 证明体、`zlz_wedge_skolem` 证明体） |
| `Work.lean` | = HEAD + kit（standalone RC=0 / 0 error / **26 sorry**） |
| `Head.lean` | HEAD 原文快照 |
| `DELIVERY.md` / `Evidence.md` | 本件 / 证据档 |
| `logs/` | r0 基线（29 sorry）、r1-r4 skolem 四轮、r5-r7 azim/vuy4 三轮、r8 公理探针、r9 终态、p1/p2 主箭头探针 |
| `recon/` | 侦察原始台账（脚本产出） |

| 项 | 值 |
|---|---|
| `Work.lean` standalone（`logs/r9_final.log`） | **RC=0 / 0 error / 26 sorry** |
| 基线（`logs/r0_baseline.log`） | RC=0 / 0 error / 29 sorry / 13.6s |
| 逐轮 | r1 2 错 → r2 1 错 → r3 2 错 → **r4 0 错（skolem 闭）** → r5 4 错 → **r6 2 错** → **r7 0 错（azim+vuy4 闭）** |
| 三件 `#print axioms` | 均 `[propext, Classical.choice, Quot.sound]` |
| `git apply --check`（对 HEAD `66b40092`） | **PASS**（`Checking patch …` 无 fuzz/reject） |
| patch 复现 | HEAD 原文 + `patch -p1 < kit-w6.diff` 与 `Work.lean` **逐字节相同** |
| 主仓 | `git status --porcelain` **空**（零 tracked 改动；无新增未跟踪文件） |
| 陈述冻结 | diff 的 − 行只有 3 条 `sorry`；所有公开 theorem 陈述行均为 context，逐字未动 |

- `kit-w6.diff` sha256：`9f4c6c4321e54b6aa7ff5645eb63db71a0c7fa136fb59fde5e39e8a80561791f`
- `Work.lean` sha256：`39b434277abc9199718ab821401c7291c7e5fbccc226c8af2c136ac103788655`
- `Head.lean` sha256：`70f2f23ccfb1c7096672e52d287a8a11c9d75fdc647d0f63dc2aecaac524e0d9`

## 6. 预算自报

- 工具调用 ≈ 70/120（自估）；wall ≈ 35m/3h（会话 18:12 起；r0 基线 18:32、r9 终态 18:46）。
- 编译批次 13（基线 1 + skolem 4 + azim/vuy4 3 + 公理 1 + 终态 1 + 主箭头探针 2 + 归约探针 1），
  全部 `nice -n 19`、自有并发 1；零 `lake build`、零 `auto_gate.sh`、零官方地图。
- 主仓零写入。

## 7. 风险 / 边界

1. **主箭头未闭是结构性而非技巧性**：5 个直接前置里 4 个是 155–612 行 HOL 的巨人，
   本波预算（3h）不足以触碰；已把「组装正确」实证下来（探针 RC=0），下波接手时
   `ZLZTHIC` 体可直接采用 `probes/mainarrow_axioms.lean` 里的 10 行。
2. **词汇表债是主要瓶颈**（§2.3）：建议下波把「LA14 `LocalFan` → LA5 `localFan_p2`」桥
   作为首要目标（一次投入解锁 4 巨人外部引理的绝大多数），然后再按 L1→L7 推进。
3. `azim_lt_pi_cross` 的私孪生 `w5cA6_sin_azim_pos` 与 LA21 `sin_azim_pos_p21` 同构
   （未新增公开 API）；后续若 LA21 的件下沉到共享层，可去重（纯删除私有件 + 换名）。
4. `vuy4` 的 `htriple` 依赖 Mathlib `triple_product_permutation`（Pi 层）；本轮已用
   `dot3_eq_p14`/`coe_cross3_p14` 过桥，无 coe 残留风险。
5. `zlz_wedge_skolem` 的最小值取在 `e3 : V → ℝ`（`choose` 的 Skolem 函数）上，
   与 HOL `REAL_FINITE_MIN_EXISTS (IMAGE e3 V)` 语义一致；`V ≠ ∅` 由 `FAN.fan1` 保证，
   未新增有限性假设。
