# capstone-w3 交付（M0b 第三件：151 条已净未物化出口，三根残余 capstone + Assembly 接线）

## 一句话结论

LA28 / LA34 / LA6 三个文本塔在开工 HEAD `da9b5fd4` 上**全量 clean 公开出口**
（`#print axioms` 恰标准三、无 sorryAx、无私有引用、theorem-kind、非宇宙多态）
减去全部已有 capstone 已收录集合（LA28 w1 42 + w2 14、LA34 w1 52 + w2 9、
LA6 w1 16）后，剩余 **151 条**从未物化的干净出口（50 / 28 / 73）已各自收束为一根
capstone（`la28_capstone_w3` / `la34_capstone_w3` / `la6_capstone_w2`），
三根 `#print axioms` 均恰为标准三 `[propext, Classical.choice, Quot.sound]`；
LocalConcl 副本 standalone 编译 RC=0 / 0 error（+1605 行纯插入），Assembly
副本在 `hla6` 之后纯插入 3 行 `have` 后 RC=0 / 0 error，根定理公理面与 HEAD
基线逐字相同（628 行，sha256 `97fba420…`），新 Assembly olean 的 strings 中
三个新 capstone 名 0→1；两个 kit 均 `git apply -p1` 通过、删除面为 0。

## 1. 三根残余 capstone 与出口表

| capstone | 模块 | 出口数 | `#print axioms`（独立探针） |
|---|---|---|---|
| `la28_capstone_w3` | LocalAuto28 | 50 | propext, Classical.choice, Quot.sound |
| `la34_capstone_w3` | LocalAuto34 | 28 | propext, Classical.choice, Quot.sound |
| `la6_capstone_w2` | LocalAuto6 | 73 | propext, Classical.choice, Quot.sound |
| **合计** | | **151** | |

出口清单（源声明顺序；括号内为开工 HEAD `da9b5fd4` 源文件行号）：

```text
la28_capstone_w3 50
NORM_LE_2_IN_BBS_p28 (LA28:185), MMS_IMP_BBS_p28 (LA28:193), MMS_IMP_BBPRIME_p28 (LA28:198),
DEFORMATION_DIST_LE_MK_A_p28 (LA28:888), DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_p28 (LA28:903),
DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28 (LA28:984), V3_DEFOR_IN_AFF_GT_V1_MK_p28 (LA28:1014),
V3_DEFOR_INCREASING_IN_ANGLE_p28 (LA28:1182), DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_p28 (LA28:1323),
DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_p28 (LA28:1368), DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28 (LA28:1520),
DIST_V3_DEFOR_EDGE_SUC_p28 (LA28:1567), DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28 (LA28:1627),
DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_p28 (LA28:1660), DEFORMATION_V3_DEFOR_NOT_IN_V_MK_p28 (LA28:1709),
DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_p28 (LA28:1720), DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_p28 (LA28:1758),
V3_DEFOR_DEFORMATION_V5_p28 (LA28:3881), DEFORMATION_LUNAR_AFFINE_HULL_MK_p28 (LA28:4045),
CARD_FF_EQ_V3_DEFOR_DEFORMATION_MK_p28 (LA28:4199), DSV_V3_DEFOR_EQ_MK_p28 (LA28:4218),
INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_p28 (LA28:4284), TAUSTAR_V3_DEFOR_MK_p28 (LA28:4345),
DEFORMATION_DIST_LE_MK_A_TWO_CASES_p28 (LA28:4461), DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK_TWO_CASES_p28 (LA28:4476),
DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28 (LA28:4533), DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1_TWO_CASES_p28 (LA28:4563),
DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK_TWO_CASES_p28 (LA28:4599), DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28 (LA28:4676),
DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28 (LA28:4711), DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28 (LA28:4724),
DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES_p28 (LA28:4756), DEFORMATION_V3_DEFOR_NOT_IN_V_MK_TWO_CASES_p28 (LA28:4806),
DEFORMATION_V3_DEFOR_NOT_IN_V_COM_MK_TWO_CASES_p28 (LA28:4817), DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_MK_TWO_CASES_p28 (LA28:4855),
V3_DEFOR_EQ_IN_FF_MK_TWO_CASES_p28 (LA28:4896), V3_DEFOR_EQ_IN_FF_MK_SYM_TWO_CASES_p28 (LA28:4971),
DEFORMATION_AZIM_V3_DEFOR_V1_MK_TWO_CASES_p28 (LA28:5098), V3_DEFOR_EQ_IN_FF_SUB_MK_TWO_CASES_p28 (LA28:5346),
V3_DEFOR_EQ_IN_FF_SUB_MK_SYM_TWO_CASES_p28 (LA28:5400), DEFORMATION_AZIM_V3_DEFOR_SUB_MK_TWO_CASES_p28 (LA28:5438),
V3_DEFOR_EQ_IN_FF_SUC_MK_TWO_CASES_p28 (LA28:5593), DEFORMATION_AZIM_V3_DEFOR_SUC_MK_TWO_CASES_p28 (LA28:5654),
V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28 (LA28:5863), V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28 (LA28:6012),
DEFORMATION_AZIM_V3_DEFOR_NOT_MK_TWO_CASES_p28 (LA28:6161), DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_MK_TWO_CASES_p28 (LA28:6404),
DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28 (LA28:6544), INTERIOR_ANGLE_SAME_V3_DEFOR1_MK_TWO_CASES_p28 (LA28:6682),
TAUSTAR_V3_DEFOR_MK_TWO_CASES_p28 (LA28:6744)

la34_capstone_w3 28
V3_DEFOR_DEFORMATION_p34 (LA34:1091), V3_DEFOR_IN_BALL_ANNULUS_DEFORMATION_p34 (LA34:1124),
HYPER_MM_COLLINEAR_p34 (LA34:1231), DEFORMATION_DIST_LE_V3_DEFOR_A_p34 (LA34:1317),
DEFORMATION_DIST_LE_V3_DEFOR_A_SUC_p34 (LA34:1334), DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_p34 (LA34:1406),
DEFORMATION_DIST_LE_V3_DEFOR_B_SUC_p34 (LA34:1520), xrr_decreasing_lt_p34 (LA34:1550),
exp_aff_gt_by_dot_p34 (LA34:1587), exp_aff_by_dot_p34 (LA34:1634), IN_AFF_EQ_DOT_E2_FAN_p34 (LA34:1652),
OPEN_RELA_AFF_GT_p34 (LA34:1669), V3_DEFOR_IN_AFF_GT_p34 (LA34:1771), V3_DEFOR_IN_AFF_GT_V1_p34 (LA34:1821),
xrr_increasing_le_p34 (LA34:1872), DEFORMATION_DIST_LE_2_p34 (LA34:1887), DEFORMATION_V3_DEFOR_EDGE_p34 (LA34:2140),
DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_p34 (LA34:2409), DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_b_p34 (LA34:2483),
DEFORMATION_V3_DEFOR_NOT_IN_V_p34 (LA34:2573), DEFORMATION_V3_DEFOR_NOT_IN_V_V1_p34 (LA34:2611),
DEFORMATION_V3_DEFOR_NOT_IN_V_COM_p34 (LA34:2632), DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1_p34 (LA34:2658),
DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_p34 (LA34:2696), DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_V1_p34 (LA34:2712),
HYPER_MM_COLLINEAR_TWO_CASES_p34 (LA34:4567), DEFORMATION_DIST_LE_V3_DEFOR_A_COM_SUC_TWO_CASES_p34 (LA34:4661),
DEFORMATION_DIST_LE_BLL_V3_DEFOR_COM_TWO_CASES_b_p34 (LA34:5125)

la6_capstone_w2 73
arcV_eq (LA6:74), arcV_add_smul_sub (LA6:81), ACR_REFL (LA6:104), ARC_OPPOSITE (LA6:113),
ARCV_EQ_0 (LA6:125), ARCV_EQ_0_ORIGIN (LA6:130), ARCV_PI_OPPOSITE (LA6:138), DOT_0_ARCV (LA6:144),
ARCV_DEGENERATE (LA6:150), ARCV_DIRECTIONS (LA6:161), ARCV_ORI_DIRECTIONS (LA6:200),
REAL_NEG_MUL_EQ (LA6:208), NOT_EQ_0 (LA6:219), SIN_ARCV_EQ_0 (LA6:230),
COLLINEAR_SIN_ARCV_0 (LA6:237), COLL_AFF_GT_2_1 (LA6:253), COLL_EQ_DEPENDENT (LA6:277),
NORM1_NOT_0 (LA6:382), NORM_NORMIZE (LA6:395), NORM_CAUCHY_SCHWARZ_FRAC2 (LA6:413),
ARCV_BOUNDS (LA6:433), COS_ARCV_EQ_ARCV (LA6:438), SIN_ARCV_EQ_0_EQ_LAP (LA6:449),
ORTHONORMAL_NOT_COLLINEAR (LA6:477), GRAPH_IMAGE_IMAGE (LA6:510), LUNAR_DEFORM_ORIGIN (LA6:527),
CVLF_COLLINEAR_CIRCULAR_LUNAR (LA6:531), TOW_REAL_EXISTS_COMBINED (LA6:542),
CONTINUOUS_FUNS_DISTINCT_POINTS (LA6:555), CONTINUOUS_TWO_POINTS_DISTINCT (LA6:578),
CONTINUOUS_ATREAL_DISTINCT (LA6:585), CON_ATREAL_REAL_CON (LA6:694), CON_ATREAL_REAL_CON2 (LA6:698),
CON_ATREAL_REAL_CON2_REDO (LA6:702), FAN_E_SUB_V (LA6:854), LOCAL_E_SUB_V (LA6:860),
EDGE_NOT_INTER_WITH_WEDGE (LA6:866), AFF_GE11_SUB_AFF2 (LA6:883), AZ_REFL11 (LA6:915),
AZIM_POS_IMP_SUM_2PI (LA6:994), FST_LST_IN_WEDGE_GE (LA6:1006), EE_UNION (LA6:1013),
EE_SING_SING (LA6:1018), IN_DARTS_EXTENSION (LA6:1030), LOCAL_RHO_NODE_PAIR_E (LA6:1037),
LOFA_IMP_ITER_RHO_NODE_ID2 (LA6:1120), CARD_IS_LEAST_CYCLE (LA6:1351),
LOCAL_FAN_RHO_NODE_IVS (LA6:1384), LOCAL_FAN_IVS_IN_V (LA6:1404),
LF_AZIM_CYCLE_EQ_IVS_ND (LA6:1412), AZIM_IN_FAN_RHOND_IVS_RHOND (LA6:1419),
LOFA_IMP_EE_TWO_ELMS_INS_ND (LA6:1430), WEDGE_IN_FAN_RHOND_IVS_RHOND (LA6:1435),
IVS_RHO_NODE_DIFF_ID (LA6:1446), POINT_PRESENTED_IN_RHOND1 (LA6:1457),
CARD_V_TWO_HAFL_CIRCLE (LA6:1506), DIFFERENCE_IMP_LT_CARDV (LA6:1544),
LT_CARD_MONO_LOFA (LA6:1560), DIST_TRIANGLE_AS_ABS (LA6:1732), REAL_POS_LT_MUL (LA6:1739),
COS_ARCV (LA6:1783), REAL_CONTINUOUS_ATREAL_IMP_MUL_FUN (LA6:1792),
REAL_CONTINUOUS_ATREAL_POW_2 (LA6:1797), CONSTANCE_FUN_CONTINUOUS (LA6:1805),
REAL_CONS_IMP_SCALAR_MUL (LA6:1809), CONS_IMP_SO_IVS (LA6:1814), REAL_CONS_IMP_SUM_CONS (LA6:1818),
REAL_CONS_IMP_SCALAR_MUL_ALT (LA6:1822), CONTS_FUN_CONTINUOUS_ATREAL (LA6:1827),
REAL_CONS_STILL_DIFF (LA6:1831), UPS_X_CONTS_FUNC (LA6:1848),
CONTINUOUS_PRESERVE_COLLINEAR (LA6:1916), EACH_ELM_PRESERVED_IMP_ALLL (LA6:1948)
```

**去重说明**：delta 与 HEAD LocalConcl 中**全部 21 根** capstone 的逐条 conjunct
名集合交集为 **0**（不止本模块的 w1/w2；含 `localconcl_wire_capstone_w1/w2`、
`la35/la36/la38/la13/la18/la19/la22/la5/la9` 等全部 capstone 均 0 重叠，见
`logs/dedup_report.txt`）。三个新名字在 HEAD LocalConcl 中均不存在（首次声明）。

**口径对齐（重要）**：workorder 的粗略预期 64 / 37 / 89 = “全量 clean − **w1
capstone**”。本车道按硬约束“与现有五个 capstone 的重叠 = 0”进一步减去 w2 已
收录的 14 / 9 / 16，得 50 / 28 / 73。核对：LA28 50+14=64、LA34 28+9=37、
LA6 73+16=89，与 workorder 数字逐一对上。

## 2. 差集方法与去重

开工 HEAD `da9b5fd4`（工作树仅 `M docs/priority-queue.md`，与本车道无关）。

1. **全量枚举**：`LocalAuto28 / LocalAuto34 / LocalAuto6` 的公开顶层 theorem
   共 105 / 123 / 118 条（`logs/theorems_<tag>.txt`，源声明顺序）。
2. **清洁度实测**：standalone `#check @FQN` + `#print axioms FQN` 双探针
   （`logs/probe_sigs_<tag>.out` / `logs/probe_ax_<tag>.out`）。判据：axiom 面
   **恰为标准三** `{propext, Classical.choice, Quot.sound}`、无 sorryAx、无其它
   公理；语句无模块私有常量（`✝`）；声明 kind = `theorem`；非宇宙多态。
   结果：
   - LA28：105 条，clean 97（95 恰标准三 + 2 条已物化的子集面），sorried 8，
     宇宙多态 3（`modPeriodic_p28` / `modPeriodic2_first_p28` /
     `modPeriodic2_second_p28`，**均已在 w1 capstone 中**），私有 0，def-kind 0。
   - LA34：123 条，clean 90，sorried 33，宇宙多态 1（`modFold_p34`），私有 0。
   - LA6：118 条，clean 91，sorried 27，宇宙多态 2（`SET2_HAS_SIZE2` /
     `HAS_SIZE_2_EXISTS2`），私有 0。
   **151/151 条 delta 出口逐条实测恰为标准三**（不是子集；`logs/dedup_report.txt`
   与 §4 探针）。机械剔除数 = 0（delta 集合内没有任何被私有/def-kind/宇宙
   多态规则剔除的条目；这些规则只影响“从未 clean”的条目）。
3. **已有 capstone 集合**：解析 HEAD LocalConcl 中每根 capstone 的逐条 conjunct
   注释（`-- N. NAME (...)`）：LA28 w1 42 / w2 14、LA34 w1 52 / w2 9、
   LA6 w1 16；此外 LA28 w1 的 42 条 conjunct 中有 9 条是 `._abel_*` / `eq_*`
   辅助引理（不在公开 theorem 枚举内，早已物化）。本模块公开名并集
   47 / 61 / 16，全部仍是 clean。
4. **delta**：`clean − 私有 − 宇宙多态 − 已有 capstone`，源声明顺序：
   **LA28 50、LA34 28、LA6 73**（合计 151）。

## 3. 生成器、splice 与环境对齐

- 生成器：`scripts/gen_items.py`（由 capstone-refresh-w2 同款机械管线改写，
  零手抄）。输入 `logs/theorems_*.txt`、`logs/probe_sigs_*.out`、
  `logs/probe_ax_*.out`、`logs/delta_*.txt`；conjunct 文本 = 模块源声明签名
  逐字（在 binder/conclusion 分隔冒号处机械切分）；body = 出口常量装配；
  零新证明义务、零新 import。
- **LocalConcl 纯插入**：在最后一个列 0 `end Kepler.Text`（现 :13969）之前
  插入 **1605 行**（`git diff --numstat` = `1605 0`）：section doc + 三根
  `set_option maxHeartbeats 50000000 in` + docstring + 合取 theorem + 每根自带
  `#print axioms` 探针。三个模块在 LocalConcl 中均已 import（:499 / :505 /
  :511），零 import 变化。
- **环境对齐 scope**（纯插入，只作用于紧接声明）：LA6 复刻模块本地
  `open Kepler.Text.Fan`（LocalAuto6:48）；LA28 / LA34 无需。
- **printer-form 19 条**（源签名把变量留成 autoImplicit 自由变量，conjunct 取
  `#check @` 打印的完整签名，capstone 保持无参；逐条注释已标注）：LA28 4 条
  （`DEFORMATION_LUNAR_AFFINE_HULL_MK_p28`、
  `V3_DEFOR_EQ_IN_FF_NOT_MK_TWO_CASES_p28`、
  `V3_DEFOR_EQ_IN_FF_NOT_MK_SYM_TWO_CASES_p28`、
  `DEFORMATION_LUNAR_AFFINE_HULL_MK_TWO_CASES_p28`），LA6 15 条
  （`CON_ATREAL_REAL_CON`、`LOCAL_RHO_NODE_PAIR_E`、
  `LOFA_IMP_ITER_RHO_NODE_ID2`、`CARD_IS_LEAST_CYCLE`、
  `LOCAL_FAN_RHO_NODE_IVS`、`LOCAL_FAN_IVS_IN_V`、
  `LF_AZIM_CYCLE_EQ_IVS_ND`、`AZIM_IN_FAN_RHOND_IVS_RHOND`、
  `LOFA_IMP_EE_TWO_ELMS_INS_ND`、`WEDGE_IN_FAN_RHOND_IVS_RHOND`、
  `IVS_RHO_NODE_DIFF_ID`、`POINT_PRESENTED_IN_RHOND1`、
  `CARD_V_TWO_HAFL_CIRCLE`、`DIFFERENCE_IMP_LT_CARDV`、
  `LT_CARD_MONO_LOFA`）。其余 132 条为源签名逐字。
- **Assembly 纯插入 3 行**（`hla6` 之后，`git diff --numstat` = `3 0`）：

```lean
  have hla28c := la28_capstone_w3
  have hla34c := la34_capstone_w3
  have hla6b := la6_capstone_w2
```

  三行与 workorder 逐字相同（三根 capstone 都是无参合取/裸合取，无需 `@`）。
  旧 `have` 全部保留未动。

## 4. 验证读数（standalone，未跑 lake build / auto_gate / 官方仪器）

环境：Lean 4.32.2 原生 arm64；`LEAN_PATH=/tmp/capstone-w3/out:<lake env
LEAN_PATH>`；`out/` 为自主仓 `lean/.lake/build/lib/lean/Kepler` 的 APFS COW
clone（6092 个 olean；clone 时主仓正被并发重建，缺 `LocalAuto24.olean` 一个
文件，已单独 COW 补齐后全部 import 解析通过），本车道自编译 LocalConcl /
Assembly；主仓 `.lake` 零写入。

1. **LocalConcl 副本**：`lean -R … -o out/Kepler/Text/LocalConcl.olean`，
   RC=0，`error` 行 0，47.96 s，+1605 行纯插入。构建日志内探针：

```text
'Kepler.Text.la28_capstone_w3' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la34_capstone_w3' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.la6_capstone_w2' depends on axioms: [propext, choice, Quot.sound]
```

   （`open Classical` 上下文把 `Classical.choice` 打印为 `choice`；同一常量。）
   独立探针模块 `logs/probe_capstones_w3.lean` 重编 RC=0，三个面均为
   `[propext, Classical.choice, Quot.sound]`，探针输出
   `logs/probe_capstones_w3.out` 的 sha256
   `b1bdf91ca63967af79581d560129a987d0208a75072a06c017259c56eb32247e`。
2. **Assembly 副本**（两份都对新 LocalConcl 编译）：
   - HEAD 版基线（`wk_base/`，与 `git show HEAD:` cmp 一致）：RC=0，0 error，
     63.20 s；
   - 插入 3 行版：RC=0，0 error，44.33 s；
   - 两份 `#print axioms Kepler.Assembly.the_kepler_conjecture_from_interfaces`
     输出逐字相同：628 行 / 37,969 字节，sha256 均为
     `97fba4205fd3dd8ec095e8dde9e67c3e56e37b2606d07b7157f9662718181348`
     （与 w2 收工读数逐字相同）；根面仍是原有的 `propext, sorryAx,
     Classical.choice, Quot.sound` + `native_decide` 公理集，151 条干净出口
     未改变它。
3. **strings 旧→新**（Assembly olean）：

```text
la28_capstone_w3  old=0 new=1
la34_capstone_w3  old=0 new=1
la6_capstone_w2   old=0 new=1
capstone_w3 合计  old=0 new=2
```

4. **kit**：`git apply --check -p1` 两文件在开工 HEAD `da9b5fd4`、飞行中的
   `f8d2ab92`、收工 HEAD `c595631f` 上均 OK；apply 到 HEAD 副本后与
   `Work_LocalConcl.lean` / `Work_Assembly.lean` `cmp` 一致。

## 5. kit 删除面核对

`kitrepo` 内 `git diff --numstat`：

```text
3	0	lean/Kepler/Assembly.lean
1605	0	lean/Kepler/Text/LocalConcl.lean
```

删除行 = 0（两处均纯插入）。kit sha256：

```text
c857bafa37c7b66b7ec73a711110f85ef4b44d75282a5e795484dcfb3c679dfb  kit-localconcl.diff
2c317afa86443fd4d581cc894136e6420f42720c020ee6941ad3ff9a935a32e0  kit-assembly.diff
```

## 6. 未收录件与原因

见 `logs/classify_report.txt` 全量账本；按模块：

- **LA28（8 sorried + 3 宇宙多态，均已排除）**：
  - sorryAx：`V3_DEFOR_EQ_IN_FF_SUB_MK_p28`、`V3_DEFOR_CONVEX_LOCAL_FAN_MK_p28`、
    `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`、
    `V3_DEFOR_CONVEX_LOCAL_FAN_MK_TWO_CASES_p28`、`NUXCOEA_p28`、`NUXCOEAv2_p28`、
    `IMJXPHRv2_p28`、`ODXLSTCv2_p28`；
  - 宇宙多态（会引入宇宙参数）：`modPeriodic_p28`、`modPeriodic2_first_p28`、
    `modPeriodic2_second_p28`（三条已在 w1 capstone 内，不影响 delta）；
  - 私有 `✝` / def-kind：0。
- **LA34（33 sorried + 1 宇宙多态）**：
  - sorryAx：`DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_p34`、
    `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_p34`、
    `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_p34`、
    `DEFORMATION_LUNAR_AFFINE_HULL_p34`、`DEFORMATION_LUNAR_AFFINE_HULL_V1_p34`、
    `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34`、
    `CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34`、`DSV_V3_DEFOR_EQ_p34`、
    `DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34`、
    `INTERIOR_ANGLE_SAME_V3_DEFOR1_p34`、`TAUSTAR_V3_DEFOR_p34`、
    `DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34`、
    `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_V1_TWO_CASES_p34`、
    `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_V1_TWO_CASES_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES_p34`、
    `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES_p34`、
    `DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34`、
    `DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34`、
    `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34`、
    `DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34`、
    `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34`、`TAUSTAR_V3_DEFOR_TWO_CASES_p34`、
    `IMJXPHR_p34`；
  - 宇宙多态：`modFold_p34`；私有 0；def-kind 0。
- **LA6（27 sorried + 2 宇宙多态，测量时点开工 HEAD）**：
  - sorryAx：`ARCV_DETER_DIRECTION`、`ARCV_EQ_IMP_NORMIZE`、
    `AZIM_AND_ARCV_EQ_IMP_PARA`、`LUNAR_DEFORM_INJ`、`PROVE_SLICING_FAN`、
    `LOFA_HYP_UNION_CARD_GT2`、`FACE_MAP_AT_TURNING_DART`、
    `FACE_MAP_SLICING_HYP_TRANS_POINT`、`FACE_MAP_AT_TURNING_DART1`、
    `DETERMINE_FV`、`HAFL_CIRCLE_FORM_LOCAL_FAN`、`HAFL_CIRCLE_FORM_LOCAL_FAN2`、
    `POINTS_IN_HAFL_CIRCLE`、`COVEX_OF_LOFA_HALF_CIRCLE`、
    `COVEX_OF_LOFA_HALF_CIRCLE2`、`CONDS_IN_V_PRIME_NUM`、`CONDS_IN_V_PRIME_NUM2`、
    `DETERMINE_FV2`、`INTERIOR_ANGLE_LEM_SLICING_FAN`、
    `INTERIOR_ANGLE_LEM_SLICING_FAN2`、`INTERIOR_AGL_EQ`、`SUM_INTERIOR_AGL_LEMMA`、
    `THE_SLICING_INTO_2_LEMMA`、`AZIM_COND_FOR_COPLANAR`、
    `PROVE_THE_SLICE_ASSUMPTION`、`EJRCFJD`、`ALL_TO_THE_NONPARALLEL_PART`；
  - 宇宙多态：`SET2_HAS_SIZE2`、`HAS_SIZE_2_EXISTS2`；私有 0；def-kind 0。
- **收工漂移新增的 2 条**（c595631f 落库，开工时仍 sorry，故未纳入）：
  `PROVE_SLICING_FAN`、`LOFA_HYP_UNION_CARD_GT2`（LA6 own-sorry 27→25）。
  若需全覆盖，可发 w4 top-up 只补这两条。

## 7. 预期 cone 增量

151 条新出口。按 LV 经验比 2.59 fresh 节点/exit：151 × 2.59 ≈ **391 个
fresh 节点**；考虑与既有锥的重叠，给出区间 **300–500**。精确值由编排者 e2e
闸与仪器实测。

## 8. 预算自报

工具调用约 60 次（上限 120），墙钟约 40 分钟（上限 3 h）；无 2-strike。
未跑 `lake build`、`auto_gate.sh`、官方地图仪器。编译并发 ≤3（探针 3 路 +
后 2 路；LocalConcl/Assembly 单路 `nice -n 19`）。

## 9. 风险

1. **HEAD 飞行漂移**：开工 `da9b5fd4`，收工 committed HEAD `c595631f`
   （`da9b5fd4..c595631f` 不影响 LocalConcl / Assembly / LocalAuto28 /
   LocalAuto34；只改 docs、LocalAuto12/20/26、LA6 与两个 kernel 模块）。
   LA6 在开工后被 `f8d2ab92..c595631f`（la6-slice-w4）闭了
   `PROVE_SLICING_FAN` + `LOFA_HYP_UNION_CARD_GT2` 两件，本 capstone 按
   “开工 HEAD 为准”未收录；这两条**不重叠**本 delta（开工时是 sorry）。
   LA6 的逐条行号锚点为开工 HEAD 行号，当前源因 +992 行私有 kit 有平移，
   名字与签名未变。
2. **printer-form 19 条**：见 §3；conjunct 取 `#check @` 打印签名，capstone
   无参，语义由 `⟨…⟩` 装配的 elaboration 复核。若审阅要求全部 conjunct 来自
   源码文本，需剔除这 19 条（LA28 少 4、LA6 少 15）。
3. **LA28 w1 的 9 条辅助引理**：`la28_capstone_w1` 的 42 条 conjunct 中 9 条
   是 `._abel_*` / `eq_*` 辅助件（不在公开 theorem 枚举内）；去重按“全部
   capstone 的逐条名集合”计算，未受影响。
4. **子集 axiom 面**：LA28 2 条（`EQ_SUC_K_SUB_p28` / `EQ_SUC_K_SUB3_p28`）、
   LA34 2 条（`MOD_ADD_SUB_1_p34` / `modFold_p34`）的面是 `{propext,
   Quot.sound}` 子集；前三条已在 w1 capstone，`modFold_p34` 因宇宙多态排除，
   因此 **151 条 delta 全部恰为标准三**，三根 capstone 面也恰为标准三。
5. **验证环境是 olean 快照**：`out/` COW clone 自主仓 `.lake`（clone 时主仓
   并发重建，缺 `LocalAuto24.olean`，已单独补齐）；主仓 `.lake` 零写入，但
   并发车道会继续重建它，本次读数只对应开工时点。
6. **Assembly 三行 `have` 是未使用绑定**：与 w1/w2 接线同款，只有
   `unusedVariables` 警告，无 error；证明项进入锥的方式与旧行一致。
