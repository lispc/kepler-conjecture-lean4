# K3/K4 WIM kit lane — DELIVERY (2026-10-23)

Lane: `lean/Kepler/Text/PackingAuto25.lean` (K3/K4 WIM + helper layer + MCELL4_AZIM_LT_PI).
Work copy: `/tmp/p4pB`, base HEAD `c63e2f4b`.

## 0. 结论摘要（先读这段）

- **本波 0 个目标定理填充**。交付的 `PackingAuto25.lean` 与 HEAD **逐字节相同**
  （MD5 `10049e78ee93856e09e7be914bd3c1ad`，diff 为空）。
- 原因不是"证不出来"，而是**硬规则要求的零债闭包不可满足**：11 个目标的
  值级证明依赖闭包全部命中 plain sorry（不只是 HANDOFF 已知的
  `cc_pe_exists` 类型污染）。按"依赖带债不填"的纪律，全部暂不填。
- **关键新发现（影响整个 lane 的验收口径）**：`#print axioms` 会递归展开
  `leaf_rank`/`s_leaf`/`ccKe`/`ccUh`/`ccCell` 等 **def** 的 body，最终到达
  `cc_pe_exists`（PA18:206）的 `sorryAx`。因此**任何**陈述里出现这些定义的
  定理（包括早已"转真"的 `LEAF_RANK_PERIODIC`、`MCELL4_FI`、`MCELL4_CARD4`
  等）axiom 面都含 `sorryAx`，**在 `cc_pe_exists` 关闭前，"目标件 axiom 面
  必须标准三"对 K3/K4 lane 的每一个目标都不可能成立**。本报告把
  "值级证明债"（proof value 真调用 sorry 定理）与"类型污染"分开给出，
  下一波可据此拍板口径。
- 已准备好的零债局部 kit 与三条目标证明草稿放在
  `drafts/PackingAuto25_with_draft_fills.lean.txt`（未应用；见 §5），
  上游一解锁即可粘贴。

## 1. 填证清单

（空）

## 2. 剩余 sorry

| 口径 | 填前 | 填后 |
|---|---|---|
| 行首裸 `sorry`（证明体） | 82 | 82 |
| `:= sorry` def 桩（`ox3q1hP25`, `beta_bumpA_yP25`） | 2 | 2 |
| 合计（本报告实测口径） | 84 | 84 |

（文件头 :350 记录"剩余裸 sorry = 86"，为旧口径；本次以 `grep -E '^\s*sorry\s*(--.*)?$'`
实测 82 + 2 def 桩。）

## 3. 三分类（11 个指定目标）

分类定义：**A = 机械可填（值级闭包零 plain sorry）**；**B = 卡上游 plain
sorry / 外部锚（本波不填）**；**C = 疑似假陈述**。本 lane：**A = 0，B = 11，C = 0**。

| # | 目标 | Lean 行 | HOL (OXLZLEZ3.hl) | 值级首个 plain-sorry 阻断 | 类 |
|---|---|---|---|---|---|
| 1 | `CC_CELL_SUBSET_WEDGE` | 3619 | 2998-3100 | `MCELL_IN_WEDGE`(PA25:2399) → `BDXKHTW`(PA18:5749) + `WEDGE_COMPLEMENT`(PA18:5778) | B |
| 2 | `WEDGE_UNIQUE_CC_CELL` | 3631 | 3101-3265 | `MCELL4_FULL_WEDGE`(PA25:3348) → `MCELL2/3_EDGE_FIRST`(PA18:4130/4170) + `LEAF_RANK_REUHADY`(PA25:2409) + `MCELL2/3_DIHX_POS`(2452/2594); 另 `FUEIMOV_4`(PA18:4089) | B |
| 3 | `LEAF_RANK4_CHI_MSB_ALT` | 3652 | 3308-3332 | `LEAF_RANK4_CHI_MSB`(3642) → `MCELL4_AZIM_LT_PI` → `MCELL4_FI`(3142) → 见 §4A | B |
| 4 | `CC_CELL_WEDGE_MATCH_UH` | 3662 | 3333-3450 | `EL_CC_UH`/`CC_CELL_NOT_NULLSET`/`SET_OF_LIST_CC_UH`/`STEM_EDGEX` → `cc_uh_exists` → `cc_pe_exists`；`MCELL4_FI` 同 §4A；另缺 `COPLANAR_IMP_NEGLIGIBLE`(可自建 10 行) | B |
| 5 | `K4_CC_WI_ALT` | 3674 | 3451-3524 | 依赖 1/3/4 三目标 + `K4_CHI_MSB_POS`(PA18:2198) → `cc_pe_exists` | B |
| 6 | `K4_CC_WIM` | 3684 | 3525-3625 | 依赖 1/3/4 + `K4_CHI_MSB_POS` + `MCELL4_FI`；`MCELL4_REPARAM` 已零债 | B |
| 7 | `K3_CC_WI_ALT` | 3694 | 3626-3670 | 依赖 `K4_CC_WIM` + `WEDGE_UNIQUE_CC_CELL` | B |
| 8 | `K3_CC_WIM_ALT` | 3704 | 3671-3703 | 依赖 `K4_CC_WI_ALT` + `WEDGE_UNIQUE_CC_CELL` | B |
| 9 | `MCELL4_AZIM_LT_PI` | 3301 | 2576-2665 | `MCELL4_FI` → `MCELL4_FI_EL` → `LEAF_IN_WEDGE_GE` → `LEAF_RANK_ONTO` → `MCELL4_LEAF_S_LEAF` → `EL_CC_UH`(→cc_pe_exists) + `CFFONNL`(→`pa18_ccCell_swap` PA18:3466) | B |
| 10 | `MCELL4_FULL_WEDGE` | 3348 | 2747-2878 | `MCELL2/3_EDGE_FIRST`(PA18:4130/4170) + `LEAF_RANK_REUHADY`(PA25:2409) + `MCELL2/3_DIHX_POS`(2452/2594) + `SUM_SUBSET_SIMPLE`（全树缺失，需自建）；另 `MCELL4_FI` 同 §4A | B |
| 11 | `MCELL4_GG` | 3593 | 2926-2993 | `MCELL4_FULL_WEDGE` | B |

（不在指定清单但同簇：`MCELL4_DIHX_AZIM`(3311) 另卡 `DIHV_EQ_DIH_Y` 未移植
+ `AZIM_LE_PI_EQ_DIHV`(LocalAuto5:7738，模块不在 PA25 import 闭包) → B。）

## 4. 阻塞链（逐条实测，值级）

审计工具：`drafts/valueaudit2.lean`（Lean metaprogram：只递归 theorem/opaque
的 proof value，只进入 `Kepler.*` 常量，检测 `sorryAx`；不展开 def body），
输出 `logs/value_audit_final.log`。它与 `#print axioms`
（`logs/print_axioms_probe.log`，含类型污染）互补。

### 4A. `cc_pe_exists` 根链（PA18:206）

```
MCELL4_FI (PA25:3142)
├─ MCELL4_CONVEX_HULL (VALUE-CLEAN)
└─ MCELL4_FI_EL (VALUE-DEBT)
   └─ LEAF_IN_WEDGE_GE (VALUE-DEBT)
      ├─ S_LEAF_IN_WEDGE_GE (VALUE-CLEAN)
      └─ LEAF_RANK_ONTO (VALUE-DEBT)
         └─ MCELL4_LEAF_S_LEAF (VALUE-DEBT)
            ├─ EL_CC_UH (VALUE-DEBT)
            │  └─ cc_uh_exists (PA18:264) → CC_PE_FACET_OF (PA18:239)
            │     └─ cc_pe_exists (PA18:206) := sorry
            └─ CFFONNL (PA18:3472, VALUE-DEBT)
               ├─ pa18_ccCell_swap (PA18:3466) := sorry   ← 独立 plain sorry
               └─ K4_CHI_MSB_POS (PA18:2198) → cc_pe_exists
```

含义：`MCELL4_AZIM_LT_PI` 需要的 `mcell4 = hull{el0,el1,f i,f(i+1)}`
（`MCELL4_FI`）在 **proof value** 层就带两个 plain sorry 源：
`cc_pe_exists` 与 `pa18_ccCell_swap`。故 `MCELL4_AZIM_LT_PI`、`LEAF_RANK4_CHI_MSB`、
`LEAF_RANK4_CHI_MSB_ALT` 均不可填。注意：`MCELL4_LEAF2/3`、`MCELL4_CARD4`、
`MCELL4_CONVEX_HULL`、`MCELL4_EDGE_FIRST`、`MCELL4_REPARAM`、`S_LEAF_IN_WEDGE_GE`、
`LEAF_RANK_*` 都是 **VALUE-CLEAN**，只差 `cc_pe_exists`/`pa18_ccCell_swap`。

### 4B. `CC_CELL_SUBSET_WEDGE` 链

```
CC_CELL_SUBSET_WEDGE
├─ MCELL_IN_WEDGE (PA25:2399) := sorry
│  ├─ MCELL_AVOID_LEAVES (VALUE-CLEAN)
│  ├─ LEAF_RANK_AZIM_NZ (VALUE-CLEAN)
│  ├─ LEAF_RANK_AZIM_INJ (VALUE-CLEAN)
│  ├─ AZIM_BASE_SHIFT_LE (VALUE-CLEAN)
│  ├─ BDXKHTW (PA18:5749) := sorry        ← leaf_cell.hl:3984-4166 GIANT
│  └─ WEDGE_COMPLEMENT (PA18:5778) := sorry
├─ CC_CELL_IN_MCELL_SET / STEM_EDGEX / U2_IN_CC_CELL → cc_pe_exists
└─ S_LEAF_IN_WEDGE_GE / LEAF_RANK_HAS_SIZE / LEAF_RANK_TRUNCATE / MOD_INJ1_ALT_p25 (CLEAN)
```

### 4C. `MCELL4_FULL_WEDGE` / `MCELL4_GG` / `WEDGE_UNIQUE_CC_CELL` 链

```
MCELL4_FULL_WEDGE (PA25:3348)
├─ MCELL2_EDGE_FIRST (PA18:4130) := sorry     (leaf_cell.hl:3114-3374 GIANT)
├─ MCELL3_EDGE_FIRST (PA18:4170) := sorry
├─ LEAF_RANK_REUHADY (PA25:2409) := sorry
├─ MCELL2_DIHX_POS (PA25:2452) := sorry
├─ MCELL3_DIHX_POS (PA25:2594) := sorry
├─ MCELL4_FI → 4A
├─ SUM_SUBSET_SIMPLE：全树未找到（需按 HOL 自建，含 FINITE_EDGE_X2 支撑）
└─ VALUE-CLEAN：FINITE_EDGE_X2, EDGE_IMP_K2, DIHX_RANGE, MCELL4_CARD4,
                LEAF_RANK_HAS_SIZE, MCELL4_DIHX_AZIM?（后者本身 debt）

WEDGE_UNIQUE_CC_CELL ← MCELL4_FULL_WEDGE + FUEIMOV_4 (PA18:4089 := sorry)
MCELL4_GG          ← MCELL4_FULL_WEDGE
```

### 4D. K4/K3

`K4_CC_WI_ALT`/`K4_CC_WIM` 的 HOL 证法本身是机械的（`CC_CELL_SUBSET_WEDGE`
二择 + `chi_msb` 两种算法撞符号），但需要：
1. `CC_CELL_SUBSET_WEDGE`（4B，不可填）；
2. `LEAF_RANK4_CHI_MSB_ALT`（4A，不可填）；
3. `CC_CELL_WEDGE_MATCH_UH`（4A，不可填）；
4. `K4_CHI_MSB_POS`（PA18:2198）→ `cc_pe_exists`；
5. K3 另需 `WEDGE_UNIQUE_CC_CELL`（4C）。
`K4_CC_WIM` 额外用 `MCELL4_REPARAM`（**标准三**，`p25r_mcell4_reparam` 已证）。

## 5. 下一波从这里继续（精确断点）

### 5.1 已备好的零债 kit / 草稿（`drafts/PackingAuto25_with_draft_fills.lean.txt`）

该文件 = HEAD + 以下已写好但**未应用**的代码（插入点：`MCELL4_AZIM_LT_PI`
docstring 之前，PA25:3299）：

| 新私件 | 作用 | 值级依赖 |
|---|---|---|
| `p25w_coplanar_hull_null` | `Coplanar t → volume (convexHull t) = 0`（后段 `p25m_*` 的本地副本） | CLEAN |
| `p25w_azim0_of_affGe` | `affGe{v0,v1}{w}` 成员在 w 边界 azim=0（`p25rpi_*` 副本） | CLEAN |
| `p25w_affGe22_coeffs` | `affGe` 2-2 系数抽取 | CLEAN |
| `p25w_mem_affGt22` | `affGt` 2-2 四系数构造 | CLEAN |
| `p25w_affGe22_subset_wedgeGe` | `affGe{u0,u1}{w1,w2} ⊆ wedgeGe u0 u1 w1 w2`（0<azim<π） | CLEAN |
| `p25w_wedge_disjoint` | 两个开楔不相交（`sum4_azim_fan` + `azim_compl`，替代不在闭包的 `WEDGE_ORDER_DISJOINT`） | CLEAN |
| `p25w_wedge_ge_almost_disjoint` | PA18:1228 sorry 的本地真证 | CLEAN |
| `MCELL4_AZIM_LT_PI` 证明 | π 支：反楔包含 + 两半平面并零测；θ=π 支：共面→hull 零测 | 仅差 `MCELL4_FI` |
| `LEAF_RANK4_CHI_MSB` 证明 | `azim_sub_self` + `JBDNJJB`（Planarity:2702，CLEAN）+ `azim<π` + `MOD_INJ1_ALT_p25` 给 chiMsb>0 | 仅差 `MCELL4_AZIM_LT_PI` |
| `LEAF_RANK4_CHI_MSB_ALT` 证明 | `PERIODIC_REDUCE_MOD` 归约到上件 | 同上 |

**验收状态**：草稿只做过静态审阅，未编译（本波 build 锁被 R1 长任务占用；
见 §7）。下一波应用前先 `lake env lean` 逐段过一遍即可。

### 5.2 解锁顺序（严格按值级依赖）

1. **关 `pa18_ccCell_swap`（PA18:3466）**：`ccCell [u0,u1,u2] = ccCell [u1,u0,u2]`
   ——两胞 = 同点集四元表的 mcell（`cc_uh` 的 Skolem 选择换序不变）。
   关闭后 `CFFONNL` 值级债只剩 `cc_pe_exists`。
2. **关 `cc_pe_exists`（PA18:206，HANDOFF §3.1(1) GIANT）**：此后
   `EL_CC_UH`/`MCELL4_FI`/`MCELL4_FI_EL`/`LEAF_IN_WEDGE_GE`/`LEAF_RANK_ONTO`
   与 `CC_CELL_NOT_NULLSET`/`SET_OF_LIST_CC_UH`/`STEM_EDGEX`/`K4_CHI_MSB_POS`
   全部转 VALUE-CLEAN。
3. 应用 §5.1 草稿：`MCELL4_AZIM_LT_PI` → `LEAF_RANK4_CHI_MSB` →
   `LEAF_RANK4_CHI_MSB_ALT`（三个目标，预计一次编译通过；草稿规模 ~300 行）。
4. `CC_CELL_WEDGE_MATCH_UH`：此时仅缺 `NOT_COPLANAR_AFF_3` 的前向引用
   （PA25:4192，因目标在 3662 之前，需本地复制 ~70 行）与
   `COPLANAR_IMP_NEGLIGIBLE` 本地件（10 行，PA18:3424 有同款）。
5. `K4_CC_WI_ALT` / `K4_CC_WIM`：此时依赖 1/3/4 全通；`MCELL4_REPARAM`
   已标准三。HOL 证明可直接按 3451-3625 移植（约 120-160 Lean 行/件）。
6. K3 两件仍卡 `WEDGE_UNIQUE_CC_CELL` ← `MCELL4_FULL_WEDGE`：
   - 先填 `MCELL2/3_EDGE_FIRST`（leaf_cell.hl:3114-3374 GIANT，~260 HOL 行）
     + `MCELL2/3_DIHX_POS`（PA25:2452/2594，卡 `DIHV_EQ_DIH_Y` 桥）
     + `LEAF_RANK_REUHADY`（PA25:2409，卡 `SUM_SUBSET_SIMPLE` 自建）。
   - 然后 `MCELL4_FULL_WEDGE` → `MCELL4_GG` / `WEDGE_UNIQUE_CC_CELL` → K3。
7. `CC_CELL_SUBSET_WEDGE` 另线：`MCELL_IN_WEDGE` 卡 `BDXKHTW`
   （leaf_cell.hl:3984-4166 GIANT）与 `WEDGE_COMPLEMENT`（PA18:5778，本地可证
   ~40 行：`azim_compl` 逐点）。`BDXKHTW` 是硬阻断，规模 ~180 HOL 行。

### 5.3 口径问题（需编排者拍板）

- 若把"axiom 面标准三"当机械闸，**本 lane 连 `LEAF_RANK_PERIODIC` 这类
  早已转真的件都不达标**（`#print axioms` 含 `sorryAx`，见
  `logs/print_axioms_probe.log:111`）。建议把闸门口径改为
  "值级 proof closure 无 plain sorry；类型污染记入 cc_pe_exists 总账"，
  否则 K3/K4 lane 在 cc_pe_exists 关闭前无法产出任何"达标"件。
- 本报告 §3/§4 的所有"阻断"均按值级口径给出，且已把
  `cc_pe_exists`（已知根）与 `pa18_ccCell_swap`/`BDXKHTW`/`WEDGE_COMPLEMENT`/
  `MCELL2/3_EDGE_FIRST`/`FUEIMOV_4`/`MCELL2/3_DIHX_POS`/`LEAF_RANK_REUHADY`
  （独立 plain sorry）分开列名。

## 6. FUEIMOV_3 侦察（PA18:4121，不在本 lane 工作文件内，只报）

- 陈述：两叶 `ul`、`vl`（`ccKe V ul = 3`）若 stem 对相同（`ccUh` 的前两点集相等）
  且 `ccCell V ul = ccCell V vl`，则 `ul = vl`。
- 依赖链（均 PA18）：
  `MXI_NOT_IN_V`(:4098, sorry) → `MCELL_EXTREME_DIFF_V`(:4113, sorry) →
  `FUEIMOV_3`(:4121, GIANT, leaf_cell.hl:3000-3114)。
- HOL：`leaf_cell.hl` 2977-3114（`MCELL_EXTREME_DIFF_V` + `FUEIMOV_3`），
  ~115 行；处方：先证 `MXI_NOT_IN_V`（`mxi` 到 stem 的 √2 距离 vs packing
  球分离：`MXI_EXPLICIT` 的段点 + `dist (vl.getD 0 0) (mxi V vl) = √2`），
  再用极值点唯一性（`MCELL_EXTREME`，同一 stem 的四元表集合相同 ⟹ 首两点
  相同 ⟹ 共线撞 `hnc`）。规模 ~150-250 Lean 行，建议独立 lane；
  不要在本 lane 硬啃。

## 7. 验证与环境

- **终验未跑（编排者裁决 2026-10-23 19:20）**：交付的 tracked 文件与 HEAD
  逐字节相同（MD5 `10049e78ee93856e09e7be914bd3c1ad`，`git diff HEAD` 为空），
  `lake build Kepler.Text.PackingAuto25` 只是 sanity check；共享构建锁被 R1
  车道占用（`pipeline/interval/out/r1rest2/build_case.sh C8405387449`，
  已运行 >28 分钟），故不再等锁。已排队 build 已取消，等待输出存
  `logs/build_not_run_lock_held.log`（仅锁等待的 pid 行，无 error 输出）。
- 替代静态验证：
  - 交付文件 MD5 == 主仓 HEAD `lean/Kepler/Text/PackingAuto25.lean` MD5；
  - `git status --short` 干净、`git diff HEAD` 为空；
  - 克隆的暖 `.lake` 中 `Kepler/Text/PackingAuto25.olean` 已存在
    （2026-10-23 16:39，由同一 HEAD 源构建）。
- 依赖代数：`git diff HEAD -- lean/Kepler/Text/PackingAuto25.lean` 为空；
  MD5 与 `PackingAuto25.lean` 快照一致。
- 探针日志：`logs/print_axioms_probe.log`（55 个名字的 `#print axioms`）、
  `logs/value_audit_final.log`（正确区分 proof debt / type pollution）。

## 8. 给下一波的上下文笔记

- `pa25` 导入闭包含 `Planarity`（`JBDNJJB`、`azim_sub_self` 可直接用）、
  `TopologyFan`（`sum4_azim_fan`）、`LuneVolume`（`wedge_eq_affGt`）、
  `PackingAuto21`（但 `p21w_wedgeGe_eq_affGe` 是 private，不能跨模块引用）。
- **不**在闭包：`LocalAuto5`（`WEDGE_GE_EQ_AFF_GE`/`AZIM_LE_PI_EQ_DIHV` 不可用）、
  `PackingAuto22`（`WEDGE_ORDER_DISJOINT` 不可用）、`PackingAuto24`
  （`wedgeSimple` 不可用，但 3 行可本地复制）。
- `WEDGE_GE_ALMOST_DISJOINT`（PA18:1228）是 sorry，但本地真证只需
  `WEDGE_GE_NULL` + `WEDGE_WEDGE_GE` + 开楔不相交（§5.1 已给）。
- `MCELL4_FI` 的债**不在自身**：它是 `MCELL4_FI_EL` 传递来的
  `EL_CC_UH`/`CFFONNL`；只关 `cc_pe_exists` 还不够，还需关
  `pa18_ccCell_swap`（CFFONNL 的 scoped 债）。
- `#print axioms` 的类型污染对 `leaf_rank`/`s_leaf`/`ccKe` 全族成立；
  值级审计工具可复用于任何 lane（把 `import` 与 `names` 改掉即可）。
