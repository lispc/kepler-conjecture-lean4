# DELIVERY — 车道 `la28-tower-w2`（LA28 `_MK` 形变塔，波 2）

- 日期：2026-11-04 · 基线 HEAD：`082e54b0`（开工/收工同点，主仓 tracked 零改动）
- 工作区：`/tmp/la28-tower-w2/`（`base.lean` = `git show HEAD:lean/Kepler/Text/LocalAuto28.lean`；
  `Work.lean` = base + 本波施工，**2500 → 2670 行**）
- 产物：本件 + `Evidence.md` + `Work.lean` + `AxiomsProbe.lean` + `kit-w2.diff` + `logs/`（10 件）
- 纪律：零 `lake build`、零 `auto_gate`、零官方地图；全程 standalone `lean`
  （`LEAN_PATH` 同 W1，见 `leanpath.txt`），`nice -n 19`，自有 lean 并发 = 1

## 0. 一句话结论

W2 按工单取 5 个子件中 **HOL 块长最短的 4 件全部闭合**
（`DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28`、
`DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28`、
`DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28`、
`DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28`），
**own-sorry 58 → 54**（+175/−5，删除面**恰 4 条 bare sorry**，零陈述改动），
4/4 `#print axioms` **全部恰标准三** `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`），
`kit-w2.diff` 对 HEAD `082e54b0` `git apply --check` **PASS**、应用到干净 base 后与 `Work.lean`
**逐字节一致**，standalone 编译 **RC=0 / 0 error**（余 54 条既有 sorry 的 warning）。

第 5 件 `V3_DEFOR_INCREASING_IN_ANGLE_p28`（HOL `NUXCOEA.hl:705`，108 行）**未闭**：
侦察确认其唯一缺口是 `ANGLES_ADD_AFF_GE`（Lean 侧 `Kepler/Text/LocalAuto7.lean:768`
**仍 sorry**，且 LocalAuto28 **不在其 import 闭包**内）——按铁律 3「结构缺口如实跳过并记账」
不搬 sorry，修法注记见 §5。

## 1. 子波选取与侦察

W1 DELIVERY §5 的 W2 行给出三组共 5 件（表头「6 件」含 MK 半边已在文件内留体的
`DIST_V3_DEFOR_EDGE_SUC` 对）。本波按工单「取前 3-5 件、按 HOL 块长从短到长」取前 4 件：

| 序 | 件 | HOL 锚 | 实测块长 | 本波 |
|---:|---|---:|---:|---|
| 1 | `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES` | NUXCOEA.hl:3975 | 42 | **闭** |
| 2 | `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB` | NUXCOEA.hl:927 | 53 | **闭** |
| 3 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1` | NUXCOEA.hl:1004 | 61 | **闭** |
| 4 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES` | NUXCOEA.hl:4042 | 66 | **闭** |
| — | `V3_DEFOR_INCREASING_IN_ANGLE` | NUXCOEA.hl:705 | 108 | 未闭（结构缺口，§5） |

> 块长口径：`let NAME=prove(` 行到下一 `let` 块的行数；与 W1 `hol_blocksizes.txt`
> 的 43/54/62/67 差 1（W1 计入了 `let` 行本身）。机器可读：`logs/hol_blocks_w2.tsv`。

**上游可用性（开工实测）**：
`HYPER_MM_COLLINEAR_p34`（LA34:1231，**已证、恰标准三**）、
`EYYPQDW_V3_DEFOR_INCREASING_IN_ANGLE_p28`（LA28:1064，**已证、恰标准三**）、
`EXISTS_SMALL_LT_CONST_ADD_p28` / `MMS_IMP_BBS_p28` / `EQ_SUC_K_SUB3_p28` /
`CHANGE_W_IN_BBS_MOD_IS_SCS_p28` / `CHANGE_B_SCS_MODR_p28` / `CHANGE_A_SCS_MOD_p28`
（LA28 已证）。

**关键侦察结论（本波新增）**：LA34 的 `HYPER_MM_COLLINEAR_TWO_CASES_p34`（前驱形）
仍是 `sorry`（探针：`[propext, sorryAx, Classical.choice, Quot.sound]`）。
LA28 文件内 4 支「无 bare sorry」的公开定理消费了它，**带 sorryAx**（详见 §3）。
因此本波对 MK（前驱）半边**不消费任何带污染公开件**，改用 3 支 `w5cD_` 私助件重建干净链。

## 2. 本波闭件（4 件，逐件）

| # | 件（Work.lean 行） | HOL 锚 | 证明要点 | 关键消费 |
|---:|---|---|---|---|
| 1 | `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28`（2040） | 3975（42 行） | `HYPER_MM_COLLINEAR_p34` 取 h1/h2/h5/hnc；`EYYPQDW_..._p28` 实例 `w := w(l+(s.k-1))` 得 `dist(deform,v1) < dist(v2,v1)`；BBS 给 `dist(v2,v1) ≤ s.b l j`（j≡l+1，经 `CHANGE_B_SCS_MODR_p28`），链式收口 | 已证 `HYPER_MM_COLLINEAR_p34` + `EYYPQDW_p28` + SCS mod kit |
| 2 | `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28`（1129） | 927（53 行） | 同 #1 结构，但 v1 = `w(l+k-1)`（前驱）：`w5cD_hyperMM_COLLINEAR_TWO_CASES_p28` 供 hnc；`EYYPQDW` 实例 `w := w(l+1)`；j≡l+k-1（`EQ_SUC_K_SUB3_p28`）→ BBS 的 `s.b l j` 上界 | 私助件 #1 + `EYYPQDW_p28` + SCS mod kit |
| 3 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28`（1236） | 1004（61 行） | `∀ i, ¬(l%k=i%k)` 三路分派：i≡l+1 → `w5cD_DIST_V3_DEFOR_EDGE_SUC_p28`（先经 `CHANGE_W/B` 把 `hlt` 从 j 搬到 i）；i≡l-1 → 本波 `DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28`；其余 → `scsDiag` + `w5cD_B_MK_p28`（4*h0 三角链） | 本波 EDGE_SUB + 私助件 EDGE_SUC/B_MK |
| 4 | `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28`（2088） | 4042（66 行） | 同 #3 三路分派：i≡l-1（前驱）→ W1 已闭 `DIST_V3_DEFOR_EDGE_SUC_TWO_CASES_p28`（hlt 搬 j→i）；i≡l+1 → 本波 #1；其余 → W1 已闭 `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_TWO_CASES_p28` | W1 两件（恰标准三）+ 本波 #1 |

### 2.1 新增私助件（3 支，全部 `private` + `w5cD_` 前缀，铁律 3 合规）

| 私助件（行） | 陈述 | 用途 |
|---|---|---|
| `w5cD_hyperMM_collinear_TWO_CASES_p28`（1107） | 前驱形 `0<x1 ∧ 0<x2 ∧ 0<x5 ∧ ¬Collinear{0,v1,v2}` | 由**已证** `HYPER_MM_COLLINEAR_p34` 经指标平移 `l ↦ l+k-1` + 周期 `w(l+k)=w(l)` 导出（v1/v2、x1/x2 对换）；绕开 LA34 的 sorried 孪生 |
| `w5cD_DIST_V3_DEFOR_EDGE_SUC_p28`（1191） | 与公开 `DIST_V3_DEFOR_EDGE_SUC_p28` 同陈述 | 3 行镜像（`EXISTS_SMALL_LT_CONST_ADD_p28`），供 #3 的后继分支 |
| `w5cD_B_MK_p28`（1206） | 与公开 `DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28` 同陈述 | 球壳 `4*h0` 三角链 + `EXISTS_SMALL_LT_CONST_ADD_p28`，供 #3 的对角分支 |

> 三支私助件的证明体均只消费已证/已闭件，`#print axioms` 经 4 件公开目标间接验证为恰标准三。

### 2.2 施工记录（strike，诚实）

- **Round r1**：6 errors，3 类同批：①`rw [e, hkk]` 方向反了（goal 已是 `k`，应 `← hkk`）；
  ②`affGt {0} {pair}` 的集合替换写成三元集（应只换二元集，`Set.pair_comm` 形）；
  ③`% k` 与 `% s.k` 口径（`CHANGE_*_p28` 吃 `% s.k`）。一批修正。
- **Round r2**：**RC=0 / 0 error**。
- 无 sorry 搬移：新增证明体零 `sorry`；删除面恰 4 条 bare sorry；未新增任何 `sorry`
  （余 54 条全部为工单外既有件）。
- 每站点 ≤2 strike（实际整批 1 strike）；未触及 2 支 KNOWN MIS-PORT。

## 3. 关键发现：既有 sorryAx 污染面（**非本波引入**，服务后续波）

对 57 支「无 bare sorry」的公开声明逐支 `#print axioms`（`logs/axioms_all_w2.log`）：
**4 支带 `sorryAx`**，全部因消费 LA34 `HYPER_MM_COLLINEAR_TWO_CASES_p34`（仍 sorry）：

```
DEFORMATION_DIST_LE_MK_A_p28
DEFORMATION_DIST_LE_V3_DEFOR_B_MK_p28
DIST_V3_DEFOR_EDGE_SUC_p28
DEFORMATION_V3_DEFOR_NOT_IN_V_MK_p28
```

本波 4 件**不消费**上述 4 支（MK 半边用私助件镜像），因此公理面干净。
**W3+ 铁律建议**：在要求标准三的站点，用 `w5cD_B_MK_p28`（及后续 `w5cD_MK_A_p28`）
替代公开污染件；根治需上游 LA34 车道补 `HYPER_MM_COLLINEAR_TWO_CASES_p34`，届时私助件可退役。

## 4. 公理面原文（`logs/axioms_r2.log`，探针 = `AxiomsProbe.lean`，RC=0）

```
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_p28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_EDGE_SUB_TWO_CASES_p28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Kepler.Text.DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK1_TWO_CASES_p28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

4/4 **恰标准三**，零 `sorryAx`（同一编译内其余 54 条 sorry 不影响本 4 件，公理面独立成立）。

## 5. 波 3 工单（按实测块长与上游门重排）

### 5.1 已实测的块长（`logs/hol_blocks_w2.tsv` 同源扫描）

| 件（W3 候选） | HOL 锚 | 块长 | `inf`/SKOLEM | 上游门 |
|---|---:|---:|---|---|
| `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK1` | 814 | 33 | 无 | **INCREASING**（`MATCH_MP_TAC V3_DEFOR_INCREASING_IN_ANGLE`） |
| `..._A_COM_MK1_TWO_CASES` | 3889 | 37 | 无 | **INCREASING** |
| `DEFORMATION_DIST_LE_V3_DEFOR_AA_COM_MK` | 848 | 41 | 无 | A_COM_MK + A_COM_MK1（→INCREASING） |
| `..._AA_COM_MK_TWO_CASES` | 3927 | 47 | 无 | A_COM_MK_TW + A_COM_MK1_TW（→INCREASING） |
| `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK_TWO_CASES` | 4109 | 114 | **有** | 无（W2 已闭全上游） |
| `DEFORMATION_DIST_LE_V3_DEFOR_B_COM_MK` | 1066 | 122 | **有** | 无；MK 侧需 `w5cD_B_MK_p28` |
| `..._A_COM_MK_TWO_CASES` | 3703 | 125 | **有** | 无；需干净 `MK_A` 副本 |
| `DEFORMATION_DIST_LE_V3_DEFOR_A_COM_MK` | 440 | 128 | **有** | 无；需干净 `MK_A` 副本 |
| `V3_DEFOR_INCREASING_IN_ANGLE`（W2 余件） | 705 | 108 | 无 | **ANGLES_ADD_AFF_GE** |

### 5.2 建议顺序

1. **B_COM_MK_TW（114）→ B_COM_MK（122）**：本波后**全上游已净**，唯一新工位 =
   `Finset.inf` 折叠（HOL `inf {(e i) | i<k ∧ …}`；Lean 可用
   `Finset.inf'`/`Finset.min'` 于 `Finset.range k` 的像，配合 `Finset.finite_toSet` 与
   `le_csInf`/`csInf_le` 等价引理；HOL 的 `SKOLEM_THM` 在 Lean 用 `Classical.choose` 直接消去）。
   MK 侧对角分支用 `w5cD_B_MK_p28`（勿用公开污染件）。
2. **A_COM_MK（128）→ A_COM_MK_TW（125）**：同一 `Finset.inf` 工位；
   `A_COM_MK` 的 HOL 只 `MP_TAC DEFORMATION_DIST_LE_MK_A` + inf，后者公开件带 sorryAx
   → 先做 `w5cD_MK_A_p28`（5 行镜像：`w5cD_hyperMM_...` + `EXISTS_SMALL_LE_CONST_ADD_p28`）。
3. **INCREASING_IN_ANGLE（108）**：唯一结构缺口 = `ANGLES_ADD_AFF_GE`。
   Lean 侧 `Kepler/Text/LocalAuto7.lean:768` 已有同名件但**仍 sorry**，且 LA28 不 import LA7。
   修法（LA7:762-765 已给配方）：本地 `w5cD_angles_add_aff_ge_p28` —
   `x = u + r•(v-u) + s•(w-u)`（r,s>0，`affGt` 抽取）→
   `x' := u + (r+s)⁻¹•(x-u)` 严格位于 segment（`Sbtw ℝ v x' w`）→
   `angle_smul_right_of_pos`/`angle_smul_left_of_pos` 归约 → Mathlib
   `angle_add_angle_eq_of_sbtw` 收口。其余配方已就绪：
   `EYYPQDW_NORMV3_p17` / `EYYPQDW_NORM_V3_V1_p17`（LA17，已证）、
   `xrr_increasing_le_p34` / `xrr_decreasing_lt_p34`（LA34，已证）、
   Mathlib `cos_lt_cos_of_nonneg_of_le_pi` / `strictAntiOn_cos`、
   `V3_DEFOR_IN_AFF_GT_V1_MK_p28`（W1 闭）、`upsX_pos_seg_p28` / `deforId_p28`（私助件已证）。
4. **A_COM_MK1（33）/ A_COM_MK1_TW（37）/ AA_COM_MK（41）/ AA_COM_MK_TW（47）**：
   体量最小，但全部经 `V3_DEFOR_INCREASING_IN_ANGLE` 或其后继传递 → **排在第 3 项之后**。
5. **2 支 KNOWN MIS-PORT**（`V3_DEFOR_EQ_IN_FF_SUB_MK_p28`、
   `V3_DEFOR_EQ_IN_FF_SUC_MK_SYM_TWO_CASES_p28`）不碰，待上游裁。

> 对 W1 注记的勘误：`Finset.inf` 工位并非只 W3 的 `A_COM_MK` 一支，而是
> **A_COM_MK / A_COM_MK_TW / B_COM_MK / B_COM_MK_TW 四支**（实测各含 1 处 `inf`+`SKOLEM`）；
> 反之 `A_COM_MK1`/`AA_COM_MK` 四支小件**不需要** inf，但被 INCREASING 门挡住。

## 6. 纪律 / 预算 / 风险

**纪律实测**：零 `lake build` / 零 `auto_gate` / 零官方地图；standalone `lean` 共 **4 轮**
（r1 6 errors → r2 RC=0；axioms_r2 RC=0；axioms_all_w2 RC=0），并发 1，`nice -n 19`；
`Work.lean` 编译 RC=0。主仓 `git status --porcelain` 收工为空；import 面**零变更**
（仍 `LocalAuto1 / LocalAuto17 / LocalAuto34 / Mathlib`，未 import `V3Coe`，无跨 coe 形站点）。

**预算**：工具调用 ≈ 48 / 上限 120；墙钟 ≈ 25 min / 上限 3h；自有 lean ≤ 3（实测 1）。

**风险与诚实边界**
1. **既有污染面（§3）**：4 支「看起来 clean」的公开 MK 件带 `sorryAx`；本波绕开但未根治
   （改动其证明体会破坏「删除面只许 sorry 行」铁律）。W3 若直接消费会污染公理面。
2. **INCREASING 门**：`ANGLES_ADD_AFF_GE` 一处缺口同时挡住 W2 余件与 W3 的 4 支小件、
   并可能波及 W5 azim 族（W1 §5 已把 INCREASING 标为 azim 公共上游）。优先级应高于
   W3 的 inf 折叠。
3. **`Finset.inf` 工位**：范围比 W1 注记大（4 支）；建议先做一次小工具引理
   `w5cD_csInf_finite_range_p28` 再展开，避免每件重造。
4. 本波 4 件均无跨 coe 形（`V3`/`WithLp`）站点，未触发 W1 站点 #5 那类 `ofLp` 改写。
