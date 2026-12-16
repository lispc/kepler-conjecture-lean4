# DELIVERY — sc6i1prove-w1：`SCS_6I1_BERAK_BY_CSTAB` 证明波

车道：sc6i1prove-w1 ｜ 日期：2026-11-13 ｜ 基线：HEAD `3cb72c17`（侦查期间两车道落库：
`2b4dd377` jv23-w1、`7a08f96f` tfitskcv1-w1；与本链相关的 LA1/LA17/LA20/LA26/LocalConcl
均未被触碰，全部结论已在最新树上重验）

## 判词：**BLOCKED（单点阻塞）**

`patch.diff` = **0 字节**（aq13-w1 先例：判 BLOCKED 时空 diff 交付）。主仓 tracked 零改动。

**唯一阻塞点：`JLXFDMJ_p27`（LA27:1793）——三种形态全部 `sorryAx`：**

| 形态 | 位置 | 公理面（探针实测） |
|---|---|---|
| hmn-ful `JLXFDMJ_p27` | LA27:1793（body 显式 `sorry`） | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| hmn-free `JLXFDMJ_concl` | LA1:3720（body 显式 `sorry`） | 同上（含 sorryAx） |
| 转接 `JLXFDMJ_discharged` | LocalConcl:5127（← 上者） | 同上（含 sorryAx） |

## 对工单判词的勘误（机器证据为准，AGENTS §7）

工单称「LA1 的 wires 是 hmn-free 强形（= hNL 全量证明体，直接可引）」——**部分不成立**：

- **已证、可直接引的 LA1 hmn-free wires**：`MXQTIED_concl`、`PEDSLGV1_concl`、
  `PEDSLGV2_concl`（均标准三，探针实测）。注意这三件的 docstring「Proof pending」
  是**过时注释**（MXQTIED_concl 体在 LA1:3259-3348 为完整真证）。
- **仍未证的 LA1 hmn-free wires**：`RRCWNSJ_concl`（LA1:3673）、`JCYFMRP_concl`（LA1:3681）、
  `JLXFDMJ_concl`（LA1:3720）——全部 `sorryAx`。矩阵 row 12 的「三条 wire 全 R」对这三件仍然成立。
- **意外的好消息**：三件 hmn-ful 转接形中前两件已真证且形状适配本链的 `hmn` 前提——
  `RRCWNSJ_p26`（LA26:1343，`75ed6d07` 真证）、`JCYFMRP_p27`（LA27:1417，`55512ac9` 真证），
  均标准三。LocalConcl 的 `RRCWNSJ_discharged`/`JCYFMRP_discharged` 已随之自动翻净
  （LocalConcl:3855/3868 的「Twin still sorried」注释已过时）。
- 结论：接线**不需要** LA1 的 hmn-free 强形（工单路线本就声明「hmn-ful 转接件不需要」，
  实际恰好反过来——hmn-ful 可用、LA1 强形不可用，但对 RRCWNSJ/JCYFMRP 两种形态
  都不构成形状障碍）。**唯一缺的就是 JLXFDMJ 的任何一种已证形态。**

## 阻塞点的数学定位（为什么绕不开）

`SCS_6M1_IMP_SCS_6T1`（HOL hexagons.hl:1740-1810）的本体结构在 Lean 全部可接：

1. `v ∈ MMs scs6M1` + `MMS_IMP_BBS_p28` → `BBs scs6M1 v`（边距 ∈ [2, 2h0]）✓
2. `RRCWNSJ_p26 hmn …` → `scsGeneric v` ✓（辅助件全绿：h0_LT_B/B_LE_CSTAB/CARD_SCS_M/SCS_M_6M1 等）
3. `JCYFMRP_p27 hmn …` → `∃ i₀, dist (v i₀) (v (i₀+1)) = 2` ✓
4. **缺口**：`MXQTIED_concl` 转移 6M1→6T1 需要 `BBs scs6T1 v`，其**边槽上界**
   `dist (v i) (v (i+1)) ≤ scs6T1.b i (i+1) = 2`，而第 1 步只给出下界 `≥ 2`。
   全边 `= 2` 恰是 **JLXFDMJ 的数学内容**（JLXFDMJ.hl:214-227：从一条种子边经归纳
   传播到全部边）。无 JLXFDMJ/等价传播件，此步无任何已证替代（全树 grep 无
   「∀ i, dist (v i) (v (i+1)) = 2」型已证引理）。
5. 传播路线的替代件 `TFITSKC_p27`（单步传播）在 **HEAD 仍为 sorry**；
   工作树中 tfitskc-w1 车道有**未落库**的 TFITSKC_p27 真证（git diff LA27 +47 行），
   但不可作为本波落库依据。

链式传导：`6M1 件`（卡 JLXFDMJ）→ `SCS_6I1_IMP_SCS_6T1`（+PEDSLGV2_concl ✓）→
`SCS_6I1_BERAK_BY_CSTAB`（+STAB_IS_SCS_p17 ✓ / PEDSLGV1 ✓）。一层 6 绿全部核实
（探针：SCS_6T1_IS_SCS、STAB_IS_SCS_p17、SCS_6I1_IS_SCS、K_SCS_6I1、SCS_6I1_BASIC、PEDSLGV1 均标准三）。

## 下游确认（本波的真实价值面）

- `AQICLXA`/`FZIOTEF`/`AQICLXA_SLICE`/`FUNOUYH_SLICE`（LA20）**全部标准三**
  （m1a-root-w2 已于 2026-11-04 还清；LocalConcl:5326 的「the axiom arrives from
  AQICLXA/FZIOTEF」注释已过时）。
- 因此 `OEHDBEN_discharged`/`JEJTVGB_p16`/`nonlinear_imp_lp_main_estimate_p16` 的
  唯一现存 sorryAx 来源就是本链三件（探针实测仍含 sorryAx）。**一旦本链三件真证，
  OEHDBEN 全链自动翻净**——本波落库面 = LocalConcl 3 sorry 清掉、锥内 −1（SORRIED 69→68
  的下一档），价值确认无误，只是被 JLXFDMJ 卡住。

## 接线预案（解阻后一次通过用；陈述零改动）

LocalConcl 已 import LA1/LA17/LA20/LA26/LA27/LA28（:488-508），零 import 变化。

**案 A（HOL 正路线，待 JLXFDMJ_p27 真证后）** — 预估 6M1 件 ~150-250 行、6I1 件 ~20 行、BERAK 件 ~40 行：
- `SCS_6M1_IMP_SCS_6T1`：`MMS_IMP_BBS_p28` → `RRCWNSJ_p26 hmn` → `JCYFMRP_p27 hmn`（取种子边 i₀）→
  `JLXFDMJ_p27 hmn … i₀`（得 `∀ j, dist (v j) (v (j+1)) = 2`，scsM 6M1 = ∅ 故 j%6 ∉ ∅ 自动）→
  `MXQTIED_concl scs6M1 scs6T1 v …`（边 a 等 = `A_6M1_EQ_6I1_EDGE` 同款 `simp [scs6M1, scs6T1,
  mkUnadornedV39, csAdj]`；单调性 = `csAdj_le_p20` 同款：a 表恒等、b 表 2 ≤ 2h0/6=6；
  d/k/M 等 = `SCS_M_6M1`/`SCS_M_6T1`/rfl）→ `BBs scs6T1 v` 按 csAdj 三槽（mod-6 同点/邻点/其它）
  case 分析（模板：LA20 `BB_6I1_IS_BB_6M1` :790-807）。
- `SCS_6I1_IMP_SCS_6T1`：仿 HOL 1812-1827——`SCS_6M1_IMP_SCS_6T1 hmn` + `PEDSLGV2_concl v hv
  (fun i j hdij => le_of_lt (hdiag i j hdij))`；diag 假设 `cstab < dist` 与 PEDSLGV2 所需
  `cstab ≤ dist` 一步 `le_of_lt` 转换。
- `SCS_6I1_BERAK_BY_CSTAB`：仿 HOL 1831-1888——`scsArrowV39`（LA1:805 定义：
  `RHS 全 isScs ∧ (LHS MMs 全空 ∨ ∃ s' ∈ RHS, MMs s' ≠ ∅)`）：
  - 第 1  conjunct：`s = scs6T1` 用 `SCS_6T1_IS_SCS`；`s = stab i j` 用
    `STAB_IS_SCS_p17 (SCS_6I1_IS_SCS) (SCS_6I1_BASIC) (K_SCS_6I1 ▸ 3<6) hdij`
    （a i j ≤ cstab 由表计算 2h0 ≤ cstab，`two_h0_le_cstab_p20` 同款）。
  - 第 2 conjunct：`MMs scs6I1 = ∅` 走左支；非空取 v，`by_cases` 全局 diag>cstab：
    是 → 见证 `⟨scs6T1, inl rfl, v, SCS_6I1_IMP_SCS_6T1 hmn v hv hdiag⟩`；
    否 → 取 i j（¬cstab<dist 即 dist ≤ cstab）→ `PEDSLGV1 v i j hv hdij hdist` →
    见证 `⟨stab i j, inr ⟨i,j,hdij,rfl⟩, v, …⟩`。

**案 B（传播备选路线，待 tfitskc-w1 的 TFITSKC_p27 落库后）**：`JCYFMRP_p27` 出种子边 i₀ 后，
`TFITSKC_p27 hmn …` 单步传播 i₀ → i₀+1 → …，`Nat.rec` 六步 + `periodic_mod` 收口得
`∀ j, dist (v j) (v (j+1)) = 2`，其余同案 A。数学内容与 HOL 正路线同构（JLXFDMJ.hl 本体
即种子边外扩归纳），但非 hexagons.hl 的逐行路线，且依赖未落库件，**不建议优先**。

## 建议编排动作（任选其一后重发本波）

1. **优先**：JLXFDMJ_p27（K4b，pq 排队「Wave 1-A」，600-800 行，无 sorry 门——
   SCS_M_EQ_1/CHANGE_*_MOD 已证）——它还同时解锁 SCS_4I1/4I2 两件（pq #7/#8/#9），杠杆最大。
2. 或者：待 tfitskc-w1 落库 TFITSKC_p27 后走案 B（但注意 TFITSKC_p27 自身落库前不可引用）。

## 环境与方法

- 新规纪律全守：同时 ≤1 lean/本车道；`lake env lean` 单文件直编，零 `lake build`；
  两次探针编译均 nice -19、当时 pressure=1。
- 产物：`patch.diff`（0 字节）、`DELIVERY.md`、`Evidence.md`、`logs/`
  （probe 源码 + 两轮全量输出 + 源码态快照）。主仓 tracked 零改动。
