# DELIVERY — 车道 `ejrcfjd-kchmam4-w1` — KCHMAMG 链 azim 槽 5 件 + 轨道桥 + 弃件重推 W4

- 日期：2026-10-30
- 基线：`/tmp/LA35_stack25k.lean`（10,599 行 / 5 sorry 位：3092/6014/7871/7886/7900）
- 产出：`/tmp/LA35_stack26k.lean`（**12,191 行 / 5 sorry 位不变，零新增**）
  + 本目录 `kit-kchmam4.diff`（in-place 形：a/b 路径均为 `LA35_stack25k.lean`，
  编排者直接在工作副本 `git apply` 即为就地补丁，1600 行 / +1592 行）
  + `kit-kchmam4-reverse.diff`（反向 diff，a/b 均为 `LA35_stack25k.lean`）
  + `kit4.lean`/`kit4b.lean`/`kit4c.lean`/`kit4d.lean`（kit 块源文 1592 行，4 段）
  + `axioms_out.txt`（23 件 axioms 普查实录）
  + `LA35_stack26k.lean`（终态全文快照）+ `final_full.out`（终态全文直译实录）。

## 0. 验证结论（全绿）

- **终态全文直译 EXIT=0，零 error**（`final_full.out`；探针单进程
  `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean`，6 轮迭代
  r1–r6 + 终态 1 轮 + axioms 尾注副本 1 轮，均收敛）。
- **diff 三检**：apply-check PASS；apply 后与终态逐字节 cmp **IDENTICAL**；
  reverse（-R 应用于终态还原基线）cmp **IDENTICAL**。
- **axioms 普查**：本波落栈 23 件逐一 `#print axioms`，全部 ⊆
  `[propext, choice, Quot.sound]` 标准三，**零 sorryAx**（`axioms_out.txt`；
  kchPeriodMul/Mod 仅 [propext]，kchOrbitKey 仅 [propext, Quot.sound]）。
- **sorry 账**：stack26k 实测 5 个 sorry 位（3092/6014/7871/7886/7900）与
  stack25k 逐位一致，**零新增**；文件内其余 `sorry` 字样全为注释文本
  （含本波 kit 头注"零 sorry"字样），非 sorry-项。
- **纪律**：主仓 tracked 零改动 ✓（工作树唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触）；全部写入 `/tmp/kc4w1/`（探针刮擦）
  与本快照目录（草稿实时入 $S）；零 lake 子命令；未触 `lean/.lake/`；未触
  构建锁 `/tmp/kepler_build_lock.dir`；零 `open Classical` 新增；零
  native_decide；零 sorry 新增。

## 1. 落栈内容（kit 块 1592 行：23 件，全部 private `_p35`，零 sorry）

插入位置：stack25k 文件末（`kchMemAffGePair_p35` 之后、namespace 内）。
世界映射（kit 头注全录）：`localFan_p2` ↦ `LocalFan`（外加
`hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`）；`rhoNode1_p2` ↦ `rhoNode1`；
`plane_p2` ↦ `kchPlane_p35`；`wedgeGe_p2` ↦ `wedgeGe`（PackingAuto2 同形）；
`azimCycle_p2` ↦ `azimCycle_p3`；轨道集形 `{ρ^[n] v | n ≤ l} = U` ↦
`(fun n => (rhoNode1 FF)^[n] v) '' Set.Iic l = U`（KCHMAMG_p35 消费形）。

### §1.1 世界桥 5 件

| 件 | 内容（LA5/HOL 对照） |
|---|---|
| `kchFanVNeApex_p35` | `FAN_IMP_V_DIFF`（fan2 = apex ∉ V 直取，2 行） |
| `kchCharLite_p35` | `LOCAL_FAN_CHARACTER_OF_RHO_NODE` 前两合取（ρx ≠ x ∧ ¬Col{0,x,ρx}）；lfVertKit + fan6 合成，免 ORD2 链 |
| `kchCollTripleIff_p35` | LA5 `collinear_triple_iff` 逐字移植 |
| `kchXInAffGe1_p35` | LA5 `X_IN_AFF_GE11`（witness 直构） |
| `kchNoncolTriple5_p35` | LA5 `la5_noncol_triple_of_dot_cross_pos` 五合取版（kchNoncolTriple + kchMixedProdRangeAzim 组装；COLLINEAR_CROSS_0 ↦ kchCollinear3Cross） |

### §1.2 轨道周期计数 4 件（la5_orbit_cycle 卡片桥，纯迭代计数、零几何依赖）

`kchPeriodMul_p35`/`kchPeriodMod_p35`/`kchOrbitKey_p35`/`kchOrbitCycle_p35`
（LA5 `la5_period_mul/la5_period_mod/la5_orbit_key/la5_orbit_cycle` 逐字移植，
`orbitF_p2` ↦ `orbitF_p3`；结论 ∃ p, 0 < p ∧ f^[p] x = x ∧ 前 p 项两两相异 ∧
穷尽 V ∧ V.ncard = p）。kchmam5 装 `l < CARD FF ⟹ hlsne` 时以
`horb : ∀ x ∈ V, orbitF_p3 (rhoNode1 FF) x = V` 为前件（即 LA5
`LOCAL_FAN_ORBIT_MAP_V` 面，**p35 侧该件仍未落**，见 §3）。

### §1.3 平面-楔链 8 件（含 kchmam3 弃件 kchPlaneDet 重推落地）

| 件 | 内容 |
|---|---|
| `kchSubNotColHullEq_p35` | LA5 `SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ` 逐字（finrank 路线：`affineIndependent_iff_not_collinear_set` + `finrank_vectorSpan` + `Submodule.eq_of_le_of_finrank_eq`——kchmam3 弃件账所称"不存在"实为带错命名空间前缀的查名；开放名下全部在位） |
| `kchPlaneDet_p35` | **kchmam3 弃件重推落地**：`THREE_NOT_COLL_DETER_PLANE`（kchPlane_p35 面） |
| `kchAffGe22_p35` | LA5 `AFF_GE22` 全件（mp 4 分支 + mpr 4 分支 witness if-链，逐字） |
| `kchAzimEq0GeAlt2_p35` | LA5 `AZIM_EQ_0_GE_ALT2` |
| `kchWedgeGeEqAffGe_p35` | LA5 `WEDGE_GE_EQ_AFF_GE`（~200 行逐字；`wedge_eq_affGt`/`affGt2_2`/`azim_eq_azim_iff_alt` 全在 import 链） |
| `kchFanInAffGeImpEq_p35` | LA5 `FAN_IN_AFF_GE_IMP_EQ` |
| `kchPosDirect_p35` | **kchmam3 弃件重推落地（带一个显式前件）**：`RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT`；半-单位元面 `LOCAL_FAN_IMP_NOT_SEMI_IDE` 以显式前件 `hno2 : ∀ z, rhoNode1 FF (rhoNode1 FF z) ≠ z` 承载（HOL 经 dih2k 面数计数消解；p35 侧轨道-面共轭链留 kchmam5，见 §3） |
| `kchNoncolU_p35` | `LOCAL_FAN_IMP_CYCLIC_SET` + `CYCLIC_SET_IMP_NOT_COLLINEAR` 的**消费面替代**：z ∈ U ⇒ ¬Collinear3 0 e z（plane-det 定平面 + 混积消元，免 cyclic-set 本体；l = 0 退化支混积自消零直驳） |

### §1.4 azim 槽 5 件（KOMWBWC azim 合取本体面，全落地）

| 件 | HOL/LA5 对照 | 备注 |
|---|---|---|
| `kchAzimSuccesor_p35` | `RHO_NODE_IS_SUCCESEOR_AZIM`（ll:1034 / LA5:2370） | 扇坍缩支 + 楔外支全链；Azsign ↦ kchMemAffGePair |
| `kchAzimFirst_p35` | `FIRST_AZIM_CYCLE_EQ_RHO_NODE`（ll:1204 / LA5:2509） | **IDENTIFY 走既定 epsFixed 路线**：`kchAzimCycleEps_p35` 展开 `azimCycle_p3` ε-支 + `epsFixed_p35` 严格最小唯一化（唯一性 = SUCCESEOR 严格不等夹逼），免 LocalAuto2 projection 局面、**免 cyclic-set 前件** |
| `kchAzimSequence_p35` | `SEQUENCE_OF_RHO_NODE_IS_SUC`（ll:1270 / LA5:2552） | sum4_azim_fan（TopologyFan 原名在链）+ azim_compl；JBDNJJB ↦ kchCrossDotSmulSin（正性判零同效）；非共线面 ↦ kchNoncolU |
| `kchAzimSmallest_p35` | `V_AZIM_SMALLEST_ELMS`（ll:1469 / LA5:2624） | 纯迭代归纳链 |
| `kchAzimLast_p35` | `AZIM_LAST_POINT_IN_RHO_SET`（ll:1566 / LA5:2668） | 同 FIRST 的 epsFixed 路线（p := ls） |

辅助：`kchAzimCycleEps_p35`（azimCycle_p3 ε-支展开引理，FIRST/LAST 共用）。
五件签名统一：`(hfanL : LocalFan V E FF) (hEE2) (hno2) (hv : v ∈ V) (hU : image-Iic = U) (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) (he : toLp (cross v ρv) = e)`（+ V_AZIM/LAST 的 `hls/hlsne`），与 `kchKOMWBWC_p35` def 的
前件面逐槽对齐。

## 2. 目标对照（交接优先序）

1. **azim 槽 5 件**：✅ 5/5 落地（SUCCESEOR/FIRST/SEQUENCE/V_AZIM/LAST），
   IDENTIFY 走 `epsFixed_p35` 严格最小唯一化 ✓。
2. **OZQVSFF**：❌ **本轮弃置**（诚实账）。ll:2056 正本实测 = ConvexLocalFan +
   interior_angle1 = π + ρ/ivs ∈ P 三合取，正文 ≫ 150 行（读至 :2135 仍在
   主体），消费面 `IN_WEDGE_IMP_AZIM_LE`/`LDURDPN`/`EXISTS_INVERSE_OF_V`/
   `LOFA_CARD_EE_V_1`/`LOFA_IMP_EE_TWO_ELMS` + conv0 开段机器在 p35 世界
   均无既有件，为独立大波工作量。建议 kchmam5/6 独立小波（ ConvexLocalFan
   def 已在栈内 Fan.lean，azimInFan/wedgeInFanGe 消费件已在栈 :5309-5368）。
3. **弃件重推**：`kchPlaneDet` ✅ 落地（新路线实为 LA5 finrank 原路线逐字）；
   `kchPosDirect` ✅ 落地（承载 hno2 前件）；`kchLfCyclicSet`/`kchPosDirect`
   的消费面（NoncolU）✅ 落地、cyclic-set 本体 ❌ 未落（KOMWBWC 第 1 合取
   仍需本体）；`kchDartNe`/`kchChar` 的前两合取 ✅（kchCharLite）落地、
   半-单位元合取 ❌ 未落。

## 3. kchmam5 总装交接注记

- **hno2 消解（semi-ide）**：五件与 kchPosDirect 共同前件
  `∀ z, ρ(ρz) ≠ z`。HOL 路：`ORD2_ORBIT_MAP`（ρ²v = v ⇒ 轨道 = {v, ρv}）+
  `LOCAL_FAN_ORBIT_MAP_V`（轨道 = V）+ `LOCAL_FAN_NOT_TWO_V_IN_E`
 （{v,ρv} ∈ E 且 V = 2 元 ρ-圈 ⇒ FF.ncard = 1 与 dih2k 的 2k 计数矛盾；
  LA5:1272-1286）。p35 侧 LocalFan 结构已携带 `Dih2k H FF.ncard`
 （LocalFan def 第 4 合取，本波 destructure 形 `⟨hF, x0, hx0, hFF, hdih⟩`），
  需补：`LOCAL_FAN_ORBIT_MAP_V` 面（ρ-轨道 = V，经 W2 kit 的 faceMap-共轭
  链）+ Dih2k 面数计数两件。补齐后五件换装免 hno2，KOMWBWC 总装即闭合
  azim 两合取。
- **cyclic-set 本体**（KOMWBWC 第 1 合取 `cyclicSet_p3 U 0 e`）：
  LA5:1134 `LOCAL_FAN_IMP_CYCLIC_SET` 逐段移植（点积面 ↦
  `kchCrossDotZero_of_mem_p35` + `kchPlaneDet_p35` 已在栈；有限性 = Iic 像；
  交空支 = fan2），预算 ≈ 100-150 行。
- **`l < CARD FF ⟹ hlsne` 桥**：`kchOrbitCycle_p35` 已在栈，补
  `orbitF_p3 (rhoNode1 FF) x = V`（轨道面）+ ρ 在 V 上单射（lfUniqueFirst
  已在栈）+ V.ncard = FF.ncard（BIJ 面）即可装 KOMWBWC 末点合取前件。
- **OZQVSFF**：见 §2.2，独立小波。
- **消费对齐**：五件直接回填 `kchKOMWBWC_p35` def 的
  `azimCycle_p3 U 0 e x = rhoNode1 FF x` 槽（FIRST/LAST）与 azim 严格序槽
 （SUCCESEOR/SEQUENCE 经 SEQUENCE 传递）。

## 4. 纪律自报

- 工具调用：≈78 / 110 ✓（探针编译 9 轮：名查 1 + kit r1–r6 + 终态 1 +
  axioms 副本 1；其余为 LA5/HOL/栈语料读取与草案写入）。
- 墙钟：≈95 min / 120 min ✓（含 9 次串行探针 ≈ 25 min）。
- 主仓 tracked 零改动 ✓；untracked 唯一 `lean/Kepler/A2QITNPEAGlue.lean`
  未触 ✓；零 lake / 零 .lake / 零构建锁 ✓；探针单进程 nice 19 串行 ✓。
- 零 `open Classical` 新增 / 零 native_decide / 零 sorry 新增 ✓；
  落栈 23 件零 sorry、axioms 全 ⊆ 标准三 ✓。
- 草稿/中间产物实时入 `$S/ejrcfjd-kchmam4-w1/`（kit4*.lean 四段即探针迭代
  的最终形态）；/tmp/kc4w1/ 仅探针刮擦 ✓。
