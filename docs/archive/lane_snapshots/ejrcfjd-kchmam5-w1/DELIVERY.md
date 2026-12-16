# DELIVERY — 车道 `ejrcfjd-kchmam5-w1` — hno2（semi-ide）消解两件 + kchLfCyclicSet 本体 + KOMWBWC 全合取收口

- 日期：2026-10-30
- 基线：`/tmp/LA35_stack26k.lean`（12,191 行 / 5 sorry 位：3092/6014/7871/7886/7900）
- 产出：`/tmp/LA35_stack27k.lean`（**12,693 行 / 5 sorry 位不变，零新增**，
  = stack26k + 本波 kit，工作副本 in-place 形）
  + 本目录 `kit-kchmam5.diff`（in-place 双前缀：a/b 均为 `LA35_stack26k.lean`，
  编排者对工作副本 `git apply` 即得终态；573 行，+510）
  + `kit5.lean`（kit 源文全录：新件 + 编辑说明见块头注）
  + `axioms_out.txt`（6 件 axioms 普查实录）
  + `LA35_stack27k.lean`（终态全文快照）+ `final_full.out`（终态全文直译实录）。

## 0. 验证结论（全绿）

- **终态全文直译 EXIT=0，零 error**（`final_full.out`；探针单进程
  `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 lean`，
  迭代 r1–r13 收敛 + 终态 1 轮 + axioms 副本 1 轮，均 EXIT=0）。
- **diff 三检**：apply-check EXIT=0；apply 后与终态逐字节 cmp **IDENTICAL**；
  reverse（git apply -R 还原基线）cmp **IDENTICAL**。
- **axioms 普查**：本波落栈 6 件逐一 `#print axioms`，全部 =
  `[propext, choice, Quot.sound]` 标准三，**零 sorryAx**（`axioms_out.txt`）。
- **sorry 账**：终态实测 5 个 sorry 位（3092/6014/7871/7886/7900）与基线
  逐位一致，**零新增**；文件内其余 `sorry` 字样全为注释文本。
- **纪律**：主仓 tracked 零改动 ✓（工作树唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触）；草案/中间产物实时入本目录与
  `/tmp/kc5w1/`（探针刮擦）；零 lake 子命令；未触 `lean/.lake/`；未触构建锁
  `/tmp/kepler_build_lock.dir`；零 `open Classical` 新增；零 native_decide；
  零 sorry 新增。

## 1. 落栈内容（kit 块 502 行净增：新件 6 + W4 六件 hno2 V-限制化编辑）

插入位置：stack26k 末（kchAzimLast_p35 之后、namespace Kepler.Text 内）。
全件 private `_p35`、零 sorry。

### §1.1 新件 6

| 件 | HOL/LA5 锚 | 内容 |
|---|---|---|
| `kchPermPowIterate_p35` | — | `Equiv.Perm` 幂 = 函数迭代桥（pow_succ' 归纳）。 |
| `kchOrbitMapV_p35`（**件1**） | `LOCAL_FAN_ORBIT_MAP_V`（ll:469；LA5:1272） | `LocalFan + hEE2 ⇒ ∀ v ∈ V, orbitF_p3 (rhoNode1 FF) v = V`。p35 重建 HOL WRGCVDR 面、**免 BIJ_BETWEEN_FF_AND_V**：faceMap 幂 dart 首坐标按 ρ 推进（kchRhoDet_p35）+ FF = faceMap-轨道（LocalFan def）+ `(v, ρv) ∈ FF`（lfVertKit）⇒ V = witness 首坐标的 ρ-轨道；faceMap 置换有限 dart 集出正周期（`PermutesOn.pow_ncard_orbitMap_apply_self`）+ 周期平移不变（`kchPeriodMul_p35` 归约）⇒ 轨道与基点无关。 |
| `kchNoTwoV_p35`（**件2**） | `LOCAL_FAN_NOT_TWO_V_IN_E`（ll:441）+ `LOCAL_FAN_IMP_NOT_SEMI_IDE`（ll:671）；LA5:1272-1286 | **V 限制形 semi-ide** `∀ z ∈ V, ρ(ρz) ≠ z`（HOL NOT_SEMI_IDE 本即 V 限制形）。路线：ρ²z = z ⇒ 轨道 {z, ρz}（kchPeriodMod 2-归约）= V（件1）⇒ V 二元 ρ-圈 ⇒ FF = {(z,ρz),(ρz,z)}（kchDartInV/NonColl 四案例）且 dart1OfFan = FF（自环 dart 由 EE 两邻居剔除）⇒ CARD dart = 2 而 dih2k 首合取 CARD dart = 2·CARD FF = 4，矛盾。 |
| `kchPlaneOrth_p35` | — | 平面正交核：`(s•cv + t•cw) ⬝ᵥ (cv×cw) = 0`（混积循环恒等式 + antisymm）。 |
| `kchLfCyclicSet_p35`（**件3**） | `LOCAL_FAN_IMP_CYCLIC_SET`（ll:534）本体 + ORTHONORMAL_CYCLIC（ll:106） | `cyclicSet_p3 U 0 e` 四合取：0 ≠ e、U 有限（range-image 界）、轴向系数消零（平面确定性 kchPlaneDet_p35 + 正交核 kchPlaneOrth_p35 + `module` 线性组合）、U ∩ 轴线 = ∅（正交 + e⬝e > 0 ⇒ 系数归零 ⇒ z = 0 与 V 无 0 矛盾）；l = 0 退化支 U = {v} 直驳。 |
| `kchKOMWBWC_face_p35`（**件4**） | KOMWBWC（ll:1703） | **KOMWBWC 三合取全收口**：`LocalFan → hEE2 → kchKOMWBWC_p35`——cyclic-set（件3）+ pos-direct（kchPosDirect_p35）+ azim FIRST（kchAzimFirst_p35）+ LAST（kchAzimLast_p35），hno2 槽 = 件2。 |

### §1.2 W4 六件 hno2 V-限制化（编辑，非新件）

- 六件语句：`hno2 : ∀ z : V3, ρ(ρz) ≠ z` → `hno2 : ∀ z : V3, z ∈ V → ρ(ρz) ≠ z`
  （kchPosDirect_p35 / kchAzimSuccesor_p35 / kchAzimFirst_p35 / kchAzimSequence_p35 /
  kchAzimSmallest_p35 / kchAzimLast_p35；六件的内部使用点全在 V 内，证明体不变）。
- 唯一直接使用点：kchPosDirect 内 `hno2 px` → `hno2 px hpxV`（px ∈ V 已在context）。
- 依据：HOL `LOCAL_FAN_IMP_NOT_SEMI_IDE`（ll:671）结论本即 `∀ v ∈ V`——
  无界形因 rhoNode1 = Classical.epsilon 的 junk 值对 z ∉ V 不可控，**不可证**，
  V 限制形即 HOL 原貌。

## 2. 目标对照（交接优先序）

1. **hno2 消解两件**：✅ 件1（ORBIT_MAP_V 面）+ 件2（V 限制 semi-ide，
   含 dih2k 面数计数矛盾）落地；五件 azim + kchPosDirect 换装完成（编辑形，
   免独立 wrapper 层）；**KOMWBWC azim 两合取连带 pos/cyclic 三合取全部闭合**
   （件4 超额完成交接注记的"两合取"目标）。
2. **kchLfCyclicSet_p35 本体**：✅ 落地（ORTHONORMAL_CYCLIC 路线，≈120 行）。
3. **KOMWBWC 收口**：✅ `kchKOMWBWC_face_p35` 全三合取。
4. **不做**（遵交接）：OZQVSFF（独立小波）、KCHMAMG 总装（kchmam6）。

## 3. kchmam6 总装 / OZQVSFF 交接注记

- **KCHMAMG 总装**：`kchKOMWBWC_p35` 的消费面已全通——总装只需把
  `kchKOMWBWC_face_p35 hfanL hEE2` 对接 KCHMAMG_p35 的对应槽位；
  `kchOrbitCycle_p35` 的 `l < CARD FF ⟹ hlsne` 桥：件1（orbit 面）+
  件2 + `V.ncard = FF.ncard`（BIJ 面：`fst : FF → V` 由 lfUniqueFirst/lfVertKit
  即双向）即可装 KOMWBWC 末点合取的前件（末点合取本体 = kchAzimLast 已在栈）。
- **OZQVSFF（ll:2056）**：未动。仍为独立小波（ConvexLocalFan def 在栈内
  Fan.lean；azimInFan/wedgeInFanGe 消费件在栈 :5309-5368；正文 ≫150 行）。
- **cyclicSet_p3 首合取形**：`0 ≠ e`（非 e ≠ 0），下游消费件注意方向。
- **ρ-轨道语料**：件1 的 `∀ v ∈ V, orbitF_p3 (rhoNode1 FF) v = V` 可直接
  供 `kchOrbitCycle_p35` 的 horb 槽（周期 p、两两相异、V.ncard = p 全量输出）。

## 4. 纪律自报

- 工具调用：≈50 / 110 ✓（探针编译 15 轮：r1–r13 迭代 + 终态直译 + axioms
  副本；其余为 HOL/栈语料读取、草案写入与 diff 三检）。
- 墙钟：≈35 min / 120 min ✓（含 15 次串行探针 ≈ 25 min）。
- 主仓 tracked 零改动 ✓；untracked 唯一 `lean/Kepler/A2QITNPEAGlue.lean`
  未触 ✓；零 lake / 零 .lake / 零构建锁 ✓；探针单进程 nice 19 串行 ✓。
- 零 `open Classical` 新增 / 零 native_decide / 零 sorry 新增 ✓；
  新落 6 件 axioms 全 = 标准三 ✓。
- 草稿/中间产物实时入本目录（kit5.lean 即探针迭代终态）；
  `/tmp/kc5w1/` 仅探针刮擦 ✓。
