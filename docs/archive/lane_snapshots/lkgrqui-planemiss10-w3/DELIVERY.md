# lkgrqui-planemiss10-w3 DELIVERY（LA35 (A) 缠绕提升 · R 根三步杀法 · 步 (i) 面内分支闭死）

日期：2026-10-28。车道：lkgrqui-planemiss10-w3。结论：**未闭**（`pmPlaneCrowding_p35`
本体唯一 sorry 维持，M0 维持，sorry 账 **5→5** 不变，`TECOXBMv2_p35` 维持
sorryAx），但按 pm9 定尺的「步 (i)」**整建制闭死了一个更强的核心**：

**任何三个两两弦 ∈ [2, cstab] 的共轴-正交 annulus 点不存在**（pmOrthoTriCstabKill_p35，
全闭、标准三、零定向前提）。这直接闭掉根的 **d = 2 挤压分支的 blocked/同侧情形**
（u, x₁, w 全在镖面 P 时），且**完全绕开** pmDiag2Squeeze + 象限收口 +
pmNotSameRay 的原定路线——不需要任何 winding direction 数据。

按硬上限自报：工具调用 ~72，墙钟 ~1h50m。全文件直译 **1 轮 exit 0**（含
20 条 #print axioms，限额 ≤2 用 1）。

## 1. 已交付（本目录 + /tmp/pm10w3/ + 终态存档 /tmp/LA35_row7v5_pm10.lean）
- `/tmp/LA35_row7v5_pm10.lean`：终态全文件（**11,308 行** = pm9 基线 10,855 +
  本车道 453 行；sorry 位 **5 个不变** = pmPlaneCrowding 本体 + 4 个无关根）。
  **全文件直译 exit 0（lean v4.32.2，零错零 sorry 增量）**。
- `kit-planemiss10-incremental.diff`（464 行；双前缀规范
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`；基线 =
  `/tmp/LA35_row7v5_pm9.lean`，即行 7 v8 + pm9 kit 之后的状态）：
  **apply-check PASS（exit 0）+ roundtrip cmp IDENTICAL + reverse-check PASS
  （reverse 后 cmp 基线 IDENTICAL）**（实测，见 /tmp/pm10w3/check/）。
  插入点：`pmAzimOrthoGapGe_p35` 之后、`pmPlaneCrowding_p35` docstring 之前
  （pm9 kit 之后，唯一插入块；不触陈述行）。
- `axcheck-pm10.out`：`#print axioms` 实测——**18 件新件全部
  [propext, choice, Quot.sound] = 标准三**；`pmPlaneCrowding_p35` /
  `TECOXBMv2_p35` 维持 sorryAx（根未闭，预期）。

## 2. 新件清单（18 件，全部 private `_p35`、零 sorry、无 open Classical / native_decide）
三步杀法引擎——弧记账 + 半径钳制（步 (i) 核心，FAN-free，无条件定向）：
1. `pmOrthoTriFarSplit_p35`：弦 ≤ cstab ⟹ 有向方位落近弧：`azim ≤ β ∨ 2π−azim ≤ β`（β := arccos(−10601/80000)）。
2. `pmOrthoTriAzimNe0_p35`：弦 ≥ 2 ⟹ 有向方位 ≠ 0（cos ≤ 2719/3969 < 1）。
3. `pmOrthoTriCos23_p35`：cos(2π/3) = −1/2。
4. `pmOrthoTriBetaLe_p35`：β ≤ 2π/3。
5. `pmOrthoPinch_p35`（**半径钳制**）：弦 ≥ 2 + cos δ ≥ w ⟹ `‖x‖‖y‖ ≥ (2313·3969/25·…) = (4 − (2h0−2)²)/(2(1−w))`（参数化 w；用例 w = 3283/5000 ⟹ prod ≥ 9324/1717）。
6. `pmOrthoTriCosA_p35`：cos α = 2719/3969（α := arccos(2719/3969)）。
7. `pmOrthoTriCosB_p35`：cos β = −10601/80000。
8. `pmOrthoTriSinA_p35`：sin α ≥ 7284/10000。
9. `pmOrthoTriSinB_p35`：sin β ≥ 9911/10000。
10. `pmOrthoTriHalf_p35`：cos(β/2) ≥ 3283/5000。
11. `pmOrthoTriBA_p35`：cos(β − α) ≥ 63/100。
12. `pmOrthoTriCos2A_p35`：cos(2α) = −967039/15752961（**注意**：3969² = 15752961，pm9 前车道所有笔算把此处写成 15753961，本车道 norm_num 实测纠正）。
13. `pmOrthoTriCosMono_p35`：cos 在 [0, π] 反单调（Mathlib `cos_le_cos_of_nonneg_of_le_pi` 封装）。
14. `pmOrthoTriCosSym_p35`：离轴方位余弦方向对称（azim_compl + 周期性）。
15. `pmOrthoTriDead_p35`（**远对死局**）：(v,w) 弧压到 β/2（cos ≥ 3283/5000）+ (u,v) 弧远（cos ≤ −967039/15752961）⟹ False：钳制给 ‖v‖ ≥ 25900/12019 ≈ 2.155、annulus 给 ‖u‖ ≥ 2 ⟹ dist(u,v)² ≥ 9.1727 > cstab² = 9.0601。
16. `pmOrthoTriFar3_p35`：恰一远弧分支的完整收口（B, C ≥ α、B + C ≤ β、cos(远对) ≤ cos 2α、β/2 分叉对称两例）。
17. `pmOrthoTriCycleKill_p35`：链序三弧账全分支（两远弧 linarith 死 / 全近弧等式级联死 / 单远弧 → Far3）。
18. `pmOrthoTriCstabKill_p35`：**主件**——无任何定向前提的三共面点矛盾。

## 3. 杀法结构（下一车道最有价值的产出）
对共面三元组（轴 ax ≠ 0、三点离轴正交、annulus、两两弦 ∈ [2, cstab]）：
- 三环弧 A₁ + A₂ + A₃ = 2π（链序：`pmAzimNormalChain_p35` + `azim_compl`；
  反序 ⟹ 换标 q↔r，假设组 3-对称）。
- 每弧 ∈ [0, β] ∪ [2π−β, 2π]（FarSplit），β ≤ 2π/3 ⟹ 至多一远弧
  （两远：和 ≥ 8π/3 > 2π，linarith 死）。
- 全近：2π ≤ 3β ≤ 2π 等式级联 ⟹ A₁ = β = 2π/3 ⟹ cos = −1/2 与
  FarCos 的 ≥ −10601/80000 矛盾（注意 −1/2 < −10601/80000 ✗）。
- 单远弧（WLOG A₁）：B, C ≥ α、B + C ≤ β ⟹ cos A₁ = cos(B + C) ≤
  cos 2α = −967039/15752961 < 0；β/2 分叉（B ≤ β/2 或 C ≤ β/2，因
  B + C ≤ β）+ 弦 ≥ 2 钳制 ⟹ 近弧对半径 ≥ 25900/12019、远对另一端 ≥ 2
  ⟹ dist(远对)² ≥ 9.1727 > 9.0601（Dead 件）。

## 4. 精确卡点（下一车道施工图，按优先级）
- **(a) d = 2 的 x₁ 离面分支**：u, w ∈ P、x₁ 严格离面、三对弦 ∈ [2, 3.01]
  数值上**可满足**（实例：u = (2,0,0)、w = (1, ±√3, 0)、x₁ = (0,0,2)，
  镜像半空间侧；弦 = 2, 2.828, 2.828 ✓）。k = 4 时第 4 点 x₃ 数值上处处死
  （本车道手工排查：x₃ 的 w-弦 ≤ 3.01 与 x₃-u ≥ 2、x₃-x₁ ≥ 2 联立在
  annulus + 半空间内无解），但**证明件未建**——需要的形态：「u, w ∈ P
  远对 + 离面 x₁ + 第 4 顶点 + hup ⟹ False」，本质是离面投影半径 r_p 与
  竖高 h 的耦合账（pm9 的 HeightSq 可复用）。
- **(b) d ≥ 3 方向引擎**：面内 run 的 winding order 缺件——
  `pmAzimNormalChain_p35` 只给有序链，环极角序/扇区方向需要
  ConvexLocalFan ⟹ 方向的引理（HOL 路线：AZIM_CYCLE_EQ_SIGMA_FAN +
  LOFA_DETERMINE_AZIM_IN_FA；栈内已有标准三件 mono_sigma_fan /
  permutes_sigma_fan / sum2_azim_fan / unique_azim_point_fan，
  **接口化即可用**——下一车道第一优先）。
- **(c) d ≥ 3 计数+半径耦合**：方向账到手后，u→w 远弧模式和 ≥ 140.2°，
  近弧模式落到本车道 Dead/钳制算术的复用面（bounce 配置死于跨弧半径钳制：
  87.6° 弧对 r ≤ 2.15 与 48.6° 弧对 r·s ≥ 11.73 联立爆 annulus 上界）。
- **闭合组装**：hroot 的三分支各已有 hup（Case A hop / Case B hsurv /
  Case B hdneg 全部 `pmTiltUpperHalf_p35` / `pmFlatAUpperHalf_p35`），
  (a)(b)(c) 到手后按 d 分派即闭；`pmOrthoTriCstabKill_p35` 即 d=2-面内分支
  的现成收口。

## 5. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）。
- 无任何 `lake` 子命令；未触 `lean/.lake/` 与构建锁 `/tmp/kepler_build_lock.dir`。
- 探针走 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/v4.32.2/bin/lean`
  单进程串行（P1×5 轮 + P2×1 + P3×4 + P4×5 ≈ 15 轮实编译，含截断探针）；
  **全文件直译 1 轮 exit 0**（限额 ≤2，余 1 未用）。
- 草案零 sorry；`pmPlaneCrowding_p35` 陈述冻结逐字（kit diff 不触陈述行）；
  未 `open Classical`、未 native_decide。
- **算术纠错记录**：3969² = 15752961（前车道笔算误为 15753961），
  cos(2α) = −967039/15752961；sin α = 0.72849（7284/10000 下界）。
  全部由 norm_num 实测锁定。

## 6. 闸命令草案（不跑；编排者据 kit 合成行 7 v9 后执行）
```bash
# 1) 合成（基线 = 行 7 v8，即已含 pm9 kit 的 lean/Kepler/Text/LocalAuto35.lean）
patch -p1 lean/Kepler/Text/LocalAuto35.lean < kit-planemiss10-incremental.diff
#    （本车道实测：apply exit 0；roundtrip cmp IDENTICAL；reverse cmp 基线 IDENTICAL）
# 2) 构建闸（编排者侧持构建锁 /tmp/kepler_build_lock.dir）
#    lake build Kepler.Text.LocalAuto35
# 3) axioms 闸（预期）：18 件新件 = [propext, choice, Quot.sound]；
#    pmPlaneCrowding_p35 / TECOXBMv2_p35 = [propext, sorryAx, choice, Quot.sound]
#    （sorry 5→4 仅在下一阶段 (a)/(b)/(c) 闭根后达成）
```
