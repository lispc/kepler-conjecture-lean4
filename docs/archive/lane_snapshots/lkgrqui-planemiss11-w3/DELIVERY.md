# lkgrqui-planemiss11-w3 DELIVERY（LA35 (A) 缠绕提升 · R 根 d≥3 全支：(b) 方向引擎 + (c) 计数耦合）

日期：2026-10-28。车道：lkgrqui-planemiss11-w3。结论：**未闭**
（`pmPlaneCrowding_p35` 本体唯一 sorry 维持，M0 维持，sorry 账 **5→5** 不变，
`TECOXBMv2_p35` 维持 sorryAx），但按 pm10 施工图的 **(b) 方向引擎** 与
**(c) 计数/半径耦合** 整建制交付 **11 件全闭新件**（全部 standard-three、
零 sorry、无 open Classical / native_decide），其中 **`pmOrthoHexArcKill_p35`
是 d≥3 分支的第一个完整闭合核**：k = 6、对角环距 d = 3、两条三步弧全在镖面内
时，两条弧的方位链 + 2π 补角 + 远弧分裂直接死。

按硬上限自报：工具调用 **~48**，墙钟 **~1h10m**。全文件直译 **1 轮 exit 0**
（限额 ≤2，余 1 未用；含 11 条 #print axioms 的 axcheck 孪生件）。

## 1. 已交付（本目录 + /tmp/LA35_row7v5_pm11.lean）
- `/tmp/LA35_row7v5_pm11.lean`：终态全文件（**11,591 行** = pm10 基线 11,308 +
  本车道 kit 282 行 + 2 空行；code sorry 位 **5 个不变** = pmPlaneCrowding 本体
  + 4 个无关根）。**全文件直译 exit 0**（lean v4.32.2，零错、sorry 警告恰 5 条
  = 原 5 根，axcheck 孪生件 `final-axcheck.lean` 实测）。
- `kit-planemiss11-incremental.diff`（293 行；双前缀规范
  `--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/…`；基线 =
  `/tmp/LA35_row7v5_pm10.lean`，即行 7 v9 + pm10 kit 之后的状态；唯一插入块：
  `pmOrthoTriCstabKill_p35` 之后、`pmPlaneCrowding_p35` docstring 之前，
  不触陈述行）：**apply-check PASS（exit 0）+ roundtrip cmp IDENTICAL +
  reverse-check PASS（reverse 后 cmp 基线 IDENTICAL）**（实测，见
  /tmp/pm11w3/）。
- `axcheck-pm11.out`：`#print axioms` 实测——**11 件新件全部
  [propext, choice, Quot.sound] = 标准三**；`pmPlaneCrowding_p35` /
  `TECOXBMv2_p35` 维持 sorryAx（根未闭，预期）。

## 2. 新件清单（11 件，全部 private `_p35`、零 sorry）
(b) 方向引擎接口（环序 + Σ=2π 供给，全部 FAN-free、只吃非共线 + 有向前提）：
1. `pmOrthoArcChain3_p35`：**三步链**——单调序前提下，run 头到尾的方位 =
   三步方位之和（FAN-free `triAzimAdd_p35` 两次；pm10 的 `pmAzimNormalChain_p35`
   的长度-3 推广）。环序供给接口：吃 `azim 0 ax p q ≤ azim 0 ax p r ≤
   azim 0 ax p s` 两条序前提。
2. `pmOrthoCycleSum_p35`：**Σ=2π 供给**——单调三步 run + 闭合弧的和 = 2π
   （链 + `azim_compl`）。d≥3 环绕一周的方位账以此为底。

(c) 计数/半径耦合算术：
3. `pmOrthoStepGeA_p35`：步下界无条件化——弦 ≥ 2 的轴正交环偶，有向方位
   ≥ α := arccos(2719/3969)（方位 > π 时自动成立；pm9 `pmAzimOrthoGapGe_p35`
   的去 π-前提版）。
4. `pmOrthoStepGeQuart_p35`：α > π/4（cos(π/4) = √2/2 > 2719/3969 + 反单调）。
5. `pmOrthoTriBetaLt34_p35`：β < 3π/4（cos(3π/4) = −√2/2 < −10601/80000 +
   反单调）。**3α > 3π/4 > β 是新的 42° 级裕量**（pm10 只有 β ≤ 2π/3）。
6. `pmOrthoStepPi3_p35`：**弦=2 钳制**——轴正交环偶弦恰 2（上下界夹住）⟹
   cos(方位) ≥ 1/2；方位 ∈ [0, π] 时步 ≤ π/3。代数核：
   r² + s² − rs ≥ 4（(r−s)² + rs，r,s ≥ 2）。k=6 计数喂料的步算术。
7. `pmCountK6_p35`：**k=6 计数 conjunct 直给**——`ncard + k ≤ 6` 满强度
   ⟹ 大边集空 ⟹ 每条边 a = 2（下界贴死）∧ b ≤ 2h0。含跨周期回绕
   （i+1 = k 时经 `Periodic2` 归一到 0；注意 **本环境 omega 对目标中的
   裸数字 ≥ 2 失灵**——全部绕开，见 §5）。
8. `pmOrthoHexArcKill_p35`：**六边形双弧挤压（d≥3 第一闭合核）**——六个
   轴正交 annulus 点 `u → y1 → y2 → w` 与 `w → z1 → z2 → u` 两条连续三步弧，
   对角 `u,w` 弦 ∈ [2, cstab]，双弧各有单调序前提 ⟹ False。杀法：每弧链成
   方位位移 ≥ 3α > 3π/4 > β，而远弧分裂给 `azim w u ≤ β` 与
   `azim u w ≤ β` 至少一个——同侧矛盾。**不需要 k=6 计数件、不需要步上界**
   （只吃弦 ≥ 2、对角 ≤ cstab、⊥ax、annulus、序前提）。

常数库（√2/2 两侧夹逼，norm_num + 平方自乘路线）：
9. `pmOrthoSqrt2LtA_p35`：10601/80000 < √2/2。
10. `pmOrthoSqrt2HalfBig_p35`：2719/3969 < √2/2。
11. `pmOrthoTriCosPi3_p35`：cos(π/3) = 1/2。

## 3. 杀法结构（下一车道最有价值的产出）
d ≥ 3 ⟹ k ≥ 5，对角 (u,w) 两侧弧各 ≥ 2 中间点。全在面内的三步弧给出
位移 ∈ [3α, 3β] ⊂ [140.2°, 292.9°]；对角弦 ≤ cstab ⟹ FarSplit 把
`azim u w` 压进 [0, β] ∪ [2π−β, 2π]。于是：
- **k=6（两弧各 3 步）**：任一侧近窗 ⟹ 该弧位移 ≤ β < 3α ≤ 位移 ✗。
  `pmOrthoHexArcKill_p35` 整件闭合。
- **k=5（3+2 弧）**：3 步弧近窗同上死；幸存窗口 δ ∈ [2π−β, 3β]，另一弧
  2 步 ∈ [2α, β]（α ≤ 步 ≤ β−α 级）——纯方位账**有 93.5°–97.6° 的幸存缝隙**
  （对角 cos ≤ cos 2α ≈ −0.0614 只给 dist ≥ 2.91 < cstab）。杀缝隙需要
  **耦合步长-半径账**（见 PLAN §3）。
- **离面中间点**：pm8 象限件给"面内点被离面邻居单边夹逼 ⟹ 顶帽象限"
  （α ≤ 0 ∧ 0 ≤ β 或 0 ≤ α ∧ β ≤ 0，极角窗 [ω, π] vs {0} ∪ [π+ω, 2π)）；
  两窗交 = 0 ⟹ 面内点必有至少一侧面内邻居（面内 run 长 ≥ 2，离面也成 run）。
  离面点的高-投影半径耦合与 (a) 支共料（见 PLAN §2）。

## 4. 精确卡点（下一车道施工图，按优先级）
- **(i) 方向喂料（环序供给，(b) 的收尾）**：`pmOrthoHexArcKill_p35` /
  `pmOrthoArcChain3_p35` 吃的序前提（每弧两条）从哪里来——两条路线：
  (1) FAN 路线：`hfan' : FAN 0 (Set.range vv) E` 已在根上下文
  （`fanOfBB_p35`），`setOfEdge vv i = {vv i±1}`（`sfMemEdge_p35`），
  mono_sigma_fan / permutes_sigma_fan / sum2_azim_fan /
  unique_azim_point_fan / sigma_fan_in_setOfEdge 全部标准三在栈；
  (2) 顶帽代数路线：pmCapQuadSucc/Pred + 象限极角窗 + 对角近窗 ≤ β。
- **(ii) k=5-d=3 缝隙**：耦合步长-半径账（弧 2 双步的
  cos s ≤ (r_z²+r²−4)/(2 r_z r) 联立对角 dist ≤ cstab），~80–120 行。
- **(iii) 离面中间点**：顶帽窗 + 高-投影耦合（与 (a) 共料），~150–250 行。
- **(a) d=2 离面支**：定尺不变（离面投影半径 r_p、竖高 h 耦合
  + k=4 第 4 点/扇区账 ~200–300 行）；本车道确认其数值实例
  u=(2,0,0)、w=(1,±√3,0)、x₁=(0,0,2) 仍然自由，(c) 的缝隙杀法
  （耦合钳制）与 (a) 同构，建议同一车道连做。
- **组装闭合**：hroot 三分支（Case A hop / Case B hsurv / Case B hdneg）
  各已有 hup；(b)+(c) 齐后按 d 分派（草案见 PLAN §4，~50 行）。

## 5. 纪律账
- 主仓 tracked 零改动（git status 实测：唯一 untracked =
  `lean/Kepler/A2QITNPEAGlue.lean`，未触碰）；构建锁
  `/tmp/kepler_build_lock.dir` 未触；无任何 `lake` 子命令。
- 探针走 `LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19 …/v4.32.2/bin/lean`
  单进程串行（6 轮截断探针 + 8 轮微探针 + **1 轮全文件直译 exit 0**）。
- 草案零 sorry；`pmPlaneCrowding_p35` 陈述冻结逐字（diff 不触陈述行）；
  未 `open Classical`、未 native_decide（基线既有 preamble 的 open 不在本
  kit 内）。
- **环境坑账（下一车道必读）**：本环境（Kepler imports 全链后）**omega
  对目标中裸数字 ≥ 2 的目标失灵**（`i + 1 < 6` 报 "no usable
  constraints"，含数字的假设可读）；linarith 同样受害。绕法：目标保持
  符号化（s.k 不换成 6）、纯 Nat 引理（Nat.lt_succ_self /
  Nat.le_of_succ_le_succ / Nat.ne_of_gt / Periodic2 移位形式 +
  Nat.zero_add）、norm_num 只用于小数字常式。另：`Set.ncard` 在本版
  Mathlib 是 **ℕ-值**（不是 ℕ∞），`Set.ncard_pos (hs := …)` 需显式喂
  Finite（`Set.Finite.subset (Set.finite_Iio …)` 可造）。

## 6. 闸命令草案（不跑；编排者据 kit 合成行 7 v10 后执行）
```bash
# 1) 合成（基线 = 行 7 v9，即已含 pm10 kit 的 lean/Kepler/Text/LocalAuto35.lean）
patch -p1 lean/Kepler/Text/LocalAuto35.lean < kit-planemiss11-incremental.diff
#    （本车道实测：apply exit 0；roundtrip cmp IDENTICAL；reverse cmp 基线 IDENTICAL）
# 2) 构建闸（编排者侧持构建锁 /tmp/kepler_build_lock.dir）
#    lake build Kepler.Text.LocalAuto35
# 3) axioms 闸（预期）：11 件新件 = [propext, choice, Quot.sound]；
#    pmPlaneCrowding_p35 / TECOXBMv2_p35 = [propext, sorryAx, choice, Quot.sound]
#    （sorry 5→4 仅在 (a)/(b) 喂料/(c) 缝隙/组装 全闭后达成）
```
