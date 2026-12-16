# DELIVERY — 车道 `cardff5-w1`（LA35 CARD_FF R-a 供出件 + LE3 根闭合，2026-10-31）

- 基线：`/tmp/LA35_stack33.lean`（14,862 行 / 5 根 sorry 位：pmPlaneCrowding :3082、
  EJRCFJD :6004、EQ4 :7847、CARD_FF×2 :7880/:7905）只读。
- 终态：`/tmp/LA35_stack34_w.lean`（**15,317 行** = 基线 + 455 行；快照副本
  `$S/LA35_stack34.lean`）。**sorry 5 → 4**（:3082/:6004/:7847/:15274）。
- **LE3 根已闭合**：`CARD_SLICE_FF_LE_3_p35` axioms = `[propext, choice,
  Quot.sound]` 标准三、零 sorryAx（`ax34.log` 实测）。EQ 根维持 sanctioned
  根 sorry（R-e `hdiag` 不在本车道范围），axioms = `[propext, sorryAx,
  choice, Quot.sound]`（自身根位，符合预期）。
- kit：`kit-stack33-cardff5.diff`（558 行 / 2 hunks，git 风格头 +
  `index d79d1fb..c22f5e2`；镜像四连 APPLY-CHECK/ROUNDTRIP/REVERSE-CHECK/
  REVERSE-ROUNDTRIP 全 PASS、双向字节一致）。
- 快照目录：`$S/cardff5-w1/`（kit diff、`LA35_stack34.lean`、终态探针
  `LA35_stack34_final.log`、axioms 探针 `ax34.log`、R-a 源块 `ra_kit.lean`）。

## 0. R-a 证明路线（一句话）

`LocalFan` 的 `Dih2k` 覆盖把 `dart1OfFan` 劈成面轨道 `FF` 与其 node 像
（有限计数 ⟹ 两半不交，即 `lfUniqueFirst_p35` 的 `hdisj` 论证、只用 card
合取）⟹ 度 1 顶点的唯一 dart 的 node 像是它自身、同时落进两半 ⟹ 矛盾；
`nodeMap` 阶 2 ⟹ `σ_w`（`Fan.sigmaFan`，ε-三条件由 **`Fan.SIGMA_FAN`**
供出，无需自证 argmin）在 ≥2 邻点上是对合；≥3 邻点不可能：取 `u2 = σ p1`
与第三邻点 `w3`，`p1`/`u2` 两点 ε-极小性 + `triAzimAdd_p35` 给出
`azim 0 w p1 w3 = azim p1 u2 + azim u2 w3 ≥ azim p1 u2 + (2π - azim p1 u2)
= 2π`，与 `azim_lt_two_pi` 矛盾；其中 `azim = 0` 退化（两邻点同方位射线）
由 `azim_eq_zero_iff` + `affGt_pair_iff` 化成"互为对方严格正系数组合"，
`fan7`（aff_ge 交公理）把一条边锥折叠进另一条 ⟹ 顶点与轴共线，违反
`fan6`；`hedge` 供出度 ≥ 1。三支合取 ⟹ 每顶点恰两邻。

## 1. 件清单（文末追加，全 private，全标准三）

| 件 | 内容 |
|---|---|
| `eeEdgeNe_p35` | fan 图的边不退化为单点（`Graph` 二点性；`:14858`） |
| `eeAzimNe_p35` | 两不同邻点方位角 ≠ 0（fan7 折叠 + fan6 反证；`:14877`） |
| **`eeTwoElms_p35`** | **R-a 供出件：`LocalFan V E FF → (∀ v ∈ V, ∃ w, {v,w} ∈ E) → ∀ u ∈ V, (EE_p3 u E).ncard = 2`（`:14997`）** |
| （迁移件）两根 | `CARD_FF_EQ_CARD_SLICE_FF_p35`（`:15274`，逐字冻结、体仍 sorry）/ `CARD_SLICE_FF_LE_3_p35`（`:15302`，逐字冻结、体闭合） |

删失说明：W2 时代的表面偏差注记（"`LocalFan` 不强制度 2、孤立点不可见"）
由 `hedge` 恰好补齐——`eeTwoElms_p35` 的前提正是根里现成的 `hedge`；
HOL `LOFA_IMP_EE_TWO_ELMS`（local_lemmas.hl:1899）的 HYP 层双射路线
（`BIJ_BETWEEN_FF_AND_V`）保持未用，路线全部落在 LA35 可见面内。

## 2. 根迁位说明（诚实口径 + 陈述冻结实测）

LE3 根体闭合需要 `cardFF_LE3_main_p35`（cardff4 kit，:14212 起）与
`eeTwoElms_p35`（文末），均晚于原根位 :7905——Lean 不允许前向引用。
纯追加无法闭合根，故把**两根声明（陈述逐字冻结、程序化 diff 实测
IDENTICAL×2）迁到文末 R-a 块之后**，原位留迁位注记。in-file 无任何其它
声明引用两根（grep 仅 :44 docstring 提及）✓。两根的 DISCHARGES 注记同步：
EQ 注明"gate (a) hEE2 已由 eeTwoElms_p35 闭合、残余 = R-e `hdiag` 供出"，
LE3 注明 CLOSED 与组装路线。若编排者要求根位不动，则本 kit 的闭合部分需
回退为"R-a 条件件 + 根体留 sorry"，陈述冻结不受影响。

## 3. 编译证据（官方口径两轮）

- **轮 1（终态直译、计时）**：`LA35_stack34_final.log`：**EXIT=0 /
  0 error**；4 处 `declaration uses 'sorry'` 位于 3082/6004/7847/15274；
  墙钟 **1:16.65**（200% cpu；基线 48s + 新件 455 行的增量）。
- **轮 2（axioms 探针）**：`ax34.log`（终态 + 20 条 #print 追加副本，
  EXIT=0）：20/20 输出——
  - R-a 三件（eeTwoElms / eeAzimNe / eeEdgeNe）+ 两 master
    （cardFF_EQ_main / cardFF_LE3_main）+ 11 回归件（cardFF_V /
    kchOrbitKit / kchNoTwoV / kchWindow / cardVGe3 / kchFFstep /
    faceAtFanDart_eq_FF / sliceFaceCard / diagWire / sliceFaceCount1 /
    dartEdge / lfVertKit）+ 公开回归件 CARD_FF_EQ_SCS_K_3：
    **`[propext, choice, Quot.sound]` ×18**；
  - **闭合根 CARD_SLICE_FF_LE_3_p35：`[propext, choice, Quot.sound]`**；
  - EQ 根：`[propext, sorryAx, choice, Quot.sound]`（自身根位）。
  - 探针文件名注意：axioms 副本名 `ax34.lean` 故 private 全名显示为
    `_private.ax34.0.Kepler.Text.*`；在 `LA35_stack34_w.lean` 自身模块即
    `_private.LA35_stack34_w.0.Kepler.Text.*`（同 cardff4 的 ax33 惯例）。

## 4. 调试轮（不占官方限额）

trunc 前缀探针（stack33:1–5571 + R-a 块）10 轮迭代，`trunc_ra.log` 为
终轮（EXIT=0 零 error）。主要坑与修法：ε-witness 需真 argmin（改用
`Fan.SIGMA_FAN`）；`Set.Finite.diff` 弃用（改 `subset` 路线）；
`module` tactic 本版本不解联立方程且不吃假设（e1/e2 改 `simpa`、e3/e4/
h5/hmul 改显式 `smul_add/smul_smul/add_assoc/add_smul/nth_rewrite` 链）；
`Set.mem_sdiff`/`mem_diff` 均为带显式 `x` 的形式（改 obtain 解构）；
docstring `/-` vs `/-!` vs `/--` 迁位注记的解析差。

## 5. 主仓纪律

- 主仓**零写入**：收工实测 `git status --short` 干净；全部工作在 /tmp 与
  `$S/cardff5-w1/`。
- 零 lake 子命令；未触 `lean/.lake/`、`/tmp/la35split/`；探针单进程串行
  （`nice -n 19`）。
- 新件零 sorry/admit/native_decide；零 `open Classical`（ε 由
  `Fan.SIGMA_FAN`/`Classical.epsilon_spec` 内部吸收）；禁项全清。

## 6. 资源自报（2× 口径）

- 工具调用：实际 ≈ 55 / 110；2× 估算 ≈ 100（逼近上限，已收尾）。
- 墙钟：实际 ≈ 1h20m（12 轮 trunc 探针 + 3 轮全文件 + 3 轮 axioms）；
  2× 估算 ≈ 2h40m——**略超 2h 系统口径，请编排者按此入账**（如需硬卡
  2h，本 DELIVERY 与 diff 已是完整交付态，无未完成悬挂）。

## 7. 下一车道接手点

1. **R-e（EQ 根唯一残余）**：`hdiag : ({v,w} : Set V3) ∉ E` 的供出
   （cardff4 DELIVERY §8.2 的 ~100–200 行定尺不变）。供出后 EQ 根以
   `cardFF_EQ_main_p35 V E FF v w HS hfan hedge hv hw hwv hsub hHS hfv
   hfw hdiag (eeTwoElms_p35 hfan.1 hedge)` 一行闭合（LE3 的闭合体即模板）。
2. LE3 根闭合体的根位问题（§2）如需回迁原位，须把 master+R-a 依赖树一并
   前移，工作量另估。
