# DELIVERY — lane `ejrcfjd-monotrig-w1`（COVEX 章 GATE-B MONO_AZIM 单步三角）

日期：2026-10-28　基线：`/tmp/LA35_stack30.lean`（13,415 行 / 5 sorry，covex2 波终态）
终态：`/tmp/LA35_stack31.lean`（13,573 行 / **5 sorry**，sorry 位
3092/6014/7871/7886/7900 与基线逐字相同；全文件直译 exit 0）
交付：`kit-monotrig-ejrcfjd.diff`（双前缀 `a/lean/Kepler/Text/LocalAuto35.lean
b/…`，对 stack30 apply-check PASS + roundtrip cmp IDENTICAL + reverse-check
PASS）+ 本文件 + `probes_x/`（探针与输出存档）+ `monotrig_block.lean`（新增块
纯文本）+ `LA35_stack30.lean`（基线存档）

## 0. 结论（一句话）

**MONO_AZIM 单步三角已闭到「单调 或 回卷角点」析取级**：HOL ll:6457–6927
480 行 + Trigonometry2 系 6 件的正弦/标架路线整体被 LA35 import 面
`JBDNJJB` 方位-正弦桥（Planarity.lean:2702）+ `azimAddTriple_p35` 加法 +
`pmCrossGeAll_p35` 半空间实例替换，4 件零 sorry 落地（axioms 实测全
标准三）；**GATE-B 唯一残差**收缩为「相邻轨道点方位不落 (π, 0) 角点」
一条扇论排除（`hnowrap`，HOL KCHMAMG ll:3197 平面化领地、同族于栈上
named root `pmPlaneCrowding_p35` 的 C1/C4 角点）——COVEX 章仍差此一件
无条件化，W4 终装按 §4 定尺接线。

## 1. 路线裁决（Trigonometry2 系 6 件为何零移植）

交接定尺的两条路线里，HOL 原路（Trig2 `trig_th`/`NOT_EQ_IMP_EXISTS_BASIC`/
`R_POS_SIN_COS_IDENT`/`SIN_COS_IDEN_IFF_DIFFER_PERS`/
`SIN_COS_PERIODIC_IN_WHOLE`/`INSERT_INTER_EMPTY` + 480 行本体）与
Mathlib `oangle` 备选都被第三条更省的路覆盖：LA35 的 `azim` 定义
（`AzimSpec` + 复指数标架）已自带 import 面正弦桥 `JBDNJJB`
（`sin (azim 0 u v w) = t * ((u × v) ⬝ w)`，`t > 0`）——Trig2 六件全部
服务的正是这个恒等式组的 HOL 推导，在 LA35 上是死重；单步三角的实
质归到：加法（窗口内）→ 半空间夹零 → 正弦零点 → `(π, 0)` 渲染。
**净效果：480 行 HOL 本体 + 6 件前置 ≈ 500–700 行的定尺，实际落地
~150 行**。`INSERT_INTER_EMPTY` 属集论小件，单步路线未消费。

## 2. 本波落地件清单（4 件，全部零 sorry；axioms 实测见 §3）

| 件 | 类型 | 位置（stack31 行） | 内容 |
|---|---|---|---|
| `monoStepCore_p35` | theorem（公开，W4 面） | ≈13440 | **GATE-B 三角核心**：参考射线 `b`、轴 `(0, u)`、对角 `(x, y)` 楔界下，`azim 0 u b x ≤ azim 0 u b y ∨ (va, vb) = (π, 0)`——加法（`azimAddTriple_p35`）+ `JBDNJJB` 正弦桥 + `pmCrossGeAll_p35` 对角楔半空间 + 循环置换反号夹零 |
| `monoStepOrbit_p35` | theorem（公开，W4 面） | ≈13493 | **MONO_AZIM `hstep` 生成器（轨道标定形）**：凸局扇轨道数据（顶点/对角非共线、参考楔 `≤ π` 界、对角楔界）下逐相邻对给出同一析取；`i = 0` 平凡（轴点方位 = 0，`azimAxis_p35`） |
| `monoWindowNowrap_p35` | theorem（公开，W4 面） | ≈13521 | **窗口单调（无回卷假设下闭）**：`hnowrap` 排除回卷支后，`i < j < k ⇒ azim 0 v0 b (ρ i) ≤ azim 0 v0 b (ρ j)`（NEXT_PRO_IMP_ALLS_STRICT 骨架泛射线内联；不走 `MONO_AZIM_AS_BTA_I_p35` 装配——`b` 对 `ρ 1` 的高阶合一 term-mode 卡 whnf，已实测） |
| `monoStepRender0_p35` | theorem（公开，W4 面） | ≈13562 | **回卷支锐化（C1 角点形态）**：`azim 0 u b y = 0 ⇒ y = s•u + t•b ∧ 0 < t`（`affGt_pair_iff` 严格系数开锥渲染）；与对偶 `= π` 半支合取即 KCHMAMG 平面化输入形态 |

## 3. 全文件 exit 0 证明（调用账，如实）

| # | 运行 | 结果 |
|---|---|---|
| 1–4 | 探针 v1–v4（`le_or_lt`→`lt_or_ge`、`azim_self` 轴点形→`azimAxis_p35`、`lt_or_ge` 支序、`cross_anticomm` 重写方向 + `dotProduct_neg` 系数侧、`mul_neg_of_pos_of_neg`、MONO_AZIM 高阶合一 whnf 卡死→窗口归纳内联、`hstep/hsteps` 错名——力学小错共 7 处） | ✗ |
| 5 | **探针 v5（终版块）** | ✅ exit 0，4 件 axioms 全标准三 |
| 6 | **stack31 终态直译** | ✅ exit 0，0 error，5 sorry 不变（`probes_x/stack31_out.txt`） |
| 7 | axioms 探针 31（4 件） | ✅ exit 0（`probes_x/ax31_out.txt`） |

超账自报：全文件型运行 5 次（#5 探针即全文件前缀 + 块），
失败 4 次均为本波新件的力学小错（逐处已列）；终态直译一次通过。
无 lake 调用，未触 `lean/.lake/`，构建锁未碰。

## 4. W4 终装交接注记（GATE-B 收口的最后一件）

对角 dart 夹板（尾 = 切片端点 u 与 w）装配链，全部现成件：

1. `EE` 半支：`sandwichEEOfParam_p35`（免费）；
2. 非负半支：`azim_nonneg`（免费）；
3. `c ≤ π` 半支：原扇楔于 dart `(u, ρ 1)` 含 `w ∈ V`（`wedgeInFanGe_two_p35`
   路线 + `sandwichTwoOfConvex_p35` 同款力学）；
4. `∀ z` 上界半支：近链顶点 `z = ρ j (j ≤ n)` 的
   `azim 0 u ρ 1 (ρ j) ≤ azim 0 u ρ 1 w` = **`monoWindowNowrap_p35`**
   （u-窗口；w-尾对角 dart 用同一件于 w-轨道 `ρ_w m = ITER m (rhoNode1 FF) w`
   作镜像）+ 轨道终点判定 `w = ρ n`（W3b2 `faceCycleParam_p35` 界面自带）；
5. 轨道数据假设面（`monoStepOrbit_p35` 的 `hvx/hvx0/hbnds/hdart`）全部来自
   原扇 `ConvexLocalFan V E FF` 的逐 dart 楔条件 + 局扇非共线性——
   `lfVertKit_p35`/`dartEdgeMems_p35` 一族的展开件；
6. **唯一扇论欠账 `hnowrap`**：相邻轨道点方位不落 `(π, 0)`。其锐化形态
   （`monoStepRender0_p35` + `= π` 对偶渲染）：相邻两点同落 `(0, u, b)`
   平面且分居轴线两侧——HOL 以 KCHMAMG（ll:3197，凸局扇 + circular ⇒
   平面化 + `azim_cycle = rho_node1` 全套）+ `circular` + 轨道序列
   （ll:6790–6927，约 150 行）排除；LA35 面无 KCHMAMG（`grep` 实测
   import 面零件），**该件 = GATE-B 剩余定尺：KCHMAMG 最小核心移植或
   HAFL 应用面半圆度量排除，估 1 波独占**。

## 5. sorry 账

stack31 `^\s*sorry\s*$` 恰 5 处：3092、6014、7871、7886、7900——与 stack30
逐位相同；本波新增 0。

## 6. 闸命令实录

```bash
# 三检（kit-monotrig-ejrcfjd.diff 对 stack30）
git apply --check kit-monotrig-ejrcfjd.diff            # PASS
git apply kit-monotrig-ejrcfjd.diff && cmp → stack31   # IDENTICAL
git apply --reverse --check / --reverse + cmp → stack30  # PASS / IDENTICAL
# 探针闸
LEAN_PATH=$(cat /tmp/leanpath.txt) lean /tmp/LA35_stack31.lean   # exit 0, 0 error
#   5 × "declaration uses sorry"（§5 五位）
#   #print axioms 4 公开件 → [propext, choice, Quot.sound]
```

## 7. 纪律自报

- 主仓 tracked 零改动：`git status --porcelain` 仅 `?? lean/Kepler/A2QITNPEAGlue.lean`
  （既定唯一 untracked，未动未删）。
- 草案/终态实时入 `$S/ejrcfjd-monotrig-w1/`（基线 stack30 一并存档、探针
  全存 `probes_x/`）；/tmp 仅探针刮擦（kitgen/kitapply 临时目录用后即弃）。
  零 sorry 草案、无 `open Classical`（新件无 em 需求）、无 native_decide、
  新件全 public `_p35`（GATE-B 收口面件，规则允许）。
- 裸名劫持：azim/楔件全走 import 面原名（`JBDNJJB`/`azimAddTriple_p35`/
  `pmCrossGeAll_p35`/`pmTripleCyc_p35`/`azimAxis_p35` 均栈内前件）；
  `cross_anticomm`/`dotProduct_*` 为 Mathlib 裸名（无冲突）。
- 调用/墙钟：工具调用 ≈66 次（上限 110）；墙钟 ≈80 分钟
  （上限 2h）。
