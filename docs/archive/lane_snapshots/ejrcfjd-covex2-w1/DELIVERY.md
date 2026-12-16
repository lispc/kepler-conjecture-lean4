# DELIVERY — lane `ejrcfjd-covex2-w1`（EJRCFJD COVEX 条件件双门收口）

日期：2026-10-30　基线：`/tmp/LA35_stack29.lean`（13,119 行 / 5 sorry，前波终态，blob
hash `95c5d6d` 与 ejrcfjd-covex-w1 kit 的 post-image 逐位一致——基线接续零缝）
终态：`/tmp/LA35_stack30.lean`（**13,415 行 / 5 sorry**，sorry 位 3092/6014/7871/7886/7900
与基线**逐字相同**；全文件直译 exit 0、零 error）
交付：`kit-covex2-ejrcfjd.diff`（双前缀 `a/lean/Kepler/Text/LocalAuto35.lean
b/…`，对 stack29 apply-check PASS + roundtrip cmp IDENTICAL + reverse-check
PASS）+ 本文件 + `probes_x/`（探针与输出存档）+ `LA35_stack29.lean`（基线存档）

## 0. 结论（一句话）

**GATE-A 已闭**：`localFan_p3` → LA1 `LocalFan` 桥（AzimBridge
`LocalFan.of_localFan_p3` :740 的 kit 内私有重铸——AzimBridge 拖 LocalAuto2
不可 import——加孤立自对 dart 缺失件与切片面推论）落地 4 件，`COVEX_OF_HAFL_p35`
把条件件从双假设降到**单假设**（`covexSandwich_p35`）；**GATE-B 的内部 dart
半支也已闭**（`sandwichTwoOfConvex_p35`：EE 两元坍缩下原扇凸性直接给出夹板），
残余**纯是两条对角 dart 的 MONO_AZIM 单步三角**（HOL ll:6457-6927 +
Trigonometry2 系 6 件，均不在 LA35 import 面，本波不可达）——COVEX 章仍未
无条件化，交精确残差定尺（§4）。

## 1. 双门状态

| 门 | 状态 | 件 |
|---|---|---|
| **GATE-A**（`localFan_p3` → `Kepler.Text.LocalFan`） | ✅ **闭** | `iterateCongr_p35`（private）+ `dartsOfHypEqDart1_p35`（公开）+ `localFanLA1ofP3_p35`（private，桥本体）+ `localFanLA1ofP3Slice_p35`（公开，切片面推论）+ `COVEX_OF_HAFL_p35`（公开，半通合装） |
| **GATE-B**（MONO_AZIM 三角） | ◐ **半闭** | 内部 dart 半支：`sandwichTwoOfConvex_p35`（公开）；对角 dart 半支（u/w 两尾）= **残差**，见 §4 |

## 2. 本波落地件清单（6 件，全部零 sorry；axioms 实测见 §3）

| 件 | 类型 | 位置（stack30 行） | 内容 |
|---|---|---|---|
| `iterateCongr_p35` | private theorem | ≈12939 | 点式相等 ⇒ iterate 相等（fanbase-s3 `iterateCongrFb` 重铸） |
| `dartsOfHypEqDart1_p35` | theorem（公开） | ≈12952 | 无孤立顶点（∀v∈V 有边）⇒ `dartsOfHyp_p3 E V = Fan.dart1OfFan V E`（self_pairs 支死） |
| `localFanLA1ofP3_p35` | private theorem | ≈12978 | **GATE-A 桥本体**：LA3 `localFan_p3` + hno ⇒ LA1 `LocalFan`；`hypermapOfFan` 三映射 `@`-显式点式桥 + 轨道 transfer + `dih2k_p3`→`Dih2k` 逐合取支（AzimBridge :740 重铸） |
| `localFanLA1ofP3Slice_p35` | theorem（公开） | ≈13218 | 切片面推论：`localFan_p3 (vPrime) (ePrime) fv` + 真 dart（`∀p∈fv, p.1 ≠ p.2`，即 `faceCycleParam_p35` 合取支 1）⇒ `LocalFan (vPrime) (ePrime) fv` |
| `COVEX_OF_HAFL_p35` | theorem（公开） | ≈13296 | **COVEX 半通**：HAFL 落地形 + 真 dart + 夹板 ⇒ `ConvexLocalFan`（条件件假设 2→1） |
| `sandwichTwoOfConvex_p35` | theorem（公开） | ≈13320 | **GATE-B 内部 dart 半支**：原扇 `ConvexLocalFan V E FF` + dart ∈ FF + `EE_p3 p.1 E = {p.2, c}` ⇒ 对该 dart 的完整夹板（`azim c ≤ π` 经 `azimInFan_two_p35`；`∀z∈V` 扇含经 `wedgeInFanGe_two_p35` + `azim_nonneg`） |

axioms 证据：`probes_x/ax30_out.txt`（4 公开件全 `[propext, choice, Quot.sound]`
= 标准三期望，`choice` 即 `Classical.choice`；无 sorryAx）。全文件探针
`probe_ax30.lean`（stack30 + 4 条 `#print axioms`）exit 0。

## 3. 全文件 exit 0 证明（调用账，如实）

| # | 运行 | 结果 |
|---|---|---|
| 1–4 | GATE-A 探针 v1–v4（缺 `open Kepler.Geom` 的 V3 解析；EE rewrite 形；anonymous-constructor；rintro 字段序——4 处力学小错） | ✗ |
| 5 | GATE-A 探针 v5（probe_gateA_v1.lean 终版） | ✅ exit 0 + 2 件 axioms |
| 6 | **stack30 v1**（GATE-A 块 + `COVEX_OF_HAFL_p35`） | ✅ exit 0，0 error，5 sorry 不变 |
| 7 | axioms 探针 30a（3 件） | ✅ exit 0，标准三 |
| 8 | stack30 v2（+`sandwichTwoOfConvex_p35` v1） | ✗（3 错：Ne 方向 ×2、hconj 解构） |
| 9 | stack30 v3（修 8） | ✗（1 错：wedgeGe 集合成员未展开） |
| 10 | **stack30 v4（终态 13,415 行）** | ✅ **exit 0，0 error，5 sorry 不变**（`probes_x/stack30_out.txt`） |
| 11 | axioms 探针 30b（4 件） | ✅ exit 0（`probes_x/ax30_out.txt`） |

超账自报：全文件型运行 4 次（#6/#8/#9/#10），2 次失败均为本波第 6 件
（GATE-B 内部半支）的力学小错；GATE-A 块在 stack30 v1 一次通过。全文件直译
（交付件终态）一次通过（#10）。无 lake 调用，未触 `lean/.lake/`，构建锁未碰。

## 4. GATE-B 残差定尺（精确交接，下一波唯一欠账）

**残余陈述**：`covexSandwichOfCore_p35` 的 `hcore` 在**两条对角 dart**（尾 =
切片端点 u 与 w）上的实例。EE 半支已免费（`sandwichEEOfParam_p35`），非负
半支免费（`azim_nonneg`），内部 dart 全部由 `sandwichTwoOfConvex_p35` 从原扇
凸性免费化。唯一欠的：对角 dart 处每个切片顶点 z 的

```
azim 0 u (rhoNode1 FF u) z ≤ azim 0 u (rhoNode1 FF u) w        （尾 u；尾 w 对称）
```

即 HOL 的 `MONO_AZIM_AS_BTA_I`（local_lemmas.hl:6448 陈述，本体
ll:6457–6927，480 行）：在 v0 := w（`ρ i = ITER i (rho_node1 FF) w`）与
v0 := v 两次应用（COVEX :4261/:4505），单步

```
azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ (i+1))
```

的三角学。窗口单调部分本栈已闭（`MONO_AZIM_AS_BTA_I_p35` +
`NEXT_PRO_IMP_ALLS_STRICT_p35`）。

**缺失依赖面**（均不在 LA35 import 面，需先移植）：Trigonometry2 系
`trig_th`、`NOT_EQ_IMP_EXISTS_BASIC`（正交基存在）、`R_POS_SIN_COS_IDENT`、
`SIN_COS_IDEN_IFF_DIFFER_PERS`、`SIN_COS_PERIODIC_IN_WHOLE`、
`INSERT_INTER_EMPTY`（HOL 原文于 local_lemmas.hl 体内 grep 实测恰此 6 件）。
**估**：Trig2 系 + 单步本体 ≈ 500–700 行，单波可达（建议独占一波，勿与装配
混车）。备选路线：以 Mathlib `EuclideanGeometry.oangle` 半平面单调性重走
单步（绕开 Trig2，风险自担）。

**W4 终装接线（更新版）**：
1. `HAFL_HALF_CIRCLE_SLICED_p35`（:12870，已闭）输出 `localFan_p3` 落地形；
2. ~~GATE-A~~ ✅ 已闭：`localFanLA1ofP3Slice_p35`（真 dart 前提 =
   `faceCycleParam_p35` 合取支 1，W3b2 界面自带）⇒ LA1 `LocalFan`；
3. GATE-B 内部 dart：`sandwichTwoOfConvex_p35`（原扇凸性 + 内部尾 EE 两元形
   = `faceCycleParam_p35` 合取支 3 / `param_nnForm_p35`）；对角 dart：§4 残差；
4. 装配：`COVEX_OF_HAFL_p35 hp3 hnd hsand` 即冻结形（`COVEX_OF_LOFA_HALF_CIRCLE2_p35`
   给 v/w 双面束）；GATE-B 全闭后 `hsand` 经 `covexSandwichOfCore_p35` +
   `sandwichEEOfParam_p35` 从 W3b2 参数化界面合成。

## 5. sorry 账

stack30 `^\s*sorry\s*$` 恰 5 处：3092、6014、7871、7886、7900——与 stack29
逐位相同；本波新增 0（`pmPlaneCrowding_p35`/`EJRCFJD_p35`/
`SUM_AZIM_EQ_ANGLE_EQ4_p35`/`CARD_FF_EQ_CARD_SLICE_FF_p35`/
`CARD_SLICE_FF_LE_3_p35`，EJRCFJD 本体 W4 终装才闭，编排者既定）。

## 6. 闸命令实录（全绿，2026-10-30）

```bash
# 三检（kit-covex2-ejrcfjd.diff 对 stack29）
git apply --check kit-covex2-ejrcfjd.diff            # PASS
git apply kit-covex2-ejrcfjd.diff && cmp → stack30   # IDENTICAL
git apply --reverse --check / --reverse + cmp → stack29  # PASS / IDENTICAL
# 探针闸
LEAN_PATH=$(cat /tmp/leanpath.txt) lean /tmp/LA35_stack30.lean   # exit 0, 0 error
#   5 × "declaration uses sorry"（§5 五位）
#   #print axioms 4 公开件 → [propext, choice, Quot.sound]
```

## 7. 纪律自报

- 主仓 tracked 零改动：`git status --porcelain` 仅 `?? lean/Kepler/A2QITNPEAGlue.lean`
  （既定唯一 untracked，未动未删）。
- 草案/终态实时入 `$S/ejrcfjd-covex2-w1/`（基线 stack29 一并存档）；/tmp 仅
  探针刮擦（kitgen/kitapply 临时目录用后即弃）。零 sorry 草案、无
  `open Classical`（探针 `open Classical` 仅作用域开放，证明内 `Classical.em`
  显式于前波件；本波新件无 em 需求）、无 native_decide、新件 private
  `_p35`（面向 W4 的 4 件 public）。
- 裸名劫持：桥件全用 `Kepler.Text.Fan.*`/`@Hypermap.*`/`@`-显式形；
  `AZIM_CYCLE_EQ_SIGMA_FAN`/`IVS_AZIM_EQ_INVERSE_SIGMA_FAN`/
  `LOCAL_FAN_IMP_FF_SUBSET_DARTS` 为 LocalAuto3 裸名（import 面唯一，无冲突）。
- 调用/墙钟：工具调用 ≈58 次（上限 110）；墙钟 ≈105 分钟（上限 2h）。
- GATE-B 本体三角（HOL ll:6457–6927）本波未闭：6 件 Trigonometry2 依赖 +
  480 行三角不在 import 面，2h 预算内不可达——按定尺交工具箱 + 残差（§4），
  未烧预算硬闯。
