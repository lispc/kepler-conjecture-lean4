# DELIVERY — ztgijcf4-w1（10 条剩余 ZTGIJCF4）

## 0. 一句话

**10 条里闭了 0 条**；但把工单的**路线前提机器证伪**了：这 10 条**不能**用
`NliBanks4/5` 的 "H 角点正 → rad2 > 2" 模板，唯一活路是 `gamma4fgcy` 主支，
而主支证明显需树内不存在的 y 空间 γ4 极小化套件。交付两件可直接落库的机器验证
资产（28 条定理，全标准三）：路线判决 + 主支归约（含 4 条条件归约）。

## 1. 为什么不是"没做完"，是"做不到"

工单 Phase 1 说：`bank_ZTGIJCF4lo/hi` 展开 → `xi = yi²` 盒界 → `H_mono_*/HW_*`
单调链 → `rhoX − 8·deltaX` 角点正 → `deltaX` 下界 → `2 < rhoX/(deltaX*4)`。

第 4 步（角点正）对这 10 条**数值为负**（精确有理算术，`Fraction`，非浮点）：

| 实例 | 下角点 `H = rhoX − 8·deltaX` | 已证 6 条对照 |
|---|---|---|
| `1_1_0_0` / `1_0_0_1` | −69.49220746 | `1_1_1_1` = +226.05624687 |
| `0_1_1_0` / `0_1_0_1` | −69.49220746 | `1_1_1_0` = +69.18928237 |
| `1_0_0_0` / `0_0_1_0` / `0_0_0_1` | −119.53782186 | `1_1_0_1` = +16.92435627 |
| `0_1_0_0` | −137.72329653 | `1_0_1_1` = +69.18928237 |
| `0_0_1_1` | −51.30673279 | `1_0_1_0` = +19.14366797 |
| `0_0_0_0` | −187.76891093 | `0_1_1_1` = +69.18928237 |

该角点是箱内点（`x1 = 6.0650528 = 4hminus²下界`、subcritical 槽 `x = 4`、
critical 槽 `x = 6.0650528`），且 `H` 在箱上逐变量单调不减（`H_mono_*`/`HW_*`），
所以 `H(角点)` 是箱上最小值 ⇒ **`rad2 > 2` 在整个箱上假**。

若仍要按模板走，会走进"角点值算出来是负的、无法 linarith"的死循环——这就是这十条
一直挂着的原因。`nli-triage-w1/NLI_MAP.md` §1 的独立数值扫描给出同一结论
（这些箱上 `min rad2 = 1.67–1.94 < 2`），并已把 6 条已证实例识别为"恰好覆盖"。

## 2. 交付物（可直接落库，陈述零改动、Assembly 零改动）

`patch.diff` = **纯新增两个文件**（`git apply --check` 已过，双侧路径 `a/lean/… b/lean/…`）：

1. `lean/Kepler/NliBanksZTGIJCF4Route.lean`（436 行，21 个 `#print axioms` 全标准三）
   - `ztgBox i3 i4 i5 i6 y…`：16 个实例共用的 y 空间箱；
   - `ztgW` / `ztgM` / `ztgMain`：模板的 `w`、`m`、主支
     `γ4/w + m·β_lb − (a5 + b5·dihY)`（`> 0` 形式）；
   - **`ztg_of_main`**：`∀ y ∈ ztgBox, 0 < ztgMain` ⇒ `bank_ZTGIJCF4tmpl i3 i4 i5 i6`
     —— 主支归约，形状同 `Gamma4WideBanks` 的 `nliRest*_of_main`；
   - **10 × `ztg_<bits>_rad2_refuted`**：`¬ ∀ y ∈ 箱, 2 < yOfX rad2X y`，见证点
     `(2.47, 2, 2.47/2…)`（`2.47 = 247/100` 是有理数，`norm_num` 精确判 `rad2 < 2`）；
   - **10 × `ztg_<bits>_main_forced`**：`bank_ZTGIJCF4_<bits> → 0 < ztgMain <见证点>`
     —— 在该点主支不是可选项。
2. `lean/Kepler/NliBanksZTGIJCF4Bounds.lean`（131 行，7 个 `#print axioms` 全标准三）
   - `bankGenMid_eq` / `ztgW_pos`（`0 < w` 的机械事实）；
   - **`ztg_of_global_bounds`**：`γ4 ≥ G` ∧ `dihY ≥ D` ∧
     `a5 + b5·D < G/w + m·β_lb` ⇒ bank（把 6 维超越不等式拆成两条标量界）；
   - **4 条条件归约** `ztg_{1_1_0_0,0_1_1_0,0_1_0_1,0_0_1_1}_of_bounds`
     （候选常数 `G/D = 0.06/1.1` 与 `0.08/0.88`，**探索性、未验证**——它们是
     待证的显式前提，不是已闭结论）。

新增文件不在 `Kepler.lean` 根 import 面内，**不影响根面 589 / 585 信任基座**。

## 3. 验收证据（本车道实跑）

```
$ nice -n 19 lean -o …/lp/Kepler/NliBanksZTGIJCF4Route.olean lean/Kepler/NliBanksZTGIJCF4Route.lean
RC=0, 0 error, 0 warning, 21 条 #print axioms 全 = [propext, Classical.choice, Quot.sound]
$ nice -n 19 lean lean/Kepler/NliBanksZTGIJCF4Bounds.lean
RC=0, 0 error, 0 warning, 7 条 #print axioms 全 = [propext, Classical.choice, Quot.sound]
```

全量日志：`logs/route.log` / `logs/bounds.log`（含每一条 axioms 原文）。
`Evidence.md` 收录 `#print axioms` 的输出与可复现的精确数值脚本。

## 4. 未闭的 10 条：精确 blocker

**共同 blocker（6 条必须联合分析）**：需要 `M = γ4/w + mβ − (a5 + b5·dihY) > 0` 于
`ztgBox`，其中 `γ4 = volY − vol4f` 含 `sqrt`/`arctan`/`lmfun`。

树内现状（本车道核实，非猜测）：

- x 空间环代数角点路线（`NliBanks15/16` 的 T1 形状）**不适用**：`gamma4fgcy` 不是有理函数
  （`Kepler/NliBanks17.lean:8-15` 已记档同一结论）；
- 唯一的 x↔y 桥 `PackingAuto21.p21k_gamma4fgcy_div_sqrtdelta` 是 **private**，且吃
  **未证** 的 `p21k_euler_anchor`（同上）；且其箱型是 narrow-type
  （槽 1/4 ≥ 2h0、其余 ≤ 2h0），与我们 critical 槽上探到 `√8` 的形状不符；
- `Gamma4Feed` 的 `g4d_mono_y*` 只在 `[2, 2.001]^6` 的窄盒成立，**不覆盖**本箱
  （`2hminus ≈ 2.4635`、`2hplus = 2.6508`、`√8`）；
- `Gamma4Concave` 有 `volY` 的二阶导公式（一般 `deltaY > 0` 可用），但 `ztgMain` 的
  二阶导还要 `vol4f`（4 个 `solY` + 6 个 `lmfun·dihY`）的部分，树内没有符号结论。

**逐条剩余量**（数值，见表 `TABLE.md`）：

| 实例 | 需证主支余量 | 最短路线 |
|---|---|---|
| `1_1_0_0` / `0_1_1_0` / `0_1_0_1` | +0.03698 | 解耦：`γ4 ≥ 0.06` + `dihY ≥ 1.1`（已给条件归约） |
| `0_0_1_1` | +0.02434 | 解耦：`γ4 ≥ 0.08` + `dihY ≥ 0.88` |
| `1_0_0_1` | +0.00754 | 联合（解耦界 −0.00715） |
| `1_0_0_0` / `0_0_1_0` / `0_0_0_1` | +0.00359 | 联合（解耦界 −0.00655） |
| `0_1_0_0` | +0.02677 | 联合（解耦界 −0.00272） |
| `0_0_0_0` | +0.00078 | 联合；最紧，角点求值需 ~1e-4 夹逼 |

**建议的下一条车道工单（按性价比排序）**

1. **γ4 下界套件（y 空间，最小核心）**：目标不是 10 条全上，而是先做
   `ztgBox` 上的 `dihY` 下界**加强版**（`dihY ≥ 1.1`）——注意方向：`dihY ≥ D` 对更大的
   `D` **更弱**，所以这条比 GCKBQEA 的 `0.606` 容易；机制是把
   `dihXf = π/2 + atn2(√(4x1Δ), −Δ4)` 的 `Δ4/√(4x1Δ) ≤ tan(π/2−D)` 化为
   `Δ4² ≤ c²·4x1Δ`（`c = tan(π/2−D) = 0.5077`），照 `NliBanks6/7/8` 的
   "`P_concave_*` 凹性 + 32 条 vertex line" 复刻（`c² = 0.2578` 比现成 `0.48108` 更宽，
   每条 vertex line 更容易）。
2. **γ4 下界**（4 条解耦实例的真正阻塞）：`γ4 ≥ 0.06` 于 `ztgBox`。可行起点是
   `Gamma4VolY` 的一阶导 + `Gamma4Concave` 的二阶导（需补 `vol4f` 部分），
   再做分段（`lmfun` 折点 `2.52`）凹性 + 有限候选（§TABLE 4.1，96–216 点）。
3. **角点求值器**：对 96–216 个候选点做 `18 个 arctan + 1 个 sqrt` 的区间夹逼
   （可复用 `nb10_arctan_le_self/ge_sub`、`g4d_pi_bounds`、`g4d_sol0_bounds`、
   `g4d_mm1_bounds`、`g4d_mm2_bounds`）。`0_0_0_0` 需要 ~1e-4 精度。
4. 不建议：TM/证书路线（certtm 回 hold；`ZTGIJCF4×10` 的 case JSON 本就不在库，
   `pq 续1161` 记档证书路线 NO-GO）。

## 5. 合规声明

- 零 `sorry` / 零 `axiom` / 零 `admit` / 零 `native_decide`（新增定理的 axioms 已逐条
  打印，全标准三）；
- 陈述**零改动**：未触碰 `PackingAuto21` 的 `bank_ZTGIJCF4*` 定义、未触碰
  `Assembly.lean`（patch 只有两个新增文件）；
- 未 commit / 未 push / 未跑 `lake build` / `auto_gate` / 地图仪器 / root 探针；
- 全局单 lean 锁全程持有（`/tmp/lean_global_lock`，起编前 `pgrep -x lean`=0，
  每批 1 个 lean，`nice -n 19`）；未碰 certtm / D 证书层 / 585 基座。
