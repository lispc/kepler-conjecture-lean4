# DELIVERY — 车道 `cuxvzozG-w1`（Section G obtuse-monotonicity 六件）

- 主仓 `~/repos/kepler-conjecture-lean4`。
- **基准 HEAD `4db35f92`**（2026-11-12 04:45，SF-108 落库）；
  `lean/Kepler/Text/LocalAuto21.lean` blob =
  `983019451c49ea0a19dee2247aff5e5123bb8aba`。交付 patch 的 base 即此 blob
  （开发中期还在 `3ebeecdd` / blob `09940b8e` 上验证过一次，两次基线/交付
  指标完全一致；`f300a334` 的 `MMs_minimize_tau_fun_p21` 真证与 `4db35f92`
  的 SF-108 陈述括号修复均保留在 patch 的 base 中，patch 不回退它们）。
- 工作副本 `/tmp/cuxvzozG-w1/`；交付
  `~/c17_backup/lane_snapshots/cuxvzozG-w1/{patch.diff,DELIVERY.md,Evidence.md,logs/,olean/,Probe.lean}`。
- **判词：DONE（5 件真证 + 1 件派生转净，0 BLOCKED，0 上游欠债）。**

---

## 0. 一段话结论（机器证据）

Section G 五条 `sorry` 全部换成真证（`dih_x5_mono_p21` / `dih_obtuse_mono_p21` /
`dih_obtuse_mono_b_p21` / `dihV_obtuse_mono_a_p21` / `dihV_obtuse_mono_b_p21`），
第六条 `dihV_obtuse_mono_p21` 原本就是 a+b 的派生件（body 未动），a/b 转净后
**传递债消失**。同一 hardlink-shadow 岛编环境下的基线/交付对照（HEAD `4db35f92` 源）：
**8 → 3 条 `declaration uses sorry`（恰 −5）**、0 error、RC=0，警告类型仍只有
`declaration uses sorry`（3 条 = 2 条既有 early sorry + `general_482_deformation_p21`）。
16/16 条 `#print axioms` 探针（六件 + Section G 已绿件 + Section F/H 回归）全部
`[propext, Classical.choice, Quot.sound]`；`dihV_obtuse_mono_p21` 由
`[propext, sorryAx, choice, Quot.sound]` 转为标准三。
`patch.diff` = **+659 / −22**（`git apply --check` PASS，md5 `badb0109…`）；
删除面 = 5 条 `sorry` + 17 行过时 `DISCHARGES` 注释，**零声明删除、陈述/签名/
docstring 零改动**、零新增 `axiom`/`sorry`/`admit`/`native_decide`。

---

## 1. 六件逐条

| # | Lean 声明（LocalAuto21.lean，交付后行号 @HEAD `4db35f92`） | HOL | 处理 | 探针 |
|---|---|---|---|---|
| 1 | `dih_x5_mono_p21` :3700 | `CUXVZOZ.hl:3116` | 真证（槽 5 导数 + MVT） | 标准三 |
| 2 | `dih_obtuse_mono_p21` :3739 | `CUXVZOZ.hl:3182` | 真证（槽 4 MVT + `dih_x5_mono` 对称槽） | 标准三 |
| 3 | `dih_obtuse_mono_b_p21` :3772 | `CUXVZOZ.hl:3228` | 真证（槽 4 MVT + δ 连续性 nbd） | 标准三 |
| 4 | `dihV_obtuse_mono_a_p21` :3799 | `CUXVZOZ.hl:3269` | 真证（DIHV 桥 + `dih_gt_pi2` + `dih_obtuse_mono` + `ups_x` 连续 + `epsilon_triple`） | 标准三 |
| 5 | `dihV_obtuse_mono_b_p21` :3936 | `CUXVZOZ.hl:3378` | 真证（DIHV 桥 + `dih_obtuse_mono_b` + `square_add_neg_lemma` + `epsilon_pair`） | 标准三 |
| 6 | `dihV_obtuse_mono_p21` :4016 | `CUXVZOZ.hl:3476` | **body 未动**（原 a+b 派生）；#4/#5 绿后传递转净 | 标准三 |

上游依赖**全部已在 import 闭包内且为真证**，无 BLOCKED：
`DIHV_EQ_DIH_Y_4PT`（LocalAuto38，public，既有 import）、
`not_col_eq_upsX_pos_p21`（LocalAuto21Kit，HEAD `a908b449` 落库）、
`POS_EQ_NOT_COPLANANR`/`delta_delta_x`/`coplanar_eq_coplanar_alt`（PackingAuto18）、
`continuous_nbd_pos_p21`/`epsilon_pair_p21`/`epsilon_triple_p21`（本文件 Section B）、
`dih_x5_mono_p21`/`dih_obtuse_mono_*`（本组）、`square_add_neg_lemma_p21`（本文件）。

---

## 2. 方法（HOL 孪生的本侧重建）

HOL 原证消费的两个 kit 在本侧不可直接 import（`Ocbicby.derived_form_dih_x_wrt_x5`、
`Tame_inequalities.DIH_X_MONO_LT_4`；Gamma4Deriv2 / PackingAuto25 均不在
LocalAuto21 的 import 纪律内）。按"能改 kernel decide 的必须改、不许换
`native_decide` 顶上"的约束，**零新增 import**，在 Section G 内自带一个
`section GKit … end GKit`（全 `private`，403 行）：

1. `atn2` 右半平面三支消解 + `g_hasDerivAt_atn2`（HOL `ATN2_BREAKDOWN`）；
2. `deltaX`/`deltaX4` 槽 4/5 的 `HasDerivAt` 原子 + 有理化恒等式
   `Δ₄²+4x₁Δ = upsX x1 x3 x5·upsX x1 x2 x6` 与槽 5 判别式恒等式；
3. `∂dihXf/∂x4 = 2x₁/√(4x₁Δ)`、`∂dihXf/∂x5 = −2x₁Δ₆/(√(4x₁Δ)·upsX x1 x3 x5)`
   （后者即 HOL `Ocbicby.derived_form_dih_x_wrt_x5`，Δ₆ 用本文件的 `deltaX6_p21`）；
4. Mathlib MVT（`exists_hasDerivAt_eq_slope`）包成
   `g_mono_of_deriv_nonneg` + 槽 4/5 单调性；
5. `dihXf` 的 `(x2 x3)(x5 x6)` 对称（HOL `dih_x_sym`）、`dih_gt_pi2`
   （merge_ineq.hl:2761）与槽换位恒等式
   `deltaX4 b a c e d f = deltaX5 a b c d e f`（`dihV_obtuse_mono_a` 的
   `delta_x4 → delta_x5` 步骤）。

`dihV` 侧的桥**不新增 import**：用既有 `DIHV_EQ_DIH_Y_4PT`（LocalAuto38）
把 `dihV` 化为 `dihXf`，其 `¬Collinear` 前提由 `¬Coplanar`（经本文件
`w2b_collinear_coplanar`）或 `upsX` 正性（经 `not_col_eq_upsX_pos_p21`，
移动点 `v2'` 的情形）供给；HOL 的 `DIHV_DIH_X` ups 前提与距离约束等价。

两处 HOL 的 ε 细节照搬：`_a` 的 `ups_x x03 x02 ((d+t)²)` 连续窗（供移动桥）、
`(2dt+t²)` 的 `|·| < e'` 窗 + `square_add_neg_lemma` 的非正性；
`_b` 中 HOL 的两段 vestigial 连续性（ups/delta of `(v0,v3,v2')`）不再需要，
移动桥的 ups 前提由距离等式从固定 `hu1` 直接搬移（与 HOL 末尾
`ASM_REWRITE_TAC` 的实际用法一致），故本侧未加这两段冗余证明。

---

## 3. 验收（自己先做，全部机器证据见 Evidence.md）

岛编协议（新 olean 纪律）：`cp -al` 全量 `.lake` 到 `/tmp/cuxvzozG-w1/stage/lean/.lake`
（hardlink shadow，74G 数据零复制），删除 shadow 内目标模块的旧
`.olean/.ilean/.trace` 后用 `lake env lean -o` 把交付源重新编译进 shadow，
再以 `cwd=stage/lean` 跑探针（`LEAN_PATH` 由 lake 指向 shadow）。

| 指标 | 基线（HEAD `4db35f92` 源，同 shadow 同命令） | 交付 | 差 |
|---|---|---|---|
| RC / error | 0 / 0 | 0 / 0 | — |
| `declaration uses sorry` | **8** | **3** | **−5（恰为闭件数）** |
| warning 总数/类型 | 8（全 sorry） | 3（全 sorry） | 无新增类型 |

剩余 3 条 sorry 声明均为本组之外、且不在本车道工单：`deform_planar_p21`
（:1583）、`deform_planar_second_version_p21`（:1628）、
`general_482_deformation_p21`（:4218）。

探针（`logs/probe2.log` 原文，16/16）：

```
dih_x5_mono_p21 / dih_obtuse_mono_p21 / dih_obtuse_mono_b_p21 /
dihV_obtuse_mono_a_p21 / dihV_obtuse_mono_b_p21 / dihV_obtuse_mono_p21
  → [propext, Classical.choice, Quot.sound]
delta_x5_delta_x6_p21 / square_add_neg_lemma_p21 / real_continuous_abs_p21
MMs_minimize_tau_fun_p21 / tau3_taum_nonplanar_p21 / tau3_azim_p21
WNWSHJT_ALT_p21 / a_assumption_reduction_p21 / b_assumption_reduction_p21 /
azim_assumption_reduction_p21
  → [propext, Classical.choice, Quot.sound]
```

删除面（`patch.diff` 的 `-` 面全部 22 行）：

```
5 × "  sorry"                       （五件的占位体）
17 × 过时 DISCHARGES/NEEDS 注释行   （五件的 placeholder 说明）
```

零声明删除（无 `^-.*theorem|def|lemma`），陈述/签名/docstring 逐字未动；
五处注释改为 `PROVED: …` 记录证明路线。

---

## 4. 约束遵守与交接

- 未新增 `axiom`/`sorry`/`admit`/`native_decide`；未删本组之外的 sorry；
  未动 Section F（`4db35f92` 的 SF-108 陈述修复在 patch 的 base 中，本 patch
  未触碰）、`MMs_minimize_tau_fun_p21`、`WNWSHJT_ALT_p21`、`deform_*`
  与 Section G 之外的件。
- 主仓 tracked 文件零改动（所有开发在 `/tmp/cuxvzozG-w1/` 副本）；
  未跑 `lake build` / `auto_gate.sh` / 地图仪器；只用独立
  `nice -n 19 lake env lean <单文件>`，全程单进程（并发 1 ≤ 3）。
- **交接**：`git apply --check` PASS（HEAD `4db35f92`，blob `98301945`）。
  建议编排者装池 olean（`olean/Kepler/Text/LocalAuto21.olean`，
  md5 `01721f58ac9272567fbb26b31f804d46`）后跑
  `scripts/auto_gate.sh Kepler/Text/LocalAuto21.lean <THM>`。
