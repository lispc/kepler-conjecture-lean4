# DELIVERY — lane `la22mono-w1`

- 日期: 2026-11-12
- 车道: `la22mono-w1`（工作区 `/tmp/la22mono-w1/`；目标文件主仓零改动；主仓另有外部车道 dirty 的 LA21/LA38，未触碰）
- 任务: `lean/Kepler/Text/LocalAuto22.lean` 两件真证替换
  - `LEMMA_1834976363_p22`（HEAD `:2261`，HOL `OCBICBY.hl:1804-1834`）
  - `LEMMA_4828966562_p22`（HEAD `:2298`，HOL `OCBICBY.hl:2002-2046`）
- 交付: `patch.diff`（相对交付时 HEAD `f300a334`；目标文件在 `3429af94..HEAD` 零 diff，
  故对开工基线 `3429af94` 同样成立）+ 本文件 + `Evidence.md` + `logs/`

## 0. 结论

两件均 **PROVED**：`sorry` 换成真证，`#print axioms` 均为
`[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。

| 验收点 | 结果 |
|---|---|
| 整文件岛编 | **RC=0，0 error**（`logs/patched.log`） |
| `declaration uses sorry` | **76 → 74**（恰 −2 = 闭 2 件；`logs/baseline.log` vs `logs/patched.log`） |
| 其它警告类型 | **无新增**（基线 9 类 = patched 9 类，逐类对表见 `Evidence.md` §3） |
| 探针 `LEMMA_1834976363_p22` | `[propext, Classical.choice, Quot.sound]` |
| 探针 `LEMMA_4828966562_p22` | `[propext, Classical.choice, Quot.sound]` |
| 已绿件不回归 | 同组探针在 baseline / patched 两个 olean 上逐条相同（`logs/probe_axioms_baseline.log` / `logs/probe_axioms.log`） |
| 删除面 | **恰 2 行 `-  sorry`**；零声明删除、零注释删除、零其它 `-` 行 |
| 两件 docstring/签名/陈述 | **逐字未动**（机器对表 `logs/statement_check.log`；只按任务许可补了 `-- PROVED …` 注释） |
| `git apply --check patch.diff` | **PASS**（当前 HEAD `f300a334`）；目标文件 `git status --porcelain lean/Kepler/Text/LocalAuto22.lean` = 0 行；交付时主仓 `git status --porcelain` **空** |
| patch 复现 | `patch -p1` 打到 `git show HEAD:` 副本后与车道文件 **byte-identical**（`cmp`） |

## 1. 关键路线决定（为什么不是直接调 NUM1_GENERIC / 两个 taum test）

HOL 原证两条链：

- `LEMMA_1834976363` = `MATCH_MP_TAC SECOND_DERIVATIVE_TEST_TAUM` + registry `1834976363`
  + `rho_bounds` + `xrr_bounds`；
- `LEMMA_4828966562` = `MATCH_MP_TAC NUM1_GENERIC` + registry `4828966562`
  + `TRI_UPS_X_STRICT_POS` + `xrr_simple_lower/upper_bound`。

本文件里这些 Lean 孪生**全部仍是 `sorry`**（`SECOND_DERIVATIVE_TEST_TAUM_p22`
LA22:795、`FIRST_DERIVATIVE_TEST_TAUM_p22`:822、`NUM1_GENERIC_p22`:2277、
`xrr_simple_lower/upper_bound_p22`:1283/:1289、`xrr_decreasing_p22`:1277、
以及整条 `derived_form_*` 分析带），且任务书明令**不许碰**。直接消费会把
`sorryAx` 带进目标（验收点直接失败）。

因此本车道按 HOL 的**数学内容**自底向上重建了所需的一小块 kit（23 条私有
helper，全部标准三），**零 `sorryAx` 消费**。任务书`NUM1_GENERIC`/`xrr_simple_*`/
两个 taum test 的 `sorry` 一行未动。

## 2. 证明结构（HOL → Lean 对照）

| # | Hol / 数学件 | Lean 私有 helper | 依赖 |
|---|---|---|---|
| 1 | `const1 = sol0/π`（regular tetra dihedral） | `la22_dihY222222` + `la22_const1_eq` | `dihY/dihXf/deltaX4` 展开 + `arctan/arcsin` |
| 2 | HOL `taum_dih_y` / `taum_123` | `la22_taum_eq` | `taum/solY/lnazim/ly/rho` 字段化 |
| 3 | HOL `dih_x_dim_reduction` + `xrr_sym` | `la22_dihY_xrr` | 已证 `delta_x_xrr_p22` / `delta_x4_dim_reduction_p22` + `atn2` 正齐次 |
| 4 | HOL `taum_compose_xrr` | `la22_taum_compose` | 3 + 两次 `deltaY` 旋转对称（`ring`） |
| 5 | HOL `derived_form_sum_dih444` | `la22_G_hasDerivAt` | **`Gamma4Deriv2`** 的 `dihXf_hasDerivAt_x4/x5/x6` + 多项式恒等式 `4(e1·U4 − e2·Δ5 − e3·Δ6) = num1` |
| 6 | `xrr_decreasing` / `xrr_simple_lower/upper` | `la22_xrr_*` | 显式差 `xrr y1 − xrr y1' = 4(y1'−y1)(y1y1'+y6²−y2²)/(y1y1'y2)` + `xrr_increasing_p22`（已证） |
| 7 | `derived_form_xrr` + chain | `la22_taum_hasDerivAt` | 5 + 6 + 连续性 + `Function.comp` |
| 8 | 一阶/二阶导符号 | `la22_taum_deriv_pos/neg` | `num1` 的符号 + 分母正性（`x4∈(0,16)`，`Δ>0`） |
| 9 | MVT | `la22_mvt_lt` / `la22_mvt_lt_of_neg` | Mathlib `exists_deriv_eq_slope` |
| 10 | `TRI_UPS_X_STRICT_POS` 实例 | `la22_upsX_box` / `la22_upsX_pos3` | PackingAuto18 定理（已在闭包） |

两件本体：

- `LEMMA_1834976363_p22`：由 `h : main_nonlinear_terminal_v11` 取 registry
  `1834976363`（`num1 > 0 ∨ num1 < 0 ∨ dnum1 < 0`，`rho_bounds_p22` +
  给定的 `xrr` 上下界 + `xrr_le_16`），再按 `num1` 在 `y4` 的符号分三支：
  - `num1 > 0` / `num1 < 0`：在 `num1` 保号的邻域上用 MVT（正/负导数）；
  - `num1 = 0, dnum1 < 0`：用 `num1` 关于 `x4` 的二次展开
    `num1(x) = −4e1(x−x4)² + 4·dnum1(x4)(x−x4)`（`e1 = rho y1 > 0`）得到
    `x4` 左侧 `num1 > 0`，经 `xrr` 连续 + 严格单调拉回一个 `q < y4`，
    在 `[q, y4]` 上用 MVT。**不需要第二导数**（避开
    `derived_form_tau2D/taum_d3_exists/SECOND_DERIVATIVE_TEST_COMPOSE`）。
- `LEMMA_4828966562_p22`：registry `4828966562` 的盒子由私有
  `xrr_simple_lower/upper`（`y6inf=2/3`, `y6sup=2h0/3.01`）+ `xrr_le_16`
  凑出；在开集
  `{δ_y>0} ∩ {y>0} ∩ {ups_x(y2²,y3²,y²)>0} ∩ {num1(…xrr y…)>0}`
  上 `taum` 导数恒正，用 `strictMonoOn_of_deriv_pos` 得严格单调区间，
  连同该开集经 `real_open_contains_real_interval_p22` 收成 `(a,b)`。

## 3. 改动面

```
lean/Kepler/Text/LocalAuto22.lean | 755 ++++++++++++++++++++++++++++++++++++++-
1 file changed, 753 insertions(+), 2 deletions(-)
```

- 1 行新增 import：`import Kepler.Text.Gamma4Deriv2`（+ 5 行解释注释）。
  **无环**：实测 `Gamma4Deriv2` 的 86 模块闭包**不含** `LocalAuto22/LocalAuto23/
  LocalAuto1/LocalAuto16`（脚本见 `Evidence.md` §5）；池内其 olean 新鲜
  （`Gamma4Deriv2` 闭包 0 stale / 0 missing）。
- `section La22TaumMonoKit` … `end`：428 行，含 **23 条 `private theorem`**
  （名单见 `Evidence.md` §4），全部标准三；无新公开声明。
- `LEMMA_1834976363_p22` 证明体 228 行；`LEMMA_4828966562_p22` 证明体 73 行。
- 删除面恰 2 行 `  sorry`（两个目标各一行）。

## 4. 验证手法（新 olean 纪律）

`.lake` 全量 hardlink shadow：

```sh
cp -al lean/.lake/build/lib/lean /tmp/la22mono-w1/lib/lean
rm -f /tmp/la22mono-w1/lib/lean/Kepler/Text/LocalAuto22.{olean,ilean,olean.hash,trace}
cd lean && LP="$(lake env printenv LEAN_PATH)"
LEAN_PATH="/tmp/la22mono-w1/lib/lean:$LP" \
  nice -n 19 lean -R /tmp/la22mono-w1/shadow \
  -o /tmp/la22mono-w1/lib/lean/Kepler/Text/LocalAuto22.olean \
  /tmp/la22mono-w1/shadow/Kepler/Text/LocalAuto22.lean
```

- 基线 / 补丁后都用同一 shadow 根与同一 LEAN_PATH 前缀（只是 shadow 里的源不同）；
  `#print axioms` 因此读的是新 olean（两件从 `sorryAx` 变标准三即为自证）。
- 依赖新鲜度：`LocalAuto22` 闭包 84 模块、`Gamma4Deriv2` 闭包 86 模块，
  Kepler 侧 **0 stale / 0 missing**（`logs/staleness.log`）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器；只 `nice -n 19 lake env lean` 单文件
  （并发 1）。主仓 `.lake` 未被写入。

## 5. 给编排者的注意点

1. `LocalAuto22` 新增 import `Gamma4Deriv2` 后，下游（`LocalAuto16` → `LocalAuto21`
   等）会**传递**看到 `Gamma4Deriv2`；池内其 olean 已在、无环、无 DAG 死锁
   （与 `docs/priority-queue.md` 续1004「LA21 已 import LA38 无 DAG 死锁」口径一致）。
2. 这两件此前在 `general_482` 依赖表（续1001）里是 7 件 tainted 中的 2 件；
   现在它们本身零 `sorryAx`。`LA21` 经 `LA16` 已能看到 `LA22`，若 `general_482`
   本体要接线这两格，可直接引用。
3. `NUM1_GENERIC_p22`、`dih_y_mono_p22`、`LEMMA_6843920790_p22`、
   `xrr_simple_*`、两个 taum test 仍 `sorryAx`（未动；探针见 `Evidence.md` §3）。
   本车道不声称 `general_482` 已解锁。
4. 新增的 23 条 helper 是 `private theorem`（沿用本文件 `w2b_*` 私有 kit 先例）；
   若编排者要求"零新增 helper 声明"的严格口径，需要另行裁决（本件无法在不搬
   `sorryAx` 的前提下做到，理由见 §1）。

## 6. 预算

工具调用 ~75 / 120；墙钟 ~1h50m / 3h；新增代码 753 行（共享 kit 428 + 两件本体
228/73）。单件本体均在 450 行内；kit 为两件共享。

## 7. 产物

```
~/c17_backup/lane_snapshots/la22mono-w1/
  patch.diff                 (md5 e8b3efa13da0b16bac23054cc1c7b518, 794 行)
  DELIVERY.md
  Evidence.md
  logs/baseline.log          (RC=0, 76 sorry, 105 warn)
  logs/patched.log           (RC=0, 74 sorry, 103 warn)
  logs/probe_axioms.log      (patched olean)
  logs/probe_axioms_baseline.log (baseline olean, 对照)
  logs/statement_check.log   (docstring/签名/陈述逐字)
  logs/staleness.log
  logs/P1.log / P2.log / P3.log / P4.log  (开发迭代)
  logs/P1.lean / P2.lean / ProbeAxioms.lean (探针源)
```
