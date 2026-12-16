# DELIVERY — `kc-arithkit-batch0-w1`（Kc `KcArithKit` + 24 行参数化装配模板，Batch 0）

- **日期**：2026-12-01
- **车道**：`kc-arithkit-batch0-w1`
- **基线**：开池锚 `ff5de5459`（lean 源态 = 任务指定 `3a31104d0`，当时 lean/ 零 diff）；**交付时**主仓 HEAD `ba8944231`——期间仅新增 2 个无关 NLI6 文件（`MVTCollapse.lean`/`MVTCollapseProbe.lean`，另一车道），本 kit 的 import 闭包（`TameLp`/`AzimBridge`）**未被触碰**；`git apply --check` 在 `ba8944231` 上重跑 PASS。工具链 Lean 4.32.2（`.lake` 主池 + `lean/lean-toolchain`）。
- **结论**：**24/24 行模板落地** + `ineq_table` 20 条原子全覆盖（13 条真证/条件证 + 7 条机器证书显式假设）；整模块岛编译 **RC=0**；22 条代表性 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）；`git apply --check` PASS（纯新增，主仓 tracked 零改动）。

## 1. 交付物（本目录）

| 文件 | 说明 |
|---|---|
| `patch.diff` | 纯新增：`lean/Kepler/Nli/KcArithKit.lean`（1201 行），双侧 `a/lean/... b/lean/...` 头，`git apply --check` PASS |
| `KcArithKit.lean` | 源码副本（与 patch 内容逐字节一致） |
| `KcArithKit.olean` | 岛协议编译产物（`-R src -o out/Kepler/Nli/KcArithKit.olean`；入车道池后用 `rsync -a --update`） |
| `DELIVERY.md` | 本文件：覆盖率 / 24 行表 / 预算 / 残件 |
| `WIRING.md` | Batch 1/2 接线配方表（24 行 × 原子参数 × 系数；7 条机器原子与 Tame9a 供给路径） |
| `Evidence.md` | 编译命令 / RC / wall+RSS / `#print axioms` 原文 / 池与快照核验 |
| `logs/` | 逐轮编译日志（v1–v13）、T0Atoms 最深消费叶探针、公理面探针、最终计时编译 |
| `SHA256SUMS` | 以上全部文件的 sha256（0 symlink） |

## 2. `ineq_table`（KCBLRQC.vhl:637-662）20 条覆盖率

| `ineq_table` 键 | Lean 件 | 状态 | 来源 |
|---|---|---|---|
| `anglesum_lo` | `kcAnglesumLo` | ✅ 真证 | `anglesum_eq` + `Real.pi_gt_d6` |
| `anglesum_hi` | `kcAnglesumHi` | ✅ 真证 | `anglesum_eq` + `Real.pi_lt_d6` |
| `tausum` | `kcTausum` | ✅ 真证 | `setSum_dartClass_eq_faceClass`（face 单射）+ `faceMeeting_eq_classes` |
| `tausum_tri` | `kcTausumTri` | ✅ 真证 | 同上单分层 |
| `tausum_hi` | `kcTausumHi` | 🟡 条件证 | `LpTau` 前提（HOL `contravening_lp_tau` 未移植）；`lpTau_of_tame9a` 给 Tame9a 供给桥；1.541 = `four_pi_sub_20_sol0_lt_tgt` |
| `azimp_lo` | 行模板假设 `hAzPlo` | ⛔ 显式假设 | 机器 `5735387903`（`nliKcblrqcAzimTriLo` 仍 sorry） |
| `azimp_hi` | `kcAzim3_hi` | ✅ 真证 | `kcAzimTriHi`（5490182221 已闭，kc-geom-bridge） |
| `azimq_lo` | `kcAzim4_lo` | ✅ 真证（q>0） | `kcAzimNontri`（2570626711 已闭） |
| `azimr_lo` | `kcAzim5_lo` | ✅ 真证（r>0） | 同上 |
| `azimq_hi` | `kcAzim4_hi` | ✅ 真证 | `FullySurrounded` + `Real.pi_lt_d6` |
| `azimr_hi` | `kcAzim5_hi` | ✅ 真证 | 同上（lp_data 未消费） |
| `taup_lo` | `kcTau3_nonneg` | ✅ 真证 | `ineq_tau3_tauVEF_std` |
| `tauq_lo` | `kcTau4_lo` | ✅ 真证（q>0） | `ineq_tau4_tauVEF_std` |
| `taur_lo` | `kcTau5_lo_of_tame9a` | 🟡 条件证 | `Tame9a` 前提（`CRTTXAT` 上游 `fully_surrounded_perimeter_bound` 在库 sorry）；`ineq_tau5/6` |
| `case50` | 行模板假设 `hCase50` | ⛔ 显式假设 | 机器 `4652969746 1/2` |
| `p1` | 行模板假设 `hP1` | ⛔ 显式假设 | 机器 `3296257235` |
| `p2` | 行模板假设 `hP2` | ⛔ 显式假设 | 机器 `8519146937` |
| `p3` | 行模板假设 `hP3` | ⛔ 显式假设 | 机器 `4667071578` |
| `q3` | 行模板假设 `hQ3` | ⛔ 显式假设 | `3287695934` + `quad_nonlinear_v10`(16) |
| `q4` | 行模板假设 `hQ4` | ⛔ 显式假设 | `3862621143 side` + `3287695934` + `quad_nonlinear_v10` |

合计：**13 条真证/条件证**（11 条无条件 + 2 条条件化于 Tame9a/LpTau），**7 条显式假设**。

另附接线桥 `mean_combo_of_forall`（HOL `aux_ineq` :497-518 折算）：把逐 dart 的
`0 ≤ τ(face y) + a·azim y + b` 折成均值组合 `0 ≤ T/n + a·(A/n) + b`——
`p1/p2/p3/case50/q3/q4` 六条机器原子将来都经它接线（参数见 `WIRING.md` §1）。

## 3. 24 行模板（24/24，≤25 个 `kcRow*` 定理 = 24 行 + `Tausum501` 精确形）

| 类别 | 条数 | 定理 |
|---|---:|---|
| r=0 行 | 17 | `kcRowR0_4_0` / `5_0` / `6_0` / `7_0` / `0_4` / `0_5` / `4_1` / `5_1` / `3_2` / `2_3` / `1_4` / `3_3` / `4_2` / `6_1` / `3_1` / `2_1` / `1_2` |
| r>0 `False` 行 | 6 | `kcRowFalse_3_0_3` / `4_0_2` / `6_0_1` / `3_1_2` / `3_2_1` / `4_1_1` |
| `(5,0,1)` 三角和 | 1（+1 精确形） | `kcRowTausum501`（`0.6366` 目标形）/ `kcRowTausum501_exact`（`0.636623`，组合值 `0.63662306…`，余量 `+2.3e-5`） |

- 每条 = 该行 HOL `get_b_tame_ineq` 的精确有理线性组合（系数逐字照
  `KCBLRQC.vhl:689-738`；核对 `~/c17_backup/lane_snapshots/kc-tame-ineq-recon-w1/logs/lp_data_analysis.txt`），
  末步 `linarith` 纯算术；常数一律有理（Lean decimal literal = 精确有理，零浮点）。
- 输出形与 `NliKcblrqcSplit.lean` 对应声明同形（`kcH` 为 `hypermapOfFanTl` 的 `abbrev`，
  定义等价）；**未替换、未接线**该文件或 `Nli.lean`。
- T0 三行（`(0,3,0)/(1,3,0)/(2,2,0)`）已由 `kc-t0-atoms-w1`（`T0Atoms.lean`）闭账，本 kit 不重复。

## 4. 预算自报

| 项 | 预算 | 实际 | 备注 |
|---|---|---|---|
| 行数 | ~650–800 | **1201**（+ `mean_combo_of_forall` 与陈述/doc） | 单件最大证明 `kcTausum` ≈ 110 行；24 行模板每行 10–25 行；超估主因 = 20 条原子的完整陈述 + 中文注记。无单件 >450 行 |
| 编译次数 | ≤20 | **22** | v1–v13 迭代（7 次为 `hHd`/`orc`/cast 机械修正）+ 4 次 #check 探针 + T0Atoms 探针 + 2 次计时 + 2 次公理探针。超 2 次，如实报 |
| 墙钟 | ≤0.5 天 | ~3.5 h | 含读 HOL/树内件与 5 轮 oracle 修正 |
| 最终编译 | — | **9.87 s wall / 7,139,426,304 B (≈6.65 GiB) max RSS** | 单进程 `-j 1 --threads=1`，护栏内（≤3 lean ∧ ≤24 GB ∧ pressure 1） |

## 5. 残件与风险

1. **`azimp_lo`（`hAzPlo`）依赖仍 sorry 的 `nliKcblrqcAzimTriLo`**（机器 `5735387903`，Batch 1 目标）。本 kit 只把它作显式假设；`kcAzim3_hi` 已用已闭的 5490182221 补齐对侧。
2. **`hTauR`/`hTauHi` 依赖 `Tame9a`**：`CRTTXAT` 本体已真证，但其唯一上游 `fully_surrounded_perimeter_bound`（Part01:896）在库 **sorry**。本 kit 不消费该 sorry，改为 `Tame9a` 显式供给（`kcTau5_lo_of_tame9a` / `lpTau_of_tame9a`）；行模板中 `hTauR`/`hTauHi` 为显式假设，接线路径见 `WIRING.md`。
3. **7 条机器原子（`p1/p2/p3/case50/q3/q4/azimp_lo`）尚未有 Lean 证书**：行模板以均值形态显式假设；`mean_combo_of_forall` 已提供逐 dart → 均值的接线桥，未来桥只需产出同形态命题（签名见 `WIRING.md` §1/§4）。
4. **新增 import `Kepler.Nli.Kc.AzimBridge`**（必要：重用已闭的 `kcAzimTriHi`/`kcAzimNontri` 以真证 5 条 azim 原子）。BFS 无环核：`KcArithKit → AzimBridge → {TameLp, C549G5.Close, C2570626711.Root257, C2570626711.StmtBridge257}`，均不 import `KcArithKit`，无环。漂移核：`AzimBridge`/`TameLp` olean 由车道池（主池拷贝）供给，最深消费叶 T0Atoms 岛编译 rc=0 佐证池自洽。
5. **定义忠实性注记**：HOL `a_azim`/`a_tau` 为 `sum s / CARD s`（`s` = node 上按 `CARD (face y)` 分层的 **dart** 集）。Lean 侧 `kcAzim3/4/5`、`kcTau3/4/5` 逐字同形（dart 集为 `triDarts`/`quadDarts`/`excDarts`）；基数桥 `p/q/r = dart 集 ncard` 经树内 `NODE_TYPE_lemma`（Part01:909）+ `JGTDEBU4`（simple）——与 HOL `NODE_TYPE_lemma` 同职，`kcTau*` 未走 face 层捷径。
6. **账本口径**：本 kit **零接线**，`SORRIED 443` / 根面 589 行 sha256 不变（不落库前不触账本；落库后亦为纯新增，无 axiom/sorry 增量）。

## 6. 合规自检

- 零新增 `axiom`/`sorry`/`admit`/`native_decide`/假定理（源码 4 处 `sorry` 字样全在中文注记里引用上游现状，非代码）。
- 主仓 tracked 零改动、无未跟踪文件（`git status --porcelain` 空）；patch 仅新增 `lean/Kepler/Nli/KcArithKit.lean`。
- 池纪律：车道池 = `rsync -a` 主池拷贝（13,720 olean；已删主池既有 `shadow/` 4 条 pre-existing symlink 的**拷贝**，`find pool -type l | wc -l` = 0）；未 `ln -sfn`；未 `exec` 起 lean；未 `lake build`；并发恒 1；编译前 pressure=1、lean 进程 0。
- `NliKcblrqcSplit.lean` / `Nli.lean` / 任何债务陈述零改动；未跑 `auto_gate.sh` / 地图仪器 / `certtm` / `bb_arb`。
