# DELIVERY — 车道 `la34-w7`（LA34：azim `AT_*_TWO_CASES` 4 件）

- 日期：2026-11-05 · 工作区：`/tmp/la34-w7/` · 产物：`~/c17_backup/lane_snapshots/la34-w7/`
- 基线：开工 HEAD `0c1d5a60`（`git rev-parse HEAD` 实测）；交付时主仓 HEAD `27fb643c`（他车道推进 Fan/LocalAuto6，与 LA34 无关）。
  `git show HEAD:lean/Kepler/Text/LocalAuto34.lean` 与开工拷贝 `cmp` 静默 ⇒ 本 kit 的 base 在 `27fb643c` 上仍成立。
- kit：`kit.diff`（441 行，**+396 / −8**）apply-check PASS @`27fb643c`：干净 base 上 `patch -p1` 后与 `Work.lean` **逐字节一致**（`cmp` 静默）。
- 纪律：零主仓 tracked/untracked 改动；只用 standalone `nice -n 19 lake env lean`（并发 1）；零 `lake build` / `auto_gate.sh` / 官方地图仪器。

## 0. 一句话结论

**4 件全闭**：`DEFORMATION_AZIM_V3_DEFOR_V1_AT_{V1_V1,W_V1,V_ANY_V1,ALL_V1}_TWO_CASES_p34`。
**own-sorry 23 → 19**；4 件 `#print axioms` 全恰 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。
陈述修正与 SF-100 同形：右端 `= Real.pi` 恢复为 HOL 的 azim 等式形（hypotheses/左端/其余一字不动），逐条见 §1。

## 1. 陈述修正表（4 处，仅结论右端）

HOL 源：`reference/flyspeck/text_formalization/local/IMJXPHR.hl`。Lean 侧 `epPair_p34 FF x` = HOL `(@a. a, x IN FF)`，
`rhoNode1 FF x` = HOL `rho_node1 FF x`，`0` = `vec 0`，`l + 1` = `SUC l`。

| # | 件 | 原右端（冻结形） | HOL 右端（修正后，逐字） | HOL 行号 |
|---:|---|---|---|---|
| 1 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES_p34` | `Real.pi` | `azim 0 (w (l + 1)) (rhoNode1 FF (w (l + 1))) (epPair_p34 FF (w (l + 1)))` | `IMJXPHR.hl:8042`（decl `:8017`） |
| 2 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES_p34` | `Real.pi` | `azim 0 (w (l + k - 1)) (rhoNode1 FF (w (l + k - 1))) (epPair_p34 FF (w (l + k - 1)))` | `IMJXPHR.hl:8431-8432`（decl `:8406`） |
| 3 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES_p34` | `Real.pi` | `azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)` | `IMJXPHR.hl:8864`（decl `:8838`） |
| 4 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES_p34` | `Real.pi` | `azim 0 v (rhoNode1 FF v) (epPair_p34 FF v)` | `IMJXPHR.hl:8925-8926`（decl `:8900`） |

拓扑不变：`∃ e, 0 < e ∧ ∀ t …`（#1/#2）与 `∀ t v …`（#3/#4）、全部 hypotheses（`hk hkk hs hmw hl hlk hx1p hx2p hx6p haz hncW haff hnc hx1 hx2 hx6 ha hFF`）一字不动。
**理由与 SF-100 同**：这 4 件的 HOL 证明全程不消费 `haz`（#1–#3）或仅基座需 `haz`（#4）；右端是随 `t` 变化的 azim 角，不是 π。

## 2. 闭件表

| # | 件 | 证明一句 | axioms |
|---:|---|---|---|
| 1 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V1_V1_TWO_CASES_p34` | 点 `w(l+1)` 被变形固定（`w(l+1) ≠ v2`，由 `hncW3`+`haffW` 经 `properties_of_collinear4_points_fan` 得 `¬Collinear3 0 (w(l+1)) (w l)`）；`deformedFF = relabelFF`；`rhoNode1`/`epPair` 经 `V3_DEFOR_RHO_NODE_AT_V1_V1_TWO_CASES` / `V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1_TWO_CASES` 回到 FF 且 `ep FF (w(l+1)) = v2`（`w5cC4_epPair_range_p34 @l+1`）；`f`（`V3_DEFOR_IN_AFF_GT_V1_p34`）与 `v2`（`haff`）同在 `affGe {0}{w(l+1),v1}`，两次 `AZIM_SAME_WITHIN_AFF_GE_ALT` | 恰标准三 |
| 2 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_W_V1_TWO_CASES_p34` | `u = w(l+k-1) = v1` 被固定（`v1 ≠ v2`）；`rhoNode1(relabel) u = f`（`AT_W_SYM_V1_TWO_CASES`）、`epPair(relabel) u = epPair FF u`（`AT_W_V1_TWO_CASES`）；`rho FF u = v2`、`ep FF u = w(l+k-2)`（`w5cC4_*_range @l+k-1`）；`f` 与 `v2` 同在 `affGt {0}{u,w(l+1)}`，两次 `AZIM_SAME_WITHIN_AFF_GE` | 恰标准三 |
| 3 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_V_ANY_V1_TWO_CASES_p34` | `v ∉ {v1,v2,w(l+1)}` 且 `v ∈ range w` ⇒ `v` 固定、`v` 处入/出 dart 均不动；`V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1_TWO_CASES` + `..._SYM_V1_TWO_CASES` 把 `rho`/`ep` 拉回 FF；`rfl` 收束 | 恰标准三 |
| 4 | `DEFORMATION_AZIM_V3_DEFOR_V1_AT_ALL_V1_TWO_CASES_p34` | `min (min (min eA eB) (min eC eC')) eD / 2`；`v` 按 `j % k` 四分支：`= l`（基座，两侧均 π：LHS 由 `aff_gt2_subset_aff_ge`、RHS 由 `haz`）、`= l+1`（AT_V1 twin）、`= l+k-1`（AT_W twin）、其余（AT_V_ANY twin）；基座 `e` 内联（不消费仍 sorry 的 `DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34`） | 恰标准三 |

无 import 变更（LA34 已由 SF-100 落库带 `import Kepler.Text.LocalAuto7`）。

## 3. kit 删除面（逐行；base 行号 = `27fb643c` 的 `lean/Kepler/Text/LocalAuto34.lean`）

恰 **8 行**，无其他删除：

```
base:6034 -          (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + 1)) t)) = Real.pi := by
base:6035 -  sorry
base:6149 -          (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (l + k - 1)) t)) = Real.pi := by
base:6150 -  sorry
base:6249 -          (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = Real.pi := by
base:6250 -  sorry
base:6270 -          (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t)) = Real.pi := by
base:6271 -  sorry
```

即 **4 行 `= Real.pi := by`（§1 陈述修正）+ 4 行 `sorry`（被闭件体）**，与开工预报一致（无偏差）。
新增 396 行 = 4 行修正后 RHS + 4 段证明体（81+98+25+129 = 333 行）+ **1 条 private 助件 `w7_two_cases_avoid_p34`（60 行，见 §6 风险 2）**。

## 4. 未闭件缺口（侦察，own-sorry 19 条，未搬移/未新增）

1. **同族 azim 基座**：`DEFORMATION_AZIM_V3_DEFOR_V1_V1_TWO_CASES_p34`（sorry@5903）。
   **新发现**：该件右端 `= Real.pi` 与 HOL `:7633` 的 azim 形**不等形但等价**——基座点 `v2` 处
   `rho FF v2 = w(l+1)`、`ep FF v2 = w(l+k-1)`，两侧都等于 `Real.pi`（LHS 由 `aff_gt2_subset_aff_ge`，RHS 由 `haz`）。
   **故该件按其 π 形即可证，不需要 statement fix**；本车道 AT_ALL 的基座内联证明就是它的证明骨架（可直接搬）。
2. **per-index epsilon 父件**：`DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34`（sorry@5744）。
   它污染公开链 `..._COM_V1_TWO_CASES` / `..._COM_EQ_V1_TWO_CASES`（实测 `#print axioms` 含 `sorryAx`），
   导致公开 twin azim 途径不可消费；本车道以私有 helper 绕过（§6 风险 2）。闭它后可删 helper。
3. **下游 8-item 侧（8 条）**：`DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR(_V1)_p34`、`DEFORMATION_LUNAR_AFFINE_HULL(_V1)_p34`、
   `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34`、`CARD_FF_EQ_V3_DEFOR_DEFORMATION_p34`、`DSV_V3_DEFOR_EQ_p34`、
   `DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_p34`、`INTERIOR_ANGLE_SAME_V3_DEFOR1_p34`、`TAUSTAR_V3_DEFOR_p34`。
4. **下游 twin 侧（8 条）**：`DEFORMATION_INTERIOR_ANGLE1_V3_DEFOR_V1_TWO_CASES_p34`、`DEFORMATION_LUNAR_AFFINE_HULL_V1_TWO_CASES_p34`、
   `V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_TWO_CASES_p34`、`DEFORMATION_INTERIOR_ANGLE1_EQ_V3_DEFOR_V1_TWO_CASES_p34`、
   `INTERIOR_ANGLE_SAME_V3_DEFOR1_TWO_CASES_p34`、`TAUSTAR_V3_DEFOR_TWO_CASES_p34`、`IMJXPHR_p34`。

## 5. 预算自报

- 工具调用 ~46 / 上限 120；墙钟 ~1 h 05 m / 上限 3 h（00:46 → 01:05，含分析/HOL 核对/打包）。
- standalone `lake env lean` 共 **5** 次：round1（模板期，2 处模式错）、round2（RC=0 但 axioms 暴露 `sorryAx` 传递依赖）、
  round3（终态 RC=0）、aux 探针（定位污染源，探针里一个不存在的旧件名 → RC=1，不影响文件）、axioms 探针（RC=0）。
  全部 `nice -n 19`，自有并发 1；零 `lake build`、零 `auto_gate.sh`、零官方地图仪器。
- 终态：`LocalAuto34.lean` RC=0、**0 error**、19 条 `declaration uses sorry` 警告（恰 = 剩余 19 条 own-sorry）。
- 主仓 tracked/untracked **零改动**（收工时仅他车道的 `Fan.lean`、`LocalAuto6.lean`）。

## 6. 风险 / 诚实边界

1. **statement 修正待批（最高优先）**：4 条右端 `Real.pi → azim 等式`，按 SF-100 同形逐字恢复 HOL；
   以 SF-101 走 STATEMENT-FIX 闸。若用户不认，回滚该提交即可（kit 归档于本目录）。
2. **新增 1 条 private 助件 `w7_two_cases_avoid_p34`（+60 行）**，超出 w6 的“无新 private 助件”口径：
   公开件 `DEFORMATION_V3_DEFOR_NOT_IN_V_COM_EQ_V1_TWO_CASES_p34` 经 `#print axioms` 实测含 `sorryAx`
   （传递消费仍 sorry 的 `DEFORMATION_V3_DEFOR_NOT_IN_V_V1_TWO_CASES_p34`），按纪律“不得消费仍 sorry 的件”不可用；
   helper 用同一有限最小路线（`HYPER_MM_COLLINEAR_TWO_CASES_p34` + `EXISTS_SMALL_LE_CONST_V1_p34` + `minWitness_p34` + `modFold_p34`）
   重证同一命题，供 4 件共用。父件闭后可删 helper 并回切公开件（无陈述变更）。
3. **公理面为 standalone `#print axioms`（内核口径）**，非 `lake build`；本车道不对 e2e / K_REACH / ORPHANS 做承诺。
4. kit base 以开工 HEAD `0c1d5a60` 为准；收工时 `27fb643c` 上 `LocalAuto34` 未动，apply-check 逐字节复核 PASS。
   若主控在他车道改动触及 LA34，需重跑 apply-check。
5. 4 件证明均未使用 `haz`（#1–#3）与新增假设；#4 的 `haz` 仅用于基座 RHS 的 π 化，逻辑与 HOL `:8900` 一致。
