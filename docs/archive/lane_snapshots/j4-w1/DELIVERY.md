# J4-W1 交付：PA25 cell-cluster 链 + `pkLeafRankCriticalEdge` 收口

- 主仓 HEAD（diff 基线）：`6bad5c20`
- 工作副本：`/tmp/j4-w1/PackingAuto25.lean`
- 交付整文件：`PackingAuto25-fixed.lean`（sha256 `edb34330…f6db3a`，与终轮岛编源逐字节相同）
- `patch.diff` 对 HEAD `git apply --check` **PASS**（两次），`--stat`：`1 file changed, 214 insertions(+), 3 deletions(-)`
- 删除面：**恰好 3 行 `  sorry`**（三件各一），无其它删除
- 终轮整文件岛编：**RC=0 / 0 error**；`declaration uses sorry` 4 → **1**（仅剩冻结件 `real_model_ox3q1h_merge`）

## 1. 逐件表

| # | 件（`Kepler/Text/PackingAuto25.lean` @HEAD） | HOL 行段（`reference/flyspeck/text_formalization/packing/OXLZLEZ3.hl`） | 证法一句 | 实测（新声明体 / 净增） | `#print axioms` |
|---|---|---|---|---|---|
| 1 | `CELL_CLUSTER_ESTIMATE_REDUCE`（:6384） | `3860-3889`（声明体 30 行） | cluster 为空则 `setSum ∅ = 0`；否则取 `X0 ∈ cellCluster e`，拆 `criticalEdgeX` 得 `e = {u,v}` 且 `e ∈ edgeX`，`u ≠ v` 由 `edgeX` 内建 pair 互异（`pair_eq_pair_iff`）+ 反证；`criticalEdgeX` 的第三合取项本就是 `e ∈ edgeX`（故 `{u,v}` 的 critical-cluster 与 edge-cluster 同集），终以 `hedge u v` 收口 | 40 行 / **+34** | `[propext, Classical.choice, Quot.sound]` |
| 2 | `CELL_CLUSTER_N_LE_1`（:6732） | `4186-4247`（声明体 62 行） | 4-胞支：`MCELL4_EDGE_FIRST` 重根 + `S_LEAF_CARD2` 给 `2 ≤ ncard(s_leaf)`，与 `hcard ≤ 1` 矛盾；非 4-胞支：`SUM_POS_LE` 逐胞（`mcellSet` 展开得 `i, ul`；`i > 4` 归约到 `mcell4` 亦进 4-胞矛盾），`i ≤ 1` 经 `BumpP4.EDGE_IMP_K2` 得 `edgeX = ∅` 与假设矛盾，`i = 4` 与 case 矛盾，`i = 2/3` 用 `GAMMAX_NO_BETA`（`hk`/`¬nullSet`/`criticalEdgeX` 齐备）+ `TSKAJXY_2`/`TSKAJXY_3` 供 `gammaX ≥ 0` | 83 行 / **+78** | `[propext, Classical.choice, Quot.sound]` |
| 3 | `pkLeafRankCriticalEdge`（:10103） | HOL `LEAF_RANK_PROPS`（`4686-4781`）的临界边子段（取逆否 :4708-4757，`critical_edge_y`/`u0,u1 ∈ V`/`LEAF_RANK_GG_SUM` :4745-4771） | 对 `CELL_CLUSTER_ESTIMATE_REDUCE` 取逆否（`push_neg`）得 `u0,u1`、临界长度与**负 cluster 和**；`CELL_CLUSTER_N_LE_1` 反证 `1 < n`；`w0` 显式构造（`u1-u0` 非零 ⇒ 某坐标非零，取另一坐标的单位基向量 `Pi.single`，`collinear3_iff_smul` 反证不共线）；`LEAF_RANKING_LEMMA` 取 `f`；`LEAF_RANK_GG_SUM` 把负 cluster 和转成 `∑ gg_mcell < 0`；`u0,u1 ∈ V` 经 `barV V 2 [u0,u1,f 0]` + `BARV_SUBSET`；`criticalEdgeY (dist u0 u1)` 经 `HL_2` | 108 行（净 **+99**） | `[propext, Classical.choice, Quot.sound]` |

合计：`patch.diff` 3 个 hunk，214 insertions / 3 deletions（净 +211），与上表 +34/+78/+99 = +211 一致。

## 2. 残件 / 精确缺口

**无残件：三件全部闭合。** 工作副本中剩余唯一 `sorry` 声明是 `real_model_ox3q1h_merge`（工作单明确 "DEFHOLE 冻结，不碰"；终轮警告位于固定文件 :10375）。该件不在本波三件的证明体内（不被消费），故不影响三件的公理面。

勘误（工单估读 vs 机器证据）：
- 工单称 `CELL_CLUSTER_N_LE_1` HOL `4186-4707`（约 522 行）；实际声明体为 `4186-4247`（62 行），区间其余行是 `RAD_PI_IMP_WEDGE4`、`LEAF_RANK_SUC_INJ`、`DIST_I_SUCI` 等**已单独在库**的辅助件，本波无需重搬。
- 工单称 `CELL_CLUSTER_ESTIMATE_REDUCE` HOL `3860-4185`（约 326 行）；实际声明体为 `3860-3889`（30 行），区间其余为 `cc_card_data`/`cc_real_data` 等已在库件。
- 工单估 `CELL_CLUSTER_N_LE_1` 150–300 Lean 行 / `ESTIMATE_REDUCE` 60–120 行，实测均显著更短（78 / 34 净增）。

## 3. 搬债审计

新证明体内引用的每个 Kepler 件（全部 HEAD 无 `sorry`）：

| 件 | 位置 | 审计依据 |
|---|---|---|
| `LEAF_RANKING_LEMMA` | PackingAuto25:2339 | 基线岛编非 sorry 声明；探针传递闭包无 sorryAx |
| `S_LEAF_FINITE` | PackingAuto25:2494 | 同上 |
| `LEAF_RANK_PERIODIC` | PackingAuto25:2934 | 同上 |
| `LEAF_RANK_GG_SUM` | PackingAuto25:3256 | 同上 |
| `S_LEAF_CARD2` | PackingAuto25:4156 | 同上 |
| `TSKAJXY_3` | PackingAuto25:3844 | 同上 |
| `LEAF_RANK_S_LEAF` | PackingAuto25:5403 | 同上 |
| `GAMMAX_NO_BETA` | PackingAuto25:2027 | 同上 |
| `p25w3_setSum_congr`（private） | PackingAuto25:5336 | 同文件真证 |
| `MCELL4_EDGE_FIRST` | PackingAuto18:7264 | 探针传递闭包无 sorryAx |
| `TSKAJXY_2` | PackingAuto21:9141 | 同上 |
| `BumpP4.EDGE_IMP_K2` | PackingAuto4:1590 | 同上 |
| `BARV_SUBSET` | PackingAuto5:1469 | 同上 |
| `HL_2` | PackingAuto15:1342 | 同上 |
| `collinear3_iff_smul` | Kepler/Geom/Azim.lean:86 | 同上 |
| core/Mathlib：`Set.nonempty_iff_ne_empty`、`Set.pair_eq_pair_iff`、`Set.Finite.mem_toFinset`、`Finset.sum_nonneg`、`Pi.single_eq_of_ne/same`、`sub_ne_zero`、`mul_eq_zero`、`and_comm`、`not_le` | Mathlib/Lean | 无公理 |

- **地图口径**（`docs/e2e-reachability-map.tsv`，HEAD 版）：上述名字在该文件的 `--- SORRIED ---` 77 行中 **0 命中**（`grep` 0 行 ⇒ 均非锥内未证债务）。PA25 在该 SORRIED 段仅两行：`pkLeafRankCriticalEdge`（本波关闭的对象）与 `real_model_ox3q1h_merge`（冻结、不碰）。地图为 HEAD 仪器快照，落库后由编排者重生成。
- **最强依据**：三件 `#print axioms` 的**传递闭包**恰为 `[propext, Classical.choice, Quot.sound]` —— 无 `sorryAx`、无 `native_decide` 公理，这比逐件 grep/读体更强（任何上游 sorry 都会以 `sorryAx` 出现在探针里）。

## 4. 预算自报

- 工具调用 ≈ 48 次；岛编 4 次（基线、r1 失败轮、r2 终轮、探针轮），每次单进程 `nice -n 19 lake env lean <单文件>`；墙钟约 50 分钟。
- 未触发止损（单件均 < 450 行、无 3 轮结构性卡死）；未使用 `lake build` / `auto_gate.sh` / 地图仪器；主仓 tracked 零改动、仓内无未跟踪文件。
- 唯一失败的中间轮 `r1`（3 个 error，均在 `CELL_CLUSTER_ESTIMATE_REDUCE`：`criticalEdgeX` 的 `e ∈ edgeX` 合取被误当 `{u',v'} ∈ edgeX`、以及 `e` 未在目标中改写）已修复，日志留档 `logs/r1.log`。
