# PA22-GIANT w3 交付（`pa22-giant-w3`，A 队）

## 一句话结论

在 HEAD `3afda440` 的 PA22（22 条 own-sorry）上，按 w2 工单顺序完成 3/4 件：
`BIJ_FACET2_EDGE`、`polyhedron_3_facets`、`facet_3_facets` 全闭，`#print axioms`
均恰为 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`）。PA22 own-sorry
**22 → 19**。第 4 件 `polyhedron_edge_sum` 经核实被 Euler/hypermap fan 接线阻塞
（HOL 证明直接消费 `BIJ_FACET_HYPERFACE`/`BIJ_DART_POLYEDGE` 两件 false-under-stub
和空洞化的 `POLYHEDRON_TGJISOK`），本波未消费任何仍-sorry 件凑证，已如实标记；
第 5 件 `EXISTS_M_POLYHEDRON` 按指令因 `YSSKQOY` 路线未绿跳过。全文件独立编译
EXIT:0；`kit.diff` 在基线文件上 `git apply --check` 通过，删除面恰为 3 行 `  sorry`。

## 1. 闭件清单（3）

| # | 声明 | Work.lean 行 | 证明要点 | 公理面 |
|---|---|---|---|---|
| 1 | `BIJ_FACET2_EDGE` | :10350 | 取 `b e := convexHull ℝ e`；`edges c` 的每个 `{v,w}` 经 `convexHull_pair` 化为 `segment v w`，由 `EDGE_OF_FACET_OF` 得 facet。单射核心是私件 `p22w3_pair_of_segment_eq`（线段相等 ⇒ 端点对相等，用 `segment_eq_image'` 参数化 + 系数比较）。满射用 `EDGE_OF_FACET_EDGE` + `SEGMENT_EDGE_ONTO` 取 `u = segment v w`，再回填 `{v,w} ∈ edges c` | propext, Classical.choice, Quot.sound |
| 2 | `polyhedron_3_facets` | :11224 | 从 `POLYHEDRON_INTER_AFFINE_MINIMAL` 取最小表示 `F`；**(a)** `p22w3_minrep_card_ge_three`：若 `F.ncard ≤ 2`，用 `p22w3_exists_ker_vec`（rank-nullity：`finrank ker ≥ finrank V - 1 ≥ 1`）取非零 `u ∈ vectorSpan p` 使 `a h · u = 0`（两条约束时对第二条翻号），沿 `x0 + t•u` 得无界射线，与 `IsBounded` 矛盾；**(b)** 映射 `h ↦ p ∩ {a h·x = b h}` 在 `F` 上单射（`p22w3_slice_injOn`：两个同切片的支撑超平面在 `affineSpan p` 上一致，移除 `h1` 不改变 `p`，违反最小性）；`Set.ncard_le_ncard_of_injOn` + `omega` 收口 | propext, Classical.choice, Quot.sound |
| 3 | `facet_3_facets` | :11259 | 对 facet `f` 直接套 `polyhedron_3_facets`：`FACE_OF_POLYHEDRON_POLYHEDRON` 给 `polyhedron f`，`hb.subset hf.1.1` 给有界，`FACET_AFF_DIM_2` 给 `affDim f = 2` 故 `1 < affDim f` | propext, Classical.choice, Quot.sound |

新增私件（全 `private`、`p22w3_` 前缀、全库无撞名）：
`p22w3_segment_coeff`（:10166）、`p22w3_pair_of_segment_eq`（:10179）——
BIJ 专用；`p22w3_dot`（:10820）、`p22w3_exists_ker_vec`（:10825）、
`p22w3_minrep_card_ge_three`（:10852）、`p22w3_slice_injOn`（:10953）——
面计数专用。未新增 import（12 → 12）。

## 2. 计数

| 指标 | 基线 `3afda440` | 本波后 |
|---|---|---|
| PA22 文件 sha256 | `e7d7ce91…1542` | `0f88e255…4754` |
| 行数 | 11,469 | 12,119 |
| own-sorry（29 条清单口径） | 22 | **19** |
| 文件内 `sorry` 代码行 | 25（22 own + 3 DEF-FIX） | 22（19 own + 3 DEF-FIX） |
| import 数 | 12 | 12（零新增） |
| 新增公理 | — | 0 |
| kit.diff | — | 653 insertions / 3 deletions |

`kit.diff` 删除面逐行：恰 3 行 `  sorry`（上述三件各一），无 docstring/陈述改动；
`git apply --check` 通过。编译日志见 `logs/`：`compile_baseline.log`（基线 EXIT:0）、
`compile_w3a_bij.log`（BIJ 单件验收 EXIT:0）、`compile_w3_final.log`（最终
Work.lean + 三条 `#print axioms`，EXIT:0）。

## 3. 未闭件与如实标记（2）

- **`polyhedron_edge_sum`（:10477）— 阻塞，非 false-under-stub，但上游缺失。**
  该不等式是 Euler 型界（`∑_f deg f = 2E ≤ 6F - 12`，对四面体/立方体取等），
  不能在无 Euler 公式的前提下证明。HOL 证明（counting_spheres.hl:5476）实际消费
  `POLYHEDRON_TGJISOK`（本文件在 empty-dart 桩下已空洞化：`darts = ∅`，仅
  `Nat.zero_le`）、`BIJ_FACET_HYPERFACE`（`faceSet = ∅`，false-under-stub）、
  `BIJ_DART_POLYEDGE`（false-under-stub），三者均在 w1 的“不要碰”清单内。
  `PackingAuto22` 的 import 闭包里没有 polyhedron Euler 定理可复用，故本波
  不做伪证、不消费 sorryAx；移交 w4 fan wiring（先换真 `hypermap1_of_fanx`
  或补 Euler 公式，再按 HOL 5476 原链收口）。
- **`EXISTS_M_POLYHEDRON`（:10747）— 按指令跳过。** 其陈述以
  `htheta : ∀ v w ∈ V, theta v + theta w ≤ arcV 0 v w` 为假设，但供应此 theta 的
  `YSSKQOY_VECTOR`（:11269）/`YSSKQOY_VECTOR2`（:11287）/`YSSKQOY_VECTOR2_ALT`
  （:11294）三者仍是 sorry；上游 PA18 的 `arc_derivative`（:1593）、
  `arc_derivative2`（:1601）、`arc_length2_increasing`（:1608）、
  `arc_length1_increasing`（:1614）、`YSSKQOY`（:1622）五处也仍是 sorry。
  按工单“仅在 YSSKQOY 路线已绿时尝试”跳过。

## 4. 剩余 19 条与下一波建议

| 组 | 条数 | 件 | 建议波次 |
|---|---|---|---|
| GOTCJAH 链 | 5 | `EUSOTYP_general`、`EUSOTYP2_general`、`gotcjah_sol_half`、`gotcjah_sol_lemma`、`GOTCJAH` | **w4-GOTCJAH 专项**（独立大厅，按序；前置注意 `insert_v`/`POLYSORT_BIJ2`/`EUSOTYP_simple` 三处 DEF-FIX sorry） |
| Euler 阻塞 | 1 | `polyhedron_edge_sum` | w4-after-fan-wiring（真 hypermap / Euler 公式先落地） |
| YSSKQOY | 3 | `YSSKQOY_VECTOR`、`YSSKQOY_VECTOR2`、`YSSKQOY_VECTOR2_ALT` | w4-cross-lane PA18（先清 5 处上游 sorry） |
| 桩阻塞 | 8 | `regular_spherical_polygon_area_asnFnhk`、`vol_solid_triangle_ortho`、`PACK_INEQ_DEF_A_797`、`BIJ_FACET_HYPERFACE`、`POLYHEDRON_CONFORMING_FAN`、`EDGE_PAIR_pr23`、`HYPERFACE_EXISTS`、`BIJ_DART_POLYEDGE` | w4-after-stub / fan wiring（不得再证） |
| 装配 | 1 | `EXISTS_M_POLYHEDRON` | w4-after-YSSKQOY |
| fan lane | 1 | `POLYHEDRON_FACET_SUM_4Pi` | fan lane（ConformingAuto6 接线） |

**最优 w4 入口**：GOTCJAH 链专项（5 件一组，先 `EUSOTYP_general`）；若 fan wiring
先落地，则 `polyhedron_edge_sum` 可随 hypermap Euler 一起收口。

## 5. 纪律与仓库状态

- 施工全部在 `/tmp/pa22-giant-w3/`；主仓 `lean/Kepler/Text/PackingAuto22.lean`
  零改动（`git status` 仅出现既有的 `docs/priority-queue.md`，非本 lane 产物）。
- 未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；仅 standalone
  `nice -n 19 lake env lean`（并发 ≤2）。
- 陈述逐字冻结；只删 3 行 `sorry`；新增 helper 全 `private` 且 `p22w3_` 前缀；
  未新增 import；未消费仍-sorry 件。
- 每件验收：独立编译 + `#print axioms` 恰标准三（见 `logs/axioms_w3.log`）。

## 6. 产物路径

`~/c17_backup/lane_snapshots/pa22-giant-w3/`

- `Work.lean`（sha256 `0f88e2557b51c9906c5d5c3047bd7094afd70f12faab2cce00aae35265654754`）
- `kit.diff`（sha256 `892bd5f920be70699650a592ef0afecaf2bce84641f2de6547d3339e07fe4185`；
  在 HEAD `3afda440` 的 PA22 文件上 `git apply --check` 通过）
- `inventory.tsv`（29 行，行号/状态已按 w3 后更新）
- `workorder.md`（w4 更新版）
- `DELIVERY.md`、`Evidence.md`
- `logs/compile_baseline.log`、`logs/compile_w3a_bij.log`、`logs/compile_w3_final.log`、
  `logs/axioms_w3.log`、`logs/sorry_warnings.txt`
