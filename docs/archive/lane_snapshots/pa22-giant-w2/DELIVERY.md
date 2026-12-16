# PA22-GIANT w2 交付（`pa22-giant-w2`）

## 一句话结论

在 w1 基线（HEAD `39806dcc`，PA22 26 条 own-sorry）上，按 w1 工单顺序**四件全闭**：
`polyhedron_sum_sum_edge`、`SEGMENT_EDGE_ONTO`、`FACET_OF_POLYHEDRON_EXPLICIT_ALT`、
`ARG_ORDER`。四件 `#print axioms` 均恰为 `[propext, Classical.choice, Quot.sound]`
（无 `sorryAx`）。PA22 own-sorry **26 → 22**。全文件独立编译 EXIT:0；
`kit.diff` 在基线文件上 `git apply --check` 通过，删除面恰为 4 行 `  sorry`。

## 1. 闭件清单（4）

| # | 声明 | Work.lean 行 | 证明要点 | 公理面 |
|---|---|---|---|---|
| 1 | `polyhedron_sum_sum_edge` | :10206 | 双计数：`{fe : FacetOf fe.1 P ∧ FacetOf fe.2 fe.1} = ⋃ f∈hf.toFinset, {f}×ˢ{e : FacetOf e f}`；索引集有限 + pairwise disjoint（首分量不同），`Set.Finite.ncard_biUnion` → `∑ᶠ` → `finsum_mem_eq_finite_toFinset_sum` → `Set.ncard_prod`/`ncard_singleton`。`hb` 未实际使用 | propext, Classical.choice, Quot.sound |
| 2 | `SEGMENT_EDGE_ONTO` | :9981 | `e` 是 polyhedron 的 face ⇒ closed、convex，`hb.subset` ⇒ bounded；`affDim e = 1` ⇒ 取 `v≠w`；`vectorSpan {v,w} = vectorSpan e`（`vectorSpan_pair_rev` + `finrank_span_singleton` + `Submodule.eq_of_le_of_finrank_le`），`lineMap` 给坐标；紧集上连续坐标取 min/max `ymin/ymax`；凸性给 `segment ymin ymax ⊆ e`，坐标夹逼给反向 | propext, Classical.choice, Quot.sound |
| 3 | `FACET_OF_POLYHEDRON_EXPLICIT_ALT` | :10367 | `F := V.image halfspace`，`sel := Classical.choose`（原像）；`hFprop` 由 `hVne`；`hs`：`hbint` + `Set.sInter_image` + `subset_affineSpan`；`hmin`：`FACET_RELEVANT` 给 `t•p`（违反 v0、满足 F'、在 `affineSpan P`）⇒ `P ⊊ affSpan ∩ ⋂₀ F'`；再套已真证的 `FACET_OF_POLYHEDRON_EXPLICIT`，MapsTo/InjOn/SurjOn 逐项落地（InjOn 用 `FACET_RELEVANT` 的 `t•p` 直接冲突） | propext, Classical.choice, Quot.sound |
| 4 | `ARG_ORDER` | :7279 | 新私件 `p22w2_holArg_div`：`holArg(z2/z1) = if θ1≤θ2 then θ2-θ1 else θ2-θ1+2π`，走 `p22_holArg_cos_sin` 极坐标 + `p22_cos_sin_eq`，不做 arg→holArg 序迁移；主证按 `i=n`（用 `h3: h(n+1)=h1`）与 `i<n` 分支，再按 `j<i` / `j>i` 分情况用 `h2` 单调性与 `θ∈[0,2π)` 夹逼 | propext, Classical.choice, Quot.sound |

新增私件（均 `private`，`p22w2_` 前缀，全库无撞名；:7165-7277）：
`p22w2_cosI_norm`、`p22w2_cosI_ne`、`p22w2_cosI_mul`、`p22w2_cosI_div`、
`p22w2_holArg_eq_of_repr`、`p22w2_holArg_div`。
`SEGMENT_EDGE_ONTO` 复用已有 `dotV_smul_left`（:6125）与 `dotV_sub_left`（:6145），
故本波**只新增 6 个 helper**，且未新增 import。

## 2. 计数

| 指标 | w1 基线（`39806dcc`） | w2 后 |
|---|---|---|
| 文件 sha256 | `5de794d6…3395` | `e7d7ce91…1542` |
| 行数 | 10,951 | 11,469（+518） |
| own-sorry（29 条清单口径） | 26 | **22** |
| 文件内 `sorry` 代码行 | 29（26 own + 3 DEF-FIX） | 25（22 own + 3 DEF-FIX） |
| import 数 | 12 | 12（零新增） |
| 新增公理 | — | 0 |
| kit.diff | — | 522 insertions / 4 deletions |

`kit.diff` 删除面逐行：恰 4 行 `  sorry`（上述四件各一），无 docstring/陈述改动。
`git apply --check` 通过（当前仓库 HEAD 的 PA22 文件内容仍与 `39806dcc` 一致，
sha256 `5de794d6…3395`；HEAD 号在本波期间被他 lane 推进到 `8e09ca2c`，未触及 PA22）。

## 3. 纪律与仓库状态

- 施工全部在 `/tmp/pa22-giant-w2/`；主仓 `lean/Kepler/Text/PackingAuto22.lean`
  零改动（`git status` 仅既有的 `docs/priority-queue.md`，非本 lane 产物）。
- 未跑 `lake build` / `auto_gate.sh` / 官方地图仪器；仅 standalone
  `nice -n 19 lake env lean`（并发 1），全程未写主仓 `.lake`。
- 陈述逐字冻结；新增 helper 全 `private` 且 `p22w2_` 前缀；未新增 import。
- 每件验收：独立编译 + `#print axioms` 恰标准三（见 `logs/axioms_w2.log`）。

## 4. 剩余 22 条与下一波建议

- **GOTCJAH 链 5**：`EUSOTYP_general`、`EUSOTYP2_general`、`gotcjah_sol_half`、
  `gotcjah_sol_lemma`、`GOTCJAH`（独立专项；注意 `EUSOTYP_simple` 仍是 DEF-FIX sorry）。
- **面/边计数 5**：`BIJ_FACET2_EDGE`、`polyhedron_3_facets`、`facet_3_facets`、
  `polyhedron_edge_sum`、`EXISTS_M_POLYHEDRON`——w2 后地基齐了（见下）。
- **YSSKQOY 3**：`YSSKQOY_VECTOR`、`YSSKQOY_VECTOR2`、`YSSKQOY_VECTOR2_ALT`
  （跨 PA18 lane）。
- **桩阻塞 8**（w4，先换桩）：`regular_spherical_polygon_area_asnFnhk`、
  `vol_solid_triangle_ortho`、`PACK_INEQ_DEF_A_797`、`BIJ_FACET_HYPERFACE`、
  `POLYHEDRON_CONFORMING_FAN`、`EDGE_PAIR_pr23`、`HYPERFACE_EXISTS`、
  `BIJ_DART_POLYEDGE`。
- **fan lane 1**：`POLYHEDRON_FACET_SUM_4Pi`。

最优下一波（w3-A）：**`BIJ_FACET2_EDGE` 先做**（现可直接用 `SEGMENT_EDGE_ONTO` +
`FACET_OF_POLYHEDRON_EXPLICIT_ALT` + 已绿 `EDGE_OF_FACET_OF/EDGE_OF_FACET_EDGE`）→
`polyhedron_3_facets` → `facet_3_facets` → `polyhedron_edge_sum`（直接消费
`polyhedron_sum_sum_edge`）→ 视 YSSKQOY 进度接 `EXISTS_M_POLYHEDRON`。
详细配方见 `workorder.md` §1。

## 5. 产物路径

`~/c17_backup/lane_snapshots/pa22-giant-w2/`

- `Work.lean`（sha256 `e7d7ce91bbaf97d38dd8679545bbb89b1450f571b60dc81bb7a58c019a081542`）
- `kit.diff`（sha256 `068b83587ce682beec38d1b3a0e1b954f45a1e2c59b9347cfde53b802cbf93fb`；
  在基线文件上 `git apply --check` 通过）
- `inventory.tsv`（29 行；行号与状态已按 w2 后更新）
- `workorder.md`（w3/w4 更新版）
- `DELIVERY.md`、`Evidence.md`
- `logs/compile_baseline.log`（基线 Work.lean，EXIT:0，1:33）
- `logs/compile_w2a.log`（最终 Work.lean，EXIT:0，1:33）
- `logs/axioms_w2.log`（最终 + `#print axioms` 五条，EXIT:0）
- `logs/sorry_warnings.txt`（25 条 `sorry` 代码行 = 22 own + 3 DEF-FIX）
