# PA22-GIANT w1 交付（`pa22-giant-w1`）

## 一句话结论

在基线 HEAD `48b582fe` 上完成 PA22（`lean/Kepler/Text/PackingAuto22.lean`）29 条
own-sorry 的声明级清点，并**闭合并落库 3 件**：`CONE0_SUBSET_WEDGE`、`CONE0_FCHANGED`、
`FCHANGED_MEASURABLE`——三件公理面均恰为 `[propext, Classical.choice, Quot.sound]`
（无 `sorryAx`）。PA22 own-sorry 29 → **26**。其余 26 条按依赖/桩状态分为 w2/w3/w4，
工单与 8 个「桩下为假」的阻断件清单见 `workorder.md`。

## 1. 闭件清单（3）

| # | 声明 | Work.lean 行 | 证明要点 | 公理面 |
|---|---|---|---|---|
| 1 | `CONE0_SUBSET_WEDGE` | :8899 | `wedge_eq_affGt` + 新私件 `p22w1_affGt_subset_union`（`{0}∪{v,u,w} = {0,v}∪{u,w}`，`affGt {0}{v,u,w} ⊆ affGt {0,v}{u,w}`） | propext, Classical.choice, Quot.sound |
| 2 | `CONE0_FCHANGED` | :8627 | `CONE0_FCHANGED_AFF_GT`（已绿）+ `convexHull s ⊆ f` + `affDim f = 2 = affDim s` ⇒ `affineSpan` 相等 + `mem_rint_iff` 把 `rint(convexHull s) ⊆ rint f` 落地；`0 ∉ f` 用 `faceOf_disjoint_interior` | propext, Classical.choice, Quot.sound |
| 3 | `FCHANGED_MEASURABLE` | :7880 | `FACET_OF_POLYHEDRON` 给 `f = P ∩ {a·x=b}`、`b>0`；把 `fchanged f` 写成 `{x | 0<a·x ∧ (b/(a·x))•x ∈ rint f}`，用 `isOpen_induced_iff` + `ContinuousOn.isOpen_inter_preimage` 证**开集**（强于可测） | propext, Classical.choice, Quot.sound |

新增私件（均 `private`，`p22w1_` 前缀，全库无撞名）：

- `p22w1_facet_affDim_2`（:7863）：`FACET_AFF_DIM_2` 的前置副本（原声明在文件后段，
  `FCHANGED_MEASURABLE` 在其之前，不能前向引用）。
- `p22w1_affGt_subset_union`（:8885）：`affGt` 的并集改写引理；处理了
  `Set.Finite` 依赖 `toFinset` 的 cast（`Finset.coe_inj` + `coe_toFinset`）。

## 2. 计数

| 指标 | 基线 | w1 后 |
|---|---|---|
| 文件 sha256 | `b748c579…39f3` | Work.lean `5de794d6…3395` |
| 行数 | 10,720 | 10,939 |
| own-sorry（29 条清单） | 29 | **26** |
| 文件内 `^  sorry` 代码行 | 32（29 own + 3 DEF-FIX） | 29（26 own + 3 DEF-FIX） |
| import 数 | 12 | 12（零新增） |
| 新增公理 | — | 0（三件均为标准三） |

diff 删除面：恰好 3 行 `  sorry`（`FCHANGED_MEASURABLE`、`CONE0_FCHANGED`、
`CONE0_SUBSET_WEDGE`），无其它删除、无 docstring 篡改。
`kit.diff` 在 HEAD `48b582fe` 上 `git apply --check` 通过。

## 3. 29 条清点摘要（完整表见 `inventory.tsv`）

- **w1 已闭（3）**：`FCHANGED_MEASURABLE`、`CONE0_FCHANGED`、`CONE0_SUBSET_WEDGE`。
- **w2 首选（4，建议顺序）**：
  1. `polyhedron_sum_sum_edge`（:9659，~80 行）——纯双计数，`FINITE_POLYHEDRON_FACETS` +
     切片有限性，无桩依赖，风险最低。
  2. `SEGMENT_EDGE_ONTO`（:9587，~120 行）——bounded 1D face = segment；
     有界性反证 + `affDim` 维数论证。
  3. `FACET_OF_POLYHEDRON_EXPLICIT_ALT`（:9772，~150 行）——把 `hstrict` 转成
     `minrep` 的 `hmin`，再套已真证的 `Polytope.FACET_OF_POLYHEDRON_EXPLICIT`。
  4. `ARG_ORDER`（:7177，~180 行）——`holArg` 极坐标分情况（非单调坑）。
- **w3（17）**：GOTCJAH 链 5 件（EUSOTYP_general/EUSOTYP2_general/gotcjah_sol_half/
  gotcjah_sol_lemma/GOTCJAH）、`BIJ_FACET2_EDGE`、`polyhedron_3_facets`、
  `facet_3_facets`、`polyhedron_edge_sum`、`EXISTS_M_POLYHEDRON`、`YSSKQOY_VECTOR`
  （跨 PA18 lane，PA18 `YSSKQOY` 与 `arc_derivative*` 仍 sorry）、`YSSKQOY_VECTOR2`、
  `YSSKQOY_VECTOR2_ALT`。
- **桩阻塞（8 件，当前桩下为假，不计入"难证"）**：
  `regular_spherical_polygon_area_asnFnhk`（`asnFnhkP22=0`）、
  `vol_solid_triangle_ortho`（`volSolidTriangleP22=0`）、
  `PACK_INEQ_DEF_A_797`（`arclength22=0`）、
  `BIJ_FACET_HYPERFACE`、`POLYHEDRON_CONFORMING_FAN`、`EDGE_PAIR_pr23`、
  `HYPERFACE_EXISTS`、`BIJ_DART_POLYEDGE`（hypermap/vertices/edges/eFan 桩）。
  另 `POLYHEDRON_FACET_SUM_4Pi` 非假但依赖未接线的 fan lane。
- **vacuous 判定**：29 条中**没有**"只消费 True/空集"的真 vacuous 件；
  上述 8 件是 **false-under-stub**（比 vacuous 更硬），必须"先换桩、后补真语义"。

## 4. w2 建议

按 `workorder.md` 的四件顺序执行；每件给到了可用件、tactic 骨架、失败点。关键提醒：

- `ARG_ORDER` 的 `holArg` 在 `[0,2π)`，不可直接与 `Complex.arg` 比较；先建
  `p22w2_holArg_div`（`z2/z1` 的 holArg 分情况公式）。
- `polyhedron_sum_sum_edge` 若 `Set.ncard_biUnion` 不可用，退回
  `Finset.card_biUnion` + `Set.ncard_eq_toFinset_card'`；切片有限性必须用
  "bounded facet"（`f ⊆ P` + `hb`）。
- `SEGMENT_EDGE_ONTO` 不要用 `edgeOf_segment_iff` 反推；必须走
  "e ⊆ affSpan{a,b} + 有界性排除 t∉[0,1]"。
- `FACET_OF_POLYHEDRON_EXPLICIT_ALT` 的 `hmin` 从 `hstrict` 构造；注意
  `⋂ v ∈ V` 与 `⋂₀ (V.image …)` 的转换。

## 5. 纪律与仓库状态

- 施工全部在 `/tmp/pa22-giant-w1/`；主仓 tracked 文件未由本 lane 修改。
  主仓当前存在**既有**改动 `lean/Kepler/Text/LocalAuto14.lean`（738 插入，早于本 lane，
  非本 lane 产物，未触碰）。
- 未运行 `lake build` / `auto_gate.sh` / 官方地图仪器；仅 standalone
  `nice -n 19 lake env lean`（并发 1）。
- 未新增 import；未改陈述；新增 helper 均 `private` 且前缀 `p22w1_`。

## 6. 产物路径

`~/c17_backup/lane_snapshots/pa22-giant-w1/`

- `Work.lean`（sha256 `5de794d608afd2d2399323eb8c776c2505f6d80190d87d3a1c7c6bcb11013395`）
- `kit.diff`（sha256 `b20aa9f741e19a187605e397b4bcf9b35f1eacac4725cf5f31416dee012b048f`；
  `git apply --check` 通过）
- `inventory.tsv`（29 行）
- `workorder.md`（w2/w3/w4 + 桩阻塞前置）
- `DELIVERY.md`、`Evidence.md`
- `logs/compile_w1d.log`（最终编译，EXIT:0）、`logs/axioms.txt`、
  `logs/sorry_warnings.txt`、`logs/compile_w1{,b}.log`（中间轮）
