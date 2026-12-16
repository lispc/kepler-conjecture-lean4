# DELIVERY — `pa22-poly-w3`（W3 止损交班：`CFYXFTY1` 仅前向半）

基线（clone 时）HEAD `9638ea58`；交付时主仓 HEAD 已前移至 `538f7e54`
（其他车道落库）。`git diff 9638ea58 538f7e54 -- lean/Kepler/Text/PackingAuto22.lean`
为空（PA22 逐字节未变），patch 以 clone 时 HEAD 的 PA22 为基准、对当前工作树
`git apply --check` 通过。工作副本 = `git show HEAD:lean/Kepler/Text/PackingAuto22.lean`
复制到 `/tmp/pa22poly3/`；主仓 tracked 零改动。实测
`lake env lean`：**RC=0 / 0 error / 10 条 `declaration uses sorry`（与基线同）**。

## 1. 一句话

W3-a 的目标式 `edges f1 = {{pr2 e, pr3 e} | e ∈ f}` 拆成两包含：
- **(a) `{{pr2 e, pr3 e} | e ∈ f} ⊆ edges f1`：已证**（新私件 `p22_dartFst_mem_facet`
  + `p22_dartEdge_mem_edges`，标准三；不依赖 HOL 的 `CONVEX_OPEN_AFF_GT_FACE`/
  `EDGES0_SUBSET_FAN` 链）。
- **(b) `edges f1 ⊆ {{pr2 e, pr3 e} | e ∈ f}`：未证，本轮结构性受阻**（缺口见 §4）。

因此 `BIJ_EDGES_DART_FACE`、#8 `BIJ_DART_POLYEDGE`、#9 `polyhedron_edge_sum`
**均未闭**；`DF_SORRY_NET = 0`（未达 −2 目标，如实报）。

## 2. 本笔新增（patch.diff，+361/−0，仅 `lean/Kepler/Text/PackingAuto22.lean`）

`section P22W3`（局部 `open Filter` + `open scoped Topology`，不污染文件其余部分）
内两条 `private` 件，插在 `BIJ_EDGES_DART_FACE` 之前：

- **`p22_dartFst_mem_facet`**：`hb hp hi`、`f ∈ faceSet`、`FacetOf f1 p`、
  `fchanged f1 = dartsetLeadsIntoFan f`、`d ∈ f` ⇒ `d.1 ∈ f1`。
  证法：`DARTSET_LEADS_INTO_FAN` + `dartLeadsInto_spec` +
  `rw_dart_is_image_set_spherical_coordinate`，沿 `ψ→0⁺` 的显式球坐标点列
  （半径 `‖d.1‖`、方位 `azimFan/2`）得 `d.1 ∈ closure (fchanged f1)`；
  再用 `f1` 紧、`0 ∉ f1` 截断锥 `K = [0,T]•f1`（`T=(‖d.1‖+1)/δ`）取极限
  `d.1 = t•y`（`y ∈ f1`），按 `t ⋚ 1` 三分：`t<1` ⇒ `d.1 ∈ interior p`
  与极点性矛盾（`mem_extremePoints`）；`t>1` ⇒ `y ∈ openSegment 0 d.1`
  经 face 性质给 `0 ∈ f1`，与 `faceOf_disjoint_interior` 矛盾；`t=1` 收口。
- **`p22_dartEdge_mem_edges`**：同假设 ⇒ `({d.1,d.2} : Set V3) ∈ edges f1`。
  证法：对 `faceMap d ∈ f` 用上件得 `d.2 ∈ f1`（`faceMap = fFanPair`，
  `(v,w) ↦ (w,·)`）；线段凸包含于 `f1`，`faceOf_face` 把它提升为 `f1` 的面，
  `edgeOf` 的 `affDim=1` 来自 `{d.1,d.2} ∈ edges p`；展开 `edges` 收口。

`#print axioms` 实测（probe 同名件，`logs/axioms_probe.log`）：
两件均 `[propext, Classical.choice, Quot.sound]`。

## 3. sorry 逐行（改前 / 改后）

改前（HEAD）：`insert_v`@2072、`vol_solid_triangle_ortho`@6769、
`BIJ_EDGES_DART_FACE`@13182、`BIJ_DART_POLYEDGE`@13616、
`polyhedron_edge_sum`@13698、`EXISTS_M_POLYHEDRON`@13968、
`PACK_INEQ_DEF_A_797`@14698、`YSSKQOY_VECTOR2`@14705、
`YSSKQOY_VECTOR2_ALT`@14712、`POLYHEDRON_FACET_SUM_4Pi`@15054。

改后：同 10 条，行号整体 +361：2072 / 6769 / 13543 / 13977 / 14059 / 14329 /
15059 / 15066 / 15073 / 15415。**`DF_SORRY_NET = 0`（新增 0、删除 0）。**

## 4. 缺口（下波起手点，按可行性排序）

反向 (b) 的核心是「**3-多面体的一条棱至多属于 2 个 facet**」（等价于 edge cone
处 fan 的局部两侧性）。全树无此件（`grep` 无 2-facets-per-edge、无
`EDGES0_FAN`/`EDGES0_SUBSET_FAN` 移植）。两条路线：

1. **横截 2-平面（推荐，纯凸几何）**：取 `m ∈ relint e`、过 `m` 的 2 维平面 `Q`
   横截 `aff e` 且不落入任何含 `e` 的 facet 平面（含 `e` 的 facet 有限）。
   `f_i ∩ Q` 是 `p ∩ Q` 的 1 维面且 `m` 在其相对内部，`faceOf_eq`
   （`Polytope.lean:415`）迫使 `f_1∩Q = f_2∩Q`；而 facet 极大性给
   `f_1 ∩ f_2 = e`，故 `f_1∩f_2∩Q = {m}`，与 1 维矛盾 ⇒ 至多 2 个。
2. **H-表示本质性**：`conformingHalfSpaceFan` 给
   `U = ⋂_{y∈f} affGt {0,y.1,y.2} {(f1Fan y).2}`；由 `p22_dartEdge_mem_edges`
   每个边界平面都是 `f1` 某条棱的 span；`cone(f1)` 是其所有棱半空间之交且
   每条棱本质 ⇒ 该表示必须用满 `edges f1`（需补 `affGt` 的边界/闭包引理）。

配套（两路线共用）：`g1 ≠ g1'`——两个 orientation `(v,w)`、`(w,v)` 必在不同
face：若同 face，则 `faceMap (w,v) = (w, σ_w⁻¹ v)` 与 `(w,v)` 同属
`node (w,v)`，`SRPRNPL` 的 `Simple`（`Hypermap.Simple.apply`）迫使
`σ_w⁻¹ v = v`，与 `hcard` 的 `ncard > 1` 矛盾；再用 `WBLARHH_BIJ` 单射把
facet 锁定。随后：
`BIJ_EDGES_DART_FACE`（用 (b) 造满射 + `INJ_EDGES_FACE_pr23` 造单射）；
#8 直接照 HOL `PREIMAGE_BIJ`（PA22:12789 已在树）用
`BIJ_EDGES_DART_FACE` ∘ `BIJ_FACET2_EDGE`（已证）+ `FCHANGED_ONE_TO_ONE`、
`AMHFNXP_BIJ`、`HYPERFACE_EXISTS` 装配；
#9 用 `polyhedron_sum_sum_edge`（已证）+ `BIJ_DART_POLYEDGE` +
`POLYHEDRON_TGJISOK`（已证）+ `hn : 2 ≤ n` 算术收口（估 ~60 行）。

## 5. 产物

`patch.diff`（`git apply --check` OK）、`Evidence.md`、`logs/`、
`gate-PackingAuto22-w3.md`（§2.1 围栏 = patch 正文，无 `---`/`+++`/`diff --git`）。

## 6. 下一波（#14/#10/#13）起手点

- **#14 `POLYHEDRON_FACET_SUM_4Pi`（~50 行，推荐）**：不依赖 #8 的反向缺口；
  HOL 证路 = `POLYHEDRON_FAN` + `POLYHEDRON_CONFORMING_FAN` + `AMHFNXP_BIJ` +
  `SUM_SOL_IN_FACE_SET_EQ_4PI`（ConformingAuto6.lean:735，已在 import 闭包内）；
  PA22:15035 附近的 `sorry` 可直接按此装配（`conformingFanOfPolyhedronP22` 已在树）。
- **#10 `EXISTS_M_POLYHEDRON`（~400，NEEDS-MATH）**：吃 YSSKQOY 银行，仍需
  `YSSKQOY_VECTOR2(_ALT)` 与 `PACK_INEQ_DEF_A_797` 的 `arclength` 落地，最后做。
- **#13 `YSSKQOY_VECTOR2_ALT`（~30）**：等 #12 `YSSKQOY_VECTOR2`；`#13` 唯一
  消费者是 `XULJEPR_full:15105`，与 #8 的反向缺口无耦合。
