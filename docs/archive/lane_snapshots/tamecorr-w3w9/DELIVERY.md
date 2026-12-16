# DELIVERY — tamecorr-w3w9（笔 1 FaceSet + 笔 2 G8）

**结论：笔 1 3/3（+1 助手）DONE；笔 2 1/1 DONE；GAP 0。W3 本体证明链已到 `tame_correspondence1` 门口。**
两新文件：`TameCorrFaceSet.lean`（119 行）、`TameCorrG8.lean`（185 行），均
standalone `nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**；
axioms 全 ⊆ 标准三；环自检 unknown identifier；两文件均 `-o` 建 olean 并回灌。

## 落库

```
git apply <本目录>/patch.diff   # 新增 TameCorrFaceSet.lean + TameCorrG8.lean
git add -N lean/Kepler/Text/TameCorrFaceSet.lean lean/Kepler/Text/TameCorrG8.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrFaceSet.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrG8.lean
```
纯新增；未改既有文件；未触碰其他车道 dirty 面。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 两新文件补丁（316 行，reverse-check OK） |
| `TameCorrFaceSet.lean` / `TameCorrG8.lean` | 文件副本 |
| `Evidence.md` | 逐件对照 + axioms + 环自检 + 证明路线 + 偏差论证 |
| `logs/standalone_p1.log` / `_p2.log` | standalone 输出（均 0 字节） |
| `logs/g8_axioms_probe.log` | olean-import 探针：3 件 axioms + 4 条 `#check` + 环自检 |
| `logs/g8_probe.lean` | 探针源 |

## 逐件状态

**笔 1 DONE**：`facesOfList`（def）、`uniqFacesOfList`（`[propext, Quot.sound]`）、
`faceSetEqList`（标准三）；辅助 `listPairs_ne_nil`（已公开）。
**笔 2 DONE**：`tame13aCorrespondence`（HOL :1360，标准三）。
wall：P1 5.15 s、P2 5.99 s。

## W3-W10（`tame_correspondence1`，HOL :1473）起手点

HOL 陈述：`good_graph_v4 g ∧ tame_9a/10/11a/11b/12o/13a (hypermap_of_list (fgraph g))
⇒ tame g`。**全部前置已落地**：

| 依赖 | 落点 |
|---|---|
| `tame9a_correspondence` / `tame10_correspondence` | W3-W4 / W3-W5a |
| `tame11_correspondence` / `tame12o_correspondence` | W3-W8b |
| `tame13a_correspondence` | 本波 |
| `tame11a_good_graph`/`tame11b_list_tame11b`/`tame12o_list_tame12o` | W3-W2 |
| `tame13a_list_tame13a` | W3-W3 |
| `GoodGraphV4` 镜像 + 投影 | W3-W2（`hgg.1`=GoodList、`hgg.2.1 hL`=GoodListNodes、
`hgg.2.2.2.1`=AllUniq、`hgg.2.2.2.2.2`=VerticesSet2Eq） |

建议新叶 `TameCorrG9.lean`（import `TameCorrG8`）：`tameCorrespondence1`
（**估 80–120 行**，纯 glue：六个对应件 + `tame*` Bool= true 与 `Graphs.tame`
六合取的装配；无新数学）。
之后 **W3-W11** 才是主定理 `tame_correspondence_iso`（HOL :1498）：需 Oxaxucs
iso 不变家族 24 件（614 HOL，估 1.0–1.3k Lean）+ `iso_imp_hyp_iso`，并把
`W3` 链接到 `Assembly.tameCorrespondenceIso` 的 `sorry` 位——那是本波之外的
独立大件，建议单独立 lane。
