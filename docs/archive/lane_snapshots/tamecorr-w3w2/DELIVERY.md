# DELIVERY — tamecorr-w3w2（W3 第二波）

**结论：15/15 G2 桥 DONE + 11/11 `*_list` def DONE；GAP 2（G1 两件，缺 List_hypermap 前置）。**
新文件 `lean/Kepler/Text/TameCorrList.lean`，**357 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**；
15 件 `#print axioms` = `[propext, Classical.choice, Quot.sound]`；环自检 unknown identifier。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrList.lean
git add -N lean/Kepler/Text/TameCorrList.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrList.lean
```
纯新增文件；无删除面；无既有文件改动。

## import 与环

- `import Kepler.Text.TameCorrFloor`（→ TameLp + Graphs.Tame）+ `import Kepler.Graphs.RelativeCompleteness`（`Graph.fgraph`）。
- **不 import `Kepler.Assembly`**；环自检
  `#check @Kepler.Assembly.the_kepler_conjecture_from_interfaces`
  → `error(lean.unknownIdentifier)`（`logs/axioms_probe.log` 末行）。
- 新增 8 个图侧镜像 def（`GoodGraphV4` 六合取等，body 逐字抄 Assembly §2b）；
  **落库义务**：Assembly 侧接线时补 8 条 `Iff.rfl` 桥（本模块不能 import Assembly）。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD `7c120676` 的新增文件补丁（363 行，reverse-check OK） |
| `TameCorrList.lean` | 新文件副本 |
| `Evidence.md` | 15 件对照表 + 全量 axioms + 环自检 + def 体对照 + GAP 明细 |
| `logs/standalone_lean.log` | standalone 输出（空 = 0 error/0 warning/sorry） |
| `logs/axioms_probe.log` | 15 件 axioms + 环自检 |
| `logs/stmt_probe.log` | 19 个 def 的 `#print` 体 + 15 件 `#check @` |
| `logs/*.lean` | 探针源（模块副本 + 探针） |

## GAP（2 件，未写占位）

- `tame9a_correspondence`（HOL:42）：缺 `List_hypermap.card_face_of_list` +
  `components_hypermap_of_list` + `dart_of`/`listPairs` 面桥。
- `tame10_correspondence`（HOL:107）：缺 `good_list_nodes_condition` +
  `uniq_list_of_elements`（`vertices_set2 = elements_of_list` 的节点计数桥）。

两者都在工单列明的 “List_hypermap 缺口 5–7 件” 内；岛 `TameList56.cardFaceOfList`
在环后不可 import，需自证或等去 Assembly 化后的复用。

## 下一波起手点（W3-W3）

**G3（8 件 prove，HOL :421-:600，估 ~300–450 行）**，可直接吃本波 11 个 def：

1. `admissible1_list_admissible1`（:421）——列表 `admissible1List` ⇒ `Graphs.admissible₁ (w ∘ fst)`；
2. `sumn_rot`（:435）——`sumn (rot n f) = sumn f`（`List.rotate` 求和不变；core 可证）；
3. `sumn_perm_eq`（:446）——`List.Perm → List.sum` 相等；
4. `sumn_facesAt`（:474）——`good_graph_v4` + `v ∈ vertices_set2 ⇒ sumn (map w facesAt_v2) = sumn (map w facesAt)`；
5. `admissible2_list_admissible2`（:492）；
6. `admissible3_list_admissible3`（:521）；
7. `tame13a_list_tame13a_lemma`（:555）；
8. `tame13a_list_tame13a`（:574）。

前置全部就位：`facesAt2List`/`lengthFacesAt`/`exceptListExcept`/`triListTri`/
`quadListQuad`/`vertextypeListVertextype`（本波）+ `GoodGraphV4` 镜像。
之后 W3-W4 = G4+G5（set_of_n/card/type 共 6 件，HOL :594-:760）→ G8
（`tame13a_correspondence`，W3-W1 的 `nsum/BIJNSUM` 已备）。
G1 两件仍等 List_hypermap 缺口（可另立 lane 并行）。
