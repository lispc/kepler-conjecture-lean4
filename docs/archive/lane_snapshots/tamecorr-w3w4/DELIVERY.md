# DELIVERY — tamecorr-w3w4

**结论：笔 1 完成（List_hypermap 缺口 4/4 DONE + 顺带关闭 G1 第一件）；笔 2 判 GAP（前置缺件，未强撑）。**
新文件 `lean/Kepler/Text/TameCorrCard.lean`，**259 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**（wall 4.9–7.0 s）；
6 件 `#print axioms` 全 ⊆ 标准三（`memFaceLemma` 仅 `[propext, Quot.sound]`）；
环自检 unknown identifier；**已带 `-o …/TameCorrCard.olean` 编译并回灌验证**。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrCard.lean
git add -N lean/Kepler/Text/TameCorrCard.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrCard.lean
```
纯新增；未改 TameCorrList/G3/Floor。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（265 行，reverse-check OK） |
| `TameCorrCard.lean` | 新文件副本（259 行） |
| `Evidence.md` | 6 件对照表 + axioms + 环自检 + olean 回灌 + 证明路线 + GAP 明细 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/card_axioms_probe.log` | olean-import 探针：6 件 axioms + 6 条 `#check` + 环自检 |
| `logs/card_probe.lean` | 探针源 |

## 逐件状态

**DONE（笔 1，4 件）**：`faceOrbitSubset`（⊆）、`faceTableSubset`（⊇）、
`faceOfList`（HOL `face_of_list` :1063）、`memFaceLemma`（:596）、
`cardFaceOfList`（:1081）。
**顺带 DONE（G1 第一件）**：`tame9aCorrespondence`（WMLNYMD.hl:42）——
`cardFaceOfList` + `findFaceDarts_eq_of_mem` + `la7_length_listPairs` 三行链。
**G1 第二件**：`tame10_correspondence` **仍 GAP**（需 `good_list_nodes_condition`）。
**笔 2（G4 `set_of_n_meeting_node`）**：**GAP**——缺 `MEM_hypermap_of_list_node`
（node 轨道引擎 `fstNodeOrbit`/`nodeSup`）、`dart_of`/`dart_of_find_face`/
`face_hypermap_of_list_explicit`、`list_pairs` 单射/成员助手；按“前置不顺只交笔 1”未开工。

## 下一波起手点

1. **W3-W5a（node 引擎叶，`TameCorrNode.lean`，import `TameCorrCard`）**：
   目标 `memHypermapOfListNode`（HOL `tame_list.hl:4399`）：
   - ⊆ 向：`nodeMap` 幂保 `FST`（`nList = eList ∘ prevEl ∘ findFace`，`FST (nList d) = FST d`）
     + 幂保持 ∈ `listOfDarts`；
   - ⊇ 向：`GoodListNodesTl L hL`（`nodeSet = nodesOfListSet L`）给同 `FST` dart
     属于 `nodeSet`，再经轨道传递（`orbitMap_eq_of_mem`）合并。
   前置全部 Assembly-free：`nodeMap_hypermapOfList`、`nList`、`findFaceDarts_*`、
   `GoodListNodesTl`（TameLp:5278）。
2. **W3-W5b（G4 首件）**：补 `dart_of L f v`（可定义为 `(v, nextEl f v)`，
   需 `dartOf_mem_listPairs` 与 `faceOfFindFace` 两小件）后做
   `set_of_n_meeting_node`（HOL :594）；`BIJ` 载体用 `TameCorrFloor.BIJ`。
3. **G1 第二件**：`good_list_nodes_condition`（节点计数桥：`listOfElements.length =
   countVertices`；`nodesOfListSet` 的 ncard = 该长度），可与 W3-W5a 并行。
4. 之后 G4 余三件（`card_set_of_n_meeting_node` :691、`_pqr` :722、
   `type_of_node_vertextype` :745）→ G5 两件（:757/:813）→ G8 总装。
