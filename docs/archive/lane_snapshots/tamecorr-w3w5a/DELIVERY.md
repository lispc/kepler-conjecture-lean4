# DELIVERY — tamecorr-w3w5a（node 引擎 + dart_of + G1 第二件）

**结论：11/11 DONE，0 GAP。G1 两件全清。**
新文件 `lean/Kepler/Text/TameCorrNode.lean`，**377 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 5.06 s；
11 件 `#print axioms` 全 ⊆ 标准三；环自检 unknown identifier；
**已带 `-o …/TameCorrNode.olean` 编译并回灌验证**。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrNode.lean
git add -N lean/Kepler/Text/TameCorrNode.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrNode.lean
```
纯新增；未改 Card/G3/List/Floor。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（383 行，reverse-check OK） |
| `TameCorrNode.lean` | 新文件副本（377 行） |
| `Evidence.md` | 11 件对照 + axioms + 环自检 + olean 回灌 + 证明路线 + 注记 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/node_axioms_probe.log` | olean-import 探针：11 件 axioms + 12 条 `#check` + 环自检 |
| `logs/node_probe.lean` | 探针源 |

## 逐件状态

**node 引擎（6 件 DONE）**：`fst_nList_eq`、`nList_mem_darts`、
`nodeMap_pow_invariant`、`memNode_forward`、`memNode_backward`、
`memHypermapOfListNode`（HOL `MEM_hypermap_of_list_node`，tame_list.hl:4399 同型）。
**dart_of（4 件 DONE）**：`dartOf := (v, nextEl f v)` + `dartOf_fst`、
`dartOf_mem_listPairs`、`dartOf_mem_listOfDarts`、`findFaceDarts_dartOf`
（HOL `dart_of`/`dart_of_find_face` 规格）。
**G1 第二件 DONE**：`tame10Correspondence`（WMLNYMD.hl:107）。
G1 第一件 `tame9aCorrespondence` 已在 W3-W4 落库 ⇒ **G1 全清**。

## 下一波（G4 `set_of_n_meeting_node`，HOL :594）起手点

前置已全部就位：
- `TameCorrCard.cardFaceOfList` / `memFaceLemma` / `faceOfList`（W3-W4）；
- `TameCorrNode.memHypermapOfListNode`（node 角色）+ `dartOf`/`findFaceDarts_dartOf`
  （面内 dart 构造）+ `dartOf_mem_listOfDarts`；
- `TameCorrFloor.BIJ` / `nsum`（W3-W1）；
- `facesAtList`（TameCorrFloor）+ `TameCorrList` 的 `*_list` defs。

建议新文件 `TameCorrG4.lean`（`import Kepler.Text.TameCorrNode`）：
1. `setOfNMeetingNode`（HOL :594）——
   `BIJ (fun f => {d | d ∈ listPairs f})
     {f | f ∈ (facesAtList L x.1).filter (fun f => P f.length)}
     {F | ∃ y ∈ darts, F = face y ∧ P (face y).ncard ∧ y ∈ node x}`。
   证体所需助手仅剩：`listPairs` 单射（`(listPairs l).map Prod.fst = l` 可给，
   用 W3-W5a 的逐下标引擎）与 `mem_list_pairs_exists`（`dartOf` 直接给证人）。
2. 随后 `card_set_of_n_meeting_node`（:691）、`_pqr`（:722）、
   `type_of_node_vertextype`（:745）→ G5 两件（:757/:813）→ G8 总装。
3. 可选：把 `listPairs` 单射与 `fstListPairs` 作为独立小件先落，供 G4/G8 复用。
