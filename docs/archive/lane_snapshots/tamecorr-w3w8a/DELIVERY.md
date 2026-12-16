# DELIVERY — tamecorr-w3w8a（`dart_of_node` BIJ + 两件卡数）

**结论：3/3 目标 DONE（+1 辅助），0 GAP。G5 两件前置现已全齐。**
新文件 `lean/Kepler/Text/TameCorrNodeCard.lean`，**251 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 4.76 s；
4 件 `#print axioms` 全 = 标准三；环自检 unknown identifier；
`-o …/TameCorrNodeCard.olean` 已建并回灌。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrNodeCard.lean
git add -N lean/Kepler/Text/TameCorrNodeCard.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrNodeCard.lean
```
纯新增；未改既有文件。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（257 行，reverse-check OK） |
| `TameCorrNodeCard.lean` | 新文件副本（251 行） |
| `Evidence.md` | 4 件对照 + axioms + 环自检 + 证明路线 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/nc_axioms_probe.log` | olean-import 探针：4 件 axioms + 4 条 `#check` + 环自检 |
| `logs/nc_probe.lean` | 探针源 |

## 逐件状态

**DONE 3/3**：`dartOfNode`（HOL `dart_of_node`）、`dartOfCardNode`
（HOL `dart_of_card_node`，tame_list.hl:8199）、`dartOfCardFace`
（HOL `dart_of_card_face`，:8083）；另落辅助 `dartOf_eq_of_mem_of_fst`。
axioms：4/4 = `[propext, Classical.choice, Quot.sound]`。

## G5 两件前置判定

**全齐**：
- `tame11_correspondence`（:757）：`good_list`/`good_list_nodes`/`all uniq` +
  `tame_11a/11b/12o` 前提 → 本波 `dartOfCardNode` + `dartOfCardFace` +
  `darts_hypermapOfList`（TameLp）+ `dartOf` 族，全部就位；
- `tame12o_correspondence`（:813）：本波 `dartOfCardFace` +
  W3-W7 `typeOfNodeVertextype` + `exceptList`/`vertextypeList` 桥
  （W3-W2 `exceptListExcept`/`vertextypeListVertextype`）。

## G8 总装（:1360）起手点

G8 `tame13a_correspondence` 依赖扫描（HOL :1360-1473）显示还差 **2 个**
List_hypermap 小件（其余全落地）：

1. **`face_set_eq_list`**（list_hypermap.vhl:1090 族）：
   `faceSet (hypermap_of_list L) = set_of_list (MAP set_of_list (list_of_faces L))`
   —— 可由 W3-W4 `faceOfList` + `memFaceLemma` 直接合成（估 30–40 行）；
2. **`uniq_faces_of_list`**：`good_list L ⇒ uniq (list_of_faces L)`
   （即 `(L.map listPairs).Nodup`）—— W3-W2 `goodListNodup` 内部已用同路线，
   可 20–25 行重落（`uniqFlatten` + `listPairsNeNil`）。

已有：`mem_face_lemma`/`card_face_of_list`/`face_of_list`（W3-W4）、`set_of_n_meeting_node`
（W3-W6）、`card_set_of_n_meeting_node(_pqr)`（W3-W6/W3-W7）、`type_of_node_vertextype`
（W3-W7）、`sumn_nsum`/`BIJ_NSUM`/`uniq_facesAt_list`（W3-W1/W3-W2）、
`admissible1/2/3_list`+`tame13a_list`（W3-W2）、`wt_floor`/`adm*_floor`
（W3-W1）、`tame_13_a_floor_tame_13_a`（W3-W1）。

建议：**W3-W9a** 落上述两件（新叶 `TameCorrFaceSet.lean`，估 50–65 行）；
**W3-W9b** 写 `TameCorrG8.lean` 的 `tame13a_correspondence`（HOL :1360，113 行 HOL，
估 250–320 Lean）。之后 W3-W10 才进 `tame_correspondence1`（:1473）/主定理接线。
