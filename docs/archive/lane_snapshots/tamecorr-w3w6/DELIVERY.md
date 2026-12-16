# DELIVERY — tamecorr-w3w6（G4 首件 + 两助手；续件 card 已落）

**结论：6/6 DONE，0 GAP。** G4 首件 `set_of_n_meeting_node` 落地，续件
`card_set_of_n_meeting_node` 也已落（208 行，≤450 限额）。
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 4.77 s；
6 件 `#print axioms` 全 ⊆ 标准三；环自检 unknown identifier；`-o …/TameCorrG4.olean` 已建并回灌验证。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrG4.lean
git add -N lean/Kepler/Text/TameCorrG4.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrG4.lean
```
纯新增；未改 Node/Card/G3/List/Floor。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（214 行，reverse-check OK） |
| `TameCorrG4.lean` | 新文件副本（208 行） |
| `Evidence.md` | 6 件对照 + axioms + 环自检 + olean 回灌 + 证明路线 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/g4_axioms_probe.log` | olean-import 探针：6 件 axioms + 6 条 `#check` + 环自检 |
| `logs/g4_probe.lean` | 探针源 |

## 逐件状态

**两助手 DONE**：`listPairs_fst`（`(listPairs l).map Prod.fst = l`）、
`mem_list_pairs_exists`（`dartOf` 证人）；另落 `fst_mem_of_mem_listPairs`、
`mem_facesAtList` 两个辅助。
**G4 首件 DONE**：`setOfNMeetingNode`（HOL :594，BIJ 三合取全证）。
**续件 DONE**：`cardSetOfNMeetingNode`（HOL :691，BIJ 基数形式）。

axioms：`listPairs_fst`/`fst_mem_of_mem_listPairs`/`mem_facesAtList` =
`[propext, Quot.sound]`；`mem_list_pairs_exists`/`setOfNMeetingNode`/
`cardSetOfNMeetingNode` = 标准三。

## G4 剩余两件的前置

**已全部就位**：
- `cardSetOfNMeetingNode` 的三实例（P = 三角形/四边形/例外）——本波；
- `TameLp.typeOfNode`（`type_of_node` 定义）+ `TameCorrList`
  `triListTri`/`quadListQuad`/`exceptListExcept`/`vertextypeListVertextype`（W3-W2）；
- `TameCorrNode.memHypermapOfListNode` + `dartOf` 族 + `TameCorrCard.cardFaceOfList`；
- `TameCorrFloor.nsum`/`BIJ`。
⇒ `card_set_of_n_meeting_node_pqr`（:722）与 `type_of_node_vertextype`（:745）
可在下一波直接施工（估 120–200 行）。

## 下一波起手点

1. **W3-W7（G4 收尾，新叶 `TameCorrG4b.lean`，import `TameCorrG4`）**：
   `card_set_of_n_meeting_node_pqr`（HOL :722：三角/四边/例外三实例）+
   `type_of_node_vertextype`（:745：`typeOfNode (hypermapOfList L) x =
   vertextypeList L x.1`，用 `_pqr` + `ncard` 桥）。
2. **W3-W8（G5 两件，`TameCorrG5.lean`）**：`tame11_correspondence`（:757）+
   `tame12o_correspondence`（:813），吃 G4 的 `set/card/type` + G2 的
   `tame11aGoodGraph`/`tame11bListTame11b`/`tame12oListTame12o`（W3-W2 已落）。
3. **W3-W9（G8 总装）**：`tame13a_correspondence`（:1360）——前置
   `nsum/BIJNSUM/sumnNsum/uniqFacesAtList/wtFloor/adm*Floor`（W3-W1..W3-W3）+ G4/G5。
4. `tame_correspondence1`/`tame_correspondence_iso` 收口仍需 `Adm3` 已修后的
   Assembly 侧接线（非本车道）。
