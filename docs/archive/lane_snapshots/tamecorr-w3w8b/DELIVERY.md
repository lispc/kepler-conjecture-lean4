# DELIVERY — tamecorr-w3w8b（G5 两件）

**结论：2/2 DONE（+2 辅助），0 GAP。**
新文件 `lean/Kepler/Text/TameCorrG5.lean`，**162 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 4.56 s；
两件 axioms = 标准三（辅助两件 `[propext, Quot.sound]`）；环自检 unknown identifier；
`-o …/TameCorrG5.olean` 已建并回灌。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrG5.lean
git add -N lean/Kepler/Text/TameCorrG5.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrG5.lean
```
纯新增；未改既有文件；未触碰其他车道 dirty 面（`M T11Proofs.lean` + staged shards）。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（168 行，reverse-check OK） |
| `TameCorrG5.lean` | 新文件副本（162 行） |
| `Evidence.md` | 2 件对照 + axioms + 环自检 + 证明路线 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/g5_axioms_probe.log` | olean-import 探针：4 件 axioms + 4 条 `#check` + 环自检 |
| `logs/g5_probe.lean` | 探针源 |

## 逐件状态

**DONE 2/2**：`tame11Correspondence`（HOL :757）、`tame12oCorrespondence`（HOL :813）。
**辅助 DONE 2**：`exists_face_of_mem_elements`、`exists_exceptional_face`。
axioms：主件两件 = 标准三；辅助两件 = `[propext, Quot.sound]`。

## G8 总装（HOL :1360 `tame13a_correspondence`）最后一公里清单

对 HOL :1360–:1473 的引用面逐条扫描（`List_hypermap.*`/`Seq*`），**只缺 2 件 + 1 def**：

| # | 缺件 | 来源 | 估行数 |
|---:|---|---|---:|
| 1 | `facesOfList`（`MAP set_of_list (list_of_faces L)`） | list_hypermap-compiled.hl:26 | 3 |
| 2 | `uniq_faces_of_list`（`good_list L ⇒ uniq (L.map listPairs)`） | list_hypermap-compiled.hl:863 | 20–25 |
| 3 | `face_set_eq_list`（`faceSet H = set_of_list (faces_of_list L)`） | list_hypermap.vhl:1090 族 | 35–45 |

合计 **~60–75 行**，建议新叶 `TameCorrFaceSet.lean`（import `TameCorrG5`）：
- #2 走 W3-W2 `goodListNodup` 内部的同路线（`uniqFlatten` + `listPairs_ne_nil`，重落）；
- #3 走 `faceOfList` + `memFaceLemma`（→ 向）+ `dartOf` 证人（← 向）。

其余 G8 依赖**全部已落地**（逐项已核）：
`tame_13_a_floor_tame_13_a`（W3-W1）、`sumn_nsum`/`BIJ_NSUM`/`uniq_facesAt_list`
（W3-W1/W3-W2）、`admissible1/2/3_list`+`tame13a_list`（W3-W2）、
`mem_face_lemma`/`card_face_of_list`/`face_of_list`（W3-W4）、
`set_of_n_meeting_node`（W3-W6）、`card_set_of_n_meeting_node`（W3-W6）/
`_pqr`（W3-W7）、`type_of_node_vertextype`（W3-W7）、
`dart_of`/`dart_of_card_node`/`dart_of_card_face`（W3-W5a/W3-W8a）、
`elements_of_list`/`list_of_dart(s)`/`list_of_faces`（TameLp/本地 def）。

## 下一波起手点

1. **W3-W9a（`TameCorrFaceSet.lean`，~60–75 行）**：上表三件。
2. **W3-W9b（`TameCorrG8.lean`，估 250–320 行）**：`tame13a_correspondence`（HOL :1360）。
   结构：`tame_13a_floor (hypermap_of_list L)` ⇒ 取 `w`；定义
   `w' = w ∘ (fun f => {d | d ∈ listPairs f})`，逐槽证 `admissible1/2/3_list w' L`
   （adm1 用 `mem_face_lemma`+`card/face_of_list`；adm2/3 用
   `dartOf` + `card_set_of_n_meeting_node_pqr` + `sumn_nsum` + `BIJ_NSUM` +
   `set_of_n_meeting_node`），总计 `sumn (map w' L) < squanderTarget` 用
   `face_set_eq_list` + `sumn_nsum`。
3. **W3-W10**：`tame_correspondence1`（:1473）→ 主定理接线（Assembly 侧）。
