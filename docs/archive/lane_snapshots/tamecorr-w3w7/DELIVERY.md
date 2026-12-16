# DELIVERY — tamecorr-w3w7（G4 收尾两件）

**结论：2/2 DONE，0 GAP。G4 四件全部落地。**
新文件 `lean/Kepler/Text/TameCorrG4b.lean`，**84 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**；
2 件 axioms = 标准三；环自检 unknown identifier；`-o …/TameCorrG4b.olean` 已建并回灌。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrG4b.lean
git add -N lean/Kepler/Text/TameCorrG4b.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrG4b.lean
```
纯新增；未改 G4/G6 等既有文件。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（90 行，reverse-check OK） |
| `TameCorrG4b.lean` | 新文件副本（84 行） |
| `Evidence.md` | 2 件对照 + axioms + 环自检 + 证明路线 + G5 前置判定 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/g4b_axioms_probe.log` | olean-import 探针：2 件 axioms + 2 条 `#check` + 环自检 |
| `logs/g4b_probe.lean` | 探针源 |

## 逐件状态

**DONE 2/2**：`cardSetOfNMeetingNodePqr`（HOL :722，三实例）、
`typeOfNodeVertextype`（HOL :745）。
axioms：两件均 = `[propext, Classical.choice, Quot.sound]`。

## G5 两件（HOL :757 / :813）前置判定

- `tame12o_correspondence`（:813）：**前置已齐**（`dart_of_card_face` 可 3–5 行合成
  + 本波 `typeOfNodeVertextype`）。
- `tame11_correspondence`（:757）：**差一件** `dart_of_card_node`（tame_list.hl:8199
  `CARD (node (hypermap_of_list L) x) = LENGTH (facesAt_list L v)`），其证明需要
  `dart_of_node` BIJ（node 轨道 ↔ `faces_at_list L v`，Assembly-free 链上无此件）；
  其余（`dart_of_card_face`、G2 的 11a/11b/12o 桥、G4 四件）全就位。
  估 100–150 行，是 W3-W8 的唯一新件。

## 下一波起手点

1. **W3-W8a（`TameCorrNodeCard.lean`，import `TameCorrG4b`）**：
   `dartOf_node` BIJ + `dartOf_card_node`（带 `all uniq L` 前提）+
   `dart_of_card_face` 三行合成。用 `memHypermapOfListNode`（node = 同 FST 类）
   + `facesAtList` 成员刻画 + `dartOf_mem_listPairs`/`findFaceDarts_dartOf`；
   `all uniq L`（`∀ l ∈ L, l.Nodup`）保证每个含 v 的面恰一个 `FST = v` 的 dart。
2. **W3-W8b（`TameCorrG5.lean`）**：`tame11_correspondence`（:757）+
   `tame12o_correspondence`（:813）。
3. **W3-W9（`TameCorrG8.lean`）**：`tame13a_correspondence`（:1360）总装；
   前置 `nsum/BIJNSUM/sumnNsum/uniqFacesAtList/wtFloor/adm*Floor`（W3-W1..W3-W3）
   + G4/G5 全在。
