# DELIVERY — tamecorr-w3w3（W3 第三波：G3 8 件）

**结论：8/8 DONE，0 GAP，0 sorry / 0 axiom / 0 native_decide。**
新文件 `lean/Kepler/Text/TameCorrG3.lean`，**141 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 4.65 s；
8 件 `#print axioms` 全部 ⊆ `[propext, Classical.choice, Quot.sound]`；环自检
unknown identifier。**已按要求带 `-o .lake/build/lib/lean/Kepler/Text/TameCorrG3.olean`
编译，并用“只写 import 的探针”回灌验证 olean 可读。**

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrG3.lean
git add -N lean/Kepler/Text/TameCorrG3.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrG3.lean
```
纯新增；无删除面；未改 `TameCorrList.lean`。

## import 与环

- `import Kepler.Text.TameCorrList`（唯一）。
- 环自检（olean-import 编译内）：
  `#check @Kepler.Assembly.the_kepler_conjecture_from_interfaces`
  → `error(lean.unknownIdentifier)`（`logs/axioms_probe.log` 末行）。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD `48c908c0` 的新增文件补丁（147 行，reverse-check OK） |
| `TameCorrG3.lean` | 新文件副本（141 行） |
| `Evidence.md` | 8 件对照表 + 逐件 axioms + 环自检 + olean 回灌 + 坑位记录 |
| `logs/standalone_lean.log` | standalone 输出（空 = 0 error/warning/sorry） |
| `logs/axioms_probe.log` | 只 `import` 新模块的探针：8 件 axioms + 8 条 `#check` + 环自检 |
| `logs/axioms_probe.lean` | 探针源 |

## 逐件核对（HOL :421-:600）

8/8 全 DONE：`admissible1ListAdmissible1`、`sumnRot`、`sumnPermEq`、`sumnFacesAt`、
`admissible2ListAdmissible2`、`admissible3ListAdmissible3`、
`tame13aListTame13aLemma`、`tame13aListTame13a`。
axioms：`sumnPermEq`=[propext]；`sumnRot`/`admissible1…`=[propext, Quot.sound]；
其余 5 件=标准三（全量贴 Evidence §4）。

## 下一波（G4+G5 6 件）起手点

**先补 List_hypermap 缺口（关键路径），再 G4 4 件 + G5 2 件。**

1. **W3-W4a（新叶 `TameCorrCard.lean`，import `TameCorrFloor`+`TameCorrList`）**：
   `face_of_list` 双向 + `mem_face_lemma` + `card_face_of_list`
   （HOL `list_hypermap.vhl:1081`：`CARD (face (hypermap_of_list L) d) = sizel (find_face L d)`）。
   岛 `TameList56` 有同款证体，但岛不可 import；TameLp 已有 `findFaceDarts`/
   `findFace_fList`/`nList_fList`/`fList_prev_inverse`/`findFaceDarts_nodup` 等
   可作引擎。估 200–350 行。
2. **W3-W4b（G4，HOL :594-:745）**：`set_of_n_meeting_node`（:594）、
   `card_set_of_n_meeting_node`（:691）、`card_set_of_n_meeting_node_pqr`（:722）、
   `type_of_node_vertextype`（:745）。消费 `cardFaceOfList` + W3-W1 的
   `nsum`/`BIJNSUM`（`TameCorrFloor`）+ 本波 defs。
3. **W3-W4c（G5，HOL :757/:813）**：`tame11_correspondence`、`tame12o_correspondence`
   —— 吃 G4 的 `set_of_n/card/type_of_node`。
4. 之后 **G8** `tame13a_correspondence`（:1360，113 行 HOL，本体最大）即可总装；
   `sumnNsum`/`uniqFacesAtList`/`BIJNSUM`（W3-W1）+ G3 的 8 件已全部就位。
5. **G1 两件**（`tame9a/10_correspondence`）与 W3-W4a 共用 `cardFaceOfList`；
   建议同波顺带关闭。
