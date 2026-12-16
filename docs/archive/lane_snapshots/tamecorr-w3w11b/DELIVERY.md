# DELIVERY — tamecorr-w3w11b（主定理 `tame_correspondence_iso`）

**结论：主定理 1/1 DONE，0 GAP。W3 本体证明链（56/56 + iso 六件 + 主定理）全闭。**
新文件 `TameCorrMain.lean`，**70 行**，standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 4.73 s；
`#print axioms tameCorrespondenceIso` = `[propext, Classical.choice, Quot.sound]`；
环自检 unknown identifier；`-o …/TameCorrMain.olean` 已建并回灌。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrMain.lean
git add -N lean/Kepler/Text/TameCorrMain.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrMain.lean
```
纯新增；未改既有文件；未触碰其他车道 dirty 面。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（76 行，reverse-check OK） |
| `TameCorrMain.lean` | 新文件副本（70 行） |
| `接线清单.md` | **Assembly 侧接线清单（12 条，SF/DEF-FIX 用）** |
| `Evidence.md` | 陈述/axioms/环自检/证明路线 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/main_axioms_probe.log` | olean-import 探针：主定理 axioms + `#check` + 环自检 |
| `logs/main_probe.lean` | 探针源 |

## 主定理

```
theorem tameCorrespondenceIso {α} [DecidableEq α] (g : Graph) (H : Hypermap α)
    (H' : Hypermap (ℕ × ℕ)) (hgg : GoodGraphV4 g) (ht : TamePlanarHypermap H)
    (hiso : H.Iso H') (hIs : IsHypermapOfListTl g.fgraph H') : tame g
```
axioms = 标准三，零 `sorryAx`。12 槽只消费 7–12。

## 接线清单要点（详见 `接线清单.md`）

1. `Assembly.lean:2459` 的 `tameCorrespondenceIso := by sorry` → 调用
   `Kepler.Text.TameCorrMain.tameCorrespondenceIso g H H' hgg ht hiso ⟨hIs.darts_eq,
   hIs.edgeMap_eq, hIs.nodeMap_eq, hIs.faceMap_eq⟩`；加 `import Kepler.Text.TameCorrMain`。
2. **`HypermapIso ↔ Iso`：`Iff.rfl`**（体逐字）。
3. **`IsHypermapOfList ↔ IsHypermapOfListTl`：需要搬运**（同 4 字段、不同 structure 常量；
   双向匿名构造器各一行）。
4. **`Assembly.TamePlanarHypermap ↔ TameLp.TamePlanarHypermap`：预期 `Iff.rfl`，须在
   Assembly 内实测**（子 def 体抽查一致：`Plain/Planar` 逐字、`orbitSet/Set.range` 与
   `orbitMap` defeq、`setSumSpec/setSum` defeq、`Adm3` 已对齐）；某槽不等则 12 槽逐项搬运。
5. **`Assembly.GoodGraphV4 ↔ TameCorrList.GoodGraphV4`：`Iff.rfl`**（W3-W2 8 def 逐字镜像；
   用的是它，不是岛 `GoodGraphV4Spine`）。

## W3 全章还差什么（一句话）

**只剩 Assembly 侧一次性接线 + e2e 复跑**：按 `接线清单.md` 把该 `sorry` 换成上述调用
（含 4 个桥，估 10–20 行；桥 2 需 4 行匿名构造器，桥 3 需先实测 `Iff.rfl`），然后
`#print axioms Assembly.tameCorrespondenceIso` 应回标准三；`jcajydu` 的 `sorry` 属 W2 链、不在本波。
