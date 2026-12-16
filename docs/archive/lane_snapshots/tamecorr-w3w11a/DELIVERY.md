# DELIVERY — tamecorr-w3w11a（S4 余三件）

**结论：3/3 DONE，0 GAP。S4 iso 六件全闭。**
新文件 `TameCorrIso2.lean`，**415 行**（≤450），standalone
`nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**，wall 4.51 s；
3 件 + 8 个抽查引擎件的 axioms 全 ⊆ 标准三；环自检 unknown identifier；
`-o …/TameCorrIso2.olean` 已建并回灌。

## 落库

```
git apply <本目录>/patch.diff              # 新增 lean/Kepler/Text/TameCorrIso2.lean
git add -N lean/Kepler/Text/TameCorrIso2.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrIso2.lean
```
纯新增；未改既有文件；未触碰其他车道 dirty 面。

## 交付件

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD 的新增文件补丁（421 行，reverse-check OK） |
| `TameCorrIso2.lean` | 新文件副本（415 行） |
| `Evidence.md` | 逐件对照 + axioms + 环自检 + 证明路线 |
| `logs/standalone_lean.log` | standalone 输出（0 字节） |
| `logs/iso2_axioms_probe.log` | olean-import 探针：8 件 axioms + 11 条 `#check` + 环自检 |
| `logs/iso2_probe.lean` | 探针源 |

## 逐件状态

**DONE 3/3**：`tame11bIso`（HOL :86）、`tame12oIso`（:408）、`tame13aIso`（:595）。
axioms：3/3 = 标准三。

## W3-W11b（主定理 `tame_correspondence_iso`，HOL :1498）工单素材

**Assembly 现陈述**（`Assembly.lean:2459`）：
```
theorem tameCorrespondenceIso {α} [DecidableEq α] (g : Graph) (H : Hypermap α)
    (H' : Hypermap (ℕ × ℕ)) (hgg : GoodGraphV4 g) (ht : TamePlanarHypermap H)
    (hiso : HypermapIso H H') (hIs : IsHypermapOfList g.fgraph H') : tame g
```

**`TamePlanarHypermap H` 12 槽清单**（`TameLp.lean:489-491`，顺序即嵌套）：

| # | 槽 | 投影（右嵌套） | 装配消费？ |
|---:|---|---|---|
| 1 | `Tame1 H` = `H.Plain ∧ H.Planar` | `ht.1` | 否 |
| 2 | `Tame2 H` = `H.Connected ∧ H.Simple` | `ht.2.1` | 否 |
| 3 | `Tame3 H` = `H.EdgeNondegenerate` | `ht.2.2.1` | 否 |
| 4 | `Tame4 H` = `NoLoops H` | `ht.2.2.2.1` | 否 |
| 5 | `Tame5a H` = `H.IsNoDoubleJoins` | `ht.2.2.2.2.1` | 否 |
| 6 | `Tame8 H` = `3 ≤ H.numberOfFaces` | `ht.2.2.2.2.2.1` | 否 |
| 7 | `Tame9a H` | `ht.2.2.2.2.2.2.1` | **是**（`tame9aIso`） |
| 8 | `Tame10 H` | `ht.2.2.2.2.2.2.2.1` | **是**（`tame10Iso`） |
| 9 | `Tame11a H` | `ht.2.2.2.2.2.2.2.2.1` | **是**（`tame11aIso`） |
| 10 | `Tame11b H` | `ht.2.2.2.2.2.2.2.2.2.1` | **是**（`tame11bIso`） |
| 11 | `Tame12o H` | `ht.2.2.2.2.2.2.2.2.2.2.1` | **是**（`tame12oIso`） |
| 12 | `Tame13a H` | `ht.2.2.2.2.2.2.2.2.2.2.2` | **是**（`tame13aIso`） |

**装配路线（W3-W11b，Assembly-free 叶，import `TameCorrIso2` + `TameCorrG9`）**：
1. `hEq : H' = hypermapOfList g.fgraph hgg.1`（`isHypermapOfListTl_eq_canonical`）；
2. `rw [hEq] at hiso` 得 `Iso H (hypermapOfList …)`；`obtain ⟨f, hbij, hcomm⟩`，
   组 `hiso' : HypIso f H (hypermapOfList …) := ⟨hbij, hcomm⟩`；
3. 六件迁移：`tame9aIso … hiso'` … `tame13aIso … hiso'`（槽 7–12）；
4. `tameCorrespondence1 hgg h9' h10' h11a' h11b' h12o' h13'`。
**估行数：40–70 行**（投影 6 行 + 六次调用 6 行 + 典范性/见证 6 行 + 声明/imports/doc ~20 行）。
最终 Assembly 接线（`HypermapIso ↔ Iso`、`IsHypermapOfList ↔ IsHypermapOfListTl`、
`Assembly.TamePlanarHypermap ↔ TameLp.TamePlanarHypermap` 均为 `Iff.rfl` 级同体）
由编排者按 DEF-FIX/SF 流程做，估 ~10–20 行。

**注意**：Assembly 陈述里 `α` 是任意类型，但 `H' : Hypermap (ℕ × ℕ)`；我们叶件的
`HypIso f H H'` 已是跨类型（`α → ℕ×ℕ`），直接可用；`hIs` 的 `GoodList`
证人取 `hgg.1 : GoodList g.fgraph`（`good_graph_v4` 首合取，Prop 无关）。
