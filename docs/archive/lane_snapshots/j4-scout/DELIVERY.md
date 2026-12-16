# `all_some_generatePolygon`（SF-105 后）冻结包

基线 `30f2718f`（`git log` 现取）。SF-105 (`4e188ae2`) 已把 `hP19` 收紧为相邻对形 ✓。
**本轮无绿件**（上下文耗尽），交三新件的**陈述定稿 + case 分析 + 修法表**。

## 1. 主定理陈述（定稿）

```lean
theorem allSomeGeneratePolygon {g : Graph} {f : Face} {v : Nat} {vs : List (Option Nat)}
    (hvs : vs = (Kepler.Text.Reduction3.rotateTo f.vertices v).map Option.some)
    (h3 : 3 ≤ f.vertices.length)
    (hv : v ∈ f.vertices)
    (hfm : f.vertices ∈ g.fgraph) (hun : ∀ l ∈ g.fgraph, l.Nodup)
    (hgf : GoodFacesV3 g) (hvs2 : VerticesSet2Eq g) :
    Kepler.Graphs.subdivFace g f vs ∈ Kepler.Graphs.generatePolygon vs.length v f g
```
（HOL `:1433-:1445` 七前提；`all (\t. MEM t (FST f))` 那条由 `vs = MAP SOME (rotateTo …)` 自动成立。）

## 2. 三新件（各独立 private）

### N1 `last_rotate_to`（~25–35 行）
```lean
private theorem lastRotateTo {F : List Nat} {v : Nat} (hv : v ∈ F) :
    Seam.prevEl F v = (Kepler.Text.Reduction3.rotateTo F v).getLast!
```
**两库 material**：`splitAtSpec`（`3a7f4b5d`）：`F = bef ++ v :: aft`（`(bef, aft) := splitAt v F`）；
`rotateTo F v = v :: aft ++ bef`。

**三支 case 分析**（我这轮推完的，下一轮直接抄）：
| 支 | `rotateTo` 末元 | `prevEl F v` | 结论 |
|---|---|---|---|
| `bef = []` 且 `aft = []` | `F = [v]` ⇒ 末元 `v` | `idxOf v F = 0` ⇒ `F.getLastD v = v` | ✓ 相等 |
| `bef = []` 且 `aft ≠ []` | `v :: aft` 末元 = `aft.getLast!` | `idxOf v F = 0` ⇒ `F.getLastD v` = `(v::aft).getLast` = `aft.getLast` | ✓ |
| `bef ≠ []` | `v :: (aft ++ bef)` 末元 = `bef.getLast!` | `idxOf v F = bef.length > 0` ⇒ `F.getD (bef.length-1)` = `bef.getLast!` | ✓ |

**修法/风险**：
| # | 风险 | 修法 |
|---|---|---|
| 1 | `prevEl` 的 def（`GoodListDefs:50`）：三段 `if x ∉ s / idxOf = 0 / else getD (idxOf-1)` | 先 `rw [prevEl]` + `if_neg`（`hv` 给 ∉ 假）+ `by_cases h : F.idxOf v = 0` |
| 2 | `F.idxOf v = bef.length` | 由 `splitAtSpec` + `List.idxOf_append` 族；**树内 `List.idxOf_append` 未探**，或用 `splitAt` 的 `bef` 不含 `v`（`splitAt_is_prefix` 的 prefix 性）+ `countP` 计数 |
| 3 | `bef = []` 退化支 | `cases bef` 分两支；`bef = []` 时 `F = v :: aft` ✓ |
| 4 | `(rotateTo F v).getLast!` 的取值 | `rotateTo = v :: (aft ++ bef)` ⇒ `cases aft ++ bef`；`append` 的 `getLast!` 需 `getLast!_append` 式（**0 命中**）——改用 `List.getLastD` + `getElem!` |

### N2 `hmono`：`indexf v (rotateTo F v)[i]! F = i`（~20–30 行）
```lean
private theorem indexfRotateEq {F : List Nat} {v : Nat} (hv : v ∈ F) (hnd : F.Nodup) :
    ∀ i, i < F.length → Kepler.Text.TameSpine.indexf v (Kepler.Text.Reduction3.rotateTo F v)[i]! F = i
```
**路线**（HOL `indexf_rotn` + `indexf_hd` 的 Lean 形）：
`indexf v u F = (F.idxOf u + (F.length - F.idxOf v)) % F.length`（`indexf` def 展开，`hv`/`u ∈ F` 使 `if` 走正支）；
`F.idxOf ((rotateTo F v)[i]) = (F.idxOf v + i) % F.length`（rotate 的位置账）。
⇒ `((idxOf v + i) % n + (n - idxOf v)) % n = i`（`i < n`）。
**修法表**：
| # | 风险 | 修法 |
|---|---|---|
| 1 | `indexf` def 的 `if` 需 `v ∈ F ∧ u ∈ F` | `rotateTo` 保成员（`memRotateTo2` `3a7f4b5d`）⇒ `u ∈ F` ✓ |
| 2 | 模算术 `(a % n + (n - b)) % n = i` | 自建 `modAddSub`（~8 行，`Nat.add_mod` + `Nat.mod_eq_of_lt`；Batch 3 `TameList3` 有同类 `modAddSubEqZero` 可参照） |
| 3 | `F.idxOf ((rotateTo F v)[i])` | 用 `splitAtSpec` 拆 `F = bef ++ v :: aft` 再对 `i` 分 `i < aft.length` / `i = aft.length` / `>` 三支（与 N1 同一分解） |

### N3 `mem_listPairs_rotateTo`（~20–30 行）
```lean
private theorem memListPairsRotateTo {F : List Nat} {v : Nat} (hv : v ∈ F) {d : Nat × Nat} :
    d ∈ listPairs (Kepler.Text.Reduction3.rotateTo F v) ↔ d ∈ listPairs F
```
**数学事实**：`listPairs` 枚举**整环** `(F[i], F[(i+1) mod n])`，**旋转不变** ✓（我验过：
`F=[a,b,c]`, `v=b` ⇒ `listPairs [b,c,a] = [(b,c),(c,a),(a,b)]` = `listPairs [a,b,c]` 的置换）。
**风险**：直接证需 `List.zip` 的旋转不变性（**树内无现成件**）。
**建议路线（更稳）**：走 `listPairsIsNextElem`（`3d27ec9d`）双向
⇒ 化为 `is_nextElem (rotateTo F v) a b ↔ is_nextElem F a b`。
`is_nextElem` 的两析取支：`is_sublist [a,b]`（内部相邻，旋转保持）+ wrap 支
（`a = F.getLast!, b = F.head!` — 旋转后 wrap 点变成 `v`，但 `(F.getLast!, F.head!)` 仍是
`rotateTo F v` 的**内部相邻对**（环上回到起点）⇒ 两边都真）。
⇒ **建议直接做 `is_nextElem` 层**，不用 `listPairs` 层（`is_sublist` 的旋转不变性比 `zip` 干净）。

## 3. 12 槽供给表（SF-105 后的新形）

| 槽 | 供给 |
|---|---|
| `hvs'` | `hvs` + `List.filter`/`map` 消去（`vs` 全 `some`）|
| `h3` | `h3`（F 长 ≥ 3）|
| `hhd : vs.head! = some v` | `rotateTo F v` 首元 = `v`（def：`v :: …`）⇒ `(rotateTo F v).map some` 首元 = `some v` |
| `hlastSome` | 全 `some` ⇒ simp |
| `hprev` | **N1** |
| `hfm`/`hun`/`hgf`/`hvs2` | 直供 |
| `hall` | `memRotateTo2`（`3a7f4b5d`）+ `hv` |
| `hmono` | **N2** |
| `hP19`（**新形**） | `(vs[i]!.getD 0, vs[i+1]!.getD 0) = ((rotateTo F v)[i]!, (rotateTo F v)[i+1]!)`（`vs = map some` ⇒ `getD 0` 消 `some`）+ **N3** 把 `∈ listPairs (rotateTo …)` 转成 `∈ listPairs F` |
| 结论 `vs.length` | `sizeRotateTo`（`3a7f4b5d`）+ `List.length_map` |

## 4. 估

N1 25–35 · N2 20–30 · N3 20–30 · 12 槽搬运 25–35 · 总装 15 ⇒ **105–145 行**
（比原估 90–130 略上调，因 N3 的 `is_nextElem` 层工作）。

## 5. 卡点预告

- **N3 是最大不确定性**：`is_nextElem` 的 `is_sublist` 旋转不变性（内部相邻对在旋转后仍内部相邻）
  需要 `is_sublist` 的 append/rotate 引理 —— **树内 `is_sublist_rotate` 未探**。
- **N1 的 `getLast!` on `v :: (aft ++ bef)`**：`getLast!_append` 0 命中（Batch 3 已知），
  走 `getLastD` + `getElem!` 形（Batch 3/5 的 `dropLastIsLast` 经验）。
- N2 的模算术可用 `TameList3.modAddSubEqZero` 的邻件改写。
