# DELIVERY — `pa22-edge-two`

## 0. 一句话

四步全部 **DONE**：`#9 polyhedron_edge_sum` 的 `:= sorry` 已换成完整装配，
`#print axioms` = `[propext, Classical.choice, Quot.sound]`；PA22 陈述逐字未动，
`sorry` 净 **−1**，无新增 `sorry`/`axiom`/`admit`/`native_decide`。
**不需要 #8，也不需要 boundedness。**

## 1. 四步台账

| 步 | 件 | 落点 | 状态 |
|---|---|---|---|
| ① | `p22_edge_facets_ncard_le_two`（EDGE_TWO） | `lean/Kepler/Text/P22EdgeFacets.lean:147–426`（本体 280 行）+ 4 条支撑引理（`:23–143`，约 120 行） | **DONE** |
| ② | `p22_darts_card_eq_two_mul_edges`（`#darts = 2 * #edges`） | PA22 patch；通用扇引理 `p22_dart1OfFan_ncard_eq_two_mul` 在 `P22EdgeCount.lean:14–63` | **DONE** |
| ③ | `p22_incidences_le_darts`（`M ≤ #darts`） | PA22 patch；通用件 `p22_incidences_le_two_mul_edges`（`P22EdgeCount.lean:106–195`，`hseg` 由 `SEGMENT_EDGE_ONTO` 现场供给） | **DONE** |
| ④ | `polyhedron_edge_sum`（#9，PA22:14057–14066） | PA22 patch；陈述逐字不动，只换体 | **DONE** |

## 2. 对 VERDICT §2.1 路线 A 的两处修正（关键）

### 2.1 第 6 步的符号分类此前是**不成立**的

`a3 = α a1 + β a2`。当 `αβ < 0`（例如 `α>0>β`）时，`αu + βv = 0` 且 `u,v ≤ 0`
**有非零解**（取 `u=(|β|/α)v`），所以"四种符号情形都推出两括号 = 0"是错的；
同一错误也出现在 §2.1 的"路线 A 已验证"结论里。

### 2.2 修正：混合符号时改解**另一个**法向

- `α > 0 > β`：`a1 = (1/α)·a3 + (−β/α)·a2`，两个系数**皆正**。对 `x ∈ f1`，
  由 `b3 = α b1 + β b2` 得 `(1/α)(a3·x−b3) + (−β/α)(a2·x−b2) = 0`，两项 `≤ 0`，
  故都为零 ⇒ `x ∈ f3`，即 `f1 ⊆ f3`；而 `f1, f3` 都是 facet（`affDim = 2`），
  由 L1 得 `f1 = f3`，与"三个两两不同"矛盾。
- `α < 0 < β`：对称，`a2` 是 `a3, a1` 的正组合，得 `f2 ⊆ f3` ⇒ `f2 = f3`。
- 同号（含 `α = β`）：`f3 ⊆ f1`；`α = 0` 或 `β = 0`：法向平行直接得两个 facet 相等。

因此 EDGE_TWO 的证明**不使用 `hb`**（`hb` 只为与 #9 签名对齐而保留）。
同时修正 VERDICT 的另一处：真正必需的是 `0 ∈ interior P`（推出 facet 的
`affDim = 2`），而不是有界性。

## 3. 文件清单

| 文件 | 行数 | 内容 |
|---|---|---|
| `lean/Kepler/Text/P22EdgeFacets.lean` | 426 | EDGE_TWO + 支撑件：`dotRight`/`dotV_lin`、`finrank_ker_dotRight`（`finrank ker = 2`）、`p22F_facet_affDim_two`（`FACET_AFF_DIM_2` 的无 `hb` 版）、`faceOf_eq_of_subset_affDim`（FACE_OF_EQ 型 L1）、`facet_eq_of_subset`、`p22_edge_facets_ncard_le_two` |
| `lean/Kepler/Text/P22EdgeCount.lean` | 195 | `p22_dart1OfFan_ncard_eq_two_mul`（每条边两个 dart，`Set.ncard_biUnion` + `Finset.card_eq_two`）、`p22F_edges_finite`、`edge_of_facet_edge`、`p22_incidences_le_two_mul_edges`（fiber 分解 + `ncard_biUnion_le` + D→edges 注入） |
| `patch.diff` | 99 | PA22 唯一改动：`+import`、`+` 两个装配定理、`−  sorry` |
| `PackingAuto22.patched.lean` | 16318 | 完整验证副本（用于独立整文件编译，不 import 原件故无环） |

EDGE_TWO 证明骨架（6 步，与原计划一致，仅第 6 步修正）：
1. `FACET_OF_POLYHEDRON hp hfi` 给 `ai ≠ 0`、`P ⊆ {ai·x ≤ bi}`、`fi = P ∩ {ai·x = bi}`；
2. `e` 非空且非单点 ⇒ 取 `v ≠ w ∈ e`，`d := w − v ≠ 0`，`ai·d = 0`；
3. `ai ∈ ker (dotRight d)`，`finrank ker = 2`；
4. `a1, a2` 线性无关（否则两 facet 相等，用 `facet_eq_of_subset`）；
5. `a3 ∈ span{a1,a2}`（span 的 finrank = 2 = ker 的 finrank）；
6. 符号分类（见 §2.2）。

## 4. 验证数据

- `#print axioms`（全部实测）：
  - `p22_edge_facets_ncard_le_two`
  - `p22_dart1OfFan_ncard_eq_two_mul`
  - `p22_incidences_le_two_mul_edges`
  - `p22_darts_card_eq_two_mul_edges`
  - `p22_incidences_le_darts`
  - `polyhedron_edge_sum`
  ⇒ 均为 `[propext, Classical.choice, Quot.sound]`。
- 编译（全部独立 `nice -n 19 lake env lean <file>`，新模块带 `-o`）：
  - `P22EdgeFacets.lean`：4.9 s（RC=0）
  - `P22EdgeCount.lean`：4.0 s（RC=0）
  - `PackingAuto22` patched（16000+ 行整文件）：**1:39.78**（RC=0）
- `sorry`：PA22 **6 → 5**（净 −1；唯一删除的就是 #9 的 `sorry`，其余 5 处原样保留）。
  新模块 0 个 `sorry`/`axiom`/`admit`/`native_decide`。
- `git status`：仅 `?? lean/Kepler/Text/P22EdgeFacets.lean`、
  `?? lean/Kepler/Text/P22EdgeCount.lean`；**tracked 零改动**。

## 5. 复现

```bash
cd lean
nice -n 19 lake env lean -o .lake/build/lib/lean/Kepler/Text/P22EdgeFacets.olean Kepler/Text/P22EdgeFacets.lean
nice -n 19 lake env lean -o .lake/build/lib/lean/Kepler/Text/P22EdgeCount.olean  Kepler/Text/P22EdgeCount.lean
# 落库：git apply patch.diff（或按 patch 手工加 1 行 import + 2 个定理 + 体替换）
nice -n 19 lake env lean Kepler/Text/PackingAuto22.lean     # ~100 s
```

## 6. `#9` 闭了之后，`#10` 还差什么（一句）

`#10 EXISTS_M_POLYHEDRON` 的卡点与「棱 ≤2」无关：仍是
`weaklySaturatedP22 := True`（PA22:357 定义洞，当前陈述为**假**）、
`RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT`（全树 0 命中）与 `#10` 本体装配
（300–450 行）；`#9` 只是 `DLWCHEM`/`XULJEPR` 下游的一个乘子。
