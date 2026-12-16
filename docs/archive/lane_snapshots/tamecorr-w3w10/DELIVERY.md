# DELIVERY — tamecorr-w3w10（笔 1 G9 + 笔 2 S4 iso W1）

**结论：笔 1 闭（`tame_correspondence1`）；笔 2 4/4 DONE（+7 引擎件）；GAP 0。**
两新文件：`TameCorrG9.lean`（77 行）、`TameCorrIso.lean`（251 行），均
standalone `nice -n 19 lake env lean` **RC=0 / 0 error / 0 sorry / 0 warning**；
axioms 全 ⊆ 标准三；环自检 unknown identifier；两文件均 `-o` 建 olean 并回灌。

## 落库

```
git apply <本目录>/patch.diff   # 新增 TameCorrG9.lean + TameCorrIso.lean
git add -N lean/Kepler/Text/TameCorrG9.lean lean/Kepler/Text/TameCorrIso.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrG9.lean
cd lean && bash scripts/auto_gate.sh Kepler/Text/TameCorrIso.lean
```
纯新增；未改既有文件；未触碰其他车道 dirty 面。

## 逐件状态

- **笔 1 DONE**：`tameCorrespondence1`（HOL :1473）——标准三。
- **笔 2 DONE**：`isoImpHypsIso`（HOL `iso_imp_hyp_iso`，证为 `id`，
  `[propext, Quot.sound]`）、`tame9aIso`、`tame10Iso`、`tame11aIso`（均标准三）。
- 引擎（W2/W3 复用）：`HypIso`、`hypIso_mapsTo/surjOn`、
  `hypIso_faceMap_pow`/`nodeMap_pow`、`hypIso_face_image`/`node_image`、
  `hypIso_face_ncard`/`node_ncard`、`hypIso_numberOfNodes`。

## ★ 典范性 rw 判定（实测：**YES**）

`isHypermapOfListTl_iff_eq_hypermapOfList : IsHypermapOfListTl L H ↔ H = hypermapOfList L hL`
的 `.mp` 直接给出 `H' = hypermapOfList L hL`；实测三条全部编译通过
（`logs/iso_axioms_probe.log` 尾部）：
1. `hIs ⇒ hEq : H' = hypermapOfList L hL`；
2. **目标侧 rw**：任意 `P`，`P H'` 可由 `rw [hEq]` 从 `P (hypermapOfList L hL)` 得；
3. **假设侧 rw**：`Iso H H'` → `Iso H (hypermapOfList L hL)`。
已固化为公开件 `isHypermapOfListTl_eq_canonical`（标准三）。

⇒ **六件 `tame*_iso` 的目标可统一取 canonical `hypermapOfList L hL`**；
W2/W3 不必为任意 `H'` 维护列表对应，主定理装配可直接
`rw [hEq]` 后喂 `tameCorrespondence1`。

## 行数 / 验收

| 文件 | 行数 | RC | wall | axioms |
|---|---:|---|---:|---|
| `TameCorrG9.lean` | 77 | 0 | 4.48 s | 1/1 标准三 |
| `TameCorrIso.lean` | 251 | 0 | 4.65 s | 4/4 目标 + 7 引擎 ⊆ 标准三 |

## W2/W3 排期建议（按典范性判定收紧）

原侦察口径：余 21 件 iso（614 HOL，估 1.0–1.3k Lean）。有了本波引擎 + 典范性，
建议压缩为 **~270–410 行**：

1. **W3-W11a（iso 六件收尾）**：
   - `tame11bIso`（~10 行：node 基数 ≤7 直接搬）；
   - `tame12oIso`（~80–120 行：需 **meeting-node 集像等式**
     `G.setOfTrianglesMeetingNode (f x) = (f '' ·) '' H.setOfTrianglesMeetingNode x`
     —— 对 tri/quad/exc 三集各证一次，可作通用引擎 `hypIso_meetingNode_image`）；
   - `tame13aIso`（~120–180 行：`admissible` 权重搬运——定义
     `w' F = w (f⁻¹''F)`，adm1/2/3 逐槽 + `totalWeight` 用
     face 轨道像 + `nsum`/`setSum` 的 BIJ 换元；本波 `hypIso_face_image` 是核心）。
2. **W3-W11b（主定理装配）**：`tame_correspondence_iso`（HOL :1498）：
   - `TamePlanarHypermap H` 拆 12 槽 → 六件 `tame*Iso` 迁到
     `hypermapOfList L hL`（典范性 `rw`）→ `tameCorrespondence1`；
   - 估 60–100 行；**不需要**再证 18 件支撑 iso（`BIJ_face_iso`/`CARD_face_iso`/
     `type_of_node_iso`/`adm_*_iso` 等）——它们的结论已由“六件 tame 迁移”覆盖。
3. 原 1.0–1.3k 的差额主要是 18 件支撑件的重复包装；若 W11a 的 meeting-node 引擎
   落地，`tame12oIso` 之后这些支撑件可作为一行推论按需补（不必全证）。
4. 主定理最终接线仍在 Assembly 侧（`Assembly.tameCorrespondenceIso` 的 `sorry`
   位）：本车道只交 Assembly-free 证明项，接线由编排者按既定流程做。
