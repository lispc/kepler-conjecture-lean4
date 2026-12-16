# DELIVERY — 车道 W21 hL 接线（W22d-M）

## 0. 一句话结论

新件 `lean/Kepler/Text/LocalAuto7W22dM.lean`（103 行，+103/−0）交
`p21_hL_of_fullySurrounded`：W21 `p21_fully_surrounded_perimeter_bound`（:66-70）的
`hL` 槽逐字实例化，只剩 `hfs : FullySurrounded V E`。两件 `#print axioms` 均
`[propext, Classical.choice, Quot.sound]`，零 `sorryAx`；RC=0，0 error 0 warning；
`git apply --check` PASS。

## 1. 交付件表

| 件 | 行 | 内容 | axioms |
|---|---|---|---|
| `p22dK_isHypOn_dart` | 32–50（~19 行） | `(hfan) (hno) : IsHypOn_p10 0 V E (hypermap_toDart (hypermapOfFan 0 V E hfan))`；darts 用 `toDart_darts`+`dartsLA1`+`hno`，四映射用 AzimBridge `@`-显式桥 | 标准三 |
| `p21_hL_of_fullySurrounded` | 52–96（~45 行） | W21 `hL` 槽逐字：`∀ d, d ∈ (hypermapOfFanTl V E hfan).darts → ConvexLocalFan (vPrime_p2 V (Tl.face d)) (ePrime_p2 E (Tl.face d)) (Tl.face d)` | 标准三 |

总 103 行（≤160）。`H1 := hypermap_toDart (hypermapOfFan 0 V E)`、`H2 :=` 切片同构；
`hcard`/`hsimple`/`hno` 分别由 `p22c3_hcard_bridge` / `p22d_locSimple_hypermap`+
`p22dK_H1_simple` / `p22c2_noSlot_slice` 供给；装配直接复用 `p22dJ_convexLocalFan_p2`
（p2 词面，无需 simpa），`hclosed := p22d_closedWedge`。

## 2. 与派单的差异（勘误，均有探针证据）

1. **`p22dK_isHypOn_dart` 必须带 `hno` 第二参**。`IsHypOn_p10` 的 darts 槽是
   `= dartsOfHyp_p3 E V`，而 `hypermapOfFan` 的 darts 只到 `dart1OfFan`；
   `FAN` 只有 `⋃₀ E ⊆ V`，**不排除孤立点**（`fan1` 仅有限非空）。故 `(hfan)` 单参版
   不可证；本件签名为 `(hfan) (hno)`，调用处经 `hno_of_no_isolated`+`p22a_fs_has_edge`
   （H1）与 `p22c2_noSlot_slice`（H2）填 `hno`。其余按派单。
2. **`fanHyp` 未命名**：`p22dK_isHypOn_dart` 只用公开 `hypermap_toDart`；四映射直接
   消耗 AzimBridge 的公开桥，`fanHyp` 仅出现在桥陈述内部（不书写）。
3. **无需 `simpa` 到 p2**：`p22dJ_convexLocalFan_p2`（`LocalAuto7W22dJ.lean`）已是
   p2 词面结论，直接 `exact`；其 `h2` 槽给 p3 形也可（`vPrime_p2/p3`、`ePrime_p2/p3`
   定义体逐字同，defeq 通过）。

探针 `logs/probe_M.lean`（完整主件 + 判据）5 项全 PASS，RC=0（`logs/probe_M.log`）：
- **P0**：`(hypermapOfFanTl V E hfan).darts` 点投影在本文件环境可用（`rfl`）⇒ W21 槽形可逐字写。
- **P1**：`@Hypermap.face dartDecEq2 Tl d = @Hypermap.face dartDecEq3 (hypermap_toDart (hypermapOfFan …)) d` 为 `rfl`（两者都 unfold 到 `hypermapOfFan` 的 `instProd` 字段）。
- **P2**：`p22dK_isHypOn_dart` 体编译通过。
- **P3**：主件（含 hd → hx 桥：`dartsTl_eq` + `dartsLA1` + `hno`）编译通过。
- **P4**：`p21_fully_surrounded_perimeter_bound hNKE V E hfan (p21_hL_of_fullySurrounded hfan hfs)` 一行接上，编译通过。

## 3. 验收（本机实测）

- 基线：派单锚 **`452a5c7c`**；实际 HEAD **`e311f9f9`**（`452a5c7c` 是祖先；其后
  `295a28a9`/`e311f9f9` 为塔顶 W1 与 docs，与本件 import 面无交集；`lean/Kepler/Text/LocalAuto7W22dM.lean` 在 HEAD 不存在）。
- **RC=0**；error 0；warning 0（`logs/compile.log` 全文仅两条 axioms 行 + `RC=0`）。
- **`#print axioms`**：
```
'Kepler.Text.p22dK_isHypOn_dart' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p21_hL_of_fullySurrounded' depends on axioms: [propext, choice, Quot.sound]
```
  注：本文件 `open Classical` 使 pretty printer 将 `Classical.choice` 缩写为 `choice`，同一条公理；零 `sorryAx`。
- **禁词**：`grep "sorry\|admit\|native_decide\|axiom"` 仅命中文件尾两条 `#print axioms`（行 100–101）。
- **注释 depth ≤1**：头注 `/- … -/`、尾注 `/-! … -/`，无嵌套 `/-`。
- **`git apply --check` PASS**（`logs/apply_check.log`，RC=0；patch 带 `lean/` 前缀）。
- **主仓 tracked 零改动**：`git status --porcelain` 空。
- 编译方式：`cd lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" &&
  nice -n 19 lake env lean -R /tmp/hsimple-wire -o …/LocalAuto7W22dM.olean
  /tmp/hsimple-wire/Kepler/Text/LocalAuto7W22dM.lean`（单文件；未跑 `lake build`/闸/仪器；
  编译时 `bin/lean` 2 个，低于门限 3）。

## 4. import 面

`LocalAuto7W22dK`（`p22dK_H1_simple`、`p22c2_f_surr_localization_cond_full`；传递带入
dG/c3b/ciino/AzimBridge/ConformingAuto1）、`LocalAuto7W22dJ`（`p22dJ_convexLocalFan_p2`）、
`LocalAuto7W22dI`（`p22d_closedWedge`）、`TameLp`（`hypermapOfFanTl`/`dartsTl_eq`）。
无环，未 import PA18 / W21（W21 仅用于探针 P4 的判据验证）。

## 5. 边界

- 目标件与 W21 `hL` 逐字同型（探针 P4 直接喂 `p21_fully_surrounded_perimeter_bound`），
  perimeter 根面最后一槽已可一行消费。
- 未改动任何陈述/定义；无 SF/DEF-FIX 需求；无 BLOCKED/UNRESOLVED。
- 已知遗留（非本件）：W21 的 `hNKE` 槽仍由调用方供给。

## 6. 文件清单（`~/c17_backup/lane_snapshots/w21-hL-wire/`）

```
patch.diff                 # +103/−0，lean/Kepler/Text/LocalAuto7W22dM.lean
DELIVERY.md                # 本文件
LocalAuto7W22dM.lean       # 成品副本（md5 d2e245ca10660ce4f2098a8420198280）
BASE_COMMIT.txt            # e311f9f9（实测 HEAD）+ 452a5c7c（派单锚）
MD5SUMS
logs/compile.log           # RC=0 + 两件 axioms
logs/probe_M.log           # P0–P4 探针 RC=0
logs/probe_M.lean          # 探针源（含 W21 一行接线）
logs/apply_check.log       # apply-check RC=0
```

落库建议：主仓 `git add -N lean/Kepler/Text/LocalAuto7W22dM.lean` → `git apply patch.diff`
→ 闸 `bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W22dM.lean p21_hL_of_fullySurrounded`。
