# DELIVERY — 车道 hsimple-wire（W22d-K：`f_surr_localization` 全消槽形）

## 0. 一句话结论

新件 `lean/Kepler/Text/LocalAuto7W22dK.lean`（97 行，+97/−0）交
`p22c2_f_surr_localization_cond_full`：`hcard`/`hsimple`/`hno` 三槽全部自动填，
只剩 `hfs : FullySurrounded V E`。`#print axioms` 两件均
`[propext, Classical.choice, Quot.sound]`，零 `sorryAx`；RC=0，0 error 0 warning；
`git apply --check` PASS（基线 HEAD `fd554fb5`）。

## 1. 交付件表

| 件 | 行 | 内容 | axioms |
|---|---|---|---|
| `p22dK_H1_simple` | 32–72（~41 行） | `FullySurrounded → conforming`（`p22a`+`p22b`）→ `SRPRNPL` 给 `hypermapOfFan` 的 `Simple` → 四映射 + darts 等式经 `Simple_congr_inst` 传到同 `(V,E)` 的 `H1` | 标准三 |
| `p22c2_f_surr_localization_cond_full` | 74–90（~17 行） | `hcard = p22c3_hcard_bridge`；`hsimple = p22d_locSimple_hypermap … (le_of_lt hcard) (p22dK_H1_simple …)`；`hno = p22c2_noSlot_slice`；末行 `exact p22c2_f_surr_localization_cond …` | 标准三 |

总 97 行（≤150；正文 91 行 + 尾探针 6 行）。公开名均 `p22dK_`/既有 `p22c2_` 前缀；
无新增私有定义；无 `set_option`。

## 2. 实例解法：(ii) `Simple_congr_inst`（探针先验）

派单的实例陷阱已复现并绕开。**未提 `fanHyp`**（private，不可命名）。探针
`/tmp/hsimple-wire/probe.lean`（60 行，完整 `p22dK_H1_simple` 体）先于正式件编译，
**RC=0 零错误**（`logs/probe.log`），结论：

- **P1**：`SRPRNPL hfan hconf` 在期望类型
  `@Hypermap.Simple (V3×V3) (fun a b => instDecidableEqProd a b) (hypermapOfFan 0 V E hfan)`
  下直接 elaboration 成功 ⇒ `SRPRNPL` 结论正是 `instDecidableEqProd` 实例。
- **P2**：`H1` 的 binder 实例由本文件合成（`dartDecEq3`），点投影只在 `H1` 上用。
- **P3**：`Simple_congr_inst` 跨 `instDecidableEqProd ↔ dartDecEq3` 可用；
  `Finset`/`Equiv.Perm` 类型不含实例，故四条 `@`-形等式合法。

四条等式来源（全部落库、公开）：
| 槽 | 桥 | 与 `IsHypOn_p10` 的合并 |
|---|---|---|
| darts | `dartsLA1 0 V E hfan`（AzimBridge:187）| `← hno0`（`hno_of_no_isolated` + `p22a_fs_has_edge`）、`← h1.1`，再 `Finset.coe_injective` |
| nodeMap | `nnOfHyp_p3_eq_nodeMapLA1_fun hfan`（AzimBridge:386）| `h1.2.2.1.symm` |
| faceMap | `ffOfHyp_p3_eq_faceMapLA1_fun hfan`（AzimBridge:360）| `h1.2.2.2.symm` |
| edgeMap | `eeOfHyp_p3_eq_edgeMapLA1_fun hfan`（AzimBridge:379）| `h1.2.1.symm` |

未走 (i)（全部 `@Hypermap.darts …` 硬钉）与 (iii)（`SimpleTl` 需 `dartDecEq2` 再跨到
`dartDecEq3`，多一跳且无必要）；`p22d_simple_congr` 是单实例签名，跨实例不可用，
故按派单回 `Simple_congr_inst`。

## 3. 验收（本机实测，基线 HEAD `fd554fb5`）

- **RC=0**；error 0；warning 0（`logs/compile.log` 全文仅两条 axioms 行 + `RC=0`）。
- **`#print axioms`**（`logs/compile.log`）：
```
'Kepler.Text.p22dK_H1_simple' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.p22c2_f_surr_localization_cond_full' depends on axioms: [propext, choice, Quot.sound]
```
  注：本文件 `open Classical` 使 pretty printer 把 `Classical.choice` 缩写为 `choice`；
  与 `[propext, Classical.choice, Quot.sound]` 同一条公理。零 `sorryAx`。
- **禁词**：`grep "sorry\|admit\|native_decide\|axiom"` 仅命中文件尾两条 `#print axioms`
  探针（行 94–95）；无 `axiom`/`sorry`/`admit`/`native_decide` 声明。
- **注释 depth ≤1**：头注 `/- … -/` 与尾注 `/-! … -/`，正文无 `/-` 嵌套。
- **`git apply --check` PASS**（`logs/apply_check.log`，RC=0；patch 带 `lean/` 前缀）。
- **主仓 tracked 零改动**：`git status --porcelain` 空。
- 编译方式：`cd lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" &&
  nice -n 19 lake env lean -R /tmp/hsimple-wire -o …/LocalAuto7W22dK.olean
  /tmp/hsimple-wire/Kepler/Text/LocalAuto7W22dK.lean`（单文件，未跑 `lake build`/闸/仪器；
  编译时 `bin/lean` 2 个，低于 3 的门限）。

## 4. import 面（全部已有落库件，无环）

`LocalAuto7W22dG`（hsimple 桥）、`LocalAuto7W22c3b`（hcard 桥）、`LocalAuto7W22a`/`b`
（conforming/fan80）、`LocalAuto7W22ciino`（hno 槽，传递带入 `ciib` 的条件形）、
`ConformingAuto1`（`SRPRNPL`）、`AzimBridge`（`@`-显式四桥 + `hno_of_no_isolated`）。
未 import `LocalAuto7W22dJ`（本单不需要）。

## 5. 消费关系与边界

- 目标件结论与 `p22c2_f_surr_localization_cond`（`LocalAuto7W22ciib.lean:43`）的
  5 合取结论逐字同型；本件只是在 `hfs` 之外把三个槽闭掉。已消 `hcard`/`hsimple`/`hno`；
  **`hfs` 按设计保留**（HOL 该节前提）。
- 未改动任何陈述/定义；无 SF/DEF-FIX 通道需求；无 BLOCKED 项，无 UNRESOLVED。

## 6. 文件清单（`~/c17_backup/lane_snapshots/hsimple-wire/`）

```
patch.diff                 # +97/−0，lean/Kepler/Text/LocalAuto7W22dK.lean
DELIVERY.md                # 本文件
LocalAuto7W22dK.lean       # 成品副本（md5 7a709e0c376dd8869066b4856c54dda6）
BASE_COMMIT.txt            # fd554fb5
MD5SUMS
logs/compile.log           # RC=0 + 两件 axioms
logs/probe.log             # 实例探针（P1/P2/P3）RC=0
logs/apply_check.log       # apply-check RC=0
```

落库建议：主仓 `git add -N lean/Kepler/Text/LocalAuto7W22dK.lean` → `git apply patch.diff`
→ 闸 `bash scripts/auto_gate.sh Kepler/Text/LocalAuto7W22dK.lean p22c2_f_surr_localization_cond_full`。
