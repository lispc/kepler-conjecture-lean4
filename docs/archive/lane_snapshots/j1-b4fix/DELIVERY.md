# DELIVERY — 车道 `j1-b4fix`（J1-B4 收口：`rot_parts` 落岛）

- 状态：**GREEN（岛编译 RC=0、零 error / 零 warning、零 sorry、标准三公理）**
- 件数：**1 件**（`Kepler.Text.Reduction4IdxRot.rotParts`）
- 基线 HEAD：`bea0b7c4`（主仓 tracked 零改动，`git status --porcelain` 输出 0 行）
- 产物：
  - `Reduction4IdxRot.lean`（86 行 / 4,121 B）
  - `patch.diff`（**相对 `lean/` 根**，`a/Kepler/...` 路径；`git apply --check` 已验证）
  - `logs/`：`compile_r1.log`（修前 1 处残余）、`compile_final.log`、`probe_olean.log`、
    `diff-vs-draft.diff`、`draft_original.lean`
- patch sha256：`5a36fbf8564ef302d25cd656a236f43e5af3408a8c571004f237b9fd76f1d559`

## §1 验收证据（原始输出，逐字）

岛编译命令（工作根 `/tmp/j1-b4fix`，`-o` 指 `/tmp`，主仓零写入）：

```
cd /tmp/j1-b4fix
LEAN_PATH="$(cat lean_path.txt):/tmp/j1-b4fix/oleans" \
  nice -n 19 ~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean \
  -o /tmp/j1-b4fix/oleans/Kepler/Text/Reduction4IdxRot.olean \
  /tmp/j1-b4fix/Kepler/Text/Reduction4IdxRot.lean
```

`logs/compile_final.log` 全文（`echo EXIT=$?` = **0**；`grep -cE "error|warning"` = **0**）：

```
'Kepler.Text.Reduction4IdxRot.rotParts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

olean 回灌探针（`import Kepler.Text.Reduction4IdxRot`，`logs/probe_olean.log` 全文，EXIT=0）：
其中 `Kepler.Text` 根用 symlink 合并根 `/tmp/j1-b4fix/mroot`（主仓 olean 树只读链接 + 本件 olean 副本）：

```
Kepler.Text.Reduction4IdxRot.rotParts : ∀ (L : Kepler.Graphs.fgraph ℕ) (hL : Kepler.Assembly.GoodList L)
  {N : List (List Kepler.Text.Reduction5.Dart)},
  Kepler.Text.ChainLists.normalList L hL N →
    ∀ {r : List Kepler.Text.Reduction5.Dart},
      r ∈ N →
        ∀ {p : List Kepler.Text.Reduction5.Dart},
          p ∈ Kepler.Text.Reduction5.parts L r → ∃ k, List.take p.length (r.rotate k) = p
'Kepler.Text.Reduction4IdxRot.rotParts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

结论：**`#print axioms` = `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`**；
源文件 `grep -nE '\b(sorry|admit|axiom|native_decide)\b'` = 0 命中（注释中亦无）。

## §2 六组错误 ①→⑥ 的处置（含一处机器证据驱动的替换）

| # | DELIVERY-B4 修法 | 实际处置 |
|---|---|---|
| ① | opens 缺 `partsAllNonnil` | 已加：`open Kepler.Text.MoreLemma2Island2 (partsFlatten partsAllNonnil partsNonnil uniqParts)`；`hpne := partsAllNonnil L r p hp` 保留（HOL `parts_all_nonnil` 同源事实）。 |
| ② | `\|>.length` 优先级 | 采用的最简路不需要 `hpos`，该表达式已整体删除（等价于全括号化后不再使用）。 |
| ③ | `headD [] = [0]'` 非 rfl | **不成立需要**：改用 `List.drop_eq_getElem_cons` 直接把 `drop k` 拆成 cons，`headD` 从证体消失。 |
| ④ | `rotate = []` 支 `hhead.symm` + hpne | 同上：`hcons` 由 `hklt` 保证 `drop` 非空，无空支。 |
| ⑤ | hfl 的 headD 换形用 `List.cons_headD_tail` | **机器证据：本 Mathlib（v4.32.2）无 `List.cons_headD_tail`**（`grep` 全 mathlib 零命中）。改用 `hcons`（`hfl` 一行 `rw [hcons]; rfl`）。 |
| ⑥ | hrot/hfl 对齐改 `exact hfl.symm.trans (by rw [hk2, partsFlatten])` 形 | 按形落为 `h1.symm.trans hfl`，其中 `h1 : flatten_rot = r.rotate k2` 由 `rw [hk2, partsFlatten L hun hne]` 收口。 |

核心换形（`Reduction4IdxRot.lean:60-65`）：

```lean
  have hcons : (parts L r).rotate ((parts L r).idxOf p)
      = p :: ((parts L r).drop ((parts L r).idxOf p + 1) ++
              (parts L r).take ((parts L r).idxOf p)) := by
    rw [List.rotate_eq_drop_append_take (Nat.le_of_lt hklt),
      List.drop_eq_getElem_cons hklt, getElem_idxOf hp]
    rfl
```

说明：第 1 轮（`logs/compile_r1.log`）只剩 1 处 unsolved goal —— `(p :: a) ++ b` 与
`p :: (a ++ b)` 的括号形差（`rw` 不做 cons/append 结合归一）；补一行 `rfl` 后第 2 轮全绿。
这是 ①→⑥ 之外唯一的增量，属机器证据驱动的等价重排，不改陈述、不加公理。

## §3 落库对表（交编排者）

- 应用：`cd lean && git apply -p1 < ~/c17_backup/lane_snapshots/j1-b4fix/patch.diff`
  （新文件，`git add -N` 可省——patch 自带 `new file mode`；已在主仓 `git apply --check` = OK，
  且在一次性 scratch 仓 roundtrip 后与源文件 `cmp` 逐字节相同）。
- 闸：`cd lean && bash scripts/auto_gate.sh Kepler/Text/Reduction4IdxRot.lean Kepler.Text.Reduction4IdxRot.rotParts`
- 本件零删除、零改动既有文件（纯新增 1 文件），`source` 面 = `lean/Kepler/Text/Reduction4IdxRot.lean`。

## §4 范围边界 / UNRESOLVED

- `mem_ifbetwn_hd`（reduction4.hl:4046）/ `mem_ifbetwn_tl_extend`（:4123）：按
  DELIVERY-B4 与 B3 勘误仍 **J2 锁**（经 `ifbetwn_indexf` → `Reduction2.indexf_rotn_alt`），
  本批未碰，无新增 sorry。
- 岛编译 LEAN_PATH 观察（供后续车道省时）：Lean 4.32.2 在本机对「模块 olean 只存在于
  LEAN_PATH 靠后根」的 import 会报 `object file ... does not exist`（报首个根的路径）。
  可行做法是把本件 olean 放进一个 symlink 合并根并置于 LEAN_PATH 首位（本车道 `mroot` 做法），
  或直接把本件 olean 与源放同根。不是代码问题，纯工具链行为记录。
- 主仓零写入自检：`git status --porcelain` = 0 行（HEAD `bea0b7c4`）；未运行 `lake build` /
  `auto_gate.sh` / 地图仪器；同一时刻仅 1 个 `bin/lean` 进程（起编前 `pgrep` 轮询清零，
  期间为避让 `j3def` 车道等待 15s）。
