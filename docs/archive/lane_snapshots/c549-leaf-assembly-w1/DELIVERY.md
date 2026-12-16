# DELIVERY — `c549-leaf-assembly-w1` (C549 G0：叶装配墙 probe，go/no-go)

车道：`c549-leaf-assembly-w1`（用户 2026-11-30 明批：接受 OVER-BAND；只做 `nliLp_5490182221`；
失败即停）。工作区 `/tmp/c549-leaf-assembly-w1/`；交付
`~/c17_backup/lane_snapshots/c549-leaf-assembly-w1/`。
**主仓 tracked 零改动（本车道零写入）**：开工时 `git status --porcelain` 为空；收工时出现
21 个 `M` 条目（2704 deletions，mtime 16:32:51，`LocalAuto*/PackingAuto*`）——**非本车道**，
系并发车道/编排者活动；本车道全部产出在 `/tmp/c549-leaf-assembly-w1/` 与本快照，
原样记录于 `logs/git_status_end.txt`。`.lake`/`.lake-432` 只读；冻结 kit 未改；不落库、不 push。

## 0. 结论（一句话）

**GO**：Step-4/PR-70 的 `maxRecDepth` 墙可在**默认深度**下绕过，且不抬 option、不加公理、
不改叶数据/陈述、不改库。3/3 叶（1125 角叶 + 0/1747 浅叶）的叶定理 rc=0、0 error、
`#print axioms` = `[propext, Classical.choice, Quot.sound]`。

墙的真实机制（新钉死，与既有"大常量当项"表述不同）：应用 `checkNLI6_sound` 到具体
`sStepC` 时，结论里的结构投影 `SJet.f (sRoot … sStepC)` 被 elaborator `whnf`；
`SJet.f` 强制展开 `sRoot` → `match Fold sStepC cert.nodes []` → 具体 step 把 93 节点
DAG 在 elaborator 里整折一遍（diagnostics 实测 `Fold ↦ 83`、`sStepC ↦ 83`）→ 默认
`maxRecDepth` 打爆。陈述类型本身不触发（`#check (fun x => …f x)` 干净）。

采用的修法：证明内 `generalize h : sStepC = s` 把具体 step 抽象为局部变量（变量 step 的
`Fold` 展 1 步即 stuck），`checkNLI6_sound … s (h ▸ hstepC) c549Check` 在变量形上闭合，
`exact hh` 由 `generalize` 传输回原陈述。零 attribute、零 option。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `lean/Assembly1125.lean` | G0 叶 1125 装配（`c549_leaf_1125`，`generalize` 修法，`#print axioms`） |
| `lean/Assembly0_1747.lean` | 同法，叶 0 / 1747（`c549_leaf_0` / `c549_leaf_1747`） |
| `lean/VerifyImport.lean` | 从 olean 下游导入两 assembly 模块并重打三件 axioms（rc=0） |
| `leaves/C549NLI{1125,0,1747}.lean` | 输入叶模块原样副本（与 `c549-nlicert-emit-w1/emitted/` 逐字节同，SHA 见 §5） |
| `probes/` | ProbeA–I + `C549NLI1125I.lean`（候选矩阵的全部源；含失败形态） |
| `GATE.md` | 候选矩阵 + rc + 机制 diagnostics + axioms 原文 + 资源 |
| `logs/` | 每次编译的 `.log`（rc/time/RSS）、`.log.out`（error/axioms 原文）、`.log.time` |
| `work/compile.sh` | 4.36 单文件岛协议 + guard 包装（本车道实际使用） |
| `work/baselp.txt` | 4.36 依赖池 LEAN_PATH 基座（main `.lake/packages` + `.lake` + toolchain） |
| `work/reproduce.sh` | 从交付副本一键重跑叶 + assembly + 下游探针 |
| `SHA256SUMS` | 全交付文件哈希；`find -type l` = 0 |

**无 `patch.diff`**：本车道不需要库侧声明；装配模块只 import 叶模块 + `checkNLI6_sound`，
属 lane 数据，不落库（叶模块本身也不在库内）。

## 2. 叶定理（交付原文）

```lean
-- lean/Assembly1125.lean（0/1747 同形）
theorem c549_leaf_1125 :
    ∀ x ∈ ctxC.D, 0 < ((sRoot c549Cert ctxC sStepC : SJet ctxC.D ctxC.c ctxC.wQ)).f x := by
  generalize h : sStepC = s
  have hh : ∀ x ∈ ctxC.D, 0 < ((sRoot c549Cert ctxC s : SJet ctxC.D ctxC.c ctxC.wQ)).f x :=
    checkNLI6_sound preC c549Cert ctxC s (h ▸ hstepC) c549Check
  exact hh
```

- 陈述 = `c549LeafAux sStepC hstepC` 的同一陈述（`c549-nlicert-emit-w1` 的 `emitted/C549NLI1125.lean:275-281`
  形态），未改。`#print`（`probes/PrintStmt.lean`、`logs/print_stmt.log.out`）类型行逐字为该陈述；
  证明值为 `checkNLI6_sound` 的具体实例化（step = `sStepC`，`hstep` = `hstepC` 的恒等 `Eq.rec`），
  说明 `generalize` 只在 elaboration 期起作用，最终项仍是具体实例。
- 语义：证书根 = `neg(node 91)`，`0 < root.f x` ⟺ 节点 91 函数为负，即 C549 `fn91 = fn86 + fn90 =
  dihatn_x − 1.893` 的 `< 0`（与 mv2 角叶 `c549_corner_leaf_pass` 同数学内容）。
  `(sRoot …).f` 与 legacy `fn91` 的**表达式等式**不在本车道（G1 陈述桥）。
- 上游三件（`c549Check`/`hstepC`/`c549LeafAux`）全标准三，未改。

## 3. 证据（详见 GATE §2–§3）

- 1125：`logs/asm1125_gen.log` rc=0（10.04 s / 6.87 GB），`.out` = 标准三；
- 0/1747：`logs/asm0_1747_gen.log` rc=0（4.37 s / 5.87 GB），`.out` = 两条标准三；
- 下游 olean 复探：`logs/verify_import_final.log` rc=0，三条 axioms 原文与上一致；
- 三叶重编：`logs/leaf{1125,0,1747}.log` rc=0（各 ~11.2–11.8 s / ~6.9 GB），
  `c549Check` = `[propext]`、`hstepC`/`c549LeafAux` = 标准三；
- 失败形态矩阵（12 项）与机制 diagnostics（`Fold ↦ 83`、`sStepC ↦ 83`）见 `GATE.md` §2；
- 交付 assembly/leaf 文件中 `set_option maxRecDepth` / `sorry` / `axiom` / `admit` /
  `native_decide` 命令计数均 **0**（`GATE.md` §4）。

## 4. 岛与复现

- 岛 = `/tmp/c549-leaf-assembly-w1/island/leanroot`：**复制式**取自
  `c549-nlicert-emit-w1` 的岛（该岛本身是主仓 4.36 `.lake` Kepler 全量 olean 的复制，
  0 symlink；其 `AtanN/Sound/Steps.lean` 与主仓 HEAD `522d8519` 的三个源 **SHA256 逐字节相同**，
  见 §5）。
- `LEAN_PATH = $ROOT:/tmp/shard-precompile-436-w2/island/build/lib:BASELP`（首 entry 自含完整
  `Kepler/` 树，PR-9/PR-36 纪律）；岛内 0 symlink（实测）。
- 复跑：`cd ~/c17_backup/lane_snapshots/c549-leaf-assembly-w1 && LANE=/tmp/c549-leaf-assembly-w1
  ./work/reproduce.sh`（需先按 `work/reproduce.sh` 头部注释准备岛与叶路径）。
- 实际编译入口：`work/compile.sh <src.lean> <out.olean> <log>`（`-R $ROOT`、`nice -n 19`、
  `/usr/bin/time -l`、guard；非 exec，PR-37 合规）。

## 5. 信任与哈希

- `#print axioms` 原文（三件）：
  `c549_leaf_1125` / `c549_leaf_0` / `c549_leaf_1747` 均
  `[propext, Classical.choice, Quot.sound]`。
- 叶源与输入快照逐字节同：`C549NLI1125.lean a89d9632…`、`C549NLI0.lean 449caabd…`、
  `C549NLI1747.lean da1f8c3b…`（`SHA256SUMS` 可复算）。
- 岛内 NLI6 三源（`AtanN`/`Sound`/`Steps`）与主仓 HEAD 同：
  `0cd75c92…` / `320331d8…` / `dba82c47…`。
- 交付 `find . -type l` = 0；`SHA256SUMS` 覆盖全部交付文件。

## 6. 止损与偏离记账（§7 / §7.2）

- 结构尝试 3 轮内收敛：① PR-70 H1 字面式（直接项 / `have` / `#check` / lambda / wrapper /
  `let`）全部 maxRecDepth；② attribute 路线（`[irreducible] sStepC`/`sRoot`，local）rc=0；
  ③ `generalize` + 传输（采用，零 attribute）rc=0。新增交付行数 ~90（两个 assembly + 探针源）。
- **不是数学判否**：本车道只判"装配墙是否可在默认深度绕过"。`fn91` 表达式桥、cover、全盒装配
  均未测，归 G1。
- 未抬 `maxRecDepth`、未加 `sorry/axiom/native_decide`、未改叶数据/陈述、未动主仓。
