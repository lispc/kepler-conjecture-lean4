# NLI P5-a — 旧路径 import 全量切新路径 + 删 58 shim（车道 nli-p5-cleanup-w1）

> 基线：主仓 HEAD `df999f08`（工作树干净）。车道工作树 `/tmp/nli-p5-cleanup-w1`
> （`git worktree add … df999f08`）。池 `/tmp/nli-p5-pool`（`cp -Rc` 自 `/tmp/nli-p4-pool`）。
> 工具链 4.32.2。**未 commit / 未 push / 未 reset；主仓 tracked 零改动**（`git status --porcelain | wc -l` = 0）。
> 交付物：本文件 + `patch.diff` + `logs/`（含每模块编译 stdout/stderr、探针源码与输出、闸原始输出）。

## 0. 一句话结论

**146 条旧 import 边（78 文件）全部切到 P2 新路径，58 个旧路径 shim 已删，零声明/陈述/定义改动**：
69 个非 legacy 模块 + `Kepler.Final` 在 4.32 池内 **70/70 RC=0、errs=0**（sum wall 1,508 s + Final 5 s）；
根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 与 P5 前基线**逐字节相同**
（589 行 = 585 native + 标准三 + `sorryAx`，两份 sha256 同 `b2b6ebff…`，diff 0 字节）；
两道静态闸 PASS（`Final` 闭包 **9,199 → 9,165（−34）**、default **885 不变**；census 七项数字全等）；
patch 在 pristine `df999f08` 上 `git apply --check` PASS、apply 后 **tree SHA 与车道 index 全等**。

## 1. 改动面（精确计数）

| 项 | 数量 | 证据 |
|---|---:|---|
| 修改文件（只改 import 行） | **78** | `git status --porcelain` = `78 M` |
| 删除文件（58 个旧路径 shim） | **58** | = `58 D`；`test -e` 逐个 0/58 存在 |
| diff 文件总数 | **136** | `git diff --cached --stat` 尾行 |
| 新增行 / 删除行 | **+146 / −262** | = 146 条 import 替换 + 58×2 shim 行 |
| 正文（非 import 行）改动 | **0** | `logs/diff_assert.txt`：`BAD non-import changed lines outside deletions: 0` |
| 声明/陈述/定义改动 | **0** | 同上（改动行只可能是 `import` 行）|

`git status --porcelain | awk '{print $1}' | sort | uniq -c` →
```
  58 D
  78 M
```

## 2. 映射用法与机械复核

**映射源**：`~/c17_backup/lane_snapshots/nli-p2-move-w1/DELIVERY.md` §2 表（58 行 `old → new`），
用脚本切表存为 `/tmp/p5_map.tsv`（副本 `logs/mapping_58.tsv`，58 行，new 侧无重复：`cut -f2 | sort | uniq -d` 为空）。
**没有猜任何一行**；替换是纯字面表驱动。

复核（全部 PASS）：

1. **HEAD 里 58 个 shim 逐字节核对**：每个文件 == `/- Shim: moved to \`<new>\` (NLI reorg P2). -/` + `import <new>` 两行，
   且 `<new>` 与映射表一致 → `58 / 58`（`logs/shim_content_assert.txt`）。
2. **146 条边指向的 58 个新模块源文件全部存在** → `MISSING source files for new modules: 0`
   （`logs/newmods_exist.txt`）。
3. **替换只动 import 行**：正则 `^(\s*import\s+(?:public\s+|private\s+|meta\s+)*)([A-Za-z0-9_.]+)(.*)$`，
   仅当 group2 ∈ 映射表时替换 group2，**group3（含 `--` 尾注释与空格）原样保留**。
   第一遍命中 131 条（裸 import）；15 条带 `-- 尾注释` 的 import 因正则过严未命中，放宽后第二遍补上 →
   **146/146**（`files_changed=5 lines_changed=15`；两遍合计 146）。逐字节核对：`added import lines: 146`。
4. 每个被改文件的 `+` 行数 == `−` 行数（一进一出，无增删行）→ `logs/diff_assert.txt`。

## 3. 边清单与工单数字对表（实测为准）

`logs/edges_scan.txt` 原始输出：
```
TOTAL edges=146 files=78
LEGACY edges=28 files=9
NONLEG edges=118 files=69
```

**与工单的差**：工单写 `69 文件/119 边` + `9 文件/27 边`（合计 78/146）。
实测 **69/118 + 9/28**，**文件集与总数 146 完全一致**，差 1 是工单把 legacy 边算少了：
legacy 9 文件实为 IysClose 2 + BoxTreeR3Probe 2 + FhbFloorMono 1 + GateBatchA 5 + **B 6** +
C 5 + D 5 + Probe1 1 + ZTGPruneGlue0011 1 = **28**（工单的 119 是 `146−27` 的推导值，非独立计数）。
同源推导：工单「50 moved + 19 external」= 实测「51 个 `lean/Kepler/Nli/` 路径文件（其中 43 个是
58-map 新路径模块 + 7 个 P2 legacy 拉回件〔NliBanks14/G4Residual/Wt0/FhbG3posEndpoint/IyouSharpV2/
S2aConsumerKit/S2aSupplyKit〕+ 1 个 P4 的 `Nli/Assembly/Nli`）+ 18 个外部非 legacy 文件」，只因工单把
`Kepler/Nli/Assembly/Nli.lean` 归为 external（它在路径上属 `Nli/`）而差 1。**建议账本以本节数字为准。**

legacy 9 文件 / 28 边逐条（文件:行 + 被替换的旧模块；新模块见映射表）：

| 文件 | 行 | 旧模块 |
|---|---:|---|
| `lean/legacy/Kepler/Interval/Cases/IysClose.lean` | 27 | `Kepler.Text.TskXLLIPLSLemmas` |
| `lean/legacy/Kepler/Interval/Cases/IysClose.lean` | 28 | `Kepler.Text.PackIneqTskXLLIPLS` |
| `lean/legacy/Kepler/NliKit/BoxTreeR3Probe.lean` | 29 | `Kepler.NliKit.BoxTree` |
| `lean/legacy/Kepler/NliKit/BoxTreeR3Probe.lean` | 30 | `Kepler.NliBanks20` |
| `lean/legacy/Kepler/Text/FhbFloorMono.lean` | 43 | `Kepler.NliBanks17` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean` | 14 | `Kepler.Text.Ox3q1hChainBatch6` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean` | 15 | `Kepler.Text.Ox3q1hChainBatch1` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean` | 16 | `Kepler.Text.Ox3q1hLin46` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean` | 17 | `Kepler.Text.Ox3q1hChainSplit1` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean` | 18 | `Kepler.Text.Ox3q1hChainSplitKit` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` | 14 | `Kepler.Text.Ox3q1hChainBatch6` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` | 15 | `Kepler.Text.Ox3q1hChainBatch1` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` | 16 | `Kepler.Text.Ox3q1hLin46` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` | 17 | `Kepler.Text.Ox3q1hChainSplit2` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` | 18 | `Kepler.Text.Ox3q1hChainSplit1` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean` | 19 | `Kepler.Text.Ox3q1hChainSplitKit` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean` | 14 | `Kepler.Text.Ox3q1hChainBatch6` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean` | 15 | `Kepler.Text.Ox3q1hChainBatch1` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean` | 16 | `Kepler.Text.Ox3q1hLin46` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean` | 17 | `Kepler.Text.Ox3q1hChainSplit2` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean` | 18 | `Kepler.Text.Ox3q1hChainSplitKit` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean` | 14 | `Kepler.Text.Ox3q1hChainBatch6` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean` | 15 | `Kepler.Text.Ox3q1hChainBatch1` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean` | 16 | `Kepler.Text.Ox3q1hLin46` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean` | 17 | `Kepler.Text.Ox3q1hChainSplit2` |
| `lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean` | 18 | `Kepler.Text.Ox3q1hChainSplitKit` |
| `lean/legacy/Kepler/Text/TaylorSecond/Probe1.lean` | 3 | `Kepler.Text.NliQitnpea12ArctanSeries` |
| `lean/legacy/Kepler/Text/ZTGPruneGlue0011.lean` | 46 | `Kepler.Text.BernsteinLeaf0011` |

非 legacy 69 文件 / 118 边的完整 per-file 清单：

```
internal-50 files: 50 edges: 62
external-19 files: 28 edges: 84

-- internal (50) --
 3  lean/Kepler/Nli/Banks/Cell3/NliBanks18.lean
 3  lean/Kepler/Nli/Banks/Cell3/NliBanks19.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks20.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks22.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks23.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks24.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks25.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks26.lean
 1  lean/Kepler/Nli/Banks/Cell3/NliBanks27.lean
 3  lean/Kepler/Nli/Banks/Cell3/NliSqrt8.lean
 1  lean/Kepler/Nli/Banks/Cell3/Wt2A.lean
 1  lean/Kepler/Nli/Banks/Rest/FhbEtaCurve.lean
 1  lean/Kepler/Nli/Banks/Rest/FhbG3posCurve.lean
 1  lean/Kepler/Nli/Banks/Rest/FhbG3posEndpoint.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks13.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks14.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks17.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks3.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks4.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks5.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks6.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks7.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks8.lean
 1  lean/Kepler/Nli/Banks/Rest/NliBanks9.lean
 1  lean/Kepler/Nli/Banks/Rest/NliQitnpea.lean
 1  lean/Kepler/Nli/Banks/Tsk/IyouSharpV2.lean
 1  lean/Kepler/Nli/Banks/Tsk/NliBanks15.lean
 1  lean/Kepler/Nli/Banks/Tsk/NliBanks16.lean
 1  lean/Kepler/Nli/Banks/Tsk/PackIneqTskXLLIPLS.lean
 1  lean/Kepler/Nli/Banks/Tsk/PackIneqTskXLLIPLSClose.lean
 1  lean/Kepler/Nli/Banks/Ztg/G4Residual.lean
 1  lean/Kepler/Nli/Banks/Ztg/NliBanksZTGIJCF4Bounds.lean
 1  lean/Kepler/Nli/Banks/Ztg/NliBanksZTGIJCF4Dih.lean
 1  lean/Kepler/Nli/Banks/Ztg/NliBanksZTGIJCF4Route.lean
 2  lean/Kepler/Nli/Kernels/Cell3/Wt0.lean
 2  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChain3.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch1.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch2.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch3.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch4.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch5.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainBatch6.lean
 3  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainSplit1.lean
 3  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainSplit2.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hChainSplitKit.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hConcaveKit.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hLin46.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hSliceRebate.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/S2aConsumerKit.lean
 1  lean/Kepler/Nli/Kernels/Ox3q1h/S2aSupplyKit.lean

-- external (19) --
16  lean/Kepler/Assembly.lean
16  lean/Kepler/Nli/Assembly/Nli.lean
 4  lean/Kepler/NliBanks21.lean
 2  lean/Kepler/NliKit/BoxTreeS8Rows.lean
 2  lean/Kepler/NliKit/BoxTreeWt2ARows.lean
 1  lean/Kepler/Text/TaylorSecond/HminusTight.lean
 1  lean/Kepler/Text/TaylorSecond/LeafKit.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15866.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15867.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15868.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15869.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15870.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15871.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15872.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15873.lean
 1  lean/Kepler/Text/TaylorSecond/W1DCAssembly15874.lean
 1  lean/Kepler/Text/Wt1TowerKit.lean
 1  lean/Kepler/Text/ZTGDihKit.lean
 3  lean/Kepler/Text/ZTGJointKit.lean
 2  lean/legacy/Kepler/Interval/Cases/IysClose.lean
 2  lean/legacy/Kepler/NliKit/BoxTreeR3Probe.lean
 1  lean/legacy/Kepler/Text/FhbFloorMono.lean
 5  lean/legacy/Kepler/Text/Ox3q1hGateBatchA.lean
 6  lean/legacy/Kepler/Text/Ox3q1hGateBatchB.lean
 5  lean/legacy/Kepler/Text/Ox3q1hGateBatchC.lean
 5  lean/legacy/Kepler/Text/Ox3q1hGateBatchD.lean
 1  lean/legacy/Kepler/Text/TaylorSecond/Probe1.lean
 1  lean/legacy/Kepler/Text/ZTGPruneGlue0011.lean
```

（`logs/edges.tsv` 为全量 146 行 `file<TAB>line<TAB>old<TAB>new`，可逐行复核。）

## 4. 编译（4.32 池，拓扑序，同时 ≤1 lean，`nice -n 19`）

- 池：`/tmp/nli-p5-pool` = `cp -Rc /tmp/nli-p4-pool`（7.8 GB，**9,442 oleans**，`find -type l | wc -l` = **0**，PR-36）。
- LEAN_PATH（顺序照 P4）：`/tmp/nli-p5-pool` : `lean/.lake-432/build/lib/lean` : 8×
  `lean/.lake-432/packages/{batteries,Qq,aesop,proofwidgets,importGraph,LeanSearchClient,plausible,mathlib}/.lake/build/lib/lean`
  : 4.32.2 toolchain `lib/lean`（完整串见 `logs/probes/env.sh`）。
- 69 模块 DAG 拓扑序（`logs/topo.txt`、`logs/topo_order.json`；Kahn，无环，最长依赖链 6：
  `NliBanks22→NliBanks23→…→NliBanks27`）。
- 命令：`cd /tmp/nli-p5-cleanup-w1/lean && nice -n 19 env LEAN_PATH="$CAND_PATH" lean -o /tmp/nli-p5-pool/<Mod>.olean <Mod>.lean`；
  驱动 `logs/probes/compile_all.sh`（内嵌 `[ $PPID = 1 ] → 自杀` 孤儿检查，**无 `exec`**，`STOP_ON_FAIL`）。
- 每模块完整 stdout/stderr：`logs/compile/<module>.{out,err}`；逐条结果 `logs/compile/topo_compile.tsv`。

**结果：69/69 RC=0，errs=0**（`grep -c error` = 0），sum wall **1,508 s ≈ 25.1 min**（11:18:44→11:43:55）。
`Kepler.Final` 另编：**RC=0，5 s，errs=0**（它自身文末的 `#print axioms` 输出 589 行，落在 `logs/compile/Kepler.Final.out`）。

| # | module | RC | errs | wall(s) |
|---:|---|---:|---:|---:|
| 1 | `Kepler.Nli.Banks.Rest.NliBanks13` | 0 | 0 | 4 |
| 2 | `Kepler.Nli.Banks.Rest.NliBanks3` | 0 | 0 | 16 |
| 3 | `Kepler.Nli.Banks.Tsk.NliBanks15` | 0 | 0 | 11 |
| 4 | `Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLS` | 0 | 0 | 5 |
| 5 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hSliceRebate` | 0 | 0 | 6 |
| 6 | `Kepler.Nli.Kernels.Ox3q1h.S2aSupplyKit` | 0 | 0 | 4 |
| 7 | `Kepler.Text.TaylorSecond.LeafKit` | 0 | 0 | 8 |
| 8 | `Kepler.Nli.Banks.Rest.NliBanks14` | 0 | 0 | 4 |
| 9 | `Kepler.Text.Wt1TowerKit` | 0 | 0 | 5 |
| 10 | `Kepler.Nli.Banks.Rest.NliBanks4` | 0 | 0 | 12 |
| 11 | `Kepler.Nli.Banks.Rest.NliBanks5` | 0 | 0 | 16 |
| 12 | `Kepler.Nli.Banks.Rest.NliBanks9` | 0 | 0 | 4 |
| 13 | `Kepler.Nli.Banks.Rest.NliQitnpea` | 0 | 0 | 36 |
| 14 | `Kepler.Nli.Banks.Tsk.NliBanks16` | 0 | 0 | 7 |
| 15 | `Kepler.Nli.Banks.Tsk.PackIneqTskXLLIPLSClose` | 0 | 0 | 9 |
| 16 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainSplitKit` | 0 | 0 | 4 |
| 17 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hConcaveKit` | 0 | 0 | 4 |
| 18 | `Kepler.Nli.Banks.Rest.NliBanks6` | 0 | 0 | 11 |
| 19 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChain3` | 0 | 0 | 4 |
| 20 | `Kepler.Nli.Kernels.Ox3q1h.S2aConsumerKit` | 0 | 0 | 4 |
| 21 | `Kepler.Nli.Banks.Rest.NliBanks7` | 0 | 0 | 9 |
| 22 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch1` | 0 | 0 | 4 |
| 23 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch2` | 0 | 0 | 5 |
| 24 | `Kepler.Nli.Banks.Rest.NliBanks17` | 0 | 0 | 9 |
| 25 | `Kepler.Nli.Banks.Rest.NliBanks8` | 0 | 0 | 7 |
| 26 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch3` | 0 | 0 | 5 |
| 27 | `Kepler.Nli.Banks.Cell3.NliBanks18` | 0 | 0 | 60 |
| 28 | `Kepler.Nli.Banks.Cell3.NliBanks19` | 0 | 0 | 5 |
| 29 | `Kepler.Nli.Banks.Rest.FhbEtaCurve` | 0 | 0 | 7 |
| 30 | `Kepler.Nli.Banks.Tsk.IyouSharpV2` | 0 | 0 | 9 |
| 31 | `Kepler.Nli.Banks.Ztg.NliBanksZTGIJCF4Route` | 0 | 0 | 4 |
| 32 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hLin46` | 0 | 0 | 7 |
| 33 | `Kepler.Text.TaylorSecond.HminusTight` | 0 | 0 | 9 |
| 34 | `Kepler.Text.ZTGDihKit` | 0 | 0 | 4 |
| 35 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch4` | 0 | 0 | 5 |
| 36 | `Kepler.Nli.Kernels.Cell3.Wt0` | 0 | 0 | 6 |
| 37 | `Kepler.Nli.Banks.Cell3.NliBanks20` | 0 | 0 | 183 |
| 38 | `Kepler.Text.TaylorSecond.W1DCAssembly15866` | 0 | 0 | 4 |
| 39 | `Kepler.Text.TaylorSecond.W1DCAssembly15867` | 0 | 0 | 5 |
| 40 | `Kepler.Text.TaylorSecond.W1DCAssembly15868` | 0 | 0 | 4 |
| 41 | `Kepler.Text.TaylorSecond.W1DCAssembly15869` | 0 | 0 | 4 |
| 42 | `Kepler.Text.TaylorSecond.W1DCAssembly15870` | 0 | 0 | 4 |
| 43 | `Kepler.Text.TaylorSecond.W1DCAssembly15871` | 0 | 0 | 4 |
| 44 | `Kepler.Text.TaylorSecond.W1DCAssembly15872` | 0 | 0 | 4 |
| 45 | `Kepler.Text.TaylorSecond.W1DCAssembly15873` | 0 | 0 | 6 |
| 46 | `Kepler.Text.TaylorSecond.W1DCAssembly15874` | 0 | 0 | 5 |
| 47 | `Kepler.Nli.Banks.Rest.FhbG3posCurve` | 0 | 0 | 3 |
| 48 | `Kepler.Nli.Banks.Ztg.NliBanksZTGIJCF4Bounds` | 0 | 0 | 4 |
| 49 | `Kepler.Nli.Banks.Ztg.NliBanksZTGIJCF4Dih` | 0 | 0 | 175 |
| 50 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch5` | 0 | 0 | 4 |
| 51 | `Kepler.Nli.Banks.Cell3.NliBanks22` | 0 | 0 | 18 |
| 52 | `Kepler.Nli.Banks.Cell3.NliSqrt8` | 0 | 0 | 295 |
| 53 | `Kepler.NliBanks21` | 0 | 0 | 7 |
| 54 | `Kepler.Nli.Banks.Rest.FhbG3posEndpoint` | 0 | 0 | 269 |
| 55 | `Kepler.Text.ZTGJointKit` | 0 | 0 | 4 |
| 56 | `Kepler.Nli.Banks.Ztg.G4Residual` | 0 | 0 | 5 |
| 57 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainBatch6` | 0 | 0 | 4 |
| 58 | `Kepler.Nli.Banks.Cell3.NliBanks23` | 0 | 0 | 19 |
| 59 | `Kepler.NliKit.BoxTreeS8Rows` | 0 | 0 | 4 |
| 60 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainSplit1` | 0 | 0 | 8 |
| 61 | `Kepler.Nli.Kernels.Ox3q1h.Ox3q1hChainSplit2` | 0 | 0 | 8 |
| 62 | `Kepler.Nli.Banks.Cell3.NliBanks24` | 0 | 0 | 13 |
| 63 | `Kepler.Nli.Banks.Cell3.NliBanks25` | 0 | 0 | 31 |
| 64 | `Kepler.Nli.Banks.Cell3.NliBanks26` | 0 | 0 | 16 |
| 65 | `Kepler.Nli.Banks.Cell3.NliBanks27` | 0 | 0 | 23 |
| 66 | `Kepler.Nli.Banks.Cell3.Wt2A` | 0 | 0 | 4 |
| 67 | `Kepler.NliKit.BoxTreeWt2ARows` | 0 | 0 | 4 |
| 68 | `Kepler.Nli.Assembly.Nli` | 0 | 0 | 32 |
| 69 | `Kepler.Assembly` | 0 | 0 | 6 |

total modules=69 sum_wall=1508s

墙钟与 P2 基线一致性（同源同件）：`NliSqrt8` 295 s vs P2 296 s；`ZTGIJCF4Dih` 175 s vs 173 s；
`FhbG3posEndpoint` 269 s vs 266 s —— 无劣化。

## 5. 根面验收（589 行逐字节）

| | 命令 | 行数 | sha256 |
|---|---|---:|---|
| 基线（P5 前 `.lake-432`，含 P4 olean） | `LEAN_PATH="$BASE_PATH" lean e2e.lean` | 589 | `b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069` |
| 候选（P5 池：69+Final 全部重编） | `LEAN_PATH="$CAND_PATH" lean e2e.lean` | 589 | `b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069` |

`diff e2e.base.out e2e.cand.out` → **DIFF_RC=0，0 字节**。组成机械计数（`grep -c`）：
`_native.native_decide.ax_` = **585**、`sorryAx` = **1**、`propext|Classical.choice|Quot.sound` 行 = **3**
（即 589 = 585 + 标准三 + `sorryAx`，与工单/AGENTS §1 口径一致）。
探针源码与输出：`logs/probes/e2e.lean`、`e2e.base.out`、`e2e.cand.out`、`e2e.diff`。

## 6. `Kepler.Assembly.textCapstone`

- **4.32 池**：RC=0，`'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]`
  （`logs/probes/textcap.432.out`；探针只 `import Kepler.Assembly`）。
- **4.36 主仓 `.lake` 复跑：未做（不可行，非失败）**。机器证据：`.lake/build/lib/lean/Kepler/` 下
  `find .lake -name 'Assembly.olean'` = **0 命中**（只有 `Kepler/Assembly/{GoodListDefs,IdLists,IneqPilot,LpIneqProps}.olean`），
  `.lake` 是 2026-11-27/28 重建的 **Text-only** 面：`find .lake/build/lib/lean/Kepler -name '*.olean'` = **885**、
  `NliBanks*.olean` = **0**。直接跑即报
  `object file '…/Kepler/Assembly.olean' of module Kepler.Assembly does not exist`（RC=1，
  `logs/probes/textcap.436.err`）。4.36 侧重建 Assembly 需编 NLI/LP 锥（P5-b 规模，AGENTS §4 禁 `lake build`），
  故按工单止损口径记**未做**，不改任何 pin。P4 车道 2026-11-26 曾跑过该探针（其日志存在），
  但 `.lake` 已于 11-27 17:21 重建为 Text-only，oleans 不复存在。

## 7. FQN / 抽样（新路径 import）

`logs/probes/fqn.lean`：**只** `import Kepler.Nli.Assembly.Nli`，RC=0，原始输出：
```
Kepler.Assembly.nliRestJSPEVYT : Kepler.Text.bank_JSPEVYT
Kepler.Assembly.nliTskGXSA : Kepler.Text.bank_TSKAJXYGXSA
Kepler.Assembly.nliCell3Bank : Kepler.Text.cell3_bank
'Kepler.Assembly.nliRestJSPEVYT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliTskGXSA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Assembly.nliCell3Bank' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```
= 两条标准三 + 一条含 `sorryAx`，与工单预期一致。

`logs/probes/banks4.lean`：`import Kepler.Nli.Banks.Rest.NliBanks4`（**新模块名直 import**），RC=0：
```
Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_1 : Kepler.Text.bank_ZTGIJCF4_1_1_1_1
```
（namespace 未变，FQN 仍 `Kepler.NliBanks4.*` —— 与 P2「模块名变、namespace 不变」口径一致。）

## 8. 静态闸（工作树内，原始输出）

### 8.1 `python3 -I scripts/check_acceptance_targets.py` → RC=0
```
[PASS] import 图中存在模块 Kepler.Final
[PASS] Kepler.Final import 闭包规模 ≥ 1000 模块 —— closure = 9165
[PASS] Kepler.Final 不在 defaultTargets（KeplerText/TextCapstone）闭包内 —— default build ≠ 验收 —— default closure = 885, Final closure = 9165
CHECK PASS（0 条 FAIL）
```
全 22 条 PASS 原文见 `logs/acceptance_check.txt`。基线（主仓 `df999f08`，未改）同脚本 = **9,199 / 885**。

**9,199 → 9,165（−34）的机械解释**：闭包里被删的 58 个 shim 只有 **34 个**在 `Kepler.Final` 锥内
（其余 24 个无锥内消费者），故 −34 恰等于锥内 shim 数，零额外损失。注意：**fresh checkout 里
`closure` 会读成 8,932**，因为 221 个 gitignored 生成件（`Kepler/Text/TaylorSecond/W1DC_*`）不在 tree 里；
本车道从主仓把这 221 个 gitignored 生成件按原相对路径复制进工作树后复现 **9,165**
（8,932 + 221 生成件 + 12 个仅经生成件可达的 tracked 件 = 9,165；等价于 9,199 − 34）。
复制的 221 个文件是 **gitignored、不在 patch 里**（patch 的 tree SHA 与 pristine apply 后全等，见 §9）。

### 8.2 `python3 -I scripts/sorry_census.py --check --no-tsv` → RC=0，`CHECK PASS`
```
lean files scanned        : 11423
repo-token (非 comment)   : 43421  in 210 files  (另有行注释 token 33，不计入总数)
cone-token (Kepler.Final import closure, 非 comment) : 498  in 34 files  (closure size 9165 modules, 另有行注释 token 31)
    cone breakdown Kepler/Assembly.lean         53
    cone breakdown Kepler/Statement.lean        1
    cone breakdown Kepler/Text                  444
cone-decl (cone 声明级, 非 comment, 去重) : 496  (其中 Assembly 债区（Kepler/Assembly.lean + Kepler/Nli/Assembly/Nli.lean）: 53)
LP-debt (Kepler/Text/LP/)         : 42889
--- check ---
map SORRIED=48（stale 基线 48）  census: cone-decl=496  asm-decl=53  asm∩map（当前仪器口径债）=48  stale-豁免=0  清单侧允许项=5
CHECK PASS
```
七项与工单**逐项相等**：43,421 / 498 / 496 / 53 / 48 / 48 / 42,889（`logs/sorry_census.txt`）。

## 9. 机械断言与 patch

1. **58 个旧路径文件全部不存在**：逐个 `test -e` → `existing old-path files: 0 / 58`；`git status` = `58 D`。
2. **旧 import 残留 = 0**：
   `~/.kimi-code/bin/rg -n --no-ignore --no-heading -f logs/old_import_pattern.rg lean/`（工作树）
   → **0 行**。同命令在主仓 → 146 行（主仓未动，符合预期）。
   模式为正则并集 `^\s*import\s+(?:public|private|meta)*\s*(<58 old names>)(\s|$)`，
   有 `(\s|$)` 边界 ⇒ 不会把 `import Kepler.NliBanks21` 误判为 `Kepler.NliBanks`；
   工作树 0 命中同时证明了 `NliBanks21` 的 import 仍有效（未被误改）。
3. **gitignored 面**：`git ls-files --others` 的 221 个 `.lean` 全部只 `import Kepler.NliBanks21`（保留件）
   与 `Kepler.Text.TaylorSecond.DC*` 等；指向 58 旧名的边 = **0**（`logs/gitignored_residue.txt`）。
4. **`gen_m9.py` 未动**（它 emit `import Kepler.NliBanks21`，本车道不搬该模块，保持有效）。
5. **patch**：`git -C /tmp/nli-p5-cleanup-w1 add -A && git diff --cached > patch.diff`
   - 大小 67,672 B，sha256 `adf7d5b74844fb3352f50bd5820c4b27cabb6eb7d52b0ee2727671e9e237a248`
   - 136 个 `diff --git`，**全部** `a/lean/… b/lean/…`（`grep -v ' a/lean/'` 与 `grep -v ' b/lean/'` 均 0 行）
   - pristine `/tmp/nli-p5-pristine`（`git worktree add … df999f08`）：`git apply --check` → **RC=0**；
     `git apply` → **RC=0**；`git add -A && git write-tree` = **`2b970d82b5e3a184d03ce74f03ff081766c3d669`**
     = 车道 index tree `git write-tree` **完全相同**。
   - apply 后 pristine `git status` 形状 = `58 D + 78 M`，无 `R`/无未跟踪 `tmp/`（PR-15 检查通过）。

## 10. 偏离、异常与未做

1. **4.36 主仓 `textCapstone` 复跑未做**（§6：`.lake` Text-only，无 `Kepler/Assembly.olean`；禁 build）。4.32 口径 PASS。
2. **`NliBanks21` 未搬**（P5-b）：原地保留，仅 4 条 import retarget；不建 shim、不给它搬路径。
3. **`gen_m9.py` 未动**；**`Kepler.Assembly` import 未裁剪**（零语义风险优先，仅 16 条 retarget）。
4. **9 个 legacy 文件只改 import 行、不编译**（legacy 面不构建）；全树 rg 断言 0 残留。
5. **两处 `BoxTree*Rows.lean`** 是 tracked 机器生成物（lane `nlikit-boxtree-impl-w1`，
   `PYTHONHASHSEED=0`，input sha256 `1a782c0b…`（S8Rows）/ `e64fd784…`（Wt2ARows），
   见文件头）：**generator not in repo，import-only migration**，只改 import 行，其余逐字节未动。
6. **孤儿自检实事故（无损失）**：首次用 `nohup … &` 起编译驱动，被脚本内 `[ $PPID = 1 ] → 自杀`
   当场杀掉（`ORPHAN: killing self`，0 个模块开编）；改为平台后台子进程后正常，全程 1 lean。
7. **工作树额外含 221 个 gitignored 生成件副本**（只为复现 9,165 闭包口径；不入 patch、不改 tree SHA）。
   若后续要求"纯净工作树"，删掉它们即可（闭包读数回落 8,932，与 fresh checkout 等价）。
8. 工单 §1 的 `119/27` 与实测 `118/28` 的 ±1 已在 §3 定位（legacy 边 28 条为机械计数），未改任何 pin。

## 11. 交付物

- `patch.diff`（136 文件：78 改 import + 58 删 shim；sha256 见 §9）
- `DELIVERY.md`（本文件）
- `logs/`：
  - `compile/topo_compile.tsv` + `compile/<69 modules>.{out,err}` + `compile/Kepler.Final.{out,err}`
  - `probes/`：`e2e.lean|base.out|cand.out|diff`、`textcap.lean|432.out|436.out|436.err`、`fqn.lean|out|err`、
    `banks4.lean|out|err`、`env.sh`、`compile_all.sh`、`compile_one.sh`
  - `edges_scan.txt`、`edges.tsv`、`per_file_edges.txt`、`mapping_58.tsv`、`topo.txt`、`topo_order.json`
  - `diff_assert.txt`、`shim_content_assert.txt`、`newmods_exist.txt`、`mainrepo_residue.txt`、`gitignored_residue.txt`
  - `acceptance_check.txt`、`sorry_census.txt`、`old_import_pattern.rg`
  - `closure_diff.py`（9,199/8,932/9,165 差集推导脚本）、`retarget.py`（146 行替换脚本，表驱动）
- 池 `/tmp/nli-p5-pool` 保留（9,442 oleans，0 symlink）；未向主仓拷任何 olean；主仓 `git status` 为空。
