# DELIVERY — lane `nli-p6-textkernel-w1`

**任务**：把 36 个"Text 树里只被 NLI 消费、不在 Text 锥"的模块搬进 `Kepler/Nli/…`，
全树 import 直接切新路径（**不建 shim**），零声明/陈述/定义改动。
**扩 scope（用户明批）**：原 14 件 + 新增 22 件 = **36 件 / 74,812 行**一次搬完。

- 主仓 `~/repos/kepler-conjecture-lean4`，HEAD = `ce251424`（交付时 `git status` 空）
- 车道工作树 `/tmp/nli-p6-textkernel-w1`（`git worktree add … ce251424`）
- 工具链 `~/.elan/toolchains/leanprover--lean4---v4.32.2`（4.32.2）
- 验证池 `/tmp/nli-p6-pool`（P5 池 `cp -Rc` 副本 + 重编 52 目标）；负探针副本池 `/tmp/nli-p6-pool-clean`
- 快照 `~/c17_backup/lane_snapshots/nli-p6-textkernel-w1/`（`patch.diff`、`DELIVERY.md`、`logs/`）
- **不 commit / 不 push**；不碰 `docs/`；不新增 axiom/sorry/admit/native_decide；不删 sorry

---

## 0. 结论摘要

| 项 | 值 | 证据 |
|---|---|---|
| 搬移 | **36 件 / 74,812 行**（14 件 9,205 + 22 件 65,607） | `logs/14-blob-table-36.txt` |
| import 边 | **77 边 / 54 文件** = 44 非 legacy + 10 legacy | `logs/01,02,11,12-edges-*.txt` |
| 内容改动 | **只有 import 行**：77+/77−，非 import 行 0 改动 | `logs/13-import-only-assertion.txt`（problems=0） |
| blob | 7 件纯改名 blob 全等；29 件仅自身 import 行（42 行） | `logs/14-blob-table-36.txt` |
| Text 锥 | 闭包 **885 不变**；36 件在 Text 锥内 = **0**（未触发 BLOCKED） | `logs/15-…-36.txt`、`logs/25-text-cone-closed.txt` |
| Final 闭包 | **9,165 不变** | 同上 |
| census | 43,421 / 498 / 496 / 53 / 48 / 48 / 42,889 **全不变** `CHECK PASS` | `logs/16-sorry-census-36.txt` |
| 静态图 | **0 cycles**，未解析 Kepler import **0** | `logs/17-graph-check-36.txt` |
| 编译 | **52/52 RC=0，errs=0，warns=0**，总墙钟 3,129 s | `logs/19-compile-36.log` |
| 根面 e2e | **589 行，diff 空**，sha256 `b2b6ebff…` = 基线 | `logs/20-e2e-candidate.out`、`logs/21-e2e-diff.txt` |
| FQN | 正探针 RC=0（`Kepler.Text.g4d_mono_y1` / `g4d_bank_RIBCYXUsharp`）；负探针 RC=1（旧名 olean 不存在） | `logs/23,24-*` |
| patch | 61 路径（36 R + 25 M）/ 77+77 行；pristine `apply --check` PASS；tree SHA `e25454c1…` **全等** | §7-B |
| 主仓 | `HEAD=ce251424`，`status --porcelain` = **0 行** | `logs/26-final-assertions.txt` |

---

## 1. 搬移表（36 件，`git mv`，namespace 不变）

### 1a. 原 14 件（batch 1，9,205 行）

| 旧模块 | 新模块 | 行数 |
|---|---|---|
| `Kepler.Text.Gamma4Concave` | `Kepler.Nli.Kernels.Gamma4.Gamma4Concave` | 419 |
| `Kepler.Text.Gamma4Feed` | `Kepler.Nli.Kernels.Gamma4.Gamma4Feed` | 309 |
| `Kepler.Text.Gamma4Mono0` | `Kepler.Nli.Kernels.Gamma4.Gamma4Mono0` | 293 |
| `Kepler.Text.Gamma4Param` | `Kepler.Nli.Kernels.Gamma4.Gamma4Param` | 251 |
| `Kepler.Text.Gamma4ValArctan` | `Kepler.Nli.Kernels.Gamma4.Gamma4ValArctan` | 344 |
| `Kepler.Text.Gamma4ValCornerKit` | `Kepler.Nli.Kernels.Gamma4.Gamma4ValCornerKit` | 159 |
| `Kepler.Text.Gamma4WideBanks` | `Kepler.Nli.Kernels.Gamma4.Gamma4WideBanks` | 184 |
| `Kepler.Text.Gamma4WideKink` | `Kepler.Nli.Kernels.Gamma4.Gamma4WideKink` | 181 |
| `Kepler.Text.ZTGG4Corners` | `Kepler.Nli.Kernels.Ztg.ZTGG4Corners` | 6,364 |
| `Kepler.Text.ZTGG4SliceKit` | `Kepler.Nli.Kernels.Ztg.ZTGG4SliceKit` | 127 |
| `Kepler.Text.ZTGDihKit` | `Kepler.Nli.Kernels.Ztg.ZTGDihKit` | 165 |
| `Kepler.Text.ZTGJoint0000Box` | `Kepler.Nli.Kernels.Ztg.ZTGJoint0000Box` | 78 |
| `Kepler.Text.PackingAuto22PackIneqBiefjhu` | `Kepler.Nli.Banks.Tsk.PackIneqBiefjhu` | 247 |
| `Kepler.Text.TaylorSecond.W1DCAssemblyFinal` | `Kepler.Nli.Banks.Cell3.W1DCAssemblyFinal` | 84 |

### 1b. 扩 scope 22 件（batch 2，65,607 行）

| 目标目录 | 件数 | 行数 | 模块 |
|---|---|---|---|
| `Kernels/Gamma4/` | 6 | 1,562 | `Gamma4Mono`(293)、`Gamma4Mono2`(293)、`Gamma4ValArctan2`(121)、`Gamma4ValCorner`(424)、`Gamma4ValCorner0`(251)、`Gamma4VolY`(180) |
| `Kernels/Ztg/` | 9 | 46,010 | `ZTGJoint0000Bank`(258)、`…Concave`(507)、`…Continuous`(531)、`…Corners`(769)、`…CornersHM`(6,886)、`…CornersK`(17,394)、`…CornersP`(18,123)、`…MainSecond`(852)、`ZTGJointKit`(690) |
| `Kernels/Ztg/Trio/` | 7 | 18,035 | `ZTGTrioCornerF`(1,221)、`…THMa`(4,596)、`…THMb`(4,323)、`…THMc`(4,235)、`…CornerTR`(1,757)、`ZTGTrioSym`(168)、`ZTGTrioWide`(1,735) |

行数合计 14 件 **9,205** + 22 件 **65,607** = **74,812**（与工单逐字一致）。

### 1c. 内容零改动证据

逐件 `git rev-parse ce251424:<旧路径>` vs `git hash-object <新路径>`（`logs/14-blob-table-36.txt`）：

- **7 件 blob 全等**（纯 `git mv`）：`Gamma4Concave`、`Gamma4Mono0`、`Gamma4Param`、
  `Gamma4ValArctan`、`Gamma4WideKink`、`PackIneqBiefjhu`、`W1DCAssemblyFinal`；
- **29 件 blob 不同**，差异**恰好等于该文件自身 import 行重写**（合计 42 行）——
  即工单"29 个在搬移集内（互相 import，行要切）"；
- 全 61 路径逐行断言：`+`/`−` 行**全部**是 `import …` 行，非 import 内容 **0** 改动
  （`logs/13-import-only-assertion.txt`：`status entries: 61  moves=36  modified=25`、
  `import lines rewritten: 77 (+)/77 (−)`、`problems: 0`）。

---

## 2. import 切换（77 边 / 54 文件）

- **batch 1**：39 边 / 32 文件（`logs/01-edges-dryrun.txt`、`02-edges-applied.txt`）
- **batch 2**：38 边 / 24 文件（`logs/11-edges-batch2-dryrun.txt`、`12-edges-batch2-applied.txt`）
- 合计 **77 边 / 54 文件**（两批重叠 2 文件：`Gamma4ValCorner0`、legacy `ZTGTrioCorners`）
  = **44 非 legacy + 10 legacy**

**入边分布**（合计 77，`logs/00-old-import-edges.txt` 与两批 apply 日志）：
`Gamma4ValCornerKit` 13、`ZTGJointKit` 6、`ZTGTrioSym` 5、`Gamma4ValArctan` 4、
`ZTGJoint0000Corners` 4、`ZTGTrioCornerTR` 4、`Gamma4Mono0` 3、`Gamma4WideKink` 3、
`Gamma4Concave` 2、`Gamma4Feed` 2、`Gamma4WideBanks` 2、`ZTGDihKit` 2、
`ZTGJoint0000Box` 2、`ZTGJoint0000MainSecond` 2、`W1DCAssemblyFinal` 2，其余 21 件各 1。

**集外非 legacy importer 15 个**（只切 import 行）：
`Assembly`(2)、`Nli/Assembly/Nli`(2)、`NliBanks10`(1)、`NliBanks11`(1)、
`FhbEtaCurve`(1)、`FhbG3posCurve`(2)、`FhbG3posEndpoint`(2)、`IyouSharpV2`(1)、
`PackIneqBiefjhuClose`(1)、`G4Residual`(2)、`NliBanksZTGIJCF4Dih`(1)、`Wt0`(1)、
`S2aDomainKit`(1)、`S2aSupplyKit`(1)、`Gamma4ParamD`(1)。

**legacy 10 个**（只切 import 行，正文逐字节不动，保 `git mv` 复活可解析）：
`FhbFloorMono`、`Ox3q1hCornerPilot`、`Ox3q1hS2bBox5CornersA–D`、`Wt1P1RepPilot`、
`ZTGJoint0000FinalWIP`、`ZTGJoint0000SignPilot`、`ZTGTrioCorners`(6)。

行尾注释保留（如两处 `-- nliCell3QZECFICwt1 真证（wt1 D1=221 DC 证书组装，2026-11-26）`）。

### 机械断言（全树，含 legacy 与 gitignored）

```
### ASSERT 1: zero old-module imports
$ rg -n "^import (old 36 modules)" -g '*.lean' .   ->  0
### ASSERT 2: zero old-path source files
$ ls lean/Kepler/Text/{<36 old names>}.lean lean/Kepler/Text/TaylorSecond/W1DCAssemblyFinal.lean  ->  0
### ASSERT 3: worktree shape
25 M / 36 R      write-tree = e25454c15fd7c8b6e5f32af48af7d0ac95c7bd5a
61 files changed, 77 insertions(+), 77 deletions(-)
### ASSERT 4: new-path files present  -> 36 (另有 2 个既有邻居 BernsteinLeaf0011 / Gamma4ParamD)
### ASSERT 5: main repo  HEAD=ce251424  dirty=0
```
（原文：`logs/26-final-assertions.txt`）

---

## 3. Text 锥闭合（工单要求：相反则 BLOCKED）

pristine `ce251424` 静态计算 `Kepler.TextCapstone` 闭包 = **885**，
36 件旧名在该闭包内命中 **0**（`logs/25-text-cone-closed.txt`）。
⇒ `defaultTargets` 闭包 885、`Kepler.Final` 闭包 9,165 均不变。**未触发 BLOCKED**。

---

## 4. 编译（4.32 池，单进程 `nice -n 19`，无 lake）

编译集 = **36 新路径模块 + 15 集外非 legacy importer + `Kepler.Final` = 52 目标**，
按静态 DAG 拓扑序串行（`logs/18-compile-order-36.txt`；Final 置末）。
命令：`LEAN_PATH=<pool>:<packages>:<toolchain> lean -o <pool>/<mod>.olean <src>`，cwd = 车道 `lean/`。
护栏：单进程；每目标起编前查其它 lean 的 RSS 与 pressure（另一车道 `nli-p5b-banks21-w1`
并行编译 221 W1DC）；全程 pressure = 1，双车道合计峰值 ≈ 20 GB（单进程峰值 3.7–20.2 GB）。

**总计 52/52 RC=0，errs=0，warns=0，墙钟合计 3,129 s（52 min）。**
逐条 RC（全部 `RC=0 errs=0 warns=0`）：

```
 1 W1DCAssemblyFinal 3.9s        14 NliBanks10 5.8s         27 G4Residual 6.0s
 2 PackIneqBiefjhu 5.1s          15 NliBanks11 7.5s         28 Wt0 6.2s
 3 PackIneqBiefjhuClose 4.9s     16 Gamma4WideKink 4.3s     29 Gamma4Concave 4.1s
 4 Gamma4Mono0 6.2s              17 Gamma4WideBanks 3.7s    30 Gamma4Param 23.1s
 5 Gamma4Mono 16.8s              18 FhbEtaCurve 7.5s        31 Gamma4ValArctan2 4.3s
 6 Gamma4Mono2 20.6s             19 FhbG3posCurve 3.8s      32 Gamma4ValCorner0 4.6s
 7 Gamma4VolY 5.2s               20 FhbG3posEndpoint 299.1s 33 ZTGJoint0000Box 5.6s
 8 Gamma4Feed 7.5s               21 IyouSharpV2 11.4s       34 S2aDomainKit 6.1s
 9 Nli 31.0s                     22 ZTGDihKit 4.7s           35 S2aSupplyKit 5.7s
10 Assembly 7.1s                 23 NliBanksZTGIJCF4Dih 200.1s 36 Gamma4ParamD 13.1s
11 Gamma4ValArctan 4.9s          24 ZTGJointKit 4.8s         37 ZTGJoint0000Corners 8.0s
12 Gamma4ValCorner 4.8s          25 ZTGG4Corners 84.4s       38 ZTGTrioWide 283.9s
13 Gamma4ValCornerKit 7.1s       26 ZTGG4SliceKit 4.9s       39 ZTGTrioCornerF 38.5s
40 ZTGTrioSym 3.9s               44 ZTGTrioCornerTHMc 152.8s 48 ZTGJoint0000Bank 8.5s
41 ZTGTrioCornerTR 42.2s         45 ZTGJoint0000CornersHM 216.9s 49 …MainSecond 4.1s
42 ZTGTrioCornerTHMa 227.3s      46 ZTGJoint0000CornersK 565.6s 50 …Continuous 3.9s
43 ZTGTrioCornerTHMb 166.7s      47 ZTGJoint0000CornersP 542.2s 51 …Concave 4.5s
52 Kepler.Final 13.6s
```
（完整日志：`logs/19-compile-36.log`，含每行 guard 读数）

---

## 5. 验证池策略（偏离说明，重要）

**发现**：Lean 解析 import 时按 **olean 内记录的 import 名递归加载**。删除 36 个旧路径
olean 后，池中所有传递引用旧名的 olean 都会不可加载。静态算得 `Kepler.Final` 锥内
这类模块 **274 个**（`logs/27-stale-pool-set.txt`），其中 **221 个是 gitignored 的
`W1DC_*` 原生证书 shard**（链：shard → `Kepler.NliBanks21` → `NliBanks11` →
`Gamma4ValCornerKit`），另 40 个是 `NliBanks18…30` 等银行件。

**本车道策略（协调者批准）**：验证池 = P5 池副本 + 重编 52 目标，**保留**旧路径 olean。
理由：重编 221 个 W1DC 证书 olean 是并行车道 `nli-p5b-banks21-w1` 的活（用户已批准它
重生成+重编全部 221）；本车道为临时验证池策略，不把它写成违规。

因此验证分两个池，结果分开写：

| 池 | 状态 | 用途 | 结果 |
|---|---|---|---|
| P `/tmp/nli-p6-pool` | 9,478 oleans（P5 9,442 + 36 新路径），保留 36 旧 olean | e2e 根面 + W1DC 链 + FQN 正探针 | §6 |
| Q `/tmp/nli-p6-pool-clean` | P 的 `cp -Rc` 副本，**精确删除** 36 个旧路径 olean（46 个文件含伴生）→ 9,442 oleans，旧路径残留 0 | 只做 FQN 负探针 | §6 |

**旧 olean 不参与任何声明语义**：新旧 olean 的声明名/类型/证明项逐字相同（内容零改动，§1c），
重编的 36 新路径 olean 由新路径解析；e2e 与 W1DC 探针全程无
`environment already contains` / `already declared` / `unknown module`（grep 结果 `NONE`）。

---

## 6. 根面 / W1DC / FQN 探针

### 6.1 根面 e2e（池 P）

```
$ LEAN_PATH=<pool P> lean AxiomProbe.lean       # import Kepler.Final; #print axioms Kepler.the_kepler_conjecture_e2e
RC=0   lines=589   (sorryAx 出现 1 次 = 基线同)
sha256 baseline(.lake-432) = b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069
sha256 candidate(pool P)   = b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069
$ diff baseline candidate  -> 0 行（RC=0）
```
证据：`logs/baseline-lake432.out`、`logs/20-e2e-candidate.out`、`logs/21-e2e-diff.txt`（空）。

### 6.2 保留旧 W1DC olean 经新链仍可加载（池 P）

```
$ LEAN_PATH=<pool P> lean W1dcChainProbe.lean
   # import Kepler.Text.TaylorSecond.W1DC_15870_LLL_zero_0
   # print axioms …W1DC_15870_LLL_zero_0.s_pos
RC=0
'Kepler.Text.TaylorSecond.W1DC_15870_LLL_zero_0.s_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```
即：陈旧 shard olean → 陈旧 `Kepler.NliBanks21` → **重编的 `NliBanks11`** → 新路径
`Kepler.Nli.Kernels.…` 全链可加载，无冲突。证据：`logs/22-w1dc-chain.out`（`NO CONFLICT`）。

### 6.3 FQN 正 / 负探针（池 Q，旧 36 olean 已删）

```
--- 正：只 import 新路径 ---
$ LEAN_PATH=<pool Q> lean FqnPositiveProbe.lean
   # import Kepler.Nli.Kernels.Gamma4.Gamma4Feed
   # check Kepler.Text.g4d_mono_y1 ; #check Kepler.Text.g4d_bank_RIBCYXUsharp
RC=0
Kepler.Text.g4d_mono_y1 : …（原陈述逐字）
Kepler.Text.g4d_bank_RIBCYXUsharp : Kepler.Text.bank_TSKAJXYRIBCYXUsharp
'Kepler.Text.g4d_bank_RIBCYXUsharp' depends on axioms: [propext, Classical.choice, Quot.sound]

--- 负：import 旧模块名 ---
$ LEAN_PATH=<pool Q> lean FqnNegativeProbe.lean          # import Kepler.Text.Gamma4Feed
RC=1（预期非零）
FqnNegativeProbe.lean:4:0: error: object file
  '/tmp/nli-p6-pool-clean/Kepler/Text/Gamma4Feed.olean' of module Kepler.Text.Gamma4Feed
  does not exist
```
（namespace 不变 ⇒ 声明 FQN 仍是 `Kepler.Text.g4d_mono_y1` 等；文件里没有
`namespace Gamma4Feed`，工单示例的 `Kepler.Text.Gamma4Feed.gamma4Feed` 形态在本文件不存在，
以真实声明名验证。）
证据：`logs/23-fqn-positive.out/.err`、`logs/24-fqn-negative.out/.err`。

---

## 7. 静态闸 / census / patch

### A. 静态闸与 census（工作树，最终 36 态）

```
$ python3 scripts/check_acceptance_targets.py
… 22 行 PASS …  CHECK PASS（0 条 FAIL）
[PASS] Kepler.Final import 闭包规模 ≥ 1000 —— closure = 9165
[PASS] … default closure = 885, Final closure = 9165
```
与 pristine 输出逐行等价（仅路径行不同）：`logs/15-acceptance-gate-36.txt`。

```
$ python3 scripts/sorry_census.py --check --no-tsv
repo-token (非 comment)   : 43421  in 210 files
cone-token (非 comment)   : 498  in 34 files  (closure size 9165 modules)
cone-decl                 : 496  (Assembly 债区: 53)
LP-debt                   : 42889
map SORRIED=48（stale 基线 48） … stale-豁免=0  清单侧允许项=5
CHECK PASS
```
`logs/16-sorry-census-36.txt`。七项 pin 全不变。

> 注：`sorry_census.py --check` 默认会写 `<repo>/docs/sorry-census.tsv`。本车道首次在**主仓**
> 跑该脚本时它改写了该文件（53+/53−，纯行序），已立即 `git checkout -- docs/sorry-census.tsv`
> 复原并在车道内改用 `--no-tsv`；主仓最终 `dirty=0`（§0/§7-A）。属过程记录，无遗留影响。

### B. patch

```
$ cd /tmp/nli-p6-textkernel-w1 && git add -A && git write-tree
e25454c15fd7c8b6e5f32af48af7d0ac95c7bd5a
$ git diff --cached > patch.diff      # 36,935 bytes / 845 行
61 files changed, 77 insertions(+), 77 deletions(-)
$ grep '^diff --git' patch.diff | wc -l                      -> 61
$ grep '^diff --git' patch.diff | grep -vc 'a/lean/.* b/lean/' -> 0   （头部双侧 a/lean b/lean，符合 §7.1-15）
sha256(patch.diff) = 2f46b8426e39bd833c9f2880d5f9d9ae7bcc11b07c9a6ad5cf4676fe44ea7252

# pristine ce251424 验证（/tmp/nli-p6-pristine）
$ git apply --check patch.diff   -> PASS
$ git apply patch.diff && git add -A && git write-tree
e25454c15fd7c8b6e5f32af48af7d0ac95c7bd5a   == 车道 index tree  ✔
（两边 status 形状同为 25 M / 36 R）
```
**patch 只含 `lean/` 源码**（36 move + 15 集外 importer + 10 legacy import 行），
**不含任何 olean**，不含 `docs/`、不含 gitignored 生成源。

---

## 8. 偏离与风险

1. **验证池保留旧 olean**（§5）：Clean 池全量级联重编不可行（274 个在锥下游，其中 221 个
   W1DC 原生证书 shard 归 P5-b 车道）。因此 e2e 是在"保留旧 olean 的池"上跑的；
   该池的 36 个新路径 olean 全部由新源码重编，旧 olean 仅作陈旧加载依赖。
   261 个仍陈旧的锥内 olean（221 W1DC + 40 银行件）不在本车道重编范围。
2. **静态闸的闭包计数依赖 gitignored 生成源**：全新 `git worktree` 检出不含
   `lean/Kepler/Text/TaylorSecond/W1DC_*.lean`（`.gitignore:12`），此时闸报 Final 闭包
   8,932；从主仓 rsync 这 221 个生成源后恢复 9,165（= pristine）。为可比，本车道已 rsync
   （gitignored，不入 patch、不入 git status）。
3. **负探针失败形态**是 `object file '…/Kepler/Text/Gamma4Feed.olean' … does not exist`
   （olean 层缺失），而非 `unknown module`：语义等价（该模块名在新树中已无任何产物）。
4. **工单计数口径微差**（不影响实质）：原 14 件工单写"25 非 legacy importer"，按名单实际为
   22 个集外非 legacy + 2 个搬移件自身；扩 scope 后为 15 集外非 legacy + 29 搬移件
   （合计 44 非 legacy 文件 / 54 文件 / 77 边），与扩 scope 工单一致。
5. **生成物 provenance**（纯搬移，未改一个字节）：
   - `ZTGJoint0000CornersK` / `CornersP`：头注 `probe/kp_gen.py`（**不在本仓**）
   - `ZTGJoint0000CornersHM`：头注 `probe/w1b_gen.py`（不在本仓）
   - `ZTGG4Corners`：头注 `probe/g4_corner_gen.py`（不在本仓）
   - `ZTGTrioSym`：头注声明机器生成
   **风险**：外部生成器重跑会按旧路径写回 `lean/Kepler/Text/…`，须同步改生成器输出路径，
   否则会重新引入旧模块名。
6. **大件资源实测**（供后续排程）：`CornersP` 20.2 GB / `CornersK` 19.4 GB /
   `CornersHM` 10.9 GB / `NliBanksZTGIJCF4Dih` 10.0 GB / `FhbG3posEndpoint` 6.5 GB；
   单进程串行 + 与其它车道错峰（总 RSS < 24 GB 硬闸、pressure 全程 1）。

---

## 9. 未做 / 交接

- 未重编 221 个 W1DC shard（P5-b 车道）；未重编 40 个锥内银行件（语义不变，池内保留旧 olean）。
- 未跑 `lake build` / `auto_gate.sh` / 地图仪器（禁令）。
- 未 commit / push；未改 `docs/`；未新增禁造边；未删 sorry；未动 certtm hold 区。
- 复现入口：`logs/18-compile-order-36.txt`（拓扑序）、`/tmp/nli-p6-scripts/compile_driver.py`
  （驱动）、`/tmp/nli-p6-scripts/verify_battery.sh`（探针电池）、`logs/26-final-assertions.txt`
  （机械断言）。
