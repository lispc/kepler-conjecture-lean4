# 复现指南（REPRODUCE）

> 状态：**DRAFT**（2026-11-27）。面向收工 artifact 的复现基线 = **Lean 4.32.2**；
> 4.36 只作工程升级记录（§5）。数字只引用：实时账本
> `docs/priority-queue.md`，成本表 `docs/compile-speed.md`。
> 本文给命令与期望输出，不另存账本。

---

## 0. 原则与前置

- **禁止 `lake build` / `make build` / 全树重建**（AGENTS.md §4）。验收走岛协议：
  单文件 `lean -o` + `#print axioms`。
- 并发护栏：`lean` 进程 ≤3 ∧ lean 总 RSS ≤24 GB ∧ pressure <2；重型数据模块
  （Pent、Hull、CertP）必须**单槽**。
- 工具链：`lean/lean-toolchain` = `leanprover/lean4:v4.32.2`；Mathlib 包已 vendored
  在 `lean/.lake/packages/`。
- 主仓 tracked 文件在复现过程中**不得改动**；所有产物写 `/tmp` 或 `.lake`。

### 0.1 静态闸（零编译，先跑）

```bash
cd <repo>
python3 -I scripts/check_acceptance_targets.py
python3 -I scripts/trust_manifest.py --check
python3 -I scripts/sorry_census.py --check --no-tsv
```

2026-11-27 实测：

| 命令 | 判词 | 关键输出 |
|---|---|---|
| `check_acceptance_targets.py` | **PASS（0 FAIL）** | `KeplerAcceptance` roots 含 `Kepler.Final`；defaultTargets=`["Kepler"]`（闭包 1,249）≠ 验收（Final 闭包 9,137） |
| `trust_manifest.py --check` | **PASS** | axioms 585；ground 585/585；tiling Quad/Pent/Hex gaps=0 dups=no；data/gen pins OK |
| `sorry_census.py --check --no-tsv` | **PASS** | cone-decl 496；asm-decl 53；asm∩map（当前仪器口径债）= **48**；stale-豁免 **0**（地图 2026-11-27 重跑为 48）；允许项 5 |

---

## 1. 根面 589 复现（4.32）

**命令**（编排者执行；需要 `Kepler.Final` 的完整 import 闭包已在 `.lake`）：

```bash
cd lean
lake env lean --run scripts/AxiomAudit.lean > /tmp/axiom_audit.out 2>&1
# 只看最后一节：
sed -n "/the_kepler_conjecture_e2e/,$ p" /tmp/axiom_audit.out
```

**期望**：

- `Kepler.the_kepler_conjecture_e2e` 的 `#print axioms` 列表 = **589** 项
  = **585** 条 `*_native.native_decide.ax_1_1` + `propext` + `Classical.choice`
  + `Quot.sound` + `sorryAx`。
- **零** 其它 `sorryAx` 以外的项目公理；`sorryAx` 的来源恰 **48** 条
  （Assembly 债区 47 `nli*` + 1 hLP；Text 0）。
- 585 的形状：580 `shard-range` + 5 `tri-single-seed`（`docs/trust-base.tsv`）。

**注意**：`lean/scripts/AxiomAudit.lean` 的注释仍写「2026-11-23 口径 49 =
48 nli* + hLP」，是历史口径；当前是 **48 = 47 nli* + hLP**（以 pq 为准）。
本次收工准备**未重跑**根面（避免全闭包重编）；根面 589 的最近一次编排者亲跑
出处见 pq §8 续1425。

---

## 2. 条件 capstone 588 复现（Probe A）

**状态：PASS（2026-11-27）**。证据：`~/c17_backup/lane_snapshots/capstone-probe-w1/`
（`DELIVERY.md`、`Probe.lean`、`evidence/assembly-build.log`、`evidence/probe.log`）。

> **2026-11-28 P4/P5/P6/P5-b 后**：`Assembly.lean` 只剩 318 行，其 NLI 债区（113 声明）在
> `Kepler/Nli/Assembly/Nli.lean`；P5 又删了 58 个旧路径 shim、把 146 条 import 切到
> 新路径；P6 把 36 个 NLI-only Text 模块搬入 `Kepler/Nli/Kernels|Banks`；P5-b 把
> `NliBanks21` 搬入 `Kepler/Nli/Banks/Cell3/` 并重钉 221 个 W1DC 生成物（`make gen-wt1`）。
> 因此这是 **4.32 legacy 面**（默认 4.36 Text 锥不含 Assembly），用 `.lake-432`
> + 4.32 工具链，不要用默认 `lake env lean`。**当前 `.lake-432` 已同步为 P6+P5-b olean 集
> （9,487 个，编排者 2026-11-28 安装），直接跑第 3 步 probe 即可。**
>
> **若要从源重建**：只重编 `Nli/Assembly/Nli` + `Assembly` 两个模块**不再足够**——
> `.lake-432` 里仍 import 旧路径的旧 `W1DCAssembly*` olean 会与新模块在环境里重复
> （`environment already contains ...`）。要么整批重编每个落库受影响的模块 + Assembly
> + Final（见 `~/c17_backup/lane_snapshots/nli-p5-cleanup-w1/` 与
> `~/c17_backup/lane_snapshots/nli-p5b-banks21-w1/`），要么把车道池整池
> `rsync -a` 回 `.lake-432`。

```bash
# 1) 4.32 岛协议：先 Nli 债区，再 Assembly（P5 后仅这两个 olean 不足以装回，见上注）
cd lean
LEAN432=$HOME/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean
export LEAN_PATH="$PWD/.lake-432/build/lib/lean:\
$PWD/.lake-432/packages/batteries/.lake/build/lib/lean:\
$PWD/.lake-432/packages/Qq/.lake/build/lib/lean:\
$PWD/.lake-432/packages/aesop/.lake/build/lib/lean:\
$PWD/.lake-432/packages/proofwidgets/.lake/build/lib/lean:\
$PWD/.lake-432/packages/importGraph/.lake/build/lib/lean:\
$PWD/.lake-432/packages/LeanSearchClient/.lake/build/lib/lean:\
$PWD/.lake-432/packages/plausible/.lake/build/lib/lean:\
$PWD/.lake-432/packages/mathlib/.lake/build/lib/lean:\
$HOME/.elan/toolchains/leanprover--lean4---v4.32.2/lib/lean"
mkdir -p /tmp/capstone_probe/Kepler/Nli/Assembly
nice -n 19 "$LEAN432" -o /tmp/capstone_probe/Kepler/Nli/Assembly/Nli.olean Kepler/Nli/Assembly/Nli.lean
nice -n 19 "$LEAN432" -o /tmp/capstone_probe/Kepler/Assembly.olean Kepler/Assembly.lean

# 2) 装回 .lake-432（pitfall §7.1-19：LEAN_PATH 首个含 Kepler/ 的 entry 会独占解析）
mkdir -p /tmp/capstone_probe/backup
[ -f /tmp/capstone_probe/backup/Assembly.olean.orig ] || \
  cp -p .lake-432/build/lib/lean/Kepler/Assembly.olean /tmp/capstone_probe/backup/Assembly.olean.orig
cp /tmp/capstone_probe/Kepler/Assembly.olean .lake-432/build/lib/lean/Kepler/Assembly.olean
cp /tmp/capstone_probe/Kepler/Nli/Assembly/Nli.olean .lake-432/build/lib/lean/Kepler/Nli/Assembly/Nli.olean

# 3) Probe（文件内容见快照 Probe.lean）
nice -n 19 "$LEAN432" -o /tmp/capstone_probe/Probe.olean /tmp/capstone_probe/Probe.lean
```

**期望**：

| 声明 | 公理数 | 构成 |
|---|---:|---|
| `Kepler.Assembly.kepler_of_computational_half` | **588** | 585 native + 标准三 |
| `Kepler.Assembly.assembly` | **588** | 同上 |
| `Kepler.Assembly.textCapstone` | **3** | 标准三 |

**零 `sorryAx`**。⇒ `ComputationalHalf` 只需 `hNL`/`hLP` 两字段，48 条义务不变；
589 = 588 + `sorryAx`。

---

## 2.1 Text-only 入口（`Kepler.TextCapstone`，2026-11-27 `9cd83ba4`）

`Assembly.lean` 已把 Text 章搬到独立模块，自身 7,409→1,972 行；P4 再把 NLI 债区
（113 声明）搬到 `Kepler/Nli/Assembly/Nli.lean`，自身 **318 行**，并
`import Kepler.TextCapstone` + `import Kepler.Nli.Assembly.Nli`。窄入口 = `Kepler.TextCapstone` 模块 /
`Kepler.Assembly.textCapstone`（namespace 不变）。

```bash
cd lean
lake env lean -M 24576 \
  -o .lake/build/lib/lean/Kepler/TextCapstone.olean Kepler/TextCapstone.lean
```

2026-11-27 实测：**11.06 s / 6.38 GB / 0 error**。探针：

```lean
import Kepler.TextCapstone
#print axioms Kepler.Assembly.textCapstone
```

期望：`[propext, Classical.choice, Quot.sound]`，**无 `sorryAx` / native**。
同轮：`assembly` = **588**（585 native + 标准三，0 `sorryAx`）；
`the_kepler_conjecture_e2e` = **589**（585 + 标准三 + `sorryAx`）。

窄闭包：**885 模块**（NLI P1 后；迁移日 868）（`TextCapstone` 的 741 imports + 依赖），**不含**
CertShards / Top* / Tsk / TaylorSecond / Archive shard；两处
`Kepler.Graphs` umbrella 已在 `Text/TameSpine/TameList1`、`GoodGraph` 收窄为
21 个核心 Graph import。完整闭包口径仍是 9,138（`Final`），不受影响。

---

## 2.2 4.36 Text-only（2026-11-27 迁移后的默认）

工具链：`lean/lean-toolchain` = `leanprover/lean4:v4.36.0`；Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（`lakefile.toml` 已钉 rev；
`lake-manifest.json` version 1.3.0 为本地生成，gitignored）。4.32 整棵 `.lake`
保留在 `lean/.lake-432/`（54 GB，gitignored）；回退见 §2.3。

4.36 的 package 构建在 `mathlib/.lake/packages/*`（嵌套），而 `lake env lean` 生成的
LEAN_PATH 只覆盖顶层 packages（大多为空壳），故编译走**显式 LEAN_PATH + 4.36 lean 二进制**：

```bash
cd lean
export LEAN_PATH="$PWD/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/batteries/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/Qq/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/aesop/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/proofwidgets/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/importGraph/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/LeanSearchClient/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/packages/plausible/.lake/build/lib/lean:\
$PWD/.lake/packages/mathlib/.lake/build/lib/lean:\
$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"
LEAN=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean

$LEAN -M 24576 -j 1 -o .lake/build/lib/lean/Kepler/TextCapstone.olean Kepler/TextCapstone.lean
```

探针（在 Text 锥 885 模块全部有 olean 后）：

```lean
import Kepler.TextCapstone
#print axioms Kepler.Assembly.textCapstone
```

期望：`[propext, Classical.choice, Quot.sound]`，无 `sorryAx` / native 公理。

### 2.3 回退到 4.32（legacy 589）

```bash
cd lean
mv .lake .lake-436 && mv .lake-432 .lake
printf 'leanprover/lean4:v4.32.2\n' > lean-toolchain
# lake-manifest 需恢复 4.32 pin（git 历史 98cd86c8 之前）
```

`trust_manifest.py --check`（585 基座）是 4.32 legacy gate；在 4.36 默认 tree 下会因
`Kepler.Assembly.olean` 不存在而 FATAL。迁移细节见 `docs/MIGRATION-436.md`。

---

## 3. 4.32 `.lake` 缺池补齐

主仓 `.lake` 不是完整验收池。2026-11-27 实际缺两类：

### 3.1 `Graphs/ArchiveData/Pent.olean`

- 重编 **1,756 s / 20.86 GB 峰值 / 344,802,152 B**。
- **必须单槽**：与 D/580 并发会顶破 24 GB 护栏。
- 命令：`lake env lean -M 24576 -o .lake/build/lib/lean/Kepler/Graphs/ArchiveData/Pent.olean Kepler/Graphs/ArchiveData/Pent.lean`

### 3.2 `Interval/Cases/C1965189142aHullT5..T15.olean`

串行重编（脚本骨架见快照 `rebuild_hull.sh`；应含 PPID=1 自杀检查）：

| shard | wall (s) | 峰值 RSS |
|---|---:|---:|
| T5 | 1,032 | 11.49 GB |
| T6 | 1,298 | 11.79 GB |
| T7 | 850 | 10.35 GB |
| T8 | 620 | 9.75 GB |
| T9 | 222 | 9.21 GB |
| T10 | 318 | 9.41 GB |
| T11 | 436 | 10.35 GB |
| T12 | 404 | 10.26 GB |
| T13 | 407 | 10.36 GB |
| T14 | 308 | 9.69 GB |
| T15 | 131 | 8.78 GB |

命令模板（逐个串行，取 3 槽信号量 + `orch_guard.sh`）：

```bash
lake env lean -M 24576 \
  -o .lake/build/lib/lean/Kepler/Interval/Cases/C1965189142aHullT6.olean \
  Kepler/Interval/Cases/C1965189142aHullT6.lean
```

**若再出现大件缺失：先报告，不无界重建整池**（AGENTS §4 / 本会话实测）。

---

## 4. 585 信任基座复核

```bash
cd <repo>
python3 -I scripts/trust_manifest.py --check   # 期望 CHECK: PASS
```

期望摘要：

```
axioms                 : 585
ground (decide … = true): 585 / 585
non-ground             : 0
unknown shape          : 0
tiling (shard ranges):
    p=1 data=Quad: end=1583 gaps=0 dups=no
    p=2 data=Pent: end=7263 gaps=0 dups=no
    p=3 data=Hex: end=7684 gaps=0 dups=no
tiling duplicates      : 0
data-source/gen pins   : OK
CHECK: PASS
```

- 585 = 580 `CertShards.*_shard_*`（shard-range）+ 5 `tri_shard_0..4`
  （tri-single-seed）。
- 106 个 `Top*Shard` 是另一族 kernel `decide`，**无 native 公理**；
  逐件表 `docs/wrapup/TOP-KERNEL-106.tsv`（104 OK + 2 BUDGET_CAP；9 件抽样
  `#print axioms` 全标准三/`propext`；其余未逐件测 `sorryAx`）。

---

## 5. 4.36 工程边界（不作为本次 artifact 基线）

### 5.1 CQITNPEA 深度边界

- `Kepler/Interval/Cases/CQITNPEA…3817.lean` 已是 `maxRecDepth 1000000`；
  4.36 仍 `DEPTH-EXCEEDS`。
- 1e6 失败可恢复；≥1.5e6 触发栈溢出（rc=134）。**不是 option 可修项**；
  记为 4.36 acceptance boundary。
- 该模块在 `Kepler.Final` 闭包内 ⇒ **4.36 根面 589 不可复现**；artifact 钉 4.32。

### 5.2 CertP 内存边界（用户 2026-11-27 明批单槽例外）

| 版本 | wall | 峰值 RSS | 需要 |
|---|---:|---:|---|
| 4.32 | 847.61 s | 25,635,405,824 B = 23.87 GiB | `-M 24576` 可 |
| 4.36 | 750.92 s | 26.28 GB（24.47 GiB） | **`-M 28672`**；`-M 24576` 不足 |

- 仅 CertP 单件、单槽、pressure <2、记录峰值；不推广到其他件。
- 该例外不改变公理面：`peel4`/`pos_of_pos_mul`/`certP_pos` 标准三、0 `sorryAx`。

### 5.3 4.36 precompile pilot（只记录，不进验收）

- `Hex.K008` 606.00→46.74 s（12.97×）、`HexR.K001` 2,216.29→170.97 s（12.96×）；
  bundle 1,041 模块 53.7 min / 峰值 19.40 GB；两件 axioms = 标准三 + 各自 1 条
  同名 native ax、陈述哈希 MATCH、olean 逐字节同。
- 全量 575 投影 19.1–23.3 h（含一次性构建）；Pent/Quad 未跑。
- **不覆盖** `decide +kernel` 的 Top\* / Tsk / Hull；不是 4.32 验收的一部分。

---

## 6. 失败模式速查

| 症状 | 原因 | 处理 |
|---|---|---|
| `object file ... does not exist` | `.lake` 缺池（默认 target 1,249 ≠ Final 9,137） | 按 §3 单槽补齐；不要 `lake build` |
| `LEAN_PATH` 指向 `/tmp` 岛后缺 `Kepler/Statement.olean` | 首个含 `Kepler/` 的 entry 独占解析（§7.1-19） | 把新 olean 装回 `.lake`，或建完整 Kepler/ 树 |
| RSS 顶破 24 GB / pressure ≥2 | 重型模块并发 | 单槽；`orch_guard.sh` 取槽；等待而非硬跑 |
| `#print axioms` 出现意外 `sorryAx` | 未解目标 / helper error 污染 / 调了 error 文件 | 先看 error 计数，再重跑 `#print axioms` |
| `maxRecDepth` 失败 | CQITNPEA 深度墙 | 4.32 基线；4.36 记 boundary，不调大 |
| olean 陈旧、公理缓存与源不一致 | 复用旧 `.lake` olean（pitfall 14） | 从当前源重编；比对陈述 hash |

---

## 7. 证据指针

- 条件 capstone：`~/c17_backup/lane_snapshots/capstone-probe-w1/`
- 585 manifest：`docs/trust-base.tsv`、`scripts/trust_manifest.py`
- 106 Top\*：`docs/wrapup/TOP-KERNEL-106.tsv`
- 48 义务：`docs/obligations.tsv`（DRAFT）、`docs/wrapup/INTERFACES-NLI.md`、
  `docs/wrapup/INTERFACES-LP.md`
- 可达图：`docs/e2e-reachability-map.tsv`（9,686 行，基线 AR 2026-11-27；
  `K_SORRIED 48` / `K_AXIOM 585`）；命令见 `docs/e2e-reachability-map.md` 基线 AR 节
  （**不要加 `--run`**）。
- 4.36 census / 成本：`docs/compile-speed.md`、`~/c17_backup/lane_snapshots/lean436-census-w1/`
- 根面/账本：`docs/priority-queue.md` 文件头与 §8
