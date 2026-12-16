# nli-p5b-banks21-w1 — 交付

车道：`nli-p5b-banks21-w1`
主仓：`~/repos/kepler-conjecture-lean4`，HEAD `ce251424`，**tracked 零改动**
工作树：`/tmp/nli-p5b-banks21-w1`（`ce251424`）
池：`/tmp/nli-p5b-pool`（`cp -Rc` 自 `/tmp/nli-p5-pool`，9,442 oleans，软链 0）
工具链：`~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean`

结论：搬移完成、221 件重生成并重钉 manifest、254 模块全链重编 **0 失败**、
根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 与 P5-b 前基线**逐字节相同**
（589 行，sha256 `b2b6ebff…`）。**未 commit/push。**

---

## 1. 搬移（blob 全等）

```
git mv lean/Kepler/NliBanks21.lean lean/Kepler/Nli/Banks/Cell3/NliBanks21.lean
git hash-object lean/Kepler/Nli/Banks/Cell3/NliBanks21.lean
  = 4b4927bd04b2ab7bea973491e0744572aa463f12
git rev-parse ce251424:lean/Kepler/NliBanks21.lean
  = 4b4927bd04b2ab7bea973491e0744572aa463f12
```

- 内容零改动；namespace `Kepler.NliBanks21` 不变 ⇒ 所有 FQN 不变。
- 旧源文件已不存在（`test ! -e lean/Kepler/NliBanks21.lean` 通过）。
- **未建 shim。**

## 2. 生成器与 manifest

- `lean/scripts/wt1emit/gen_m9.py:556`：模板行
  `import Kepler.NliBanks21` → `import Kepler.Nli.Banks.Cell3.NliBanks21`。
  （同文件 1496/1521 行是 `Kepler.NliBanks21.nb21_dlt_eq` 的 **namespace** 引用，
  不受影响。）`rg -n 'NliBanks21' lean/scripts/wt1emit/` 复核：无第二处 import。
  `mk_l1.py` / `boxes221.json` 未动。
- `lean/scripts/wt1emit/gen_all.py`：新增**显式** `--write-manifest`
  - 生成全部 221 件到正式路径，全部成功且件数 == 221 才重写 `manifest.sha256`
    （路径列/行序取自旧 manifest，只允许 hash 列变化），打印 changed 行数；
  - 不与 `--check/--only/--verify-manifest` 混用（实测 RC=2）；
  - 默认不启用；
  - docstring 原「manifest 来自 commit 7855a963 的 git blob」改为
    「originally the git blobs of commit 7855a963; re-pinned 2026-11-28 P5-b
    after the `Kepler.NliBanks21` -> `Kepler.Nli.Banks.Cell3.NliBanks21` import path change」。

证据（`logs/evidence_generator.txt`）：

```
--write-manifest guard (must exit 2): RC=2
write-manifest run1: 221 file(s) emitted, manifest re-pinned, changed lines=221
write-manifest run2: 221 file(s) emitted, manifest re-pinned, changed lines=0
idempotency: diff(gen1.sums, gen2.sums) 为空（222 项 = 221 文件 + manifest.sha256）
--check: 221 target(s) — up-to-date=221 written=0 would-write=0 mismatch=0
--verify-manifest: 221 files, 0 bad
check_wt1_generated: OK (221 files)
```

manifest diff 形状：`lines=221  hash-changed=221  path-changed=0`（`logs/evidence_gen.txt`）。

### 2.1 drift = 仅 import 行（关键证据）

把每个新生成文件中的新 import 行换回旧行后，sha256 **恰好等于旧 manifest 的记录**：

```
files=221  only-import-differs=221  bad=0  missing-new-import=0  contains-old-import=0
```

（`logs/evidence_gen.txt`；脚本 `/tmp/nli-p5b-scripts/verify_import_only.py`，
旧 manifest 快照 `/tmp/nli-p5b-scripts/manifest.old`。）
⇒ 221 件除 import 行外与旧版逐字节同，无其它 drift。

221 个 `W1DC_*.lean` 是 gitignored：**不进 patch**，但工作树中真实存在
（`ls .../W1DC_*.lean | wc -l` = 221）。

## 3. import 更新

`rg -l '^import Kepler\.NliBanks21$' lean` 的结果全部更新（每条都只改 import 行）：

| 文件 | 类型 |
|---|---|
| `lean/Kepler/Text/TaylorSecond/DltCornerWide.lean` | tracked |
| `lean/Kepler/Text/TaylorSecond/M8Kit.lean` | tracked |
| `lean/Kepler/Text/TaylorSecond/W1aFJet.lean` | tracked |
| `lean/Kepler/Text/TaylorSecond/W1DC15873.lean` | tracked |
| `lean/Kepler/Text/Wt1TowerDeriv.lean` | tracked |
| `lean/Kepler/Text/Wt1TowerSymm.lean` | tracked |
| `lean/legacy/Kepler/Text/Wt1Edges.lean` | legacy（任务单未列，为满足「全树旧 import = 0」一并更新） |
| `lean/legacy/Kepler/Text/TaylorSecond/W1DCTermPilot.lean` | legacy（同上） |

**偏离**：任务单说 6 个 tracked importer；实际全树另有 2 个 `lean/legacy/` 文件持有旧
import。为满足机械断言「全树旧 import = 0」也改成新路径（只改 import 行；legacy 不参与
编译）。221 个生成物由 §2 重新生成，未手改。

机械断言：

```
test ! -e lean/Kepler/NliBanks21.lean              → OK old source absent
rg -l '^import Kepler\.NliBanks21$' lean | wc -l    → 0
221 个生成文件：含新 import=221，含旧 import 行=0
```

## 4. 编译（4.32 池，单 lean、nice -n 19、PPID 自检、禁 exec）

### 4.1 实际重编集合 = 反向 import 闭包 254 模块

**发现（重要）**：池里 **所有传递依赖旧模块的 olean 都记录着旧 import**（olean 的
import 闭包是传递的），只重编任务单列的 7 个模块会在 `DCJet/LeafKitPrec/...` 处
撞 `environment already contains 'Kepler.NliBanks21.w1aG'`。因此按当前源树的
**反向 import 闭包**（262 模块；去掉 7 个 `scripts.*` 探针 = **254**）做拓扑序重编：

- 24 个 W1 kit（Wt1TowerDeriv/Domain/Tower/Symm, LeafKit/LeafKitPrec/LeafChain/
  LeafContract/LeafShapes/LeafGenKit, Wt1C2, W1aFJet, DCMatan/DCTaylor2/DCJet/
  DCSqrtLit/DCMatanMono, MatanC1, DltCornerWide, M8Kit, W1DC15873,
  Nli.Assembly.Nli …）
- 221 个 `W1DC_*`
- 9 个 `W1DCAssembly15866..15874` + `W1DCAssemblyFinal`
- `Kepler.Assembly` → `Kepler.Final`

顺序由源树 import 图拓扑排序（`/tmp/nli-p5b-scripts/order.txt`），等价于任务单序列，
加上必要的 kit 前置。

### 4.2 结果（`logs/evidence_compile_summary.txt`，逐条日志在 `logs/*.log`）

```
modules compiled: 254
non-zero rc: 0
total wall: 7005 s (116.8 min)
peak single-compile RSS: 8.99 GB (Nli.Assembly.Nli)
  W1DC_*             n=221 wall=6792 s  (avg 30.7 s/box；峰值 7.3–7.5 GB/box)
  W1DCAssembly*      n= 10 wall=  45 s
  Nli.Assembly.Nli   n=  1 wall=  34 s
  W1DC15873          n=  1 wall=  27 s
  Kepler.Assembly    n=  1 wall=   6 s
  Kepler.Final       n=  1 wall=   5 s
  （其余 kit 各 2–8 s）
```

- 每个模块 `: error` 行 = 0。
- 池中 221 个 `W1DC_*.olean` 均存在且新于对应源文件（`stale/missing=0`）。
- 旧路径 olean 已从池中隔离到 `/tmp/nli-p5b-scripts/old_olean_backup/`（池内
  `Kepler/NliBanks21.olean` 不存在）。
- 两次平台默认 60 min 后台停止（13:11、14:14）按 §3 视为恢复事件，从被中断模块
  原样 resume；**未设置任何 agent 超时、未用外部 killer**。

## 5. 根面（逐字节不变）

```
基线（主仓 .lake-432，P5-b 前）:
  lines=589
  sha256=b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069
池候选（/tmp/nli-p5b-pool，重编后）:
  lines=589
  sha256=b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069
diff baseline_root.txt root_pool.txt  → DIFF-EMPTY
```

（`logs/baseline_root.txt`、`logs/root_pool.txt`，探针
`import Kepler.Final` + `#print axioms Kepler.the_kepler_conjecture_e2e`。）

## 6. 抽样与负探针

- 抽样（只 import 新路径模块）：
  ```
  import Kepler.Nli.Banks.Cell3.NliBanks21
  #print axioms Kepler.NliBanks21.bank_QZECFICwt1_of_core
  → 'Kepler.NliBanks21.bank_QZECFICwt1_of_core' depends on axioms:
    [propext, Classical.choice, Quot.sound]      RC=0
  ```
- 负探针（旧路径）：
  ```
  import Kepler.NliBanks21
  → error: object file '/tmp/nli-p5b-pool/Kepler/NliBanks21.olean'
    of module Kepler.NliBanks21 does not exist       RC=1
  ```
  即旧模块已 unknown；池首个 `Kepler/` entry 独占解析，未回落 `.lake-432` 旧 olean。

## 7. 静态闸（工作树内）

```
scripts/check_acceptance_targets.py            → CHECK PASS（0 FAIL）
  defaultTargets closure = 885（不变）  Kepler.Final closure = 9165（不变）
scripts/sorry_census.py --check --no-tsv       → CHECK PASS
  repo-token 43421 / 210 files；cone-token 498 / 34 files；cone-decl 496；
  asm-decl 53；map SORRIED=48；LP-debt 42889  （全部与基线一致）
check_wt1_generated.py                         → OK (221 files)
```

`docs/` 零改动（`git status --porcelain docs/` 为空；首次 census 误写 tsv 已 checkout 还原）。

## 8. patch

- 位置：`~/c17_backup/lane_snapshots/nli-p5b-banks21-w1/patch.diff`
  （`git add -A && git diff --cached --no-renames`，1,495 行，
  sha256 `d140c3d834120493de04333d1c5e1669833a11a09c638a26ef1b15e350c59f10`）
- 改动面（12 项）：
  `lean/Kepler/NliBanks21.lean` **D**；
  `lean/Kepler/Nli/Banks/Cell3/NliBanks21.lean` **A**（blob 同旧）；
  6 个 tracked importer **M**；2 个 legacy importer **M**；
  `gen_m9.py` **M**；`gen_all.py` **M**；`manifest.sha256` **M**（221 行）。
  221 个 `W1DC_*.lean` **不进 patch**（gitignored）。
- 头全部 `a/lean/... b/lean/...`（§7.1-15）。
- pristine `ce251424`（`/tmp/nli-p5b-pristine`，reset --hard + clean）：
  ```
  git apply --check patch.diff   → PASS
  git apply patch.diff && git add -A && git write-tree
  = aa934e104990a5b4166051fe3ab40d98f08a275d
  车道 index tree = aa934e104990a5b4166051fe3ab40d98f08a275d   （全等）
  ```

## 9. 偏离 / 落地后动作

1. **+2 legacy importer**（任务单只列 6 个 tracked）；原因见 §3。
2. **重编集合 254 > 任务单序列**：池 olean 的传递 import 闭包含旧路径，必须按反向
   闭包重编（§4.1）。这是池/环境事实，不是陈述或证明改动。
3. 221 个生成物 gitignored ⇒ **落地后必须** `make gen-wt1`
   （或 `python3 -I lean/scripts/wt1emit/gen_all.py`）在工作树重建 221 件；否则
   `Kepler/Text/TaylorSecond/W1DC_*.lean` 缺失、`W1DCAssembly*` 无法编译。
   `manifest.sha256` 已随 patch 落库，`make check-wt1` 可校验。
4. 未改任何陈述/定义/证明体；未新增/删除 `axiom/sorry/admit/native_decide`；
   未碰 certtm hold 区。

## 10. 纪律

- 未 commit / 未 push；主仓 `git status --porcelain` 为空。
- 车道只跑单文件 `nice -n 19 lean`（≤1 lean），未跑 `lake build` / `auto_gate.sh` /
  地图仪器；驱动脚本 PPID=1 自杀检查、无 `exec`。
- 编译前护栏：pressure < 2 且 lean 总 RSS < 16 GB（与 p6 车道并存时实际触发过一次
  GUARD-WAIT，自动等待后继续）。
