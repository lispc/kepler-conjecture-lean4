# refactor-a3 DELIVERY — 拆除「全树构建」误触扳机（纯静态）

- Lane: `refactor-a3`
- Base: `004237b6`（branch `main`，工作区干净）
- Worktree: `/tmp/refactor-a3`（detached，仅本 lane 写）
- 无 commit / 无 push / 无 reset；主仓 tracked 文件未动；未跑任何 lean/lake。
- patch: `~/c17_backup/lane_snapshots/refactor-a3/patch.diff`（4 文件，+69/−22，`git diff --cached -M`）

## 1. 改动清单

| 文件 | 改动 | 目的 |
|---|---|---|
| `Makefile` | 删除 `reprove-legacy-unsafe` 目标及 `.PHONY` 条目；`build-legacy-unsafe` 增加 3 行 WARNING（只构建 `defaultTargets`=KeplerText，不是 legacy 全树）；`check-legacy-unsafe` 注释标明 4.32 口径；文件头重写默认构建/验收/禁全树三件事并指向 `lean/lakefile.toml` 与 `docs/MIGRATION-436.md`；gate 回显去掉 `rm -rf .lake/build` 字样 | 消除唯一会清空 `.lake/build` 的配方；消除「legacy-unsafe = 全树」误导 |
| `lean/lakefile.toml` | `Kepler` lib 显式 `globs = ["Kepler.*"]`；上方加 `DO NOT BUILD` 醒目注释（为何不能删、为何不能建）；`KeplerText`/`KeplerAcceptance` 注释同步「默认 / 验收」措辞 | 全树成员资格显式化 + 入口警示 |
| `scripts/check_acceptance_targets.py` | 第 5 节守卫拆成 7 条强化断言：gate `exit 1`、保留 legacy-unsafe 与「禁止全树构建」、无 `rm -rf`、无 `reprove-legacy-unsafe`、`build-legacy-unsafe` 必须明示 defaultTargets 且「不是 legacy 全树」、唯一裸 `lake build` 只允许在 legacy 目标内、recipe 不得点名任何 target | 把本 lane 的删除面固化成静态闸，防止回潮 |
| `docs/tools.md` | §4 一处陈旧数字更正：`defaultTargets = ["Kepler"]`（1,249 模块）→ 4.36 的 `["KeplerText"]`（868 模块），并点明 legacy lib 的 glob 全树也被禁 | 该句正是「默认 = Kepler ⇒ 可 lake build Kepler」的误触前提；仅此一句，历史/归档未动 |

## 2. 关键决策与依据

### 2.1 为什么保留 `Kepler` lib（不删）

- `lean/scripts/auto_gate.sh:568` 的模块闸是 `timeout 3600 lake build "$MODULE"`。单模块 target 只有在某个 lib 的
  module 集合里才能被解析（`Lake/Config/LeanLibConfig.lean:139-145` `isBuildableModule`：
  `globs.matches mod` 或 `roots 前缀 ∧ globs.matches root`）。
- `/tmp/laketest`（4.36）实测：lib 的 roots 明确时不再覆盖任意 `Kepler.**`，`lake build Foo.Bar` 报 unknown target。
  删掉 `Kepler` lib 会让闸的模块 build 全部失效。
- 因此保留 lib + 显式全树 glob，并用 `DO NOT BUILD` 注释把危险钉死；默认构建仍是 `KeplerText`
  （`defaultTargets = ["KeplerText"]`，闭包 868 模块）。

### 2.2 为什么删 `reprove-legacy-unsafe`

- 它是仓库内唯一 `rm -rf .lake/build` 配方（改前 `Makefile:43-45`）。4.36 主仓 `.lake` 已有 868 个 Text 锥 olean，
  跑一次就全删，重建成本/内存风险极高，且与 AGENTS §4「主 `.lake` 只读」直接冲突。
- 功能上完全被 `build-legacy-unsafe` + `check-legacy-unsafe` 覆盖；后两者保留作考古。
- 静态闸已固化：`check_acceptance_targets.py` 断言 Makefile 不含 `rm -rf`、不含该 target 名。

### 2.3 为什么写 `globs = ["Kepler.*"]` 而不是任务书字面的 `glob = true`

机器证据（4.36 toolchain 源码，未运行 lean/lake）：

- `~/.elan/toolchains/leanprover--lean4---v4.36.0/src/lean/lake/Lake/Config/LeanLibConfig.lean:46`
  —— 字段是 `globs : Array Glob`，**没有** 布尔 `glob` 字段。
- `.../Lake/Load/Toml.lean:278-285`（`decodeRoots`）—— TOML 只特别处理 `globs` 键。
- `.../Lake/Load/Toml.lean`（`decodeTomlConfig`）—— 未识别的键被**静默忽略**（`else return cfg`）。
  即字面 `glob = true` 不会报错，但也不产生任何效果，是死配置，且会误导后来者。
- `.../Lake/Config/Glob.lean:31-35` + `.../Lake/Load/Toml.lean`（`Glob.ofString?`）——
  `"Kepler.*"` 解析为 `Glob.andSubmodules Kepler`，匹配 Kepler 自身 + 全部 `Kepler/**` 子模块。

结论：`globs = ["Kepler.*"]` 是任务书「显式 glob 全部 Kepler/**」在 Lake 4.36 下的**真实写法**。
行为差异仅一处（需编排者知悉）：改前默认 `globs` 是 `[Glob.one Kepler]`（只选聚合器模块，但其 90 个 import
递归拖出全树）；改后 lib 的 module 集合显式包含全部 `Kepler/**`。单模块 target 解析、`KeplerText` 默认构建、
`KeplerAcceptance` 验收 target 均不受影响（`isBuildableModule` 对两者的判定不变）。`lake build Kepler` 改前改后
都是全树，均被 §4 禁止。

### 2.4 `docs/tools.md` 改动边界

- 只改 §4 一句陈旧事实（默认 target 名/闭包）。未动 §3 的 shard/全树禁令、未动任何历史/归档、未动
  pq / README / AGENTS / MIGRATION。
- 其余仍提 `lake build Kepler` 的文件（`PLAN.md:134`、`docs/e2e-reachability-map.md:186`、
  `docs/statement-fix-proposals.md` 多处、`docs/fill-worker-playbook.md:103`、`pipeline/lp/*`）按任务边界**未改**，
  它们是历史记录/工单/pipeline 文档，建议编排者按入口层口径统一处理。

## 3. 验证（全部在 `/tmp/refactor-a3`，纯静态）

| 命令 | RC | 结果 |
|---|---|---|
| `python3 -c "import tomllib;tomllib.load(open('lean/lakefile.toml','rb'))"` | 0 | `TOML OK`；libs = `KeplerText(roots=[Kepler.TextCapstone])` / `Kepler(globs=['Kepler.*'])` / `KeplerAcceptance(roots=[Kepler.Final])` |
| `python3 -m py_compile scripts/check_acceptance_targets.py` | 0 | PY OK |
| `python3 scripts/check_acceptance_targets.py` | 0 | **22 PASS / 0 FAIL**，末行 `CHECK PASS（0 条 FAIL）` |
| `make acceptance-check` | 0 | gen-wt1 幂等（221 文件，git-ignored）→ checker PASS → sorry census `CHECK PASS`；`SORRIED=48`（stale 基线 48） |
| `make build` | 2（make 包装 exit 1） | 打印「禁止全树构建」四行后 `exit 1`；`make: *** [build] Error 1` |
| `make reprove` | 2（make 包装 exit 1） | 同上；**无任何 rm 动作** |
| `make -n reprove-legacy-unsafe` | 2 | `No rule to make target`（目标确已删除） |
| `~/.kimi-code/bin/rg -n 'rm -rf' Makefile` | 1 | 无输出（空） |
| `~/.kimi-code/bin/rg -n 'lake build' Makefile` | 0 | 仅 2 行：`:39` gate 的 `@echo` 警告；`:52` `build-legacy-unsafe` 的**裸** `lake build`（= defaultTargets） |
| `git diff --check` | 0 | 无空白错误 |
| `git status --short` | 0 | 仅 4 个修改文件：`Makefile` / `docs/tools.md` / `lean/lakefile.toml` / `scripts/check_acceptance_targets.py` |

- `make -n build-legacy-unsafe` 确认执行面为：3 行 WARNING + `cd lean && lake build`（无 `Kepler` 参数、无 rm）。
- 未运行 `make check-legacy-unsafe`：它会在 4.36 Text-only 树因缺 `Kepler.Assembly` olean 失败，已在 Makefile 注释说明；
  本任务禁跑 lean，故只做静态检查。

## 4. 未解决 / 需编排者裁决

1. **`globs = ["Kepler.*"]` vs 字面 `glob = true`**（见 2.3）。我按 Lake 4.36 真实 schema 实现了「显式全树 glob」，
   但这是对任务书字面的偏离，且把 `Kepler` lib 的 module 集合从「聚合器」扩成「全部 Kepler/**」（构建面两者都是全树）。
   若编排者坚持零行为变更，可改为 `globs = ["Kepler"]`（行为等价旧默认），但注释需相应改写。
2. **未跑 lake 验证 lakefile schema**（任务禁止 lean 进程）。`globs` 键的正确性来自 4.36 toolchain 源码只读核对；
   若后续编排者跑 `lake build KeplerText`，应确认 lake 正常加载 lakefile（预期无 "unknown field" 报错，未知键本就静默）。
3. **`check-legacy-unsafe` 在 4.36 树上预期失败**（缺 Assembly olean），保留仅作考古；未新增替代入口。
4. **Makefile 之外仍有 `lake build Kepler` 文案**（见 2.4），按边界未动，留给编排者统一入口层。
5. 观察（非本 lane 引入）：`make acceptance-check` 的 import 闭包报告与 `docs` 中「闭包 9,137」不完全一致
   （本 worktree 生成 wt1 前 8,905，生成后 census 报 9,138）；未改任何数字文档。
