# DELIVERY — eng-acceptance-gate-w1

车道：eng-acceptance-gate-w1（P0-1 / P0-2 / P0-3 三件工程闸，用户 2026-11-23「3 批」明批）。
规格正本：`~/c17_backup/lane_snapshots/lean4-large-project-practices-w1/evidence/recommendations.tsv`
P0-1/P0-2/P0-3 行（动作/验收列照抄执行）。
工作目录：`/tmp/eng-acceptance-gate-w1/`（gitwrap = 打 patch 的 pristine 树）。
快照：本目录。**未 commit**，主仓 tracked 零改动（全程只跑过只读 git 命令 +
唯一 lake 命令 `lake env printenv LEAN_PATH`，均在车道副本内执行）。

## 0. 基座说明（重要：工单基座 6b5aa7da，落库时主仓 HEAD 已前移）

会话中途编排者落了 `319af31e`（D1 幻影 import 修复）与 `b126d03f`（续1429，
IysL23 36 件搬快照主树清零），主仓 HEAD 现为 **b126d03f**、工作树全净
（`git status --porcelain` = 0 行）。本车道 patch **以 b126d03f 为基座生成**，
同时验证对工单基座 6b5aa7da 可应用：

- `git apply --check` 于 6b5aa7da archive 树：**OK**（logs 见下）
- `git apply` 实际应用 + 全闸重跑于 b126d03f archive 树：**OK**
- 依据：本 patch 改的 6 个 tracked 文件在 6b5aa7da..b126d03f 之间**零改动**
  （`git diff --stat 6b5aa7da..b126d03f -- <6 文件>` = 空）。

HEAD 前移对 census 的影响（实测，全部对 pins 无影响）：非 comment 四总数
不变（43,422/499/42,889/497）；行注释 token 32→33；Final import 闭包
8,869→8,870（D1 修复新增 TameSpine 模块入锥，零 sorry）；default 闭包 1,249 不变。
**census TSV 样张与 pins 按当前 HEAD b126d03f 生成/钉定。**

## 1. P0-1 命名验收 target（验收 root = Kepler.Final）

### 改了什么

1. `lean/lakefile.toml`（+11 行）：尾部追加 `[[lean_lib]] name = "KeplerAcceptance"`，
   `roots = ["Kepler.Final"]`；**`defaultTargets = ["Kepler"]` 未动**（脚本钉死断言）。
2. `AGENTS.md` §5 追加第 5 条（验收 root = Kepler.Final 说明，tracked → patch）。
3. `docs/tools.md` §4 插入「验收 root = Kepler.Final」段（tracked → patch）。
4. `Makefile` 头部注记「验收 root = Kepler.Final」（与 P0-2 闸门同一文件，见 §2）。
5. 新增 tracked 脚本 `scripts/check_acceptance_targets.py`（P0-1 验收列要求的
   静态检查：解析 lakefile + import 图，断言 Kepler.Final 是某 lean_lib 的 root、
   出现在验收文档三处、defaultTargets 未改、ci.yml 无全树构建、根探针在场）。

### 怎么验的（输出原文）

a) lakefile 语法未破坏——`lake env printenv LEAN_PATH`（本车道唯一 lake 命令，
   在车道副本同一环境根下 A/B 两版 lakefile 各跑一次）：

```
A_RC=0            # pristine lakefile（6b5aa7da 原文）
B_RC=0            # patched lakefile（含 KeplerAcceptance）
PRINTENV_IDENTICAL   # diff A B = 空：LEAN_PATH 逐字节一致，新增 lean_lib 不改变环境
```

b) 静态读回（tomllib）：

```
defaultTargets = ['Kepler']
lean_lib: {'name': 'Kepler'}
lean_lib: {'name': 'KeplerAcceptance', 'roots': ['Kepler.Final']}
```

c) `python3 scripts/check_acceptance_targets.py` → **exit 0**，17 条 PASS / 0 FAIL
（全文 `logs/acccheck_final.out`），关键行：

```
[PASS] lakefile 存在 roots 含 Kepler.Final 的 lean_lib（KeplerAcceptance） —— KeplerAcceptance
[PASS] defaultTargets 未改（== ["Kepler"]） —— 当前 = ['Kepler']
[PASS] Kepler.Final 不在 defaultTargets（Kepler）闭包内 —— default build ≠ 验收 —— default closure = 1249, Final closure = 8870
CHECK PASS（0 条 FAIL）
```

（闭包数 1,249 / 8,870 与 practices REPORT 的 1,249 / 8,869+1[D1 新模块] 一致。）
d) `make acceptance-check` → **exit 0**（= 本脚本 + census --check）。

## 2. P0-2 遗留全树入口隔离

### 改了什么

1. `Makefile`（整文件重写，+50/−30）：`build`/`check`/`reprove` 改为闸门——
   打印「禁止全树构建（AGENTS §4）+ 验收 root = Kepler.Final + 指引」并 exit 1；
   原命令改名保留 `build-legacy-unsafe` / `check-legacy-unsafe` /
   `reprove-legacy-unsafe`（注释明示「仅供考古对照，不要运行」）；
   新增 `acceptance-check`（零编译静态自检 = P0-1 脚本 + P0-3 census --check）。
2. `.github/workflows/ci.yml`（+21/−25 中的重写）：push/PR 触发与全树构建、
   Mathlib cache 步全部移除；改为**仅 `workflow_dispatch`** 触发的静态闸
   （两个 job step：`check_acceptance_targets.py` + `sorry_census.py --check --no-tsv`；
   注释写明「build 成功不构成验收、根面验收由编排者亲跑」）。
3. `lean/scripts/AxiomAudit.lean`：`import Kepler.Final` + 文末
   `#print axioms Kepler.the_kepler_conjecture_e2e`（注释说明前 4 条是 2026-09
   旧口径、期望输出形态 = 标准三 ∪ 585 native + 当前锥内 sorryAx 债、
   编译需完整 8,870 模块闭包、由编排者岛协议执行）。

### 怎么验的（输出原文）

a) `make check`（车道副本 + gitwrap 双处）：

```
ERROR: 禁止全树构建（lake build / rm -rf .lake/build）—— AGENTS.md §4。
  验收 root = Kepler.Final；验收走编排者岛协议（单文件 lean -o）+ #print axioms。
  零编译静态自检：make acceptance-check；考古对照：* -legacy-unsafe（勿跑）。
make: *** [check] Error 1
```

退出码实测：`make check`=2、`make build`=2、`make reprove`=2（reprove 在闸门处
截停，不会触达 `rm -rf .lake/build`）。**口径说明**：验收列写的「exit 1」在 GNU
make 下无法精确达成——make 对失败配方恒返回 2（其文档定义 2 = any other error）；
本车道按「非 0 + 指引打印」落实，真正精确 exit 1 的是两个 Python 闸
（check_acceptance_targets.py / sorry_census.py --check）。
b) `grep -n "lake build" Makefile .github/workflows/*.yml` 命中面：Makefile 中
   仅闸门指引文本与 `*-legacy-unsafe` 禁用分支；ci.yml **零命中**（连注释都不含
   该字面量，`check_acceptance_targets.py` 有硬断言 `[PASS] ci.yml 不再包含 lake build`）。
c) actionlint：本机不存在（`which actionlint` 空）。**UNRESOLVED**：未跑 yaml lint；
   静态自查已做——ci.yml 为 21 行手工复核（on:/jobs:/steps: 缩进与键序、无 tab、
   无 push/pull_request 残留、`workflow_dispatch:` 空映射合法），且静态闸的两条
   run 命令已在 gitwrap 实际执行通过（见 §3 之 make acceptance-check 与
   logs/mk_acc.out）。**建议编排者侧有 actionlint 时补跑一次。**
d) `make acceptance-check` → **exit 0**，`CHECK PASS（0 条 FAIL）` + census
   `CHECK PASS`（logs/mk_acc.out，17 PASS + census 对账行）。
e) AxiomAudit.lean：零 Lean 编译（车道禁令），静态核对 = check_acceptance_targets
   断言 `[PASS] AxiomAudit.lean 含根面探针 —— the_kepler_conjecture_e2e`。
   该文件能否真实编译（需 8,870 模块 olean 闭包）留给编排者，属根面验收范畴，
   非本车道验收线。

## 3. P0-3 sorry census

### 改了什么

1. 新增 tracked 脚本 `scripts/sorry_census.py`（约 470 行，纯 stdlib、只读）：
   token 口径 = practices 同款（fs-walk `lean/`，跳 .lake/.git/_distfiles；
   块注释 `/-.*?-/` 移除；`\bsorry\b`）；**总数口径 = 非 comment token**
   （行注释 token 单列 kind=comment，不入四总数）；声明级解析（namespace/section/
   end 栈 + 顶层声明起始正则 + `:=\s*sorry\s*\Z` stub 判定）；cone = 模块
   `Kepler.Final` 的 import 闭包（与 practices 同一 import 正则）；`--check` 对账
   模式；`--tracked-only`/`--repo`/`--out`/`--no-tsv`/`--expect-*` 可调。
2. 新增 `docs/sorry-census.tsv`（当前 HEAD 生成，43,455 行 = 1 header +
   43,454 token 行）：列 = `file / line / declaration / in_import_cone / kind`
   （规格 4 列 + 追加 `line` 列便于定位，见 §6 偏差声明）。

### 口径与对账（核心证据）

**repo-token 43,422 是逐文件精确复现，不是总数巧合**（logs/perfile_reconcile.log，
practices `per_file_metrics.tsv` 逐文件 vs 本 census，b126d03f 应用 patch 后树）：

```
逐文件对账：practices per_file_metrics.sorry vs 本 census（b126d03f 应用 patch 后树）
不一致文件数: 0
sum theirs = 43422  sum mine_noncomment = 43422  sum mine_all = 43455
```

practices 报告的 43,422/499/42,889 全部等于本 census 的**非 comment** 口径
（其 evidence 由剥行注释的 careful pass 产出）；本 census 把行注释 token 保留为
kind=comment（实测 33 个 repo / 31 个 cone），口径差异已在脚本 docstring 与本档写清。

`python3 scripts/sorry_census.py --repo . --check`（当前 HEAD，exit 0）原文
（logs/census_final.out）：

```
repo-token (非 comment)   : 43422  in 208 files  (另有行注释 token 33，不计入总数)
cone-token (Kepler.Final import closure, 非 comment) : 499  in 32 files  (closure size 8870 modules, 另有行注释 token 31)
    cone breakdown Kepler/Assembly.lean         54
    cone breakdown Kepler/Statement.lean        1
    cone breakdown Kepler/Text                  444
cone-decl (cone 声明级, 非 comment, 去重) : 497  (其中 Kepler/Assembly.lean: 54)
LP-debt (Kepler/Text/LP/)         : 42889
--- check ---
map SORRIED=51（stale 基线 51）  census: cone-decl=497  asm-decl=54  asm∩map（当前仪器口径债）=49  stale-豁免=2  清单侧允许项=5
CHECK PASS
```

四个总数全部与 practices REPORT 精确一致：repo-token 43,422/208 文件、
cone-token 499/32 文件（Text 444 + Assembly.lean 54 + Statement.lean 1）、
LP-debt 42,889（Kepler/Text/LP，全在锥外）。cone-decl = 497 为本 census 新数
（import 锥声明级，≥ proof-term 仪器口径，属预期更宽）。

**仪器 51（stale）→ 账本 49 的静态独立复现**：`e2e-reachability-map.tsv` SORRIED
段 51 名中，census 找不到 sorry 的恰好 2 条 =
`Kepler.Assembly.nliCell3QZECFICwt2A`、`Kepler.Assembly.nliCell3QZECFICwt0sqrt8`
（wt2A 家族，AGENTS §1：`1ec06b28` 2026-11-20 验收闭环）→ asm∩map = **49**，
与账本「48 nli* + 1 hLP」吻合。这 2 条钉死在脚本 `EXEMPT_STALE_SORRIED` 常量
（注释写明依据）；任何计划外缺失 → CHECK FAIL。
Assembly 静态债声明 54 = 49 + 5 条 `*Ids`（`theorem nli*Ids : AllCertified *Ids := sorry`，
Assembly.lean:1949 自注「仍是同一债务的清单侧形态」，仪器不计为独立 proof-term 债）
——钉死在 `ASM_STATIC_EXTRA_ALLOW`，名单外新增 → CHECK FAIL（即新增声明级债必红）。
「新增 sorry 使 --check 非 0」由三个 token pin（43,422/499/42,889）+ 名单对账共同保证。

**负向测试**（锥内 Statement.lean 追加 1 条 `:= by sorry`）：

```
CHECK FAIL: repo-token(非comment) 43423 != 期望 43422（…不许硬凑）
CHECK FAIL: cone-token(非comment) 500 != 期望 499（Text 444 + Assembly 54 + Statement 1）
CHECK FAIL
NEGTEST_EXIT=1
```

（初次管道取码误读为 0，脱管道复测真实 exit = 1；正向基线树 exit = 0。）

**双模式一致性**：fs-walk（含 untracked）与 `--tracked-only` 在两个时点树上
四总数完全相同（untracked IysL23 34 文件的 `sorry` 词全在注释内、CertD.lean
零 token）→ pins 无需分模式；CI checkout 树（纯 tracked）与本机 fs-walk 同值。
removed/masked 计数 parity：全程零不一致文件（PARITY WARN 未触发过）。

## 4. patch.diff 与交付文件

`patch.diff`（快照根；`git -C gitwrap diff --cached` 产出，双侧 `a/... b/...`，
基座 b126d03f，对 6b5aa7da `git apply --check` 亦 OK）：

```
 .github/workflows/ci.yml            |    30 +-
 AGENTS.md                           |     7 +
 Makefile                            |    50 +-
 docs/sorry-census.tsv               | 43456 +++++…（新文件）
 docs/tools.md                       |     7 +
 lean/lakefile.toml                  |    11 +
 lean/scripts/AxiomAudit.lean        |    10 +
 scripts/check_acceptance_targets.py |   152 +（新文件）
 scripts/sorry_census.py             |   471 +（新文件）
 9 files changed, 44164 insertions(+), 30 deletions(-)
```

`files/` = 9 个文件的可读副本（6 改 + 3 新；`lean_lakefile.toml` 即
`lean/lakefile.toml`）；`logs/` = 全部验证输出原文（census_final /
acccheck_final / final_acc（应用后树终验 exit 0）/ mk_check / mk_acc /
negtest / census_tracked / printenv A/B / perfile_reconcile / lakefile_patched.toml）。

## 5. 落库建议（编排者）

1. `git apply --check patch.diff` → `git apply`（b126d03f 或其后代；6 文件在
   6b5aa7da..b126d03f 无改动，两基座皆可）。
2. 落库后亲跑 `python3 scripts/check_acceptance_targets.py` 与
   `python3 scripts/sorry_census.py --check --no-tsv`（编排者机器复跑，勿转述本档）。
3. AxiomAudit.lean 编译验收（需 Assembly/Final olean 闭包齐）由编排者按 tools.md
   §4 口径执行——本车道零编译，未跑。
4. pq 对表按 AGENTS §5.4 由编排者做（本车道不改账本层）。

## 6. 偏差与边界声明（UNRESOLVED/近似性全清单）

1. **actionlint 未跑**（本机无）——ci.yml 静态自查已做 + 两条 gate 命令实跑通过；
   建议 actionlint 可用时补跑。
2. **`make check` 退出码为 2 非 1**：GNU make 失败配方恒返 2；闸门语义 = 非 0 +
   指引；精确 exit 1 由两个 Python 闸承担。
3. **census 声明级解析是静态近似**：namespace/section 栈 + 行首声明正则 +
   `:= sorry` stub 判定；字符串内伪结构、跨行属性、匿名 instance（记作
   `anon@L<行>`）等按近似处理；**声明级权威仍是 proof-term 仪器**
   （e2e-reachability-map），本 census 是 import 锥口径的上方覆盖 + 对账工具。
4. **TSV 追加了 `line` 列**（规格 4 列之外）——便于人工定位，机器消费可忽略。
5. **pin 语义**：43,422/499/42,889/51/豁免 2 条/允许 5 条是 2026-11-23 基线钉定；
   任何 sorry 变动（增或合法清偿）都会使 `--check` 非 0，需**有据改 pin 并入账**，
   这正是闸门行为而非缺陷。
6. 块注释剥离用 practices 同款非嵌套正则（`/-.*?-/`）；嵌套块注释按非嵌套近似，
   与 practices 口径一致（parity 检查全程零告警）。
7. 车道副本为跑 printenv 曾 APFS 克隆主仓 packages（7.4G）至 lane，验证后已删除；
   克隆内发现 3 个上游原生相对 symlink（batteries docs、mathlib bench 脚本），
   非 olean 池链接、不指向主仓，纯记录（雷区 §7.1-19 口径）。
8. 主仓 `lake` 进程零次；唯一 lake 命令 `lake env printenv LEAN_PATH` 只在车道副本
   跑过（工单明批例外）；主仓 tracked 零改动，未 commit。

—— eng-acceptance-gate-w1，2026-11-23
