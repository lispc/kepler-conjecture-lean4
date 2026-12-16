# DELIVERY — nli-p4-assembly-w1

**一句话结论**：`lean/Kepler/Assembly.lean` 的 NLI 债区（第 188–1842 行，1655 行 / 113 声明）
已逐字节搬入新模块 `lean/Kepler/Nli/Assembly/Nli.lean`，Assembly 1972 → 318 行；
同 patch 更新 `scripts/sorry_census.py` 的 Assembly 文件集。三模块 4.32 池内编译 RC=0、
error 0；根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 与 `.lake-432` 基线
**逐字节 diff 为空**（589 行 = 585 native + propext/sorryAx/Classical.choice/Quot.sound）；
双静态闸 PASS；patch 在 pristine 工作树 apply-check PASS 且 tree SHA 全等。
无 BLOCKED、无新增/删除 sorry、无陈述/定义改动。

- 工作树：`/tmp/nli-p4-assembly-w1`（base `82c7bdf1`，detached）
- 池：`/tmp/nli-p4-pool`（`cp -Rc /tmp/nli-p2-pool`，`find -type l | wc -l` = 0）
- 工具链：`~/.elan/toolchains/leanprover--lean4---v4.32.2/bin/lean`
- 主仓：`git status --porcelain` = 0 行，HEAD 仍 `82c7bdf1fe8a4ba8c4db1c37c80d3a196d30d45e`
- 快照：`~/c17_backup/lane_snapshots/nli-p4-assembly-w1/`（本文件 + `patch.diff` + `logs/` +
  `names113.txt` + 5 个 evidence JSON + `e2e_base.txt` / `e2e_cand.txt`）

## 1. 搬移范围与 sha256

| 对象 | 行数 | 字节 | sha256 |
|---|---|---|---|
| HEAD 原 `Assembly.lean`（`git show 82c7bdf1:lean/Kepler/Assembly.lean`） | 1972 | 110,205 | `4d186c122d9c0179c4657767e479c627a2b2a1ea3454cc5239019f32e22c0d0a` |
| P = 保留前缀 1–187 | 187 | 9,971 | `ae01f0530157d819b9eaa44f6d0abf26cd89b64781809da5a58843631e91e7dc` |
| M = 搬走块 188–1842 | 1655 | 92,331 | `8c8a954400dfef6efe214e6016bbd645a2900a3946c48dbc449ec8db4ae42b34` |
| S = 保留后缀 1843–1972 | 130 | 7,903 | `223e7436ea9f4f5f3971f41bdaa709e6d9b03332dbe9b6ffb7cc7abef35dcc04` |
| 新 `Kepler/Nli/Assembly/Nli.lean` | 1756 | 97,817 | `7e8d6851bb1d386169ba1007807c51c1976393d5e2496a3eb259c526b5e25669` |
| 新 `Assembly.lean` | 318 | 17,952 | `46ef36c98f0d24cfe7993a4c096ddb7d96096373c414e90e11d54e85c2056279` |

- M 首行 = `/-! ### 2a'. T1 中层骨架 —— 单根接口 sorry 的六分量展开（2026-10-08，`
- M 末行 = `theorem nliKcblrqcIneqDefIds : AllCertified kcblrqcIneqDefIds := sorry`
- 搬走块内 4 处 `set_option maxHeartbeats 1000000 in`、全部 `/-!`/`/--` 注释、空行均原样。

## 2. 机械保真（重建证明，`final_verify.py` 从 git blob 重算，非流水线内自证）

断言全部为真（`final_verify.json`）：

1. `P + M + S == HEAD 原文件`（sha256 `4d186c12…`）。
2. 新模块中 M 是**连续逐字节子串**：offset 5465，且 `M_occurs_once == true`；
   子串 sha256 = `8c8a9544…` = 原 M。
3. `new_assembly == old[:97行] + INS + old[97:187] + S`，其中
   `INS = "import Kepler.Nli.Assembly.Nli  -- P4: NLI 债区原样搬出（2026-11-28）\n"`；
   即新 Assembly 恰好 = P + 1 行 import + S（未删 attribute 行）。
   行数闭合：P 187 + S 130 + INS 1 = **318** = 新 Assembly 行数。
4. M 边界：M 前字节 = `\n`，末字节 = `\n`（行边界切割）。
5. diff 统计：`Assembly.lean` `1 insertion / 1655 deletions`；
   `Nli.lean` `1756 insertions / 0 deletions`；`sorry_census.py` `19 / 6`。

## 3. 声明计数

- M：**113** 个声明（掩码注释后正则清点）：97 个 `nli*`（含 4 个 `private theorem`：
  `nliRest6096597438b_hybrid_sin` / `_two_atan` / `_cos797_pos` / `_cos797_lt_one`）
  + 14 个非 nli `private theorem`（`w2*` helper）+ 2 个 LP 查询服务引理
  （`lpIneqs_domain_covered`、`certifiedIneqHolds_eq_table_of_mem`）。
- 新模块：**113**，名字集合与 M **完全相等**（`M-only = []`，`new-only = []`）。
- 新 Assembly 保留：**22** = 7 `proj_nliContrav_*` + 6 `proj_nli_*` +
  4 中段（`certifiedIneqHoldsPilotCase`、`lpArchiveCertificatesDebt`、
  `lpArchiveCertificates`、`linearProgrammingResultsOf`）+ 5 尾部
  （`nonlinearInequalities`、`linearProgrammingResults`、`goodListArchive`、
  `assembly`、`the_kepler_conjecture_from_interfaces`）。
- 113 名单全文：`names113.txt`；机械对账原始 JSON：`decl_check.json`。
- sorry 声明：M 内 52（52 条 `declaration uses sorry` 警告）+ Assembly 保留区 1
  （`lpArchiveCertificatesDebt`）= 53，与 census `asm-decl=53` 一致；token 不变。

## 4. 验证矩阵（15 条，全部机器输出；日志在 `logs/`）

| # | 检查 | 命令 | 结果 |
|---|---|---|---|
| 1 | 新模块编译 | `lean -o /tmp/nli-p4-pool/Kepler/Nli/Assembly/Nli.olean …/Nli.lean` | RC=0，42.4 s，peak RSS 8,374 MB，`error` 0 行；警告 63 = 52 sorry + 9 unused simp arg + 1 `push_neg` deprecated + 1 `norm_num` no-op（均为原证明文本自带） |
| 2 | 缩体 Assembly 编译 | 同上 → `Kepler/Assembly.olean` | RC=0，6.1 s，peak 7,326 MB，`error` 0 行；警告 2（`sorry` + unused `hnl`，均在保留区 1843+） |
| 3 | Final 编译 | 同上 → `Kepler/Final.olean` | RC=0，6.1 s，peak 4,472 MB，`error` 0 行；产物 sha256 `12c60f2f…` **与 `.lake-432` 基线 Final.olean 逐字节相同** |
| 4 | e2e 基线公理（`.lake-432`，未改动） | `ProbeE2E.lean`（`import Kepler.Final` + `#print axioms Kepler.the_kepler_conjecture_e2e`），LEAN_PATH 不含池 | RC=0，12.6 s；输出 589 行（585 native + 4 标准/债务） |
| 5 | e2e 候选公理（池） | 同探针，LEAN_PATH 池优先 | RC=0，4.8 s；`diff` **空**，两份 sha256 均 `b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069` |
| 6 | textCapstone（4.32） | `import Kepler.TextCapstone` + `#print axioms Kepler.Assembly.textCapstone` | RC=0；`[propext, Classical.choice, Quot.sound]` |
| 7 | FQN 归位 | 只 `import Kepler.Nli.Assembly.Nli`，6 个 `#check` + `#check Kepler.Assembly.nonlinearInequalities` | 6 名全部解析为 `Kepler.Assembly.*`；第 7 条 = `error(lean.unknownIdentifier): Unknown identifier 'Kepler.Assembly.nonlinearInequalities'`（该探针唯一 error，RC=1 属预期，证明无反向依赖/无环） |
| 8 | 抽样标准三 | `#print axioms` `nliRestJSPEVYT` / `nliTskGXSA` / `nliCell3CIHTIUM` | 三条均 `[propext, Classical.choice, Quot.sound]` |
| 9 | 抽样开放债 | `#print axioms nliCell3QZECFICwt0` / `nliKcblrqcIneqDef` | 两条均 `[propext, sorryAx, Classical.choice, Quot.sound]` |
| 10 | 类型可打印 | `#check nliCell3Bank` / `nliTskBank` | `Kepler.Text.cell3_bank` / `Kepler.Text.tsk_bank`，RC=0 |
| 11 | 验收静态闸 | `python3 -I scripts/check_acceptance_targets.py` | CHECK PASS（0 FAIL）；default closure **885 不变**，Final closure **9198 → 9199（+1）** |
| 12 | census 静态闸 | `python3 -I scripts/sorry_census.py --check --no-tsv` | CHECK PASS；SORRIED=48、cone-decl=496、asm-decl=53、asm∩map=48、cone-token=498（桶 444+53+1）、repo-token=43421、LP-debt=42889 |
| 13 | 4.36 textCapstone | 同 #6，LEAN_PATH = 主仓 `.lake`（4.36） | RC=0；`[propext, Classical.choice, Quot.sound]` |
| 14 | 4.36 闭包不受影响 | 静态闭包计算 | `Kepler.Nli.Assembly.Nli` ∉ TextCapstone 闭包（885），`Kepler.Assembly` 亦不在；4.36 olean 集合不变 |
| 15 | patch 复现 | pristine `82c7bdf1` 工作树 `git apply --check` → apply → `git add -A` → `git write-tree` | apply-check PASS；pristine tree = lane tree = `40654dd1b84d80c19ede4117864e775e9f967903` |

### 4.1 e2e 公理基线与候选（节选，完整文件 `e2e_base.txt` / `e2e_cand.txt`）

两份均 589 行，头：`'Kepler.the_kepler_conjecture_e2e' depends on axioms: [propext,` /
`sorryAx,` / `Classical.choice,` / `Quot.sound,`；尾：…`tri_shard_4._native.native_decide.ax_1_1]`。
拆分：585 行 `*_native.native_decide.ax_1_1` + 4 行 `propext / sorryAx /
Classical.choice / Quot.sound`。`diff e2e_base.txt e2e_cand.txt` 无输出（diff 为空）。

### 4.2 FQN 探针原始输出（节选）

```
Kepler.Assembly.nliRestJSPEVYT : Kepler.Text.bank_JSPEVYT
Kepler.Assembly.nliCell3CIHTIUM : Kepler.Text.bank_CIHTIUM
Kepler.Assembly.nliTskGXSA : Kepler.Text.bank_TSKAJXYGXSA
Kepler.Assembly.nliCell3Bank : Kepler.Text.cell3_bank
Kepler.Assembly.nliKcblrqcIneqDefIds : Kepler.Assembly.AllCertified Kepler.Assembly.kcblrqcIneqDefIds
Kepler.Assembly.lpIneqs_domain_covered {id : String} (h : id ∈ Kepler.Assembly.idsLpIneqs) :
  (Kepler.Assembly.lpIneqLookup id).isSome = true
ProbeFQN.lean:8:7: error(lean.unknownIdentifier): Unknown identifier `Kepler.Assembly.nonlinearInequalities`
```

## 5. patch

- 文件：`~/c17_backup/lane_snapshots/nli-p4-assembly-w1/patch.diff`（198,978 B，
  sha256 `c83c7c036c43617d301083c300b6f89a2c0fd95d4e687cdc8007a4631d5f20b4`）
- 内容：恰好 3 个文件 —— `lean/Kepler/Assembly.lean`（1+/1655−）、
  `lean/Kepler/Nli/Assembly/Nli.lean`（1756+/0−）、`scripts/sorry_census.py`（19+/6−）。
- 头格式：`diff --git a/lean/… b/lean/…`（`a/lean` / `b/lean` 双侧，无 rename）；
  `git status` 无 `D`、无目标外 `tmp/`。
- base tree `f0e47b1a1f1ed7b5b766295f0fb41832d719d616`；
  lane index tree = pristine apply 后 tree = `40654dd1b84d80c19ede4117864e775e9f967903`。

## 6. 偏离与异常（逐条显式）

1. **`attribute [-instance] Kepler.Text.dartDecEq3` 两处都保留**：新模块与 Assembly
   各自保留原行；实测重复执行**无 error、无 warning**（02 日志仅 2 条保留区警告），
   故未从 Assembly 删除（维持最小 diff）。`attribute [local instance 0] dartDecEq2`
   按局部语义各模块各自保留。
2. **工作树静态闭包初值 8966 而非 9198**：`82c7bdf1` 的 221 个
   `Kepler/Text/TaylorSecond/W1DC_*.lean` 被 `.gitignore:12` 忽略、只存在于主仓工作树，
   git worktree 不含。为让静态闸口径与主仓可比，已把这 221 个 **ignored** 文件
   `cp -c` 进工作树（不进 patch、不进 git index）；之后 Final closure = **9199**，
   与工单预期 9198→9199 一致。
3. **LEAN_PATH 的 4.32 package 路径**：4.32 包树在
   `lean/.lake-432/packages/<pkg>/.lake/build/lib/lean`（不是 4.36 的
   `.lake/packages/mathlib/.lake/packages/...`）。首次误用 4.36 mathlib 报
   `incompatible header`，修正后重跑；最终 LEAN_PATH 见各 log 第 2 行
   （池 → `.lake-432/build/lib/lean` → 7 个 4.32 包 → 4.32 mathlib → 4.32 toolchain）。
4. **新 Assembly 行数 318**（工单写“~320”）：1972 − 1655 + 1 = 318，符合预期范围。
5. **新模块多出 101 行非 M 内容**：模块 docstring 12 行 + 44 条 import（含原有注释行，
   共 71 行）+ open/attribute 13 行 + `namespace`/`end` 5 行；M 本体 1655 行未动。
6. **Nli 编译警告 63 条**：52 条 `declaration uses sorry`（对应 52 个 `:= sorry` 声明）
   + 9 条 unused simp arg + 1 条 `push_neg` deprecated + 1 条 `norm_num` no-op；
   均随原证明文本逐字节搬移，非新增。
7. **FQN 探针 RC=1**：唯一 error 就是要求的 `Kepler.Assembly.nonlinearInequalities`
   unknown；6 个目标名全部通过。
8. **4.36 面未重编任何东西**：只读主仓 `.lake` 跑探针；新模块不在 TextCapstone
   闭包（885），4.36 olean 集合不变。

## 7. 未做 / 交接

- 未 commit / 未 push / 未 reset；主仓 tracked 零改动（`git status --porcelain` 0 行）。
- 未碰 `certtm` / TM3 / Mono* / D 证书 hold 区；未改 `docs/`。
- 池 `/tmp/nli-p4-pool` 保留供复核（含新 `Kepler/Nli/Assembly/Nli.olean`、
  缩体 `Kepler/Assembly.olean`、重编 `Kepler/Final.olean`，均未回灌主仓）。
- `.lake-432` 与 `lean/.lake` 全程只读。
- 供编排者复跑：`logs/gates.log`（双静态闸完整输出）、`logs/01_nli.log`、
  `logs/02_assembly.log`、`logs/03_final.log`、`logs/probe_*.log`。
