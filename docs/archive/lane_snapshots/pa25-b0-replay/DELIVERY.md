# pa25-b0-replay — PA25 replay kit HEAD 验证（纯验证波）

**日期**：2026-11-03　**车道**：`pa25-b0-replay`　**判决：GO（可落库）**

## 0. 验证基线与环境

- 任务基线 HEAD = `f8b3e46f`（pa15-nli5 落库后）。所有读数取自冻结快照
  `git show f8b3e46f:lean/Kepler/Text/PackingAuto25.lean`（artifacts/PackingAuto25_Head_f8b3e46f.lean）。
- **会话中途仓库推进**：任务开始时工作树不干净（`M lean/Kepler/Text/LocalAuto1.lean`，即编排者
  T0 车道的在途工作）；验证收尾时该改动已作为 `a522078c`（terminal11-t0）落库，HEAD 推进到
  `50ad72b9`。**PA25 blob 在 f8b3e46f 与 50ad72b9 逐字相同**（`git ls-tree` 双侧均
  `1ce617cc072c2cc46930862a49d366f6a0811050`），且 `git apply --check` 在新 HEAD 亦 PASS
  ——故本报告全部读数对新 HEAD 逐字有效，无需复编。
- 编译环境：Lean 4.32.2 (`f3b06c70`)，`LEAN_PATH=/tmp/lfainteg/asm_check/leanpath.txt`
  （共享 `.lake`；PA25 链 olean 与 HEAD 一致，全程未读任何依赖 LocalAuto1 内容的读数，
  PackingAuto25 的 import 区不含 LocalAuto1）。所有编译 standalone，未跑 lake/G4/农场。
- 主仓 tracked 零改动（`git status --porcelain` 首查仅 T0 的 LocalAuto1 在途项；尾查仅
  其他车道新出现的两个 untracked 草稿 `lean/scripts/orphan_histogram.lean`、
  `lean/scripts/shadow_map.lean`，均非本车道产生）。kit 文件 sha256 首尾两次实测
  `acd3a32d…c4e` 不变。

## 1. 判决：GO

满足 README「消费条件」全部 4 条中的前 3 条（第 4 条标准闸由编排者在干净树执行）：

| # | 消费条件 | 结果 |
|---|---|---|
| 1 | HEAD 应用 kit（`git apply --check` PASS） | PASS（f8b3e46f 与 50ad72b9 双 PASS；+841/−16，单文件） |
| 2 | 整文件 standalone RC=0 / 0 error；sorry 56→40 | **RC=0，0 error，40 条 sorry 警告；计数器 56→40** |
| 3 | 11 直源 + 5 kit（+链）逐件 `#print axioms` 标准三 | **16/16 必查件全 `[propext, Classical.choice, Quot.sound]`，零 sorryAx**；另 13 个 kit 新增私件亦全标准三（显式读数合计 29 件，覆盖旧基线 "21/21" 口径）；info 口径下其余 14 个未闭直源仍带 sorryAx（预期，B2/B3 件） |
| — | 漂移核（≥12 件 HEAD vs Work 逐件相同） | **14/14 逐件相同，漂移 0**（含 HEAD 上本就 sorryAx 的 `real_model_gamma8b`、`MCELL_WEDGE_UNIQUE`、`ox3q1hP25`、`real_model_008`、`OXLZLEZ`、`PACKING_CHAPTER_MAIN_CONCLUSION`、`real_model_quqy`） |
| — | 陈述冻结 | 11 目标签名（到 `:=`）逐字相等；import 区逐字相同；删除面恰 16 行裸 `  sorry` |
| — | 顺带核 | `ox3q1hP25`（:90 def，仍 `:= sorry`）+ `cc_prep_model_data` / `pkLeafRankCriticalEdge` / `pkLeafRankAzimPointwise` 4 件陈述逐字未动 |

## 2. 关键读数

1. **Apply**：`git apply --check --stat` → `1 file changed, 841 insertions(+), 16 deletions(-)`
   （logs/01_apply_check.log）；kit sha256 与归档一致。
2. **组装双路核**：`patch -p1`（RC=0，无 .rej）与严配手工拼接脚本（仅用 hunk 头行号、
   逐字节校验 18 个 hunk 上下文、零容差）产出 cmp **逐字节一致**；
   `Work.lean` = 13391 行 = 12566 + 841 − 16，sha256
   `75d7df2a2b0dc83e91d7ae1fd0befa7886c71a3f1bca4d15ae6d84b75bd6f1d7`。
3. **整文件编译**：`script -q … lean PackingAuto25.lean`（Work 态）→ **RC=0，0 error**，
   elaboration 抵 13385/13391 行；`declaration uses 'sorry'` 警告恰 **40** 条（编译器口径
   与源码 lexer 口径互相印证）。logs/03_compile_work.log。
4. **declaration 级 sorry 计数**（scripts/count_sorry_decls.py，剥注释/字符串的 lexer，
   词边界裸 `sorry` token）：HEAD 352 声明 / **56** 含裸 sorry → Work 365 声明 / **40** 含裸
   sorry。新增声明恰 13 个（p25w4_*×10、p25w6_*×3），关闭面恰为任务列名的 16 件
   （11 直源 + 5 kit），无额外翻动。logs/04_*。
5. **axioms**（`#print axioms Kepler.Text.<name>`，Whole-file 编译附带探针，RC=0）：
   - 16 必查件（11 直源 + 5 kit）：**全部 `[propext, Classical.choice, Quot.sound]`，零
     sorryAx**。注：本 Lean 4.32.2 实际打印全名 `Classical.choice`（任务书注 `choice` 为
     旧版格式），三件内容相同。
   - 13 个 kit 新增私件：全部标准三（显式读数）⇒ 16+13=29 件显式标准三，旧基线
     "21/21" 口径被覆盖。
   - info 件：`real_model_gckb/sum_azim/ox3q1h_merge/quqy/quqy_sym/gamma10/gamma11/
     gamma8/gamma8b/cell23/gr/pema/pemb/txq` 14 件仍带 sorryAx —— 预期（B0 只关 16，
     这些是 B2/B3 件；README 30→19 口径一致）。
   - logs/05/06/07_*。
6. **漂移核**：14 件（>12 要求）HEAD 副本 vs Work 各自整文件编译 `#print axioms`，逐件
   相同，排序 diff 为空 —— **漂移 0**。logs/06 vs logs/05(:31-44)。
7. **陈述冻结**：11 签名去掉行号头后 diff 为空（逐字相等）；import 区 9 行 diff 为空；
   `diff HEAD Work` 全文件删除行恰 16 行且全部为裸 `  sorry`（无其他删除面）；全部改动
   落在 8814 行之后（首个 diff 块 8817），import/文件头零触碰。logs/07_*。
8. **顺带核**：4 件非/半 farm 直源 + `ox3q1hP25` 陈述逐字相同；`ox3q1hP25` 仍为
   `def ox3q1hP25 : Prop := sorry`（:90，两侧同行号）。logs/08_*。

## 3. 偏差与注意

1. **工作树不干净（非本车道）**：首查 `git status --porcelain` 含 ` M LocalAuto1.lean`
   （编排者 T0 在途）。处置：立即向编排者报告 + 全程冻结 HEAD 快照为基线 + 主仓零写入。
   收尾时 T0 已落库（a522078c），PA25 blob 不变，读数不受影响。
2. **任务书 "21 件" vs 列名 16 件**：任务 step 5 列名恰 16 个名字（11+5），"21 件" 为
   旧基线探针数（E6: `pa25_replay_probe5.log` 21 项）。本波对 16 必查 + 13 私件 + 14 info
   共 43 件全部给出显式读数，两种口径均满足（必查 16/16 标准三）。
3. **patch 调用坑（已排除，无影响）**：macOS patch 将单位置参数解释为"被 patch 的文件"。
   首次调用（stdin 空、RC=0、零改动）已识别并用 `< kit.diff` 重跑；期间 repo 内 kit 文件
   从未被写（首尾 sha256 一致）。
4. 编排者最终落库闸（干净树 `LANE_FILES=Kepler/Text/PackingAuto25.lean`）仍需照跑；
   本报告为其提供 GO 判决与证据。

## 4. 工件

- `logs/`：01 apply、02 patch、03 整文件编译（RC/全 log）、04 sorry 计数（双文件+名单）、
  05 Work axioms（44 件）、06 HEAD axioms（14 件）、07 私件 axioms + 全文件 diff + 签名/
  import 冻结、08 非 farm 冻结。
- `artifacts/`：Head 快照 lean、Work 态 lean、两个验证脚本（count_sorry_decls.py、
  manual_splice.py、extract_sig.py）。
- 本车道未 rebase kit，无新 diff。
