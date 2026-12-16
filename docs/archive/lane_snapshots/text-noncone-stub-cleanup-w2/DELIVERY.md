# DELIVERY — `text-noncone-stub-cleanup-w2`

车道：Text 非锥死 stub 清理第二波（用户 2026-11-30「能删就清理一下」的续作）
补丁基线：相对 HEAD `6d7706b2`。会话期间 HEAD 被其他车道推进（docs 提交 + `5786e0bb` NLI6 lean 提交），但 21 个目标文件在 `6d7706b2..HEAD` 之间**零改动**（`git diff --stat 6d7706b2..HEAD -- <21 files>` 为空），`git apply --check` 在当前 HEAD `18b3d58e` PASS。
日期：2026-11-30　主仓 tracked 文件零改动（开工 / 收工 `git status --porcelain` 均为 0 行）

---

## 0. 结论

| 项 | 结果 |
|---|---|
| 重算清单 | 301 条 `NOT-ACTIONED` DELETE 中，45 条名字出现在 `docs/statement-fix-proposals.md`（整文件字符串匹配）⇒ **256 条**，与派单预计一致 |
| 引用复核（HEAD `6d7706b2`） | 全仓单遍 comment-aware 扫描：256 条**零 `lean/` 代码引用**（每条仅自身 header 1 处；583 处注释命中、5 处 `docs/assets` 代码命中均不阻塞）；簇闭包为空，无需撤回 |
| 删除 N | **256 条声明（256 个 sorry token）+ 3 个被删空的区段标题；21 文件；−2704 行 / +0 行** |
| 4.36 闸 | 21 模块 + `Kepler.TextCapstone` 全部 rc=0 / 0 error；**capstone 面逐字节等于 `b27852cb…`（标准三）**；`TextCapstone.olean` 与主池原件差 51/7,447,960 字节——**已用零删除对照证明与 256 条删除无关**（主池 `PackingAuto2.olean` 陈旧，§5.3）。按派单这是硬信号，**如实上报，不擅自判 PASS** |
| 4.32 闸 | 21 模块 + `Kepler.Assembly` + `Kepler.Final` 全部 rc=0 / 0 error；**Assembly / Final olean 与 `.lake-432` 原件逐字节相同**；根面 **589 行、sha `b2b6ebff…`** 前后一致（探针加载的确实是重编后的树） |
| 官方普查 | repo-token 43,787 → 43,531（**−256**）；cone-token 864 → 608（**−256**，其中 Text 371 → 115）；cone-decl 862 → 606；LP-debt 42,889 → 42,889（0） |
| UNRESOLVED | 唯一不闭项：4.36 `TextCapstone.olean` 字节差（根因已定位为既有池陈旧，非本补丁；§5.3/§9.1） |

---

## 1. 清单重算（与派单口径逐条对表）

来源：`~/c17_backup/lane_snapshots/text-noncone-stub-cleanup-w1/TRIAGE.tsv`（443 行全量分诊）。

| 过滤 | 数量 |
|---|---|
| `action=NOT-ACTIONED` ∧ `class ∈ {DELETE, DELETE-CLUSTER}` | 301 |
| 其中 `decl` 按**整文件字符串匹配**出现在 `docs/statement-fix-proposals.md` | 45 |
| **删除面** | **256**（21 文件，全部 `theorem`，全部 `class=DELETE`；本波无 `DELETE-CLUSTER`） |

45 条 SF 排除项：`data/sf_excluded45.tsv`。其中 2 条是**子串误命中**（按派单规定的整文件字符串匹配仍排除）：

- `WKEIDFT_EQU`（LocalAuto24:237）只作为 `WKEIDFT_EQU_V2` 的子串出现；
- `HDPLYGY_CASE_3`（LocalAuto36:1551）只作为 `HDPLYGY_CASE_30` / `HDPLYGY_CASE_30_p24` 的子串出现。

若改用词边界匹配，这两条本可删除（301−43=258）；本波按派单规则从严排除，留作后续批次。

其余明确排除均遵守：66 条 `KEEP`、`PERMUTES_TRIVIAL`（w1 已按 SF-26 保留）、LP 骨架（一行未动）、任何有代码引用的项（复核后为 0）。

---

## 2. 引用复核（HEAD `6d7706b2`）

- 工具：w1 的 `scripts/ref_sweep.py` + `refs_classify.py` + `cluster_fixpoint.py`（comment-aware，排除 `.lake*` / `reference` / `pipeline/interval/out`，含 gitignore 的生成物）。
- 结果：3,330 行原始命中 = `lean_code 261` + `lean_comment 583` + `other 2486`。
- `lean_code 261` = 256 条自身 header + 5 条 `docs/assets/biefjhu/*.lean`（`BIJ_EDGES_DART_FACE`，文档资产，不参与编译，非阻塞）。
- 声明级不动点：**DELETE 256 / KEEP 0 / DELETE-CLUSTER 0**——没有「被其他 DELETE 项引用」或「被 KEEP/live 项引用」的情况，故**无簇闭包、无撤回**。
- 补充逐条 rg 循环（256 次 `rg -n "\b<name>\b" lean/ -g '*.lean'`）：`data/rg_pername.tsv`，79 条只有自身 header 命中，其余命中全在注释/docstring（comment-aware 分类已计入 `refcls.tsv`）。
- 唯一 `private theorem`：`p3a_gap_tri`。FQN 在官方普查里记为 `Kepler.Text.p3a_gap_tri`；其消失由删除工具 I2 不变量 + 模块重编保证（环境名带 `_private` 前缀，absence probe 只覆盖 255 个公开名）。

---

## 3. 删除面审计（逐行）

`git diff --stat`：21 文件，**+0 / −2704**。删除行构成（`scripts/audit_deleted.py`，每文件明细在 `data/audit_deleted.txt`）：

| 类别 | 行数 | 说明 |
|---|---|---|
| 声明代码行（头+体） | 1,943 | 256 条声明本身 |
| docstring | 440 | 被删声明自己的 `/-- … -/`（含 `p3a_gap_tri` 的 7 行列 0 续行；audit 将其标为 `UNKNOWN`，实为同一 docstring，见 `PackingAuto2:5371–5379`） |
| 空行 | 261 | 删除块内空行 + 交接处空行归并 |
| 附着行注释 | 36 | 全部是缩进的 `-- DISCHARGES:` / `-- BLOCKED:` 尾注，位于被删声明块内（逐条验证落在 block_start..block_end） |
| 附着 `-- NEEDS` 注 | 14+1 | 块内 14 行 + `PackingAuto18:66` 的列 0 `-- NEEDS` 1 行（audit 把它误当 `---` 文件头跳过，故 tally 少 1） |
| 区段标题 | 9 | 3 个 `/-!` 标题块（1+7+1 行），其区段原有代码 100% 被本波删除，故随簇删除 |

3 个被删空的区段（删除工具 `--drop-header`，工具会复核「区段内无保留代码」否则 ABORT）：

| 文件:行（HEAD） | 区段标题 | 原区段代码行 | 对应被删声明 |
|---|---|---|---|
| `Kepler/Text/LocalAuto11.lean:1202` | `/-! ### The quad registry statements -/` | 29 | `quad_3862621143_revised_p11`、`quad_3862621143_revised_wlog_p11` |
| `Kepler/Text/LocalAuto13.lean:1547` | `/-! ## Section 6: the scs-block conclusions …` | 236 | 28 条 `*_p13` / `*_SYM_0_p13` |
| `Kepler/Text/LocalAuto4.lean:686` | `/-! ## Remaining ball_annulus geometry …` | 24 | `AFF_GE_INTER_AFF_GT_EQ_EMPTY` 等 5 条 |

无其它非声明删除。文件首行、EOF 字节（含 `PackingAuto18` 末尾无换行）保持不变。

`TRIAGE2.tsv` = 256 条声明行 + 3 条区段标题行（`kind=section-heading-of-emptied-section`），逐条 file:line / FQN / 引用数 / class / action / 432 对应源。

---

## 4. 补丁 `patch.diff`

- 21 文件，**+0 / −2704**；头部双侧 `a/lean/… b/lean/…`，无 rename / similarity 标记；sha256 `64756d1cd650736a2ec476e98620d6cb4b43416eab258293b80a019a8bac8909`。
- `git apply --check` 在当前 HEAD `18b3d58e` PASS；21 个目标文件在 `6d7706b2..HEAD` 之间零改动（其他车道期间落地的 docs / NLI6 提交不碰这 21 个文件）。
- 把补丁应用到 `git archive 6d7706b2` 的 lean/ 树，与工具直接产出的 `out256/lean` **逐文件完全相同**（`diff -rq` 无输出；且 `diff -rq head256/lean out256/lean` 恰为 21 个 spec 文件，其余 11,313 个文件字节不变）。
- **stale-base 内容级复核**：`git diff bf4bdb7f..HEAD -- lean/` 为空；w1 的 73 条删除在 HEAD 全部仍缺失（w1 spec 里唯一仍在库的是按 SF-26 保留的 `PERMUTES_TRIVIAL`，符合 `bf4bdb7f` 落库说明）。
- 工具（`scripts/apply_deletions.py`，继承 w1）本波做 3 处修正，均有回归证据：
  1. **docstring 块判定**：原实现从 header 上一行向上走并要求该行以 `-/` 结尾；`p3a_gap_tri` 的 docstring 含列 0 续行会误 ABORT。改为按块注释区间精确判定（`block_intervals`）。
  2. **`--drop-header` 区段判定**：原实现要求「本文件最后一个删除点之后直到文件尾都是空/scope/标题」，只能处理文件尾区段；改为「该标题到下一个 `/-!`/scope/EOF 之间无保留代码」。
  3. **EOF 字节保持**：原实现统一裁剪尾部空行再补一个 `\n`，会把 `PackingAuto18` 的 EOF `…\n`（无尾空行）形态改用另一分支处理；改为仅在「最后一条代码行本身被删」时才裁剪尾部空行，否则原样保留。
- **回归测试**：用修正后的工具重跑 w1 的 74 条 `spec_full.tsv`（基线 `de4a0d24` + `--drop-header LocalAuto8:622`），7 个文件与 w1 快照 `patch.diff` 应用后的结果**逐字节相同**（`SAME`×7）。
- 官方解析器复核（`scripts/official_delta.py`）：HEAD 与 4.32 两个基座均 **PASS：removed declarations=256 / sorry tokens=256，retained tokens unchanged**。

---

## 5. 4.36 闸（Lean 4.36.0 / Mathlib `fc4f59e577fe`）

池：`cp -Rc` APFS 克隆主仓 `.lake/build/lib/lean`（3,307 olean，符号链接 0；主仓池只读）。
全程 `guard_wait`、`nice -n 19`、≤1 lean、不 `exec`、不设超时。

### 5.1 模块与根模块

| 目标 | rc / error | 耗时 | 峰值 RSS |
|---|---|---|---|
| 21 个受影响模块（拓扑序） | 全部 **0 / 0** | 5.8–311.3 s（LocalAuto11 303–311 s、LocalAuto22 94.5 s、PackingAuto18 48.9 s、LocalAuto28 47.0 s，其余 ≤ 41 s） | 5.6–8.9 GB |
| `Kepler.TextCapstone` | **0 / 0** | 22.9 s（另一次 10.5 s） | 6.6 GB |

完整逐模块数据：`data/build_stats.tsv`、`logs/b436_*.out/.time`。

### 5.2 探针

- 基线（主池）：`'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]`
  sha256 **`b27852cbadbbdebfb32cd3594ec0c461f8a8fd0376e7883ccc247b782e369c42`**，1 行。
- 车道池 after：**逐字节相同、同一 sha**（`logs/cap436_before.out` vs `logs/cap436_after.out`，`cmp` 0 差）。
- 名字消失探针（车道池，导入 21 个模块）：`ABSENCE-CHECK deleted=255 still_present=0 kept=5 unexpectedly_absent=0`。

### 5.3 根 olean 字节比对（硬信号）——如实上报

`pool436/Kepler/TextCapstone.olean` 与主池原件：**大小相同 7,447,960 B，51 字节不同**（6 个 32 字节步长的 hash 槽 + 1 个 3 字节槽，位于 offset 5,372,880 起的 184 字节窗口）。按派单要求，这一不等**必须停手上报**。已做的因果隔离（全部为 4.36 直编 + 混合池，`logs/hybrid.log`、`logs/subset.log`、`logs/noop.log`）：

| 测试 | 覆盖的 olean | capstone sha | 结论 |
|---|---|---|---|
| C0 | 无（纯主池重编 capstone） | `dd5ab547…` | **SAME**（capstone 重编可复现主池原件） |
| W1 | w1 的 7 个 olean | `dd5ab547…` | **SAME**（复现 w1 的逐字节同结论） |
| all | 本波 21 个 | `9601a580…` | DIFFERS |
| half1 / half2 | 前 10 / 后 11 | `9601a580…` / `dd5ab547…` | 差异全部在前 10 |
| h1a / h1b | 前 5 / 后 5 | `9601a580…` / `dd5ab547…` | 差异全部在 {PackingAuto2, PackingAuto18, PackingAuto5, PackingAuto7, LocalAuto4} |
| t_p2 / t_rest4 | 仅 PackingAuto2 / 其余 4 个 | `9601a580…` / `dd5ab547…` | **仅 PackingAuto2 即可复现** |
| sub_A / sub_B | PackingAuto2 的 6 条 / 另 6 条删除 | `9601a580…` / `9601a580…` | 与「删哪些」无关 |
| priv255 | PackingAuto2 去掉 private `p3a_gap_tri` | `9601a580…` | 与 private 无关 |
| **noop_p2** | **PackingAuto2 零删除重编** | **`9601a580…`** | **与删除完全无关** |

**结论（arbiter）**：六个互不相同的 PackingAuto2 变体（子集 A、子集 B、255、256、零删除、全 13 条）产生**完全相同**的 capstone 字节 `9601a580…`；唯一能同时解释它们的因素是「PackingAuto2 被重编」本身，而不是任何一条删除。

根因：主池 `.lake/.../PackingAuto2.olean` 的 mtime 是 **11-26 18:59**，而它的直接 import `Kepler.Text.Fan.olean` 在 **11-27 17:48** 被重编（Fan 的 4.36 兼容修复，a5f45bbc 迁移批次）；主池 PackingAuto2 从未随后重编（陈旧）。用当前依赖树零删除重编 PackingAuto2，其 olean 与主池原件差 5,887,068 字节（7,398,712 vs 7,401,136 B）——证明旧 olean 是旧 Fan 下 elaborate 的证明项。TextCapstone 主池原件（11-28）是照着这个陈旧 PackingAuto2 编的；任何 lane 只要重编 PackingAuto2（本波必然），capstone 的导入指纹槽就变成 `9601a580…`。**这是既有池陈旧 + 导入指纹的序列化效应，不是 256 条删除的语义/信任变化**：capstone 面（实际验收语言）逐字节相同，4.32 根 olean 逐字节相同（§6）。

留给编排者/用户的裁决点：
- 方案 A（按字面硬信号）：接受本报告，本补丁不落库，等主池 PackingAuto2/Fan 重建后再复测（复测时 capstone 原件会变成 `9601a580…`，本补丁应恢复逐字节同）。
- 方案 B（按语义）：capstone 面与 4.32 根 olean 全部 PASS，且零删除对照已排除删除责任，按 §1 验收语言（`#print axioms`）落库。

---

## 6. 4.32 闸（Lean 4.32.2 / Mathlib `905b95818eb3`，`.lake-432`）

池：`cp -Rc` APFS 克隆 `.lake-432/build/lib/lean`（9,569 olean；原始树里有 4 个 `shadow/` 符号链接，已从**车道池副本**中删除，池内符号链接 0；主仓只读）。

### 6.1 基座

- 按派单：全部 21 个模块使用 **`a5f45bbc^`** 源码（`variant432/` 即实际编译的 21 个文件）。
- 18/21 模块的 `.lake-432` olean mtime 之前最后 commit 的内容 = `a5f45bbc^` 内容，与 w1 口径一致。
- 3/21（`LocalAuto13`、`LocalAuto4`、`PackingAuto2`）：`.lake-432` olean 建自更早 commit（mtime 推断），但 `a5f45bbc^` 已含 11-27 的 4.32 已验证兼容修复（`50b37b04` 明示 4.32 orchestrator RC=0/0）与 `PackingAuto2` 的 11-26 修改；3 个文件在 4.32 下均直编 rc=0（`logs/val432_*`）。
- 额外验证（`logs/val_summary.txt`）：对 3 个分歧文件做 A=更早 commit / B=`a5f45bbc^` 的零改动重编，6 次全部 rc=0，但**没有一次**重编模块 olean 与 `.lake-432` 原件逐字节相同（LocalAuto13：原件 2,018,616 B / A 2,018,472 B / B 1,875,208 B）。结论：`.lake-432` 模块 olean 建自工作树/中间态或 lake-vs-裸-lean 差异，**模块级 olean 字节不是可用信号**；硬信号只认根 olean。

### 6.2 模块与根

| 目标 | rc / error | 耗时 | 峰值 RSS |
|---|---|---|---|
| 21 个受影响模块（拓扑序；Part01→平坦 `LocalConcl`、Part03→平坦 `PackingAuto22`） | 全部 **0 / 0** | 6.7–280.5 s（LocalAuto24 280.5 s、PackingAuto22 134.6 s、LocalAuto22 108.4 s、LocalConcl 66.3 s，其余 ≤ 56 s） | 5.4–9.6 GB |
| `Kepler.Assembly` | **0 / 0** | 8.0 s | 8.7 GB |
| `Kepler.Final` | **0 / 0** | 6.5 s | 8.6 GB |

完整逐模块数据：`data/build_stats.tsv`、`logs/b432_*.out/.time`。

### 6.3 根面与根 olean

- 根面前（主 `.lake-432` 池）：**589 行**，sha256 **`b2b6ebffac397e9a5bd02b839f678c4df86da9f991e1d41dc461910d45178069`**（= 派单钉的值）。
- 根面后（车道池，Assembly/Final **重编后**再跑）：**589 行、同一 sha、`cmp` 逐字节相同**（`logs/root432_before.out` vs `logs/root432_after2.out`）。
- **`Kepler/Assembly.olean`（196,584 B）与 `Kepler/Final.olean`（129,912 B）都与 `.lake-432` 原件逐字节相同**（sha `5025e8dd…` / `12c60f2f…`）。
- 名字消失探针（车道池，导入 19 个平坦模块 + `LocalConcl` + `PackingAuto22`）：`ABSENCE-CHECK deleted=255 still_present=0 kept=5 unexpectedly_absent=0`。

> 说明：首轮 chain432 的 Assembly/Final 步骤曾因 `src432` 只放了 21 个 Text 文件而 rc=2（"NO SOURCE"）；随后补入 HEAD 的 `Assembly.lean` / `Final.lean`（与 w1 的 4.32 闸使用的源码 sha 相同：Assembly `7190d476…`、Final `ccca3add…`）重编，上表为**真实重编**结果；首轮的 "BYTE-IDENTICAL" 行是对克隆原件的自比较，已作废，不作证据。

---

## 7. 官方普查增量（`scripts/sorry_census.py`，源码树副本）

| 指标 | before（`head256`，HEAD `6d7706b2`） | after（`out256`） | Δ |
|---|---|---|---|
| repo-token | 43,787 | 43,531 | **−256** |
| cone-token（Final import 闭包） | 864 | 608 | **−256** |
| 其中 Text | 371 | 115 | −256 |
| cone-decl | 862 | 606 | −256 |
| LP-debt | 42,889 | 42,889 | 0 |
| `proof:sorry` / `decl:=sorry`（repo） | 43,293 / 494 | 43,037 / 494 | −256 / 0 |

非 LP Text：371 → **115** token。剩余 +110（repo-token vs pin 43,421）是既有的他人漂移，本补丁不碰 pin、不碰 `docs/sorry-census.tsv`。

---

## 8. 没有做的事（如实）

- 没有重编 importer（21 个模块被大量模块传递 import）：打补丁后的 `lean/` 树内 256 个名字代码引用为 0；4.32 根 olean 重编后逐字节相同；4.36 capstone 面逐字节相同，且 4.36 capstone olean 差异已由零删除对照排除删除责任。
- 没有跑编排者亲跑的 `#print axioms`（AGENTS §4③）：本报告是车道自测，编排者仍需亲跑。
- 没有改任何文档账本 / pin / SF 文档；`docs/statement-fix-proposals.md` 只读用于排除匹配。

---

## 9. UNRESOLVED / 风险

1. **4.36 `TextCapstone.olean` 51 字节差（唯一未闭项）**：已定位为**主池 PackingAuto2 olean 陈旧**（11-26，早于其 import Fan 的 11-27 重编）导致的导入指纹差异；零删除重编 PackingAuto2 复现同一 capstone 字节（`9601a580…`），六个删除变体字节全同 ⇒ 与 256 条删除无关。capstone 面（§1 验收语言）逐字节相同；4.32 根 olean 逐字节相同。是否按硬信号阻止落库，请编排者/用户裁决（§5.3 方案 A/B）。
2. **`p3a_gap_tri` 是 private**：absence probe 只检查 255 个公开 FQN；其删除由工具 I2 + `PackingAuto2` 重编 rc=0 保证。
3. **4.32 侧 `LocalAuto11` 区段标题**：HEAD 侧该区段被删空（标题随删），但 `a5f45bbc^` 旧源里该区段还有其它（HEAD 已不存在的）内容，故 4.32 侧不删标题。两侧各自正确。
4. **45 条 SF 排除中有 2 条只因子串命中**（§1）：若用户同意按词边界口径，可另开小批删除（`WKEIDFT_EQU`、`HDPLYGY_CASE_3`）。

---

## 10. 本车道自己的失误（留痕）

- 第一次后台启动用 `nohup ... &`，父 shell 退出后 PPID=1 触发 orphan 保险自杀；改用工具的 `run_in_background`。
- 第二次启动时 `build436.sh` 仍 source `$LANE/env436.sh`，而 env 文件被放在 `$LANE/scripts/`，全部步骤 `LEAN: unbound variable` 空转一轮（rc=1，无 olean 产出）；把 env 文件放回 `$LANE/` 后重跑。空转那轮的 `chain436.log` 已删除，未混入证据。
- 首轮 4.36 chain 的 `TextCapstone.olean BYTE-IDENTICAL` 判定在未重编时对池里的旧 olean 做比较（trivially identical）；已改为先重编再比较。
- 4.32 chain 首轮 `Assembly` / `Final` 因 `src432` 缺源文件而 rc=2，脚本仍打印了「BYTE-IDENTICAL」（对克隆原件自比较）；已补源重编并重跑，作废首轮结论。
- 混合池 bisect 脚本初版 `cd "$LANE/head256"` 少了一层 `lean/`，5 个 hybrid 全部 rc=1；修正后重跑（`logs/hybrid.log` 只有修正后的结果）。
- 2 次 `sed` 修改脚本使用 `|` 作分隔符又含 `||`，未生效；改用 Python 替换。

---

## 11. 证据索引

| 文件 | 内容 |
|---|---|
| `TRIAGE2.tsv` | 256 条删声明 + 3 条区段标题：file / line / FQN / refs / class / action / reason / 432 对应源 |
| `patch.diff` | 相对 `6d7706b2`（lean/ 亦为 `3181aeb4`），21 文件 −2704/+0，sha256 `64756d1c…` |
| `Evidence.tsv` | 每个编译 / 探针目标的 expected / observed / status |
| `SHA256SUMS` | 快照内全部文件的 sha256（0 符号链接） |
| `logs/00_opening_gitstatus.txt`、`logs/99_closing_gitstatus.txt` | 开工 / 收工 `git status --porcelain` |
| `logs/chain436.log`、`logs/chain432.log` | 两条闸的串行日志（含每次 guard 判定与字节比对结论） |
| `logs/cap436_before.out`、`cap436_after.out`、`root432_before.out`、`root432_after2.out` | 根面 / capstone 探针输出 |
| `logs/absent436.out`、`absent432.out` | 名字消失探针 |
| `logs/asmfinal.log` | 4.32 Assembly/Final 补源重编与字节比对（真实证据） |
| `logs/hybrid.log`、`logs/subset.log`、`logs/noop.log`、`logs/private_test.log` | §5.3 的 4.36 capstone 差异因果隔离（C0/W1/二分/零删除对照） |
| `logs/val_summary.txt`、`logs/val432_*` | §6.1 的 3 文件 × 2 变体零改动重编验证 |
| `logs/census_before.txt`、`census_after.txt` | 官方普查 before / after |
| `data/build_stats.tsv` | 43 个编译目标的 rc / error / 耗时 / 峰值 RSS |
| `data/spec256.tsv`、`data/spec432.tsv` | 删除规格（HEAD / 4.32） |
| `data/head_report.tsv`、`data/v432b_report.tsv` | 每条声明的块范围（HEAD / 4.32 a5f45bbc^） |
| `data/head_official_delta.tsv`、`data/v432b_official_delta.tsv` | 官方解析器复核（各 PASS 256/256） |
| `data/refs_raw.tsv`、`data/refcls.tsv`、`data/fx_edges.tsv`、`data/heads256.tsv`、`data/rg_pername.tsv` | 引用扫描与声明头定位 |
| `data/audit_deleted.txt` | 逐文件删除行构成 |
| `data/sf_excluded45.tsv` | 45 条 SF 点名排除项 |
| `scripts/` | 车道全部工具（含本波修正、回归、bisect / 对照脚本） |
| `probes/` | cap436 / root432 / absent436 / absent432 |
| `variant432/` | 4.32 闸实际编译的 21 个源文件（`a5f45bbc^` + 规格；`README.txt` 说明） |
