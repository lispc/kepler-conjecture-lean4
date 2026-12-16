# DELIVERY — t11-engine-leaf-w1

车道：`t11-engine-leaf-w1`（T11 ENGINE-LEAF 19 条闭合；用户 2026-11-30 批「发」）。
环境：Lean **4.32.2**（`leanprover--lean4---v4.32.2`，`Lean (version 4.32.2, arm64-apple-darwin24.6.0, commit f3b06c705e6c85f5314019d5d3baab0fec5b580c, Release)`）；
4.32 legacy 验收锥（根面 589 `b2b6ebff…`）。岛：`/tmp/t11-engine-leaf-w1/`，整树 `cp -R` 复制池
（9.0 GB，0 symlink），LEAN_PATH = 主仓 `.lake-432/packages/*`（只读）+ 车道池。
patch 基线：主仓 HEAD **`d1d09f74`**（生成时）；交付核对 HEAD `d1d09f74`。**未落库、未 push。**

## 0. 结果总表（实测）

| 项 | 结果 |
|---|---|
| 闭合条数 | **19/19**（逐条 `#print axioms` = `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`） |
| Nli.lean 岛编译（改后） | rc=0，error = 0，`declaration uses \`sorry\`` 警告 **461 → 442**（差 19） |
| 基线 Nli.lean（HEAD 面） | 警告 461，peak RSS 9.11 GB，183.01 s |
| 改后 Nli.lean | peak RSS 9.76 GB，234.97 s |
| Assembly / Final 回灌编译 | rc 0 / 0 |
| 根面 589（探针口径） | before sha `b2b6ebffac397e9a…` / after `b2b6ebffac397e9a…` / 预期 `b2b6ebff…` → **逐字节相同（589 行）**；Final 编译期 stdout `1d66de5208a0111e…` 仅命名空间相对打印差异（`Graphs.…` vs `Kepler.Graphs.…`），规范化后与探针多重集相等 |
| patch | `patch.diff` sha256 `9b8dae9ef6fe74c87fed8f7c5f694014d7243c18c7f0a5189c35fff6cb1bd5e8`；主仓 `apply --check` PASS |
| atlas | `472 = 442 + 30；496 = 426 + 70；--check rc=0` |
| 证书树编译（车道池） | **602/602** 模块 rc=0；纯编译累计 176 min（2026-11-30T06:20:29Z → 2026-11-30T10:14:50Z，含两次恢复） |
| 4.36 | N/A（Wt0W f263 墙 / Tsk Close 在飞，任务书不要求） |
| UNRESOLVED | 见 §6 |

## 1. 逐条 `#print axioms`（`logs/axioms_probe.out` 原文；全表见 `Evidence.tsv`）

| 债 | axioms |
|---|---|
| `2125338128` | `propext, Classical.choice, Quot.sound` |
| `8495326405` | `propext, Classical.choice, Quot.sound` |
| `2171548893` | `propext, Classical.choice, Quot.sound` |
| `4680581274_delta_top_issue` | `propext, Classical.choice, Quot.sound` |
| `4680581274_delta_issue_cayleytr0` | `propext, Classical.choice, Quot.sound` |
| `5550839403_delta` | `propext, Classical.choice, Quot.sound` |
| `9368433105` | `propext, Classical.choice, Quot.sound` |
| `5557288534_delta` | `propext, Classical.choice, Quot.sound` |
| `1348932091_delta` | `propext, Classical.choice, Quot.sound` |
| `2073661826` | `propext, Classical.choice, Quot.sound` |
| `6184614449` | `propext, Classical.choice, Quot.sound` |
| `8631418063` | `propext, Classical.choice, Quot.sound` |
| `8346775862` | `propext, Classical.choice, Quot.sound` |
| `3078028960` | `propext, Classical.choice, Quot.sound` |
| `2485876245b` | `propext, Classical.choice, Quot.sound` |
| `2485876245a` | `propext, Classical.choice, Quot.sound` |
| `4559601669b` | `propext, Classical.choice, Quot.sound` |
| `4559601669` | `propext, Classical.choice, Quot.sound` |
| `1117202051` | `propext, Classical.choice, Quot.sound` |

前台 `nliMainNonlinearTerminalV11`（父债，不在本车道范围）：`[propext, sorryAx, Classical.choice, Quot.sound]`。

## 2. 做法（先例 `terminalv11-close-w1`：内联 legacy 粘合件，陈述冻结）

- **资产**：`lean/legacy/Kepler/T11Glue.lean` 19 个 `glue_*`（T11Glue.lean:53–760）+ 在树证书
  `Kepler.Interval.Cases.C*`（内联 kernel `decide` 叶；零 `sorry`/`native_decide`/`axiom`，去注释扫描）。
  生成器 `scripts/gen_nli.py`（机械变换，零手写数学）：
  - 15 个简单件：legacy `private theorem eval_<X>` 恒等式内联为证明体内 `have heval`；
  - 4 个析取件（cayleytr0 / 8346775862 / 3078028960 / 2485876245b）：legacy 22 个 private helper
    保留为 `private (def|theorem) nliT11_glue_<legacy 名>`；
  - `Kepler.Interval.*` 短名全限定；**19 条 `theorem nliT11_<id> : mainEstimate_<id> :=` 行头逐字节冻结**
    （仅 `sorry` → `by`）；+19 行证书顶模块 import。
- **静态资产对账**（零 Lean，`logs/static_asset_check.log` / `logs/box_check.log`）：19/19 glue 盒端点 =
  证书 Box、`_pos` 形状一致、9 个析取 goal 表达式与证书 `Goals` 逐字相同；19/19 冻结陈述盒（平方）⊆ 证书盒。

## 3. 关键发现

1. **546/602 个证书模块在 4.32 主池缺 olean**（528 片 + 8 分片顶 + 4 单模块，约 37.9k kernel `decide` 叶；
   另 56 个在池但为 11-20 旧件）。任务书「接线即用」的前提不成立：本车道在车道池按 HEAD 源**全量重编
   602 模块**（r1rest2 10-23 先例 ≈11 s/片；本机当日被 4.36 车道占满，实测 ≈30 s/模块）。
   **回灌需要这些 olean**：`oleans_backfill.tar.gz`（路径相对 `build/lib/lean/`，清单 `work/backfill_files.txt`）。
   重建件与主池 11-20 旧件不逐字节相同（恒 −232 字节，头部表偏移不同；Lean githash 相同；内容以
   `#print axioms _pos` = 标准三独立复核）。
2. **atlas 刹车与 helper 命名**：`scripts/nli_debt_atlas.py` 的「块族一致性」要求 `分量 3/6` 块内每个声明名
   带族前缀；legacy helper 名（`g_cay0_1` 等）会触发刹车 → 统一加 `nliT11_glue_` 前缀（同文件先例
   `private theorem nliRest6096597438b_hybrid_sin`）。陈述/语义零影响。
3. **账本联动面比任务书宽**：atlas 脚本硬编码 closed=51/open 子债=445，须一并改为 70/426，否则
   `--check` 在落库后必 FAIL。本 patch 含 4 个文件：`Nli.lean`、`scripts/nli_debt_atlas.py`、
   `docs/nli-debt-atlas.tsv`（重生成，472 行）、`docs/priority-queue.md`（文件头 + §0 两行的数字，
   落库 commit 处写「待编排者回填」）。**pq 的 §1 在飞 / §8 日志未动**（需落库 commit，编排者职责）。
4. **INCIDENT-1**（`logs/INCIDENTS.md`）：排查闸工具时只读运行 `scripts/sorry_census.py --check`，
   该脚本在 `--check` 模式下仍写 tracked 文件 `docs/sorry-census.tsv`；发现后立即 `git checkout --` 还原，
   主仓 porcelain 回到 0。附带发现：该闸在未改动的 HEAD 上本来就 CHECK FAIL（pin 停在 11-27）。

## 4. 与「diff 只触碰 19 条证明体」的偏离（均非陈述/定义改动）

1. +19 行 import（证书顶模块；两证书在活锥内零 importer，不 import 则 `_pos` 不在环境）。
2. +22 个 private helper（仅 4 个析取件；legacy 同款，名字加族前缀）。
3. 账本三件（§3.3）。

## 5. 机器成本

| 项 | 实测 |
|---|---|
| 证书树 | 602 模块，累计 176 min 纯编译；单进程 peak RSS ≈5.3 GB（mmap 只读 olean 为主，phys footprint ≈0.9 GB） |
| Nli.lean | peak RSS 9.76 GB，234.97 s |

最慢 5 个模块：

| 模块 | 耗时 |
|---|---|
| `C2125338128M/CertD` | 185 s |
| `C4680581274deltacayleytr0/Shard48` | 90 s |
| `C4680581274deltacayleytr0/Shard56` | 90 s |
| `C4680581274deltacayleytr0/Shard40` | 84 s |
| `C4680581274deltacayleytr0/Shard45` | 81 s |

## 6. UNRESOLVED / 交接

- **4.36 成本提示**：`Nli.lean` 现在额外 import 19 棵证书树（602 文件、≈41.5k kernel `decide`）。
  4.36 NLI 车道重编 `Nli.lean` 前需先在 4.36 下编这 602 个模块（kernel decide，precompile 不适用）。
- **`scripts/sorry_census.py`**：pin 失准（既有）；且 `--check` 会写 tracked TSV（建议登记雷区：运行须显式
  `--out /tmp/...`）。本 patch 使其 token 数再 −19，不改变其「已 FAIL」状态。
- **入口层/活文档**未改（按 §6.1 由编排者在落库时联动）：`README*.md` 状态节、`AGENTS.md §1`（491 链）、
  `docs/nli-campaign.md §1.9`「20 支已粘未进锥」与闭合算术、`docs/handoff-2026-11-06.md §0`。
- 恢复事件：RECOVERY-1（后台任务约 60 min 被平台时限终止，按 done 标记幂等续跑；见 `logs/INCIDENTS.md`）。
