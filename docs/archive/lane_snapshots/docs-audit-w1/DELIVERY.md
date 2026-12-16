# DELIVERY — docs-audit-w1

## 结论（一段话）

`docs/` 的问题不是“文件多”，而是**没有单一真值源**：130 个 md / 33,115 行里，约 80% 的**文件**是历史
（scouts/handoffs/projects/lane-archives 共 103 个、21k 行，占行数 64%），当前状态只占 `priority-queue.md`
的 0.4%，而 87% 的字节是 376 条手写日志；同一个指标（SORRIED / K_REACH / ORPHANS /
塔群 sorry）在 3–5 个文档里各有一份手抄值。最严重的三处是：① 被宣布为“唯一刻度”的
`docs/e2e-reachability-map.tsv` 实际停在基线 E（2,079,707 / 135），落后 md 两个基线；
② `debt-ledger-w1` 的塔群表 170 件已被 11-05 的落库推翻到 **8 件（五塔）/31 件（八塔）**；
③ M1a 的“134→89”建立在“35 件可 twin-transfer”上，而同一天的 `m1a-twin-w1` 已实测
**35 件全部不可 transfer**。因此，正确的整理顺序是：**先固定真值源 → 再做纯 `git mv`
分层 → 最后拆大文件/改入口**；反过来先拆文件，只会把三套旧账分到更多地方。

审计口径：未跑 lean / lake / auto_gate / 地图仪器；主仓零 tracked 改动；所有产物在
`~/c17_backup/lane_snapshots/docs-audit-w1/`。深度分析固定 `0e081bc6`，交付时 HEAD
`f22052e1`（新增 续355/356：LA37 2→0、LA36 11→7、PA22 22→19）。

## Top 5 最该先做的事

| # | 动作 | 为什么先做 | 谁做 | 风险 |
|---|---|---|---|---|
| 1 | **给 TSV 正名**：要么在 HEAD 重跑地图仪器并重生 TSV，要么在 `priority-queue.md` 头注删掉“TSV 是唯一刻度”，改指向“最后实测 + 日期”。在此之前所有 SORRIED 写成 `134 (last verified 2026-11-04)`，不写“当前”。 | 现在所有派工都按 TSV 读债，而 TSV 是 135 的旧表；这是“看起来有真值源、其实是假的”最大风险 | 编排者（重跑需仪器） | 重跑约 26 min–1h；不重跑则继续用旧表 |
| 2 | **Phase 1 纯归档**：106 个 `git mv`（scouts 56 / handoffs 18 / projects 21 / lane-archives 8 / 3 个散件） | 一次动作去掉 21k 行历史噪音；不改内容、可 revert、可独立验收 | 编排者直接做 | 9 个当前文档引用 scout 会断；同 commit 或下一 commit 改引用 |
| 3 | **priority-queue 搬卷**：§8 376 条 → `history/changelog-archive.md`；§1 的 108 条完成行 → `history/lanes-landed.md`；queue 只留 ≤300 行 | 87% 的体量是日志；搬走即可把“在飞 3 行”露出来 | 编排者直接做（3 个 commit，见 `PRIORITY-QUEUE-PLAN.md` §3） | 搬运时行号/日期会暴露更多漂移；正好用 git 日期修正 |
| 4 | **SF 拆分 + `auto_gate.sh` 同步**：proposals 6,121 行 → index + 卷宗；同 commit 改 `auto_gate.sh:83` 的路径/切节 | 6,121 行已不可读；但它是 SF 闸的输入，不能只搬 | **需用户批准**（改闸脚本） | 改错会静默跳过 SF 闸；必须留旧路径 stub 30 天 |
| 5 | **根级入口收敛**：STATUS/HANDOFF/DEBT 归档；PLAN 删现状节；priority-queue 移到 `state/`；README 状态段改为生成块 | 五个“总览”互相打架；读者不知道信谁 | **需用户拍板**（根目录存废） | 归档不是删除，可逆；但需要更新外部习惯/脚本 |

## 建议执行顺序（可直接派工）

### A. 编排者可以直接做（纯 `git mv` + 引用改写，无需用户裁决）

| 步 | 内容 | 验证 | 前置 |
|---|---|---|---|
| A0 | 等当前在飞车道收工，`git status` 干净；建 `docs/reorg-phase1` 分支；跑 `migrate-dryrun.sh --dry-run` | 127 moves / 0 conflicts | 现在 `LocalAuto36.lean`/`LocalAuto37.lean` 有他道改动，不能 apply |
| A1 | Phase 1：106 个归档 `git mv` | `git diff --cached --numstat -M` 全 0；`find docs/archive -name '*.md' | wc -l` = 106 | A0 |
| A1b | 改 9 个当前文档的 scout 引用 + 4 个已断旧路径（`docs/549-*` 等） | `migrate-dryrun.sh --check-links` 0 missing | A1 |
| A2 | Phase 2：20 个当前文档 `git mv`（**不含** `statement-fix-proposals.md`）+ TSV | `--check-links` 0 missing；130 md 数量不变 | A1b |
| A2b | 改脚本注释中的 11 处 docs 路径（非 gate；`fidelity_check.py` 默认输出目录） | `grep -rn 'docs/scouts' lean/scripts scripts pipeline` 只剩历史字符串 | A2 |

`migrate-dryrun.sh` 已在 `/tmp` 克隆中自测：
- Phase 1 = 106 moves，Phase 2 = 21 moves（含 TSV），合计 127；
- 冲突检测（预置同名目标）→ exit 1；
- `--apply` 无 `MIGRATE_YES=1` → 拒绝；
- 迁移后 `--check-links` 对 17 个当前文档 0 missing；
- 相对链接自动改写（`e2e-reachability-map.tsv` → `../state/instruments/...`）；
- 全程 `git mv`，130 个 md 数量不变；Phase 1 的克隆 commit 实测 `106 files changed, 0 insertions(+), 0 deletions(-)`，逐字节未变。

### B. 需要用户/编排者拍板

| 项 | 选项 | 建议 |
|---|---|---|
| 根级五件总览存废 | (a) 全归档只留 README/PLAN/DECISIONS；(b) 保留 HANDOFF 作为一页指针；(c) 维持现状 | **(a)**：HANDOFF 的“唯一入口”已失效，保留会继续误导；DECISIONS 是唯一 current 根级 |
| 拆 `statement-fix-proposals.md` | (a) index + 4 卷 + open/closed；(b) 只加 index 头，不拆正文；(c) 维持单文件 | **(a)**，但必须同 commit 改 `auto_gate.sh:83`；若本周没有改闸窗口，先做 (b) |
| 是否重跑地图仪器 | (a) 现在跑一次拿当前 SORRIED/K_REACH；(b) 等 M0b/M1a 一波收工再跑；(c) 不跑，只标 stale | **(b)**：当前每几小时就有塔闭，跑完就旧；但仪表盘必须改成“last verified + stale” |
| `archive/` 目录策略 | (a) 按来源（scouts/handoffs/projects/lane-archives）；(b) 按 `YYYY-MM` | **(a)**：现引入链按来源检索；日期在文件名/commit 里 |
| 旧路径 stub | (a) SF proposals 留 30 天 stub；(b) 所有搬动都留 stub；(c) 不留 | **(a)**：只有 SF 有 15 个入链且闸在读；其余引用已改 |
| M1a 目标重算 | (a) 以 `m1a-twin-w1` 的否定结论重写债务族清单；(b) 继续用 89 | **(a)**：89 的分母 134 已过期，35 件假设被否定；重算前不要把 89 写进路线图 |

## 风险清单

1. **`auto_gate.sh` 硬依赖**：`lean/scripts/auto_gate.sh:71,83` 直接读
   `docs/statement-fix-proposals.md` 并按 `^## N.` 切节。拆/搬该文件**必须同 commit**
   改脚本；否则 SF 闸会静默找不到条目（比报错更危险）。
2. **历史引用大量断裂**：当前 md 中有 136 处 exact-path 历史引用、1 处相对链接；归档后
   历史区不回溯修复（遵循 `docs/README.md` 既有规则）。当前文档白名单必须全改，否则
   读者从入口点进去是 404。
3. **并发车道**：审计期间 HEAD 从 `4e5d5049` 走到 `f22052e1`；`LocalAuto36/37` 仍有
   他道改动。`--apply` 要求 clean worktree，这是保护，不是障碍；等收工即可。
4. **行号漂移**：`priority-queue.md` 在审计后又插入 2 条日志，旧 269 行起 +2。
   本报告的行号以 `0e081bc6` 为准；引用时优先按“续 N”搜索。
5. **塔群数字继续动**：交付时八塔 31，五塔 8；下一次落库还会变。除 `state/towers.tsv`
   外，任何地方写死塔群数都会在一天内过期。
6. **归档可发现性**：把 103 个文件搬进 `archive/` 后，如果没有 `archive/README.md`
   索引“仍被引用的 9 个 scout + 3 个 runbook”，读者会找不到；索引是 Phase 1 的必做项。
7. **README 双版本再漂移**：`README.md` 与 `README.zh.md` 现在同 commit 但不等价；
   若不改成生成块 + 检查脚本，下次仍会分叉。

## 产物清单

| 文件 | 内容 |
|---|---|
| `inventory.tsv` | 161 个 md + 1 个 TSV；列：path / lines / bytes / last_commit_date / last_commit_hash / role / currency / authority / dup_group / notes |
| `CONTRADICTIONS.md` | 8 组指标横向比对 + 13 个 UNRESOLVED；每条带 `文件:行` 与真值源 |
| `OVERLAPS.md` | 5 组重复/重叠 + 切分建议 + scouts/handoffs/projects 死档统计 |
| `PRIORITY-QUEUE-PLAN.md` | 体检数字、§0/§1/§8 切分映射、3 个可独立验证的 commit、防再烂机制 |
| `MIGRATION.md` | 目标 12 顶层树 + 130 文件逐项处置 + 4 阶段 + 引用/脚本依赖 + 验证/回滚 |
| `migrate-dryrun.sh` | 默认干跑；`--apply` 需 `MIGRATE_YES=1`；冲突/同名/引用检查；已在 /tmp 克隆自测 |
| `README.docs.proposed.md` | 新 `docs/README.md` 全文（≤80 行），按读者意图导航 |
| `README.root.proposed.md` | 根 `README.md` 的“Current status”段替换 + 中英同步规则 |
| `DELIVERY.md` | 本文件 |

## 一句话给编排者

**先做 A0–A2b（纯搬 + 改引用），今天就能把 130 个文档从“一堆历史”变成“三层结构”；
B 表的五件事再逐项拍板。** 不要先拆 proposals 或先改指标——那会把当前的三套账复制到更多文件里。
