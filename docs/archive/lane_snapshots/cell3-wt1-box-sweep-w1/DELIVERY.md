# DELIVERY — cell3-wt1-box-sweep-w1

> **状态更新（2026-11-23 收尾）**：车道已 **CLOSED-HARVESTED**（用户裁定不恢复搜索）；收割文档见 `HARVEST.md`，通用件见 `reusable/`。下文保留暂停时的交付记录；resume 手册在 `STATUS.md`，仅供将来新 lane 参考，本车道不再执行。

## 判词

**PAUSED（用户 2026-11-23 ~19:15 裁定停扫）**。本车道未完成 14 盒全覆盖；已完成部分按外部候选口径交付：

- **1/14 新盒完整验收 PASS**：`p1_i1j0k0`，判词 **`EXTERNAL_CANDIDATE_READY`**（仅该盒、当前 Python 联合 Taylor 表示；不是 HOL/Lean 形式证明，不预支 −1）。
- **5/14 新盒在搜索中断点暂停**（p1_i0j0k1、p1_i0j1k0、p1_i0j1k1、p1_i1j0k1、p1_i1j1k0），checkpoint 完整，可按 `STATUS.md` 的 resume 手册续跑。
- **1/14 新盒已准备未开搜**：p1_i1j1k1。
- **7/14 新盒未开始**：全部 p0_* 盒（未 prepare）。
- 16 盒总覆盖：**3/16 完整**（2 个已验收参考盒 + 1 个本车道新盒），其余 13 盒有身份哈希与断点/未启动状态记录；三边 E00/E01/E11 引用已验收 `cell3-wt1-edges-w1`，不在本扫描范围。

命中 `#print axioms` 口径：本车道零 Lean、零 `.lean`/olean/patch、未改主仓 tracked 文件、未改 certtm/Mono\*/D/585；没有任何"完成 −1"或"P1 全闭"声明。

## 输入身份与 16 盒清单

- 主仓派单 HEAD：`74cc2e6685749619523f8edfe4e9a46e66238939`（该 commit 只改 `docs/priority-queue.md`；定义钉固文件与 `6a3a3d59` 逐字节一致）。
- 16 盒来自 `cell3-wt1-closure-w1/out/*.candidate.json` / `.replay.json`；ID 集合断言恰为 `p{0,1}_i{0,1}j{0,1}k{0,1}`，16 个唯一。
- 全部 16 盒真实 `m4` 与精确有理盒域从 closure 数据读取（不按 p 推断；观测结果 p0 全 1、p1 全 0，与已验收两盒一致）。
- 原始 candidate/replay SHA256 全部核验；与 `cell3-wt1-second-box-w1` 记录的 `original_16_hashes.json` 逐行一致；manifest SHA256 `bb88bfa6019b7a3aacb38bdc1028e3f535d35dde9c1dab3fbfadaba0300aec75`，certificate_summary SHA256 `3ba9f352f1554696f032e1495a52edd03a674b6a291a1ed192a5cee556f6e33d`。完整清单见 `data/original_16_hashes.json` 与 `out/breakpoints.json`。

### 已完成新盒 `p1_i1j0k0` 身份与结果

```text
box = y4∈[12927/5000,6627/2500] × y5∈[2,27897/12500] × y6∈[2,27897/12500], m4=0
original candidate sha256 = 47781136d1e71fde45f3bcbc1e46534263fa6e076a027a314a0d78116cbc9808
original replay    sha256 = cf900c611b00b31e76aa121bd0e539e130174a70394a74307572bee3b2fde1ef
new candidate (refined/out/cells.json) sha256 = 9a9f69b05e996603528dd1064564fb53574800824611d6a3d776df32abb41c56
new final_verification sha256 = 94ef096c2c76b9077330467d371529e3d947823525f17b727d4737f0bed6407a
new delivery_audit  sha256 = d627f242b45297a1ce603a612bb6c12f53bf35fef0ef849c954a0b880c6a6f46
```

- DAG：`build_dag(0)`，canonical `5eecb99bf4ecb8c431bd7ab192273b3f188c67d8853c950c986e9b2b2a3e1570`；与首盒唯一节点差异仍是 node 139 乘子 `1→0`，node 142 `1/125*DIH_C` RHS 保留。
- 搜索：`SEARCH_COMPLETE_ALL_NEGATIVE`，18,925 条 pp=6 记录、9,463 个严格负叶、0 未决、0 深度耗尽、最大深度 19；实际 pp：pp3 8,890、pp4 572、pp5 1。
- 验收：`tree_errors=[]`，根/叶精确分数体积相等（`115107771950779075133609254400001/32768000000000000000000000000000000`，`volume_equality=true`），pending=0；pp6 全记录重算一致；自适应 actual_pp 全一致；第二实现 `mpmath.iv` 9,463/9,463 `REPLAY_MATCH`；matan 56,778/56,778 全过；源码/DAG/折点/根与反例探针全 PASS；`DELIVERY_AUDIT_PASS`。
- 最薄终叶 `LLRLLRLLLRLR`（pp=4）：`w1F2=[-0.091117710625000001, -5.8812499999999998e-07]`，上界精确 `-941/1600000000 < 0`。
- 成本：搜索 5,071.37 s；最终 verify（checkpoint 恢复）7,453.56 s；两次 pressure 杀 verify 的额外重跑成本约 10,199 s；峰值 RSS 2.80 GiB。SWEEP 行 `wall_s=22,731.40` 是搜索+最终 verify+静态 + 重跑额外成本的合计（只作成本，不作数学门槛）。

## 断点（暂停时 19:17，全部 worker 已优雅停止）

| box | m4 | 阶段 | 记录 | 已得叶 | 最大深度 | 最后路径（深度/状态） |
|---|---|---|---:|---:|---:|---|
| p1_i0j0k1 | 0 | PAUSED_AT_SEARCH | 97,275 | 48,635 | 26 | `RRRRRRRRRLRRLLRRRRRLRR` (22, INCONCLUSIVE) |
| p1_i0j1k0 | 0 | PAUSED_AT_SEARCH | 94,209 | 47,102 | 26 | `RRRRRRRRRRRRLLRRRRLRLLLRR` (25, PASS) |
| p1_i0j1k1 | 0 | PAUSED_AT_SEARCH | 96,264 | 48,128 | 26 | `LRLLRRRRLLRLLRLRLRRR` (20, PASS；仍在 L 半树) |
| p1_i1j0k0 | 0 | **BOX_COMPLETE** | 18,925 | 9,463 | 19 | — |
| p1_i1j0k1 | 0 | PAUSED_AT_SEARCH | 72,775 | 36,385 | 25 | `LRRRRRRRRRRLRRLRRRLLRLRRR` (24, PASS) |
| p1_i1j1k0 | 0 | PAUSED_AT_SEARCH | 1,646 | 820 | 14 | `LLLRRRRRLLRLRL` (14, PASS) |
| p1_i1j1k1 | 0 | PREPARED_NOT_STARTED | 0 | 0 | 0 | — |

- Search 断点在 `boxes/<id>/refined/out/search_cells.jsonl`（尾部已校验/截断，无半行）；重启命令与逐盒 wall/时间文件清单见 `STATUS.md` 的 "PAUSE / RESUME MANUAL" 与 `PAUSED.tsv`。
- Verify 断点基建：`scripts/verify_ckpt.py`（SQLite+zlib 记忆化，不改验证逻辑）。`p1_i1j0k0` 的 cache 为 `boxes/p1_i1j0k0/out/ckpt_cache.sqlite3`，114,129 条（eval 47,888 / matan 56,778 / replay 9,463），115 MB；该盒已 PASS，cache 仅作复跑加速证据。
- 压力协议已按用户/编排者修订执行：pressure=2 不杀 RSS<2 GB 的 verify；≥3 持续 5 min 杀最大 RSS；≥4 全杀。两次 pressure=2 杀 verify 的记录在 `STATUS.md` 与 `resources.log`。

## 16/16 覆盖表

| # | box | m4 | 状态 | 证书/断点 |
|---:|---|---:|---|---|
| 1 | p0_i0j0k0 | 1 | ACCEPTED_REFERENCE | `cell3-wt1-ddmatan-refine-w1`，577 叶，EXTERNAL_CANDIDATE_READY |
| 2 | p1_i0j0k0 | 0 | ACCEPTED_REFERENCE | `cell3-wt1-second-box-w1`，2,192 叶，EXTERNAL_CANDIDATE_READY |
| 3 | p1_i0j0k1 | 0 | PAUSED_AT_SEARCH | 97,275 记录 / 48,635 叶 / depth 26 |
| 4 | p1_i0j1k0 | 0 | PAUSED_AT_SEARCH | 94,209 / 47,102 / depth 26 |
| 5 | p1_i0j1k1 | 0 | PAUSED_AT_SEARCH | 96,264 / 48,128 / depth 26（L 半树） |
| 6 | p1_i1j0k0 | 0 | **EXTERNAL_CANDIDATE_READY** | **本车道完成：9,463 叶，pending=0** |
| 7 | p1_i1j0k1 | 0 | PAUSED_AT_SEARCH | 72,775 / 36,385 / depth 25 |
| 8 | p1_i1j1k0 | 0 | PAUSED_AT_SEARCH | 1,646 / 820 / depth 14 |
| 9 | p1_i1j1k1 | 0 | PREPARED_NOT_STARTED | 目录/盒配置/DAG 已建 |
| 10 | p0_i0j0k1 | 1 | NOT_PREPARED | 原始 candidate/replay 哈希已核验 |
| 11 | p0_i0j1k0 | 1 | NOT_PREPARED | 同上 |
| 12 | p0_i0j1k1 | 1 | NOT_PREPARED | 同上 |
| 13 | p0_i1j0k0 | 1 | NOT_PREPARED | 同上 |
| 14 | p0_i1j0k1 | 1 | NOT_PREPARED | 同上 |
| 15 | p0_i1j1k0 | 1 | NOT_PREPARED | 同上 |
| 16 | p0_i1j1k1 | 1 | NOT_PREPARED | 同上 |

三边（E00/E01/E11）引用 `cell3-wt1-edges-w1` 已验收外候选，本车道未重做；它们与 16 盒一起才构成 wt1 的 P1 外候选覆盖面，但仍不是 Lean 证明、不预支 −1。

## 交付文件

- `STATUS.md`：暂停/恢复手册（逐盒断点、重启命令、压力协议）、进度日志、资源采样；
- `PAUSED.tsv`、`out/breakpoints.json`：暂停瞬间的机器可读断点；
- `SWEEP.tsv`：已完成盒的逐盒指标（当前 1 行）；`out/sweep_summary.json`；
- `boxes/<id>/`：该盒 `refined/out`、`data/selected_box.json`、`data/wt1_dag.json`、日志与验收 JSON；`p1_i1j0k0` 含完整 `out/final_verification.json`、`coverage.json`、`terminal_replay.json`、`terminal_matan_checks.json`、`delivery_audit.json`、`box_metrics.json`、`verify_attempts.json`；
- `scripts/`：lane 级 prepare/detach/checkpoint-verifier/metrics/sync/资源日志；每个盒内 `scripts/` 为已验收模板的自包含复制件；
- `resources.log`：pressure / python workers RSS / lean 数+RSS 采样；
- `SHA256SUMS`：快照全文件校验和；`Evidence.md`：证据与边界。

## 复跑/续跑

从快照恢复工作区：

```bash
rsync -a ~/c17_backup/lane_snapshots/cell3-wt1-box-sweep-w1/ /tmp/cell3-wt1-box-sweep-w1/
```

然后严格按 `STATUS.md` 的 "PAUSE / RESUME MANUAL" 逐盒执行。已完成盒的复跑入口：

```bash
cd /tmp/cell3-wt1-box-sweep-w1/boxes/p1_i1j0k0
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 scripts/verify_source_scope.py
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 scripts/verify_dag.py
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 scripts/verify_ddmatan_branches.py
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 scripts/check_root.py
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 scripts/pin_definitions.py
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 /tmp/cell3-wt1-box-sweep-w1/scripts/verify_ckpt.py "$PWD"
PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 scripts/audit_result.py
```

## 边界

本交付只到 `p1_i1j0k0` 的 Python 外候选和其余盒的 checkpoint 语料；不是 HOL/Lean 形式证明，不声称 14 盒、全 P1、Assembly 或顶层 −1。未改主仓 tracked、`.lake`、`reference`、旧车道、certtm/Mono\*/D/585；零 Lean 编译/olean/patch/`#print axioms`；未派 subagent、未设 agent 超时或外部 killer。资源相关：pressure=2 期间按修订协议未杀 RSS<2 GB verify；两次旧协议 pressure=2 杀 verify 的成本已记录，不隐藏。

## 快照收尾（2026-11-23T19:23）

- 快照：`~/c17_backup/lane_snapshots/cell3-wt1-box-sweep-w1/`，2.6 GB，308 个文件。
- `SHA256SUMS` 已生成并全量复核：`shasum -a 256 -c SHA256SUMS` → 308/308 OK，rc=0。
- 无 worker 在跑；零 Lean；停手待命。
