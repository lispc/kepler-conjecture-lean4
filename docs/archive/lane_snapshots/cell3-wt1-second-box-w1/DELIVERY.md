# DELIVERY — cell3-wt1-second-box-w1

## 判词

**`EXTERNAL_CANDIDATE_READY`**（仅 wt1 第二盒 `p1_i0j0k0`、`m4=0`、当前 Python 联合 Taylor 表示；不是 HOL/Lean 形式证明）。

派单 HEAD：`c310df80ed87e8d971513051ea19bdcd81554a9b`。用户批准候选 2。全部 2192 个终叶严格负，完整有限覆盖、实际 pp 重算和第二实现重放均通过。因此仅对新盒当前 Python 表示给 `EXTERNAL_CANDIDATE_READY`。

精确盒为：

```text
[y4,y5,y6] ∈ [63/25,12927/5000] × [2,27897/12500] × [2,27897/12500]
```

选择依据：与已验收首盒 `p0_i0j0k0` 保持相同 `i0/j0/k0` 外部分割，紧邻跨到另一 `h0cut` 分支，且满足优先 `m4=0`。没有沿用首盒，没有扩到其它盒。

## 机器结果

- 原 16 盒 candidate/replay 哈希保存在 `data/closure_out/original_16_hashes.json`；所选原始 candidate SHA256 `feb1cfada945ca03f6852abf4cf9b5ee0836be28ad174183657a0ff5729149e4`，replay SHA256 `310f19dd06a823450c63935101148c714141feb8d099c1e0854a919efc09e8bf`。
- 重新生成 155 节点 DAG：canonical hash `5eecb99bf4ecb8c431bd7ab192273b3f188c67d8853c950c986e9b2b2a3e1570`，文件 SHA256 `91d2bdab0cb17d4ad8b9d9755034381135ed9a2c2f1aea50375aba8f8604b6a5`。与首盒唯一的节点差异为 node 139 的 h0cut 乘子 `1→0`；node 142 的 `1/125 * DIH_C` RHS 完全保留。
- 根在 node 99 因含零分母而未定；首个完整 L 链对象 `LLLLL` 的 `w1F2=[-27.950197897790623, 49.738500285118747]`。代表对象独立重放和六项 matan 检查通过。
- 搜索状态 `SEARCH_COMPLETE_ALL_NEGATIVE`：4383 条 pp=6 记录，2192 个严格负叶，2191 个内部节点（其中 domain error 19），最大深度 15，零深度耗尽、零未决。使用原版最宽原生 `w` 中分、`max_depth=200`，无 cell/时间/64/16/4× 门槛。
- 独立验收重算 4383 条 pp=6 记录和 2192 个实际 pp 终叶；第二实现 2192/2192 为 `REPLAY_MATCH`；matan 13152/13152 项通过。
- `tree_errors=[]`；原生根盒与叶盒精确分数体积均为 `115107771950779075133609254400001/32768000000000000000000000000000000`，`volume_equality=True`。原生根盒包住原始有理数盒，后者体积为 `2744383143/781250000000`。
- 最薄终叶 `LRLLLLRRLL`（pp=4）：`w1F2=[-0.086945545624999995, -1.2463750000000001e-05]`。全盒 `w1F2` 上界为所有终叶上端的最大值：`-9971/800000000`，即 `-1.2463750000000001e-05`，严格小于 0。pending=0。
- 最终轻量交叉审计：`DELIVERY_AUDIT_PASS`。权威摘要为 `out/final_verification.json`，审计为 `out/delivery_audit.json`。

### 实际终叶精度与深度

| 实际 pp | 叶数 |
|---|---:|
| pp=3 | 2095 |
| pp=4 | 97 |

| 深度 | 叶数 |
|---:|---:|
| 10 | 339 |
| 11 | 1047 |
| 12 | 509 |
| 13 | 252 |
| 14 | 43 |
| 15 | 2 |

搜索 wall 1017.372277 s，完整独立验收 1537.004536 s；这些只记录成本，不是数学门槛或终止判据。

## 交付文件

- `DELIVERY.md`、`Evidence.md`、`START.md`。
- `scripts/`：选盒、DAG 重新生成、定义钉固、源码范围、根/反例、独立覆盖/pp/replay/matan 验收、交叉审计、报告与 SHA256 脚本。
- `refined/scripts/`：已验收 base200 与独立 `mpmath.iv` 紧包络复制件，以及仅改盒配置读取的联合 Taylor 驱动。
- `refined/data/selected_box.json`、`refined/data/wt1_dag.json`。
- `refined/out/search_cells.jsonl`、`refined/out/cells.json`、`refined/out/search_summary.json`。
- `out/`：选择、DAG、根/D4/matan/折点、覆盖、pp 重算、终端重放、最终验收与审计机器结果。
- `data/closure_out/`：所选原始 candidate/replay 与 16 盒哈希清单；`data/first_box_wt1_dag.json` 只用于节点级对照，不参与新盒求值。
- `logs/`、`refined/logs/`：实际运行日志；`SHA256SUMS`：交付文件校验和。

## 复跑与核验

在车道根目录运行最终验收：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_source_scope.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_dag.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_ddmatan_branches.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/check_root.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_refined_search.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/audit_result.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/write_reports.py
shasum -a 256 -c SHA256SUMS
```

从零重跑搜索时，在新的复制件中保留 `refined/scripts`、`refined/data`、`scripts` 和静态 `out`，使用空 `refined/out` 与 `refined/logs`，执行：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 refined/scripts/search_joint.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_refined_search.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/audit_result.py
```

不要删除交付的唯一 `refined/out`。`scripts/select_box.py` 与 `scripts/verify_source_scope.py` 的只读来源分别是旧 closure 与已验收 ddmatan 快照；实际搜索数学资产均在本车道复制件中。

## 边界

本结果只针对 `p1_i0j0k0` 当前 Python 表示的外候选，不扩到其余 15 盒、全 P1 或 Assembly，不是 HOL/Lean 形式证明，不预支 sorry −1。零 `.lean`、零 Lean 编译、零 olean、零 patch/diff、零 Lean 公理审计命令；未请求 Lean 窗口，未跑 HOL/全树/八根/农场，未改 certtm/Mono*/D/585。主仓 tracked、`.lake`、`reference` 和旧车道只读；未派 subagent，未设置超时或外部 killer。
