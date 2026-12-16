# DELIVERY — ox3q1h-c2-hol-faithful-w1

## 结论

**`HOL_OUTER58_CLOSED_LEAN_WINDOW_PENDING`。**

已在 fat1 的 OCaml/Camlp5 兼容树上，忠实重跑 `OXLZLEZ 6346351218 2 0` 的 prep 负式 **outer58（全局 case 131）**。原版的整个联合 Taylor 证明闭合该 outer 的真实 **84 叶、83 glue**；定理哈希保持为 `f40dcb59b844be495e12cad33906d02a`。没有删叶、改 cell、改 split 或改检查器语义。

这不是 y4 凹性路线，没有使用 S2a/S2b、21 项逐项包络、旧 IA/N·D、Rule P/BaseC，也没有用中心值或采样代替盒上证明。

**覆盖仅限 outer58。** 未尝试其余 69 个 outer，不声称 70 盒、八根、全树、15,471 pass、整个 c2、Lean 整盒或 Assembly 已闭合，不预支顶层 `sorry` 减少。

## 验收摘要

- HOL：RC=0；84 `terminal_taylor`、84 `tree_pass`、83 `glue_open`、83 `glue_close`、83 `inconclusive`、1 root，共 418 条事件。
- 初始搜索 pp=6；实际正式复验为 **80 叶 pp=3、4 叶 pp=4，83 glue 全 pp=1**；观察到的最大深度为 9，配置上限仍为 200，`eps=1e-10`。
- 84 个原生上界全部严格为负，最小 pass margin 为 `1.7275305e-05`。
- 独立 Python 有理数 ifloat 实现对全部 84 叶的 `second_error/upper/lower` 逐值复算一致，且上界均严格为负。
- C++ 联合 `taylorData` 第二求值器完成全部 84 叶接口重放：**12 PASS、72 OPEN、0 分母失败**。OPEN 是其实现界不足，不是反例；不声称双实现全闭合。
- 成本：最终 HOL 进程 `226.49 real / 225.32 user / 0.29 sys` 秒，最大 RSS `582,664,192` bytes；case 自身 `64.123255 s`。84 次 C++ 求值合计 `0.228815578 s`；树与精确界校验 `0.27 real s`。
- Lean：**`LEAN_WINDOW_PENDING`**。Phase D 的独占 Lean 进程仍活跃，本车道未启动 Lean、未抢槽。候选合同保存在 `data/lean_window.json`；RC/error/axioms 均为 `null`，没有 `LEAN_PILOT_PASS` 或标准三验收输出。

## 交付物

- `START.md`：派单 HEAD、开工边界及 ERRATA。
- `Evidence.md`：方法、机器结果、首叶差异诊断、成本与未决项。
- `data/selection.json`：只读旧 lane 的 outer 选择依据复制件。
- `data/hol_rerun_report.json`：HOL 命令、哈希、pp、事件和时间。
- `data/certificate.json`：精确覆盖范围与证明状态。
- `data/final_verification.json`：可用机器闸结果及未执行的 Lean 闸。
- `data/lean_window.json`：Lean 候选合同、独占进程证据和六薄壳。
- `out/result_tree_131.json`、`out/RESULT_TREE_131.tsv`、`out/TERMINALS_131.tsv`：完整真实树与叶数据。
- `out/hol_events.jsonl`：最终原始事件；`out/hol_events_pathbug.jsonl`：首次仪器事件，二者逐字节相同。
- `out/replay_leaves.json`、`out/leaves/leaf_00.json` … `leaf_83.json`：逐叶原生数据、精确复算和 C++ 输出。
- `out/tree_validation.json`、`out/comparison_summary.json`：树验收与实现比较。
- `scripts/`：构建、原生 ifloat、树校验、C++ 重放、交付生成与校验脚本。
- `src/`、`bin/joint_taylor`：C++ 求值器源码与本次二进制。
- `instrument/`：实际仪器源码及 fat1 兼容资产复制件；没有 symlink。
- `logs/`、`logs/hol/`：脚本、C++、校验及 HOL 原始日志。
- `SHA256SUMS`：快照内全部交付文件的 SHA-256。

## 快照验收

在快照根目录运行：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_delivery.py
sha256sum -c SHA256SUMS
```

`verify_delivery.py` 会重新计算 84 个原生 ifloat 界并核对全部逐叶文件、事件、TSV、计数与覆盖边界；它不依赖原始 200MB 构建目录。

## 未决项

1. Text Lean 局部 outer58 桥接与内核检查器尚未实现/编译，须等待可用 Lean 槽后完成 RC=0、error=0、恰标准三的 `#print axioms`。
2. C++ 的 72 个 OPEN 不得记为第二实现通过；如需双实现闭合，须改进其界而不是改原数学陈述。
3. 其余 69 个 outer 与 `shell_y1_low`、`shell_y2_high` … `shell_y6_high` 均未由本 pilot 覆盖。
4. 前一 lane 的 outer≤64、两轮 parser 上限、HOL wall≤3600s、预算耗尽即 NO-GO 全部作废；本交付没有把这些自设预算包装成数学判否。
