# DELIVERY — cell3-wt1-edges-w1

## 判词

**E00、E01、E11：`EXTERNAL_CANDIDATE_READY`。E10 按现有 y5↔y6 对称处理，未重复建设。** 这是 Python/有向舍入/精确有理端点的一维外候选，不是 HOL/Lean 证明，不是顶层减债；后续 Lean 仍需独立验收。

派单 HEAD：`a64c9203ae8071f2c52a12af0271143d43103570`。

| 边 | 全域精确正下界 | 十进制导航 | 覆盖 | 结论 |
|---|---|---:|---|---|
| E00 | `144458611497/3200000000000000` | `0.0000451433160928125` | 左 1 导数叶 + 右 5 导数叶 | 左右分别严格递减/递增，全域最小在 `y4=63/25`；非扫描结论 |
| E01 | `49637058183/12800000000000` | `0.003877895170546875` | 左右各 1 值叶 | 两个 h0cut 分支和折点均严格正 |
| E11 | `1051783337115647/72057594037927936` | `0.0145964259722859285` | 左右各 1 值叶 | 两个 h0cut 分支和折点均严格正 |

三边合计 **6 分支、10 终叶、0 未决**。主 base-200 实现和独立 `mpmath.iv` 实现均重放全部终叶及每边左右折点；第二套独立覆盖检查通过。权威摘要：`out/final_verification.json`。

## 重要勘误

复用的 base-200 `dmatan` 小参数级数把首项 `-1/3` 误写为 `-1`。本车道已修正，并用负支、跨零、零点和正支共 198 项点包含探针复核。**所有修正前搜索叶均作废删除，交付结果从空检查点重跑。** 详见 `Evidence.md` §3.1 与 `out/scope_audit.json`；旧车道其它结论的影响范围未在本任务中复审。

## 交付文件

- `Evidence.md`：定义核对、数学包络、逐边下界、E00 全局最小论证、勘误与复跑方法。
- `contracts/E00.json`、`contracts/E01.json`、`contracts/E11.json`：逐边机器合同，含精确盒、分支、终叶、两实现区间、下界来源和折点对象。
- `scripts/`：搜索、主/第二实现、常数与源审计、独立覆盖验收及统一重跑入口。
- `data/`：左/右 h0cut DAG；`out/`：检查点、搜索摘要和全部机器验收结果；`logs/`：实际运行日志。
- `out/final_verification.json`：总判词与精确下界；`out/coverage_independent.json`：独立覆盖；`out/dag_audit.json`：共同 Delta 与 D4/RHS 结构。
- `SHA256SUMS`：交付快照文件哈希。

## 重跑

在车道根目录执行完整交付验收：

```bash
bash scripts/replay.sh
```

从零搜索需在新的复制件中使用空 `out/`、`contracts/`、`logs/`，保留 `scripts/` 与 `data/`，执行：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/prepare_dags.py
bash scripts/search_all.sh
bash scripts/replay.sh
```

## 边界与后续

本车道 zero-Lean：未创建/编译 `.lean`，无 olean/patch/diff，无 `#print axioms`，未请求 Lean 槽；未跑 HOL/全树/八根/农场，未改 certtm/Mono*/D/585，未接 Assembly，不预支 −1。主仓 tracked、`.lake`、`reference` 和其它车道只读；未派 subagent，未设置超时或外部 killer。

后续只可把这三份机器合同作为 Lean 独立验收的候选输入；P1、Lean 接线、顶层 bank 与 Assembly 均不在本次完成范围内。
