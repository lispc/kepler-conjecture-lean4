# DELIVERY — cell3-wt1-ddmatan-refine-w1

## 判词

**`EXTERNAL_CANDIDATE_READY`**（仅 wt1 首盒 `p0_i0j0k0`、当前 Python 联合 Taylor 表示；不是 HOL/Lean 形式证明）。

派单 HEAD：`cecb1a4c51a03ced34c957f037045e6f24141efb`。

构造的新 `ddmatan` 包络利用 `matan''>0` 且严格递减，在输入区间两端点求值；`|t|≤1/5` 使用 20 项幂级数与显式尾界，其它点使用 Lean `matanDD` 同形闭式。它 sound 地包含于原版 `±0.65`，并在首盒实际输入上严格更紧。完整推导见 `Evidence.md` §2。

## 机器结果

- 原 155 节点 DAG 未变：canonical hash `9a26342fd31fd73039531c58b7e9afbdbe91936880c2d4414da181ddd1416657`；复制件 `wt1_dag.json` SHA256 `a530bea5c9d74027af4310fa5d153c04dba062ec56de3bb83264895417b79f89`。
- 首个完整对象 `LLLL`：`w1F2` 旧上端 `+10.823375217709374`，新上端 `+1.59033865295625`；它仍是内部未定节点，继续按原版最宽轴细分。
- 旧 depth-199 L 对象：旧上端 `+1.1634331865375001`，只换包络后新区间 `[-0.051669910237890623,-0.051669910070812501]`。
- 新搜索 `SEARCH_COMPLETE_ALL_NEGATIVE`：1153 条记录、577 个严格负叶、0 深度耗尽、0 未决叶；叶深度 9/10/11 分别 462/85/30。
- 实际终叶精度：pp=3 共 569 叶，pp=4 共 8 叶；搜索 pp=6 对象也全部严格负。pp=1 常量除零已逐叶记录并跳过，pp=2 未闭合。
- 最小余量终叶 `LLLRRLLLR`（pp=4）：`w1F2=[-0.092896736874999997,-0.0000094362499999999997]`。
- 独立覆盖验收：`tree_errors=[]`，根盒与叶盒精确分数体积相同，`coverage_complete=true`。
- 第二实现：577/577 终叶 `mpmath.iv` 重放兼容；3462/3462 终叶 matan 检查通过。旧 196 对象另有 196/196 根重放及 1176/1176 matan 检查通过。
- 折点/负端点：10 个区间情形及定义域拒绝全部通过，状态 `BRANCH_PROBES_PASS`。
- 源码范围：AST 与逐字节对比为 `SOURCE_SCOPE_PASS`，联合 Taylor 其它函数及 DAG 未改；详见 `out/source_scope.json`。

权威摘要：`out/final_verification.json`。完整叶对象：`refined/out/cells.json`；覆盖：`out/coverage.json`；第二实现：`out/terminal_replay.json`；终叶 matan 数据：`out/terminal_matan_checks.json`。

交付快照自身又运行了折点验证与完整 577 叶验收，均 RC=0；日志为 `logs/verify_ddmatan_branches_snapshot.log` 和 `logs/verify_refined_search_snapshot.log`。

## 交付文件

- `Evidence.md`：解析推导、真实输入、逐项改善、搜索与覆盖证据、证据边界。
- `refined/scripts/`：旧联合 Taylor 复制件，仅 ddmatan 包络及其独立实现有数学替换；`search_joint.py` 另记录并跳过低精度自适应错误。
- `refined/data/wt1_dag.json`、`refined/out/`：未变 DAG 与新搜索全部机器对象。
- `scripts/`：输入提取、折点验证、旧对象重算、逐项分解和独立覆盖验收脚本。
- `out/`：上述验收结果；`logs/`、`refined/logs/`：实际运行日志。
- `vendor/cell3-wt1-joint-taylor-w1/`：复跑所需旧车道只读资产子集。
- `SHA256SUMS`：快照全部文件哈希。

## 复跑与核验

在车道根目录运行最终验收：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_source_scope.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_ddmatan_branches.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_refined_search.py
shasum -a 256 -c SHA256SUMS
```

从零重跑搜索时，在新的复制件中使用空 `refined/out`、保留 `refined/scripts` 和 `refined/data`，执行：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 refined/scripts/search_joint.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_refined_search.py
```

不要直接删除交付的唯一 `refined/out`。旧对象重算、逐项分解等其它命令见 `Evidence.md` §6。

## 边界与后续

本首盒当前表示没有未闭覆盖项。未做且不在本任务范围：其余 15 盒、全 P1、Assembly、原生 HOL 或 Lean 形式化。零 `.lean`、零 Lean 编译、零 olean、零 patch、零 `#print axioms`；未请求 Phase D，未改 certtm/Mono*/D/585，不预支 sorry −1。主仓与旧车道只读；未派 subagent，未设置超时或外部 killer。
