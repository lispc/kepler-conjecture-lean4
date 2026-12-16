# DELIVERY — hol-taylor-theorem-map-w1

派单 HEAD：`29294939`。

## 1. 交付状态

**SOURCE_COMPLETE / REPLAY_NOT_RUN。** 已交付原版联合 Taylor 的逐定理依赖图和 fat1 真实内层叶的最小重放 kit；未发明新引擎，未执行 Lean 或 HOL，未闭合任何顶层债务。

- **100 行定理/函数映射**：`REUSE=5`、`ADAPTER=51`、`MISSING=43`、`UNRESOLVED=1`。
- **最小真实叶**：fat1 `LLLRRLLLR`（`terminal_taylor.seq=296`），保留 6 个一阶区间和 21 个下三角 Hessian 区间。
- **参数已核对**：初始 pp=6、自适应 `1..6`、声明 `eps=max_width=1e-10`、`max_depth=200`、最宽 `w` 坐标在 `domain.y` 中分。特别地，当前生产 search 不读取 `eps/max_width`，没有把 `1e-10` 误写成实际盒宽停止阈值。
- **符号/坐标已核对**：HOL 负式 `<0` 与 Lean 正式 `0<e` 取反；`x=y²` 的完整 Hessian 链式与 `y=sqrt(x)` 的反向导数式均列出，x>0 前提保留。
- **最小闭包不降级**：不把旧 IA/N·D、unchanged Rule P/BaseC、现有 existential-slope evalTM 或单变量 concavity bridge 当默认替代。

## 2. 交付文件

工作区：`/tmp/hol-taylor-theorem-map-w1/`。快照：`~/c17_backup/lane_snapshots/hol-taylor-theorem-map-w1/`。

| 文件 | 内容 |
|---|---|
| `data/theorem_map.tsv` | 100 行紧凑映射，含全名、真实签名、前提、源码锚、Lean 对照、类别、消费方和依赖 ID |
| `data/theorem_map.json` | 同一 100 行的完整数据，另含参数审计、坐标链、c2/fat1 边界、源码 hash 和锚点检查 |
| `data/minimal_leaf_kit.md` | 真实叶的最小重放闭包与使用说明 |
| `data/minimal_leaf_kit.json` | 原样 terminal payload、native 输入、RPN 导航材料、四层闭包、参数与信任边界 |
| `Evidence.md` | 主链逐项证据、Lean 差异、c2/fat1 共享/专用部分、未决项及验证记录 |
| `DELIVERY.md` | 本交付说明 |
| `scripts/build_data.py` | 从只读源码和既有事件流生成上述数据 |
| `scripts/verify_delivery.py` | 独立检查 TSV/JSON、依赖无环、源码 hash、真实叶/native/RPN、参数与禁止产物 |
| `scripts/make_checksums.py` | 生成或只读校验 `SHA256SUMS` |
| `logs/build_data.json` | 生成器摘要和分类计数 |
| `logs/build_data.stdout` / `.stderr` | 生成器最终运行输出 |
| `logs/verification.json` | 独立验证的逐项 PASS 记录 |
| `logs/verify_delivery.stdout` / `.stderr` | 验证器最终运行输出 |
| `SHA256SUMS` | 所有交付文件的 SHA-256（不含自身） |

## 3. 真实叶关键数据

`LLLRRLLLR` 是已验收 fat1 #2028 树的最薄通过二阶余量终端，`function_index=0`，`reason=taylor_upper_lt0`。

- `second_error.approx = 0.16343335862021874`
- `upper.approx = -0.000214890785703125 < 0`
- `lower.approx = -0.21267046407575`
- raw event line SHA-256：`b34e508f5c2a660aa731644868c683b9899fdc53269cfad4551788af9d512ff0`
- root/search pp=6；**实际 `P_result_pass.pp` 未导出，UNRESOLVED**，没有硬配为 6。
- RPN 只作导航：全盒 RPN/native/Lean 等式及 21 个偏导的 Lean 全盒证明仍未决。

原事件中的 248 Taylor pass + 247 ordinary glue、三终端 unchanged checker 失败等均来自已验收只读资料，本车道没有重跑或外推到其它叶。

## 4. 验证命令与结果

已实际运行且通过：

```bash
cd /tmp/hol-taylor-theorem-map-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/build_data.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_delivery.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py --check
```

结果：

- `logs/verification.json: status=PASS`。
- 100 行 TSV/JSON 逐列一致，真实签名无省略号，依赖图无自环/无环。
- 104 个 HOL 名称/行段检查、59 个 Lean 行段检查通过。
- 57 个当前源码 hash 匹配。
- 真实叶 raw/canonical hash、native 输入和 RPN 逐字一致；df=6、ddf=21、参数/坐标/闭包/信任边界检查通过。
- `SHA256SUMS --check` 通过；零 `.lean`、零 olean、零 `patch.diff`、零 symlink。

可用相同命令复核。`make_checksums.py --root ~/c17_backup/lane_snapshots/hol-taylor-theorem-map-w1 --check` 另用于快照一致性检查。

## 5. 未决项与边界

- 通用 `diff2c_domain + second_bounded`、完整 21 项全盒 Hessian、base-200 pp/右结合求和的 Lean 镜像和正式 `m_p_verify_disj_raw` 仍缺；本 kit 不伪称已有这些定理。
- c2 指定快照目录生成时不存在。最终观察到进行中 outer58 的 418 events、84 terminal Taylor、83 glue open，事件 hash `a034b37b3f5e28f14c51f7a10011e5226a5468879dbe205fb2c44b160935d6b1`；只作当前只读记录，不替该车道验收，也不外推全 70/全 c2。
- c2 历史内层 split/pp 未完整保存；fat1 实际 formal pp 未导出；RPN 全盒等价未证。均保留为精确 UNRESOLVED，而非新数学路线。
- 未新增 axiom/sorry/admit/native_decide，未改 certtm/Mono*/D 层/585，不接 Assembly，不预支顶层 −1。
- 主仓 tracked、`.lake`、`reference/` 未写；未 apply/commit/push；未派 subagent；未设置超时；未跑全树/八根/HOL rerun/Bernstein/数值农场。
- 零 Lean 新声明，因此 `#print axioms` 为 **N/A**，不是公理验收声明。
