# DELIVERY — cell3-wt2a-prod-w1（2026-11-20）

## 判词

**52 个剩余实 cell + 8 个新 vac + 既有 cell00/cell_vac_demo 的 62-cell bank 已完成并全部为公理标准三；Assembly 岛验收 UNRESOLVED。**

因此，本交付提供完整的候选 `patch.diff`，但**不宣称 SORRIED 真实 −1**。唯一阻塞是主仓 Assembly 依赖池尚未恢复：实际 standalone Assembly 编译在 `Kepler.Graphs` 处报 missing olean；完整 Assembly import 闭包实测缺 1,502 个 olean。未跑全树 `lake build`，未以任何形式绕过该验收。

patch 基线：`c6185b0a30b02846b9923346cecb970ff26a999f`。施工期间主仓 HEAD 外部推进到 `2d642d48`，漂移仅两份文档；Assembly 与 NliBanks19/20 的基线哈希未变。

## 覆盖与文件

- 新实 cell：**52**（cell01–28、cell32–47、cell52–57、cell60–61）。
- 新 vac：**8**（cell29、31、48–51、58–59）。
- 复用既有：`NliBanks20.cell00_core` 与 `NliBanks20.cell_vac_demo`（用于 cell30）。
- 总覆盖：**53 实 + 9 vac = 62/62**。`NliBanks27` 的四个 `y6` 层定理和最终 bank 用 Lean `by_cases` 决策树逐叶消费；静态清单另为 62 个唯一叶、无遗漏、无重复。
- 最终 `Kepler.NliBanks27.bank_wt2A` 真实消费 `Kepler.NliBanks19.bank_QZECFICwt2A_of_core`。

| 新文件 | 行数 | 内容 | RC | 秒 | 峰值 RSS GiB |
|---|---:|---|---:|---:|---:|
| `lean/Kepler/NliBanks22.lean` | 1,883 | 10 实 + √2/√8 helpers | 0 | 53.62 | 5.972 |
| `lean/Kepler/NliBanks23.lean` | 2,036 | 11 实 | 0 | 31.60 | 6.147 |
| `lean/Kepler/NliBanks24.lean` | 1,326 | 7 实 + 2 vac | 0 | 20.83 | 5.863 |
| `lean/Kepler/NliBanks25.lean` | 2,994 | 16 实 + 4 vac | 0 | 93.51 | 6.524 |
| `lean/Kepler/NliBanks26.lean` | 1,493 | 8 实 + 2 vac | 0 | 44.67 | 5.963 |
| `lean/Kepler/NliBanks27.lean` | 295 | 4 层覆盖树 + bank | 0 | 68.39 | 5.571 |
| **合计** | **10,027** | **52 实 + 8 vac + 4 层 + bank** |  |  |  |

每个成功模块日志均为 **0 error**。cell01 独立探针亦为 RC=0 / 34.70 s / 5.404 GiB。

## 精确证书与公理审计

- `generator/generate.py` 用 `Fraction` 和整数平方根下取整预验证全部发射的 `norm_num` 常量界，包括 ea 四项、dx 正负性、hv5/hv6、hcoef、最终 margin 和 vac 的负 Delta。
- 53 个实 cell 的最小精确 margin：`0.00121389440353636006828031644609641898677079447854504376793017`，高于 `1e-4`。
- 与原设计逐 cell LB 的最大绝对差：`4.3712047977469e-9`（cell21）。
- `d4` 的 `-0.008 * DU` 负贡献与 `(K2L/2)*m4*DU` 都保留，未丢弃。
- 67 个新声明（2 helpers + 52 real + 8 vac + 4 layers + bank）在独立 `AuditCells.lean` 中逐条 `#print axioms`，**67/67 均恰为**：
  `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
- 同名精确接线探针（仅 import NliBanks27，**不是 Assembly 岛验收**）原文：

```text
'Kepler.Assembly.nliCell3QZECFICwt2A' depends on axioms: [propext, Classical.choice, Quot.sound]
RC=0
```

## Assembly 接线与实际阻塞

patch 新增 `import Kepler.NliBanks27`，并将唯一目标行替换为：

```lean
theorem nliCell3QZECFICwt2A : bank_QZECFICwt2A := Kepler.NliBanks27.bank_wt2A
```

陈述前缀逐字不变；Assembly 的 `sorry` 总数 86→85，删除行恰这一条。相关旧 docstring 已同步为真证状态。

实际岛编译 `logs/Assembly.log`：**RC=1**，原文：

```text
error: object file '/tmp/cell3-wt2a-prod-w1/assembly_island/lib/Kepler/Graphs.olean' of module Kepler.Graphs does not exist
```

依赖普查：Assembly 递归 Kepler 闭包 8,862 模块，缺 1,502 个 olean；其中 Graphs 闭包缺 767 个。故真正的修改版 Assembly `#print axioms` **未执行，UNRESOLVED**。待池恢复后必须重跑 standalone Assembly 和 `audit/AssemblyAxioms.lean`，通过后才能记真实 −1。

## patch 与快照

- patch：`~/c17_backup/lane_snapshots/cell3-wt2a-prod-w1/patch.diff`
- SHA256：`4c14e94f6c95324cb2ea1b21a3ca2c72f956004e12da0b007f3bc6e2181c45b5`
- 10,081 行 / 645,077 bytes；`git apply --check` PASS。
- 仅六个新模块 + Assembly；所有新文件头均为 `a/lean/... b/lean/...`。
- 新增加行中 `axiom/sorry/admit/native_decide` 均为 0；唯一删除的 sorry 是目标行。
- 快照根：`~/c17_backup/lane_snapshots/cell3-wt2a-prod-w1/`
  - `src/`：六个交付模块；`assembly/`：原文件与最小接线副本；
  - `generator/`：数据、生成器、patch/汇总脚本；
  - `logs/`：全部成功日志与失败尝试；`audit/`：精确界、覆盖/公理探针、依赖普查、manifest；
  - `Evidence.md`：命令和原始证据索引。

主仓 tracked 文件零改动、`.lake` 零写入、无 commit/push。状态中的既有 untracked `.DS_Store` 与 `IysL23*` 不是本车道产物。

## 剩余义务

1. 编排者待 Assembly 依赖池恢复后同步复制池，重跑 standalone Assembly（不得全树 build）。
2. 亲跑 `#print axioms Kepler.Assembly.nliCell3QZECFICwt2A`，须恰标准三。
3. 上述两步通过后方可落库并记 **SORRIED −1**；当前只能记 **UNRESOLVED，不得记 −1**。
