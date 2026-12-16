# DELIVERY — qitnpea1-fat1-hol8-w1

## 0. 状态与边界

**总状态：UNRESOLVED（原 HOL 内部 `result_tree` 未恢复）。**

- 已恢复：fat1 的 4 个 prep 根、8/8 条原始 `Time` 记录、精确 prep 盒与操作、以及同定理 urban 重跑的逐 split `Result_*` 聚合计数。
- 未恢复：原运行的终端盒、逐叶路径、普通 glue 的实际父子结构。现存原目录只有 `stdout`，没有序列化树；不得把 8 条 `Time` 写成 8 个终端叶。
- `LEAF_COMPATIBLE`：N/A（没有真实终端盒）。只对三个最贵 **prep 根**做了同盒同式双求值与朴素 IA 对照。
- `LEAN_PILOT_CLOSED`：否，按树不可恢复止损闸未启动 Lean。wall/RSS/olean/`#print axioms` 全部 **N/A**；没有新 Lean 声明，没有公理面。
- 顶层 `nliRestQITNPEA1_1_2` **没有 −1**，Assembly 未接，SORRY 面未动。
- `patch.diff`：**无（纯解剖，未创建）**。没有 SF/DEF-FIX 提案，因为当前根式与 Lean 定义一致，无需改陈述或定义。

基线主仓 HEAD：`a6445df029271186aefc0d4ca853d6640e12c4c5`；生成器含 hminus 根修 `537ed78d`。主仓已有 `docs/priority-queue.md` 修改及未跟踪文件是入场前状态，本车道未触碰。主仓 tracked 与 `.lake` 只读；未 commit/push，未开 subagent，未跑 `lake build`/`auto_gate`/地图/农场/全树重放，未动 certtm、Mono*、D 层或 585。

## 1. 最重要的树结论：8 条记录 ≠ 8 个终端叶

原始日志：
`~/repos/kepler-conjecture-lean4/reference/flyspeck/azure/results/output/batch2-delta/out-1/out/1/2010/2/2039/stdout:789-1189`
给出 8 个 prep 输入的定理、盒、时间和哈希，但没有逐案 `Result_*`。目录中只有 `stdout`。全 `results/` 未见 `Result_pass/Result_glue` 序列化实例。

同定理 urban 重跑：
`~/repos/kepler-conjecture-lean4/reference/flyspeck/azure/results/urban/out/1/13000/2/13049/stdout:1890-2362`
有完整聚合计数，且 **8/8 定理哈希与原始运行逐一相同**。

| prep 节点（逻辑序） | prep 后的操作（x 坐标，index0 在 TSV） | 原 case / 秒 | urban case / 秒 | urban 终端 Taylor pass | 普通 glue |
|---|---|---:|---:|---:|---:|
| split(0/4),0 | 无 | 2033 / 411.772059 | 13031 / 1003.303690 | 309 | 308 |
| split(1/4),0 | 无 | 2032 / 478.720399 | 13032 / 1518.112602 | 494 | 493 |
| split(2/4),0 | x2 right 0.3992 | 2030 / 289.242101 | 13033 / 893.998462 | 280 | 279 |
| split(2/4),1 | x2 left 0.3992 | 2031 / 760.314281 | 13034 / 1720.694715 | 550 | 549 |
| split(3/4),0 | x2 right 0.5000 | 2026 / 266.814031 | 13035 / 1000.753946 | 346 | 345 |
| split(3/4),1 | x2 left，x5 right 0.5000 | 2027 / 308.792745 | 13036 / 819.529639 | 261 | 260 |
| split(3/4),2 | x2 left，x5 left，x6 right 0.3494 | 2028 / 143.248434 | 13037 / 772.034700 | 248 | 247 |
| split(3/4),3 | x2 left，x5 left，x6 left 0.3494 | 2029 / 534.987514 | 13038 / 1355.198361 | 460 | 459 |
| **合计** | 8 个 prep 输入 | **3193.891564 s = 0.887192101 h** | **9083.626115 s = 2.523229476 h** | **2948** | **2940** |

urban 八项均为 `mono=0`、`pass_raw=0`、`glue_convex=0`、`pass_mono=0`，且 `pass=glue+1`。因此 fat1 的原版机制是 **二阶 Taylor 终端 pass + 普通二分 glue**，不是 mono/convex glue。

**证据边界：**2,948/2,940 是 urban 重跑的精确计数，不是原运行直接写出的计数。哈希相同证明定理相同，不证明两次运行的每个内部盒逐字节相同。原运行的终端数和逐叶耗时仍属未决。

## 2. 8/8 精确盒、父子关系与 Lean 对应物

机读主表：`out/HOL_TREE.tsv`；完整结构化数据：`out/hol_recovery.json`。

- `split_F4 1 2 0 0 = [0;2]`，所以原模板先在 y1、y3 于 `2*h0` 分割（`ineq.hl:483-485,827-862`；`optimize.hl:112-199,669-681`）。
- split(2/4) 的原始 `Iarg_facet ((1,true),0.6008,...)` 变成 x2 的 right/left 0.3992；split(3/4) 的三层原始记录依次是 x2=0.5000、x5=0.5000、x6 原值 0.6506，发射为 0.3494（`break_case_log.hl:99-101,354-358`；`break_case_exec.hl:701-712`）。
- split(0/4)、split(1/4) 没有专门 `Iarg` 记录，走 `get_iarg` 的默认 `Iarg_leaf`。
- TSV 每行含精确 `c + k*hminus^2` x 端点、精确 y 端点、操作路径、父节点、原/urban 时间哈希，以及 **q30 外向 dyadic y 盒候选**。这些 dyadic 盒只是重放候选，**不是现有 Lean 定理**。
- 当前 Lean 对应物只有 `bank_QITNPEA1_1_2` 与本次重建的根 RPN；没有任何 per-node Lean 证明。

## 3. 工作闸 0：当前 fat1 bank、真盒与分支已核对

本次只用当前 `pipeline/interval/emit_rpn.py` 的 `translate_record` 重建 fat1 一例；未消费修复前 JSON。脚本：`scripts/emit_fat1_current.py`；结果：`data/cases/QITNPEA1_1_2.json`、`out/fat1_case_audit.json`。

- Lean bank：`gamma4fgcy / (1 + bankGenMid 1 + bankGenMid 2) > 0.0057`，分母为 **2**，另有 `rad2X > 2` 析取支。
- RPN 主支相应为 `γ4/2 − 0.0057`，备选为 `rad2 − 2`；19,867 ops、60 个 lt-ite，无 sin/cos/log/eq-ite。
- `hminus ∈ [4927/4000,15397/12500]`，即 `[1.23175,1.23176]`；hplus=1.3254、h0=1.26。`2hminus` 的 q30 下端点为 `2645162983/2^30`，上端点为 `2645184459/2^30`，与 `537ed78d` 真包络一致。
- 独立算子扫描确认 hminus 人工维不出现在目标 RPN，仅用于盒端点。
- 三个 prep 中点上，当前 RPN 与直接按 Lean 定义写出的第二求值器在 80 dps 下完全相同，见 `out/PREP_EVAL.tsv`。

## 4. ① 约 1,267× 的可分解原因

### 4.1 精确口径先修正

原 8 条时间精确合计是 **0.887192101 h**，所以已发布我们侧 1,128 CPU·h 对它为 **1271.4270×**；约 **1267.4157×** 是把 HOL 先四舍五入成 0.89 h 后的比值。两者都保留，不混写。

我们侧旧估算的组成是：TRUNC 100,000 叶，TM 参数生成 13.6 s/叶（378 h），Rule P 内核 27 s/叶（750 h），合计发布值 1,128 h。它是 F2a 的 TRUNC/外推估算，不是 fat1 完整实测。

### 4.2 乘法分解（明确是混合运行规范化）

用 urban 的 2,948 叶作结构对照：

```text
叶数因子 = 100000 / 2948 = 33.9213026
全包单叶因子（混合运行） = (13.6 + 27.0) / (3193.891564 / 2948)
                        = 37.4742841
乘积 = 1271.1765314
```

这恰好解释约 1,267× 的量级，但 **1.083409621 s 是“原运行总秒数 ÷ urban 叶数”**，不是原运行直接测得的每叶时间。它包含 HOL 的搜索、informal/formal verification 和 glue，不能据此伪造原运行的 per-leaf 精确账。

按我们侧已发布模型分解同一乘积：参数生成对应约 **425.8128×**，Rule P 内核对应约 **845.3637×**。这只是成本模型组成，不是独立因果实验。

### 4.3 各候选机制的逐节点证据

| 候选原因 | 本车道结论 | 机器证据与边界 |
|---|---|---|
| 切分树 | **确认是约 34× 的一层（混合口径）** | 我们旧 TRUNC 为 100,000 叶；urban 同定理为 2,948 Taylor pass + 2,940 普通 glue。8 个 prep 根本身不是终端叶。 |
| 二阶 Taylor 缺失 | **确认存在语义差距；尚未做真实叶闭合适配** | HOL `m_taylor_interval` 含 `ddf`，上下界显式消费二阶项（`informal_taylor.hl:30-37,75-98,116-145`）；Lean `TaylorM` 是一阶 `fB/dfB/err`，文件头明确“first-order”（`lean/Kepler/Interval/CertTM.lean:7-25,87-98`）。 |
| convex glue 缺失 | **排除为 fat1 机制** | 原析取路径强制 `mono_pass_flag=false`、`convex_flag=false`、`allow_derivatives=false`（`m_verifier_main.hl:567-575`）；urban 八项 convex/mono 全 0。不要再为 fat1 补 convex glue。 |
| 证书表示/共享子式相关性 | **prep 根上有直接反证式导航证据，不能外推为全树定量份额** | 三个 prep 根的朴素 IA 主支宽度 26.5755、26.4167、19.9410，而中点主支真值 +0.155708、+0.132287、+0.103757；说明一阶朴素区间不能替代二阶叶力。 |
| 商式相关性丢失 | **同上，直接可见** | 三个 `rad2−2` 中点为 +0.247850、+0.194137、+0.178861，但朴素 IA 全为 `[-∞,+∞]`。这测量的是朴素 IA，不声称现有 Rule P 一定同样失效。 |
| 求值器本身 | **无法单独定量** | 没有原运行 formal-only 时间，也没有 fat1 真终端 Lean wall/RSS/olean。只能确认我们发布模型的内核占 750/1128，不能把全部残差归因于“求值器慢”。 |

Bernstein 资产未使用：主支含 atan、sqrt 和 60 个 ite，不是纯有理商；rad2 单独是商式也不使整个析取适合该资产，且外部系数本来就不是 Lean 证明。

## 5. ② 最小可行修复路线与倍率

### 路线（顺序不可颠倒）

1. **先取得真实内部树。** 从原 HOL `Informal_search.construct_certificate` 导出至少一个贵 prep 根的 `result_tree` 路径及终端盒，最好同时导出终端的 f/df/ddf 与 upper/lower。现存 stdout 无法完成这一步；本车道没有重跑被禁止的非线性全树。
2. **对 1–3 个真实终端盒做 unchanged-checker 闸。** 同盒同式先由第二求值器复核，再测现有 Rule P/区间 checker；当前算子形状在语法上可发射，但一阶模型不等于 HOL 二阶终端。
3. **若现有 checker 不闭合，只补该终端实际需要的局部二阶界。** 依据 HOL 的 ddf/误差账确定原子与消费形式，不做全局包络、不重启旧 fat1 路线，也不添加原证明未用的 convex glue。是否能在不动 certtm hold 的条件下形成小引理，要由真实终端形状决定。
4. **真实叶外部兼容后才做最小 Lean。** 编译真实消费 glue，逐条 `#print axioms` 必须恰 `[propext, Classical.choice, Quot.sound]`，实测 wall/RSS/olean/误差，再单独测普通 glue、树恢复和 bank 接线。

### 投影（不是全债 GO）

| 部分 | 数值/状态 |
|---|---|
| 已测真实 Lean 终端叶 | **0** |
| 未测 urban 终端盒 | 2,948 |
| 若这些盒全部恢复、且现有 Rule P 全闭、且 13.6+27 s 定价转移 | 生成 **11.1368889 h** + 内核 **22.1100000 h** = **33.2468889 h** |
| 上述条件叶小计对原 HOL | **37.4742841×** |
| 相对当前 1,128 h 的叶数下降 | **33.9279866×** |
| 普通 glue | 2,940 节点，**未计价** |
| convex/mono/raw | 0 |
| 树恢复、真实 glue、bank 接线 | **UNRESOLVED，未计价** |
| 全树倍率 | **UNRESOLVED；33.2469 h 只是条件叶小计，不能写成全债 37.47× GO** |

因此，**只恢复 HOL 树并机械套用现有 Rule P，理论上可去掉约 34× 叶数因子，却仍留下约 37.5× 全包单叶残差（混合口径）。** 要接近原成本，必须减少每叶全包成本或用二阶界闭合更大的盒；当前没有实测数据支持新的全树倍率。

机读投影：`out/PROJECTION.tsv`、`out/lean_compatibility.json`。

## 6. ③ 仍阻止实际 −1 的步骤

**第一阻塞是原内部终端树缺失；第二阻塞是现有 Lean 只有一阶 Taylor 语义而没有任何 fat1 真终端闭合计量。** 即使接受 33.2469 h 的条件叶小计，也仍有 2,940 个 glue、树恢复、真实 Lean 消费与 bank 接线未完成。故本车道没有可落库增量，不能把任何解析或数值结果记为 −1。

## 7. 已证实 / 仅推断 / 未决

| 已证实 | 仅推断 | 未决 |
|---|---|---|
| 原 8 条 Time、精确盒操作、总时 3193.891564 s；urban 8/8 同哈希、2,948/2,940、零 mono/convex；当前 hminus 修复 case；三 prep 根双求值一致与 IA  widening；HOL 二阶 vs Lean 一阶定义差异；零 Lean 新件 | 原运行很可能与 urban 使用相同聚合树结构，但原终端数未直接保存；用原秒数/urban 叶数的 1.0834 s 混合规范化及由此得到的 33.92×、37.47×；33.2469 h 条件叶小计 | 原终端盒与父子路径、原每叶时间、真实 Rule P 闭合率、真实 Lean wall/RSS/olean/error/axioms、glue 成本、全树倍率与 −1 |

## 8. 重放与产物

一键重放：`bash /tmp/qitnpea1-fat1-hol8-w1/REPLAY.sh`。已实际执行，输出 `REPLAY PASS`，日志 `logs/replay.log`。独立复核脚本另以 `Decimal` 和状态机重读原日志，`out/independent_recheck.json` 为 **PASS**。

- 树与成本：`out/HOL_TREE.tsv`、`out/hol_recovery.json`、`out/COSTS.tsv`、`out/PROJECTION.tsv`
- 当前 case：`data/cases/QITNPEA1_1_2.json`、`out/fat1_case_audit.json`
- 三 prep 根求值：`out/PREP_EVAL.tsv`、`out/prep_eval_calibration.json`
- Lean 闸：`out/lean_compatibility.json`
- 独立重放：`out/independent_recheck.json`
- 可复现脚本：`scripts/`；日志：`logs/`；快照 `work/` 为脚本与数据镜像。
- `Evidence.md` 给出源码锚、闸记录和命令结果。

收线前无本车道后台任务、无 Lean 进程、无 island olean 产物、无 symlink、无源码 patch。
