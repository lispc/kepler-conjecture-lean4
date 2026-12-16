# DELIVERY — c2-outer58-lean-prep-w1

派单 HEAD：`d2a3f010`。

## 1. 最终状态：`LEAN_NOT_READY`

已把已验收 HOL outer58 转成可实施的 Lean 前置合同与逐事件/定理对账。没有生成 84 叶 Lean 证明或 WIP，也没有启动 Lean。

- **418 原事件**：84 `terminal_taylor`、84 `tree_pass`、83 `inconclusive`、83 `glue_open`、83 `glue_close`、1 root。
- **167 自适应节点**：84 pass + 83 glue；pass pp=`3×80, 4×4`，glue pp=`1×83`。
- **搜索 pp=6 与正式 pp 分层**：pp=3/4 会重新构造 Taylor，不能复用 pp=6 字段冒充；普通 glue pp=1 不是 Hessian 重算，split 仍为 `p_split=6`。
- **原生 HOL 84/84、独立 ifloat 84/84**，但 **C++ 仅 12 PASS/72 OPEN**，不是双实现全闭。
- **Lean 尚未启动**：`data/lean_window.json` 和本 lane 的合同均不是 Lean 证明，RC/error/axioms 均为 `null`。
- **覆盖仅 outer58**：其余 69 outer 与 HOL 总根盒到 Lean 外包盒的六薄壳仍未覆盖。
- **不能直接量产**：通用 `diff2c/second_bounded`、完整 21 项全盒 Hessian、IF200/右结合求和及正式 pp 的 Lean 闭包仍缺。

## 2. 交付文件

工作区：`/tmp/c2-outer58-lean-prep-w1/`。快照：`~/c17_backup/lane_snapshots/c2-outer58-lean-prep-w1/`。

| 文件 | 用途 |
|---|---|
| `START.md` | 派单、恢复点、只读输入与 zero-Lean 边界 |
| `data/statement_bridge.json` | `c2_mfuna` 与 prep 负式恒等桥规格：定义、负号、x=y²、lmfun、精确盒、包含和全部侧条件 |
| `data/event_schema.json` | 全部 418 原事件、167 节点、path/split/axis/pp/domain/f/df/ddf/upper/lower、逐事件 hash 与 Lean 数据形状 |
| `data/theorem_requirements.tsv` | 100 行闭包需求的 TSV 版 |
| `data/theorem_requirements.json` | 同一 100 行需求，含 21 个 Hessian 槽、readiness、非替代项和验收条件 |
| `data/one_leaf_contract.json` | 首叶 `LLLLLLLLL` 的最小接口：陈述、真实输入、桥、内核算术、独立重放、RC/error/标准三、全 84/83 覆盖 |
| `scripts/build_data.py` | 从只读验收快照和 100 行定理图生成机器数据 |
| `scripts/verify_delivery.py` | 独立逐项验证器，含首叶精确 IF200 重放 |
| `scripts/ifloat200.py` | 已验收 `hol_ifloat.py` 的复制件，保留 base-200 整数舍入和右结合 |
| `scripts/make_checksums.py` | 生成/只读校验 `SHA256SUMS` |
| `logs/build_data.json` | 生成器摘要与 `LEAN_NOT_READY` 状态 |
| `logs/build_data.stdout` / `.stderr` | 生成器最终输出 |
| `logs/verification.json` | 逐项 PASS 的静态验证报告 |
| `logs/verify_delivery.stdout` / `.stderr` | 验证器最终输出 |
| `Evidence.md` | 证据链、精确分支/盒/pp 区别、闭包和未决项 |
| `DELIVERY.md` | 本交付说明 |
| `SHA256SUMS` | 全部交付文件的 SHA-256（不含自身） |

## 3. 单叶接口关键结果

首叶 `LLLLLLLLL` 的正式 pp=3，搜索/独立重放 pp=6。独立重算：

```text
second_error = 0.032392051852515626
upper        = -0.0062586188518593752 < 0
lower        = -0.072665054773140628
```

三项与原生 IF200 精确一致。它只验证首叶接口，不能代替整个 outer58。全 outer 必须另完成 84 个唯一 pass 和 83 个普通 glue 的 Lean 递归覆盖；不预设 cell/leaf/4× 门槛。

## 4. 静态验证与结果

已实际运行且通过：

```bash
cd /tmp/c2-outer58-lean-prep-w1
PYTHONDONTWRITEBYTECODE=1 python3 scripts/build_data.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/verify_delivery.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py --check
PYTHONDONTWRITEBYTECODE=1 python3 scripts/make_checksums.py \
  --root ~/c17_backup/lane_snapshots/c2-outer58-lean-prep-w1 --check
```

结果：`logs/verification.json: status=PASS_LEAN_NOT_READY`。

- 418 事件 raw/canonical hash、167 节点 canonical hash/formal pp 全部一致。
- 搜索/正式/独立重放/C++/Lean 五层严格分开；C++ 12/72 未写成全闭。
- outer58 六个精确仿射端点、outer/root/Lean 盒包含与六薄壳逐项一致。
- lmfun 分支明确为全盒 `y_i≤2h0` 使用 `gcy_low`；**没有把 y1 的 `2h0` 上界误写成 `2hminus`**。
- 100 行 TSV/JSON 逐列一致，21 个 Hessian 槽及索引、右结合求和和 glue/domain subset 合同通过。
- 首叶原始数据、正式 pp=3、24 个精确有理端点/半径、9 个祖先 glue 和独立重放通过。
- 27 个当前来源 hash 全部匹配。
- 工作区与快照的 SHA-256 均通过；零 `.lean`、零 olean、零 `patch.diff`、零 symlink。

## 5. 后续 Lean 窗口的直接消费顺序

1. 先实现 `statement_bridge` 与通用 `diff2c/second_bounded`、21 项 Hessian、IF200/右结合/pp 的 Lean 闭包。
2. 只按 `one_leaf_contract` 做首叶接口：正式 pp=3 重新构造 Taylor，要求单文件 `RC=0`、`error_count=0`、`#print axioms=[propext, Classical.choice, Quot.sound]`。
3. 首叶通过后才按真实 84/83 树逐叶/逐 glue 验收，不能由首叶推断 outer。
4. outer58 完成后，其余 69 outer 和六薄壳仍须分别闭合；在此之前不得声明全 c2 或顶层 −1。

## 6. 边界与未决项

- `one_leaf_contract` 是接口规格，不是 Lean 定理；RC/error/axioms 均为 `null`，状态保持 `LEAN_NOT_READY`。
- `statement_bridge` 中 direct vol4f→gcy 形式、`-8mm1` 常数等式、delta 正性、盒包含和完整 x/y Hessian 桥均保留为显式未证适配步，未写伪等价。
- 不把一阶 `TaylorM.Valid`、单变量凹桥、旧 IA/N·D、Rule P/BaseC 或 C++ 12/72 当作联合 Taylor 替代。
- 不新增 axiom/sorry/admit/native_decide，不改 certtm/Mono*/D 层/585，不接 Assembly，不预支顶层 −1。
- 主仓 tracked、`.lake`、`reference/` 未写；未 apply/commit/push；未派 subagent；未设置超时；未跑全树/八根/HOL rerun/Bernstein/数值农场。
- 零 Lean 新声明，因此 `#print axioms` 为 **N/A**，不是公理验收。
