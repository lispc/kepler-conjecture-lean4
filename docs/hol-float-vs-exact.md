# HOL 浮点区间 vs 我方精确有理 — 为什么他们能用浮点、sound 吗、我们贵在哪

> **LIVE**（2026-12-07 创建）：技术说明，回答「HOL 每叶价比我们便宜几十倍且用浮点，为什么它是 sound 的、
> 我们能不能照做」。**实时数字以 [`priority-queue.md`](priority-queue.md) 与各快照 `REPORT` 为准**；
> 本文只钉机制与判词，数字带快照/日期引用。证据出处集中在 §1.3；**逐行桥接细节标 UNRESOLVED 的
> 由 `t11-ixpotpa-gap-w1` 考古车道补钉**（其 S1 已把 `formal_ineqs/arith/` 纳入范围）。
> 相关：[`hol-parity-gate.md`](hol-parity-gate.md)（§7.3 带宽章程）、
> [`nli-hol-upgrade.md`](nli-hol-upgrade.md)（HOL NLI 整体复核）、[`architecture.md`](architecture.md)（信任模型）。

## 1. 结论（先给答案）

1. **HOL 的浮点不是"近似"，是"算得快的严格区间端点"。** Flyspeck 形式侧的每个数都落在 `:real` 上，
   浮点被定义成**精确的二进有理数**（dyadic）；区间运算是**定向舍入的严格 enclosure**。
   「浮点不精确」在这里不构成信任漏洞——不精确的是十进制抄写，不是命题。
2. **Sound 的信任结构是两级**：非正式侧用 OCaml/C++ 浮点做**搜索与证书构造**（快）；
   正式侧 HOL Light 里，每个区间/浮点运算有**已证定理**背书（`float_theory.hl` 的
   `float_num`/`FLOAT_*` 引理族 + `interval_arith.hl` 的 `APPROX_INTERVAL` 等）。
   最终定理信任 = 标准 HOL 逻辑 + 已证定理，**零条浮点信任公理**。
3. **我们贵几十倍不是因为"我们傻"**：我们的 verify 侧在 Lean kernel 里用精确有理（bignum）
   **把整棵 jet DAG 重算一遍**，每步 O(bits) 且分子沿 DAG 膨胀；HOL 的运行时浮点每步一次硬件指令。
   实测锚：HOL `2_2_2` batch3 **0.7423 s/叶**、`n1_i30` **3.782 s/叶**（`ox-shared-terminal-parity-w1`；
   见 pq 与快照）；我方精确有理分类锚 **9.55–12.4 s/叶**、packed K 主叶 ~3.8 s→3.3 s
   （`t11-222-perfopt2-w1`，2026-12-07）——**算术类差是带宽的主因，叶数差是次因**（QITNPEA1
   PARITY CARD 同结论：叶数比 1.18–1.23×，每叶价差 4–9×）。
4. **我们其实已经是同构结构**（离线搜索 + kernel 精确重查），贵在 verify 侧。
   追平浮点优势只有三条路：**(a) 复刻"已证浮点层"**（大工程、Mathlib 现无可用的已证 IEEE 舍入区间库，
   Lean core `Float` 走 libc FFI = 新信任类别、按 AGENTS 禁令须用户明批且不建议）；
   **(b) 继续压薄 kernel 要重查的证书**（RT/CT、K 模块、guards、srccompact——已从 4.36× 到
   3.45–3.50×，收益递减）；**(c) 外部算 + 地面事实准入**（585 `native_decide` 基座同思想，禁令不再添加）。
5. **对 §7.3 的直接含义**：GLF **R-a（TM 全重放 = 抄 HOL 的算法）判死**是因为我方 TM 检查的
   每叶算术价贵几十倍，不是算法抄错了；R-b（我方 packed plain 路线）反而是**不抄 HOL** 的
   WITHIN 路线。结构性差异应记 `STRUCTURAL-DIFF`，可复算下界 = 每叶 op 数 × 每 op 价差，
   而不是把它当工程债。

## 2. HOL 侧机制（文件级证据）

### 2.1 形式侧：一切命题在 `:real` 上

- `reference/flyspeck/formal_ineqs/arith/interval_arith.hl:15`：
  ```text
  interval_arith (x:real) (lo, hi) <=> lo <= x /\ x <= hi
  ```
  区间是 `(lo, hi)` 一对实数；**所有引理的陈述都是实分析命题**（`:37` `APPROX_INTERVAL`：
  `(a <= lo /\ hi <= b) /\ interval_arith x (lo,hi) ==> interval_arith x (a,b)`；
  `:41` `INTERVAL_NEG` 等）。
- `reference/flyspeck/formal_ineqs/arith/float_theory.hl:28-29`：
  ```text
  float_num s n e = (if s then (-- &1) else &1) * &(num_exp n e) / &(num_exp 1 min_exp)
  let float = new_definition float_tm
  ```
  **形式化的浮点就是精确二进有理数**（符号 × n × 2^e / 2^min_exp）。`FLOAT_NEG/FLOAT_ABS/
  FLOAT_EQ_0/FLOAT_INTERVAL_FT_IMP_0` 等是**关于实数/有理数的定理**，不是浮点公理。
- `reference/flyspeck/formal_ineqs/arith/eval_interval.hl:1-16`：形式化区间求值模块，
  连 exp/log/atn/asn/cos/sin/matan 的区间求值都有专门模块（`trig/*_eval.hl`）。
- `reference/flyspeck/formal_ineqs/verifier/m_verifier_main.hl:1-15`：正式验证主函数，
  组合 `M_verifier` + `m_taylor` + `informal_search` 的产物。

### 2.2 非形式侧与运行时

- `reference/flyspeck/formal_ineqs/informal/`（`informal_float.hl`、`informal_interval.hl`、
  `informal_eval_interval.hl`、`informal_search.hl`）：OCaml 浮点区间引擎，负责搜索/剪枝/证书构造。
- `reference/flyspeck/informal_code/interval_code/`（C++ `lineInterval_inline.h` 等）：
  更快的浮点区间实现，供量产使用。

### 2.3 桥（soundness 的来源）

**每个运行时区间运算的结果都被一条已证引理覆盖**：形式侧证明的骨架是
「`x ∈ [lo,hi]`（`interval_arith`）∧ `[lo,hi] ⊆ [a,b]`（已证单调/稠密引理）
⇒ `x ∈ [a,b]`」的链式实例化；浮点运行时只负责把 `lo,hi` 这对**二进有理端点**算出来。
定向舍入保证 `[lo,hi]` 真包含精确值——端点向两侧各让一步，让出去的量本身就是有理数。
因此：**假声明会在 kernel 里 FAIL，浮点只影响"算得快不快"，不影响"对不对"**。

> **UNRESOLVED（待钉）**：OCaml 运行时浮点与 `float_theory.hl` 形式语义之间的逐行桥接
> （`informal_float.ml` ↔ `FLOAT_*` 引理的具体对应、舍入模式控制的实现位置）本文件未逐行核实；
> `t11-ixpotpa-gap-w1` 的 S1 HOL 考古已把 `formal_ineqs/arith/` 纳入范围，产出后在此补引用。

## 3. 我方为什么贵几十倍（机制对比）

| 维度 | HOL Flyspeck | 我方（Lean） |
|---|---|---|
| 数表示 | `:real` 命题 + 浮点 endpoint（二进有理） | 精确有理（`Nat`/bignum 比值），全程无舍入 |
| 每步成本 | ~1 硬件指令（含定向舍入） | O(bits)，分子沿 DAG 膨胀，kernel 对象 churn |
| 每叶工作 | 证书压缩后的端点计算（区间实例化） | 整棵 jet DAG 精确重算（`checkNLI6`/packed K 路径） |
| 运行时环境 | OCaml/C++ 原生代码 | Lean kernel 内解释执行 `Decidable`/`decide` |
| 搜索/证书构造 | 与验证同系统、直接复用 | 离线（Python/精确区间）产出，kernel 只重查 |

代价拆解（`t11-222-perfopt2-w1`，2026-12-07，数字见 pq）：主叶 kernel 3.8 s 级里
乘积/膨胀/tag 分派各占可观份额；`dMul`-常量退化真证后主叶 −10.5%、c135 −25.4%；
剩余大头是**精确算术本身**——这不是"再优化一轮 checker"能消掉的量级，而是表示差。

## 4. 三条追平路线（与各自的前提）

### (a) 复刻"已证浮点层"
- 内容：在 Lean/Mathlib 里形式化 IEEE 浮点语义 + 定向舍入，证明区间运算 sound
  （Harrison 在 HOL Light 的路线的 Lean 版），然后 verify 侧改用浮点区间端点。
- 前提/现状：**Mathlib 目前没有可用的"已证 IEEE 舍入"区间库**；Lean core `Float`
  是 libc FFI——直接拿它当 kernel 判据 = **信任搬运**，属新信任类别，按 AGENTS §2 禁令
  须用户明批，且不建议（等于把 Harrison 的大工程重做一遍再赌实现）。
- 判词：**大工程，非当前收益点**；若立项需 §7.3 级卡片 + 明确它替代哪一段 verify 成本。

### (b) 压薄 kernel 重查的证书（现役）
- 内容：不改数表示，改"kernel 必须重查什么"——RT/CT 共享终端、K 模块常量分派、
  guards、srccompact 行数压缩。
- 实测：W3 端到端 4.36× → perfopt 4.13× → perfopt2 全栈投影 **3.45–3.50×**
  （`t11-222-perfopt2-w1`，2026-12-07）；≤3× 未达且当前方法下无已知 sound 杠杆
  （`dxp` S2 NO-GO：其成本是 kernel 对 `taylorLB`/证书算术的归约，不是 elaboration）。
- 判词：**收益递减但诚实**——剩下的每 0.1× 都要实测证明，不能再凭空估。

### (c) 外部算 + 地面事实准入
- 585 条 `native_decide` 基座即是此思想的历史形态（外部算好、地面事实进 manifest）。
- 按 AGENTS §1/§2：**是信任基座不是违例，但也不许再添**。不作为新路线。

## 5. 与带宽章程（§7.3）的接口

- **结构性差异应记 `STRUCTURAL-DIFF`**：浮点 endpoint vs 精确有理的每叶算术差是表示差，
  可复算下界 = 每叶 op 数 × 每 op 价差；它只豁免自己那一维（D5 计算成本），不豁免叶数/源码/产物。
- **对照实例**：QITNPEA1 卡（`t11-qitnpea1-covergap-w1`，2026-12-07）——叶数比 1.18–1.23×
  仅次因，D5 OVER-BAND 主因即每叶算术类差（HOL 浮点 ≈1.4–3.1 s vs 我方精确有理最优 9.55–12.4 s）；
  GLF R-a 判死同理（`t11-glfvcvk4-scout-w1`：TM 全重放 28–38×）。
- **推论**：凡"抄 HOL 算法 = 复刻其浮点运算结构"的路线（GLF R-a 类），在我方精确表示下
  天然 OVER-BAND；此时正确动作是**换证书结构（R-b/R-c）而不是换数学**。

## 6. 证据索引

- 形式侧：`reference/flyspeck/formal_ineqs/arith/interval_arith.hl:15,37,41`；
  `arith/float_theory.hl:28-29`；`arith/eval_interval.hl:1-16`；`verifier/m_verifier_main.hl:1-15`。
- 非形式侧：`reference/flyspeck/formal_ineqs/informal/`（`informal_float.hl` 等）；
  `reference/flyspeck/informal_code/interval_code/`。
- 实测锚：[`priority-queue.md`](priority-queue.md) GLF 行（R-a 28–38× / R-b 1.2–1.7×）、
  QITNPEA1 收线行（D5 主因）、`t11-222-perfopt2-w1` 行（3.45–3.50×）；
  快照 `ox-shared-terminal-parity-w1`（HOL 506 pass+505 glue、3.782 s/叶、pp=6）、
  `t11-755-shared-scout-w1`、`t11-qitnpea1-covergap-w1`、`t11-glfvcvk4-scout-w1`、
  `t11-222-perfopt2-w1`。
- 相关文档：[`hol-parity-gate.md`](hol-parity-gate.md)、[`nli-hol-upgrade.md`](nli-hol-upgrade.md)、
  [`architecture.md`](architecture.md)（信任模型）、[`handoff-2026-12-07.md`](handoff-2026-12-07.md)。
