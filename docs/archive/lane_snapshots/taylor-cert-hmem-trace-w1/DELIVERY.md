# DELIVERY — `taylor-cert-hmem-trace-w1`（TaylorCert 全箱包含 trace 检查器）

> 车道 `taylor-cert-hmem-trace-w1`（2026-12-02；Lean 4.32.2，单 lean，无子 agent）。
> 工作目录 `/tmp/taylor-cert-hmem-trace-w1/`；快照
> `~/c17_backup/lane_snapshots/taylor-cert-hmem-trace-w1/`。
> **主仓 tracked 零改动**；未跑 `lake build` / `auto_gate.sh` / 地图仪器；
> 零新增 `axiom` / `sorry` / `admit` / `native_decide`；不接 `Final`、不动根面。
> 池：主仓 `.lake/build/lib/lean/Kepler` 的 APFS 克隆（`cp -Rc`，0 symlink），
> 单文件 `-o` 岛编译。

---

## §0 判词

**`ValidA.h_mem` 的证书化通道已落成（标量 trace 版）：** `Trace n` = 表达式
DAG（`const/coord/add/sub/mul/neg/inv/sqrt/atan`）+ 每节点输出 `QI`，
`traceCheck B t` 逐节点核 **O(节点) 条局部有理不等式**，**不重放整个命题**、
不信任生成器；`traceCheck_sound` / `traceCheck_node_sound` 给出

```
∀ x ∈ B.toSet, (t.ivs.getD k izero).toQI.mem (SemAt t k x)   -- 每个节点 k
```

**标准三、零 `sorryAx`**（17 条审计）。`h_mem_of_traces`（每入口一条 trace）与
`h_mem_of_shared_trace`（一条 trace 多根，6D 下 21 个 Hessian 入口共享子 DAG）
把 `ValidA.h_mem` 从 trace 实例化；`validA_of_traces` 直接接已落库
`tmCheckA_sound`（`56311c8e9` 的陈述/证明体零改动）。

**端到端正控**：`f x = x³+1` on `[1/2,1]`，Hessian `6x` 由 3 节点 trace
（`coord → ·6`）全箱包络 `[3,6]`；`pilValid : ValidA`、`pilCheck : tmCheckA = true`、
`pilSound : ∀ x ∈ box, 0 < x³+1`——**全部标准三**，且 `h_mem` **不消费任何既有
`e_mem`**（本模块不 import `PilotC549`/`C549NLI0`）。

**负控**：13 条 `traceCheck = false` 结构性拒绝（输出收窄/端点反/子索引越界/
自引用环/arity 1/arity 3/跳号子索引/sqrt 负下端点/sqrt 上界平方不足/inv 跨零/
伪造 const 输出/root 越界/coord 窄于箱切片）+ 1 条「根区间不含声称 `H_int`」
mismatch 证 + 1 条语义拒绝（「一致收窄 `H_int` + 同步改 slack」：`tmCheckA = true` 但 `¬ ValidA`，
真值域 `6x on [1/2,1] = [3,6]`，在 `x=1` 处否掉 `[2,5]`）。

**成本（91 节点 6D synthetic）**：`traceCheck` 一条 `decide`，**type checking
425 ms / tactic 353 ms**（增量 ≈0.78 s），RSS 5.92 GB，olean 883 KB；冷 wall
4.79 s 中 import 2.85 s。**C549 93 节点 A/B = BLOCKED**（缺口精确定位，§6）：
没有车道发射过每节点区间；C549 是 21 通道 Jet DAG，本 lane 的标量 trace 只覆盖
v 通道；`dMul(wq)`/atan 紧界与本 checker 规则不同类。

---

## §1 对象与依据

- 任务：把 `ValidA.h_mem`（`Affine.lean:133`
  `∀x∈[lo,hi], ∂²_{j,i}f(x) ∈ H_int[i,j]`，HOL `second_bounded`
  `multivariate_taylor.vhl:2407-2410`）变成**内核可检的有限算术证书**。
- 设计目标（任务书）：证书 = 表达式 DAG + 每节点输出区间 + 局部规则；
  checker 只核 O(节点) 条局部有理不等式；生成器不受信。
- 借鉴：`56311c8e9` 的 `Expr.eval_sound`（树形精确区间求值）、
  `SPEC_NOTE.md` §B.3(a)「重放 ∂²f 的符号表达式 DAG，在箱上做区间求值」。
  **本 lane 的新点** = DAG 带索引（共享子表达式/多根）、每节点证书区间 +
  局部可核规则（inv/sqrt/atan 不再是「精确重算」而是**自验证的局部不等式**）。
- 不改已落库模块：`Trace*.lean` 全部纯新增；`Affine.lean`/`Check.lean`/`Data.lean`
  的陈述与证明体零改动。

## §2 数据模型（`Trace.lean`）

```lean
inductive Op (n) | const (q : QR) | coord (i : Fin n)
                 | add | sub | mul | neg | inv | sqrt | atan
structure Node (n) where
  op   : Op n
  kids : List Nat     -- 子节点索引，必须全部 < 本节点位置（结构性无环）
  out  : QI           -- 证书声明的输出区间
structure Trace (n) where
  nodes : List (Node n)   -- 求值顺序 = 证书顺序
  root  : Nat             -- 根索引（traceCheck 核 root < nodes.length）
```

- **语义** `Node.sem σ pre`（`pre` = 前序节点的实值列表）：
  `const ↦ q.toQ`、`coord i ↦ σ i`、二元/一元按实运算；
  `evalFrom σ pre ns` 左到右折叠；`SemAt t k x = (evalFrom x [] t.nodes).getD k 0`。
- `coverage`：`coord i` 的 `out` 必须**覆盖箱切片** `[B.lo i, B.hi i]`
  （`out ⊇ box`，不是相等）；这就是 `traceCheck` 需要 `Box` 参数的原因。
- **无「局部提示」字段**：本 op 集的每条规则都是**自验证**的
  （精确有理四则 / 端点平方 / 有理 atan 界），没有需要信任的数值提示；
  故意不加未核字段。若未来加 `exp/sin` 等 series 节点，再引入
  「series 系数 + 局部有理核验」的 hint（不改变现有 soundness）。

## §3 检查器与规则（`Trace.lean` + `TraceSound.lean`）

`traceCheck B t = decide (root < nodes.length) && traceCheckNodes B [] t.nodes`

`traceCheckNodes` 对第 k 个节点（`bound = qpre.length = k`）核：

1. `kids.length = op.arity`（显式，**arity 不符即拒**）；
2. `kidOk`：每个 `kid < k`（**越界 / 前向 / 自引用 / 环全部拒**）；
3. `coreCheck` 的局部规则（`out` 记为 `O`、子证书区间 `J₁,J₂`）：

| op | 局部规则（全部精确有理比较） | soundness 引理 |
|---|---|---|
| `const q` | `O.lo ≤ q ≤ O.hi` | 点包含 |
| `coord i` | `O.lo ≤ B.lo i ∧ B.hi i ≤ O.hi` | 箱切片 |
| `add/sub/mul` | `O ⊇ J₁.add/sub/mul J₂`（精确 hull） | `QInterval.mem_add/sub/mul` |
| `neg` | `O ⊇ J₁.neg` | `QInterval.mem_neg` |
| `inv` | `(0 < J₁.lo ∨ J₁.hi < 0) ∧ O ⊇ J₁.inv` | `QInterval.mem_inv` |
| `sqrt` | `0 ≤ J₁.lo` ∧ (`O.lo ≤ 0 ∨ O.lo² ≤ J₁.lo`) ∧ `0 ≤ O.hi` ∧ `J₁.hi ≤ O.hi²` | `sqrt_local`（单调 + 端点平方，`Real.le_sqrt'`/`sqrt_le_left`） |
| `atan` | `O.lo ≤ atanLo(J₁.lo) ∧ atanHi(J₁.hi) ≤ O.hi` | `atan_local` + `TraceAtan` |

- `atanLo/atanHi`（`TraceAtan.lean`）：
  `atanLo x = min x (x − x³/3)`、`atanHi x = max x (x − x³/3)`，
  证明 `min x (x−x³/3) ≤ arctan x ≤ max x (x−x³/3)` 对**所有实数**成立
  （`monotoneOn_of_deriv_nonneg` + `convex_Ici`；不依赖池中缺失的
  `Real.arctan_le_self`）。
- **soundness 组合**：`nodeCheck_sound`（给定子值在子证书区间内 ⇒ 本节点值在
  `out` 内）由 `Forall₂` 归纳成 `traceCheckNodes_sound`；再抽任意节点索引：

```lean
traceCheck_node_sound : traceCheck B t = true →
  ∀ x ∈ B.toSet, ∀ k < t.nodes.length,
    (t.ivs.getD k izero).toQI.mem (SemAt t k x)
traceCheck_sound : traceCheck B t = true →
  ∀ x ∈ B.toSet, t.rootOut.toQI.mem (SemAt t t.root x)
```

  证明只做结构归纳 + 上述逐 op 局部引理；**没有全局 `decide` 重放语义**，
  `decide` 只出现在测试证的 `traceCheck = true` 上（91 节点实测 425 ms）。

## §4 从 trace 到 `ValidA.h_mem`（`TraceHmem.lean`）

```lean
h_mem_of_traces : (∀ i j (hij : j ≤ i), ∃ t, traceCheck B t = true ∧
      t.rootOut = H i j ∧ ∀ x ∈ B.toSet, SemAt t t.root x = partial2 j i f x) →
    ∀ x ∈ B.toSet, ∀ i j (hij : j ≤ i), (H i j).toQI.mem (partial2 j i f x)

h_mem_of_shared_trace : 一条 trace t + 每入口一个根索引 roots i j
    → 同上（6D 下 21 个入口共享同一 DAG 的子表达式）

validA_of_traces : f_mem → g_mem → diff2c → (trace 事实) → ValidA f B d
```

- **21 条的复用/共享**：`h_mem_of_shared_trace` 让每个 `(i,j)` 选
  `roots i j`；一条 trace 的中间节点（公共子表达式）只核一次，根区间按索引取。
  共享的经济性 = DAG 长度而非 21×单入口长度；负控/正控里 `mul [2,2]`
  （同一子节点用两次）与 91 节点链已实测。
- **唯一的非算术桥**：`SemAt t root x = ∂²_{j,i} f x`（生成器/形式化侧的
  解析事实）。本 checker **不声称**它；对 f 由 DAG 给出的情形，它可由
  「符号微分 DAG + 局部 `HasDerivAt` 规则」一次性证明（`∂ Sem = Sem ∂`），
  不属于本 lane 的标量 checker。
- **端到端正控**（`f = x³+1`, `[1/2,1]`, Hessian `6x`）：
  `trace6x = [coord 0 |→ [1/2,1]; const 6 |→ [6,6]; mul [0,1] |→ [3,6]]`，
  `trace6x_check : traceCheck pilBox trace6x = true`（`decide`），
  `partial2_cube1 : ∂²f = 6x`（`HasFDerivAt` 手证），
  `pilValid : ValidA`、`pilCheck : tmCheckA = true`、
  `pilSound : ∀ x ∈ pilBox.toSet, 0 < x³+1`（`tmCheckA_sound`）。
- **语义负控**：`pilDataNarrow.Hint = [2,5]`（真值域 `[3,6]`）：
  `narrowCheck : tmCheckA = true`（数据检查/`slack` 同步收窄后仍过）、
  `narrowNotValid : ¬ ValidA`（`x=1` 处 `6 ∉ [2,5]`）；
  `narrowRootMismatch : trace6x.rootOut ≠ [2,5]`（**根区间不含声称的 `H_int`
  时 recipe 前提直接不成立**）。

## §5 成本（本机实测）

见 `Evidence.md` §E.3–E.4。要点：

| 项 | 数值 |
|---|---|
| 6 模块总行数 | 1,434（TraceAtan 199 / Trace 264 / TraceSound 224 / TraceHmem 261 / TraceNeg 244 / TraceScale 242） |
| 91 节点 trace `decide` | **type checking 425 ms**，tactic 353 ms |
| 91 节点模块 | wall 4.79 s（import 2.85 s），RSS 5.92 GB，olean 883 KB |
| 3 节点集成模块 `TraceHmem` | wall 8.11 s（`Affine` import 2.79 s），type checking 72.4 ms，olean 1.22 MB |
| 目标 | ≤4.3 s/叶（3× OXLZLEZ 3.606 s） |

**判读**：增量成本 ≈0.78 s/91 节点，对 4.3 s 有 ~5.5× 余量；冷 wall 4.79 s
含共享 import，**不把它当每叶成本**（批量验证时 import 摊销）。91 节点 `decide`
需要 `maxRecDepth ≥ 2000`（默认 1000 触发内核递归深度；实测 2000/4000/8000
均 RC=0，落库版 8000 留余量）——这是 elaboration 限制，不是信任面改变。

## §6 C549 93 节点 A/B：BLOCKED（缺口定位，不伪造）

- C549 的 DAG 是 `c549Cert.nodes : List (NNode 6)`（93 节点，op 码
  `0 const / 1 coord / 2 add / 3 sub / 4 mul(wq) / 5 inv(wq) / 6 sqrt(p0..p3) /
  7 lit Jet / 8,9 matan / 10 atan / 11 atan-wide`）。
- **没有车道发射过每节点输出区间**：`Fold (evalStep c549Cert)` 在 Lean 里
  *算出* `List (Jet 6)`，但证书必须*携带*区间（生成器不受信）；把 fold 输出
  反写成字面量再让 checker 核它 = fold 自证 fold（循环）。本 lane 拒绝这样做。
- C549 是 **Jet（v/∇/Hessian，21 通道）** DAG；本 lane 的 `Trace` 是**标量**
  表达式 DAG，只能覆盖 v 通道。e 通道需要**21 分量 trace 类型** + kit 的
  `dMul/dInv/dSqrt/dAtan` 逐通道规则（另一类对象）。
- 运算符语义不同类：`dMul cert.wq` 是**宽度加权**乘法（不是 `QI.mul` 四角）；
  `dInv/dSqrt/dAtan` 带 `dInvOK/dSqrtOK/dMatanOK` 守卫与参数区间。
- **atan 规则保守度**：本 lane 的 `x−x³/3 ≤ atan x ≤ x`（误差 ≤ x³/3）是 sound
  但**比 kit 的 series 区间松**；更紧的合法证书会被本规则**拒绝**（不完备，
  非不 sound）。生产接线需要更紧的有理界（series 证书 + 局部有理核验），
  否则会拖宽 `H_int`。
- ⇒ C549 A/B **UNRESOLVED**；成本主测量用 91 节点 synthetic（§5）。
  **独立性声明**：本 lane 的 `h_mem` 路线不 import `PilotC549`/`C549NLI0`，
  **不消费 `r.J.e_mem`**；`fold_sound` 链接成本 = 0（未链接）。
  若下一车道要接 C549：需要 (a) 发射每节点 21 通道区间表，(b) 21 分量
  trace 类型 + kit 规则，(c) 更紧 atan 界；`fold_sound` 是通用 AD 健全性
  定理（不是叶的 `e_mem`），可作语义桥。

## §7 生成器 → trace 的映射（字段/索引/舍入口径）

- **节点顺序**：任意拓扑序；`kids` 用 0-based 全局索引，必须 `< 本节点位置`
  （= 证书数组下标）；根用 `Trace.root`。
- **字段**：`op`（8 个构造子）、`kids : List Nat`、`out : QI`（`lo`/`hi` 两个
  `QR = n/(d+1)`）。`QI` 端点即精确有理数；**本 checker 不做区间舍入**，
  生成器若从浮点来，必须自己外向舍入到 `QR`（`lo` 向下、`hi` 向上），
  再让 checker 核包含。`pp`/base-200 元数据不在本模块（格式缺口同
  `taylor-cert-checker-w1` G1）。
- **叶子**：`coord i` 的 `out` 必须是箱切片的**外包围**（允许更宽，不允许更窄）；
  `const q` 的 `out` 必须含 `q`。
- **局部规则自查**（生成器侧即可预检，checker 侧必核）：
  `add/sub/mul/neg` 用精确四角 hull；`inv` 要求分母区间同号；
  `sqrt` 用端点平方（生成器选 `a ≤ √l` 的**有理** `a`，如 `a = floor_rat(√l)`）；
  `atan` 用 `min/max(x, x−x³/3)`。
- **Hessian 入口**：`H_int i j := t.rootOut`（`roots i j`）；**同一 trace 可服务
  多个入口**（`h_mem_of_shared_trace`）。`ValidA.Hint` 满矩阵存储时只读
  `j ≤ i`（`Jet.eL`），上三角是死字段（与 `56311c8e9` 同口径）。

## §8 缺口 / UNRESOLVED

1. **C549 A/B**（§6）：BLOCKED；需要生成器发射 21 通道每节点区间 + 21 分量
   trace 类型 + kit 规则 + 更紧 atan 界。本 lane 只有 toy 与 91 节点 synthetic。
2. **atan 紧度**：本 lane 的三次界 sound 但松（误差 ≤ x³/3）；生产需要
   series 级有理包围。这是**已知保守**，不是伪造。
3. **符号微分桥**：`SemAt t root = ∂²_{j,i}f` 未在本 lane 实现（需要
   「DAG → ∂²f DAG」的符号微分 + 局部 `HasDerivDerivAt` 归纳）；本 lane 的
   toy 用手证导数桥，C549 侧标 UNRESOLVED。
4. **`maxRecDepth`**：91 节点 `decide` 需 ≥2000（默认 1000 不够）；更大 DAG
   （如 200+ 节点）需要重测，可能要考虑分段检查或提高上限（仍是 elaboration 限制）。
5. **每叶字节/JSON 发射**：本 lane 未物化 wire 格式（沿用
   `taylor-cert-format-bench-w1` 的 582 B/叶 packed 口径，trace 节点数另计）。

## §9 合规

- `patch.diff`：纯新增 6 文件 / 1,434 行；`b/lean/Kepler/Text/TaylorCert/*.lean`；
  对 HEAD `605bfdf26` `git apply --check` **PASS**。
- 主仓 `git status --porcelain` = 0；快照 0 symlink；未跑 `lake build` /
  `auto_gate.sh` / 地图仪器；单 lean、`nice -n 19`、`guard_wait` 门控。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；17 条审计全部
  `[propext, Classical.choice, Quot.sound]`（或子集），零 `sorryAx`。
- 不改已落库模块的陈述/证明体；不接 `Final`、不动根面。
