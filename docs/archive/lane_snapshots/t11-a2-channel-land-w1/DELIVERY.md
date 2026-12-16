# DELIVERY — `t11-a2-channel-land-w1`

**判词：`T11-A2-LAND-BLOCKED`**（钉对象：`nliT11_7550003505_2_2_2` 的两个真实叶
— 407 节点 `certMain` 与 55 节点 `certC135` — 在 **已落库 A2 一阶 kit + 真实守卫 +
原盒不改** 下的闭合）。

- **Phase 0 = PASS**：A2 通道 10 文件已可从快照落到主仓（`git apply --check` 对开工
  HEAD `5321c3fb` PASS），全部模块内核编译 RC=0、`#print axioms` 标准三 / `[propext]`、
  零 `sorryAx`；词表缺口（tag-7 `a=2` / `sol0`）已用**加性扩展**补齐并通过内核。
- **Phase 1 = BLOCKED**：在真实守卫（`dInvOK A.V` / `dSqrtOK A.cv V1 && dSqrtOK A.V V2`
  / `oAtanOK`）与 **A2 重算的 sqrt 括号** 下，两个真实叶的 fold 全部走完（55/55、
  407/407，无守卫失败），但终端 `iaCheck = false`：
  `certC135` root `V.lo = -38.215741824288365`（真值 +78.2646929），
  `certMain` root `V.lo = -0.740000219729483`（真值 +1.2507）。两条 `= false`
  均由 `decide +kernel` 在内核判定（`PriceA2Probe.certC135Chk` / `certMainChk`）。
- **根因是通道结构，不是发射器/括号缺口**（§3 定量）。
- **ERRATA（必须记账）**：`t11-2_2_2-hol-baseline-w1` 与 `t11-2_2_2-a2-price-w1` 的
  “A2” 接受判据 `Jf.v.hi + Σw|Jf.g|` 用的是**中心梯度**且**丢掉了 Hessian 项 err/2**，
  **不是 sound 证书**（toy 反例见 §4）。因此 baseline 的 “3,580 叶 A2 闭合 = 1.0”
  与 price 的 “A2 叶 margin 严格负” 不能作为任何 sound 一阶证书的接受证据；
  “A2 通道落库后价成立” 的前提不成立。
- 可行替代（不需新信任）：已落库 `checkNLI6`（m_taylor，28 通道）在**同一盒**上
  已由 price 车道内核闭合（`mainCheck` 24.1 s / `c135Check` 1.92 s，`[propext]`）；
  sound m_taylor 树 = baseline 的 **8,530 叶**（不是 3,580）。

- 车道 `t11-a2-channel-land-w1`（Lean 4.32.2，**单 lean 串行**，未设超时）。
  工作目录 `/tmp/t11-a2-channel-land-w1/`；快照
  `~/c17_backup/lane_snapshots/t11-a2-channel-land-w1/`（**0 symlink**）。
  主仓 tracked **零改动**（`git status --porcelain` 空；HEAD `5321c3fb`）。
  零 `lake build` / `auto_gate.sh` / 地图仪器；零新增 `axiom/sorry/admit/native_decide`；
  陈述 / 定义 / FQN 未改（`T11DerivCert` 是新增命名空间）。
- 池：`lean/.lake/build/lib/lean` 的 APFS 克隆（`cp -Rc`，删 `shadow/` 后 0 symlink；
  `AlignP.olean` sha256 与主池逐字节相同 = 新鲜度锚
  `1809ece8…d4c0`）。

---

## §0 关键数字（本机实测，2026-12-05）

| 对象 | 节点 | fold | 真实守卫 | root `V.lo` | 真值（box 中心） | `iaCheck` |
|---|---:|---:|---|---:|---:|---|
| `certC135`（c135.lt100 叶） | 55 | 55/55 | 全过（无超越节点） | **−38.215741824288365** | +78.2646929466 | **false**（kernel） |
| `certMain`（main 叶，A2 括号） | 407 | 407/407 | 全过（6 inv / 15 sqrt / 3 atan） | **−0.740000219729483** | +1.2507 | **false**（kernel） |
| `certMain`（fleet 原括号） | 407 | 中断 | 首个 sqrt 守卫失败（预期） | — | — | false |
| `ToyTest`（正控 4 节点） | 4 | 4/4 | 全过 | > 0 | — | **true**（kernel） |
| `Leaf0A2v2`（149 节点锚） | 149 | 149/149 | 全过 | −0.346395477 | — | false（快照已知） |

- 结论：A2 通道**能**在 toy 上通过；在 2_2_2 的真实叶上即使括号按 A2 重算、
  守卫全过，终端仍不过。`certC135` 连一个超越节点都没有，失败完全来自
  一阶均值包络的宽度。

## §1 Phase 0（A2 通道落库）— PASS

1. **patch**：`patch.diff` = 10 个新文件、1,777 行、`a/lean/… b/lean/…`；
   对开工 HEAD `5321c3fb` `git apply --check` PASS。
   文件：`T11DerivCert/{IaKit,IaStep,IaOp,IaOp2,IaStep2,IaFold,Leaf0A2v2,Leaf0A2,
   ToyTest,SoundProbe}.lean`。
2. **内核编译**：6 个 kit 模块 + 4 个叶/探针模块全部 RC=0（单 lean，`nice -n 19`，
   `-R src`，岛协议 `lean -o <pool>/…olean`）；峰值 RSS ≤ 6.09 GB。
3. **公理面**（`#print axioms` 原文见 `Evidence.md` §E2）：
   - `meanValueN_upper/lower`、`mkMeanIFn`、`iaStep_sound`、`iaFold_sound`、
     `iaCheck_sound`、`ToyTest.toy_pos`、`Leaf0A2v2.soundProbe` =
     `[propext, Classical.choice, Quot.sound]`；
   - `ToyTest.hchk`、`Leaf0A2v2.iaCountB_eq`、`iaCheckFalse` = `[propext]`；
   - 全部日志 `grep sorryAx` = 0；源文件无 `axiom/sorry/admit/native_decide`（注释除外）。
4. **词表覆盖（发现并修复的缺口）**：755 main DAG 含 **tag-7 `a = 2`（`sol0`）**
   （`Price222Data.lean:311` 等，`sol0Lit`，2026-12-01 fleet 扩展），快照 `iaStep`
   只收 `a∈{0,1}` ⇒ 直接落库会在 sol0 节点早退 `none`。
   加性扩展（不改既有项）：
   - `IaOp.oSol0 : Spec := ⟨sol0V, sol0V, zeroP⟩`；
   - `IaOp2.sSol0`（`sol0Mem` 供成员性）；
   - `IaStep2.preIa` 收 `a=2`；`iaStep`/`iaSem`/`iaStep_sound` 增加 `a=2` 分支
     （`fStepS` 的 tag-7 语义：`a=0→π`、`a=2→sol0`、其它→`const1`）。
   内核验证：`certMain.nodes.all (preIa bx) = true`（407）与 `certC135`（55）均
   `decide +kernel` 通过（`PreIaProbe`）。
5. **正控**：`ToyTest.hchk : iaCheck = true` + `toy_pos`（标准三）；
   `SoundProbe.soundProbe` 在 149 节点叶上实例化 `iaFold_sound`（标准三）⇒ 证明管线非空。

## §2 Phase 1（真实叶）— BLOCKED，钉对象与首败

**做法**：`emit/a2_real.py` 逐式镜像落库 kit（`roundQI` 2⁻²⁵⁶、`dRad`、`meanV`、
`dSqrtOK`/`dInvOK`/`oAtanOK`、`atanValue`/`atanFirst`、`sqFirst`/`invFirst`），
对 price 车道的两个真实叶 DAG **按 A2 语义重算 sqrt 括号**（p0..p3，1e-12 外向），
其余盒 / 节点 / 常数逐字不动，然后：
- Python fold 全过 → 生成 `PriceA2Probe.lean`（407/55 节点 + 内核定理）；
- Lean 侧 `theorem certMainLenOK : … = 407 := by decide +kernel`（守卫全过）、
  `theorem certMainChk : iaCheck … = false := by decide +kernel`（终端失败）。
  `certC135` 同（55/55、false）。

**首败点**（终端，非守卫）：
- `certC135`：root `V = [-38.215741824288365, 194.74512771741954]`，需 `V.lo > 0`；
  真值 +78.2647，包络半径 ≈ 116.5 ⇒ 差 38.2。
- `certMain`：root `V = [-0.740000219729483, 3.2414514717319225]`，真值 +1.2507，
  包络半径 ≈ 2.0 ⇒ 差 0.74。
- fleet 原括号（不经 A2 重算）时 `certMain` 在第一个 sqrt 节点（83）被 `dSqrtOK`
  挡住——这是已知的“括号不对口”，本车道已按工单要求改为 A2 括号；守卫全过后
  **终端仍失败**，所以失败与括号无关。

## §3 根因（可复算）

A2 kit 的三通道语义是
`V = cv ± Σ wᵢ·|Pᵢ|`，而 `P` 的传播在乘法里用**已被均值半径膨胀的** `V`：
`oMul.P i = A.V·B.P i + B.V·A.P i`。这使 `Σw|P|` 沿 DAG **乘性放大**：
- `certC135`（纯代数、无超越）：真值 +78.26，kit 半径 116.5（1.49× 真值）；
- `certMain`：真值 +1.2507，kit 半径 2.0（1.60×）；
- 对照：price 引擎的 `Jf.g` 是**中心梯度**（`j_coord.v = const(cᵢ)`），
  其“A2”半径只有 0.13 / 0.09 —— 因为它没有把 `V` 带进乘积规则。
  **这也正是它 unsound 的原因**（§4）。

## §4 ERRATA — price/baseline 车道的 “A2” 判据不是 sound 证书

`t11-2_2_2-a2-price-w1/emit/a2_cell.py`（`bound='a2'`）与
`t11-2_2_2-hol-baseline-w1/repro/a2_cell.py` 的接受判据：

```
upper_i(box) = (Jf.v).hi + Σ_k w_k |(Jf.g)_k|          （无 err/2 项）
```

`Jf` 是**中心 jet**（`j_coord.v` 取 `ctx.y[i]`，`j_mul.g` 用 `A.v`），
即 `Jf.g` 是**中心梯度** `∇f(c)`，不是盒梯度。均值定理
`f(x) − f(c) = Σ (xᵢ−cᵢ)·∂ᵢf(ξ)` 需要 `ξ` 处的梯度，中心梯度必须配
Hessian 项 `½Σwᵢwⱼ|eᵢⱼ|` 才 sound；`a2_cell.py` 的 `a2` 分支恰好把
`err/2` 丢掉。**toy 反例**（同一引擎，可复算）：`f = x₁·x₂` on `[1,2]²`：

| 量 | 值 |
|---|---:|
| `Jf.v`（中心值） | 2.25 |
| `Jf.g`（中心梯度） | 1.5, 1.5 |
| price “A2” upper = `v.hi + Σw|g|` | **3.75 < 4 = 真最大值**（unsound） |
| sound m_taylor upper = `+err/2` | 4.0（= 真最大值） |
| sound 一阶（盒梯度）upper | 4.25 |

在 price 车道的 headline 叶 L1（cell 0 main，`DELIVERY.md §1`）上：
price A2 upper = −1.1245；“sound m_taylor” = −0.5337；
**sound 一阶（盒梯度）upper = +0.0774 > 0** ⇒ 该盒**不存在** sound 一阶证书。
所以 3,580 叶的“A2 树”不是任何 sound 一阶通道可接受的树；它之所以“通过”，
靠的正是被丢掉的 Hessian 项。

**受影响结论（需在 `docs/priority-queue.md §8` 记 ERRATA）**：
- baseline `T11-222-HOL-BASELINE.md` §0.4“A2 在 55 外盒上全部闭合（3,580 叶，
  coverage 1.0）”、D1 的 “3,580 pass”、D5 的 “3,580 × 2.31 s”；
- price `DELIVERY.md` 的“A2 叶 margin 严格负（最紧 −3.545e-4）”“A2 通道落库后价
  成立”、§3 的“A2 一阶（需先落库）2.786 h / 1.41×”。

**仍然成立**：两车道的**成本实测**（`iaStepRaw` fold 2.87 s / 0.270 s；`checkNLI6`
24.1 s / 1.92 s）与 m_taylor 的 8,530 叶计数（`err/2` 在内，sound）。

## §5 可行路线（交编排者/用户裁决）

1. **m_taylor / `checkNLI6`（已落库，零新信任）**：同两个真实叶已在原盒内核闭合
   （`mainCheck` 24.1 s / `c135Check` 1.92 s，`[propext]`）。sound m_taylor 树 =
   8,530 叶（baseline 实测计数）。叶价按 24.1 s（main）/1.92 s（c）估，总价约
   数十 CPU·h；D5 会显著 > 1.2×（price 车道对 3,580 叶已给 7.68×，对 8,530 叶更高）。
2. **若必须压价**：重新跑**sound 一阶**接受搜索（判据用盒梯度
   `v.hi + Σw(|g|+Σw|e|)`，或直接用落库 kit 的 `iaCheck`），叶数在同等盒上
   **不低于** m_taylor 叶数（toy 与 L1 都显示一阶更松），因此预期**没有**成本收益。
3. **不建议**：把 `iaStepRaw` / 放宽守卫入主仓；把 price/baseline 的 A2 数字当
   接受证据；在新通道 soundness 未定时继续量产叶。

## §6 交付物

| 文件 | 内容 |
|---|---|
| `DELIVERY.md` | 本文件 |
| `Evidence.md` | 命令 / `#print axioms` 原文 / root 值 / ERRATA 复算步骤 |
| `patch.diff` | 10 个新文件（kit 10 文件，含 sol0 加性扩展），对 `5321c3fb` apply-check PASS |
| `src/` | 10 个交付文件 + 5 个测量探针（`T11Price222/Price222Data.lean`、`T11DerivCert/PriceProbe.lean`、`PriceA2Probe.lean`、`PriceA2Eval.lean`、`PreIaProbe.lean`）；探针不入 patch |
| `emit/` | `a2_real.py`（kit 逐式镜像 + 真实守卫）、`emit_price_a2.py`（A2 括号重算 + Lean 探针生成）、`price_dags.json`（price 车道 4 个 DAG 的解析） |
| `logs/` | 全部 `.out` / `.time`（RC、RSS、`#print axioms`、`#eval` 输出） |
| `SHA256SUMS` | 逐文件 |

**未做**：3,580 叶量产、cover、`Nli.lean:3982` 接线（Phase 2）——Phase 1 的
soundness 前提未成立，按工单“先报告再决定是否继续”停在此处。
```
