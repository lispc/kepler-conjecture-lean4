# DELIVERY — `t11-checker-defix-w1`（A1：checker 中间 `VB/PB` round / 终端 `infl` 直传 pilot）

> 车道：`t11-checker-defix-w1`（A1，Lean 4.32.2，1 张 T11 代表叶，纯 pilot）。
> 对象：`Kepler.Text.TaylorSecond.NLI6.T11Pilot.Leaf0`（149 节点；mul 38 / add 54 / sub 29 /
> sqrt 6 / inv 4 / atan 3 / cst 7 / coord 6 / lit 2）。
> 工作目录 `/tmp/t11-checker-defix-w1/`；快照 `~/c17_backup/lane_snapshots/t11-checker-defix-w1/`（0 symlink）。
> **主仓 tracked 零改动**（源码/olean 全在 `/tmp`；收线时 `git status` 只有并发车道的
> `lean/Kepler/Nli/Assembly/Nli.lean` 与 `docs/priority-queue.md`）。
> 零 `lake build` / `auto_gate.sh` / 地图仪器；零新增 `axiom`/`sorry`/`admit`/`native_decide`；
> 不改陈述 / FQN / 既有定义；不接线、不减 SORRIED。

---

## §0 判词

**FAIL（A1 的两个方向都不成立；限定对象：`T11Pilot/Leaf0`、Lean 4.32.2、当前 `Jet6`/`NLI6` 定义圈）。**

| 变体 | 做法 | kernel（3 轮交错，中位） | 对基线 | 判词 |
|---|---|---:|---:|---|
| 基线（landed） | `checkNLI6 preC Leaf0.cert` | **19.6 s**（19.0 / 19.6 / 19.8） | 1.00× | — |
| **A1a** | 每个部分和用 `Int.ediv` round 到 `1/2^256`，`dVB/dPB` 外扩 round | **29.5 s**（29.5 / 30.6 / 28.9） | **1.51×**（变慢） | **FAIL** |
| **A1a′** | 仅按小分母（`w.d+1`）round 每项 + 对齐分子累加 | **16.9 s**（18.2 / 16.3 / 16.9） | **0.86×**（快 14%） | **FAIL**（离 2× 远） |
| **A1b** | 标量 Hessian 界 `E ≥ max|e_ij|`，终端 `Σw|g| + ½(Σw)²E` | —（叶 **不过**） | — | **FAIL（tightness）** |

- 目标 2–5×：A1a′ 只拿到 **1.16×**（14%），A1a 反向 1.5×。**kernel 残墙没有被打动。**
- **A1a 无效的机制（实测）**：kernel 时间的 **~73% 是 `dVB`/`dPB` 的重复求值**——它们出现在
  `dMul`/`dInv`/`dSqrt`/`dAtan` 的 36 个 Hessian 入口公式里，每入口引用 6 次，合计
  **~216 次 box-组求值/节点**（`dVB` ≈ 42 QR.mul + 42 QR.add，`dPB` ≈ 6+6；`n = 6`）。
  kernel 对 `let` 绑定**不做记忆化**（本次复证），所以 round 只改变**值的位宽**，不改变**运算次数**：
  A1a′ 把 box 从 ~11k-bit 降到 256-bit 只换 14%；用通用 `Int.ediv` 的 round 反而更贵（1.51×）。
- **上界（可复算）**：把全部 `dVB/dPB` 换成常量（不再求值，`Q1` 探针）后 kernel = **4.78 s**，
  即**任何只优化 box 求值的方案的理论上界 ≈ 19.6/4.78 ≈ 4.1×**；要进 2–5×，box 求值次数必须
  从 ~216 次/节点降到 ~O(1) 次/节点（round 做不到；唯一可行方向是**把 box 变成证书字面量**，
  CertKit/新证书格式，见 §9）。
- **A1b 无效的机制（实测）**：标量界沿 DAG 复合爆炸——本叶粗界 `infl ≈ 138.03`，
  精确 `infl ≈ 0.2915`（= `v.lo 0.330383 − 0.0389`），**差 473×**，叶 check 返回 `false`。
  ⇒ 6×6 Hessian 矩阵是**承载 tightness 的**，不能压成标量。
- 两个方向都**不是数学 NO-GO**：只判 A1（round / 标量传播）在当前表示与当前定义圈内无效，
  不判 T11 分量表、不判 CertKit、不判 `checkNLI6` 的语义。

## §1 基线复现（同机、同叶、同池）

```
cd <repo>/lean && lake env lean --profile -j 1 --threads=1 \
  -o /tmp/t11-checker-defix-w1/out/Leaf0_landed.olean \
  Kepler/Text/TaylorSecond/NLI6/T11Pilot/Leaf0.lean
```

| 指标 | 实测（2026-12-02） | 对照（certkit-pilot-w1，2026-12-01） |
|---|---:|---:|
| wall | **23.14 s** | 18.32 s |
| kernel（`--profile` type checking） | **17.2 s** | 14.3 s |
| import | 3.05 s | 3.7 s |
| RSS | **7.59 GB** | 7.57 GB |
| olean | **1,176,008 B** | 1,176,008 B（逐字节同池） |
| 源 | 13,421 B | 13,421 B |
| `#print axioms` | `leafCheck [propext]` / `leafShape [propext]` / `target_pos [propext, Classical.choice, Quot.sound]` | 同 |

A/B 基线臂（`src/Base0.lean` = `import Leaf0` + 对 `checkNLI6 preC Leaf0.cert` 再跑一次
`decide +kernel`）：kernel **19.0 / 19.6 / 19.8 s**（3 轮交错）+ 单次 17.6 / 15.8 s。
⇒ 本机今天比 2026-12-01 慢 **~10–30%**（并发车道 + 热状态）；所有对比都用**同轮交错**
基线，不用 14.3 s 这个跨日数字（14.3 s 口径见 §8 U5）。

## §2 变体（纯新增模块，零既有定义改动）

| 文件（`/tmp/t11-checker-defix-w1/src/`） | 内容 |
|---|---|
| `RDefs.lean`（8,191 B，213 行） | **A1a**：`upQ`/`dnQ`（`Int.ediv` 到 `1/2^256`）；`dSum2R`/`dErrR`/`dInflR` 每步 round-up；`dVBR`/`dPBR` 外扩；`dMulR`/`dInvR`/`dSqrtR`/`dMatanR`/`dAtanR`/`dAtanWideR`；`evalStepR`/`checkNLI6R` |
| `ADefs.lean`（8,405 B） | **A1a′**：`termUp`（只除以**小**分母 `w.d+1`，`ceil`）、`addA`/`subA`（等分母直接加减分子）、`halfUp`（÷2）；`dSum2A`/`dErrA`/`dInflA`/`dVBA`/`dPBA` 与 `dMulA`…`dAtanWideA`、`evalStepA`/`checkNLI6A` |
| `QDefs.lean`（3,712 B） | **分解探针**：把全部 box 换成常量 `dZeroI`（不求值 `dVB/dPB`），其余结构不变 |
| `BProbe.lean`（7,365 B） | **A1b**：`CJet`（精确 `v`/`g` + 标量 `E`），`cMul`/`cInv`/`cSqrt`/`cAtan` 的 `E` 递推，终端 `Σw|g| + ½(Σw)²E`；`#eval` 打印 slack |
| `Base0.lean` / `ProbeR0.lean` / `ProbeA0.lean` / `ProbeQ0.lean` / `NegCtl*.lean` | A/B 与负控定理文件 |
| `gen/leanr.sh` / `gen/run_ab.sh` | 车道 LEAN_PATH 包装（无 `exec`）/ 交错 A/B 脚本 |

变体只换 checker 定义；`checkNLI6` / `dVB` / `dPB` / `Jet` / `NLICert` 一字未改。
所有变体的 `#print axioms` 均为 **`[propext]`**，零 `sorryAx`。

## §3 A/B（同轮交错 3 轮；kernel = `--profile type checking`，`logs/ab_summary.txt`）

```
Base0  round=1 kernel 19.0s  wall 24.04s rss 7.54GB     ProbeA0 round=1 kernel 18.2s wall 23.47s
ProbeR0 round=1 kernel 29.5s wall 34.65s rss 7.54GB     Base0   round=2 kernel 19.6s wall 24.80s
ProbeA0 round=2 kernel 16.3s wall 21.40s rss 7.40GB     ProbeR0 round=2 kernel 30.6s wall 35.81s
Base0  round=3 kernel 19.8s wall 25.04s rss 7.54GB      ProbeA0 round=3 kernel 16.9s wall 22.30s
ProbeR0 round=3 kernel 28.9s wall 34.05s rss 7.54GB
```

| 轮次 | Base0 | ProbeA0（A1a′） | ProbeR0（A1a） |
|---|---:|---:|---:|
| 1 | 19.0 s | 18.2 s | 29.5 s |
| 2 | 19.6 s | 16.3 s | 30.6 s |
| 3 | 19.8 s | 16.9 s | 28.9 s |
| 中位 | **19.6 s** | **16.9 s（0.86×）** | **29.5 s（1.51×）** |

变体全部 **PASS 叶检查**（`acheck`/`rcheck` 的 `decide` 返回 true，证明项 `[propext]`）：
A1a′ 的 widening 只损失 ~2^-250，远小于叶的 0.0389 slack。

## §4 成本分解（全部实测）

| 探针 | 做法 | kernel | 占基线 |
|---|---|---:|---:|
| 基线 | landed checker | 19.6 s（中位） | 100% |
| **Q1** | 全部 box 常量（`dVB/dPB` 永不求值），Hessian 36 入口公式保留 | **4.78 s** | 24% |
| A1a′ | box 值变为 256-bit 网格（op 数不变） | 16.9 s | 86% |
| A1a | box 值 256-bit + 每步通用除法 round（op 数 ↑） | 29.5 s | 151% |

⇒ **76% 的 kernel 时间是 box 求值**，乘数 = 36 入口 × 6 次引用 ≈ 216 次/节点。
`Q1` 同时给出**理论上界 ≈ 4.1×**：即使 box 求值完全消失，也只到 4.78 s。

## §5 soundness 状态（如实）

- A1a/A1a′ 的语义是**外扩（widening）**：`termUp`/`upQ` 保证每个中间量 ≥ 真值，
  `addA/subA` 在等分母时精确，`dVB/dPB` 端点外扩 ⇒ 变体 jet 逐通道包含 landed jet。
  正确的 soundness 通道 = **transport**：`variant pass ⇒ landed pass ⇒ (checkNLI6_sound) 正性`。
- **本车道未做该 transport 证明**：性能门（2–5×）先失败（0.86× / 1.51×），按工单 §3
  「无效/变慢 ⇒ 如实报负结果」止损；该证明约 600–900 行，对一个已被否证的变体没有回报。
- **已核对的义务清单**（供后续直接接续）：
  1. `Wid I' I : Prop := I.lo.toQ ≤ I'.lo.toQ ∧ I'.hi.toQ ≤ I.hi.toQ`；
     `Wid.roundQI`（`ediv_grid_lo`/`ediv_grid_hi` + floor/ceil 单调）、`Wid.add/sub/neg`、
     `Wid.mul`（`QInterval.mul` 4 角 min/max 单调）；
  2. `WidJet`（v/g/e 逐通道）对 `dAdd/dSub/dMul/dInv/dSqrt/dMatan/dAtan/dAtanWide` 的同余
     （`dInv/dSqrt/dAtan` 需 `dInvOK/dSqrtOK` 的符号前置；外扩使 `dPos/dNeg` 更难成立，
     方向正确：`dInvOK (VBA) ⇒ dInvOK (VB)`）；
  3. 谓词单调：`dSqrtOK (dVBA) ⇒ dSqrtOK (dVB)`、`dAtanFOK (dVBA) ⇒ dAtanFOK (dVB)`、
     `dMatanOKA ⇒ dMatanOK`；
  4. 终端：`dInfl` 对 Wid 单调（需 `0 ≤ (w i).toQ`，由 `NLCtx.hw` 提供）⇒
     `dSlackOkA ⇒ dSlackOk`；
  5. `Fold` 归纳：`Fold evalStepA ⇒ ∃ 原 Fold`（逐节点用 1–4）。
- 负控已完成（§6）：变体在叶上**真通过**，不是 stuck-term 假 `decide`。

## §6 负控（`logs/negctl*.{out,err}`）

| 文件 | 期望 | 实测 |
|---|---|---|
| `NegCtlA.lean`：`checkNLI6A preC Leaf0.cert = false` | 编译失败 | **RC=1**（`:17:2 error`；错误消息打印本身触发 `max recursion depth`——项太大，但 kernel 已跑完 16.9 s，与正臂同量级） |
| `NegCtlBase.lean`：`checkNLI6 preC Leaf0.cert = false` | 编译失败 | **RC=1**（`:13:2 error`，同样 printing 深度；kernel 19.8 s） |

两臂 PASS 由 `ProbeA0`/`Base0` 的真 `decide` 产出（rc=0，`#print axioms` = `[propext]`），
负控证明 PASS 非空洞。

## §7 预算自报

- island 编译 **25 次**（每次 1 lean、`nice -n 19`、`-j 1 --threads=1`；逐条日志在 `logs/`）；
  峰值 RSS **7.59 GB**；pressure 全程 1；0 `lake build`；0 `exec`；**0 symlink**
  （`find /tmp/... -type l` = 0）。
- 并发：本车道任意时刻 ≤1 lean；其它车道 1–2 个，总 lean ≤3。
  **如实披露**：第一次 `RDefs` 编译起编时其它车道总 RSS 16.7 GB，本车道峰值 7.5 GB ⇒
  瞬时总 RSS ≈ **24.2 GB**，比 24 GB 红线高 0.2 GB（一次、短）；此后全部改用
  `GUARD_MEM_MAX_GB=16` 起编，实测总 RSS 9.9–20.3 GB。
- 墙钟 ~2.8 h（含 guard 等待）。
- 主仓写集合为空；池 = 主仓 `.lake` **只读** + `/tmp/.../src` flat olean；
  新鲜度锚 `Leaf0.olean` sha256 `06244005…4050` 与主池一致（E §0）。

## §8 UNRESOLVED

1. **A1a′ 的 -14% 是否可复现到其它叶**：3 轮交错方向一致（每轮都比基线快 1.4–3.3 s），
   但本机有 1–2 个并发 lean，未做独占机器重测；只算「小收益」，不构成 2× 证据。
2. **216 次/节点的精确分解**：§4 是公式计数（36 入口 × 6 引用），未用逐节点前缀差分把
   `dVB` vs `dPB` vs `QI.mul` 分开计时。
3. **transport 证明未做**（§5）：变体未达性能门，按止损未投入；义务清单已列。
4. **A1b 的 tightness 结论只在本叶**：`infl 138.03 vs 0.2915`（473×）是 Leaf0 实测；
   其它叶（slack 更大）可能更宽松，按 §7.2 不外推为「A1b 一律不可行」。
5. **14.3 s 口径**：工单引用的 14.3 s 来自 2026-12-01（certkit）；本机 2026-12-02 landed
   叶 17.2 s、交错臂 19.0–19.8 s，差 10–35%，未查明是负载还是热状态。
6. **patch 的 landing 形状未整链编译**：`git apply --check` PASS；8 个新文件与 `/tmp` 版本
   逐字相同（仅 probe 的 `import ADefs` → 全名 1 行差异）；`ADefs` 在 landing 路径下
   单文件 RC=0。整链 `ProbeA0` 需要含完整 `Kepler/` 树的池（PR-9），本机磁盘不足未建；
   落库时应由编排者按 `--root` 全树重验。

## §9 交接（下一步的可执行结论）

1. **不要再做「round 中间量」**：值位宽不是主要成本（11k-bit → 256-bit 只换 14%），
   成本是**透明定义的重复求值**（kernel 无 let 记忆化）。A1a 的通用除法 round 反而 +51%。
2. **唯一可行的 2× 以上方向 = 把 `VB/PB`（或整个 jet + box）变成证书字面量**（CertKit 格式）：
   `Q1` 实测上限 **~4.1×**（4.78 s）；字面化后每节点的局部校验用**子节点的字面 box**
   （投影是变量，不求值），box 求值次数从 ~216/节点降到 O(1)/节点。
   代价 = olean（certkit 的单 `Nat` 打包口径），需另开 CertKit 车道；本 pilot 不动证书格式。
3. **A1b（标量 infl）不要做**：本叶粗界超 473×，叶直接不过；Hessian 矩阵承载 tightness。
4. 可直接复用的工装：`src/{RDefs,ADefs,QDefs,BProbe}.lean` + `gen/leanr.sh` +
   `gen/run_ab.sh`（交错 A/B、guard、逐轮 summary）。
