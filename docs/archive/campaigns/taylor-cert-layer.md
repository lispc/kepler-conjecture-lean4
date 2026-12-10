# TaylorCert：证书携带 Hessian / Taylor model 层（近期重点）

> **LIVE** — TaylorCert 层章程（v2）；实时进度以 `priority-queue.md` 为准。
>
> **2026-12-02 用户定调**：下一阶段重点 = 把叶数做到 HOL 量级；不走单族捷径，
> 先把通用工具磨锐利，再回头批量收债。本文件是该工具的目标、设计、阶段与验收；
> **实时数字仍以 `docs/priority-queue.md` 与车道快照为准**，本文件只引用不抄账。
>
> **v2 修订（2026-12-02，`taylor-cert-hol-t1-w1` 审计后）**：HOL 口径的三处转述
> 已纠——① Hessian 是**全箱**包络（`∀x∈box`），不是点值；② `m_taylor_interval`
> 的多项式部分是**仿射**，二阶只进余项；③ 每 pass 叶成本 1.402–3.606 s，我方
> 269.61–338.92 s/叶 = **75–242× OVER-BAND**（旧「0.72–0.91×」是拿每叶比每语句箱，
> 单位错约 103–266×）。旧文的「8,608 = HOL 445×」同因作废。证据
> `~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/`（`PARITY_CARD.md` §E、
> `SPEC_NOTE.md` §C）。
>
> **2026-12-04 ERRATA（`ox-d4-tm2-cheb-w1`）**：`ox-d4-envelope-scout-w1`
> 的 TM-AD(1) 原型有两处网格缩放 soundness bug，其 k=8/k=16 条件 GO 与自适应
> 估计全部作废；修复后的实用细分路线及本车道 TM-AD2 均未达 `n1_i30/CertA 6`
> 目标。下文「单 build 仿射 TM」因此从后续候选移除。此勘仅限该 Python 原型，
> 不影响已落库 Lean 检查器或其它生成器的 TM 数据；实时证据见 pq 与新车道快照。
>
> **Phase 0 已收线（2026-12-02，`taylor-cert-format-bench-w1`）**：Variant A 的
> ≤100 叶阈值 = **`ε_H ≤ 13.0`**；现 kit 叶级 `ε_H = 33–98`（median 57）⇒ 全部
> 工程缺口 = **2.5–7.5× 的 Hessian 包络紧度**；真实逐项 sup 包络只需 ~5.46（根）/
> ~2（叶）⇒ 7 叶。Variant B 当前不可行（三阶认证 ~1e40× 超阈）。格式 packed
> **582 B/叶**。详见 §2.8 与 §5。

## §1 一句话

把「认证 Hessian / Taylor 数据的**生成**（C / Python）」与「**局部算术检查**（Lean）」
分离：生成器不受信，Lean 只核证书的局部算术与余项，标准三、零 `sorryAx`。
第一实例分两个变体、**不得混称**：

- **Variant A（HOL 同形，sound 基线）**：仿射多项式 `f(c)+∇f(c)·(x−c)` +
  **全箱** Hessian 区间 `H_int` + `err/2` 余项；与 HOL `m_taylor_interval` 同形。
- **Variant B（新对象）**：二次多项式 + 点/紧二阶数据 + **认证三阶余项界**；
  HOL 该工具没有三阶导机制 ⇒ `NO-COUNTERPART`，不是「HOL 同形」。

`leafCheckWith` 的显式 `w` 就是为换 Hessian 数据源留的接口。

## §2 依据：为什么是现在（v2 口径）

1. **叶数差距按「对象对得上」的口径重算（2026-12-02 unit-audit 修正）**：HOL
   `prep.hl` 230 条 = 1 个 id 前缀 × **5 个 `mk_ineq` case（0–4）** × **46 个 record**；
   5 不是 box 索引（0 = 四 simplex 常数相容性合计，1–4 = half/quarter simplex），
   46 是 6D 子问题 record（caseno {1:13,2:25,3:4,4:4}）。230 条与
   `nliOx3q1h_n<i>_i<j>` **1:1 registry 映射（230/230 PASS，`order_index=5j+i`）**。
   HOL 叶：**7,318 语句箱 / 1,601,434 pass 叶** / 均值 6,962.76 叶每 prep 箱
   （**中位 3,696，min 1，max 45,116**）/ 中位 199 叶每语句箱 / 3.606 s 每叶 /
   **1,603.9 CPU·h**。我方 689 槽 / 107 consumers / 46 domain / 378 families /
   8,608 叶每族。**like-for-like = 107 个 prep 箱实测叶和 995,048 ⇒ 3.27×**
   （per-consumer 中位 7.88×、范围 1.14–102.07×）。
   **ERRATA（`taylor-cert-unit-audit-w1`）**：旧「2.03× / 4.37×」作废——2.03× 的分母
   是全部 230 箱而分子只覆盖 107 consumer；4.37× 是 107/230 均匀摊派 745,015，
   不是实测。**3.27× > 3× 线，叶数不是 PASS**；「46 ↔ 5×46」是类别错误（46 是
   live domain 去重；`S2A_SLOTS.box` 616/689 ≠ record j）。总成本的主因仍是
   **per-leaf 75–242×**；≤13/≤100 叶是子箱口径的过严目标。
2. **每叶成本才是已确证的 OVER-BAND**：HOL 每 **pass 叶** 1.402 s（全量加权）/
   3.606 s（OXLZLEZ）/ 2.172 s（TSKAJXY）；我方每叶 **269.61–338.92 CPU·s**
   ⇒ **75–242×**（D5，`docs/hol-parity-gate.md` §7.3 的 >3× 带宽）。
   旧文「0.72–0.91×」见 §9 ERRATA。
3. **HOL 叶层机制已在库，但语义要按审计对齐**：`HOL2JetN`（`NLI6/Sem.lean:79`）
   对应 `m_taylor_interval`；`dInfl/dVB`（`Jet6.lean:76-80`）对应
   `eval_m_taylor_error/bound`；`dSlackOk` + `pos_of_slackN`（`Jet6.lean:89` /
   `Sem.lean:552`）对应 `check_cell` pass 分支；fleet 的 `lb` 与最宽维中点二分
   逐式相同。**但**：f/∇f 是点区间，**Hessian 是全箱区间**，多项式部分仿射。
4. **唯一瓶颈 = 认证 Hessian 通道的区间依赖膨胀**：depth-6 最坏 cell
   `max|e_kit|=490.96` vs 真 `H=0.0346`（**14,181×**），`errq/2=33.876` vs 真二阶项
   2.051e-3（**16,515×**）；tightest leaf（depth 13）`e` 76×、`errq/2` 72×、
   slack +4.96e-7。fleet 的 `halfq` 是依赖膨胀，不是舍入。
5. **oracle 72 叶只是上限探针，不是 parity 目标**：它把二阶数据理想化；若把
   点 Hessian 代入 HOL 的 `err` 公式则**不 sound**；若用二次多项式 + 三阶余项，
   那是另一个定理（Variant B）。72 叶证明「10×+ 在表示层可达」，但不能当验收锚。
6. **两条朴素收紧已失败**：order-3 Taylor root `max|e₃|=2.05e41`（**注**：该数来自
   旧引擎；其 `third_deriv.py` 的 T 通道已发现 bug——`mul` 双计 6 个交叉项、`inv`
   末项符号错，T 值偏大 4.53×；修正后仍 ~4e40 量级，B 的 NO-GO 不变，但后续引用
   三阶数据必须用 Phase 0 的 `bench/ad3.py`）；符号微分 AST + 二阶 kit
   `max|e_grad|=1.12–1.58e7`。⇒ 必须换数据表示，不是再加一阶机制。
7. **跨 bank 复用**：T11 Hessian 通道占 kernel 99.5%；WKGUESB branch cert 的
   fat/λ 是二阶数据；FHB γ4；ZTG/QITNPEA 二阶模型。这不是 Ox 单族优化，是共用工具。
8. **Phase 0 实测（2026-12-02，`taylor-cert-format-bench-w1`）**：Variant A 的
   ≤100 叶阈值 **`ε_H ≤13.0`**（13→100、12→77、14→122）；现 kit 叶级
   `ε_H = 33–98`（median 57，201 叶）⇒ **2.5–7.5×** 是全部剩余工程缺口；
   真实逐项 sup 包络根 ~5.46 / 叶 ~2 ⇒ **7 叶**（safety 2.0 时 16）。
   Variant B 需 `ε_3 ≤50`，但三阶认证 ~1e40× 超阈（HOL 无三阶机制）⇒ 只走 A。
   数据 **582 B/叶 packed**（1.16× 500 B 下界）；每叶 check ≈74 ms Lean [EST]，
   远低于 4.3 s 目标。
9. **生成器探针（2026-12-02，`taylor-cert-gen-order2-w1`）**：C549 93 节点叶的
   kit 全箱 `H_int` 已到 **`agg_ratio_H = 17.15`**（目标 ≤13，只差 **1.32×**），
   `slack = 0.25393418331904016` 与既有注释逐位一致，生成 **0.0815 s/叶**；
   Ox fleet 叶 median **67.36**（差 ~5.2×）。Variant B 的抽样 T 代理只需
   8–46 叶、固定绝对 `ε_3` 1.5e-2 即 13 叶，但**认证** naive T 在 35/43 箱
   域守卫失败、T 膨胀 1.9e3–2.2e5 ⇒ 当前表示不可认证。⇒ **两条线都不再是
   「叶数公式」问题，A 的唯一缺口是 Hessian 箱宽，B 的唯一缺口是三阶箱上界。**
10. **收紧判决（2026-12-02，`taylor-cert-tighten-w1`）**：**整 prep 箱 3× 线 =
   已 PASS（k=0 kit）**：8,608/族 = 1.24× HOL 6,963；378 族 2.03×。**子箱
   ≤100 叶线**：C549 PASS（细分 k=1 **9.691 @0.095 s/叶**）；**Ox 未达**（TM k=3
   17.683 @35.0 s/叶；kit union k=4 31.257 @8.53 s/叶；无 sound 路线 ≤1 s/叶
   且 ≤13）。naive T 与 N/D 均不可用。⇒ **3× 已达标，不应再为子箱 13 牺牲成本；
   Ox 的子箱收紧标 `UNRESOLVED`（当前表示/预算），下一步 R&D = QTM /
   float64 外向区间 / dihedral 符号相消，未实现。**

## §3 HOL 的路线

HOL = **仿射多项式 + 全箱 Hessian 区间余项 + 自适应二分**：

- 展开点 `c` = 盒中点，`y_i = float_inv2*(x_i+z_i)` 加法**上取整**
  （`informal/informal_taylor.hl:61-77`；形式同式 `taylor/m_taylor.hl:244-260`）；
- `f(c)`、`∇f(c)` 在退化点区间 `[c,c]` 上做区间求值（`m_lin_approx`，
  `multivariate_taylor.vhl:33-36`）；Hessian 是**全箱** `∀x∈[lo,hi]` 的 ∂²f 区间
  （`second_bounded`，`:2407-2410`）；三者都是 base-200、pp 位、外向舍入的区间；
- 多项式部分 = `f(c)+∇f(c)·(x−c)`；余项
  `err = Σ_i w_i(w_i|∂²_ii| + 2Σ_{j<i} w_j|∂²_ji|)`，上界
  `f_hi + Σ_i w_i|df_i| + err/2`（`:737-743`、`:1290-1296`）；
- 分裂 = 最宽维在父中心二分（`informal_search.hl:42-48,183-200`）；生产
  `try_mono = failwith`（`informal/informal_search.hl:130`），无单调剪枝；
- 终止 = pass 或 `depth ≥ 200`（`verifier/m_verifier_main.hl:559`）；
  `max_width=1e-10`/`eps` 在生产路径不读。

所以 Phase 1 的主实例 = **Variant A（仿射 + 全箱 Hessian）**；Variant B 是升级，
不是复刻。

## §4 工具设计（TaylorCert）

### §4.1 证书格式（生成器 → Lean）

每叶最小字段集（n = 6，按 `SPEC_NOTE.md` §A）：

| # | 字段 | 义务 |
|---|---|---|
| 1 | `lo[6]`, `hi[6]` | 箱 `[lo,hi]`，`lo_i ≤ hi_i` |
| 2 | `c[6]` | `lo_i ≤ c_i ≤ hi_i` |
| 3 | `w[6]` | `w_i ≥ max(c_i−lo_i, hi_i−c_i)` |
| 4 | `f_int`（2 端点） | `f(c) ∈ f_int` |
| 5 | `g_int[6]` | `∂_i f(c) ∈ g_int_i` |
| 6 | `H_int[21]`（下三角） | **`∀x∈[lo,hi], ∂²_{j,i}f(x) ∈ H_int[i,j]`（全箱）** |
| 7 | `pp` / 舍入口径 | 声明 base-200/min_exp 50/pp 位，全部外向舍入 |
| 8 | （可选）分裂路径 / 父箱 | 中点算术必须与生成器同一种 |

- 最小内容 = 80 个有理数（12+6+6+2+12+42）；现 `Jet` 存满 6×6 矩阵时按 110
  记口径（15 个上三角项是死字段）。两种编码必须显式选择，不得混用。
- **编码**：共享二进标度 `2^-48`（56 bit/数）⇒ Variant A **582 B/叶 packed**
  （1.16× 500 B 内容下界；JSON 2,957 B/叶）；schema 字段名与已落库
  `AffineData{c,w,fint,gint,Hint}` 逐字对齐（`56311c8e9`）。
- Variant B 另带二次项系数与**三阶余项界** `ε_3`；该字段无 HOL 对应，登记
  `NO-COUNTERPART`。
- **生成器**：C / Python（`mpmath` / `flint`）算紧数据；发射 Lean 可读的 packed
  `Nat` 或有理字面量；生成器**不受信**，必须声明函数表达式/DAG 版本/生成器版本。
- **Lean 检查器**：`tmCheck` 只核局部算术（域/`w`、区间结构、多项式求值、余项、
  符号结论）→ `tmCheck_sound`（标准三、零 `sorryAx`）；全箱 Hessian 包含这一
  语义义务放在 `Valid` hypothesis（或由可选的 ∂²f 重放/三阶界证明提供）。
- **接口**：`leafCheckWith` 的显式 `w`；Variant A 是第一个数据源；Phase 2 换
  affine/Taylor model 时检查器与 soundness 不重写。
- **信任**：零新 `axiom` / `sorry` / `admit` / `native_decide`；证书检查全在内核。

### §4.2 Hessian 全箱包含：三条 sound 路线（本工具的核心选择）

1. **(a) 重放 ∂²f 的符号表达式 DAG**，在箱上做区间求值（HOL 现状；成本 = DAG
   长度，是 D5 的 75–242× 来源）。
2. **(b) 点值 + 认证 Lipschitz/三阶界**：`|∂²f(x)−∂²f(c)| ≤ L·|x−c|`，`L` 由
   箱上 ∂³f 的区间界给出。需要三阶导的箱上界（n=6 的三阶偏导 56 个，只需方向
   三阶导的上界）。**这是新增义务，不是 HOL 同形。**
3. **(c) 细分**：把箱分到「点值 + 局部 modulus」足够紧；叶数换紧度。

禁止：把点 Hessian 直接写成箱界（不 sound）；把 `w` 调小（`pos_of_slackN` 的
`hw` 前提不成立）；用宽度阈值终止。

### §4.3 明确不做

- 不写单族 Ox 专用证明；不调分裂规则；不做 order-3 朴素 Taylor；不做 Lean 内
  全 affine 算术（除非 Phase 2 证明必要）。

## §5 阶段与验收

| 阶段 | 内容 | 验收 / 闸 |
|---|---|---|
| **Phase 0**（零 Lean，1–2 周） | **完成（2026-12-02）**：TaylorCert 2.0 格式（A/B 分列、80 字段、schema 对齐 `AffineData`）；`ε_H`/`ε_3` 分扫（230 行结果） | **A: `ε_H ≤13.0` →100 叶**（12→77、14→122）；**B: `ε_3 ≤50`**；现 kit `ε_H=33–98`（median 57）= **2.5–7.5×**；真实 sup → A 7 叶 / B 8 叶；packed **582 B/叶**；check ≈74 ms/叶 [EST]；B 三阶认证 ~1e40× ⇒ 只走 A |
| **Phase 1**（Lean，3–6 周） | **检查器已完成并落库**（`56311c8e9`）；**C549 单叶端到端 pilot 已完成并落库**（`7b4828c6e`）；**通用 h_mem trace 检查器已落库**（`9f1e6709f`）；**21 通道 Jet trace 已落库**（`69b682f19`，全箱 BLOCKED 核内证死）；**kit S1 语义检查器已落库**（`421a63dca`：`s1CheckC549`/`s1C549Hmem`/`s1C549Valid`/`s1C549_exists`，**C549 h_mem 首次独立证成**，不消费旧 `e_mem`；checker-only **1.52 s/叶**，full 4.93 s = 1.37× HOL，3× 内）。剩余 = **Ox tags 8/9/11**（C549 不用；Ox 族需要）+ **packed literal hints**（去掉 3.41 s `dataFold`）+ 族 pilot；**C549 全叶共享 DAG pilot 已落库 `fc70c23a6`**（83 vs 298 行/叶、−426k 行，kernel 地板不变；packed 同陈述 +24%） | 标准三、零 `sorryAx`；pilot 族叶数对比 HOL（整 prep 箱 6,963 叶/3× = ≤20.9k）与 8,608 基线；**若 Variant A 的 sound 下限 >3×，如实报下限与原因，由用户重定目标（AGENTS §7.2）**；总 CPU·h ≤ 当前 1/10；数据 ≤600 B/叶；负控拒绝（含「一致收窄 H + 同步改 slack」必须由 `Valid.e_mem` 拒） |
| **Phase 2**（复用） | 可插拔 affine/Taylor model 高阶多项式部分；T11 / WKGUESB / FHB 跨 bank pilot；同一检查器接口 | 每个 bank 的叶数 / 每叶 / 总 CPU·h / 数据字节 / 信任类对比 |

**验收锚（v2）**：per-leaf 与总 CPU·h **双报**（防止「叶数降了、每叶变贵」）；
Variant A 必须 sound；72 叶 oracle 只作上限探针；标准三、零 `sorryAx`。

## §6 跨 bank 复用

| bank | 现状 | 本工具的用法 |
|---|---|---|
| Ox S2a 378 族 | 8,608 叶/族；820k 行 EST | **Variant A** pilot（全箱 Hessian）；成功后按族铺开 |
| T11 `755` 农场 35 条 | 叶数比 943×–1,698×；A2 叶级条件 GO | Hessian/二阶数据通道；A2 的 `meanValueN` 可复用 |
| T11 直挂 / Batch C | 500–900 CPU·h | 同一 TaylorCert 检查器；按叶数/每叶选型 |
| WKGUESB branch cert | pilot/R&D 冻结；fat/λ trade-off | branch 级二阶数据；case 子域证书 |
| FHB γ4 | 6–10 CPU·h 全量 | γ4 的 Hessian 通道；轻量复用 |
| ZTG/QITNPEA | 二阶模型 recon；紧凑分子前置 | Taylor model 多项式部分；跨 bank 试点 |

## §7 风险 / UNRESOLVED

- **全箱 Hessian 是核心难点**：整 prep 箱 3× 线**已 PASS**（k=0 kit 8,608/族 =
  1.24× HOL 6,963；378 族 2.03×）⇒ **不需要更紧的 H**。子箱 ≤100 叶线：C549
  PASS（9.691 @0.095 s/叶）；Ox 未达（TM k=3 17.683 @35 s/叶；kit union k=4
  31.257 @8.53 s/叶），标 `UNRESOLVED`（当前表示/预算，非数学 NO-GO）；下一步
  R&D = QTM / float64 外向区间 / dihedral 符号相消，未实现。点值路线不 sound；
  三条 sound 路线 (a) 重放 DAG / (b) 点+认证三阶界 / (c) 细分 的成本已实测。
- **Variant B 的三阶界**：∂³f 的 56 个偏导箱上界未做探针；生成器实测 naive
  interval-AD 在 35/43 箱域守卫失败、T 膨胀中位 8.3e4；抽样代理只需 8–46 叶
  ⇒ 若未来出现认证三阶箱上界机制（≤3–7× 真值），B 可重启。
- **每叶检查成本**：Phase 0 估 Lean ≈74 ms/叶 [EST，未实测 6D]；远低于 4.3 s
  目标。旧引擎 269.61–338.92 s/叶是**旧表示**的 DAG 重放成本，不是新检查器成本；
  6D pilot 必须实测。
- **数据总量**：582 B/叶 × 100 叶 × 378 族 ≈ **22 MB**（Variant A）；olean/源字节
  预算未定。
- **atan / 三角点值的紧有理 enclosure**：位数/误差未定。
- **分裂/舍入口径**：ML 生产用父中心上取整中点；legacy C 用 double 中点；两者
  不得混用；路径 replay 必须同一种算术。
- **p=3..6 / 其它 bank 的适配**：pilot 只在 Ox y4 族 / box1；跨 bank 迁移未测。
- **HOL 757.3 CPU·h 的阶段拆分、adaptive pp 分布**仍 UNRESOLVED（1,603.9 h 已由
  azure 全量日志复算；757.3 h 不可复现，2.12×；`732 语句箱` 已勘误为 **7,318**；
  230↔230 映射已由 `taylor-cert-unit-audit-w1` 钉死）。

## §8 与已否证路线的关系

- **A1（round 中间量）FAIL**、**box-memo FAIL**：不改变运算次数/数据源，对叶数无效。
- **A2（一阶导数通道）**：kernel 5.5–6.8×，但一阶丢 0.57 裕度；本工具是其全箱
  二阶推广，且用证书携带避免 Lean 重算 Hessian DAG。
- **混合证书 FAIL**：97 H + 52 F 仍 44.9 s；本工具不做「部分节点精确」，而是
  **全部叶用同一紧数据源**（Variant A 全箱 Hessian）。
- **order-3 Taylor / 符号微分**：已实测失败，不作为路线。
- **分裂规则微调**：oracle 用同一分裂规则已给 72 叶，不作主线。

## §9 证据与快照

- **S1 检查器（已落库 `421a63dca`，2026-12-02）**：`lean/Kepler/Text/TaylorCert/S1*.lean`
  6 文件 1,510 行；`s1check_sound`；C549 `s1C549Hmem`/`s1C549Valid`/`s1C549_exists`
  独立证成（不消费 `r.J.e_mem`/`SJet.J.e_mem`/`checkNLI_sound`/`hMulN`/`stepMulN`）；
  A/B 同一区间；7 条 kernel 负控 + semantic narrow。**成本**：checker-only **1.52 s/叶**；
  full 4.93 s（hint `dataFold` 3.41 s），1.37× HOL 3.606，3× 内。**限制**：tags 8/9/11
  未支持（C549 不用；42 条 Ox 债实际是 **atan2/dih**，不是 matan——ERRATA
  `taylor-cert-unit-audit-w1`；8/9/11 是 wt0/wt1 等 matan bank 需要）；C549 tampered
  `¬h_mem` UNRESOLVED（toy 覆盖）。快照
  `~/c17_backup/lane_snapshots/taylor-cert-s1-checker-w1/`（28 文件、0 symlink、SHA OK）。
- **Jet trace（已落库 `69b682f19`，2026-12-02）**：`lean/Kepler/Text/TaylorCert/JetTrace*.lean`
  6 文件 1,637 行；`jetTraceCheck_sound` 完全独立于 `r.J.e_mem`；**C549 全箱失败定位
  节点 82（sqrt）**：节点 19 `0 ± 20.18` → 节点 81 `[-1075.58, 7294.39]`（真值 ≈2719.3），
  kit sqrt 括号无法覆盖；**点箱 93 节点全过、21 项全含**；toy `h_mem` + 10 条负控；
  6 模块 3.5–4.2 s/5.7–6.1 GB，C549 两判决 +0.7 s；全部标准三。**结论：全箱 v/g
  语义不可行，kit 的「点值 v/g + 导数膨胀 + 箱 e」S1 语义是必需的**；下一步 =
  kit S1 checker（`dVB/dPB/dMul` 区间包含单调性，≈300–500 行）+ `stepX` 引理。
  快照 `~/c17_backup/lane_snapshots/taylor-cert-jet-trace-w1/`（19 文件、0 symlink、SHA OK）。
- **H_int 收紧（2026-12-02）**：`~/c17_backup/lane_snapshots/taylor-cert-tighten-w1/`
  （81 文件、0 symlink、SHA OK；零 Lean、主仓零改动）。`DELIVERY.md`、`Evidence.md`、
  `results.tsv`、`gen/`、`data/`、`logs/`。关键：整箱 3× 线**按旧分母** PASS
  （1.24×/2.03×）——**ERRATA（`taylor-cert-unit-audit-w1`）**：like-for-like 3.27×，
  2.03× 不是对象对得上的口径（分母全 230、分子只 107 consumer）；
  C549 细分 k=1 9.691 @0.095 s/叶；Ox TM k=3 17.683 @35 s/叶；无 sound 路线
  ≤1 s/叶 且 ≤13；QTM/float64/dihedral 符号相消为未实现下一步。
- **h_mem trace 检查器（已落库 `9f1e6709f`，2026-12-02）**：`lean/Kepler/Text/TaylorCert/Trace*.lean`
  6 文件 1,434 行；`traceCheck_sound`、`h_mem_of_traces`/`h_mem_of_shared_trace`/
  `validA_of_traces`；toy `x³+1` 端到端（`h_mem` 独立于 `r.J.e_mem`）；13 条结构性负控 +
  `narrowNotValid` 语义负控。91 节点 typecheck 425 ms / 增量 0.78 s / olean 883 KB；
  `maxRecDepth 8000` 仅 elaboration。**C549 Jet 通道 A/B BLOCKED**（v/g/e 21 通道、
  `dMul` 加权、`inv/sqrt/atan` 守卫、标量 trace 只覆盖 v）⇒ 需 Jet 通道 trace 或
  per-node 区间格式。快照 `~/c17_backup/lane_snapshots/taylor-cert-hmem-trace-w1/`
  （29 文件、0 symlink、SHA OK）。
- **C549 单叶 pilot（已落库 `7b4828c6e`，2026-12-02）**：`lean/Kepler/Text/TaylorCert/PilotC549.lean`
  （384 行纯新增）；`ValidA` 从 Lean 侧根 jet 构造（不读 JSONL），`tmCheckA=true`，
  `tmCheckA_sound` 得同 `C549NLI0.leaf_pos` 陈述；`e_mem` 由 `r.J.e_mem` 搬运（0 行缺口）；
  14 条 axioms 探针标准三/`[propext]`；6 条负控。成本 22.39 s/6.87 GB/olean 322 KB
  vs 叶 9.35 s/6.69 GB/1.28 MB；**证书本体 ≈4.3 s 与旧叶同量级；`pilotCheck` 用旧
  `dSlackOk` 搬运，尚未证明独立净成本**。快照 `~/c17_backup/lane_snapshots/taylor-cert-pilot-w1/`
  （32 文件、0 symlink、SHA 32/32 OK；`DELIVERY.md`、`Evidence.md`、`probes/`）。
- **生成器（2026-12-02）**：`~/c17_backup/lane_snapshots/taylor-cert-gen-order2-w1/`
  （84 文件、0 symlink、SHA 83/83 OK；零 Lean、主仓零改动）。`DELIVERY.md`、
  `results.tsv`（248 行）、`gen/`、`cert/affine_data.jsonl`（91 条 `CertA`，
  adapter 对齐 `56311c8e9`）、`cert/taylor_data.jsonl`（8 OK + 35 BLOCKED）、
  `ADAPTER.md`、`logs/`。关键：C549 `agg_ratio_H=17.15`/0.0815 s/叶；
  Ox fleet 67.36；B 认证 T 不可达、抽样 8–46 叶。
- **Phase 0 格式/基准（2026-12-02）**：`~/c17_backup/lane_snapshots/taylor-cert-format-bench-w1/`
  （43 文件、0 symlink、SHA 42/42 OK；零 Lean、主仓零改动）。
  `TAYLOR_CERT_FORMAT.md`、`schema.json`、`results.tsv`（230 行）、`bench/`
  （`ad3.py`/`verify_ad3.py`/`sweep.py`/`sup_profile.py`/`ideal_tree.py`/
  `kit_ratio.py`/`emit_cert.py`/`check_cert.py`）、`out/` 三张样本证书。
  **关键实测**：A 阈值 `ε_H≤13`、kit 33–98、真实 sup → 7 叶、582 B/叶、
  B 三阶 ~1e40× 超阈；`third_deriv.py` ERRATA 见 Evidence §E2。
- **Lean 检查器（已落库 `56311c8e9`，2026-12-02）**：`lean/Kepler/Text/TaylorCert/`
  7 模块 1,388 行（`Expr`/`Box`/`Data`/`Check`/`Affine`/`Toy`/`ToyTrans`）。
  Variant A = `AffineData` + `tmCheckA_sound`（`ValidA.h_mem` 承担全箱 Hessian）；
  Variant B = `Expr` + `tmCheck_sound`（`NO-COUNTERPART`）；10 条 axioms 全标准三、
  零 `sorryAx`。快照 `~/c17_backup/lane_snapshots/taylor-cert-checker-w1/`
  （60 文件、0 symlink、SHA OK；`DELIVERY.md`、`probes/`、`patch.diff`）。
  格式缺口 G1–G8 见 DELIVERY（pp/base-200、split path、满矩阵上三角、扁平
  step list、缺字段解码、`w` 只上界、ε_H/ε_3 字段、6D 字节/≤4.3 s 未测）。
- **HOL T1 审计（v2 依据）**：`~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/`
  （`PARITY_CARD.md`、`SPEC_NOTE.md`、`DELIVERY.md`、`Evidence.md`、
  `data/numbers.tsv`、`data/min_leaf_cert_sample.bin`、`logs/commands.sh`；
  20 文件、0 symlink、SHA256SUMS 19/19 OK）。
  **ERRATA 摘要**：① 「HOL 7,318 叶」= azure 语句箱数，不是叶数（真实 pass 叶
  1,601,434）；② 「372.5 CPU·s/叶」= 每语句箱成本，每 pass 叶 1.402–3.606 s；
  ③ 「二阶数据按点算」错，Hessian 是全箱；④ 「order-2 Taylor model」措辞错，
  多项式部分是仿射；⑤ oracle 72 叶不是同对象，不能当 parity 目标。
- **packed checker（2026-12-02，已落库 `0917184ba`；规则层 soundness 全闭）**：快照
  `~/c17_backup/lane_snapshots/taylor-cert-packed-sound-w1/`（28 文件、0 symlink、
  SHA 28/28 OK；patch 12 文件/3,630 行）。**五条必闭全 PASS**：`wfP` 保持、
  `coversJet_pMulJet`、**权重桥 `wp ≥ w` 单调性证出（非二进宽度，无反例/无 fallback）**、
  `pFold→nliCheckWith`、`lit7` domination+validity。**C549 节点 82**：scale
  2^-48 → **2^-96**，证书不变，`c549P82/c549P83/c549PAll` 全 true；无 SF/DEF-FIX/
  `dSqrtOK` 改动。**验收（标准三、零 sorryAx）**：`c549PackedValid_exists`（同
  `s1C549Valid_pilot` 叶/盒）+ `ox0Valid..ox7Valid` 8 盒；6 负控 + 4 正控。
  **成本**：Ox **1.20 s/叶 vs S1 QI 36.6 = ≈30×**；C549 **2.44 vs 7.22 = ≈3.0×**；
  投影 432 节点 **5.6 s/叶**、736 节点 **9.5 s/叶**（均在 10.8 s 3× 线内）。
  **UNRESOLVED**：tags 8/9/11 仍依赖 `pjWfB`（C549/Ox 不用）、C549 `ValidA` 用
  packed root hint（不是 `pilotData r`）、432/736 当时是投影（432 已由下条
  Ox736 实测 2.43 s/叶；736 仍投影）。
- **Ox736 集成（2026-12-03，已落库 `084d102f0`）**：432 节点 CSE+折叠 DAG（无
  per-node hints）8 叶 `ValidA`（`cse0Valid..cse7Valid`，盒与 `OxSlice.oxCert0..7`
  逐字节同）；per-cert tag-7 表 `A2=8·MM2/π`、`TWO_A1=4·MM1/π`，`a2V_mem`/
  `twoA1V_mem` 证精确有理包含（margin 1.2e-12）⇒ CSE_HINTS §3.3 缺口闭合。
  **checker-only 2.43 s/叶 = 0.43× 5.6 s 目标、0.22× 10.8 s 3× 线**（93 节点同机
  1.24 s/叶）；exact fold 5.93、full 10.09。432 实测；**736 无 Lean 节点表 ⇒
  UNRESOLVED**（投影 4.14/9.50 s/叶）。4 负控 kernel PASS；全部标准三、零 sorryAx。
- **C549 全叶共享 DAG pilot（2026-12-03，已落库 `fc70c23a6`）**：全量扫描 1,983
  个 landed 叶 ⇒ 93 节点骨架全同，**唯一字面差异 = 节点 82（sqrt 四个 QR 端点）**；
  10 叶 `leaf_pos` 全过（一次 `checkNLI6` 判决），`StmtBridgeAll` 逐字重证 landed
  `C549NLInnn.leaf_pos`（`sStep_eq` 为 `rfl`）。**83 vs 298 行/叶（−72.1%）、
  olean 426 vs 1,314 KB（−67.6%）、wall −3.5%、user −9.5%**；外推 1,983 叶 =
  164,589 vs 590,934 行（−426k）、5.15 vs 5.33 CPU·h——**源码/olean 省，kernel
  地板不变**（`checkNLI6` ≈5.6 user s）。**packed 同陈述 +24%**（13.54 vs
  10.92 s/叶）：packed 路线仍需 exact semantic root；packed 只用于 `ValidA` 形
  交付。7 负控；全部标准三、零 sorryAx。
- **Ox atan2 语义桥 pilot（2026-12-03，已落库 `e2098ddce`）**：23 桥引理
  （atan2→单变量 arctan 两符号臂、Δ≤0 三常数分支、lmfun/h0cut/bump、
  `u·matan(u²)=arctan u`、`|t|>1` 倒数臂、`Δ≥50` 盒）+ 开放债
  `nliRestBIXPCGW9455898160` 的 `C0` cell 413 节点证书（14 atn2 全 tag-11，
  mm1/mm2 由 sol0/π 重算）端到端：`cellNliCheck`/`cellValidA` 标准三，5 负控。
  42 行 gap 表 **35 OK + 7 OK+DELTA_CASE，0 BLOCKED**。**UNRESOLVED**：
  `sRoot f = gamma4fgcy y lmfun` 函数级对齐未生成；整债有限 cell cover
  （中心 slack −0.188、低角 |e|≈81；FHB 41,471 是 open 的 `FHBVYXZv2a`，
  `QITNPEA3725403817` 已闭——见 `ox-debt-map-w1` ERRATA）。
- **Ox 107 与 432 的否定（2026-12-03，`ox-cover-builder-w1`，0/12 STOP）**：
  432 `-f''/S` 只有 tags 0–5/7（无 sqrt/atan），`r.f` 是有理函数，**不能对齐**
  12/12 含 `dihY`/`gamma4fgcy` 的目标；它只能承担 y4 二阶导凹性槽。12 条归约
  **10 个正裕度槽**（4 单调 + 2 曲率 + 4 角点），107 全批改挂值 DAG/Hessian
  路线（413/675 节点 + `AlignKit2.sRoot_f_eqP` 对齐）；数值见 pq
  `ox-cover-builder-w1` 行。
- **wt1 DCJet→T2 适配 pilot（2026-12-03，已落库 `41399bfd5`）**：`DcT2`（522 行）
  T2 形（value+一阶、无 Hessian）证书层 + soundness 链；pilot `DcT2W1DC15873`
  两棵 107 节点 DAG，`Top_pos_via_T2` 与 landed `W1DC15873.Top_pos` 逐字同型。
  **`pjWfB` 消掉**（无 `Packed`/`pjWfB`/`ValidA`/`h_mem`；matan 由 `JetMem` 证明）。
  428 vs 6,139 行/叶（0.070×）、olean 0.065×、wall 0.80×、RSS 1.10×；221 叶外推
  **1.51 vs 1.89 h、77.8 vs 1,197 MB**。6 负控；全部标准三、零 sorryAx。剩余假设
  均为真证明（19 jet 字面/遍 + 盒几何）；最小再收紧 = `dMatan9` 结构化。
  **ERRATA/NO-GO（`wt1-full-reemission-w1`，2026-12-03）**：上述 428 行/0.070×/
  0.80×/1.51 h 是**边际成本**（pilot import 了 landed leaf）；原位自包含替换实测
  **0.79× 行 / 0.85× olean / 1.22× wall**（221 叶 61.5 万行 / ~649 MB / ~2.46 h），
  不安装。要回 0.07× 需通用 matan/Dlt 字面量检查器（新 tracked 层，DEF-FIX）。
- **packed T11 探针（2026-12-03，已落库 `d884256b7`）**：packed `pCheck` 2^-96
  接受 T11 `1_1_1` 149 节点（tags 0–7/10，无 8/9/11，`pjWfB` 不触发）；
  `t11PackedValid_exists` 与 `NliT11.t11Exists` 逐字同型、标准三。但
  **3.18 s/叶 vs A2 2.31（1.37×）⇒ NO-GO，T11 保留 A2**。诊断：packed 算术
  0.13 s/149 节点，**96% 成本 = 13 个委派 exact `inv/sqrt/atan`（4/6/3）**；
  要 <2.31 需 packed 规则 + domination soundness（定义层，未做）。4_4_4 投影
  **13.78 h packed vs 10.01 h A2**（vs 69.8 h S1）。6 负控。
- **packed ops 扩展（2026-12-03，已落库 `7b9d984ca`）：上一条的 NO-GO 被推翻**。
  `PackedExt`/`PackedJetX`/`PackedRuleX` 补齐 tags 5/6/10 的 packed 规则与
  domination soundness：inv（`QI.inv` 两个 `Int.ediv` + 两符号 min/max 界）、
  sqrt（用 `NNode.p0..p3` 声明括号 + 有理平方界，`Nat.sqrt`/`dSqrt` 不进 kernel）、
  atan（`AtanN` 常量括号 `pPM1`/`pUnit`，从 Taylor 窗证），其余 tags 用
  `pRuleWith` by rfl 复用。**T11 checker-only 1.92 s/叶 < A2 2.31（×0.83）、
  旧 packed 3.18（×0.61）**，149 节点零委派；`t11PackedValidX_exists` 与
  `t11Exists` 同型、标准三。**4_4_4 15,632 叶 = 8.34 h = 2.69× HOL（3× 带内）**。
  残余 1.92 s = `dVB` 守卫膨胀（784 `mulUp` 双和）；浅层首个 sqrt 两路径都 ~0.8 s。
  C549 93 节点 1.33→1.22、Ox 不变。5 负控 + 1 正控；全部标准三、零 sorryAx。
- Ox S2a / P0：`~/c17_backup/lane_snapshots/ox-s2a-box1-rescan-w1/`
  （`rescan.tsv`、`rescan_signatures.tsv`、`out/` 4 张叶表）。
- HOL 叶引擎：`~/c17_backup/lane_snapshots/ox-hol-faithful-engine-w1/`
  （`DELIVERY.md`、`Evidence.md`、`src/`、`patch.diff` 4 文件 753 行）。
- 机制考古：`docs/priority-queue.md` 的 `hol-search-recon-w1` 行与快照。
- T11 分解：`~/c17_backup/lane_snapshots/t11-755-decomp-audit-w1/`。
- LP 类比：`docs/wrapup/INTERFACES-LP.md`（packed checker / 数据叶 / 共享 align）。
