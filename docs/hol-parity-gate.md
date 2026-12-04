# HOL 原版性能对齐闸（PARITY GATE）

> **CANONICAL** — HOL 原版性能对齐（AGENTS §7.3）执行章程与 PARITY CARD 模板。
>
> **由来**：2026-11-25 用户裁定——「最近老是做出一个比 HOL 更差的方案，还要无脑推进……始终
> 按照 HOL 原版作为性能目标，不对齐需要明确的原因解释。」本文件是该裁定的执行章程；
> `AGENTS.md` §7.3 是硬规则摘要。wt1 差距的量化来历见 `docs/priority-queue.md` 续1511
> （数字只在账本层存一份，这里只引用）。
>
> **适用范围**：所有**方法 / 架构 / 证书单位 / 发射形态**的选型与迭代，含已在飞车道
> （下一轮迭代即适用；不追溯否定已落库的标准三件）。

## §1 一句话规则

**选型前先量原版。** 默认目标 = 原版 HOL 同一对象的实现；比原版差，要么给出结构性原因与
可实现下界，要么改设计；两者都做不到的工单不许开工（在飞车道：不许进下一轮）。

## §2 六维基线（每张卡都要量全）

| 维 | 定义 | HOL 侧取值 | 我方取值 |
|---|---|---|---|
| D1 义务数 | 同一数学对象拆成的证明义务条数 | 原版定理/lemma/pass/glue 计数（`rg` 可复算） | 叶 / pass / 箱计数 |
| D2 证书单位 | 数据的组织单位：每单位存什么、存哪、谁生成 | 原版数据文件与生成器结构 | 每箱/每 pass 源文件与内容 |
| D3 源码字节 | 人写 + 生成的规则与数据源码 | `wc -c`，注明目录 | kit + 生成器输出 |
| D4 产物字节 | 落盘缓存（olean / 检查点 / 数据文件） | LCF：≈0（定理是内存值）；有缓存另计 | olean / 输出文件 |
| D5 计算成本 | 生成与校验的墙钟 × 核数、峰值 RSS | 原版文档或复跑 | `/usr/bin/time -l` 实测 |
| D6 信任类别 | 公理 / 内核 `decide` / native / 反射 | HOL 内核 + 何种扩展 | 标准三 / `decide` / `native_decide` |

**取数纪律**：每个 HOL 数字带 `file:line` 或可复跑命令；每个我方数字带实测 commit + 命令。
取不到的写 `UNRESOLVED`，不许估、不许拿别的对象凑。

## §3 判定词（只用这五类，禁「差不多」「基本对齐」「可接受」）

| 判词 | 条件 | 后果 |
|---|---|---|
| `PARITY` | 每一维 ≤1.2× 原版 | 可开工 |
| `WITHIN-BAND` | 1.2–3×，且写明「这一维为什么消不掉 + 消除计划 + 复测点」 | 可开工（卡上留痕）；用户口径「基本合格」 |
| `OVER-BAND` | >3× 且无结构性理由 | **设计无效**；只能用户明批后开工，编排者不得自批 |
| `STRUCTURAL-DIFF` | 该维在原版/我方之间结构不可比（例：LCF 不落 proof object vs DTT 必存 proof term） | **只豁免该维**；必须给出**可实现下界**（按证书内容位数估计 + 至少一个实测最小样例），目标 ≤1.2× 下界 |
| `NO-COUNTERPART` | 原版没有同一数学对象 | 明写；禁止拿邻近对象当基线；该维按 `STRUCTURAL-DIFF` 处理（给下界） |

**带宽是默认值，不是验收线**（与 AGENTS §7.2 一致）：带宽只评成本，不判数学；任何维度
都不许用「预算 / 平台 / 时间」当未对齐理由。

## §4 PARITY CARD（工单必附）

```markdown
## PARITY CARD — <lane>（对象：<数学对象>；HOL 参照：<file:line>）
- 卡片版本 / 日期 / 我方基线 commit：
- 判定：PARITY | WITHIN-BAND | OVER-BAND(需用户批) | STRUCTURAL-DIFF | NO-COUNTERPART

| 维 | HOL 原值（出处） | 我方目标 | 倍率 | 判定 | 消除路径 / 下界依据 |
|---|---|---|---|---|---|
| D1 义务数 |  |  |  |  |  |
| D2 证书单位 |  |  |  |  |  |
| D3 源码字节 |  |  |  |  |  |
| D4 产物字节 |  |  |  |  |  |
| D5 计算成本 |  |  |  |  |  |
| D6 信任类别 |  |  |  |  |  |

- 实测回填（车道交付时）：<命令 + 输出>；任一维转差 ⇒ 停。
```

## §5 流程（谁在哪一步）

1. **T1 基线**：新对象进入选型前，派 `hol-parity-analyst` 产出 `PARITY_BASELINE.md`
   （六维 + `file:line`）。该 agent 零 Lean、只读原版、只写快照。
2. **T2 卡片**：同一 agent 按 §4 出卡并给判定；卡片进工单，**无卡不派 Lean 车道**。
3. **T3 执行**：车道按卡开工；交付时回填实测列。任一转差 ⇒ 停、报告、回到 T1。
4. **T4 复审**：每轮收线，agent 对在飞/新交付架构做一次 `PARITY_AUDIT`——查
   「方案先行、对齐后补」（先有实现后补卡、卡无出处、结构性差异当全维豁免、
   用预算解释未对齐）。
5. **例外**：`OVER-BAND` 只能用户明批；批文入 pq，卡片记「用户明批 <日期>」。

## §6 预研 agent（`hol-parity-analyst`）

- 定位：**性能对照的预研 / 审计 agent**，不是实现 agent；零 Lean 编译、不改主仓 tracked 文件。
- 三类任务：`BASELINE` / `CARD` / `AUDIT`（定义见 `.zcode/agents/hol-parity-analyst.md`）。
- 判词必须可复算：脚本 + 输出 + 命令入 `~/c17_backup/lane_snapshots/<lane>/`。
- 禁止：把 `reference/` 以外的东西当原版；用采样/估算冒充实测；「无同对象」时拿邻近对象凑。

## §7 已登记的结构性差异

| # | 维 | 差异 | 下界怎么给 |
|---|---|---|---|
| SD-1 | D4 产物字节 | HOL Light 是 LCF：定理是内存值、证明是脚本，不落 proof object；Lean 4 每个声明都落 olean | 按「证书内容的可编码位数 + Lean 最小样例 olean」估下界；目标 ≤1.2× 下界（不是 ≤1.2× HOL） |
| SD-2 | D2 证书单位 | HOL 每 pass 只存 `Result_pass(int,bool)` + `pp`（`verifier/certificate.hl:18-36`）；f/∇f/∂²f 在证明时重算（`taylor/m_taylor.hl:769-782`）并在形式验证阶段再算一遍（`verifier/m_verifier.hl:1495-1510`），磁盘 0 数值；Lean 必须物化证书数值或让内核重算，两者都落 proof term | 内容下界按「我方字段表逐项列 × 位数」给（当前 34 有理/箱 与 26 有理/箱 两口径差 8 个簿记字段，UNRESOLVED）；用 1 箱标定探针实测 olean；目标 ≤1.2× 下界 |

> 新 SD 条目必须有 `file:line` 证据，由 T1 基线登记进卡片；结构性差异不是免死金牌——
> 它只替换比较对象（原版 → 可实现下界），不取消比较。

## §8 失败时的差分诊断（2026-11-25 用户裁定后新增）

任何「原版成功、我们失败」的局面，**禁止先换方案**（加细分、换架构、换编码都算换方案）。
必须按序做完五步，缺一步的工单作废：

1. **同一对象、同一箱，量三方**：原版结果（`reference/` 出处）、我方结果（实测）、
   真值（点求值/高精度/有限差分校验）。
2. **通道分解**：把失败判据拆成 value / 一阶 / 二阶 / 误差 / 覆盖率等通道，逐通道
   对比，找**第一个**发散的通道（不是最后一个报错的通道）。
3. **解释**：对照原版实现的 `file:line` 说明该通道为什么不同——算法、表示、精度、
   依赖/相消、门控，不许只说「我们的更松」。
4. **修根因**：只改这个通道；在同一箱上给出验收数值（例如「Hessian 区间宽度从
   1e4 降到 ≤1」），再放行。
5. **残余才细分**：细分规则必须抄原版（`file:line`），且只作用于修完根因后仍失败的箱；
   自设的 uniform n³ 网格不算原版规则。

> 反面教材（2026-11-25）：`w1aF` Taylor 失败 → 先提 uniform `(2,2,2)`，被用户否决；
> 编排者随后把 `D11` 的 Hessian 通道（1.4e4）误当成 `w1aF` 的 Hessian，得出错误的
> 「DAG 相消」根因；probe 车用同箱 ablation 纠正：`w1aF` Hessian 只有 3–8× 放大，
> 真正卡点是 `gC` 的 matan 括号在 `t>1` 退化（direct 开 / wplus 闭）。教训：通道分解
> 必须先核对字段语义，再做 ablation。差分诊断五步的由来即此。
>
> **推论（同日）**：Python 代理与 Lean kit 在同一箱上给出不同判词时，先按 PR-55 对表
> 两个实现的中间区间（值/一阶/二阶/三阶），确认是**代理松**还是**证书松**；
> **代理失败不得直接驱动 Lean 设计改动**。`15866/LLLRRLR` 的现实例：Python L2 开、
> Lean 三种括线全闭——先对齐代理，再谈修证书。


## §9 支级（析取）证书的 G2/λ_c 口径修订（2026-12-02 用户明批）

**由来**：`wkguesb-centered-card-w1` 的 G2（fat_c ≤2、λ_c ≤1/30）是为**单盒多项式 hull**
设计的。`wkguesb-guard-split-w1` 实测发现：guard 曲面**真实穿盒**（B1 条件真区间
[−12.77,+0.48]，2/2128 正点；B2 [−12.2,+2.06]，14/2128），轴对齐分裂不可判定；而
**支级（析取）证书**在 20 个 outlier 盒 × 8 case 上全部闭合（min lb 0.087–0.120），
每 case fat 1.41–2.20——但 λ/fat 存在 trade-off（负 case λ≈0.006/fat 1.9–2.2；
正 case fat 1.4–1.7/λ 0.24–0.29），**没有任何 case 同时过 strict 两闸**。

**修订（仅适用于显式标注 branch-level / disjunctive 的证书）**：
1. **fat_c**：按**每个 case 的活跃子域**测，阈值 **≤2.2**（单盒证书仍 ≤2.0）。
2. **λ_c**：按**每个 case 的活跃子域**测，阈值 **≤1/30**；同时必须在卡片上**并列报告
   整盒 λ_c** 作为次要指标（不得隐藏）。
3. 证书必须携带 `branch`（case）标签与活跃子域谓词；soundness 必须证明“活跃子域并
   覆盖原盒”（即各 case 的并 = 原盒，或未覆盖部分由其它证书/分裂补齐）。
4. 该修订**只适用于 WKGUESB 支级路线**；用于其它对象/卡片需重新裁定。
5. 相关 ERRATA：pilot `centered.c` 的 atan 二阶系数 `−1/(g0t²)` 应为 `−g0/t²`；修复后
   F2b 7,913/7,913 叶全闭（0 回归），重剖树 708/1,255 → 17/18 叶。production 投影须按
   修正版重算，不得沿用 pilot 的 27,223 叶数字。
6. **ERRATA（`wkguesb-branch-cert-w1`，2026-12-02）**：C 侧 `tm_unary` 的 **atan 三阶
   系数 d3** 写成乘 `t³`，正确为除 `t³`（`(3g0²−1)/(3·t³)`，`t=1+g0²`）；`g0=1` 时偏大
   **64×**（`t⁶`）。最小探针 `atan(x), x∈[0.9,1.1]`：`c3 5.3333… → 0.08333…`（=1/12，
   与 Python `tm3` 一致）。修复后 F2b batch eps **median 0.351×**、5,620/7,914 盒 <0.5×、
   0 盒 >1.5×、闭包标签 **0 变化**；支级 case eps 0.00802→0.00086。此前引用的 C 侧
   eps/fat 数字偏松但**仍 sound**；Python prototype 数字不受影响。支级实测以本轮
   `wkguesb-branch-cert-w1` 的 `data/branch_table.tsv` 为准：λ_case 80/80 PASS
   （max 0.00666），fat_c 34/40 非空 PASS、6/40 marginal FAIL（max 2.271）。

> 用户 2026-12-02 明批「按你建议发」= 采纳本修订（选项 2）。任何使用必须引用本节。

## §10 2026-12-02 性能对齐状态注

- **WKGUESB**：支级证书冻结为 **pilot/R&D**，不继续完整 recut；D1 对 err-zero 下界 **4.09× OVER-BAND** 已记录，不做 P1/P2/P3 消除投资（用户 2026-12-02 裁决）。
- **T11 同叶数**：A1（round 中间量）FAIL——A1a 1.51× 更慢、A1a′ 仅 −14%；Q1 常量 box → 4.78 s。**ERRATA（box-memo）**：216 次/节点是语法引用计数，kernel 对同指针/`let` 只求值一次；Q1 4.15× 是常量 box 同时消灭 4 个 `QI.mul`/入口的上界，不是重复求值；sound box memo ≥ landed（ProbeM 37.7 s 更慢）。A2（证书携带导数通道）成本 GO **5.5–6.8×**（kernel 17.3→2.8 s），但一阶紧度 NO-GO（root `V.lo=−0.3464`，丢 0.57 裕度）⇒ 精确 Hessian 仍必要；**混合证书 `t11-hybrid-cert-w1` FAIL**：97 H + 52 F 数值上闭（`+0.0389247321`）但 kernel **44.9 s**，比一阶 2.31 s 与精确 24.5 s 都慢（olean +43%）；e 通道单独 16.4 s（≈2× 目标且不 sound），Q1 4.78 s 上界因 lazy `decide` 不 force e 不适用；最小 H 集 97、无单节点可删，transport 未实现 ⇒ 当前证书/checker 表示下混合律无效。**Tsk 同机 22.9–34.9× 的差距尚未闭合**。**分支 portfolio 普查（2026-12-03，`t11-branch-portfolio-w1`，零 Lean）**：31/35 第一析取-only 无证书（`0_4_4`/`1_4_4`/`2_4_4` main-only `false_result`、0 叶），分支 portfolio 是唯一路线（cell 级可闭、整盒级 UNRESOLVED）；唯一 completion-grade `4_4_4` 完整树 ≥15.6k 叶 × A2 2.31 s = **10.0 CPU·h = 3.23× HOL 3.10 h（OVER 3×）**；mono200 27–110× 且 HOL `verify_disj_ineq0` 硬编码 `mono_depth=0`；**ERRATA**：mono 车 `--value-mode hol`/`--partial-mode hol` 把 `iabs` 误读成 `df_hi` ⇒ 1_1_1「1,554 叶」作废，abs 2,292 才忠实（2_2_2 mono 3.2× 在 sound 模式仍成立）。**packed T11 探针（2026-12-03，`packed-t11-probe-w1`，已落库 `d884256b7`）**：packed `pCheck` 2^-96 端到端通过 149 节点（无 tags 8/9/11），`t11PackedValid_exists` 与 `t11Exists` 同型；但 **3.18 s/叶 vs A2 2.31（1.37×）⇒ NO-GO，T11 保留 A2**；成本 96% 在 13 个委派 exact `inv/sqrt/atan`；4_4_4 投影 13.78 h packed vs 10.01 h A2（vs 69.8 h S1）。**superseded by `packed-ops-ext-w1`（2026-12-03，已落库 `7b9d984ca`）**：补齐 tags 5/6/10 packed 规则（inv/sqrt/atan）+ domination 后，**T11 checker-only 1.92 s/叶 < A2 2.31（×0.83）**，149 节点零委派；`t11PackedValidX_exists` 与 `t11Exists` 同型、标准三；**4_4_4 8.34 h = 2.69× HOL（3× 带内）**；C549 1.33→1.22、Ox 不变。**T11 debt map（2026-12-03，`t11-debt-map-w1`，零 Lean）**：76 open = **35 模板 triple + 41 直挂**；triple 只覆盖 35/76（46.1%）；4 条 uniform = `1_1_1`/`1_1_2`/`1_2_2`/`2_2_2`（main-only），其余 31 条 branch-required（15 has-4 + 16 other）；**0 条 triple 互蕴含**（1,190 有序对，d-sum 点序 0 对，最近 `1_1_1⇒1_1_2` gap 0.551286 = sol0）⇒ 点序压缩否证；成本 12 条完成级 triple 339.2 CPU·h、41 直挂 census est 298.3 h、23 triples UNRESOLVED（3,025 h 量级）；`1_1_1` 84,021 叶=53.9 h、`1_1_2` 114,170=73.3 h、`4_4_4` 15,632=10.0 h=3.23× HOL（明批）；emitter 顺序 uniform → has-4 → other → 直挂。
- **TaylorCert（2026-12-02 用户定调为近期重点；同日 HOL T1 审计后 v2）**：HOL 每 **pass 叶** 1.402/3.606/2.172 s（全量/OXLZLEZ/TSKAJXY），我方 269.61–338.92 s/叶 ⇒ **D5 OVER-BAND 75–242×**（旧「0.72–0.91×」是每叶比每语句箱，单位错）；D1/D3/D6 = PARITY，D2/D4 = STRUCTURAL-DIFF（下界 500 B/叶；最小叶 olean 1,278,992 B = 2,558×）。HOL `m_taylor_interval` = **仿射多项式 + 全箱 Hessian 区间余项**（`second_bounded:2407-2410`；f/∇f 点区间），机制已在库，缺的是紧数据源与薄检查器。工具=C/Python 生成紧 Hessian/Taylor 数据（不受信）+ Lean `tmCheck` 局部检查 + `soundness`（标准三）；Phase 0 格式/基准（Variant A/B 分列，ε_H/ε_3 分扫）→ Phase 1 Variant A 实例（≤100 叶目标；sound 下限更高则报告重定）→ Phase 2 跨 bank。章程 `docs/taylor-cert-layer.md`（v2）；卡 `taylor-cert-hol-t1-w1/PARITY_CARD.md`。**ERRATA**：「7,318 叶」是 azure 语句箱数（真实 pass 叶 1,601,434），「372.5 s/叶」是每语句箱。**Phase 0 实测（`taylor-cert-format-bench-w1`）**：Variant A ≤100 叶阈值 `ε_H≤13.0`，现 kit 33–98（median 57）⇒ 2.5–7.5×；真实 sup → 7 叶；packed 582 B/叶；Variant B 三阶认证 ~1e40× 超阈 ⇒ 只走 A；`third_deriv.py` T 通道 ERRATA（改用 `bench/ad3.py`）。**生成器（`taylor-cert-gen-order2-w1`）**：C549 `agg_ratio_H=17.15`（差 1.32×、0.0815 s/叶）；Ox fleet 67.36（差 5.2×）；Variant B 认证 T 35/43 箱域守卫失败、膨胀 8.3e4 ⇒ 当前不可认证。**Pilot（`taylor-cert-pilot-w1`，`7b4828c6e`）**：C549 单叶端到端 GO，`e_mem` 0 行缺口（`r.J.e_mem`），14 条 axioms 标准三；成本 22.39 s/322 KB vs 叶 9.35 s/1.28 MB，证书本体 ≈4.3 s 同量级；`pilotCheck` 用旧 `dSlackOk` 搬运 ⇒ 独立净成本待 concrete cert + h_mem trace。**h_mem trace（`taylor-cert-hmem-trace-w1`，`9f1e6709f`）**：通用 `traceCheck_sound` + `h_mem_of_traces`/`shared`，toy `x³+1` 独立于旧 `e_mem`，91 节点 0.78 s；**C549 Jet 通道 A/B BLOCKED**（v/g/e 21 通道无 per-node 区间、`dMul` 加权、守卫；标量 trace 只覆盖 v）⇒ 需 Jet 通道 trace 或 per-node 区间格式。**H_int 收紧（`taylor-cert-tighten-w1`）**：整 prep 箱 3× 线 **按旧分母 PASS（k=0 kit）**——8,608/族 1.24×、378 族 2.03× ⇒ 不需要更紧的 H；**ERRATA（`taylor-cert-unit-audit-w1`）**：like-for-like 3.27×（107 箱实测叶和 995,048），3× 线不过；2.03× 分母全 230、分子只 107 consumer；子箱 ≤100 线 C549 PASS（k=1 9.691 @0.095 s/叶），Ox 未达（TM k=3 17.683 @35 s/叶；union k=4 31.257 @8.53 s/叶；无 sound ≤1 s/叶 且 ≤13）⇒ `UNRESOLVED`（当前表示/预算）；下一步 QTM/float64/符号相消；TM-AD 原型结论已由 `ox-d4-tm2-cheb-w1` ERRATA。**Jet trace（`taylor-cert-jet-trace-w1`，`69b682f19`）**：21 通道检查器 GO，`jetTraceCheck_sound` 完全独立于 `r.J.e_mem`；C549 全箱 BLOCKED——节点 82 sqrt 依赖爆炸核内证死；点箱 93 节点全过、21 项全含；toy `h_mem` + 10 负控；全部标准三。**结论：全箱 v/g 语义不可行，kit 的「点值 v/g + 导数膨胀 + 箱 e」S1 语义是必需的**；下一步 = kit S1 checker（≈300–500 行）+ `stepX` 引理。**S1 checker（`taylor-cert-s1-checker-w1`，`421a63dca`）**：C549 `h_mem` **首次独立证成**（`s1C549Hmem`/`s1C549Valid`/`s1C549_exists`，不消费旧 `e_mem`）；checker-only **1.52 s/叶**，full 4.93 s（hint 3.41 s）= 1.37× HOL 3.606，3× 内；7 条 kernel 负控 + semantic narrow；全部标准三。限制：tags 8/9/11 未支持（Ox 族需要）；C549 tampered `¬h_mem` UNRESOLVED（toy 覆盖）。**T11 generic（`taylor-cert-t11-generic-w1`，`f1fd44734`）**：通用 `NliCert` API + T11 `1_1_1` 149 节点 `t11Hmem_target`/`t11ValidTarget`/`t11Exists`；tag-7 修复（`piLit` a=0 vs `const1Lit` a=1）；**T11 checker-only 16.1 s = 3.74× 超 4.3 s**，full 1.38× 老 exact 17.3 s、5.8–7.0× A2 ⇒ T11 仍走 A2；OMKYNLT adapter gap（2,676 op 非 CSE，928 mul/8 sqrt）。**Ox family（`taylor-cert-oxfamily-ext-w1`，`82ba02959`）**：`s1checkX_sound` + matan/wide atan；93 节点 `vol_t` 切片 8 叶 8 `ValidA`；checker-only **18.85 s/叶**、736 节点外推 **181.8 s/叶 = 50× HOL、16.8× 10.8 s 3× 线** ⇒ per-leaf OVER-BAND；3× 叶数线**按旧分母** PASS（1.24×/2.03×）——**ERRATA（`taylor-cert-unit-audit-w1`）**：like-for-like 3.27×（107 箱实测叶和 995,048），**3× 线不过**；2.03× 分母全 230、分子只 107 consumer。tags 8/9/11 = matan，不是 flat/mud/mudLs；42 条 Ox 债实际是 **atan2/dih**，不是 matan。**packed checker（2026-12-02，已落库 `0917184ba`）**：规则层 soundness 全闭（`wfP`/`coversJet_pMulJet`/权重桥 `wp ≥ w` 单调性/fold 归约/lit7）；C549 节点 82 用 **2^-96** 解决（证书不变）；验收 `c549PackedValid_exists` + `ox0Valid..ox7Valid`；成本 Ox **1.20 s/叶 vs S1 36.6 = ≈30×**、C549 **2.44 vs 7.22 = ≈3.0×**；投影 432 节点 **5.6 s/叶**、736 节点 **9.5 s/叶**（均在 10.8 s 3× 线内）；tags 8/9/11 仍依赖 `pjWfB`（C549/Ox 不用）。**Ox736 集成（2026-12-03，已落库 `084d102f0`）**：432 节点 CSE DAG（无 per-node hints）8 叶 `ValidA`，checker-only **2.43 s/叶**（0.43× 5.6 s 目标、0.22× 10.8 s 3× 线）；736 无 Lean 节点表 ⇒ 投影 4.14/9.50 s/叶。**packed-sound 后 Ox per-leaf 从投影变实测。**
- **LP**：数据叶压缩（`lp-data-leaf-pack-w1`）方案 C PASS：P7 **11.53 MB→45,888 B（Data）/86,952 B（Core+Data）**，全库 **5.82 GB 数据侧/9.21 GB 含证明**。它与此前的 b2 单叶 packed（49× olean）、`lp-sparse-packed-checker`（5.9–58.4× wall/37–145× olean）是**正交层**：证书/检查器 + 语义元数据，可叠加；全库从 recon 的现状 494 GB 降到 9.21 GB。**`lp-generic-sound-w1`**：generic `TermX.soundSp` 落地、P7 瘦叶 olean −36.3%，但 wall ≈0（85.96/88.79 vs 86.95/89.83/88.91，噪声底 4.9 s）——成本不在 65 行重放，而在 align 68.9 s（78%）：内核 `getD` ≈72 µs/cons 步、`alignOkF` ≈10k 访问；全字面 rows/cols/idx/core 后 align 仍 69.4 s，且字面 core ≈283 GB 不可量产 ⇒ ≤15 s 方法层未达，单趟 align 交 `lp-align-share`。
- **hard3 深调（2026-12-03，`hard3-hol-deepdive-w1`，零 Lean）**：HOL 官方 azure **mono 未实现**（`informal_search.hl:129-130` `failwith`；析取对象硬性 mono=0）；差距是每叶成本（packed 是唯一 D5 杠杆），不是算法。IYOUOBF 走 2D γ4 DAG（不复刻 sharp 三案）；829 的 24,690 h 是比值传播，需零 Lean 叶数 pilot；QITNPEA1_1_2 走 675 节点 γ4 DAG。数值/路线见 pq `hard3-hol-deepdive-w1` 行与快照 `~/c17_backup/lane_snapshots/hard3-hol-deepdive-w1/`。**Ox 432（`ox-cover-builder-w1`）**：432 无 sqrt/atan，不能对齐 `dihY`/`gamma4fgcy`；107 改挂值 DAG/Hessian（`AlignKit2.sRoot_f_eqP`）。**wt1（`wt1-full-reemission-w1`）**：原位 T2 NO-GO（0.79× 行/0.85× olean/1.22× wall）；要回行数需 `Wt1LitCheck`。
