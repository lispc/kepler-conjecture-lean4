# priority-queue.md — 当前待办优先级队列（长期维护）

> **维护者**：编排者。每次车道并网、侦察交付或用户裁决后即刻更新；每周对表一次。
> 状态枚举：`在飞` / `就绪` / `排队` / `等用户裁决` / `暂缓（超时/资源暂停，可重启）` / `搁置` / `完成（日期 · commit）`。
>
> **状态口径（2026-11-18 用户指正）**：`UNRESOLVED` 只表示目标尚未闭合，不是判死；
> **timeout 一律先记 `暂缓`，不是 NO-GO**。不自动 resume 只是防重复执行、无头运行和资源冲突，
> 不剥夺以后从 WIP 重启的资格。只有明确反例、可信结构否证或信任约束冲突，才能对
> **某一条具体路线**写 NO-GO；这不等于对应定理为假或其它路线不可行。
>
> **北极限**：`#print axioms Kepler.the_kepler_conjecture_e2e`（`lean/Kepler/Final.lean:22`）
> = `[propext, Classical.choice, Quot.sound]` ∪ 585 条地面 `native_decide` 公理；**零 `sorryAx`**。
> 终局口径与禁造边见 `AGENTS.md` §1–§2。
>
> **2026-11-18 重组**：J 战役后路线图、Text 旧估算/闭包矩阵、旧排产与续990–1242
> 全文日志已移至 [`archive/priority-queue-2026-11-18-pre-nli-math.md`](archive/priority-queue-2026-11-18-pre-nli-math.md)。
> 本文件只保留当前基线、真实在飞、可执行队列、待裁决和最近日志。

> **2026-11-27 工具链迁移（用户裁决）**：默认已切 **Lean 4.36.0** + Mathlib
> `fc4f59e`；默认构建 = Text-only `KeplerText`（`Kepler.TextCapstone`，闭包 885
> 模块；2026-11-28 结构重构前为 868，NLI P1 后 885）。本文件下述 589 / 46-sorry 指标是 **4.32 legacy artifact** 的口径
> （`lean/.lake-432/` 保留 + git 历史），4.36 下 NLI/LP/Tsk/CertShards 不默认编译。
> 迁移细节与构建账本见 [`MIGRATION-436.md`](MIGRATION-436.md)。
> **2026-11-27 收线**：4.36 Text 锥 **885/885 oleans**（NLI P1/P2 后；P2 的被搬模块
> 不在 Text 锥，olean 集合无变化）；`#print axioms Kepler.Assembly.textCapstone`
> = `[propext, Classical.choice, Quot.sound]`。

**当前实测（2026-11-27 仪器重跑，基线 AR）：仓面 SORRIED 48（`4bcbd7ad`），根面 589 = 585 native + 标准三 + `sorryAx`。历史：基线 AQ @`e4c384e6`（2026-11-18）51；wt2A 49（`1ec06b28`）；wt1 48（`4bcbd7ad`）。2026-11-30 声明级：`nliRestRQWUDDU` 真证落库（`d579b5ea`）⇒ 48→47；`nliCell3QZECFICwt0` 真证落库（`dfa7d044`）⇒ **47→46**；同日 `direct-split-w1` 落库（`088cc10c`）四直挂拆 **496 条具名子债** ⇒ 记账粒度细化、锥传导口径 **46→542**（债务实体零新增）；再同日 `ox3q1h-linarith-w1` 46 条 Ox 线性真证落库（`6ed400a5`）⇒ **542→496**、`terminalv11-close-w1` 5 条 T11 真证落库（`c25ef645`）⇒ **496→491**、`t11-engine-leaf-w1` 19 条 T11 ENGINE-LEAF 真证落库（legacy T11Glue 粘合）⇒ **491→472**；`K_REACH/MODULES` 仍是基线 AR，仪器复跑待下一轮**：

- cone **`K_REACH 315,346` / `SORRIED 48` / `K_AXIOM 585` / MODULES 9,034 / UNIVERSE 387,267 / COVERAGE 81.4286%**；
  口径 II **290,368 / 48 / 585 / 335,356**（2026-11-27 重跑；TSV 9,686 行）。
- **跨基线不可比**：`K_REACH` 从 AQ 2,108,657 降到 315,346 是 2026-11-19 cases 压缩
  （`CQITNPEAx3725403817` 的 2,777-shard replay 树 → 3 张 Bernstein 叶，源 −97.6%）；
  口径 II 从 39,125 升到 290,368 是 wt1 生成证书（`Text.TaylorSecond` ~251k 声明）
  入锥。债务轴看 SORRIED/AXIOM，不看树大小。
- **SORRIED 472（2026-11-30 声明级，`t11-engine-leaf-w1`：19 条 T11 ENGINE-LEAF 真证落库 `786332a9`；前值 `c25ef645` 491）
  = Assembly 472 + Text 0**；文件直挂口径同为 472（`Nli.lean` 442 + `NliKcblrqcSplit.lean` 30，
  `declaration uses sorry` 警告精确吻合）。
  构成：37 `nliRest*` + 4 `nliTsk*` + 4 直挂（`nliKcblrqcIneqDef` / `nliLpIneqs` /
  `nliMainNonlinearTerminalV11` / `nliOx3q1h`，陈述冻结仍传导 sorry）+ **426 未闭子债**
  （184 Ox γ4 + 127 LP + 85 T11 + 30 Kc）+ 1 hLP；已真证子债 70 条
  （46 Ox 线性 + 24 T11）。
  **桩口径注（`nli-debt-atlas-w1`，2026-11-30）**：机读台账 472 = 37 rest + 4 Tsk +
  **5 `*Ids` 桩** + 426 子债；与本节「4 直挂 + 1 hLP」总额同、成员不同（4 直挂由
  `*Ids`/子债装配、hLP 为 `:= by sorry`，均非 `:= sorry` 桩）——**两种分解不可互换**。
  `python3 scripts/nli_debt_atlas.py --check` 即该校验（含 pq 472 正则对账刹车）。
  **口径注（2026-11-30 编排者核对；同日 ERRATA 修正）**：本节 472 是**验收锥**
  （根面/`textCapstone` 证明项）口径。全树源码 stub ≈**20.25k** = **19,314** LP 叶骨架
  （`Kepler/Text/LP/LPLeafRoot*`，deferred-compute、未建 olean、不在 Text capstone
  闭包）+ **444** Text 锥声明（官方 `scripts/sorry_census.py` 口径；**此前本注写的
  「79」是窄 grep 行命中、漏 85%，已 ERRATA**；`text-noncone-stub-cleanup-w1`
  `bf4bdb7f` 删 73 条后 ≈**371**；`text-noncone-stub-cleanup-w2` `4cbd06fd` 删
  256 条后 ≈**115**）+ 476 NLI。「Text 0」指 capstone 证明项零 sorry
  （`#print axioms` 标准三），**不是源码 token 数**；Text 444/371/115 均不在验收锥内，
  闭合/删除不改根面。
  记账链：46（`dfa7d044` wt0 真证）→ 542（`088cc10c` 四直挂拆 496 具名子债，粒度细化
  零新增）→ 496（`6ed400a5` Ox 46 线性）→ 491（`c25ef645` T11 5）→ **472**（本件：`t11-engine-leaf-w1` T11 ENGINE-LEAF 19）。
  历史：47（`d579b5ea`/RQWUDDU）、48（2026-11-26 wt1 真证；2026-11-27 仪器确认）；
  `nliCell3*` 已全闭（sqrt8 / wt2A / wt1 / **wt0**）。
- 根面 **589 = 585 native + 标准三 + `sorryAx`**；基座 585 未动。wt2A 已闭只减 sorry 源（50→49）。**2026-11-23 池归零后编排者亲跑复现 589 同集（585/585 在册、UNEXPECTED 仅 `sorryAx`；续1425）。**
- **运行态事故（2026-11-19，`lp-packed-single-leaf-w2`）**：主仓
  `lean/.lake/build/lib/lean/Kepler/LP/` 有 **969 个自指符号链接**（193 `.olean`、194 `.ilean`、
  194 `.trace`、388 `.hash`），由 farm 父目录穿透后 `ln -sfn` 误替换；`W6Align/` 幸存。
  **1,150 个 tracked LP 源文件无损、主仓 tracked 无改动**；上述基线仍是最后实测。
  **二次事故（2026-11-19 晚，PR-49）：rsync 从链接式旧池回灌把 36,198 个真 olean 变自指死链**，
  死链已全清、**v4 重编链在跑**（PID 31920，3,331 件断点续跑、3 槽并行，ETA 今晚；§8 续1308–1312）；
  根面/Assembly/Final 验收 2026-11-23 起可复跑：池 missing=0（恢复链 13:53 收线），编排者亲跑根面探针 589 同集（续1425）。
  修复链由编排者跑；禁止擅自 `lake build` 全量重建。事故报告在车道快照 `INCIDENT.md` 与登记册 PR-49。
- 仪器原样：[`e2e-reachability-map.tsv`](e2e-reachability-map.tsv)（9,686 行；基线 AR 2026-11-27）；
  历史基线叙事：[`e2e-reachability-map.md`](e2e-reachability-map.md)。

核心阅读：[`hf-proof-map.md`](hf-proof-map.md)（证明主线）、
[`nli-campaign.md`](nli-campaign.md)（nli 数学路线与负结果）、
[`handoff-2026-11-18.md`](handoff-2026-11-18.md)（复现命令、易失池、快照索引）。

---

## 0. 当前里程碑

| 里程碑 | 当前状态 | 下一步 |
|---|---|---|
| M0 / 根面与可达图 | **wt2A 后仓面 SORRIED 49 / AXIOM 585**（`1ec06b28`，2026-11-20；根面 589 HEAD 精确态复现于 `84c3b4b4` 后，§8 续1425/1428） | 所有落库后重跑仪器；数字只在本文件头和地图维护 |
| M1a / Text 清债 | **完成：Text 0** | 不重开旧 Text 战役；历史矩阵见 §2.1d |
| M1b / 接口 | hTC 0；**hNL 471（37 rest + 4 tsk + 4 直挂 + 426 未闭子债）+ hLP 1**（SORRIED 472 @`t11-engine-leaf-w1`；已真证子债 70 = Ox 46 线性 + T11 24，直挂整件仍传导 sorry） | 主攻 nli 数学压缩；LP 独立处理 |
| M2 / 信任基座 | 585 定格；manifest 数据源/生成器钉定已完成 | 抽样 replay、Docker 一键复现与最终公理断言，重算窗口另批 |
| M3 / 北极限 | **472 = 471 `nli*` + 1 hLP**（拆债 542 → Ox 46 → T11 5 → T11 ENGINE-LEAF 19，@`t11-engine-leaf-w1`；sqrt8、wt2A、wt1、RQWUDDU、wt0 已闭） | 先数学归约与复用，再证剩余计算核心；不以生成行数作为进展 |

### 0.1 剩余债务边界

- **hNL**：48 条。逐条路线和已证负结果以 [`nli-campaign.md`](nli-campaign.md) 为准；
  当前新侦察集中在二阶代数凹性、同盒联合包络、Bernstein 后端。
- **hLP**：`lpArchiveCertificatesDebt`，待证 42,889 条 bound 叶（189 infeasible 已闭）。
  **现有 bound 叶已经使用 `Y/D` 对偶向量 + `checkDualCMTF` 弱对偶检查 + `by decide`**；
  后续应审数据表示、内核归约和 olean 成本，不是重新发明 dual checker。
- `nliLpIneqs` 与 `nliKcblrqcIneqDef` 属 LP-gated 债，不能指望 γ4 路线顺带关闭。

---

## 1. 在飞

证明车道施工期间主仓 tracked 零改动；编译走 3 槽信号量 + guard 护栏（≤3 lean ∧ ≤24 GB ∧ pressure<2）。
每车道仍 ≤1 Lean，车道快照在 `~/c17_backup/lane_snapshots/<lane>/`。历史在飞表原文见
[`history/priority-queue-inflight-2026-11-26.md`](history/priority-queue-inflight-2026-11-26.md)。

| 车道 | 回执 | 唯一目标与止损 |
|---|---|---|
| `nli-numeric-landscape-w1`（可信数值证书调研） | **收线（2026-11-29；`agent_9e72244e`；零 Lean；快照 SHA 4/4 OK）** | 关键判词：**“Lean 算术比 HOL 退步”不成立**——wt0 134.34 s 里算术只占 0.001%，72.9×/136.8× 是逐字面量声明物化成本。**两条轴**：wt0 叶数 1:1、单叶 73×；WKGUESB 100,000 叶（92,952 TM+7,039 plain+9）vs HOL 234 叶 = **427× 叶数**，但单叶便宜 ~100–130×，净 4.07×。**别人怎么做**：CoqInterval 反射+VM，同题比 HOL `verify_ineq` 快 **8–74×**，证明项 2 步；Isabelle codegen oracle（`Approximation.thy:981`，Flyspeck 枚举 8 条 `by eval`）；HOL LCF 不落 proof object。**Lean 侧**：LeanCert 2026（kernel/native 双模式）、Mathlib `inclusion`、`bv_decide`（verified LRAT+1 公理）；**无**公开 Flyspeck NLI Lean 移植/Lean-vs-HOL benchmark。**路线**：R1 一叶一 verified checker（Int/2^256 重算）= 首选（checker 在飞）；R2 合并字面量 ≤1.5×；R3 高阶 Taylor/仿射修叶数轴（**ERRATA 2026-11-29：3–6 阶实测 NO-GO；QITNPEA 的 62× 是 order-1 replay，order-2 SAFE-CSE 已 312/309 = 1.01×；真正杠杆是 order-2 *centered* 312→1；WKGUESB 非阶数可达**；需 SF/DEF-FIX + 卡）；R4 native ~300× 仅对照（违反 §2）。产物 `~/c17_backup/lane_snapshots/nli-numeric-landscape-w1/{LANDSCAPE,WHY-LEAN,RECOMMENDATION,SOURCES}.md` |
| `nli-hotaylor-recon-w1`（高阶 Taylor 叶数探针） | **收线（2026-11-29；`agent_f54374bc`；零 Lean；快照 SHA 全验）** | **Taylor 3–6 阶 = NO-GO**（两对象 0× 叶数、per-leaf 3×–33×）；真正的杠杆是 **QITNPEA order-2 centered**：当前 bound 的 Hessian 通道比真 Hessian 宽 **107–192×**、6,552/6,552 区间跨零；根盒 order 1 不过（+4.0e-3）、**order 2 过（−2.769e-2）⇒ 312 → 1 叶**（remainder 30× 松则 8 叶），per-leaf 1.04–3× ⇒ net **13–104×**。**ERRATA**：QITNPEA 的 62.2× 是 order-1 `bb_arb` replay；order-2 SAFE-CSE 已 **312/309 = 1.01×**。**WKGUESB**：remainder 占 93.6%，但嵌套链实测 k: 7.56→…→**0.45** ⇒ 渐近是 guard/branch-point 项，不是 Taylor 幂；74× 叶数余量属 divisor-validity（47% 内部节点 `div越零`），非阶数可达。**边界**：1 叶结果是采样/乐观 remainder，需严格证书；13 个 atn-blocked 叶是 range-reduction 问题，与本结论正交。产物 `~/c17_backup/lane_snapshots/nli-hotaylor-recon-w1/`（66 文件/3.3 MB；`HOTAYLOR_RECON.md` 463 行；`DATA/run_all.sh` 可复跑） |
| `qitnpea-centered-card-w1`（QITNPEA centered 六维卡） | **完成：UNRESOLVED 预注册（2026-11-29；`agent_48fcd500`；零 Lean；快照 SHA 14/14 OK）** | **判定 UNRESOLVED，不是 Lean pilot 的 Go**。真函数 box-sup R3 在根盒 = **3.76× 点值**（2.2659e-2 vs 6.0235e-3）⇒ 根 bound −1.106e-2 < 0，1 叶在采样下仍成立，但离 5.60× 预算只剩 **1.49×** 余量。**最大未决 = DAG-certifiable R3**：56 个三阶偏导经 416 节点区间 DAG 传播的膨胀从未测；`ddf` 先例 17.2–24.7× 幅值 / 107–192× 区间 ⇒ 可能 3–28+ 叶。D1 = **STRUCTURAL-DIFF，不是 1:1**（整盒 1 证书 vs 309 pass/308 glue；1 叶 ≤5×、3 叶 10×、8 叶 30×、28 叶 100×；309 本身是污染搜索叶数，正确 replay 312/311）。D5 **口径分叉**：墙钟 1 叶 0.458–1.328×（WITHIN-BAND）/ `墙钟×核数` 3.42–9.92×（OVER-BAND）；当前 312 叶 138.1× 墙 / **1,031× CPU**。D4 字面量发射是自身下界的 370–1,070×，只有内核重算 checker 可能接近。**下一步零 Lean 决胜探针：order-3 interval jet 测 `R3_cert`，与 5.60× 预算比**（1–2 天）。产物 `~/c17_backup/lane_snapshots/qitnpea-centered-card-w1/` |
| `wt0-generic-sound-w1`（通用 `checkNLI_sound` pilot） | **完成（2026-11-29；`agent_b7bbbee2`；≤1 Lean；`checkNLI2_sound` 闭合；标准三；net 8.9 s，2.4× over 2×）** | **`NLI2.checkNLI2_sound` 闭合**（`GenericSound.lean` **425 行**，标准三、零 sorryAx）；wt0 实例 = **一个 `decide +kernel` + 一次定理应用**，264 个 `JetEq` 链消失。独立复编：shell 3.19 s/38.15 G；leaf 3.17 s/38.5 G；`Wt0Instance` 12.12 s/155.9 G ⇒ **net 8.9 s/117.8 G，6.69 GB**；`wt0_generic_pass` 标准三，`hcheck0` [propext, Quot.sound]，`hstep0` 标准三；82,626 B 源/3.14 MB olean。**仍 2.4× over 3.7 s**，但已是 JetEq 叶 net 11.2 s 的 **0.76×**。成本分解：fold data 3.0 s/25.9 G；fold root 的 `dSlackOk` 8.1 s/85 G（kernel 每次投影重新 force fold）；literal root 的 slack ≈0。**修法**：cert 携带 per-node jet 字面量 + `evalStep2` 校验；原型因 `dag_grid.json` 的 emitter 通道与 checker `dOp` 在 node 44 `e00/e10/e11`、45 `e11`、58 `e00` 不一致而回滚，cert 必须从 checker（`s_264`）产出；预计 **~3.0 s net，进 2×**。**caveat**：`wt0_generic_pass` 是关于 `(sRoot …).f`，不是 emitter 的 `f263`；两者同函数但 `= f263` 在默认 `maxRecDepth` 下非 `rfl`，需 nf-alignment。主仓零改动、SORRIED −0、未落库。**ERRATA（2026-11-29 literal 轮）**：上句“预计 ~3.0 s net，进 2×”被实测否证——per-node 字面量 2.1× 回归、root literal ≈ baseline、net 9.35 s；根求值地板 ≈5.1 s > 3.7 s。详见下条 `wt0-generic-literal-w1` |
| `qitnpea-r3cert-probe`（DAG-certifiable R3 探针） | **完成（2026-11-29；`agent_45bb31af`；零 Lean；快照 SHA 全验）** | **1 叶路线 = NO-GO（不是超带，是根盒不可认证）**：order-3 interval jet 在 141/415 节点停于 `inv(sqrt(4·x_i·DELTA))`，`DELTA` 区间 `[114.05,580.27]`（67% 相对宽）⇒ `sqrt` 包络 `[-112.3,298.0] ∋ 0` ⇒ `R3_cert(root)=+∞`。**N13 叶盒 `R3_cert=5.8597e-3`**（叶点值 106.1×，但只占根预算的 0.1738）。**实测 106 叶路线 = GO-CANDIDATE**：用 `f(c)+q_max+R3_cert(B)` + 自适应二分，106 叶闭全根盒（max depth 10，最坏余量 4.68e-4），比 312 叶基线少 2.94×；但每叶 105 通道 vs 28 ⇒ 证书内容 **11,130 vs 8,736 = 1.27× 回归**（WITHIN-BAND，须声明并给消除计划）。`q_max` 必需（106 叶中仅 1 叶靠 plain `VB` 闭）；96.6% 根 R3 来自 6 个 `DIH_i` atan 分支。下一步：Bernstein-DELTA / `atan2` 改形（零 Lean）看能否压 DIH 膨胀，或 card v2（106 叶）。产物 `~/c17_backup/lane_snapshots/qitnpea-r3cert-probe/`。**ERRATA（2026-11-29 DELTA 轮）**：`DELTA` 真值上界是 **518.048343**（下界 171.789482，两端点都在角点取得），不是 580.3；580.27 是 mul-tree 包络上端。后续 natural ranges + exact poly 把 106 叶/1.27× 修到 **73 叶/0.877×**；根 R3 有限 72.7083 但仍是预算 2,156×，1 叶仍死 |
| `qitnpea-centered-card-v2`（center order-3 六维卡 v2） | **完成：OVER-BAND，记录并暂停（2026-11-29；零 Lean；快照 SHA 5/5）** | 73 叶/105 通道/227 节点；**D5 墙钟 33.5×–121.2× HOL（point 66.3×）**，CPU 250×–905×；3× 带只允许 **1.8–6.5 叶**，73 叶超 11–40×；D4 66.6 GB [EST] vs literal 下界 106.2 MB = **627×**；D1 `STRUCTURAL-DIFF`（73 证书 vs 309+308；sound 312+311）；D6 `UNRESOLVED`（未建）。判 **OVER-BAND**，不投 Lean；卡片 `~/c17_backup/lane_snapshots/qitnpea-centered-card-v2/PARITY_CARD_QITNPEA_centered_v2.md` |
| `wt0-fused-checker-w1`（fused single-read checker） | **完成：NO-GO（2026-11-29；≤1 Lean；快照 SHA 全验；编排者独立复编 13.25 s/160.6 G/0 error）** | 目标 ≤5.53 s/pass 未达：fused net **9.2–9.8 s** vs baseline 9.82–9.87 s（instr +0.4%，净中性）；soundness 已证（`checkNLI3_imp_checkNLI2`，复用 `checkNLI2_sound`），标准三、零 sorryAx；`checkNLI2`/`Wt0Instance` byte-identical。**决定性上界**：把所有 inv/sqrt side-condition 去掉的 unsound ceiling 仍 **8.50 s = 4.6× HOL**，比 5.53 s 高 **1.54×** ⇒ **no fused-read variant can reach 3×**。根因：Hessian 单通道 **56.9 G**、slack **62.3 G**、elaboration 2.7 s、侧条件重算 15 G。**剩余唯一杠杆 = DAG 分段**（last 40 nodes **63.6 G**；prefix 224=21.6 G vs 264=85.2 G），需 generic root-`JetEq` 提取 + 分段实例 **~250+ 行**，超本轮 stop-loss。主仓零改动、SORRIED −0、未落库 |
| `wt0-align-w1`（`f263` 对齐） | **完成：PASS（2026-11-29；≤1 Lean；快照 SHA 51/51；编排者独立复编 57.30 s/1.31 T/8.51 GB/0 error）** | 默认 `maxRecDepth=1000` 下证 `sRoot_f263 : (sRoot …).f = f263`；`wt0_leaf_f263`/`wt0_leaf_f263'` 标准三；`wt0_leaf_generic` byte-identical；零 sorryAx。**ERRATA**：根因不是 `Nat.sub`（字面量 `0 = 263-1-262 := rfl` 通过），是 `List.length`（`bigL.length = 264 := rfl` 失败）；`idxAt` 同时绕过 length/sub。**成本**：`Wt0AlignP` 57.3 s / 1.31 T / 8.51 GB；proof 无 `wt0Cert.lo/hi/cq/wq` 引用 ⇒ 若 264 节点/cQ/wQ cell-shared 则可一次对齐；80 pass + 一次对齐 ≈5.46× wall。主仓零改动、未落库 |
| `wt0-cell-pilot-w1`（2–3 pass cell packaging） | **完成：PASS（2026-11-29；≤1 Lean；快照 SHA 43/43；编排者独立复编 25.76 s/312.7 G/6.90 GB/0 error）** | 3 passes（id 9/80/158）共享 `sRoot_f263_share`，无 per-pass `Wt0AlignP`；函数/DAG/`hfoldP`/`hpos`/`hpre`/`f263` 对齐可共享，**但 9 个 sqrt 端点与 cQ/wQ 不可 cell-shared（R1 卡假设被推翻）**：pass-0 节点共享 79/80 失败，union-widen 61/80 失败。cell marginal **7.10 s/pass**；cell D5 `(80×7.10+58.35+4.60+3.38)/147.508 = 4.30×`（5× 内）；per-pass 对齐会 35.5×。cert 源 7.5 KB/pass → **603 KB/cell**（R1 24–58 KB 的 10–25×）；olean 155 KB/pass → **38 MB/cell**（R1 0.07–0.35 MB 的 108–542×）。仅 3/80 kernel-checked，77 靠 exact replay；6 matan 仍假设、79 glue 未动。主仓零改动、未落库 |
| `wt0-dmatan-w1`（matan tag = tag 8） | **完成：PASS（技术）/ 代价 OVER-BAND（2026-11-29；≤1 Lean；快照 SHA 177/177；编排者独立重建 9/9 RC=0、0 error）** | tag 8 `dMatan`/`stepMatan_sound`；6 个 matan 节点（68/122/172/206/229/253）全部无条件，`MatanOracle` 删除；`checkNLI2`/`checkNLI2_sound`/`stdStep`/`stdStep_sound`/`fold_sound`/`NNode2`/`NLICert2`/`SJet`/`NLCtx` 9 条签名与 baseline 独立 `#check` diff **逐字节 same**；leaf 结论逐字同、假设 6→0；`wt0_leaf_e2e`/`wt0_leaf_f263`/`sRoot_f263`/`hfP`/`wt0_generic_pass`/`stepMatan_sound` 标准三、零 sorryAx（编排者亲跑）。**实测代价**：leaf 12.33→**28.41 s / 320.4 G**，六节点 **+13.3 s/+161 G ≈2.2 s/node**；root slack 6.304e−3→**4.703e−3**（保留 74.6%），node 229/253 bracket 因只能用 child 外舍入区间而显著变宽。**判词**：按 5.07× 同一 net 口径 **≈13.5× HOL**（raw 15.4×；lane 自报 11.7× 系把 net 比率乘 raw 墙钟比，**ERRATA** 低估）⇒ **wt0 单叶 OVER-BAND；已批 5× 只覆盖 oracle 形态，而 oracle 形态不能关债**。cell pilot 4.30× 同为 oracle 形态，含 dMatan 外推 ≈11.9× ⇒ **80-cell 不得按 4.30× 派单**。主仓零改动、SORRIED −0、未落库 |
| `wt0-cell-80-w1`（wt0 80 pass + 79 glue + bank） | **完成：79/80 PASS + 1 BLOCKED；cell0 D5 9.62×（2026-11-29；≤1 Lean；4.32；快照 SHA 167/167；编排者独立重建 glue/bank）** | **Phase 0（4.36）**：廉价 P3 叶拼出（`Wt0Instance` 20.99 s、`Leaf` 3.24 s、标准三），但 `sRoot_f263` 的传输在 4.36 下 6 种消费形式全撞 maxRecDepth（`rw [←h]`/`simpa`/`▸`/`have`/`congrArg`/局部重推）⇒ **非单点、回退 4.32**（`TOOLCHAIN.md`）。**Phase 1**：`CellShare8` 497 行；80 pass 分 4 模块 **1,314.68 s / 16.04 T / 9.34 GB**；**79/80 无条件标准三**；**pass 79（id 158, `RRRR` 深角盒）kernel 拒绝**——`dMatanOK` 6 节点全拒（加宽值盒下端点负，−1.59e−3…−1.66e−1），盒比深层叶宽 4–16×；python 模型 80/80 fold+slack（最差 3.544e−3）⇒ 表示/证书极限，非数学假命题；pass 79 以显式 `hcheck` 假设交付。marginal **16.23–16.39 s/pass**（比 pilot 7.1 高，真实 tag-8 `dMatan` 每 pass 多 6 节点 ≈9 s）。**Phase 2**：79/79 glue（单坐标 1-D 切分，机器复核 hull/体积/轴 3/4/5）`Cell0Glue` 19.13 s；`cell0_root (h79)`/`cell0_hcell0` 标准三；bank `nliCell3QZECFICwt0_of_cell0 (h79) (hbridge) (hrest)` 标准三，**3 个显式假设**：R1 `pc3 y = f263 ![y²]`、R2 cell0 之外的区域（bank 盒共 8 cell = 520 pass + 512 glue，cell0 只 1/8）、R3 `2·hminus ≤ 2.4635088…`（现 `nb17` 差 1.1e−5）。**D5 cell0 = 1,419.44 s / 147.508 = 9.62×（OVER-BAND，优于 72.9×，差于 oracle pilot 4.30×）**；D3 3.62×（OVER-BAND 1.21×）；D4 30.2 MB；**D6 163 声明全标准三、零 sorryAx**（编排者复编 `Cell0Glue` 19.03 s / `BankCell0_432` 3.59 s + probe）。主仓零改动、SORRIED −0 |
| `nli-6d-lift-w1`（6D Steps 1–3） | **完成：PASS（2026-11-29；≤1 Lean；4.36；快照 SHA 85/85；编排者独立 probe）** | **`Kepler.Text.TaylorSecond.NLI6.checkNLI6_sound` = 标准三、零 `sorryAx`**（编排者独立 `#print axioms` + `#check`：`∀ pre cert ctx sStep, hstep → checkNLI6 pre cert = true → ∀ x ∈ ctx.D, 0 < (sRoot …).f x`）。模块：`TaylorN` 407（默认 heartbeats）/`Jet6` 196（full-matrix `e`、`eL`、`d*`）/`Jet6Check` 66/`Sem` 623/`Steps` 448（**零 `fin_cases`**，3D 27 处）/`Sound` 470/`Probe` 162。**小型 6D decide**：`toyCheck=true` + 负控 `badCheck=false`，默认限额（无 maxRecDepth 绕法），`[propext]`；Δ **0.08–0.20 s / 1.14 G instr / +41 MB**（≈0.19 G instr per 28-channel node）；Probe 全模块 **3.85 s / 44.08 G / 5.93 GB**（编排者复编）。**3D 路径不变**：未改共享模块；池 olean `GenericSound 890661e1…`/`Wt0InstanceND 9ed6158e…`/`Wt0Check b0f60529…` 与基线一致（编排者对哈希）。偏差：`dErr` 用全二重和（同精确值）、`Sem` 623 超 600 一行、无具体 `stepMatan`、probe 用 sqrt、Taylor 重述、op=9 仅 arm 1。**Step 4 剩余**：`matanSJetN` ~70 行、6D emitter、`checkCell6`、首个真实 6D 叶实测（73 s/叶仍 open）。主仓零改动 |
| `wt0-pass79-fix-w1`（pass 79 盒细化） | **完成：BLOCKED（2026-11-29；≤1 Lean；4.32；快照 SHA 24/24；编排者独立复编 3 探针）** | **所要求的细分不存在**：P79 顶角 `(hi,hi,hi)` 处 6 个 matan 的 child 真值为负（node 67 `−8.191444713e−4`、node 205 `−4.539610125e−2`，精确分数）；`dMatanOK` 要求 `0<A.v.lo` 且 `0<(dVB A).lo`，`dVB` 是子盒可靠包络 ⇒ 任何含该点的闭子盒必 `dVB.lo<0`，与切分无关。收缩 `w/2^k`（k≤10）六节点全拒、root slack 恒正（1.542e−2…1.671e−2）；4×4×4 网格 60/64 过，失败恰顶角 4 格；偏心 cert 全拒。Kernel：`C16check_false`（角盒）、`L16check_true`（低角对照）、`P79orig_check_false`（shipped），均 rc=0/`[propext, Quot.sound]`；精确模型逐字复现 pass-0 slack `3.815766639793401367e−3`。⇒ 0 子盒、pass 数仍 80；`cell0_root`/`cell0_hcell0`/bank 保留 `h79`；D5 增量 0。**当前 cheap-P3 正支表示的 NO-GO，非数学假命题**（角点 `f263=1.671170015e−2>0`）；需负支 matan DEF-FIX/新定义（4.36 Text 先例 `W1DC_15867_LRRRR_zero_0.lean:29-43`），待用户裁决 |
| `wt0-matan-neg-w1`（负支/跨零支 matan DEF-FIX） | **完成：DONE（2026-11-29；≤1 Lean；4.32；快照 SHA 137/137；编排者独立重建 7/7）** | **pass 79 无条件**：新 `Wt0MatanNegSound`（390 行，9 定理标准三）+ 三支 tag-8 `dMatan`（正支 byte-identical；负/跨零支 order-9 artanh，**无 sqrt 数据、无 tag 9**）；`C16check_true`/`P79ncheck_true`（ **shipped cert 文本未改**）；`Cell0Passes4` 的 `P79hcheck`；`cell0_root`/`cell0_hcell0` 无条件；`Cell0Glue`/`BankCell0_432` 去 `h79`（`hbridge`/`hrest` 保留）；**Audit80 163 声明全标准三、0 sorryAx**；源码 diff：passes 0–78 **229,864 字符** + P79 cert **11,089 字符** byte-identical。成本：pass 模块 **1,333.98 s**（+1.5% vs 1,314.68），D5 **9.60×**（vs 9.62×）；`maxHeartbeats 4e6` 已披露（同所有 landed TaylorSecond 模块，无 `maxRecDepth`）。主仓零改动。剩余：7 sibling cells（440 pass + 433 glue）+ R1；R3 的 `2·hminus` 界不在本定理签名（状态不变） |
| `tsk-opt-b-realize-w1`（Tsk Design P 实叶 pilot） | **完成：GO-CONDITIONAL（2026-11-30；≤1 Lean；4.36；快照 58 文件 + SHA256SUMS，0 symlink；主仓零改动 @`ed4e8fa2`）** | **floor 2.39 s ≤2.62 PASS**（L0 F16 S=64；编排者独立复编 5.99−3.66=2.33；模块 5.90）；**真实 landed AST（N=128/2048）floor 15.74 s FAIL** ⇒ N=16 政策必须，且全 6,612 叶须重检；K 274.4/201.1 ≤550（**B 的 K=40–70 ERRATA**）；straddle **21.17 %**（非 15 %），回落 landed 30.20 s（编排者 29.69 s）；投影 **14.57 CPU·h = 2.31× HOL（WITHIN-BAND，1.84× 未达）**，direct-only 1.72×、landed-N 6.28×；D1 0.877× PARITY。**修 m2b 真 soundness 缺陷**（`.trans` arctan 导数 `ofDOne=0` → 162 条证书化网格倒数）；**m2b 的 STOP 口径错位**（模块 wall vs floor；需用户裁定）。硬前置：N=16 全族重检 + S1/S2 闭包（~680–960 行 + S2 政策）；`pt_pos` 是**条件定理**（hM/hDual/hHW/hLin）。不量产/不落库。数字见 `docs/compile-speed.md` §3.6。**补记（2026-11-30）：其 `PointTMFG.lean`（785 行）已作为 S1 前置落库 `890d5c0b`（与交付 sha `7c56a41c…` 逐字节同；4.36 亲编 rc=0）** |
| `txqtpvc-6d-w1`（TXQTPVC 6D） | **完成：BLOCKED（债务未闭；mirror kit GO 2026-11-30；≤1 Lean；4.36；快照 34 文件 + SHA256SUMS，0 symlink；主仓零改动 @`727eb9e7`）** | **statement 真**（20k random + 65,536 grid + 64 corners，0 全六假），但 workorder 路线被证伪：存在 **pocket**（y1∈[2.477,2.544]、y4∈[2.80,2.828]、y2..y6∈[2,≈2.33]），disjuncts 2–6 全假、**只有 γ23>0.0171 真**（γ23≈0.059，margin +0.042）⇒ 任何证明必须证 γ23 下界；dih 失败区是弯曲 5-D 带，非 y4 slab（vertex-only cover 103 leaves/46 unresolved）。**交付**：`Mirror` 331 + `Eta134` 198 + `Demo` 52 + `Gate` 57 = 638 行；独立复编 4/4 rc=0、0 error、0 sorryAx、标准三；`txqtpvcPocket` 作为显式 Prop 留下。修首版 gt 证书形状（`T0²Δ4²−4x1Δ` 过强 9× → `T0²·4x1Δ−Δ4²<0`）。不落库；`nliRestTXQTPVC` 仍 sorry，SORRIED 46 不变。**ERRATA（`gamma23-solidangle-w1`，2026-11-30）**：`txqtpvcPocket` 作为**无条件 Prop 为假**——反例 `y=(2.60,2.40,2.38,2.79,2.40,2.39)` 给 γ23=0.012284 <0.0171（dih 出窗；bank 由 disj4/5/6 成立）；修正叶须带 `1.946≤dih≤2.089`；`reference/flyspeck/` 无 T5/G1-G2 solid-angle terminal，「800–1200 行 terminal」前提被证伪；剩余路线见 `gamma23-solidangle-w1` 行 |
| `rqwuddu-432-port-w1`（RQWUDDU 4.32 port） | **完成：GO / 已落库 `d579b5ea`（2026-11-30；≤1 Lean；4.32.2；快照 33 文件 + SHA256SUMS，0 symlink）** | 4 模块 1,519 行 port；**port delta = 1 行 import**（`PackingAuto21.Part01`→4.32 monolith，同 `bank_RQWUDDU`/`eta_y`；其余三模块 byte-identical）；`Nli.lean` +import、`nliRestRQWUDDU := Kepler.Nli.Rqwuddu.rqwudduClosed`（陈述不变），`:= sorry` **54→53**。编排者独立落库闸（4.32.2 islands，`lean -o` 回灌 `.lake-432`）：kit/verts/eta/close/nli rc=0、0 error、0 sorryAx；`#print axioms` 两条均 **`[propext, Classical.choice, Quot.sound]`**；`Assembly`/`Final` rc=0；**根面 589 = 585 native + 标准三 + sorryAx（形状不变）**。**SORRIED 48→47（46 nli* + hLP）**。缺陷记录：闸脚本未 `mkdir -p $POOL/Kepler/Nli/{DihT2,Rqwuddu}`，首跑 Kit 编译成功后写 olean 失败（rc=1，非证明问题）；补建目录后 APPLY=0 重跑 **LAND_GATE=PASS**。未 push |
| `6d-segmented-fold-w1`（6D Step 5 分段 fold） | **完成：PARTIAL + Step 4 墙表征修正（2026-11-30；≤1 Lean；4.36；快照 155 文件 + SHA256SUMS，0 symlink；主仓零改动 @`c1b0210d`）** | **Phase 0 修正**：Step 4 的「264 撞 `maxRecDepth`」是错误归因——**fold 本身默认限额全 decide**（`p7_fold_take` take 200/220/229/240 全 true，编排者复测 13.35 s）；真正的墙 = **jet 数据 force**（`dVB`/`dPB`/`dErr` 沿数据链嵌套；预算 ≈60 mul 链积 / ≈11 sum 加法）。**交付**：`Nli6d/SegKit` 277 + `Nli6d/SegChain` 263（文件在 `lean/Nli6d/`、声明在 `Kepler.Text.TaylorSecond.NLI6`）；`checkNLI6Seg_sound`/`checkNLI6Chain_sound` **标准三**（编排者 probe）；big264Cert 默认限额下 **95-mul 乘积链全过**（`preCheck264_1` 77 节点 / `preCheck264_2` 53）+ `firstLink264`（B+5 matan）+ 三条 10-node sub link；`ChainCheck264` **40.07 s / 9.41 GB**（编排者复测 40.07/9.41），六链定理 `[propext]`。**open**：`dSqrt`/`dInv`/线性求和 `dAdd` link 10-node head 也挂——**逐 op**（`qi_inv` 除法 + `dVB` force 在预算内）；更细分段无解 ⇒ 下一杠杆是**表示层**（tag-7 literal hand-off、无除法一元数据、balanced terminal——**改变对象，DEF-FIX 级决定**）。依赖未落库的 Step-4 `Nli6d/*` 集，**现状不可落库**；不落库不 push |
| `gamma23-solidangle-w1`（γ23 solid-angle kit） | **完成：GO kit + ERRATA + 方法级 NO-GO（2026-11-30；≤1 Lean；4.36；快照 33 文件 + SHA256SUMS，0 symlink；主仓零改动 @`94a12416`）** | 交付 **816 行/34 声明**（`Atn2Kit` 315 + `Cell3` 283 + `Pocket` 218）；独立复编 3/3 rc=0/0 error/0 sorryAx、标准三。**ERRATA**：`txqtpvc-6d-w1` 的 `txqtpvcPocket` 为**假**——有理反例 `y=(2.60,2.40,2.38,2.79,2.40,2.39)` 给 γ23=0.012284 <0.0171（dih 出窗；bank 由 disj4/5/6 成立）；修正叶 `pocketG23` 带 `1.946≤dih≤2.089`，真但薄（16.6k in-window 样本 min γ23=0.0306，margin 0.0135，采样未证）。**HOL 考古**：`reference/flyspeck/` 无 T5/G1-G2 solid-angle terminal；TXQTPVC 是 Merge_ineq bank 条目，唯一 γ3f 下界 `cell3_from_ineq` 由 7 个 bank 供给 ⇒「800–1200 行 terminal」前提证伪。**NO-GO 钉死方法**：独立逐 dih 有理包络不可行（整盒下界 −4.18 vs +0.0171；512 cell 仍 −0.895，≈310× 损失）；剩余路线 = 每槽 `R=−Δ4/√(4x1D6)` 在 3 变量中 2 个单调 ⇒ **一元四次极值**。`pocketG23` 仍条件（12 dih 包络 + `hL`）；`nliRestTXQTPVC` 仍 sorry，SORRIED 46 不变。**源码 docstring 数字与 DELIVERY 不一致**（−2.08/50×/0.04 vs −4.18/310×/0.0135），以 DELIVERY 为准；Lean 陈述不受影响 |
| `nli-436-nontsk-migrate-w1`（NLI 4.36 非 Tsk） | **在飞（2026-11-30；≤1 Lean；4.36；已发消息；用户明批“先启动非 tsk 的部分”）** | `Nli.lean` 4 direct imports 中只做 Graphs 96 + TaylorSecond 233 + CQITNPEA 1（+闭包）；TskXLLIPLS 5,934 排除；构建/对账/剩余 blocker；声明级 gate 不做 stub；450 行/3 轮；不落库。**进度**：batch A（232 TaylorSecond + W1DCAssemblyFinal）**27/233 rc=0、0 error、~47 s/module**；`FillParams` 不在 NLI 锥（9,163 map / 330 目标 **0 命中**），`String.trim` 缺陷不阻塞 |
| `gamma23-quartic-w1`（γ23 一元四次） | **完成：决定性闸 NO-GO（钉死到方法）+ Phase 1 资产交付（2026-11-30；≤1 Lean；4.36；快照 79 文件 SHA 全 OK、0 symlink；patch/patch-own 对 `9d5398e1` apply PASS；主仓零改动，未落库）** | **NO-GO 对象**：相互独立的逐槽 `dihXf` 包络喂 `pocket_g23_of_data`/`gamma3X_000_lb`（不论逐槽极值怎么算——一元四次也在内），Gate 盒窗口可行集不做细分：装配界 m=1 切片 ≤−0.48、m=0 ≤−1.78，需 >+0.0094 ⇒ 逐槽路线 Phase 0 判停。**卡点 = 装配丢槽相关性**：γ3 可行极小点处 a1/a3 恰 π/2 但可行集 sup 达 2.19–2.92，两槽占损失 85%。sub=8（512 格）仍 −1.30，更细未测不外推。**工单前提反而更强**：12 槽单调性用精确有理 Bernstein 证书判定（三辐条槽全单调；棱槽仅自身变号，驻点恰 4 次）。**ERRATA ×4（对 `gamma23-solidangle-w1`）**：①叶余量实为 ≤**0.0024** 非 0.0135（可行集上存在 γ23=0.019548 点，胞 135 近退化且 eta135²>1.34² 不在真口袋）；②槽单调性前报「非单调」实为全单调；③`pocket_g23_of_data` 前提在 57% y1 范围矛盾（y1>2.52 时 RHS 为负）——已补 m=0 孪生定理；④Gate 盒角点 D6=−8.088 不在 D6>0 内（154,418 窗内样本全 D6>0 但需证明才能用 `gamma3X_000_lb` 类引理）。**叶子二选一待用户裁**：(L1) 旧 `pocketG23` 无 eta/rad2 假设、min 0.019548 余量 0.0024、下确界 UNRESOLVED；(L2) 真口袋叶（∧rad2≥2∧eta²≤1.34²）min 0.038788 余量 **0.0217**（厚 ~9×），cover 只需 L2，`PocketIface` 已按 L2 陈述并证蕴含六路析取。**Phase 1 交付**：5 模块（CurveKit/GateWitness/Cell3LbM0/PocketIface/QuadKit）20 条审计声明全标准三、0 sorryAx、默认心跳。GateWitness 数值前提仍为显式假设（mm1/mm2/π 有理包络 + 12 可行点二面角 50 位数值验证未核内化）⇒ NO-GO 是「数值严格、Lean 内条件核检」。联合路线预算（交接非判定）见 PLAN §5：均匀界 0.017582 余量仅 0.0005，瓶颈 = mm1（含 arccos(1/3)）1e-4 精度常数包络。止损超限如实记录（CurveKit ~20 轮，根因 = 形参遮蔽全局常量 + simpa 在 HasDerivAt 链不可用）；一次护栏外裸 lean 调用（用法错误即退，未编译） |
| `direct-split-w1`（四直挂拆债） | **完成+落库（2026-11-30 `088cc10c`；编排者全闸亲验：快照 SHA 43/43 / 0 symlink、apply --check PASS、岛 rc=0 ×2（KcSplit 5.95GB/~4s、Nli 10.39GB/~33s）、前台四债 `#print axioms` 拆前主池/拆后 lane 池逐字节相同、回灌主池 KcSplit→Nli→Assembly→Final 全 rc=0、根面 589 sha `b2b6ebff…` 同哈希）** | 496 具名子债落库：Ox 230（`nliOx3q1h_nX_iY` 镜像 `OXLZLEZ 6346351218 X Y`）+ LP 127（`nliLp_<id>` 真键）+ T11 109（`nliT11_<id>`，三方注册表 109↔109↔109 双射；**109 非 100**——「100/109」系 Ids 侧查表口径，语句侧无缺）+ Kc 30（语义原子，**非 28 per-id**——前台原子=30、25 条 id 行级映射未盘点，AzimTri 按 Lo/Hi 两证书件拆 = recon 541 差 1 来源）；前台陈述单行逐字冻结（patch −4 行恰为四条 `:= sorry`）；Kc 原子落**无盾独立模块** `NliKcblrqcSplit.lean`（`dartDecEq2 [local instance 0]` 盾下合取原子与冻结体非 defeq，53 条实测）；SORRIED 文件直挂 50→542（512+30 警告精确吻合）/ 锥传导 46→542；Ids 侧骨架零改动；UNRESOLVED 移交：Kc 27 条行级原子 ↔ 25 条 registry id 对位（RECON §8，不阻塞按 id 查表接线）、地图仪器复跑待编排者 |
| `ox3q1h-linarith-w1`（Ox 46 线性收尾） | **完成+落库（2026-11-30 `6ed400a5`；编排者亲验：SHA 15/15、0 symlink、apply PASS、岛 rc=0/0 error/警告 466、46 条 `#print axioms` 全标准三、前台 Ox 仍传导、回灌主池 Nli→Assembly→Final rc=0、根面 `b2b6ebff…` 不变）** | 46/46 CLOSED、UNRESOLVED 空。方法 = 树内真资产复用：`lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hLin46.lean`（ox3q1h-nogate-w1 落库、不在闭包内不能引用名）证明配方原样内联——`nb17_hminus_bounds`（hminus∈[1.23175,1.23176]）+ π d20 夹逼（22/7 粗界实测会吃掉余量，必须紧界）+ `h0=1.26`/`hplus=1.3254` rfl + linarith；零新数学。工单括注勘误：警告 466 = Nli.lean 单文件 512−46（工单误写「542−46」的两文件总账口径，给定值 466 本身正确）；SORRIED 542→496 |
| `terminalv11-close-w1`（T11 五件收尾） | **完成+落库（2026-11-30 `c25ef645`；编排者亲验：SHA 全 OK、0 symlink、apply PASS、岛 rc=0/0 error/警告 461、5 条 `#print axioms` 全标准三、前台 T11 仍传导、回灌全 rc=0、根面 `b2b6ebff…` 不变）** | 5/5 CLOSED、UNRESOLVED 空。2 GLUE（`4717061266` 在库证书 + legacy T11Glue 内联；`8405387449` x=y² 空间证书 + legacy 内联；+2 import 行）；2 MATH 新证（`4828966562` e-线性四分支 G2≥6816771/1953125 / G3≥2999133/312500 / G4 线性分离；`6459846571` 恒等式 deltaY = x₄·P − 4(x₂−x₃)²，P ≤ −3/100）；1 MATH legacy 真证内联（`6843920790`）；+3 行 `set_option maxHeartbeats 1000000 in`（本机 200k 心跳 deterministic timeout，legacy 同款，kernel 验证不受影响）。**过程发现**：车道首版 stale-base patch（088cc10c 面）会静默回退 `6ed400a5` 的 46 条 ox3q1h 真证（apply --check 照样 PASS）——车道自查抓出并废弃重拼；登记册候选新雷区（stale-base patch 静默回归） |
| `kcblrqc-slice1-w1`（Kc 切片①） | **完成：UNRESOLVED 停手（2026-11-30；零改动、无 patch；快照 SHA 17/17、0 symlink；主仓 tracked 零改动）** | id/不等式对得上（同 id、同 `dih_y−23/20>0`、同 atn2 三支 ite 树），但两处独立硬差异判死「接线+粘合」：**差异 1（证书侧）** 幸存 `C2570626711p200` 是 279 叶角子盒小样（`0588df21f` 原文「全量 1,880,802 叶——只做小样」；y1-3∈[2.455,2.52]、y4 钉死 ≈{2.52}、y5-6∈[2.39,2.52] ≠ 全案盒 [2,2.52]³×{2.52}×[2,2.52]²），全量 bb_arb rc=0 在档但叶数据从未发射入库；**差异 2（陈述侧）** 冻结前台体是几何层陈述，HOL 闭合链四件（`CONTRAVENING_AZIM_DART_EQ_DIH_Y` / `contravening_non_triangular_face_dist` / `fully_surrounded_delta_pos` / `DIH_Y_INEQ` 包装）Lean 树全零命中，补桥 = sigma_fan/Cayley-Menger 级几何形式化。两条现实闭合路径（全量重发 ≈10,800 CPU·h 级 [EST] / 区域结构化新数学）均需先补几何桥，见快照 DELIVERY §3 供排产；连带 bank 级 `nliLp_2570626711`（`lpIneqStatement_123`）同卡；SORRIED 542 不变；`NliKcblrqcSplit.lean` 接口注记已勘误（comment-only，编排者链复编 rc=0、根面 `b2b6ebff…` 不变）；**ERRATA（2026-11-30 `kc-geom-bridge-map-w1`）：「补桥 = sigma_fan/Cayley–Menger 级几何形式化」不成立**——四件中 I/III/IV 为 ≤3 步已证引理组合、II 仅缺 2 小引理（≈50–120 行）；几何桥 ≈160–345 行 [EST]、Kc 30 总账 ≈1,000–1,550 行 [EST]；真正阻塞 = 证书层 9–11 条机器不等式证书全 sorry（p200 仍 279/1,880,802 叶），详见 §8 同日 `kc-geom-bridge-map-w1` 条 |
| `tsk-s2-study-w1`（Tsk S2 研究 + straddle） | **完成（2026-11-30 收线；快照 SHA 36/36、0 symlink；STUDY 357 行 + DELIVERY ERRATA×5/UNRESOLVED×6 + gen 15 脚本可复跑 + data 13 件；编排者独立复算核实；J5 附记已按「进程 ~220/334 退出、0 行、不重启」记账）** | **① S2 推荐 = 档(ii) per-shard 包络 169 表 + `CurvTab.Valid` 保持命名 Prop**：全群体 5,212 叶 **0 flip**（最薄叶包络下仍 +4.506e-3），紧度损失 med 1.20× / max 1.69×，包络下 K max 427 < 550，证书数据 33×↓，信任类不变；**「核内 Valid 检查 6,612→199」不成立**——根盒 AD 恰 **64/199 shard D2-NONE** [exact]，AD 成功处松表比包络**更松（方向反）**⇒ 当前表示下无全核内闭合形态，档(ii) 真实收益 = 数据面非核内面；m2b「84.1% lb≤0」是根盒直接 AD 松表构造，与逐叶包络严格分开。**② 档(i) 逐叶核内 checkD2 NO-GO**：1.33M T-ops/叶 ⇒ 17–29 s/叶 ⇒ 全族 **7.25–10.74× HOL**。**③ 档(iii) 全局界 NO-GO**：4,527/5,212 = 86.9% flip + 133/169 抽样 K>550 双轴；tree-d2（647 表）0 flip 但被 shard 包络占优。**④ straddle 1,400 全部符号恒定**（区间+B&B+C2 三级全收口，0 真 CROSS，C2 min margin 1.53e-3；元凶 = 6 个结构性守卫 ite #0/9/18/27/37/49，宽 med 2.97 不随细分收敛 ⇒ 守卫分裂定量判死；C2-first 下 B&B 从不需要）；**1,066 直算候选 / 334 thin 回落定格**（21.17%→5.05%）。**⑤ 投影**（HOL 6.313 h）：现状 2.31× / import-min 1.78× [EST] / **T3a C2 消除 1.37–1.66× [EST] WITHIN-BAND**；T3 包络 199 表 13 flip → 逐表覆盖 13–17 叶回 0 flip；D1 = 6,781 单元 = **0.874× PARITY**。**⑥ Design P GO-CONDITIONAL**（7 前提见 STUDY §4.3；⑤ straddle 二选一待用户裁）。**⑦ J5 thin 分裂**：全量未产出 + 单叶试点二级细分 0 闭合 ⇒ 不可行倾向，334 回落定格，P1 不依赖 |
| `hol-search-recon-w1`（方向 1：搜索侧保真移植侦察） | **完成（2026-11-30 收线；快照 RESEARCH + 4 卡 + MECHANISM_TABLE.tsv 22 机制 + data 8 文件，SHA 14/14、0 symlink；基线 `363b1aa9` 只读；主仓 3 个 M 条目系编排者 E1 重发射在飞、非本车道）** | **① 机制考古（22 条全带 file:line）**：HOL 压叶 = 三层复合——陈述层除维（Xconvert 164 条 / Branching 43 / Split@2h0 25 / 手工对称 wlog，`optimize.hl:639-656,404-435,237-266,116-199`）+ 域层自适应（最宽维二分 `recurse.cc:539-553` + 断点对位非中心切 frac 任意比例，实测 r=0.5 38,768 次/非中心 ~4,700 次）+ 叶层极便宜（**一阶均值形式 + 精确二阶误差项** `informal_taylor.hl:118-155`——C549 整域 [2,2.52]⁶ **一箱闭合**，0 次二分）。**关键否定性事实：生产搜索器 `try_mono = failwith`（informal_search.hl:129）——生产证书 mono 零使用**；CARTOM 全库零命中（UNRESOLVED）；AFP 侧纯组合零区间机制。**② 四族卡片**：C549 OVER-BAND（HOL 1 cell / 1,726 s vs 212,798 叶；**ERRATA 2（2026-11-30 `mv2-onebox-pilot-w1`）：「1 cell」系 prep 注册表误读、判读作废，HOL 真实叶数 UNRESOLVED；我方新口径 1,753 叶（121.4×），详见 §8 同日条与 §1 `mv2-onebox-pilot-w1` 行**）；WKGUESB OVER-BAND（叶轴 427×；D5 4.07× 近带；**ERRATA：pq「256.8 CPU·h」与两轮实测 194.30/383.32 h 不吻合，出处 UNRESOLVED**，实测落 data/wkguesb_urban_times.txt）；**ERRATA 3（2026-11-30 `hol-nli-timing-recon-w1`）：「256.8 CPU·h」出处已钉死＝azure `results/output/**/stdout` 分条 `Time` 记录按语句聚合（234 子案精确和 256.84 CPU·h），见 §8 同日条**；LP 结构性不可比（HOL 15 h / 404 MB vs 794.8 CPU·h；磁盘按 b2 packed 实测 ≈17 GB——旧 A0 口径 1.2 TB 已废止，见本文件 §1「LP 是否带入收工」行；D5 ~53×）；Tsk 时间轴 WITHIN-BAND（6.313 h 出处钉死）。**③ 叶数对齐**：闸条件性达标（试点族 = C549，保真移植投影 1–10³ 叶 [EST]）——前提 = order-2 centered 在 dih 家族一箱闭合**未测**（风险：matan 括线退化先例 + Hessian 通道 107–192× 松）；WKGUESB 当前 >3×（单叶余项 30× 松 + divisor 地板 1,253 叶 [sampled]，最好已知 5.4×）。**④ 复用盘点**：bb_arb.c 宽维 B&B/var_lt 已有、emit_lean.py `--mono` W6 原型已有；**缺 3 件——均值形式精确二阶误差项（三面墙共同主因）/ 内核侧 mono-corner 引理 / quad 族三件**。**⑤ 车道建议**：下一工单 = order-2 centered 均值形式一箱试点（C549 全域 + WKGUESB 最宽叶）；LP 维持 F4 挂起、Tsk 维持 S2/C2 |
| `mv2-onebox-pilot-w1`（order-2 均值形式一箱试点） | **完成（2026-11-30 收线；无 patch、零 Lean 落库、主仓 tracked 零改动；快照 SHA 24/25——唯一 FAIL = SHA256SUMS 自引用自哈希，0 symlink；编排者亲跑 `#print axioms` = 标准三）** | **① GATE 1 C549：一箱 NO-GO 钉死 `m_taylor` entrywise-abs 二阶通道族（数值判定，非预算；点值精确、Hessian 范围为 46,656 网格+150k 采样；翻转需 err 降 ~74%，非采样误差可及；非内核证书）**——`U = f_hi + Σwᵢ|∂ᵢf(c)| + ½Σwᵢwⱼ|f_ij| ≥ −0.662+0.428+0.909 = **+0.675 > 0**`，真 sup 仅 −4.83e−4 @ 角 (6.3504,4,4,6.3504,4,4)；**不外推**到 sign-aware/高阶/单调性等其它 sound 表示（未测）。**② 卡 ERRATA 2**：HOL「1 cell/0 二分」= `azure/ineqs.txt` **prep 子例注册表**误读（23,237 行 prep 行；C549 恰 1 行全盒无二分），`verify_ineq0`（`m_verifier_main.hl:524-596`）验证时**重跑** `construct_certificate`（max_depth=200, max_width=1e-10）+ `m_verify_list`；`FormalVerifier.tex:412` 列 = id/precision/total/formal，C549 = pp4/1726 s/**1533 s formal**（小 case 0.05–0.9 s ⇒ 必为大树）；HOL 真实叶数未打印 = UNRESOLVED。**③ 我方忠实搜索**（M10 判叶 + M19 最宽维二分、kit 通道语义、2^-256 精确有理）：全盒 **1,753 叶**闭（深 34，帽 64，叶上界 [−0.689,−9.90e−5]）——旧 G3 管线 212,798 叶的 **121.4×** 改善；卡投影 1–10³ 实测 1,753（略超带上沿）。**④ 角叶内核证书 PASS**：`C549CornerLeaf.lean` 36,893 行/92 节点，箱 x1,x4∈[6.313675,6.3504]×x2,x3∈[4,4.036725]×x5,x6∈[4,4.07345]，upper −9.897e−5；4.36 rc=0、0 error、**编排者亲跑 `#print axioms c549_corner_leaf_pass` = [propext, Classical.choice, Quot.sound]**、零 sorry/native_decide/新 axiom；成本 75.88 s/485.75 CPU·s/7.42 GB（单叶 vs HOL 整 case，STRUCTURAL-DIFF）；kit SHA `aed63e5f…` 与落库冻结件逐字节同。**⑤ GATE 2 WKGUESB case-140 = PAUSE_COST**（非数学判否）：根盒 4 条 sqrt 析取上界全正；f_gamma 构建期败于 kit `atnUnaryBox` |arg|≤1 限制（膨胀 [−3.543,4.071] vs 真值 |·|≤0.88）；帽 64/~20 min 停止时 3,125 盒未闭（x2≈x3 对角 sqrt 差通道）；消除三件 = atn |t|>1 盒变体/对角通道紧化/更深预算；未做 Lean 发射。**⑥ 卡状态**：C549 带宽判词需按新轴重判（HOL 叶数 UNRESOLVED），新卡前不得引用 OVER-BAND 或 WITHIN-BAND 任何一侧。**⑦ ERRATA（2026-11-30 `c549-precision-rightsize-w1`）**：Python 镜像 `jet6_v2.inv_box` 不查分母跨零（Lean `invUnaryBox` 要求 `0<I.lo ∨ I.hi<0`）——1,753 叶中恰 **3 叶（idx 80/506/1677）** 携带跨零 inv 盒，其 search upper 用了无效 inv 盒 ⇒ **「1,753 叶闭合」应读作镜像计数下界，忠实搜索（加跨零守卫）真实叶数 ≥1,753 未测**；角叶内核证书不受影响（不在 3 叶内；Widest=idx 80 发射 rc=1/sorryAx 未计入有效证书） |
| `s2-valid-design-w1`（方向 2：S2 二阶证书 kit 设计研究） | **完成（2026-11-30 收线；零 Lean；快照 DESIGN/CARD/DELIVERY + gen 3 + data 6 + SHA256SUMS、0 symlink；主仓零改动）** | **① HOL 考古（file:line）**：HOL 二阶表不是「数据+Valid 假设」而是**组合式核内定理生成**（`m_taylor_interval` 沿 AST 由 add/sub/mul 规则合成 `m_taylor_arith.hl:311/451/531`；每 cell 核内现算 `m_verifier.hl:1495-1510`）⇒ **HOL 基线 6.313 h 本身含核内 d2**；S2 核外义务是我方**唯一弱于 HOL 的环节**（如实登记，不给 STRUCTURAL-DIFF 豁免）。**② 三个新探针**：A = d2 1.31M ops/叶中 **86.0% 是 Hessian 区间传播不可压缩**（核内逐叶硬下界）；B = 均匀 d=2 划分（647 cell）D2-NONE 降至 11.1% 但 **33.7% flip + K 31/147 超 550 ⇒ 均匀粒度不行**；C = **自适应细分 950 tree-cell + 230 叶盒 cell 100% 核内覆盖 clean 5,212 叶**，发射期 python 仅 286.5 s。**③ 路线判定（≤3× HOL）**：R1 逐叶核内 NO-GO（7.25–10.74×）；**R2 自适应 cell 核内表 + 一次通用 Taylor 引理 = WITHIN-BAND（GO-CONDITIONAL）：核内 decide 2.2–3.4 h central ⇒ 全族 14.1–17.5 h = 2.23–2.76×**（3.38× 仅在单价×2∧无 import-min 双悲观）；R3 Bernstein NO-GO（atan1/√/abs 非多项式）；R4 checkNLI6 二阶 DAG NO-GO（jet 仅一阶= R1 成本 + maxRecDepth 264 节点墙）；R5 fallback（档 ii）总系统 2.31× 成立但 S2 是唯一弱环节。**④ 决策门**：S1 闭包 **GO（与 R 路线正交）**；Design P **GO-CONDITIONAL 维持**（前置 7 条 + 追加第 8 条 = 1-cell Lean 单价探针钉死 ±2×）；量产不必等 R2（先档 ii 落库，R2 后置升级、`pt_pos` 签名零改动）。**⑤ ERRATA（限定前车道）**：「S2 无全核内闭合形态」在根盒/逐叶两粒度内成立，**自适应 tree-node cell 是未覆盖第三形态**（探针 C 实测 WITHIN-BAND） |
| `c549-kcblrqc-recon-w1`（C549/Kcblrqc recon） | **完成（2026-11-30；零 Lean；快照 3 文件 + SHA256SUMS，0 symlink；主仓零改动）** | **① C549 是什么**：机器 ineq `5490182221`（`dih_y<1.893`）证书族，`KcblrqcIneqDef` 28 条中的 **1 条**（主定理六分量接口分量 6/6，`TextCapstone.lean:940-943`）；整体证明最终需要，但当前 TextCapstone **不需要**（`mqmsmab` 显式前提 `:1414`；sorry 只在 `Nli.lean:1754` 接口）。② **资产真相（ERRATA，已入账）**：`5735387903` **全历史零证书**；C549（200 文件/261,106 行）与三棵 XL 树已于 **2026-11-20 `47f67379` 删除**（用户批「把握大的话删了吧」，git 可恢复）；仅 `2570626711` 幸存（legacy）；其余 ~23 id 从未有证书 ⇒ `Nli.lean:1759`「三条证书在库」、campaign §1.8、trust-base 均已勘误（comment-only 修正 4.32 岛复编 rc=0）。③ **成本**：HOL **0.48 CPU·h**（**ERRATA 2026-11-30 `hol-search-recon-w1`：实为 1 cell**——「4」系 `FormalVerifier.tex:412` 精度参数列 pp=4 误读；**ERRATA 2 同日 `mv2-onebox-pilot-w1`：「1 cell」本身亦作废（prep 注册表误读；HOL 验证时重跑搜索，叶数 UNRESOLVED；我方新口径 1,753 叶），见 §8 同日条**；且生产证书 **mono 零使用**（`try_mono = failwith`，informal_search.hl:129）；0.48 CPU·h = 1,726 s 本身正确）；我方最优管线 212,798 叶 = **529 CPU·h kernel / 109 native**（口径为组合外推非全量实测；native 违现行 §2 需重批）；旧裸区间 10,800；主缺口 = 降维深度（77.6% 单层 vs per-cell 递归）+ 证书叶层 35.3% 损失 + face/convex 节点从未落库。④ **拆债值得且非 SF**（T1 展开波先例；陈述冻结、`#print axioms` 逐字节不变）：Kcblrqc 46→**75**；四直挂全拆（细粒度）46→**541**；拆后立即解封 Ox3q1h 46 线性 linarith、TerminalV11 3 MATH + 2 在库粘合、Kcblrqc 切片① 257 半边。⑤ **排序建议**：拆债（1–2 车道日）→ 三件立即可闭 → ox3q1h 联合角点表 P0→S5（184 γ4，1.5–3 周墙钟 0 农场）→ **C549 不建议原样恢复**（529 CPU·h 是 fallback；两条 azim ineq 挂 Route B dih 族第一批，cover 规模需 pilot，TXQTPVC 同形 NO-GO 前科）→ LP 127+切片②③④ 等 F4 资源裁决（794.8 CPU·h；磁盘按 b2 packed ≈17 GB 非 0.83 TB）。口径不确定项见 `RECON.md` §8 |
| `nli6d-repr-w1`（NLI6 表示层 DEF-FIX） | **完成+落库（2026-11-30；三批波批3 `e1dc1891`；编排者亲验：迁移后 41 文件全量重编 rc=0、Acc 7 模块全定理审计 51 条零 sorryAx（40 `[propext]` + 11 标准三）、`textCapstone` 不变）** | **章程预判被探针修正：三杠杆一个都不需要，big264Cert 已在默认限额下全 decide**（`check264Acc` 一发 43.7 s/13.5 GB；Step-4 起 blocked 的 264 对象关闭）。两个真缺陷：**E1** 模拟器 `cert6.py` `invFirst/invSecond` 语义错（**影响面取证：错值只在模拟器侧——`checkNLI` 每节点 jet 由 `evalStep` 从子节点重算、tag 5 不读字面量、`Cert6Defs` 零 tag-7 节点 ⇒ Lean 数据从未受污染**，Step-4/5 定理全有效；ERRATA 随批2 落 `pipeline/nli6d/cert6.py`）；**E2** 压缩链 `idxGetG` 截断。真墙 = 累加器 O(k²)；`foldTopIsB` 修复零让步。落地形态：批3 = Acc 7 件 + **整体迁移 `lean/Nli6d/` → `lean/Kepler/Text/TaylorSecond/NLI6/`**（54 条 import 改写）；配套把 `nli436-base` 池 56 个缺失 Kepler oleans 回灌主 4.36 池（74 重叠逐字节相同）。**「解锁 41 条 6D 债」路由 = `checkNLI6Acc`/`checkNLI6AccRoot` + `gen/acc6.py` 按 cert 参数化发射** |
| `import-min-land-w1`（import-min 落地验证） | **完成：PASS（scoped）/ 已落库 `ba840736`（2026-11-30；默认 ≤1 Lean + 3-slot pilot；4.36 + 4.32；快照 258 文件 + SHA256SUMS，0 symlink；patch 与 `import-min-w1` 逐字节同 sha256）** | ① **4.36 blast radius**：21/21 Base + 10/10 共享库 + 7/7 Tsk 链 rc=0/0 error（wall 1.59–9.64 s，RSS 2.59–3.38 GB）；15 direct = **9 PASS**（IneqPilot/A2Q/PackIneqA/Biefjhu/TskXLLIPLS/Wt0/Qitnpea/Gamma4Val/Gamma4SignSmoke；编排者抽编 IneqPilot 3.84 s 标准三）+ **6 NOT-VERIFIED**（Assembly/Nli 闭包 9,22x 缺 olean、TskXLLIPLSClose 6,819、BiefjhuClose 4.32 实测 131–1,298 s/件、ZTGTrioSignsCert 516 叶、Gamma4SignAtomEval 既有缺陷）——**无一例 import 面回归**；umbrella fallback 用量 **0**（≤46 未动用）。② **4.32**：4 个 prelude 模块同名存在，**实编 4.32.2 PASS**（TskPrelude 11.27 s / Basic 2.29 s），无需 conditional patch。③ **3-slot pilot**：3 叶并行 max 总 RSS **20.55 GB ≤24**、pressure 恒 1，吞吐 **1.41× 2-slot / 2.54× 1-slot**（单叶 +8.6%）。④ 用户授权「PASS 后你批落库」⇒ 编排者 apply + commit `ba840736`；6 NOT-VERIFIED 的重编归入未来 Tsk/4.36 迁移时点 |
| `import-min-w1`（最小 Mathlib import） | **完成：GO / 已落库 `ba840736`（2026-11-30；≤1 Lean；4.36；快照 348 文件 + SHA256SUMS，0 symlink）** | **根因**：`Kepler/Interval/Basic.lean:81` = `import Mathlib`（umbrella，闭包 8,712 模块）。**4 行 prelude**（`Mathlib.Analysis.SpecialFunctions.{Artanh, Complex.Arctan, Trigonometric.Series}` + `Mathlib.Analysis.Real.Pi.Bounds`）闭包 **2,586** 模块；empty floor **3.55→1.71 s（−52%）**、RSS **5.77→2.77 GB**（编排者独立复测 3.55/1.71，与 lane 3.50/1.70 同）。Tsk 链 12/12、非 Tsk 共享库 16/16、18/19 shared 全 rc=0/0 error；leaf410 A/B **28.0→26.1 s**、RSS **10.35→7.35 GB**（编排者 26.73 s/7.36 GB），`check`=[propext]、`pos`=标准三；`PointTMFG` 4.6→2.89 s。投影 6,612×1.84≈**3.38 CPU·h**（Design P 14.57→**≈11.2 h**，M1 51.6→≈48.2 h）。**blast radius**：`reach(Basic)=7,990`（Tsk 6,816 + 非 Tsk 1,174），Tsk-only 不可独立表达；非 Tsk 边界 15 direct + 753 Cases via 21 Base，worst-case umbrella fallback **≤46 文件**。**已落库 `ba840736`**（落地验证 `import-min-land-w1` PASS）；另发现主 `.lake` 被 strip（外包 olean 缺）+ `FillParams.lean:438` 4.36 既有 `String.trim` 缺陷（**非 Tsk 车道确认不在 NLI 锥：9,163 map/330 目标 0 命中，不阻塞**） |
| `wt0-land-432-w1`（wt0 4.32 landing） | **完成：GO / 已落库 `dfa7d044`（2026-11-30；4.32.2；快照 236 文件 + SHA256SUMS，0 symlink；主仓零改动）** | 57 新模块（`Kepler/Text/TaylorSecond/Wt0W/`，除 import 行外逐字节等于源；namespace/FQN 不变）+ `Nli.lean:140` `nliCell3QZECFICwt0 := Wt0Sib7.nliCell3QZECFICwt0_uncond`（**陈述逐字不变**）。编排者 gate：olean 复用（57 个 lane-built olean）+ 独立重编 `BankWt0W`/`Nli`/`Assembly`/`Final`；`nliCell3QZECFICwt0` 与 `nliRestRQWUDDU` 均标准三；`Wt0LandAudit` **36/36 标准三、0 sorryAx**；根面与基线 **sha256 逐字节相同**（589 = 585 native + 标准三 + sorryAx）。`:= sorry` 53→52（`theorem` 51→50）。**SORRIED 47→46（45 nli* + hLP）**。olean 回灌 `.lake-432`（57+3、0 symlink），该池根面同 sha256 |
| `wt0-wform-w1`（w-form `t>1` 值支） | **完成：DONE（2026-11-30；≤1 Lean；4.32；快照 SHA 309/309；编排者独立重建 4 个 Audit）** | tag-8 值通道 w-form 落成：`dWp`/`dWOK`/`dVPt t ql qh`/`dMatan … ql qh`；sqrt 数据走 **tag-8 payload `p1=ql,p2=qh`**（`MatanTab`/`replaceMatan`；`pkey`/`SqrtTab` 未动，cell0/1/3 证书源文本 byte-identical）。**决定性**：cell2 pass0（shipped −1.360e−2）24.4 s、cell5 pass0 m3（t=2.540644856，shipped −1.678e−2）16.1 s，新 `checkNLI2` 均 true。**5 cell**（2/4/5/6/7）重发射 60/64/84/40/160 pass + 59/63/83/39/159 glue，5 roots 标准三；**`nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` 无假设、标准三**。AuditW **1,247 行**（408 hcheck=`[propext,Quot.sound]` + 839 标准三）、0 sorryAx；cell0/1/3 源逐字节零改动并全量重建（Audit80 162/162、AuditCell13 380）。**D1 = 613/520 = 1.179×（PARITY；lane 误标 WITHIN-BAND，ERRATA）**；D5 **11,341 s** vs 8-cell HOL 1,959.22 s = **5.79×**（OVER-BAND vs 3×，优于 wt0 已批 11.8×）。手写 DEF-FIX ~317 行。**未落库**：主仓 `nliCell3QZECFICwt0` 仍 sorry（SORRIED **47** @`d579b5ea`；wt0 仍是其中一条） |
| `nli-cone-436-migrate-w1`（NLI cone 4.36） | **完成：PARTIAL（2026-11-30；≤1 Lean；4.36；快照 SHA 296/296；编排者独立重建 gate + gamma probe）** | **声明级 GO**：`Kepler.Assembly.nliRestRQWUDDU` = 标准三、无 sorryAx（gate 3.72 s/5.85 GB；78 模块最小闭包 2,505 s 从源重建，无 Kepler fallback）；`rqwudduClosed` 也标准三。**文件级 NO-GO（scoped）**：真实 `Nli.lean` 只差 **4 个 direct imports**（Graphs 96 / TaylorSecond 233 / TskXLLIPLS 5,934 / CQITNPEA 1）⇒ 6,265 模块 / 1.36M 行 / ≈55–60 CPU·h；`MIGRATION_MAP.md` 9,163 行（L0–L7、W1–W4、resume recipe）。**Gamma4VolY 4.36 proof-only 修**（6 处 `le_div_iff₀`，19 行，`git apply --check` PASS；六条 `g4dDVolY*_ge` 标准三，编排者 probe 3.62 s 独立验证）。主仓零改动 |
| `nli-dih-t2-w1`（通用 T2 dih） | **完成：GO（2026-11-29；≤1 Lean；4.36；快照 SHA 32/32；编排者独立重建 4/4）** | **RQWUDDU proof 已闭**：`rqwudduClosed : bank_RQWUDDU` 标准三、零 sorryAx（`Kit` 536 + `RqwudduVerts` 508 + `Close` 296 + `EtaBranch` 179 ≈1,519 行）；`patch.diff` `git apply --check` PASS（4 新模块 + `Nli.lean` import/sorry 替换）。**未落库**：`Nli.lean` 的 Assembly 级 4.36 编译未做（`Gamma4Feed` 等不在 pool；4.32 legacy 不认 4.36 模块）⇒ SORRIED 仍 48；落地需 4.32 port 或 NLI cone 4.36 migrate。**Kit 范围**：6 条 dih-only 债里只有 RQWUDDU 的 binding obstruction 是裸 `dih > c`；PEMKWU/TEWNSCJ/v2400 需 gamma23/rad2X；TXQTPVC 下一（c>π/2 mirror ~150 行）。**ERRATA**：6d scout 的 5-cell cover 漏了 (2.725,2.726) 带；本 lane 角盒扩到 2.726（复用 `EtaBranch` 零修改），`Δ4` 截 0 使角盒降为 **1 cell/32 顶点**（原 6-cell 估计作废）。成本 34 s / ≤6.4 GB |
| `wt0-cells7-r1-w1`（wt0 7 cells + R1） | **完成：PARTIAL（2026-11-29；≤1 Lean；4.32；快照 SHA 136/136；编排者独立重建 Bridge/Cover/Audit）** | **R1 DONE**：`wt0_pc3_eq_f263` 全域 `y4,y5,y6>0` 标准三（4.78 s）；**cover DONE**：`cover8`/`hrest_cells7`/`nliCell3QZECFICwt0_cells7` 标准三，bank 只余 **5 个 cell root**（cell2/4/5/6/7），`hrest`/`hbridge` 已消。**cell1 66/65、cell3 59/58 kernel 真件**；cell2/4/5/6/7 在 shipped tag-8 `dMatan` 下**不可认证**（DP matan 实参 2.0–2.7，`dP3` 误差 0.1–1.5；细分无解）。**AuditCells7 258/258 标准三、0 sorryAx**。修法（待批 DEF-FIX）：值通道加 `t>1` w-form `atan(q)=π/4+atan((q−1)/(q+1))` + 有理 sqrt 数据；模型：失败叶 3/2/1/1/24，cell7 77→160，全 cover **526/520 = 1.012×**。主仓零改动 |
| `nli-6d-step4-w1`（6D Step 4） | **完成：PASS（2026-11-29；≤1 Lean；4.36；快照 SHA 59/59；编排者独立复编 Audit6S4/MeasureAnchor/264Blocked）** | `matanSJetN`/`matanSJet6`/`stepMatan_soundN`/`checkBox6_sound`/`checkCell6_sound`/`hstep6`/`leafAux` 全标准三、零 sorryAx；`anchorCheck`=`[propext]`。**首个 6D 叶实测**（229 节点全强制，6 matan）：**15.81 s / 134.0 G / 8.27 GB**（编排者复编 15.79/133.6/8.88）；减 import 38.1 G ⇒ decide **95.9 G / 12.6 s**、0.42 G/node。分解：matan 6/叶 **4.4–4.8 G**（≈0.07 s/node）、terminal 0.08 G、6D `dMul` **1.29 G / 0.18 s**。**73 s/叶 [EST] 不成立（合成类）**：264 外推 **≈141 G ≈19 s decide / ≈22 s wall**（编排者按日志修正；lane 的 12.5/16 s 与 0.11 s/mul **ERRATA**），仍低 3.3×（对 264 投影）/4.6×（对 229 实测）；**真实债叶仍 open**（合成 anchor 共享 matan 输入）。**结构卡点**：264 节点一次性 `decide +kernel` 默认 `maxRecDepth` 拒（229 过、249/264 挂，7.0 s/74.4 G abort）；未提 option。**Step 5**：分段 fold（≤200/段 + literal 交接 + `Fold.append` 桥）+ 真实债 emitter（RQWUDDU 104/1 首选）。3D `Wt0Check` 复测 22.82 s/265.3 G 与已发布一致；主仓零改动、SORRIED −0 |
| `6d-rqwuddu-w1`（首个真实 6D 债） | **完成：NO-GO（2026-11-29；≤1 Lean；4.36；快照 SHA 25/25；编排者独立 typecheck `EtaBranch`）** | **Phase 0 四问**：(1) `dihY` 只在终端比较，`dihYAt` value-only 结构可用，但**精度不行**——cover 必需的格 `y1[2.4635,2.6508] y2,y3,y5,y6[2,2.725] y4[2,√8]` 的 `deltaI` 自然扩张 `[-1530.6,3194.2]`（Δ 丢符号）⇒ guard=false；宽 0.05 slack 0.27 vs 真余量 4.6e−3 ⇒ ~3.8 万格（编排者复跑 `ivl_rq.py`：宽 0.02 才过、0.05 起 None）。(2) 两个 η 支纯有理；**已落并验证** `Kepler.Nli.Rqwuddu.etaY_sq_gt_two_of_cell`（`#print axioms` 标准三、零 sorryAx；编排者独立 typecheck 6.14 s / 0 error / 5.93 GB）。(3) 析取用 **5 格 cover**（3 格 A-box 有 2 顶点 A<0；编排者复算远角 `dih=0.6064/A=−0.1536`）。(4) **bank 不假、无需 SF**：真域 `2·hminus=2.463508844`，spurious slice 在真域外；全盒 minimax **+1.965703e−3**（编排者复跑 `opt_rq.py` 逐位同 campaign §9.4④）。**卡点**：dih 半边需 `c²=tan²(0.76)` 多项式栈 **900–1200 行**（2–3× 止损）+ 全树车道池重建；`nliRestRQWUDDU` 仍 `sorry`（债务未闭）。建议 park 或专项 `rqwuddu-P-w1`；不要再派区间引擎车道 |
| `wt0-cheap-432-w1`（cheap matan → 4.32 全叶） | **完成：PASS（2026-11-29；≤1 Lean；4.32；快照 SHA 95/95；编排者独立重建 9/9 RC=0）** | **无条件全叶落成**：`wt0_leaf_e2e : ∀ x ∈ w0Box, 0 < (sRoot wt0Cert ctx0 sStep0).f x`（无假设，结论逐字同）；`wt0_leaf_f263`/`sRoot_f263`/`hfP`/`wt0_generic_pass`/`hstep0`/`stepMatan_sound`/`stepMatanBox` 标准三、`hcheck0`=`[propext, Quot.sound]`、`dMatan`=`[propext, Quot.sound]`、`dP3` 无公理、零 sorryAx（编排者独立 probe）。**D5（4 次）**：raw 22.21–24.92 s、net 18.63–21.34 s ⇒ **10.10–11.57×，均值 10.74×**（编排者独立重建 `Wt0Instance` **22.34 s → net 18.76 → 10.17×**）⇒ **优于接受带 11.8×**。instr 279.2 G vs 基线 320.35 G（**−12.9%**）；decide 288.04→247.09 G。root slack 精确 3.815766639793401367e−3（`gen/repro_final.py` 复现）；`hcheck0` 默认限额通过；dMatan 节点 68/253 对模型 bit-exact。**4.36 的 maxRecDepth 阻塞在 4.32 不存在**（`Wt0Instance` 853 行原样编译，无需拆分）。唯一语义改动：4.32 Mathlib 无 `Real.arctan_le_self`，`dB1_le_hi` 改用已落库 `NliBanks11.nb11_arctan_le_self`（标准三）。**未做**：80 pass/79 glue/bank/6D/wt1。主仓零改动 |
| `nli-6d-step0-w1`（6D Step 0 内核探针） | **完成：A′ = GO（2026-11-29；≤1 Lean；4.36；快照 SHA 182/182；编排者独立复编 P4b/P5）** | **P4 的“失败”是探针 RHS 算错**（`roundQI` 存 `2*2^256`，不是 `2`），修正后 **full-matrix `e : Fin n → Fin n → QI` 在字面 n=6 下 4 例全闭合（3.24 s / 38.1 G / 5.88 GB）**，无 `maxRecDepth`/`maxHeartbeats`。P1 `Finset.sum` over `Fin 6` PASS（补 2 import）；P2 `List.finRange` fold PASS；P3 triangular+依赖证明 PASS；P5 generic `clm_apply_eq_sum_coordN` PASS（标准三）；P6 split：`∑` on `QR` 无法陈述（缺 `AddCommMonoid`，**实例问题非内核**）⇒ 数据面用 `List.finRange` fold。Clone B（28 named fields）也过（3.21 s），但不必退。**6D 数据节点成本**：`dAdd ≈1.6 ms`、`dMul ≈2.5 ms`（200 节点链；3D 对照 1.2/3.7 ms，**3D 与 6D 在测量精度内不可分**）。**73 s/叶 [EST] NOT CONFIRMED**：算术项 `0.06×3.05×258≈47 s` 比实测数据面（258 节点 ≈0.4–0.65 s）高 70–115×；即便按 3D 折叠残差外推 6D 算术块 ≈6 s ⇒ 叶级只可能由 matan+terminal 主导，Step 4 必须实测。主仓零改动 |
| `nli-436-depth-fix-w1`（4.36 maxRecDepth 解决/回退） | **完成：BLOCKER SOLVED（2026-11-29；≤1 Lean；快照 SHA 198/198；编排者独立复编 22.94 s）** | **(1) wt0 wrapper 解决**：最小复现 `Repro.lean:17` maxRecDepth（需要 1140–1145，默认 1000）；proof-only 4 hunks——`hstep0` 两处 `simp only [sStep0]` 后加 `dsimp only [ctx0]`，最终定理改 `@checkNLI2_sound pre0 wt0Cert ctx0 sStep0 hstep0 hcheck0`；陈述 byte-identical、无 `set_option`。4.36 全文件 **rc=0 / 22.94 s（编排者独立）/ 274.3 G / 7.60 GB / 0 error**；`wt0_generic_pass`/`hcheck0`/`hstep0` 标准三；olean 可复现 `4d3d7ab3…`。**消费方注意**：常量本身在默认深度下不可直接当项用（`example := wt0_generic_pass` 仍失败）——用 `@checkNLI2_sound …` 重推或直接用 `hcheck0`/`hstep0`。**作用矩阵**：仅 `@…`/`by exact @…`/`by refine @…` 三种可行；plain/`show`/`change`/`let`/`have`/`simpa`/`Eq.mp`/named args/`apply @`/`sStep0D`/`abbrev ctx0` 全失败；诊断 = 绑定器下 `sStep0`/`NNode2.op`/`nthOptG` 的 delta 展开。(2) **wt1 pilot 提限不是 Dlt 驱动**：`s_pos` 2^-200 需 1200–1300（2^-20 默认过）；`chk` 真数据 5000 过、4000 挂；合成小 Dlt 仍 4000 → **Dlt 数据化不会去掉提限**；全文件 8000 过（33.9 s/8.13 GB/标准三），2,000,000 是 **~250× 余量**。(3) **DCMatan:714–718 修法必要且充分**：4.36 tracked 源 `No goals to be solved`，`try push_cast`/`try ring` rc=0 标准三，patch 干净。(4) **池 ERRATA**：`nli436-base/pool` 的 `CellKit.olean` 旧于 pilot（缺 `Wt1Cell.checkPair`）；重建 `CellProbe15869` 需把 pilot olean 放 LEAN_PATH 首位；池 `DCMatan.olean` 来自 `htwo` 源。主仓零改动 |
| `wt1-cell-pilot-436-w1`（wt1 1 箱 4.36 cell checker） | **完成：NO-GO（2026-11-29；≤1 Lean；快照 SHA 131/132，唯一失败=自哈希项；编排者复核公理/Top_pos）** | **闸双 FAIL**：`t_box` **32.84 / 33.77 s**（阈值 28.982，均值 33.3）；同日 L1 **47.35 s** ⇒ 比值 **0.694 / 0.713**（阈值 0.476）。**信任违规**：`maxRecDepth 2,000,000` + `maxHeartbeats 32,000,000` 是必需的（删后 `s_pos` 与 `chk` decide 均 rec-depth 失败）⇒ 本形态不可按现规则收。仍：46/46 闭包模块 4.36 island 全 RC=0（≈700 s，最重 `NliBanks20` 169.2 s，RSS 6.0–6.6 GB），**1 处 proof-only 源修**（`DCMatan.lean:714-718` `convert…; push_cast; ring` → `try push_cast; try ring`）；`Top_pos`/`chk`/`pairOK`/`fun_eq`/`box_eq_w1F3Z` 标准三、零 sorryAx；RSS 8.13 GB；olean 2.745 MB vs L1 3.391 MB（0.81×）；源码 101,869 B/箱（0.35×）。**归因**：fold DC 物化 ≈18 s（recon 估 6.7–10）、soundness+terminal+桥 5.4 s、两条对齐 `rfl` 3.3 s；per-box 地板 29.89 s 仍超。**止损超**：手写 833 行 >450。**剩余杠杆**（按序）：Dlt 角数据化（150–250 kit 行，预计 18–22 s 并去掉提限）→ Pt value-only（−3–5 s）→ 对齐拆 shape-level → 大整数字面量改 `norm_num`。**未落库；wt1 债已闭（6.30×），本条只影响 cell 成本，暂不续投** |
| `shard-precompile-436-w2`（87 R shard 4.36 precompile 迁移） | **完成：三闸全 PASS（2026-11-30 收线；快照 633 文件 SHA 全 OK、0 symlink、126 MB；主仓 tracked 零改动；编排者回灌主池 + 亲跑两 shard 探针）** | **G1**：87/87 rc=0/0 error + 附加 QuadR.K000（R 族 88/88）；每件独立探针公理 = 标准三 + 自身 nativeDecide（恰 4 条），**公理陈述 sha vs `docs/trust-base.tsv` 88/88 MATCH**；**G2**：87 件总 1,891.3 s = **0.525 h**（88 件 0.624 h），vs 预测 4–8 h = 0.07–0.11×——偏差解释 = 预测锚取各族最重件、余件多为尾部小件（中位 1.4 s）；QuadR.K000 三点互证 12.6–13.8×；第二遍 0.657 h 可复现；**G3**：主仓全程 clean；R 闭包（56 模块/42 Kepler）vs 当前源 0 diff。**回灌（编排者）**：主池 `CertShards` 493→**580/580**（87 new + K000 同字节；0 diff、0 symlink）；主池探针 `quadr_shard_540`/`pentr3_shard_4` = 恰 4 公理（标准三 + 自身 native axiom）。新 bundle `prod436_bundle_r88.dylib` sha `75a4c417…`（1131 成员），pilot bundle `410fc87c…` 未动。边界：`TopReplayPentShardS013`（>24 GB 单独窗口）与五个聚合模块未建（扩展 bundle 已备）。回灌扁平命名事故（编排者自踩）已入登记册 PR-69 |
| `text-noncone-stub-cleanup-w1`（Text 非锥 stub 侦查+清理） | **完成+落库 `bf4bdb7f`（2026-11-30；快照 109 文件 SHA 全 OK、0 symlink；编排者亲跑双闸）** | 官方 census 口径 Text 锥 **444 声明**（窄 grep「79 行」漏 85%——口径 ERRATA）；真实分诊 443 行 = dispatch 65 + cluster 11 + beyond 367；**删除 73 条零引用死声明（10 def + 63 theorem，−808 行，6 文件）**，全树 `rg` 零残留引用。**SF-26 裁决**：`PERMUTES_TRIVIAL`（PackingAuto5）为 2026-09-30 用户批准的「冻结黑名单、永久记账」，**保留**（回滚 9 行，故 73 非 74）。**编排者亲验**：4.36 六模块重编 rc=0/0 error（LocalAuto11 314 s / 其余秒级），我的 olean 与车道逐字节同；capstone 面 after/before **逐字节同**（sha `b27852cb…`、标准三），回灌后主池复探针同值；4.32 根面 589 行 sha `b2b6ebff…`（`.lake-432` 原件与 pool overlay 逐字节同）。4.32 闸基于 `a5f45bbc^` 源+删除规格（HEAD 源在 4.32 未验证，预存迁移状态）。**续作**：301 条可删（45 条被 SF 点名，256 条可安全续删）待裁；官方 census `--check` 预存漂移（repo 43,860≠pin 43,421、cone 937≠498），未碰 pin/TSV |
| `text-noncone-stub-cleanup-w2`（Text 非锥死 stub 清理第二波） | **完成+落库 `4cbd06fd`（2026-11-30；快照 244 文件 SHA 244/244 OK、0 symlink；编排者亲跑双闸）** | 删除 **256 条零引用死声明（全部 theorem）+ 3 个被删空 `/-!` 区段标题，21 文件 −2704/+0**；清单 = TRIAGE `NOT-ACTIONED` DELETE 301 − 45 条 SF 点名（`WKEIDFT_EQU`/`HDPLYGY_CASE_3` 仅子串命中，从严保留）；全仓 comment-aware 零 `lean/` 代码引用、簇闭包为空。**4.36 闸（编排者亲跑）**：21 模块 + `TextCapstone` 全 rc=0/0 error（LocalAuto11 311 s），capstone 面标准三 sha `b27852cb…` 逐字节同；21 olean 回灌主池（capstone olean 现 `9601a580…`）。**51 字节 olean 差裁决 B**：零删除对照证明差异来自主池既有陈旧 `PackingAuto2`（11-26 建于旧 `Fan`），与本波删除无关（PR-69 家族）；验收语言不变。**4.32 闸（编排者亲跑）**：21 模块（`a5f45bbc^` 源 + 删除规格；Part01/Part03 映射平坦 `LocalConcl`/`PackingAuto22`）+ `Assembly` + `Final` rc=0/0 error；根面 589 行 sha `b2b6ebff…` 前后逐字节同；Assembly/Final olean 与 `.lake-432` 逐字节同。**普查**：repo-token 43,787→43,531；cone-token 864→608（Text 371→115）；LP-debt 不变；SORRIED 491 不变。残余：45 条 SF 点名项待裁、census pin 漂移未动 |
| `tsk-s1-close-w1`（S1 点对偶 soundness 闭包） | **完成+落库（2026-11-30；前置 `890d5c0b` + S1 `ad5b341f`；快照 SHA 11/11、0 symlink；编排者亲编亲探）** | `PointTMFGSound.lean` 1605 行纯新增；**26/26 `#print axioms` 零 sorryAx**（24 标准三 + 2 纯改写引理 `[propext]`，含 `checkPosTMFG_sound`/`evalPtDual_sound`/`hwFG_spec`/`linTerm_spec`）；4.36 亲编 rc=0/0 error（5.7 s + 7.2 s）。**判词**：`checkPosTMFG_sound` 消掉 `checkPosPt_sound` 的三个圆整假设（hDual ← `evalPtDual_sound` 11 构造子归纳、hHW ← `FG.hwFG_spec`、hLin ← `FG.linTerm_spec`），`CurvTab.Valid → 0 < evalReal ρ` 全链标准三。**诚实条件**：`PtDom`（abs 零穿越 `c+r≤0`/x=0 的网格-实侧分支不等价 ⇒ T1b 守卫）、盒 `wf`、`hwFG` 网格粗粒度前提（`fgCeilD` 替换件 soundness 已证，留 DEF-FIX/SF）。HOL 对照 file:line 已入 DELIVERY §4（`m_lin_approx`/`partial`/`eval_lin_approx`/`m_taylor_interval`），同信任类。**Tsk 硬前置 S1 已消** |
| `c549-nlicert-emit-w1`（C549 → NLICert tag 10 = atan） | **完成+落库 `5786e0bb`（2026-11-30；快照 96 文件 SHA 全 OK、0 symlink；编排者亲编亲探）** | 3 文件 +946/−0 纯 additive（`AtanN.lean` 888 行新 + `Sound.lean` +57 + `Steps.lean` +1；既有 4 条 soundness 零改动）。**机制 GO**：5/5 叶 rc=0 标准三（1125 角 + 0/111/502/1747 浅，含 atan 负参数/膨胀盒跨零）；**亲验 NLI6 全闭包 16/16 rc=0/0 error** + **12/12 探针干净**（11 标准三 + `c549Check` `[propext]`）。**成本 NO-GO（钉当前表示/checker）**：整叶 11.7–18.1 CPU·s/叶（中位 15.5）⇒ 全案 **5.7–7.6 CPU·h = 11.9–15.8× HOL**；decide 本体 5.5 ⇒ **2.68 CPU·h = 5.6×**；GO 线 ≤1.44 未达（kernel 差 1.9×）；对 compact 8.9–11.8×、老形 31–48×。剩余杠杆 = SAFE-CSE（~40% 乘）/切片/2^-128（SF）。**caveat**：最终叶装配 `c549LeafAux sStepC hstepC` 撞 Step-4 maxRecDepth 墙（PR-70 家族，未抬 option），三件独立成立、叶定理未装配；PR-70 H1 式是候选修法。+946 超 450 指引（Taylor 块可拆）。C549 仍 OVER-BAND |
| `c549-accchain-batch-w1`（P1 批处理：Acc 链 pilot） | **完成（2026-11-30 收线；快照 91 文件 SHA 全 OK、0 symlink；主仓零改动；编排者亲跑 compact 证书探针标准三）** | **A = NO-GO（结构）**：NLI6 `foldTopIsB`/`checkNLI6AccRoot` 与 QitnpeaKit6 四重不匹配——类型 `NNode n`/`Jet n` vs 依赖三角 `HOL2Jet6`（`QitnpeaKit6.lean:867`）、`evalStep` 无 `Real.arctan`（tag 8/9 = `matan`）、语义 `roundOut` vs 精确+grid、终端 `sRoot` 正性 vs `pos_of_slack6`。**B = NO-GO（方法，实测）**：chain2 **299.64 CPU·s** vs 2×compact standalone 290.96 = **1.030×**（kernel 可加）；RSS 11.98 vs 7.42 GB ⇒ **+4.56 GB/叶线性**，k=8≈39.6 / k=16≈76.1 GB 超 24 GB 护栏；单 decide 串行化（271.9 s/叶 vs multi8 160.2 s/叶）。**C = GO（实测替代）**：compact 单叶（删 2,116 条 per-channel 引理）3 叶 standalone **145.48/129.55/130.67 CPU·s**（7.4–7.7 GB、rc=0、标准三）vs 老形 485.75–557 = **3.3–4.3× CPU**；multi8 **1104.60 CPU·s（138.1/叶）/8.78 GB/rc=0/16 探针标准三**；**wall 不赢**（老形 4–6.4 核并行、compact 0.8–1.0 核，3 槽 wall 基本持平）。**D = PAUSE_COST**（8–16 叶单 decide 内存不可执行）。外推：老形 237–271 CPU·h / compact **63.1–70.8 CPU·h**（wall ~21–26 h）；仍 OVER-BAND（HOL 0.48 CPU·h ⇒ 131–148×）。下一步 UNRESOLVED：C549 DAG 发射成 NLI `NLICert`（新增 tag 10 atan + `dAtan`/`stepAtanBoxN` ~60–100 行 + 发射器 ~300–500 行），止损未做 |
| `c549-leafcost-dist-w1`（P0 叶成本分布） | **完成（2026-11-30 收线；快照 163 文件 SHA 全 OK、0 symlink、163 文件；主仓零改动；30/30 rc=0 标准三）** | **① 分布（n=30，分层含角叶 1125）**：CPU·s min 525.38 / **median 556.06 / mean 558.37** / p90 580.71 / max 624.66 / **CV 3.68%（非重尾）**；深度 S/M/D 563.54/556.25/555.08（1.5%）、位置 corner/face/interior 555.78/559.10/566.18（1.9%）；RSS 6.38–6.97 GB。漂移守卫 30/30（证书 slack == meta == −search upper）。**② 外推**：raw **271.89 CPU·h** CI [268.52,275.57]；load-normalized（r=1.137）**239.04 CPU·h [236.07,242.27]** ⇒ 此前「485.75×1753=236 CPU·h」是**中心估计非最坏**；保守上界 267.39。3 槽 wall 模型 19.9–22.7 h（12 核）/29.9–34.0（8 核）/43.9 serial；3×RSS 20.75 GB < 24。**③ 交叉证实 inv 洞**：全量 emittability 普查 **恰 3/1,753 不可发射（80/506/1677）**，`inv/b` 零跨（如 [−5.78e+03,5.91e+03]）；叶 80 编译 rc=1+`sorryAx`（`unsolved goals ⊢ False`）；全案需重切 ⇒ **≥1,756 叶（+0.17%）**，这 3 叶 search 判定记 UNRESOLVED（`errq` 用了无效 `UB['second']`）；建议给 search 叶测试加 unary-box 前置条件。与 precision 车道独立同结论 |
| `c549-leaf-assembly-w1`（C549 G0 叶装配墙） | **完成：GO（2026-11-30；快照 93 文件（SHA 92/92 OK）、0 symlink；编排者独立复编两 assembly + 亲探三叶）** | 1125 角叶 + 0/1747 浅叶在**默认 `maxRecDepth`** 下 rc=0/0 error，`#print axioms` = 标准三；零 `set_option maxRecDepth`、零禁词、叶数据/陈述未改、无库侧 patch。**墙机制（PR-70b）**：应用 `checkNLI6_sound` 时结论的结构投影 `SJet.f (sRoot … sStepC)` 被 whnf ⇒ `sRoot` 展开 ⇒ 93 节点 DAG 整折（`Fold ↦ 83`）；H1 字面式全 rc=1。**修法 H2**：`generalize h : sStepC = s` + 对变量 step 应用 + `exact hh`（零 attribute/option，证明值仍是具体实例）；备用 local irreducible 两式亦绿。边界：`sRoot.f` ↔ `fn91` 表达式桥不在 G0（G1 A4） |
| `c549-bridge-cover-recon-w1`（C549 G1 桥/cover 侦查） | **完成：判词（2026-11-30；零 Lean；快照 12/12 SHA OK、0 symlink；主仓零改动）** | **legacy 不可复用**：`47f67379^` C549 家族 199 `.lean`/261,106 行、2,380 Sem + 900 Leaf，但 `dihY`/`atn2`/`Cover`/`lpIneqStatement`/`1.893` 0 命中；`*Sum` 只是叶检查合取。**桥**：A1 定义级；A2 现成（`PackingAuto25/Part02:721` / `Atn2Kit:50`）；A3 新建 120–200 行（HOL `Inequalities.hl:157`）；**A4 新主缺口 = `sRoot.f`/`fn91` ↔ `dihatn_x` 6D 对齐**，2D 模板可移植（300–400 手写 + 1,500–2,500 生成），须先 `rfl` 探针。**cover**：新建 QR 版 `PosTree6`/`Cover6` 120–180 行（dyadic 不能精确承载 3969/625）；1,753 叶 partition 三检已过（体积=1、无重叠、深 34、16 shard 1–186 叶），重切后 ≥1,756 需重生成。**装配**：16 shard → 顶层树 → 桥 → `Nli.lean:4306`；**工具链分叉待裁**：NLI6 olean 仅 4.36 池、`Nli.lean` olean 仅 4.32 池。G2 重切 + A4 探针已发车 |
| `c549-a4-align-probe-w1`（C549 A4 对齐探针） | **完成：A4-align 需要（2026-11-30；快照 38 文件（SHA 37/37 OK）、0 symlink；主仓零改动；6/6 探针用尽即停）** | **R1 两轮 NO-GO**：`rfl` 与唯一 `simp only` 均在默认深度撞墙（`SJet.f (sRoot …)` whnf 把 93 节点 Fold 折到 83 层；`Int.rec↦1241`/`List.rec↦944`/`Nat.rec↦812`），与 `F549` 形状无关。**A4-align 量级实测映射**：2D 模板 14.9 行/节点 × 93 ≈ 1,390 ⇒ 手写 330–450 + 生成 1,300–1,700 + **新发现代数桥 80–200**（证书 DAG 的 `0 - X`/`1 * Y`/ℚ cast ↔ 源形状）= **1,600–2,350 行**；建议拆 `sRoot.f = F549cert`（FoldP 链）+ `F549cert = F549`（纯代数）。**R3 = GO**：`p25w_atn2_eq_arctan hA` 直接项，`unfold dihXf; rw […]` 直接闭合（无需 ring/field_simp）；A1 `rfl`。**R8b = GO**：`lpIneqLookup "5490182221" = some lpIneqStatement_089` 由 `rfl` 直接过（不用 decide）；`simp only` NO-GO（`lpIneqTable` 未进集合）。**R7 = BLOCKED（工具链）**：4.32 编 AtanN/Sound/Cell6 均在首个 NLI6 import 断（`.lake-432` NLI6 0 olean），**不是** Mathlib API 失败。**续发**：A4-align（先代数桥闸）+ G3 cover checker |
| `c549-cover6-checker-w1`（C549 G3：QR cover checker） | **完成+落库 `5645e775`（2026-11-30；快照 36 文件（SHA 35/35 OK）、0 symlink；编排者亲编亲探）** | 264 行纯新增 `Cover6.lean`：`Box6`（6 QR 端点对，`mem` 精确）、`splitOKB`/`splitOKB_sound`（父盒=左右精确切分）、`PosTree6`/`coversB`/`covers_point`（结构归纳直接返回叶证明，不做 1,756 项 `List.all`、不碰 `sRoot`）；16 叶 pilot 根 `[2,2.52]^6`、深度 4、切点 `113/50`。**编排者亲验**：4.36 主池编 rc=0/0 error（5.18 s/5.9 GB）；`covers_point`/`pilot_root`/`pilot_coversB` = 标准三，`splitOKB_sound` = `[propext, Quot.sound]`。坏切分负探针 PASS；16 叶 decide 成本 +0.14 s/+0.28 GB。落库前仅去掉文件末尾多余空行（whitespace-only） |
| `c549-invguard-resplit-w1`（C549 G2：inv 守卫重切） | **完成：1,983 叶全发射（2026-11-30；快照 42 文件（SHA 41/41 OK）、0 symlink；零 Lean、主仓零改动）** | 复现 v1 逐字节同（1,753 盒/upper 0 差）；镜像只加 `inv_box` 跨零守卫 `0<I.lo ∨ I.hi<0`；v1 审计恰 3 坏叶（80/506/1677，均为 `VBq` 通道）；按 M19 重切为 **67/74/92 叶（+233）⇒ 1,983 叶**（<2,000 帽），深 34、0 未闭；体积比 1.0、0 内部重叠、1,983/1,983 中点树可达；**1,983/1,983 emit_ok**（inv/sqrt/atn 域违规 0），upper ∈ [−0.6891765, −9.897e−5]。16 个 depth-4 shard 新计数（0000 147 / 0100 168 / 1110 92 + 13 个不变），最大 shard ≤186。**caveat**：镜像 `sqrt_box` 严格正性未查（本轮 0 触发，记 UNRESOLVED 潜在项） |
| `c549-a4-align-w1`（C549 G5 前置：A4 对齐构造） | **完成：GO（2026-11-30；快照 37 文件（SHA 36/36 OK）、0 symlink；patch 纯新增 3 文件 1,398 行，`git apply --check` PASS；零落库）** | 三定理全标准三、默认 `maxRecDepth`、零 option/attribute：`F549cert_eq_F549`（代数桥 195 行，第 1 轮）、`sRoot_f_eq_F549cert`（FoldP 链，手写 464 + 生成 739，第 3 轮）、`sRoot_f_eq_F549`（合成）。8 次单文件 4.36 编译 ≤6.56 s/6.07 GB；叶 `C549NLI1125` sha 与 G0 岛逐字节同。**落库依赖 G4 叶模块**（`AlignKit6` import `...NLI6.C549.C549NLI1125`，主仓尚无），且待工具链判决；作为 G5 资产保留快照 |
| `c549-nli6-432-port-fix-w1`（C549 4.32 port fix + 双工具链闸） | **完成+落库 `c463a780`（2026-11-30；快照 194 文件（SHA 193/193 OK）、0 symlink；编排者双闸亲跑）** | patch 4 文件 +13/−7：Jet6 canonical import + 2 行 `Wt0JetKit` shim（修 floating-olean，PR-69）、AtanN 3 proof-body（`Rat.cast_zero`/`push_cast at h`）、SegKit 1 对括号（4.32 不认 `decide (b=true) ≡ b` 的 defeq）；零陈述/定义改动。**编排者双闸**：4.36 19/19 模块 + 叶/assembly rc=0/0 error，AtanN 4 定理标准三；4.32 fresh pool 21/21 模块 + 叶/assembly rc=0，`c549_leaf_1125` 标准三。**C549 后续 G4/G5 走 4.32 验收根**；4.36 完整 NLI 恢复的 5,979 缺口不受影响。止损偏差（SegKit 第 2 个改源模块）按 1 对括号 proof-only 接受 |
| `s2-unitprice-probe-w1`（S2 单价 1-cell 探针） | **完成：R2 一次性形态 NO-GO（2026-11-30；快照 54 文件（SHA 53/53 OK）、0 symlink；主仓零改动）** | 发射件 `decide +kernel` 在 **113.17 s / 17.2 GiB** 被 `-M 16384` 内存阈值中止（`lean::memory_exception`，非 depth/heartbeats）⇒ 无 axioms；3 节点 tiny 对照 PASS（`[propext, Quot.sound]`）⇒ kit 语义正确、失败在规模/表示（递归 λ-jet 无值共享）。重投影 cell 层 **≥30.91 h = ≥4.90× HOL**（全族 S0 7.20×）；**2.23–2.76× central 对该形态判死，tier-ii→R2 不得按此形态排产**。通用 Taylor 件 `Taylor2.lean` 5 定理全标准三（`taylor2_1d` 精确 1/2 Lagrange 余项、`curv_combo`、`hbound_valid_shape`/`hbound_valid_of_bridges`）。**未测**：AccKit 分段 fold 变体（UNRESOLVED）。判死对象仅「R2 一次性递归 λ-jet 核内 decide 形态」，不判数学 |
| `t11-engine-leaf-w1`（T11 ENGINE-LEAF 19 条 glue） | **完成+落库 `786332a9`（2026-11-30；快照 78 文件（SHA 77/77 OK）、0 symlink；编排者亲跑 4.32 闸）** | 19 条 `nliT11_*` 的 `sorry` → legacy `T11Glue` 粘合，陈述逐字节未改（19/19 静态对账）；`Nli.lean` +693/−19。**编排者亲验**：4.32 `Nli.lean` rc=0/0 error（237 s/9.6 GB，warnings 497；Assembly/Final rc=0）；根面 **589 行 sha `b2b6ebff…` 逐字节不变**；抽样 3 条 T11 标准三；atlas `--check` PASS（472 = 442+30、426 open + 70 closed）。**605 olean 回灌** `.lake-432`（602 cert 模块重编 176 min）；4.36 侧 602 模块未编（deferred）。**SORRIED 491→472** |
| `nli-checker-census-w1`（47 债 tag/形态/成本普查 + schema v0） | **完成（2026-11-29；零 Lean；快照 SHA 16/16；编排者复算 class 1/42/4、round-trip 264/264 + 152/152）** | **关键发现：42/47 是 6 维盒，`checkNLI2` 是 `Fin 3 → ℝ`（10 通道）⇒「零新 tag 可直接做的下一批」= 空（除 wt0）**；先决条件是 **6D jet lift（28 通道，结构性，非 tag）**。分类：① tags 0–8 覆盖 **1**（wt0）；② 差新 tag **42**（`dih`/`atan2` arm 家族 = 1 个 `matan_arm` 字段 12 ids，非 12 个 tag；1 条另需 `ite/bump`）；③ 形态不匹配 **4**（Ox3q1h 230 / TerminalV11 109 / LpIneqs 127 / Kcblrqc 28 registry）；④ **0**。算子成本：`matan` **2.22 s / 26.8 G 每节点 [实测]**、sqrt 2.86 G、inv 0.25 G、mul/add/sub 0.62 G；**matan 主导 41/42 条**（wt0 46%）。42 条算术债总 `[EST]` ≈2,084 h（3D 单价）/≈5,210 h（6D），**其中 WKGUESB 独占 1,912 h** ⇒ 其余 41 条约 **172 h（3D）/≈430 h（6D）**。Cheapest-5（6D lift 后）：RQWUDDU 0.01 h / BIXPCGW7… 0.43 / QITNPEA1_1_1 0.44 / PEMKWU 0.53 / ZTGIJCF4 0.55。Schema v0 round-trip：wt0 264/264 + 端点 4/4；wt1 两箱 152/152 结构行；缺口 G1–G11（6D 28 通道、arm 字段、sqrt Nat 见证、dih、ite、析取终端、坐标比较、cell/cover、registry、DCJet 系数）。主仓零改动 |
| `nli-6d-lift-recon-w1`（6D jet lift 预研） | **完成（2026-11-29；零 Lean；快照 SHA 23/23；编排者复核文件/§8 ERRATA）** | **推荐 A′：generic `Fin n` 写法、只在 `n=6` 实例化、3D `JetD`/wt0 路径 byte-identical**。`Jet(n)` = v + `g : Fin n → QI` + **full** `e : Fin n → Fin n → QI`（数据字段无 dependent proof；`JetEq` 去掉 `h : j ≤ i`）。审计 17 文件/1,254 声明/8,684 行：core+tag8 = 325 decls/4,256 L（FREE 235/2,175、BINDER 21/666、INDEX 60/1,318、STRUCT 9/97，逐条 `AUDIT.tsv`）。行数：A′ **1,150–1,300** 新写 + 666 rename + 150 probe；clone B 1,912–2,200。成本：`f_arith=3.05`（2.80–3.33）、`f_matan=1.94`（1.86–2.04）、聚合 **2.55**（census ×2.5 数值对、理由错）；6D wt0-class 叶 **≈73 s [EST]**、bank 中位 181 s；42 债 **5,338 h [EST]**，WKGUESB 4,898 h ⇒ **其余 41 条 440 h**。Step 0 探针 P1–P6 已写未编（229 行；P4 fail ⇒ A′ 死、退 B）。风险：`Fin n`/`Finset` 归约、4.36 **maxRecDepth 墙**（28 通道更重，PAUSE 不提限）、oleans 50–80 GB、per-box RSS 8–12 GB（≤2 并发）。**ERRATA**：checker 资产只在快照/pool，主仓 git 无 `Wt0JetKit.lean`/`GenericSound.lean`（`git log --all` 空）；`branch_pos` 不需要 checker 终端（= `dSlackOk` on `add(cst c, expr)`）。主仓零改动 |
| `nli-checkcell-generic-w1`（通用 `checkCell_sound`） | **完成（2026-11-29；≤1 Lean；快照 SHA 184/184；编排者复核公理/陈述/池 138/138）** | Step 0：13 模块 4.36 闭包，7 缺失全 RC=0/0 sorryAx；共享池 `/tmp/nli436-base/pool` 138 oleans + `READY` + manifest 全验；`MIGRATION_MAP.md`。**4.36 blocker（UNRESOLVED）**：`Wt0Instance` 最终应用 `wt0_generic_pass := checkNLI2_sound …` 撞 elaboration `maxRecDepth`（`hcheck0`/`hstep0` 已绿、标准三；禁 `set_option`）；绕法未找到，消费方用 `Wt0Check.hcheck0` + `Wt0InstanceND.hstep0`。Step 1：`CellSound.checkCell_sound`（β/E 全泛型，标准三）+ `checkCell_sound_exists`（`[propext, Quot.sound]`）+ `checkCell_sound_glue` + `NLI2.checkBoxN_sound`/`checkCellN_sound`/`…_exists` 全标准三；`checkNLI2`/`checkNLI2_sound`/`sRoot`/`NLICert2`/`NNode2` 源码与 dMatan 快照 `cmp` **IDENTICAL**。2–3 箱探针：每箱一次 `decide +kernel`，cell 用 `simp`+`rfl` 组装。实测：真实 wt0 264 节点 **24.03 s / 251 G / 7.0 GB** per decide；3 箱同 cert 23.84 s（term sharing）；fold-only 11.5 s、终端 `dSlackOk` +13 s；合成 cert 1,200 节点/6 matan 6.64 s 无节点上限。`CellPacking.md`：一箱一次 decide，wt0 80 箱 ≈32 min 串行 / 16 min 双车道；221 箱 50–82 min；2 并发内存安全，221 一 decide 仍禁。主仓零改动 |
| `wt0-matan-cheap-w1`（cheap matan bracket） | **完成：Phase 0 GO；Phase 1 闸 FAIL（2026-11-29；≤1 Lean；4.36；快照 SHA 123/123；编排者复核公理/模型/单位）** | Phase 0：v 可宽 δ*=0.136/0.164/0.137/0.444/0.608/0.595（节点 68/122/172/206/229/253），最小 ≈27% 值尺度；slack 对 δ 严格线性；ideal floor 6.714e−3、P9 只花 2.01e−3 ⇒ **2.2 s/node 不是精度买的**。Phase 1：**`uC.value` = P3 hull（`lk_matan_direct` order-3/5）；`first`/`second` 常数 `[-1/3,0]`/`[0,2/5]`；`uB.value=[0,1]` 常数且不进 10 通道**；root slack **3.815766639793401367e−3（基线 81.1%）**、`hcheck0=true`；`hcheck0`/`hstep0`/`stepMatanBox`/`matanSJet`/`stepMatan_sound`/`dMatan` 标准三、`dP3` 无公理、零 sorryAx（编排者独立 probe）。**负结果**：全常数 value 变体 slack **−1.559187e−2（FAIL）** ⇒ value 必须保留 P3 hull。实测：`Wt0Check` 23.32→**20.08 s / 230.7 G**（vs 265.3 G）；六节点 12.77→**9.53 s / 105.6 G**（2.13→**1.59 s/node**）；floor 10.55 s/125.1 G。**闸 FAIL**（六节点 ≤3 s、net ≤11 s）。**单位**：lane 的 8.96× 是 `Wt0Check` decide 模块口径（net 16.48 s）；全叶 +`hstep0`（41.56 G）+ wrapper（≈13.5 G）⇒ 投影 **≈285.8 G ≈25.3 s raw / 21.8 s net ≈11.8×**（旧 13.5×，−13%）。残余 9.5 s = 冻结的 `hComp matan` Hessian 形状（PBq ~520-bit、乘积 ~1040-bit、10 次 `roundQI`/节点）的**实测下界**；源级去重无效。**可复算**：`gen/repro_final.py` 独立复现精确 slack（编排者亲跑）。4.36 wrapper 仍 maxRecDepth。下一步（若追）：scalar-curvature 表示（10→5 通道）零 Lean 斜率探针。主仓零改动 |
| `wt1-cell-checker-recon-w1`（wt1 cell checker 侦查） | **完成：GO（pilot-gated）（2026-11-29；零 Lean；快照 SHA 全验）** | 152 节点/箱：16 叶 + 87 mul/21 add/9 sub/13 inv/6 matan；无 sqrt/atan/log2/ite；需 **12–13 个新 tag**（matan 7 value + 5 partial + 1 Dlt corner）。cell fold = `bs.all checkBox`，每箱一次小 `decide`（全体 221 箱单 `decide` 外推 ~1.5 TB RSS）。**D5 中心 2.29×（4,886 s）**、乐观 1.40×、保守 2.85×；M1 形态 **3.38× NO-GO**。D3 43.5×→~2.9×（cover 3.01 MB = 62%，地板 1.82×）；D4 3.63→~1.8 MB/box（0.50×）。对齐 `fEval = w1F3Z/O` 箱无关（2×57.3 s 一次）。pilot 1 箱 `W1DC_15869_LLLLLLL_zero_0`，闸 `t_box ≤28.98 s` 且 `≤0.476×` 同日 L1；止损 450 行/3 轮。**4.32.2 only**（4.36 无 TaylorSecond olean）。主仓零改动 |
| `qitnpea-delta-bernstein-w1`（DELTA/Bernstein 收窄） | **完成：UNRESOLVED，但路线已优于基线（2026-11-29；`agent_3d7e0216`；零 Lean；快照 SHA 63/63）** | 根因不是 DELTA，而是 `sqrt`→`inv` 链双重过估：`VB(sqrt(4x·DELTA))` = [-112.3,298.0] vs 真值 [65.6,114.7]。**natural operation ranges**（单调 sqrt/inv/atan、双线性 mul、和 add 与 Taylor 包络取交）单独 21.7×（t=1/2），106→85 叶；**exact poly nodes**（DELTA/delta4/4x·DELTA：二阶偏导多线性⇒E 精确，三阶常数⇒T 点区间）再 1.04–1.41×，85→**73 叶**。**根 `R3_cert` 有限 = 72.7083**（节点 415→227；仍 2,156× 预算 ⇒ 1 叶死）；73/73 全闭，max depth 10，最坏余量 −1.5195e-3；**内容 73×105=7,665 vs 312×28=8,736 = 0.877×**（node-aware 0.480×）。**编排者独立复跑 `dfs_p.py`：145 cells / 73 leaves / 0 fails / 262.7 s，depth hist 与 worst −1.5195e-3/最坏路径逐位同**。**`atan2` 改形 sound 但 1.01–1.34× 更差，否决**。**Gate UNRESOLVED**：73 ∈ [30,106]；≤30 需 λ≤0.28（R3 均匀再压 3.6×），point-value floor 4 叶 ⇒ 结构未封死，缺口 = 九项 cancellation，只有 affine/centred 表示能破。**ERRATA**：DELTA 真值范围 [171.789482, 518.048343]，不是 [171.8,580.3]。主仓零改动、未落库。**2026-11-29 用户裁决：记录并暂停**——不投 Lean 量产；card v2（零 Lean）仅作记录 |
| `wt0-generic-literal-w1`（cert 字面量 + f263 对齐） | **完成：字面量路线 NO-GO（2026-11-29；`agent_d0abcbf7`；≤1 Lean；快照 SHA 65/65 + 自身条）** | ① checker 自身 `dOp` 已能产出 264 jets（`gen/dump_lits.lean` → `dump2.out`；node 263 `v.lo.n` = `s_264` `gate_eval` = 887509…，编排者已对表）；② **per-node 字面量 + `evalStep2` 校验 = 27.46 s/344.4 G（2.1× 回归）**；root literal + `decide (rootLit = root)` = 13.64 s/159.7 G（≈ baseline）；**baseline 恢复，编排者独立复编 12.87 s/159.2 G/6.82 GB、rc=0、0 error ⇒ net ≈9.35 s/119.2 G（2.6× over 3.7 s）**。根因：kernel 无 memoisation，literal 只省 projection、不省求值；`decide (rootLit=root)` 与 computed-root `dSlackOk` 同价 ≈5.1 s ⇒ **任何 sound root check 必付的根求值已高于 3.7 s，2× 在本 one-decide 架构下不可达**（非“未达成”）。③ `f263` 对齐 **BLOCKED**：`AlignKit.lean` 248 行、标准三（`stdStep_f`/`fold_map_f`/`sRoot_f_eq`）；卡点 = `idxGetG` 的 `prev.length - 1 - i`（`Nat.sub` 非尾），128 元累加器撞默认 `maxRecDepth`；编排者独立复现：`acc128.length = 128 := rfl` OK、`acc128.length - 1 - 127 = 0 := rfl` FAIL。最小 sound 修法 = `idxAt prev pos` + 每节点字面位置 + fold invariant 桥（不改陈述/不提限）。主仓零改动、SORRIED −0、未落库 |
| `wt0-cost-recon-w1`（wt0 成本解剖） | **收线（2026-11-29；`agent_1034d17b`；零 Lean）** | 7,783 声明全分类；成本 ≈ **1.14 M instr/源字节 ±10%**（不是按 lemma、不是按位数；G66 反证：精确叶位数 2.26× 反而省一半指令）；**import 地板 3.40–3.62 s 与叶内容无关**（154.8 MB olean 只值 0.22 s）⇒ 3 模块/叶的现状打包**清零也到不了 3.7 s**，2.2 s 低于单模块地板；`decide` on `Int` 作主方案 **NO-GO**（要 36×/61×，0.475 ms 只买 ≈12.6 B，D3 仍 3.7–5.2×）；verified checker **仅在“不落端点字面量、内核重算”形态 GO**（`HullTreeC` 3.32 s/节点 = 237× 慢因 `Dyadic.ble` 每次重算 `2^(Δe)`）；10 节点 gate 已转达 checker。产物 `~/c17_backup/lane_snapshots/wt0-cost-recon-w1/{COST_MODEL.md,RECOMMENDATION.md,data/}` |
| `wt0-jet-checker-w1`（wt0 verified checker） | **完成：两轮（2026-11-29；`agent_da36fed7`；≤1 Lean；10 节点 PASS；264 faithful 258/264；comp 优化止损）** | **matan 修正**：旧 3/2 项 → kit-true P9/PU9，6 节点全匹配；`s_264` 证 `(X263.v.lo).n = hv263`。**通用层** `NLICert`/`checkNLI` + 7 spec 引理；wt0 首实例。**Gate**：10 节点 net 0.07 s/2.0 G ⇒ 1.2× PASS；忠实 264 net 0.25–0.29 s/9.8–11.1 G（258/264 重算 + 6 matan `dLit`）。**Round 2**：(c) 通道限制**零收益**（父节点都消费十通道）；(b) `stepSqrtBox`/`stepInvBox` 设计+草稿但**未落**（一个冗余 case，二轮同一区域触发 §7 止损；草稿未入快照，仅 ROUND2 §2 形状）；`dMatan` 未做；完整 264 叶未装配。剩余：22 sqrt/inv ≈7–13 s（sqrt 已 20.7→15.3 G）。**已转 `wt0-jet-box-w1`**。SORRIED −0、未落库 |
| `wt0-jet-box-w1`（box-parameterised step） | **完成（2026-11-29；`agent_17fb5c6b`；≤1 Lean；完整 264 叶编译；net 11.6 s，3.1× over 2×）** | `stepSqrtBox`/`stepInvBox` 落地；6 节点 sqrt 探针 **4.17 G net（2.86 G/节点，原 15.3 G）**，inv/mixed 0.25–0.26 G/节点；**根因** = inline `(by decide)` 重复 5×，命名 side facts 即降。**完整 264 叶编译 rc=0**：258/264 `JetEq` 证明 + **6 个 matan 节点为显式假设**（已验证字面量；`dMatan` 未做）；`wt0_leaf_pass` = **标准三**，`eq263` = 标准三，root `X263.v.lo = hv263`；**15.30 s / 210.0 G / 7.40 GB / 1,654 行 / 130,082 B / olean 2,728,376 B**。**Net 11.6 s vs 3.7 s（2×）= 3.1× over；5.3× over 1.2×**。瓶颈已不是 comp 节点，而是 `JetEq` 链的**超线性**代价（1–130: 0.31 G/节点；200–263: **1.47 G/节点**）；同 DAG 纯数据 `s_264` 仅 0.4 s/11–13 G ⇒ 证明链是 checker 的 13×。下一杠杆：per-node channel-level `JetEq`（九条定长引理，est. 5–6 s）或通用 `checkNLI_sound`（结构性，目标回到 0.4 s）。SORRIED −0、未落库 |
| `wt0-checker-parity-card-w1`（R1 checker 六维卡） | **完成：UNRESOLVED 预注册（2026-11-29；`agent_a3caa584`；零 Lean；快照 SHA 3/3 OK）** | R1 六维卡：D1 **PARITY（计数 80/79）但覆盖率 1/80、0/79 glue、0/1 桥，且 R1 无 glue 机制**；D2 STRUCTURAL-DIFF SD-2 + DIFFERS（中间组织，需 SF 备案）；D3 **UNRESOLVED**（实例 vs 七机制文件 11.36×；per-pass 分母不存在）；D4 STRUCTURAL-DIFF SD-1（下界 **0.07–0.35 MB/cell [EST]**）；D5 **UNRESOLVED**——现状同口径 **72.9×**，**cell 级口径待用户批准**（cell ≤295.0 s = 2× / ≤177.0 s = 1.2×；单叶模块口径算术不可行）；D6 PARITY（类别）。**Q1 = cell 口径批准是 264 节点车道的硬前置**；10 节点 gate 仍未出。产物 `~/c17_backup/lane_snapshots/wt0-checker-parity-card-w1/{PARITY_CARD_R1_checker.md,EVIDENCE.md,OPEN_QUESTIONS.md}` |
| `wt0-emitter-v2-w1`（wt0 单叶 emitter v2） | **完成：单叶 PASS（2026-11-28；`agent_a97a6596`；独立复编 PASS；未落库）** | 264 节点二阶叶 3 模块，独立复编 **134.34 s / 8.44 GB / 0 error**；`wt0_leaf_pass` 标准三、零 sorryAx；oleans 37,903,376 + 52,236,808 + 64,612,584 B。**D3 = 3.58 MB vs HOL 七机制文件合计 314,875 B = 11.4×**（口径错配：生成叶实例 vs 共享机制；per-pass 同口径 UNRESOLVED，见 §8 2026-11-29 ⑧）；**D5 = 单叶 134.34 s vs HOL 整 cell 147.508 s（80 pass/79 glue）⇒ 每 pass 1.84 s，约 73×（整 cell [EST] 2.99 h）——D5 OVER-BAND 独立成立；旧“0.91× 同量级”是单叶 vs 整 cell 的错比，已记 ERRATA**。六维桥 `wt0_13067_LLLLLLLL_pass` 仍 1 error（`fTop_eq`）；不闭债、SORRIED −0。下一步：`wt0-bridge-w1` + 2 叶 sibling/glue pilot；80 叶量产需 D3/D5 双明批或换表示 |
| `signcert-curv6-centered-w1`（V4 y6 hcurv 全窗口） | **完成：全窗口闭（2026-11-28；`agent_d8c930b7`；资产落库 `f433312e`；用户明批 51 盒）** | centered/mean form **结构性不可用**：TM `w=1/256` 时 `err=15977.3`、loBound ≈ −1e5（`(A·u)²≈2.5e11` 与 ~9 个数量级相消）；符号导数 344,189 节点、K≈1.6e3 ⇒ 30–60 min/盒。**实际证书** = 51 个自适应 dyadic 盒（宽 15…40/4096，零重叠，覆盖 `[2,631/256] ⊇ (2,2.4635)`）+ `SignCertIcc.glue`；`curv6_nonpos_window` **430 行**；独立复编 **RC=0 / 0 error / 644.94 s / 6.46 GB / olean 664,240 B / 6 条标准三 / 零 sorryAx**。最小余量 +0.000901（盒 3）。**不闭任何债**、12 片 V4/5D 未动、SORRIED −0。ERRATA：车道内 51 盒批准因 UI 未同步到编排者，用户 2026-11-28 已确认；收线时主仓有一个未跟踪的同内容文件（apply 前已存在），内容与 patch 逐字节同 |
| `ztg-trio-signs-w2`（ZTG trio 符号 w2） | **完成：PARTIAL（2026-11-28；`agent_699b9eda`；两文件落库 `0f325dd5`）** | 8 字段 **0/8 真证但 8/8 数学成立**（124 采样/region、mpmath 40 dps；`f''·√Δ` inf/sup ∈ [−6.48,−1.65]，`f'·√Δ` ∈ [+0.271,+5.35]，最紧余量 +0.2710）。**1 张全盒 vol 证书**：`ztgVolY2_y6_scaled_le` on `ztgBox 1 0 0 0`，512 叶 / 511 内部节点（合计 1,023；cost-recon ERRATA，旧写 895），8 条公理 6 标准三 + 2 `[propext, Quot.sound]`、零 sorryAx；独立复编 3,724 s / 8.17 GB / olean 9,105,128 B。**条件桥** `ZtgTrioScaledSigns`（8 条无根式 scaled）→ `ZtgTrioSigns` → 3 条债级 `_of_scaled`，6/6 标准三；3.63 s / 5.87 GB。**负结果**：96 张（24 region×4 片）路线被 32 个 region/分支中 24 个 ≥0（max +4.10）证伪；`vol` 与 `SD` 强负相关，合并分子 ≥1.6e5 单项式（SD 40,206 / DihY2 1,759 / vol 77）；`SD` 是硬墙。三债未闭、SORRIED −0、D3 未动 |
| `ztg-bernstein-pre-w1`（ZTG Bernstein 预认证） | **完成：A/B UNRESOLVED（当前表示）、C GO（2026-11-28；`agent_38618eb5`；零 Lean；快照 68 项 SHA OK）** | **A 解耦-4 36 片 6-D `f''`**：数学真值 36/36 负（最坏 −0.2631），但 1 盒上界 +38.0…+170.7、32 盒 +8.4…+33.1、p=2.1–2.6 ⇒ k*=7.6–22.8、2.6e4…6.1e6 盒/片、合计 **≈1.8e3 CPU·h** ⇒ **当前表示 UNRESOLVED**。**B W3 7 片**：真值 −0.2561…−0.3909，32 盒 +19.7…+41.8、k*=11.4–14.5 ⇒ **≈2.7e2 CPU·h**，同 UNRESOLVED。**C 顶点 1-D GO**：dec4 **36/36 = 1,152/1,152 顶点**、W3 **5/7**（4 个 poly 角部分）。新资产：`A³f''=c₋₃+c₋₁W`（有理，对表 43/43 worst 1.05e−15）、Δ>0 全 43 盒闭合、独立复现 +41.94/+9.36。新负结果：非切片坐标单调性/凸性均假 ⇒ 顶点降维封死。坑：`L=−50/13`。**不发解耦-4/W3 当前表示 Lean 量产；非数学判否** |
| `qitnpea-leafdata-recon`（QITNPEA 309 叶数据） | **完成（2026-11-28；`agent_beae62ee`；零 Lean；快照 21 MB/1,221 文件 SHA 全 OK）** | **导出**：case 13031 = **0/309**；唯一真实 per-leaf HOL 资产 = 同族 13037 的 **248 叶全导出**（`result_tree_2028.json` 495 节点）。**重建**：SAFE-CSE 确定性；13031 全树 **312 pass / 311 glue**（617 节点、38.8 s、36 MB、精确分割根盒）；首叶 19/19 全等；312/312 通过 `qitnpea-leaf-v1` schema、emitter v2 原样接受。**ERRATA**：原 309/308 是 CSE 污染搜索的叶数（独立 Decimal：真值 f=−0.080415628/∂1f1=−1.634e−5 vs 原导出 f=−0.086072444/∂1f1=−2.0226e−2；SAFE-CSE 与真值 1e−8 内一致；495/495 路径盒逐位同、17 判定不同、231/231 f/df/upper 不同）⇒ **309 不再是目标/验收口径，sound = 312/311**。**kit 风险**：312 叶仅 279 PASS/27 NOTPASS/6 atn ERROR；分裂修叶后 364 PASS + 13 blocked（377）；13037 同类 214/22/12。**成本**：数据侧 8 case <20 min；Lean 312 叶 ≈38.5 h 串行 / ~12.8 h@3、3.4 GB、≈138× HOL（STRUCTURAL-DIFF，量产需用户明批）。下一步：kit atn `|t|>1` 分支、emitter f2/参数化名；原 309 权威数据需重跑 instrumented HOL（需明批） |
| `ztg-trio-signs-w1`（ZTG trio 8 符号） | **完成：PARTIAL（2026-11-28；`agent_e25df641`；零声明可落、无 patch、主仓零改动）** | 8 字段 **0/8**，三债仍 `sorryAx`、Assembly 未动。**结构定理**：`f''=√Δ·V`，V 无根式（106 个 sqrt 的 radicand 全是 `Δ`/`4y_i²Δ`；`U≡0` 124 点精确）⇒ `f''≤0 ⟺ f''·√Δ≤0`（纯有理式）。**负结果**：整条 f'' 34,017 节点/106 sqrt；一阶 TM ks=1/2/3 全失败（`W(Δ)=372` vs `Δ=300`）；单项在 256 盒 err ~50×真实变化、err 只线性降 ⇒ 整表达式需 ~10⁴ 盒。**pilot 已通**：`(ztgVolY2_y6/2)·√Δ≤−1/5` region 1，16 个 `checkPosTMHull decide` 全 PASS，RC=0/0 err/30.8 s/7.40 GB/olean 2.72 MB；标准三 + `[propext, Quot.sound]`。剩：16 路簿记、另 3 片、24 region×4 片≈96 证书；下一载体 = 分量·√Δ 标量多项式 + `checkPosTMHull` + `SignCert` |
| `nli-signcert-gapA-w1`（SignCert C.2 原子） | **完成/落库 `c308f097`（2026-11-28；`agent_a1f03ac9`）** | `Gamma4SignAtomEval.lean` 1,404 行 / RC=0 / 0 error / 101.1 s / 6.94 GB / olean 19.4 MB；**缺口 A 全闭**（`dih2y1..6` 6/6 + 12 x 原子 + 11 叶子），**缺口 B 全闭**（`lm_eval`/`dihY1_eval`/`g4cpD2_6_eval` + 单条 `g4cpCurv6_eval`）；样本 `hcurv` `(2,2.017578)` 用 8 个重叠子盒 + `SignCertIcc.glue` 真闭，全窗口需 **119 个 1/256 盒**（≈22 min / ≈480 行，超止损线需明批）或 centered form（≈11 盒/130 行）。49 标准三 + 2 `[propext, Quot.sound]`，零 `sorryAx`。**ERRATA**：467 KB 恒等式无需 `div_eq_div_iff`，正解 = 全展开 + `push_cast` + `ring`；验收须宽 error 扫描 + olean 存在。 |
| `ztg-joint6-trio-w2`（ZTG joint-6 trio） | **完成：PARTIAL（2026-11-28；`agent_1c8df2b6`；资产落库 `fb114ed1`）** | 3 个新模块 `lean/Kepler/Nli/Kernels/Ztg/Trio/{ZTGTrioSecond,ZTGTrioBank,ZTGTrioConcave}.lean`（457/347/702 行），3/3 RC=0 / 0 error / 0 warning、**48/48 标准三**；C1 `w=2` 一/二阶导 + 连续已闭（复用 `g4cp` 括号，省 ~26 条 wide）；D1/D2 36 角接线 + `_of_slice` 条件桥；剩余 8 符号冻结为 `ZtgTrioSigns`，三条债级 `_of_signs` 已备（标准三）。**三债未闭、D3 未动、删除面 0**（Assembly 仍含 `sorryAx`）；C2/C3 实测余量 `f''` −0.118…−0.171 / mono +0.018、+0.030，朴素 IA 整盒上界 +3.88（k=3 +2.46）⇒ 需 Bernstein/单调性证书 |
| `nli-p5b-banks21-w1`（NLI reorg P5-b） | **完成/落库 `73f4a70f`（2026-11-28；`agent_3c4905dd`；patch 相对 `ce251424`、apply 于 P6 `5786d772` 之上）** | `NliBanks21`（397 行，blob `4b4927bd…`）搬入 `Nli/Banks/Cell3/`（无 shim）；6 个 tracked consumer + 2 个 legacy 文件只改 import 行；`gen_m9.py:556` 改模板、`gen_all.py` 新增显式 `--write-manifest`、`manifest.sha256` 重钉 221 行（漂移仅 import 行：221/221 回退旧行 = 旧 manifest）。车道 254 模块重编 RC=0（7,005 s；221 W1DC = 6,792 s，峰值 8.99 GB）；合并池（P5-b 池 + P6 52 olean，52/52 源逐字节同）重编 `NliBanks11`/`NliBanks21` 后根面 **589 行 sha256 `b2b6ebff…` diff 空**；`.lake-432` 整池同步（305 文件 / 1.83 GB，9,487 olean）后亲跑仍同；Text 锥 885、Final 9,165、census 七项 pin 全不变；`make gen-wt1` 221 件 / `check-wt1` 0 bad |
| `nli-p6-textkernel-w1`（NLI reorg P6） | **完成/落库 `12196186`（2026-11-28；同一 `agent_92194d2a`；tree `e25454c1` 与车道 index 全等）** | 36 个只被 NLI 消费、不在 Text 锥的 Text 模块（**74,812 行** = 原 14 件 9,205 + 扩单 22 件 65,607）搬入 `Nli/Kernels/{Gamma4,Ztg,Ztg/Trio}` + `Nli/Banks/{Tsk,Cell3}`；77 条 import 切新路径（**54 文件** = 44 非 legacy + 10 legacy import-only）；7 件纯 R100、29 件仅自身 import 行变化，+77/−77 全为 import 行。52/52 编译 RC=0（3,129 s；CornersK 565.6 s / CornersP 542.2 s）；根面 **589 行 sha256 `b2b6ebff…` diff 空**；Text 锥 **885 与 Final 9,165 均不变**；census 七项 pin 全不变。验证池保留 221 W1DC 旧 olean（重编归 P5-b），clean 池只跑 FQN 负探针 |
| `nli-p5-cleanup-w1`（NLI reorg P5） | **完成/落库 `20de99c2`（2026-11-28；同一 `agent_91396585`；tree `2b970d82` 与车道 index 全等）** | 146 条旧 import 切新路径（**78 文件** = 69 非 legacy + 9 legacy import-only）；**58 个 shim 全删**（136 文件 +146/−262，非 import 行改动 0）。4.32 下 69/69 模块 RC=0（1,508 s）+ Final RC=0；根面 `#print axioms` 589 行与 P5 前 sha256 均 `b2b6ebff…`、diff 空。default 闭包 **885 不变**、Final **9,199→9,165（−34）**；`sorry_census` 7 项 pin 全不变；全树旧路径文件 0、旧 import 0。`NliBanks21`/`gen_m9.py` 未动（P5-b） |
| `nli-p4-assembly-w1`（NLI reorg P4） | **完成/落库 `502414b0`（2026-11-28；同一 `agent_ca44ed41`；tree `40654dd1` 与车道 index 全等）** | `Assembly.lean` 188–1842 行（**113 个 NLI 债声明**：97 `nli*` + 14 非 nli private + 2 LP 查询引理）原样搬入 `Kepler/Nli/Assembly/Nli.lean`（1,756 行）；Assembly **1,972→318 行**，namespace/FQN 不变。搬块 1,655 行逐字节一致（sha256 `8c8a9544…`），声明名集合 113/113；4.32 下 Nli 42.4 s / Assembly 6.1 s / Final 6.1 s 全 RC=0；根面 `#print axioms Kepler.the_kepler_conjecture_e2e` 589 行与 P4 前 **diff 空**（sha256 均 `b2b6ebff…`）；重编 `Final.olean` 与基线逐字节同；default 闭包 **885 不变**、Final **9,198→9,199（+1）**；`sorry_census` 改 Assembly 债区文件集，数字 48/496/53/48 不变 |
| `nli-p2-move-w1`（NLI reorg P2+P3） | **完成/落库（2026-11-28；同一 `agent_23a511f9`；tree `7622889f` 与车道 index 全等）** | 58 个树内手写 NLI 模块 `git mv` → `Kepler/Nli/{Banks,Kernels}/`；8 个 legacy 真资产（10 源文件 → 7 目标）拉回；58 个旧路径 2 行 shim。内容零改动（58/58 + 8/8 blob 全等；Wt0 合并逐行 verbatim）；4.32 单文件编译 **155/155 RC=0**；7 条 `#print axioms` 全标准三；default 闭包 **885 不变**、Final **9,164→9,198（+34，零丢失）**；静态闸双 PASS。未搬 `NliBanks21`（P5-b）、`Gamma4SharpRoute`、51 生成物 |
| `tsk-opt-m2b-w1`（SUBCELL） | **完成：C-FAIL（2026-11-27 用户选 C；同一 `agent_136ccdb4`；零 Lean）** | K=2/4/8 单轴 slab 子格；containment **6.8% / 91.0% / 99.7%** 叶不落在所属 slab ⇒ 中心归属不 sound；**sound 重放 K=8 = 44.4% < 50%** 触发判据；唯一 sound 的树节点盒 d=2 **61.3% / 24.72 h**、d=3 **86.0% / 25.85 h**，均 <95%；建议 **D（M1 P3 28.1 h）**，**待用户 §7.3 OVER-BAND 明批**；不写 Lean/不落库 |
| `lean436-fixer-w1`（watcher） | **完成（2026-11-27；同一 `agent_dcedc2c8`；快照 251 文件 / SHA）** | **台账 27/27 LANDED、0 pending**；本轮修 **12 个 blocker**（`1af316e0` 4 + `c27de576` 2 + `5383762d` 3 + `aa154f55` CertP；另有此前 12 笔）。链条 `dc5410c5` → `9b973d29` → `50b37b04` → `78f87cda` → `27131f24`(SF-113) → `1af316e0` → `c27de576` → `aa154f55`(CertP) → `5383762d`。**W1DC 冒烟等 round 4**：闭包 **117 模块**（池 81 + 缺 35 + 目标），缺 **35 / 43,497 行**（PackingAuto18 10,899 / PackingAuto21 11,603 两个 GB 级；`W1DC-KIT-CLOSURE.tsv` 36 行）；**CQITNPEA = DEPTH-EXCEEDS**（1e6 失败、≥1.5e6 栈爆）留 acceptance 边界；`known_blocked` 29 条；本轮结束后未起 Lean，等 round 4 |
| `lean436-census-w1`（round 3） | **完成（2026-11-27；同一 `agent_3759e7dc`；1,006 目标）** | 6 件已落库修复 **6/6 RC=0** 复现；**OK 12 / BLOCKED 4 / DBB 986 / DEFERRED 4**；新 blocker：PackingAuto15(977)、ConformingAuto18(548)、MatanDMonoNegKit(234)、CQITNPEA…3817（门 Assembly/Final，maxRecDepth）；231 W1DC 仍全 DBB，但无 W1DC 专属失败点；**CertP 4.36 = 750.92 s / 26.28 GB，需 `-M 28672`（24,576 不足）** |
| `lean436-census-w1`（D/Tsk 全量） | **在飞（2026-11-27；同一 `agent_3759e7dc`；≤1 Lean）** | 6,814 Tsk 模块（叶 6,412 + PFamA 200 + T\* 199 + Base/顶层 3），池内已有 378；**143 叶 / 0 BLOCKED**；实测 **38.8 s/叶、峰值 10.35 GB**（与 580 共机；单车道 ETA ≈65 h）；**每叶自动 `#print axioms`**：`*_check` = `[propext]`、`*_pos` = 标准三，0 `native_decide`/`ofReduceBool`/`sorryAx`；`dsk.tsv` + `dsk_axioms.tsv` + `STATUS-dsk.md` 逐件落盘 |
| `lean436-precompile-w1`（Phase 2） | **已恢复（2026-11-27；同一 `agent_7e945d65`；≤1 Lean）** | 从 **93/580** 断点续跑（`full580.tsv` 93 行、bundle v3 原样）；全部 ax=1 hash=1；剩 487 件 |

### 最近完成（仅作导航；完整结果见 §8 最近日志）

| 车道 | 回执 | 唯一目标与止损 |
|---|---|---|
| `nli-signcert-smoke-w1`（SignCert + V4 y6 smoke） | **完成：PARTIAL（2026-11-28；`agent_0e52d3ee`；资产落库 `7f470376`）** | `SignCert` 接口 151 行（`IntervalCert`/`SignCert` + `glue` 严格重叠粘合）+ toy 全部标准三；`Gamma4SignSmoke` 306 行：样本 `(5/2,9/4,5/2,11/4,2)` 的 C.2 恒等式 `volY2_eval`、内核证书 `volY6_check` = `[propext, Quot.sound]`、`g4cpV2_6 < 0` 全窗口 `(2,2.4635)`；**分腿组装证死**（三腿只到 −0.22 vs 真值 −0.327）。缺口 A = 6 个 `dihY2` C.2 原子（`div_eq_div_iff` + 非零假设）、B = `ℓmfun` 常数腿、C = 联合求值需 8–32 子盒；12 片批量暂不做 |
| `qitnpea-emitter-v2-w1`（QITNPEA emitter v2） | **完成/工具件落库 `2cee63b7`（2026-11-28；`agent_66996614`；主仓零改动收线）** | D 三探针正向 3/3 PASS、负向 3/3 错误数逐项相同（3/3/2）；emitter v2 重发 case 13031/N13 同一 SAFE-CSE 重建首叶（416 节点）：4 模块串行 RC=0 / 0 error / 444 s / 峰值 9.55 GB；`case13031_n13_pass_v2` = 标准三；soundness 11,648+44+2,905 字面量 **0 mismatch**，`v54` 与 D `litKit` 逐位同，slack **+2.03e-3**；**restart gate PASSED for ONE leaf**，case/bank 0。工具件 + kit 副本 + 数据落 `lean/scripts/qitnpeaemit/`（13 文件，重发逐字节复验：整叶 `7f00ef05…`、4 片 `40907f51…`/`23ebaaa6…`/`d23c0cb2…`/`a0817410…`、soundness.json 全同） |
| `lp-pin-1c-w1`（LP 单叶 pin pilot） | **完成：PASS（2026-11-28；`agent_bf1effcc`；资产落库 `b28f85ac`）** | `PilotPin.lean` 49 行：`LpTerminalPin "204880136538_t0000"` + `pilotPinned`/`pilotCertified`；4.32 全链 6/6 RC=0（124.19 s；PilotPin 4.88 s / 5.64 GB / 19,720 B olean），三条全标准三；负向 N1–N5（类型错误/decide 证伪/跨图不可换/边界 N5：pin 只钉 id↔(graphId,ti)）；infeasible 真实形状 RC=0 标准三（缺 `case` 字面量）。**ERRATA E1–E5** 已入章程（片装配升级、`LPSchemaFarkas:179` 既有 pin、`⟨pin⟩` vs `toCertified`、NEEDS ② 边界、shadow 链开池）；模板落 `lean/scripts/lppin/` |
| `nli-corner-table-w1`（CornerTable + QITNPEA 首实例） | **完成/落库 `a159ee20`（2026-11-28；同一 `agent_c4f8e7aa`；5 新文件 +1404/−0）** | 通用 `Kepler.Nli.CornerTable`（163 行：`RowCert`/`checkRows`/`checkTable`/`cornerLB_two`，零 QITNPEA 依赖）；QITNPEA T1–T4 拆 4 模块、8 条 statement 与快照逐字同；4.32 5/5 RC=0 / 0 error；`checkRows_decide` = `[propext]`，`cornerLB_two`/`rowComp_sound`/`dihYAt_sound`/`sqrtD_sound`/`checkRows_sound` = 标准三；新增 `cornerLB_two_closed` 三条 bracket 由落库 `Gamma4Val` 消去、**无外部输入、标准三**；无 importer ⇒ Text/Final 锥不变 |
| `textcap-split-w1`（Text-only） | **完成/落库 `9cd83ba4`（2026-11-27；根面 589 复验；三道闸 PASS）** | `Kepler.TextCapstone`（6,195 行 / 741 imports）承接 Text 章；`Assembly` 7,409→1,972；窄闭包 **868 模块**、无 CertShards/Top/Tsk/TaylorSecond；`textCapstone` 标准三、`assembly` 588（0 sorryAx）、`e2e` 589；TextCapstone 11.06 s / 6.38 GB |
| `capstone-probe-w1`（Probe A） | **完成：PASS（2026-11-27；`bba8fa76`/`8f8c06ab`；证据快照 capstone-probe-w1）** | 条件 capstone `kepler_of_computational_half` / `assembly` = **588 = 585 native + 标准三、无 `sorryAx`**；`textCapstone` = 标准三。`ComputationalHalf` 保持 2 字段、48 义务不变。主仓 4.32 `.lake` 补 `Pent` + `HullT5..T15`；fresh Assembly 49.19 s / 9.50 GB，装回 `.lake`（旧件备份 `/tmp`） |
| `native-decide-research-w1` | **完成：维持 585；不做（2026-11-27；主仓零改动；快照 63 文件 / SHA）** | 85–91 h 只省 **1.4–2.5 h（2–3%）**，最好 6.4 h（7%）；Tsk native **12× 慢**（IR 解释器）、W1DC 无差、重件负收益；全族 ~715 h（8× 更差）、**+~44k 公理**；Top+GoodList +305 公理省 2.5 h 但信任回退。结论：**维持 585**；UNRESOLVED：W1DC 整箱未硬测、Shard1/Hull native-all 为 kill 上限 |
| `tsk-opt-m2b-w1`（S1/S2 WORKORDER） | **完成：S2 核内义务判死（2026-11-27；零 Lean；主仓零改动）** | cell 粒度 4,575 叶 **84.1% `lb ≤ 0`**（中位 −1.77e-2）+ **64/199 shard d2 fail**（2,037 叶无表）；叶粒度 **+36.7 h → 52 h（8.2×）**；S2 只能核外/条件 ⇒ 与 589 无条件验收冲突；S1 可闭（200–280 行）；T0/T1 暂缓；等用户裁 A/B/C/D |
| `lean436-census-w1`（round 2） | **完成（2026-11-27；1,024 目标）** | 13/13 修复重编 RC=0 + 6 直接下游 OK = **19 OK**；新增 **4 blockers**：PackingAuto13(979)、ConformingAuto8(553)、ConformingAuto14(552)、Wt1MatanDDAnti(250，门住 231 W1DC)；CertP 仍 BLOCKED；round 3 待这批修完 |
| `lean436-census-w1` | **完成（2026-11-27；9,137 行全 final；主仓零改动；快照 1.9 GB / 13,735 哈希 / 0 symlink）** | OK 1,008 / REUSED 100 / **BLOCKED 14** / BUDGET_CAP 3 / DBB 1,011 / SAMPLED-OUT 7,001；lean wall **12.73 h**；30 OK 公理样本全标准、0 sorryAx；5 叶 4.32↔4.36 形状 5/5 same；CertShards 12/12 逐名对 trust-base；Top\* 9 件无 native 公理。14 blocker 中 **13 件已修落库（`50b37b04`/`78f87cda`/SF-113 `27131f24`）**，剩 1：`CQITNPEA…CertP`（maxRecDepth 待用户裁决）；1,011 DBB 待修后复跑 |
| `qitnpea-hol2-lean-leaf-w1` | **完成：PARTIAL + STRUCTURAL-STOP（2026-11-27；编排者 SHA 126/126 + olean/公理复核；无 patch；Lean 单叶 0/1，SORRIED −0）** | Taylor6 olean 552,192 B；六维 kit olean 3,994,736 B、尾部 30 条全标准三；叶 olean 不存在、pass 含 sorryAx。hev/heb/slack6 roundOut-defeq、hw6 与原 f1 桥未闭；kit 可复用但 case/bank 0，不续调 |
| `tsk-opt-m2b-w1`（STRADDLE） | **完成：直算代表全族不成立；OVER-BAND 2.39×（2026-11-27；零 Lean；主仓零改动）** | 全族 **6,612 叶 / 199 shard**、31.0 s：**straddle 1,400 = 21.17%**（15% 样本偏乐观 +6.2 pt）；`GUARD-NONE` 0；仅 2 条 guard 路径（1,249 + 151 叶）；145/199 shard 干净、30 shard 100% 脏。摊销 **8.245 s/叶 = 15.14 h = 2.39× HOL**；M2 10.20 s/18.73 h/2.95×；FG 摊销收益 1.24×；p 不可压、≤1.2× 需直算 ≤1.09 s/叶。交付 `STRADDLE.md` + `straddle_all.csv`（6,612 行）+ 脚本 + SHA |
| `tsk-opt-m2b-w1` v2.1 | **完成：STOP（2026-11-27；>5 s 带；`PointTMFG.lean` 780 行；主仓零改动）** | 两个真 bug 修复（reciprocal 负分母符号；`ofInterval` 精确点未给 `r=0`）⇒ `p5_diff` **0 分叉**、`fy/lin/curv/lb` 与 M2 逐位同；**两叶闭合**：kBox0 **6.30 s**（复测 6.65）/ T149 **6.00 s**（复测 6.25），user 4.35/4.22，RSS 5.79 GiB，标准三；M2 8.78→6.30 wall（**1.39×**）/ user 1.56×；原语 184,838（2.08×），单价 76.4→23.5 µs；S1/S2/量产/585 未做；四选一等用户确认 |
| `lean436-precompile-w1` | **完成：GO（2026-11-27；4.36 precompile pilot；主仓零改动、0 symlink）** | `Hex.K008` 606.00→**46.74 s（12.97×）**、`HexR.K001` 2,216.29→**170.97 s（12.96×）**（同岛配对 13.75×/13.86×）；bundle 1,041 模块 **53.7 min / 峰值 19.40 GB**；两件 axioms = 标准三 + 各自 1 条同名 native ax、陈述哈希 MATCH `trust-base.tsv`、**olean base/dyn/census 逐字节同**；全量 575 投影 **19.1–23.3 h**（含一次性构建）。UNRESOLVED：Pent/Quad 未跑（需补 `CertData.PentTop`/`QuadTop` 两模块）、`QuadR.K000` 尾部 35.2 h（<58 h 最低线）、生产接入未做；**全量 575 已批，Phase 2 在飞** |
| `wt0-hol2-arith-leaf-w1` | **完成：PARTIAL + STRUCTURAL-STOP + OVER-BAND（2026-11-27；编排者 SHA 26/26 + kit hash 复核；无 patch；Lean 0/1，SORRIED −0）** | 替代算术探针可用、kit 逐字节不变；但 52,838,847 B/45,712 行叶 = D3 ~168×，10 轮全 RC=1，compile9 公理含 sorryAx。旧 matan 镜像与 kit 括号不符，kit-true slack 6.304814e-3 仍正但不能替代证明；不可落库 |
| `tsk-opt-m2b-w1` | **完成：UNRESOLVED / WALL-NOT-MEASURED（2026-11-27；Fixed-Grid v2；`PointTMFG.lean` 787 行；主仓零改动）** | RC=0 / 0 error、`checkPosPt_sound` 标准三、零 axiom/sorry/native_decide/extern；Fixed-Grid 原语 **184,838**（2.08×；`ediv`+`abs` 各 43,960 来自半径路径）。**单叶 wall 未取得**：探针 `decide` 不闭合、`dualOnly` 早退 `none`（`sorryAx`；镜像 fy 2.73 vs M2 2.45e-2、curv 一致 ⇒ 值链节点分叉，`ofInterval`/`fgCeilD` 未排除）。按实测单价投影 **≈4.5–5 s/叶 `[EST]`**（>3.4 s；`× = 1 mul + 1 shift` 只在不要半径时成立）。负结果：`atan1K` 点检测须下沉格点层；`chopCeilTo` 非取格点。**四选一等用户确认** |
| `tsk-opt-m2-w1` | **完成：WALL-FAIL / CONDITIONAL（2026-11-27，Design P 一盒原型；`PointTM.lean` 558 行；主仓零改动）** | 其余硬指标全 PASS：`checkPosPt_sound` 标准三、叶 `pt_check`=[propext,Quot.sound]、RSS 6.194 GiB、K 150.6–301.8（≤550）、34/34 非 straddle lb>0、12/12（11 直接 + 1 straddle 回落 TM）。**wall 8.61–8.82 s > 3.4 s**；根因 = Fixed-Grid 未实现（75.6 µs/op vs 31；op 数仅 1.047×），预计 Fixed-Grid ~2.75 s。S1/S2 仍是命名 Prop 假设（570–720 + 400–700 行未证）；straddle 15% 分裂无效、回落 TM 15.49 s ⇒ 摊销 9.6 s/叶；4.36 未测 |
| `qitnpea-safe-cse-leaf-w1` | **完成：PASS（2026-11-27；编排者 SHA 24/24 + 探针/首叶/根盒路径独立复核；零 Lean，SORRIED −0）** | SAFE-CSE 消除 delta 污染；case 13031 第 13 DFS 节点/depth 12/f1 首 pass，upper=-61279551481/8000000000000<0，13/13 开关节点逐位一致；根盒 12 分裂精确重建叶盒；仅 RECONSTRUCTED-LEAF，真实 azure 项形/同序首叶仍 UNRESOLVED |
| `wt0-hol2-cse-leaf-w1` | **完成：PARTIAL + STRUCTURAL-STOP（2026-11-27；编排者 SHA 50/50 + 二阶复放重跑；无 patch；Lean 单叶 0/1，SORRIED −0）** | pp=3 负上界、pp=6 逐位一致，CSE 274/518 数值相同；439 行 kit 编译产物 869,400 B、十条标准三。CSE/nocse 叶均未过，leaf_compile8 RC=1/maxErrors=100；首通道 = ℚ 算术侧条件表示，kit 可复用，后续等用户裁决 |
| `tsk-opt-b-w1` | **完成：GO（2026-11-27，零 Lean；Design P 点 Taylor + 单元 Hessian 曲率表；快照 58 文件 + SHA；主仓零改动）** | 84.7k 原语/叶 → **2.62 s/叶（5.7×）**；地板解剖 467,867 原语/叶、31 µs/原语自洽；两级/惰性/粗界/均值形式全死（1.65× 或 0/12）；现 `err` 过证 300×，换曲率后 lb 4.6e-3→1.6–2.8e-2（12/12）；D5 投影 11.6 h（1.84×）/ 叶树合并 10.3 h（1.63×），**WITHIN-BAND**；K=40–70 vs 容差 550 未严格实现；15% guard-straddle 叶需梯子；A 的 `ite_both=0` 为计数器假象（ERRATA） |
| `qitnpea-hol2-cse-leaf-w1` | **完成：PARTIAL + STRUCTURAL-STOP（2026-11-27；编排者 SHA 21/21 + 两个 OCaml 探针复跑；无 patch；Lean 0，SORRIED −0）** | 原源码语义与 Python 复放核心完成；原版 CSE 通用探针确实会把无共享左脊改指 ref，delta 复放 25 refs 同形并污染 value；真实 azure 项形是否触发仍 UNRESOLVED。首个 pass 未重建，0 行 Lean；pa_j/camlp5 8 移植 RC=2，后续等用户裁决 |
| `tsk-opt-a-w1` | **完成（2026-11-27，零 Lean；快照 REPORT 436 行 + 22 脚本 + CSV；主仓零改动）** | 位精确引擎逐位复现 kBox0 P3；成本模型订正 ΣN_visited=93·N；Q1 全族 N_min=16（6,609）/32（3），N 杠杆 51.1→27.8 CPU·h（4.41×/5.40× HOL），N=32 安全 28.1/34.4 h；Q2 精度 D5 0%；Q3 叶树 −11.8%，落地树已最优；Q4 HOL 2-piece 无捷径（y1=2.8195635，x=7.94994，ERRATA）；Q5 三杠杆 3.89×/4.77×，≤2× 需地板 ≤3.16 s ⇒ 只有 Track B |
| `wt0-hol-replay-w1` | **完成：PARTIAL + STRUCTURAL-STOP（2026-11-26；编排者 SHA 40/40；无 patch；Lean 0/80 + 0/79，SORRIED −0）** | 原 80/79 Python 候选树有效；一阶 dcT2 两叶各约 1.074 MB，D2 与 HOL 二阶 DIFFERS；leafA RC=134/16.93 GB，Bisect1–8 触发止损。最终生成源/生成器仍含禁用的 maxRecDepth 4M，只是失败证据，非合规候选；后续等用户裁决 |
| `qitnpea-hol-replay-w1` | **完成：PARTIAL + OVER-BAND（2026-11-26；编排者 SHA 35/35；无 patch；Lean 内核覆盖 0，SORRIED −0）** | HOL case 13031 = 309/308；bb_arb 19,234 叶 = D1 62.2×，仅外部；D3 实际 637,554 B = 25.04×；D2 一阶 hull-TM vs HOL 二阶+CSE = DIFFERS；stage-B/decide/case 公理均未运行。等用户选择严格原版叶模型或明批超带宽路线 |
| `tsk-certunit-m1-w1` | **完成：硬指标 (b) FAIL ⇒ `BUDGET_EXHAUSTED`（2026-11-26 22:26；route a 量产 NO-GO，非数学 NO-GO；ZCode `agent_86d1a721`）** | P0 28.13 s / P1(R=64) 28.17 s ⇒ R≈0；P2(N 半化) 20.73 s；P3(N=16) **15.49 s 地板**（每节点 6 维 `dfB` 包络算术，19,666 节点）；M1b 自证 checker 17.80/19.79 s、7.64 GiB、证书 0 Int、`probe_check`=[propext,Quot.sound]、`probe_pos`=标准三、与 Python 回放 322/322 bit 逐位同；6,612×15.3 s ≈ 28.1 h vs HOL 6.313 h = **4.5×**，仍 >2×。主仓零改动；快照含 SHA |
| `lean436-fixer-w1` | **完成（2026-11-26 22:14；4/4 MECHANICAL 均已落库 `dc5410c5`/`9b973d29`；零 SF/零 DEF-FIX/零 UNRESOLVED；快照 112 文件 + SHA）** | 4 个 blocker 全部 proof-body/linter 级：Basic:87、DCKit:216、Taylor3:131、CertTM:1648；双版本 RC=0、公理同基线（CertTM 4.36 仅 23 个 `ex*` 上 `Quot.sound` 更小，0 新公理/0 sorryAx）；下游 4.36 实测 Arithmetic 2.09/Coordinate 1.63/Glue 1.67/Bounds 1.82/InvSqrt 1.87 s、`C1965189142aHullBase` 23.3 s/5.78 GB；13 次轮询无新 BLOCKED（census 22:14 OK 412/REUSED 100/BLOCKED 0） |
| `planarity-split-w1` | **完成/落库 `3119ded7`（2026-11-26；Planarity 拆 6 private 声明；4.36 @5M RC=0）** | 原声明签名/陈述 7 行逐字节不变；4.36 @5M 43.69 s/3.32 GB（拆分前 6,582,885 hb > 5M）；4.32 34.23 s/3.29 GB；105 公开定理公理三路逐条同（标准三，无 sorryAx）；岛内根面 589 逐名同 baseline |
| `assembly-pattern-w1` | **完成/落库 `cd841d84`（2026-11-26；Assembly 三处；4.36 fragment RC=0）** | 先测后修：fragment 4.32 RC=0 / 4.36 RC=1（6 err）→ 修后 4.36 RC=0；4.32 全模块 98.97 s/9.34 GB；公理 baseline vs candidate `diff` 空（`assembly` = 标准三 + 585 native）；4.36 全模块缺 `NliBanks16` 等 38/43 import，证据止于 fragment；inventory 23 文件/80 处 |
| `packing-chain-w1` | **完成/落库 `ffd65d0a`（2026-11-26；18/19 + Auto8 VSub；三文件 +5/−5）** | Auto8 根因 = 4.36 Mathlib `scoped [Pointwise]`，改 `Set.image2`；4.32 编排者亲跑 6/7/8 RC=0（22.10/20.50/4.59 s）；4.36 24.52/33.05/4.16 s；公理 12 声明 `diff` 空；Auto14 @4.36 BLOCKED（首个缺失 `PackingAuto12`），11 处未测 |
| `lean436-blockers-w1` + `lean436-landing-w1` | **候选交付完成；15 笔逐笔落库 `577c3754`…`ab382e5c`（2026-11-26；双版本/公理/根面逐笔验收）；`16` 后补落库 `0caffebc`（SF-112）；`11` 补落库 `3119ded7`** | `01–10`、`12–17` 已提交；Assembly/Final 岛编译 RC=0，根面 589 同集；`11` Planarity 已闭（拆分后 4.36 @5M），`18/19` 已随 `ffd65d0a` 落库，GoodList 漂移已定位（见 §8 续1592）；主工具链仍 4.32.2，清单见快照 `LANDED.tsv` |
| `wt0-r1-core-w1` | **完成：UNRESOLVED（2026-11-26；y4 目标 0 条；辅助 2/2 标准三；主仓未落库）** | `wt0_delta_bounds` 与 `wt0_small_matanD_bracket` 可复用；三 sol 槽聚合 dSE 紧包络未闭合，不是 wt0/route R 反证；不做 y5/y6/R3，SORRIED −0 |
| `qitnpea-wave1-y6-w1` | **完成：BUDGET_EXHAUSTED（2026-11-26；16 GB memcap；SHA 80/80；主仓未落库）** | 14 个置换元组截零检查与运输 elaboration errors=0，但内核/olean 生成超 16 GB；`curvCheckClamp_decide`、C.2、ConcaveOn/consumer 未闭；D3=150,022 B（当前单片用户明批），SORRIED −0，不量产 |
| `wt0-route-r-first-w1` | **完成/落库 `65d8039a`（2026-11-26；R4+R2 共 35/35 标准三；编排者 SHA 15/15 + 模块构建/最终公理复验 + push）** | R4 5 定理 + R2 30 定理，`wt0_corner_pos` 成立；505 行/22,653 B，olean 4,121,888 B，顺序编译 20.81 s；已落 `NliWt0LogKit`/`NliWt0Corner` 供 R1 复用；未接 Assembly、SORRIED −0；全 route R 仍 UNRESOLVED |
| `lean436-trans-workaround-w1` | **完成/主 patch 落库 `999aadb5`（2026-11-26；双版本与 Final 589 复验 + push）** | 离线中间值 + 小 decide + `taylorIter.eq_2`/rfl 已应用：4.32 模块构建 RC=0/20.51 s，4.36 直编 RC=0/35.57 s；五证书 `[propext]`、五 `_real` 标准三，API/陈述不变；Final 根面 589。后续由 `lean436-blockers-w1` 处理，主工具链仍 4.32.2 |
| `repo-hygiene-review-w1` | **完成（2026-11-26；只读交付，编排者 SHA 5/5 + P0 现场 spot-check）** | **不建议大面积重构**；优先 README/PLAN/pq/campaign 文档纠偏与账本瘦身，再 NliBanks18→20 复用 `nb12_nonneg_of_deriv` 两文件 pilot；17 项 arctan 公共化另卡另 pilot；Assembly 三对私有桥随必要改动顺带；两 tracked `.pyc` 可独立清理；REPORT/CODE_REVIEW/DOCS_REVIEW/RECOMMENDATIONS 在快照，未执行建议 |
| `qitnpea-wave1-prep-w1` | **完成（2026-11-26；wave1-slim-v2 当前 OVER-BAND，slim 条件目标 WITHIN-BAND；编排者 SHA 4/4 + HOL/字节/stdout/SAMPLE 复核 PASS）** | 交付六维卡、首件工单、EVIDENCE、11 项 ERRATA；456=144+96+216 首波合计，D5 37.24 min 首波投影；全表须程序化生表；y6 用 2.4636 外扩，复用二阶/CFWGKMBZ 域证书，局部凹性用 boxInf_le_of_slice_min；不支持直接量产 |
| `wt0-route-r-prep-w1` | **完成（2026-11-26；routeR-v1 整卡 UNRESOLVED，仅放行 R4+R2；编排者 SHA 9/9 + 双 Python 复算 PASS）** | HOL 8 cell/520 pass/512 glue/1,959.218513 s 复核；R4 已有 NB12+Trans 可薄适配，R2 余量约 8.278e−6；交付六维卡、WORK_ORDER、EVIDENCE、ERRATA；不支持全 route R 量产 |
| `a-l3-m2-probe-w1` | **完成（2026-11-26；M1 25.91 s = 2.68× ⇒ NO-GO；M2 未启动；wt1 停在 B）** | A/L3 1 箱 M1→M2：数据表 + 通用 checker；M1 值通道 >10 s 即 NO-GO；M2 全量 `t_full/9.661`（≤14.49 GO / >19.32 NO-GO），终端 `dcSlack` 通用化硬要求；不改主仓/不改 221/kit；≤1 Lean。**用户同日后续指令：wt1 不新增任务，只等本探针结果** |
| `hol-nli-timing-recon-w1`（原版 NLI 全量计时考古；编排者亲跑，零 Lean） | **完成（2026-11-30；快照 SHA 4/4、0 symlink、主仓零改动；数据源 = `reference/flyspeck/azure/results/output/**/stdout` 1,230 份运行日志、15,965 条 `Time` 记录 0 冲突、352 条不等式 split-合并）** | **原版全量 = 4,245.3 CPU·h**（Hales azure 批量验证逐案计时首次全表入档）。**最久单条语句：`prep-8293089898` = 457.2 CPU·h / 333 子案**（最贵单案 19,541 s ≈ 5.4 CPU·h）＝我方 `nliLp_8293089898`（`Nli.lean:5010`，LP-GATED）。**最久语句族：`7550003505`（terminal-11 主估计）≈ 2,208 CPU·h / 35 参数组＝全量 52%**＝我方 T11 族（109 件：24 已真证、85 在账）。其余：QITNPEA 297.1 / TSKAJXY 279.2 / GLFVCVK 141.9 / IXPOTPA 45.4 / ZTGIJCF 76.0 / TEWNSCJ 36.4。Tsk 对位：WKGUESB sym 256.84（单语句第 2 名）、IYOUOBF sym 11.37、RIBCYXU sym 7.49、XLLIPLS 2.96（我方已无条件闭合）、5490182221 仅 0.12（azure 批 433.9 s；`FormalVerifier.tex` 表另有 1,726 s 口径，两源并存）。**sharp 世界零计时**（`fail/sharp_out.txt` 只有 Theorem/Hash 行）⇒ Tsk route A 对象（IYOUOBFsharpv2）原版无完成基准。**ERRATA 3（`hol-search-recon-w1`）**：WKGUESB「256.8 CPU·h 出处 UNRESOLVED」钉死＝本表。**同条目按现行工具投影**：8293089898 → (a) LP replay 族账 794.8 CPU·h（deferred）/(b) C549 叶舰队模板 3–6k 叶 ≈ 15–30 CPU·h [EST] + 装配，墙 2–4 天（G0 recon 先行）；7550003505 → T11：已 24/109 真证（kernel decide 分钟级/件），余 85 = B-farm 模板族发射（35 循环族共享单桥，inventory 路线在案）。排名表 `~/c17_backup/lane_snapshots/hol-nli-timing-recon-w1/logs/per_ineq_ranking.txt` |
| `tsk-iyouobf-sharp-recon-w1`（Tsk 路线 A 侦察） | **完成：GO——改道（2026-11-30 收线；`agent_5d85fa71`；≤6 编译探针；快照 SHA 3/3、0 symlink；主仓零改动）** | 工单原设（Gamma4Feed 重推 hmono/h2d，≤1,200 行 ≥50% 复用）判 NO-GO：解析整体 800–1,400 行且 hL1 左缘余量 +2.4e-6 不可达；纯解析 h2d 三候选全 NO-GO（Bernstein 单盒在等号角点 (√8,2) 值恰 0 结构性判死）。**改判便宜路线**：① `Nli/Banks/Tsk/IyouSharpV2.lean`（旧 lane `iyou-sharpv2-slots-w1` 产，4.32 olean 在位）已把 Route 槽归约 **8 条显式证书槽**（`iys_hmono` :527 / `iys_h2d` :701 与 `Gamma4SharpRoute.lean:76` 逐字同形，`bank_TSKAJXYIYOUOBFsharpv2_of_slots` :728 标准三）；② **7/8 槽已闭并落库 `9d8061de`**（D1–D6 偏导 hull 树 + L1 值树 + identity，现居 `lean/legacy/` 零 importer）。**唯一缺口 = L23 值证书家族**（20:15 版叶 kernel 判假 8/12，BLOCKED forensics 在档：55-triple 暗区 + TWOP 无限分裂汇 + ~25% 肥盒不收敛）。**闭合拆解**：hmono 0 新行（四棵 D 树直喂）；h2d 走 TM 复用 = IysSlots 装配 120–200 行 + legacy 七件移回 0 新行 + `Nli.lean:717` 接线 ~6 行 + L23 叶发射器自动生成（人时 ~200–400 行 Python 预切分修复）。**472→471**（lane 报「491→490」系 T11 落库前旧口径，编排者订正）。**前置**：L23 重发须用户明批（certtm hold）；4.36 闸 env 按 §8 同日 hol-nli-timing-recon 条钉 mathlib 嵌套 batteries（顶层 1-olean 空壳，非真损毁）。快照 `~/c17_backup/lane_snapshots/tsk-iyouobf-sharp-recon-w1/` |
| `tsk-s2-fold-probe-w1`（Tsk 路线 F 1-cell fold 探针） | **完成：NO-GO（2026-11-30 收线；`agent_e55e92bc`；≤1 Lean；4.36；快照 30 文件 SHA 全过、0 symlink；主仓零改动 @`a5369168`）** | GO 闸（rc=0 ∧ ≤16 GiB ∧ ≤180 s @`-M 16384`）不达：同 cell（`T98 d3`）默认限额 **kernel deterministic timeout rc=1**（wall 130.93 s / 峰值 RSS 16.11 GiB / 663.9 G instr）；诊断性 2×heartbeat 转成 `-M` 内存异常（166.36 s / 19.03 GiB）⇒ 抬 heartbeat 只把墙换成内存墙。fold vs one-shot 全 abort 对比：wall 1.157×、RSS 0.936×、instr 1.278×——**fold 不是时间/内存解**；轨迹 11,057 节点与 python 镜像逐位等价（112 端点全等、四检全过），语义无误。单 cell 完成价 UNRESOLVED（仅墙钟下界 ≥34.55 h）；DESIGN 2.23–2.76× 投影在本形态未获支持；不判 R2 数学。**附带 ERRATA**：one-shot 发射件 `cellU = ⟨2^64,0⟩` 按 Dyadic 语义是 2^64 非 2^-64 ⇒ `|h|.hi ≤ M·2^64` 对 M≥1 恒真（walk 测量不受影响，113 s/17.2 GiB 仍有效）；本意 2^-64 界精确有理验证成立（比值 1−6.2e−24）；建议 `s2-unitprice-probe-w1/PROBE.md` 加 ERRATA。**路线 F 按当前形态判停；S2 维持档(ii) fallback 口径** |

---

## 2. 排队（按序补位）

### 2.1 用户指定记录的 D/E/F（D 的 packed 后续在飞）

| 候选 | 状态 | 范围与验收 | 边界 |
|---|---|---|---|
| **D** `lp-dual-representation-audit-w1` | **packed-w2 b2 单叶 bounded GO（独立验收）** | 字段等价无公理、六输出一致；独立两轮 wall/A0=1.063/1.048，olean=395,784 B | 无可落 patch，不车队化、不改 LP/D 层、不外推；LP 池恢复另批 |
| **E** `terminal11-family-compression-w1` | **第一阶段完成，组织性资产；三处勘误** | 独立重跑 parse/assign/cluster 一致；五模板覆盖 80 支、另 5 支独立；置换脚本仅测 74 显式 def；ly 文档公式已勘误 | 超越核未解决，不是证明 GO；不跑 85 支农场/批量发射，第二阶段等用户裁决 |
| **F** `cell3-wt-math-w1` | **已收线，UNRESOLVED** | wt2A 已归约到三维核 `Δ≥0 ⇒ 0<w2aF`，wt1 未动笔；y5 全盒严格增有数值反例 | 归约与消费探针标准三；后续 `cell3-wt2a-core-w1` 已超时暂缓，WIP 已抢救，重启等用户裁决 |

D 的 `lp-packed-single-leaf-w2` 已于 2026-11-19 获批发车；E 已收线，详见 `nli-campaign.md` §1.24；F 保持 UNRESOLVED。

### 2.2 A/B/C 的条件后续

`g4-hessian-lean-w1`、`fhb-seam-curve-w1`、`bernstein-kernel-pilot-w1` 已于 2026-11-18 获批发车，见 §1；下列仍待条件与用户裁决。

| 条件后续 | 前置 | 允许做什么 |
|---|---|---|
| `b0-master-lean-w1` | **搁置：原整盒凹性归约已证伪** | 需要新的分段/代数证书（CAD-lite 或消费端分段假设）；不得重试单调性/逐坐标凹性/张量三路 |
| `g4-fixed-base-w6-w1` | 低优先、用户裁决 | 仅机械固定 all-2 基点 W2–W6；不宣称整盒、不直接计为 B0 六债闭合 |
| `fhb-floor-mono-w1` | **已收线，UNRESOLVED** | 一阶导全盒为正有数值反例；只交付凹性 + 端点 ⇒ m3/m4/m5 的已验归约，H1/H2 未证；不自动续发高维证书车道 |
| `fhb-g3pos-w1/w2` | **w2 Phase 1 完成，整体暂缓** | 曲线核心与右端点均独立验收标准三；尾部单调性只有数值评估。后续从已证端点 fresh 做一阶导数 + 小盒界 pilot，等用户裁决 |
| FHBv2a | FHBa 真闭合 + 用户裁决 | 余量更紧；在 FHBa 曲线证书落地前不启动超越部分 |
| 完整 BernsteinKit | **搁置：单叶定标 UNRESOLVED** | 未获得合格 81 系数叶，禁止量产 1,215 系数或全库后端 |
| `bernstein-kernel-representation-w1` | 低优先、fresh session + 用户裁决 | 仅重做 81 叶的显式指数向量/内核友好 Decidable 表示；不得沿用当前 Quot/Finsupp 路径，两小时无合格叶即再次暂缓并复审，不写永久放弃 |

### 2.3 既有非农场候选（保留，不与 D/E/F 重复）

| 项 | 状态 | 备注 |
|---|---|---|
| `nliTskIYOUOBFsharpv2` | 排队 | 已判纯 MATH/hybrid；独立于 A–E，可复用新的导数资产 |
| ZTG γ4 解耦 4 | 排队 | dihY 半边已落；优先消费 A/B 的联合/凹性结果，不重开泰勒量产 |
| `ox3q1h` S2a margin″ | **等用户裁决** | SF 111 已解锁；小规模数学装配与 S2b 量产分开评估 |
| TerminalV11 的 3 MATH + 1 补粘 | 排队 | 可先做，但**不会单独减少顶层 SORRIED**；完整闭合仍需 E 的压缩结果和剩余计算路线 |
| M2 manifest replay / Docker | 排队 | 重算窗口另批；不阻塞当前零 Lean 数学侦察 |

### 2.4 只读数学调研候选（首项及联合包络后续已发车，其余等用户裁决）

推荐先做**单债、零 Lean 的证伪探针**，不把五条同时开成新路线。覆盖条数和加速比均不预支。

| 候选 | 数学内容与最小闸 | 当前边界 |
|---|---|---|
| `nli-algebraize-fat1-scout-w1` | **已收线，条件 GO（数值）**；`QITNPEA1_1_2` 两半 ρ≈0.125/0.139，8 区域 | 后续 `fat1-g3-exact-w1` 已收线：通用交错 Taylor 引理与 G3 S39 独立验收标准三，patch 未落库；bank/G 正性仍未闭合，详见 `nli-campaign.md` §1.25 |
| `fat1-g-positivity-w1` | **超时暂缓（可重启），WIP 已抢救**；最新 2,975 行原样 RC=1，注释修复探针仍有 82 个 error，无公理面 | 不自动 resume、不接旧 patch；用户另批后 fresh 从快照，先修发射器、逐段验证并简洁化，不直接重生成整件 |
| `joint-envelope-extension-scout-w1` | **已收线，两处勘误**；#147 仅否定独立值域服务算法；QITNPEA1 并盒候选经复跑，但 1_1 分母纠错后不覆盖 | 修正后仅数值覆盖在案 1_0/1_2/2_0，零 Lean、零减债；详见 `nli-campaign.md` §1.23 |
| `qitnpea1-shared-floor-w1` | **已收线 UNRESOLVED（§8 续1411）**：fat1 w=2服务余量1/20000，共享面仍有正面数值/局部区间证据；新kink勘误已入档 | 无精确全盒证书与完整覆盖，朴素/闭式Taylor均pending；只否定当前表示闭合并候选，不否定原命题。后续须更紧sound包络+pending=0+独立逐叶重放，详见`nli-campaign`§1.27 |
| `disjunction-lp-scout-w1` | **已收线，常数权重 NO-GO**；三点 Farkas 证人独立复核最小分量 +0.001271705 | 不否定析取命题；h0cut 单分片亦失败，更细分片/变权重不优先 |
| 1-D 残差短证书 | ox3q1h 的 y4 内点残差尝低次 Bernstein/弦线；优先复用树内模式 | 依赖代数化先行；不自动重启完整 BernsteinKit |
| Hessian 分类服务 | 用精确符号分类决定哪些盒允许凹性/凸性 glue，正反例先挡住错误车道 | 是负过滤器和共享服务，不承诺直接减债；W1/W5 仍未落库 |

### 2.1d Text 闭包矩阵（历史编号保留，已结案）

**Text 0，旧 18 条估算、闭包矩阵与 J 战役队列表不再执行。**
历史正文见 [`archive/priority-queue-2026-11-18-pre-nli-math.md`](archive/priority-queue-2026-11-18-pre-nli-math.md) §2.1d；
独立报告见 [`archive/scouts/text-closure-matrix-2026-11-12.md`](archive/scouts/text-closure-matrix-2026-11-12.md)。

---

## 3. 等用户裁决 / 保持 hold

| 项 | 当前处理 |
|---|---|
| `ox3q1h` S2a margin″ 装配车道 | 未批；与 S2b 分开裁决 |
| `ox3q1h` S2b 其余批（约 67 万行估计） | 未批；建议等 A–C 结果，不在本轮擅自量产 |
| 农场解冻 5 项（nli 农场 / Rule P 规模化 / certtm 特性 / LP 证书层 / 磁盘算力） | 未批；全部保持 EST 与 hold |
| certtm TM3 量产、Mono*、D 其它项、585 信任基座 | 保持 hold；零新增 axiom/sorry/native_decide |
| **ZTG joint-6 D3 口径** | **用户 2026-11-28 裁决：机制层口径可接受**（机制 0.38× PARITY；物化层字面 5,573× 单列，不再阻断）；ZTG joint-6 GREEN 可发 Lean（等槽） |
| **LP id-binding DEF-FIX** | **用户 2026-11-28 明批方向 A**（pin-target 升级；最终 `lpArchiveCertificates`/`lpArchiveCertificatesDebt` 陈述逐字节不变）；章程 `docs/def-fix-charters/lp-id-binding/charter.md`；**阶段 2 单叶 pilot PASS（`b28f85ac`；§8.1 实测）**；下一步 = 189 infeasible（先补 `case : LpTerminalCase` 字面量）→ 42,889 bound generator（发件须含 pinned 片装配 + 冻结桥，ERRATA E1） |
| **TskXLLIPLS Design P 一盒原型** | **完成：WALL-FAIL / CONDITIONAL（2026-11-27）**：`PointTM.lean` 558 行；其余硬指标全 PASS（标准三、RSS 6.194 GiB、K 150.6–301.8、34/34 lb>0、12/12 含 straddle 回落）；wall 8.61–8.82 s > 3.4 s，根因 Fixed-Grid 未实现（75.6 vs 31 µs/op，op 数 1.047×）；S1/S2 仍为 Prop 假设 |
| **TskXLLIPLS M2b Fixed-Grid 一盒 v2** | **C-FAIL；用户 2026-11-27 明批「走 D」**。C：sound K=8 **44.4% < 50%**（containment 99.7% 跨 slab）；树盒 d=3 86.0% / 25.85 h。D = 现行 landed `checkPosTMHullP`，零新代码、无条件 589。**成本订正：28.1 h 是 checker-only 地板（15.3 s/叶）；整模块验收按 census 实测 29 s/叶 = 51.6 h 串行，2 车道 ≈25.8 h 墙钟**。FG 15.14 h 仍不可用（S2 核外 ⇒ 根面条件化） |
| **CertShards 全量 4.36 重放（237–465 h）** | **全量 575 已批（2026-11-27「575 按你建议批」）**：先补 Pent/Quad 两模块 + `QuadR.K000` dyn 对照，再全量 575；pilot 已 GO（Hex 非 R 12.97× / HexR 12.96×；投影 19.1–23.3 h；axioms/陈述哈希/olean 三同）。2A 正在闭环；B（按族抽样 + 585 逐名审计）保留 fallback |
| **CertP 4.36 acceptance 内存例外** | **用户 2026-11-27 明批「先批了吧」**：**仅 CertP 单件**，独占窗口 / 单槽，`-M 28672`，pressure <2，记录峰值 RSS；**不推广到其他件**。依据：census 4.36 实测 **750.92 s / 26.28 GB（24.47 GiB）**，`-M 24576` 不足；单件超 AGENTS §4 的 24 GB 总 RSS 护栏 |
| **LP 是否带入收工** | **scout 判 `NO-GO-NOW`（2026-11-27），但磁盘理由已 ERRATA**：42,889 bound 叶 **0 条闭合**；**27.3 MB 是旧 A0/PilotCM 模板**；尺寸优化 `lp-packed-single-leaf-w2`（2026-11-19）b2 单叶 **395,784 B vs A0 19,404,032 B = 2.04% / 49.0×**（wall 1.055× 编排者同窗 / 1.213× 车道；字段/公理逐字节同、0 新公理）⇒ 42,889 × 0.396 MB ≈ **17 GB，不是 987 GB/1 TB**；`#print axioms` 闭包 17 GB 可行。修正后成本：**750–1,250 CPU·h / 2 车道 16–26 天 / 覆盖桥 2,500–5,000 行不变 / b2 车队化 2–4 周 ⇒ 3–4 个月**。**仍推荐不带 LP 进“有限资源收工”，理由是时间/桥，不是磁盘**；若带，b2 是可行路径，或走 LP 信任类版（改契约）。部分关减 sorry 恒为 0 |
| **主仓 LP 构建池恢复** | **等用户裁决**：`lp-packed-single-leaf-w2` farm 穿透事故见文件头警示；源码无损但 LP 产物不可用，根验收暂不可复跑。**scout 实测**：`Kepler/LP` 仅 6 olean、`Text/LP` 空、`T*.olean` 0；无副本，copy-only 不存在，只能重编（4–6 h / 5.2 GB）；`find .lake -type l` = 7 全无害 |
| push | 未批；`origin/main..HEAD = 68`（实测 HEAD `4f9e12cd`，2026-11-18） |

### 3.1 shard 压缩三候选（2026-11-21 用户：先记录，以后再说）

> 状态：**暂缓，不开发**。细节与“不要再试”清单见
> [`shard-math-roadmap.md`](shard-math-roadmap.md)；数字出处见 §8 续1367 与
> `~/c17_backup/lane_snapshots/shard-math-research-w1/`。以下只为以后重启时
> 保留入口，不代表已批。

| 候选 | 内容与已知证据 | 重启前置 / 裁决点 |
|---|---|---|
| **W1** notame7 进 native `next_tame` | `next_tame` 与 AFP 同形、不含 notame7；剪枝因子 Tri 1.68× / Pent 1.96×（终图集逐根相等）；soundness 零件全在库，缺 frontier-`inv` | 第一问 = **pruned-loop ⇒ unpruned-loop bridge 是否成立**（成立则 585 陈述不变、免 SF）；不成立再走改 `next_tame` + SF + 用户改裁 |
| **W2** 成本均衡合并 585 → K+5 | 合并墙钟 −36%、RSS 1.6 GB 不变、总时间不升；K=3 时 **8 条公理**（与 Isabelle 8 条 `by eval` 同量级） | 与 AGENTS §1「恰好 585」冲突 ⇒ **必须用户改裁**；失去分片级续跑 |
| **W3** Interval cases-swap P3-GO 批 | **2026-11-23 用户已批 W3；首案 `C2125338128M` 已落库 `ce1b9c87`**：132-shard/46,099 叶/95,022 行 → 729 系数 x-空间 Bernstein 单证书 + 16,275 行，**−78,747 行 / −82.9%**；五族精确 Bernstein min 已验证；不改信任面 | **剩余四族未 swap**：`C4680581274deltacayleytr0` / `C6184614449` / `C2073661826` / `CJNTEFVP_1` 仍是旧 shard 目录；CertD/CertP 单文件 11–22 GB 单槽；原“未批缓行”状态已过期（2026-11-29 勘正） |

**不要重试**（机器证据已关闭）：CertShards 跨根记忆化/根覆盖、根内去重、343 死根、
Interval 叶级去重/对称、靠重分片省总时间。详见 roadmap §5。

---

## 4. 当前 nli 数学路线与禁重复项

**当前路线**：

```text
同盒归约 / 消分支 / 联合包络
  → 单调性与二阶代数凹性，消成有限边界候选
  → 只对剩余多项式符号义务使用 Bernstein
  → 少量有理数据 + 内核 decide
```

不把“数据化”误当成数学减叶，也不把 Bernstein 系数凸包称为“零 wrap”。
新版通用引擎、S2b 量产和农场都必须先过代表样本与真实 Lean 单叶定标。

**不要重复以下已判负或已澄清的路线**：

- rad2 望远镜路线已用尽；ZTG 剩余 10 条不能靠 rad2 支关闭。
- CertTM2 / Gate-0 已实测 NO-GO；它只否定该类包络，不否定精确代数凹性。
- ox3q1h 不能拆成独立的 `γ4≥G` 与 `dihY≥D`；必须联合处理。
- IXPOTPA 不得再使用「γ23 在 F3∩F4 对 y2 单调增 / 共享最差角」归约（A/B 精确反例，续1351）；eta 单调下集仍成立，原定理未被反证。旧 `battery_threshold.py` 在宽度/深度上限强制归 F3，不算零 pending 证书。
- Bernstein 仍有值域外包；`sqrt/atan` 需要有理逼近和误差账，不能直接当多项式。
- LP bound 叶已经是 weak-dual certificate；不得把“新增 dual checker”当成新收益。

详细证据与逐条债表：[`nli-campaign.md`](nli-campaign.md) 与
`~/c17_backup/lane_snapshots/farm-ops-w1/FARM_PLAN.md` / `DEBTS.tsv`。

---

## 5–7. 文档、归档与维护规则

- **HOL NLI 整体复核与提升（活文档）**：[`nli-hol-upgrade.md`](nli-hol-upgrade.md)
  （2026-11-29 起；路线/阶段/风险/决策日志；数字仍以本文件为准）。
- 现役数字只在本文件头维护；其它文档引用，不另抄一份。
- 当前战略讨论稿：[`../strategy/nil-math-20261118-glm53.md`](../strategy/nil-math-20261118-glm53.md)。
  其中 Bernstein/LP 的强度判断按 §4 的澄清使用，不视为实测结论。
- **2026-11-23 NLI 战略复盘与车道规划**：[`../strategy/nli-strategy-20261123.md`](../strategy/nli-strategy-20261123.md)
  （49 件分档 1/15/27/1/2/3；主线 wt1→ZTG trio；5 个方向；混世界 A/C 待裁）。
- 2026-11-18 重组前全文：[`archive/priority-queue-2026-11-18-pre-nli-math.md`](archive/priority-queue-2026-11-18-pre-nli-math.md)。
- 更早队列/战术/J 战役表：[`archive/priority-queue-legacy-2026-10.md`](archive/priority-queue-legacy-2026-10.md)。
- 2026-11-26 瘦身迁出的 328 个旧日期条目见
  [`history/changelog-archive-3.md`](history/changelog-archive-3.md)；续990–1242 全文另见
  2026-11-18 重组前快照；续306–989 见
  [`history/changelog-archive-2.md`](history/changelog-archive-2.md)，续1–344 见
  [`history/changelog-archive.md`](history/changelog-archive.md)。
- 历史只搬不删；旧数字需要纠正时加 ERRATA，不覆写历史原文。
- §8 只保留最近窗口；超出后机械迁入历史/快照，保持当前队列可读。

---

## 8. 变更日志（新 → 旧）

- **2026-11-30（`hol-nli-timing-recon-w1`：原版 NLI 全量分条计时考古；用户问「原版哪个证明最久、同条目按现行工具要多久」；编排者亲跑零 Lean）**：解析 `azure/results/output/**/stdout`（1,230 日志 / 15,965 `Time` 条 / 0 冲突 / 352 语句 split-合并）⇒ **原版全量 4,245.3 CPU·h**；#1 语句 `8293089898` 457.2 CPU·h（＝`nliLp_8293089898` Nli.lean:5010 LP-GATED）；#1 族 `7550003505` 2,208 CPU·h（＝T11，占 52%）；Tsk 对位 WKGUESB sym 256.84 / IYOUOBF sym 11.37 / RIBCYXU sym 7.49 / XLLIPLS 2.96（已闭）/ 5490182221 0.12（azure 批；tex 表 1,726 s 两源并存）；sharp 世界零计时（fail 批只有 Hash 行）。**ERRATA 3**：`hol-search-recon-w1` WKGUESB「256.8 出处 UNRESOLVED」钉死。投影：8293089898 双路（LP 794.8 族账 deferred / C549 式舰队 15–30 CPU·h [EST] + 装配，墙 2–4 天，G0 recon 先行）；7550003505 = T11 24/109 已证 + 余 85 走 B-farm 模板发射。**附带裁定**：顶层 `lean/.lake/packages/batteries` 为 1-olean 空壳（tsk-iyouobf-sharp-recon-w1 报的「4.36 全仓环境阻塞」即此）——canonical = `mathlib/.lake/packages/batteries`（187 oleans 完好），4.36 闸 env 钉嵌套路径即可，非真损毁、无需重建。快照 `~/c17_backup/lane_snapshots/hol-nli-timing-recon-w1/`。
- **2026-11-30（`tsk-s2-fold-probe-w1` 收线：NO-GO；`agent_e55e92bc`）**：路线 F（分段 fold 换 S2 核内价）当前形态判停——GO 闸不达：默认限额 kernel deterministic timeout（130.93 s / 16.11 GiB / rc=1），2×heartbeat 转 `-M` 内存异常（166.36 s / 19.03 GiB）⇒ 抬 heartbeat 只换墙；fold vs one-shot（全 abort 口径）wall 1.157× / RSS 0.936× / instr 1.278×，fold 非时间/内存解。语义链完备（11,057 节点逐位等价镜像）。附带 ERRATA：one-shot 发射件 `cellU=⟨2^64,0⟩` Dyadic 语义 = 2^64 非注释 2^-64（walk 测量不受影响）；本意 2^-64 界精确有理验证成立。S2 维持档(ii) fallback 口径；不判 R2 数学。
- **2026-11-30（`tsk-iyouobf-sharp-recon-w1` 收线：GO——改道；`agent_5d85fa71`）**：详见 §1 行。要点：工单原设解析重推 NO-GO（800–1,400 行、hL1 余量 +2.4e-6）；改判 `IyouSharpV2` 8 槽路线——7/8 已闭并落库 `9d8061de`（现居 `lean/legacy/`），缺 L23 值证书族；闭合 = 装配 120–200 行 + legacy 七件移回 + `Nli.lean:717` 接线 ~6 行 + L23 发射；**L23 重发待用户明批（certtm hold）**；**472→471**（lane 报「491→490」系 T11 落库前旧口径，编排者订正）。
- **2026-11-30（Tsk 路线 A 发车：`tsk-iyouobf-sharp-recon-w1` 侦查；用户明批「Tsk A recon：发」）**：
  ① **对象**：`nliTskIYOUOBFsharpv2`（四条 open Tsk 最便宜）；route 定理 `bank_TSKAJXYIYOUOBFsharpv2_of_reduce` 已在库（`Gamma4SharpRoute.lean:76`），只剩 `hmono`（y2/y3/y5/y6 单调，min ∂=0.1314）与 `h2d`（二维非负，min=0 恰在已证锚 `gamma4_at_sqrt8`）两槽。
  ② **任务**：`Gamma4Feed` 8 模块复用地图（file:line）、hmono/h2d 逐槽证明路径与行数 [EST]、工具链/落点、close 车道拆分建议；GO 判据 = 两槽合计 ≤1,200 行且复用 ≥50%；零落库、≤6 次编译探针、主仓零改动。
  ③ 已发消息（与 SendMessage 同批）。
- **2026-11-30（C549 G5 前置双车道发车：cover 树 1,983 + 陈述桥 A1/A2/A3；与 G4 并行）**：
  ① **`c549-cover-tree-1983-w1`**：v2 叶表 → 16 shard `PosTree6` 子树 + 顶层 16 叶树（叶证明抽象假设，不依赖 G4、不碰 `sRoot`）；`coversB`/`covers_point` 全证；主闸 4.32；逐 shard 成本表（>60 s/>4 GB 再分）。
  ② **`c549-stmt-bridge-w1`**：A3 `deltaX ≥ 128 > 0` 于 `[4,3969/625]^6`（HOL `Inequalities.hl:157` 移植，120–300 行）+ 桥 `dihAtn (y²) = dihY y` 与 `c549_bank_bridge`（叶定理 → `lpIneqStatement_089` 方向）；双工具链闸；标准三。
  ③ 已发消息（与 SendMessage 同批）；零落库；单件 ≤450 行/3 轮止损。
- **2026-11-30（Tsk 路线 F 发车：`tsk-s2-fold-probe-w1` 1-cell fold 探针；用户明批「F 的 1-cell 探针：发」）**：
  ① **目的**：R2 一次性递归 λ-jet 已在 113.17 s / **17.2 GiB** 内存中止；本探针只测 AccKit 分段 fold（list-fold + prepend 累加器 + `Nat.sub` 寻址）能否在同一 cell（`TskXLLIPLST98` d3 / x-key `48401282327,-34`）以 **≤16 GiB** 完成内核 `decide`。
  ② **闸**：fold 语义与 one-shot 逐位同；`-M 16384` 同口径；默认 `maxRecDepth`；禁 option/axiom/sorry/native_decide；rc=0 且 ≤180 s 才算 GO；>16 GiB 或 >180 s 即 NO-GO（不抬 `-M`、不换 cell）。若 GO，按 950 tree-cell 外推全族 2.23–2.76× 是否仍成立，并给带区间估计。
  ③ 已发消息（与 SendMessage 同批）；零落库、≤1 Lean、450 行/3 轮止损。
- **2026-11-30（`t11-engine-leaf-w1` 收线+落库 `786332a9`：19 条 T11 ENGINE-LEAF 真证；SORRIED 491→472）**：
  ① **复核（编排者亲验）**：快照 78 文件（SHA 77/77 OK）、0 symlink；patch 4 文件（`Nli.lean` +693/−19、atlas 脚本 +76、atlas TSV 903 行、pq 头 +28）apply PASS；主仓 tracked 仅本 patch 的 4 文件。
  ② **判词**：19/19 `nliT11_*` 的 `sorry` 替换为 legacy `T11Glue` 粘合，陈述逐字节未改（19/19 静态对账；中途“4559601669 陈述写宽”误判已撤回）；`Nli.lean` 直挂 461→442（+KcSplit 30 = 472）。
  ③ **编排者 4.32 闸**：`Nli.lean` rc=0/0 error（237 s / 9.6 GB / warnings 497）、`Assembly`/`Final` rc=0/0 error；根面 **589 行 sha `b2b6ebff…` 逐字节不变**（单独 root-only 探针复现）；抽样 `nliT11_2125338128`/`4559601669`/`1117202051` = 标准三；`atlas --check` PASS（472 = 442+30、426 open + 70 closed）。**605 olean 已回灌** `.lake-432`（602 cert 模块重编 176 min，0 失败）。
  ④ **记账**：SORRIED **491→472**（471 `nli*` + 1 hLP）；子债 445→426（T11 104→85，已证 51→70）；atlas TSV 重生成。4.36 侧 602 个 kernel-decide 模块未编（deferred；precompile 不适用）。
  ⑤ **入口层同步**：AGENTS §1 链、`nli-campaign` §1.9 已刷到 472；README 无 491 引用，无需改。
- **2026-11-30（`c549-nli6-432-port-fix-w1` 收线+落库 `c463a780`：4.32 port = GO；C549 走 4.32 验收根）**：
  ① **复核（编排者亲验）**：快照 194 文件（SHA 193/193 OK）、0 symlink；patch 4 文件 +13/−7 `git apply --check` PASS；落库前主仓零改动。
  ② **4.32 fresh pool 21/21 rc=0/0 error**（ChainCheck264 44.7 s/9.41 GB）；三叶 + 两 assembly rc=0，`c549_leaf_1125` 标准三；**4.36 19/19 重编 rc=0**，AtanN 四定理标准三逐字同 prior。两池叶 probe 均标准三（编排者独立复闸）。
  ③ **修法**：Jet6 → `Wt0W.Wt0JetKit` canonical + 2 行 top-level shim（`Wt0MatanData` 仍消费顶层名；清 floating-olean，PR-69）；AtanN 3 proof-body（`:446` cast 归一、`:689/:691` `push_cast at h`）；SegKit 1 对括号（4.32 不认 4.36 的 `decide (b = true) ≡ b` defeq）。零陈述/定义/信任改动。
  ④ **止损偏差**：SegKit 是第 2 个需改源模块（工单原写“出现第 2 个即停”）；修法仅 1 对括号、proof-only、4.36 rc=0 无回归 ⇒ 编排者接受并落库。
  ⑤ **影响**：C549 G4/G5 走 4.32 验收根；4.36 完整 NLI 的 5,979 缺口（Tsk 5,933 + Wt0W 44 + glue 2）不因此改变。
- **2026-11-30（`c549-a4-align-w1` 收线：A4-align = GO；三定理标准三、1,398 行；待 G4 叶模块落库）**：
  ① **复核（编排者亲验）**：快照 37 文件（SHA 36/36 OK）、0 symlink；patch 纯新增 3 文件 1,398 行，`git apply --check` 于 HEAD `6440f533` PASS；主仓 tracked 零改动。
  ② **三定理**：`F549cert_eq_F549`（代数桥 195 行，第 1 轮；生成期符号验证 `node31 = deltaX4`、`node80 = deltaX`）；`sRoot_f_eq_F549cert`（`AlignKit2` 的 `Fin 6` 移植，手写 464 + 生成 739，第 3 轮；tag 10 atan/tag 7 pi；`generalize` 避开 G0 同款 `SJet.f (sRoot …)` 墙）；`sRoot_f_eq_F549`（合成）。全部 `#print axioms` = `[propext, Classical.choice, Quot.sound]`、默认深度、零 option/attribute/sorry/axiom/native_decide。
  ③ **成本**：8 次 4.36 单文件编译，≤6.56 s / 6.07 GB；生成器重跑逐字节一致；叶 `C549NLI1125` sha 与 G0 岛同。
  ④ **落库待办**：`AlignKit6` import `...NLI6.C549.C549NLI1125`（G4 叶模块），主仓尚无；待 G4 + 工具链判决后与 cover 树一并落库。实际 1,398 行低于 1,600–2,350 估计（密排长行，93 节点/步引理全在场）。
- **2026-11-30（`c549-invguard-resplit-w1` 收线：G2 = 1,983 叶全发射；`c549-cover6-checker-w1` 落库 `5645e775`（G3））**：
  ① **复核（编排者亲验）**：G2 快照 42 文件（SHA 41/41 OK）、G3 36 文件（SHA 35/35 OK），均 0 symlink；主仓 tracked 零改动。
  ② **G2 判词**：v1 逐字节复现（1,753 盒、upper 0 差）；镜像只加 `inv_box` 跨零守卫 `0 < I.lo ∨ I.hi < 0`（对应 `invUnaryBox`），其余算子逐字未改；v1 审计恰 3 坏叶（80/506/1677，均为 `VBq` 通道）；M19 重切为 **67/74/92 叶（+233）⇒ 1,983 叶**（<2,000 帽），深 34、0 未闭；体积比 1.0、0 内部重叠、1,983/1,983 中点树可达；**1,983/1,983 emit_ok**（inv/sqrt/atn 域违规 0），upper ∈ [−0.6891765, −9.897e−5]。16 个 depth-4 shard 新计数（0000 147 / 0100 168 / 1110 92 + 13 个不变），最大 shard ≤186。**caveat**：镜像 `sqrt_box` 严格正性未查（本轮 0 触发，记 UNRESOLVED 潜在项）。
  ③ **G3 落库 `5645e775`**：264 行纯新增 `Cover6.lean`（`Box6`/`PosTree6`/`covers_point`/16 叶 pilot）；我亲编 rc=0/0 error（5.18 s/5.9 GB）、亲探 `covers_point`/`pilot_root`/`pilot_coversB` 标准三、`splitOKB_sound` `[propext, Quot.sound]`；坏切分负探针 PASS；落库前仅去文件末尾多余空行（whitespace-only，证明体逐字节同）。
  ④ **C549 新口径**：忠实叶数 **1,983**（+13% vs 1,756 下界）；NLI-cert 全案 ≈1,983×15.5 s ≈ **8.5 CPU·h** [EST]；cover 树按 v2 表重生成（G3 checker 已就绪，16 shard 最大 ≤186）。下一步：G4 全叶发射/编译，工具链等 4.32 port-fix 结果再定。
- **2026-11-30（`c549-a4-align-probe-w1` 收线：A4-align 需要（1,600–2,350 行）；R3/R8 GO；R7 4.32 断在 NLI6 olean；A4-align + G3 发车）**：
  ① **复核（编排者亲验）**：快照 38 文件（SHA 37/37 OK）、0 symlink；主仓零改动（HEAD `78dc590f`）；6/6 编译探针用尽即停，无第 7 次。
  ② **R1 NO-GO（两轮）**：`rfl` 与唯一 `simp only` 均在默认 `maxRecDepth` 撞墙——`SJet.f (sRoot …)` forced-whnf 把 93 节点 Fold 折到 83 层（`Fold↦83`、`sStepC↦83`、`stdStep↦82`、`nthOptG↦722`；`Int.rec↦1241`/`List.rec↦944`/`Nat.rec↦812`），与 `F549` 形状无关。**A4-align 确认需要**。
  ③ **量级实测映射**：2D `Wt0AlignP` 3,944 行/264 节点 = 14.9 行/节点 × 93 ≈ 1,390 ⇒ 手写 kit 330–450 + 生成 1,300–1,700 + **新钉死代数桥 80–200**（证书 DAG 的 `0 - X`/`1 * Y`/ℚ 商 cast ↔ 源形状 `-(…)`/`(1893:ℝ)/1000`）= **1,600–2,350 行**；建议拆 `sRoot.f = F549cert`（FoldP 链，rfl）+ `F549cert = F549`（纯代数，可独立/复用）。比 G1 的 1,800–2,900 略低（93 < 264 节点）。
  ④ **R3 = GO**：`p25w_atn2_eq_arctan hA` 直接项；`unfold dihXf; rw [p25w_atn2_eq_arctan hA]` **直接闭合**（两侧逐字同形，无需 ring/field_simp）；A1 `dihY` 平方展开 `rfl`。**R8b = GO**：`lpIneqLookup "5490182221" = some lpIneqStatement_089` 由 `rfl` 直接过（kernel `String.decEq↦90`）；`simp only` NO-GO（`lpIneqTable` 未进 simp 集）。**R7 = BLOCKED（工具链）**：4.32 编 AtanN/Sound/Cell6 均在首个 NLI6 import 断（`.lake-432` 的 NLI6 目录 0 olean；非 Mathlib API 失败，静态核对 API 面存在）。
  ⑤ **发车（与 SendMessage 同批）**：`c549-a4-align-w1`（4.36；先代数桥闸 ≤300 行/2 轮，再 FoldP 链手写 330–450 + 生成 1,300–1,700；三定理标准三、默认深度、零 option；不落库）；`c549-cover6-checker-w1`（QR `Box6`/`PosTree6`/`covers_point` + 16 叶合成 pilot，`decide +kernel` 全覆盖 Bool；不依赖 G2、不接 sRoot）。
  ⑥ **工具链裁决输入更新**：4.32 路线不是 API 不可行，而是 **NLI6 olean 闭包缺失**；若走 4.32，需先补 NLI6/Sem→Sound→Cell6 的 4.32 闭包（case-by-case migrate），成本待估。
- **2026-11-30（4.36 NLI 恢复缺口重测：当前池差 5,979 模块；Tsk 5,933 + Wt0W 44 + Nli 2；4.32 NLI6 port 探针发车）**：
  ① **精确重测（编排者脚本，comment-aware，含 Mathlib 包路径）**：`Kepler.Nli.Assembly.Nli` 全闭包 8,380 模块；当前主 4.36 池（3,308 olean）缺 **5,979** = Tsk PLeaf 5,736 + Tsk T-shard 196 + Tsk root 1 + TaylorSecond Wt0W 44（`wt0w-f263-fix-w1` 正在生成的同一批）+ `Nli.lean` 1 + `PackIneqTskXLLIPLSClose` 1。**Graphs 96 与 CQITNPEA 1 现已不缺**（旧 migrate 报告的 4 direct imports 只剩 Tsk + Wt0W + glue）。Tsk 现有 676/6,412 PLeaf + 3/199 T-shard。
  ② **4.36 旧树 replay 成本**：5,736 缺叶 × 37–38.8 s ≈ 59–62 CPU·h（import-min 后 7.35 GB/叶 ⇒ 3 slot 22.05 GB ≤24）；+196 T-shard ~1.5–6 CPU·h ⇒ **~60–67 CPU·h / wall 20–26 h**；从现有 676 叶续跑，不重编已建件（除非 import 指纹不一致，需先做 3 叶 A/B）。`precompileModules` 对该族无收益（kernel `decide`，非 native_decide）。Design P/FG 不是 drop-in（条件于 `CurvTab.Valid`、模块图不同、需重写 Close）。
  ③ **发车（与 SendMessage 同批）**：`c549-nli6-432-port-probe-w1`（只读；4.32 按依赖序编 NLI6 闭包，找首个真实 API 失败；若全绿再编一张 C549 叶并亲探；≤12 次编译，首个真实失败即停）。目的：若 4.32 port GO，C549 可直接进 4.32 验收根，省掉 60 CPU·h 的 4.36 Tsk replay。
- **2026-11-30（`c549-nli6-432-port-probe-w1` 收线：4.32 port NO-GO as-is，只差 `AtanN` 3 个 proof-body 点位；port-fix 发车）**：
  ① **复核（编排者亲验）**：快照 35 文件（SHA 34/34 OK）、0 symlink；主仓零改动（HEAD `a802a480`）；7/12 编译用尽即停。
  ② **静态闭包**：从 `AccKit` 起 18 模块 = 1 MISSING-SRC + 10 NEED-COMPILE + 7 EXTERNAL-OK；`.lake-432` NLI6 目录 **0 olean**（复核 R7 判断）。
  ③ **已编 6 绿**（Wt0JetKit 垫片、Wt0MatanData、CellSound、Jet6、TaylorN、Sem，~31 s / 5.9 GB）；首个真实失败 `AtanN`：`:446` `exact sq_nonneg t`（`↑(0:ℚ)` 与 `(0:ℝ)` 在 4.32 非 defeq）、`:689/:691` `ring_nf made no progress`。**不是缺 lemma/Mathlib API**（`sq_nonneg`/`ring_nf` 两版都在；同源 4.36 rc=0、四定理标准三）。
  ④ **修复量**：1 文件 3 点位，全 proof-body，零陈述/定义/信任类别改动，≤15 行（保守 50）；Step/Sound/SegKit/AccKit/叶未编 = UNRESOLVED（按协议停在首个真实失败）。
  ⑤ **floating-olean（PR-69 家族）**：`NLI6/Jet6.lean:24` 引 `Kepler.Text.TaylorSecond.Wt0JetKit`，源码只在 `Wt0W/Wt0JetKit.lean`；主 4.36 池有一枚无源顶层 olean（11:03 手造），4.32 池两者皆无。port-fix 一并修（import 直引 Wt0W 路径 + 清顶层 olean）。
  ⑥ **发车（与 SendMessage 同批）**：`c549-nli6-432-port-fix-w1`（AtanN 3 点 + Jet6 import + 4.32 全闭包 + 4.36 回归 + C549 叶 4.32 亲探；≤50 行；出现第 2 个需改源模块或 4.36 新 error/公理面变化即停）。
- **2026-11-30（`text-noncone-stub-cleanup-w2` 收线+落库 `4cbd06fd`：删 256 条非锥死 stub；双工具链闸全绿）**：
  ① **复核（编排者亲验）**：快照 244 文件 SHA256SUMS 244/244 OK、0 symlink；patch `git apply --check` 于 HEAD `18b3d58e` PASS；21 文件 **−2704/+0**，256 声明（全部 theorem）+ 3 个被删空 `/-!` 区段标题。清单 = TRIAGE `NOT-ACTIONED` DELETE 301 − 45 条 SF 点名；全仓 comment-aware 零 `lean/` 代码引用、簇闭包为空。45 条中 2 条仅子串命中（`WKEIDFT_EQU`/`HDPLYGY_CASE_3`），按派单从严保留。
  ② **4.36 闸（编排者亲跑）**：21 模块 + `TextCapstone` 全部 rc=0/0 error（LocalAuto11 311 s，其余 ≤95 s）；capstone 面 = 标准三、sha `b27852cb…` 逐字节同；21 olean 已回灌主 4.36 池（`TextCapstone.olean` 现 `9601a580…`）。
  ③ **51 字节 olean 差（裁决 B，入档）**：车道用零删除对照把差异钉在**主池既有陈旧** `PackingAuto2.olean`（11-26 建于旧 `Fan`；`Fan` 11-27 重编后未跟随）；零删除重编复现同一 capstone 字节 `9601a580…`，与本波 256 条删除无因果。验收语言 `#print axioms` 不变，故按语义落库；主池已随回灌达到自洽态。此条为 PR-69 家族（池陈旧）的又一实例。
  ④ **4.32 闸（编排者亲跑）**：21 模块（`a5f45bbc^` 源 + 删除规格；Part01/Part03 映射平坦 `LocalConcl`/`PackingAuto22`）+ `Assembly` + `Final` 全部 rc=0/0 error；根面 before/after **589 行、sha `b2b6ebff…` 逐字节同**；`Assembly.olean`/`Final.olean` 与 `.lake-432` 原件**逐字节同**。
  ⑤ **普查**：repo-token 43,787→43,531（−256）；cone-token 864→608、cone-decl 862→606（Text 371→115）；LP-debt 42,889 不变。**SORRIED 491 不变**（Text 均非验收锥）。
  ⑥ **残余待裁**：45 条 SF 点名项（含 2 条子串误命中）仍挂起；官方 census pin 漂移未动（repo 43,531≠pin 43,421、cone 608≠498）。
- **2026-11-30（C549 G0/G1 收线：G0 = GO（叶装配墙解决）；G1 = 可建（新增 A4 对齐主缺口 + 工具链分叉）；G2 重切 + A4 探针已发车）**：
  ① **复核（编排者亲验）**：G0 快照 93 文件（SHA 92/92 OK）、G1 12/12 OK，均 0 symlink；G0 我独立重编 `Assembly1125`/`Assembly0_1747` rc=0/0 error 并亲跑 `#print axioms`：`c549_leaf_{1125,0,1747}` 全 = `[propext, Classical.choice, Quot.sound]`，陈述为 `sRoot` 形；G1 零 Lean、主仓零写入。
  ② **G0 判词 GO**：三叶在默认 `maxRecDepth` 下闭合，零 option/attribute、零禁词、叶数据与陈述未改。**墙机制（PR-70b 已入登记册）**：应用 `checkNLI6_sound` 时结论的结构投影 `SJet.f (sRoot … sStepC)` 被 whnf，`SJet.f` 强制展开 `sRoot` ⇒ `match Fold sStepC cert.nodes []` 把 93 节点 DAG 整折（`Fold ↦ 83`）；H1 字面式全 rc=1。**H2 修法**：`generalize h : sStepC = s` 后对变量 step 应用 `checkNLI6_sound … s (h ▸ hstepC)`，`exact hh`；证明值仍是具体实例。
  ③ **G1 判词**：legacy C549 家族（`47f67379^`，199 文件/261,106 行）**四项全无**（`dihY`/`atn2`/`Cover`/`lpIneqStatement`/`1.893` 0 命中），不可复用，仅 E549 AST 可作规格。桥四件：A1 定义级复用（`SphereKit:96/103`）、A2 现成（`PackingAuto25/Part02:721` / `Atn2Kit:50`）、A3 新建 120–200 行（HOL `Inequalities.hl:157`）、**A4 新主缺口 = `sRoot.f`/`fn91` ↔ `dihatn_x` 6D 对齐，无现成件，2D 模板可移植（300–400 手写 + 1,500–2,500 生成），须先 `rfl` 探针**。cover：新建 QR 版 `PosTree6`/`Cover6` 120–180 行即可（dyadic 不能精确承载 6.3504=3969/625）；1,753 叶 partition 三检已过（体积=1、无重叠、深 34、16 shard 1–186 叶）。装配：16 shard → 顶层树 → 桥 → `Nli.lean:4306`；**工具链分叉待裁**：NLI6 olean 只在 4.36 池、`Nli.lean` olean 只在 4.32 池。
  ④ **发车（与 SendMessage 同批）**：`c549-invguard-resplit-w1`（G2：修 `jet6_v2.inv_box` 跨零守卫、2^-256 精确重切 3 坏叶、输出 v2 叶表 + 全叶可发射审计；零 Lean）；`c549-a4-align-probe-w1`（R1 `rfl` 两轮、R3 atn2 形、R8 `lpIneqLookup` 归约、R7 4.32 编 AtanN/Sound/Cell6；零落库）。G3（cover checker）待 A4 接口判词。
- **2026-11-30（`s2-unitprice-probe-w1` 收线：R2 一次性递归 λ-jet 核内 decide 形态 NO-GO；Tsk 政策输入）**：
  ① **复核（编排者亲验）**：快照 54 文件（SHA 53/53 OK）、0 symlink；主仓零改动。
  ② **判词**：发射件 `decide +kernel` 在 **113.17 s / 17.2 GiB** 被 `-M 16384` 内存阈值中止（`lean::memory_exception`），decide 未完成 ⇒ 无 axioms；3 节点 tiny 对照 PASS（`[propext, Quot.sound]`）⇒ kit 语义正确，失败在规模/表示（递归 λ-jet 无值共享）。
  ③ **外推**：单 cell ≥113.17 s ⇒ tree 层 950× = **≥29.86 h** + 叶盒 1.05 h = **≥30.91 h** ⇒ cell 层 **≥4.90× HOL**（全族 S0 7.20× / import-min 6.67× / C2 6.27×）。**2.23–2.76× central 对该形态判死，tier-ii→R2 不得按此形态排产**。
  ④ **资产**：通用 Taylor 件 `Taylor2.lean` 5 定理全标准三（`taylor2_1d` 精确 1/2 Lagrange 余项、`curv_combo`、`hbound_valid_shape`/`hbound_valid_of_bridges`）；主仓零改动、不落库。
  ⑤ **判死对象（§7.2）**：仅「R2 的一次性递归 λ-jet 核内 decide 形态」；不判 R2 数学（checkD2 语义已由 tiny 验证），不判 DESIGN 的 AccKit 分段 fold 变体（**UNRESOLVED**，需新探针 list-fold + prepend 累加器 + Nat.sub 寻址）。Tsk 量产时序裁决仍等用户（R2 现形态已出局，S2 tier-ii 或 fold 变体是剩余选项）。
- **2026-11-30（`c549-precision-rightsize-w1` 收线：精度不是 C549 成本杠杆；附带 inv 跨零洞 ERRATA）**：
  ① **复核（编排者亲验）**：快照 194 文件 / 46 MB / SHA 193 条全 OK、0 symlink；主仓 tracked 全程零改动；冻结 kit SHA `aed63e5f…` 与仓内逐字节同（变体 `QitnpeaKit6_p{64,96,128}` 仅 `:53 roundB` 单行 delta）。亲跑 p64 角叶探针 rc=0、`#print axioms` = 标准三；`leaves_summary.tsv` 12/16 证书 rc=0 标准三、4 张 Widest（idx 80）rc=1/sorryAx = 未闭目标未计入。
  ② **判词：精度不是成本杠杆（负结果，钉死当前表示）**：p=2^-64/96/128/256 四档 M10+M19 全盒搜索均 **1,753 叶/深 34、叶盒集合逐盒相同**（p256 与输入 json 逐盒同、upper 全等）；同叶配对（唯一差异=字面量位数）median **543.7/544.5/544.4/544.3 CPU·s（0.15% 带内、无单调趋势）**；全案外推 **278.5/264.2/268.2/267.5 CPU·h**、3 槽 wall 22.5/22.3/19.5/22.0 h。唯一可测收益 = 产物字节（2^-64 比 2^-256 **−18.1%**，数字位数 −72.6%）。**推荐：保留冻结 kit 2^-256**（无时间收益，不引入变体/审计面）。阈值探针：2^-48/2^-32 干净、2^-20 首偏离（+1 叶）、2^-16 +18 叶/深 35、2^-12 预算内未闭（PAUSE 非数学判否）⇒ 自由精度下限在 **(20, 32]**。slack 量化代价精确 C·2^-p（C≈11–17 ulp）。fixed-point 小样：Int-only 单 op ~3× 但整叶义务 <1%、上限 ~20%——也不是杠杆。
  ③ **ERRATA（对 `mv2-onebox-pilot-w1`）**：Python 镜像 `jet6_v2.inv_box` 不查分母跨零（Lean `invUnaryBox` 要求 `0<I.lo ∨ I.hi<0`）；全 1,753 叶 DAG 审计（`work/audit_inv.py`，p64/p256 同组）发现**恰 3 叶（idx 80/506/1677）跨零** ⇒ 这 3 叶 search upper 用了无效 inv 盒，发射器无法为其生成可编译证书 ⇒ **「1,753 叶闭合」= 镜像计数下界，忠实叶数 ≥1,753 未测**。mv2 角叶内核证书不受影响（非 3 叶）。future emitter 教训：**Python 镜像与 Lean kit 的域守卫必须逐算子对表，否则搜索侧会静默使用 Lean 侧非法的区间操作**。
  ④ **C549 成本图景更新**：精度与 fixed-point 两个假设杠杆均死；现值 ~264–278 CPU·h [EST]、3 槽 wall ~20–22 h；剩余候选杠杆 = Acc 链批处理（`c549-accchain-batch-w1` 在飞）+ 叶成本分布（`c549-leafcost-dist-w1` 在飞）+ 证书表示层重构（未立项）。
- **2026-11-30（用户批 C549 生产计划：接受 OVER-BAND、只做 `nliLp_5490182221`、G0/G1 先跑；两条配额暂停 lane resume）**：
  ① **G0 `c549-leaf-assembly-w1` 发车**：用 PR-70 H1 式（绕开 `c549LeafAux sStepC hstepC` 大常量，直接 `checkNLI6_sound` + `have` 类型标注 + rw 局部假设）在**默认 maxRecDepth** 下闭合叶 1125，成功再 0/1747；闸 = 叶定理标准三、零禁词、不抬 option；≤3 轮/≤450 行止损，失败即停。已发消息。
  ② **G1 `c549-bridge-cover-recon-w1` 发车**（零 Lean 只读）：legacy C549 家族（`47f67379^`）盘点陈述桥/`atn2` 恒等/cover/全盒装配 + 现树核查（`checkBox6`/`checkNLI6Chain` 是否可承载多盒树）+ 三件复用/新建判词与 cover 设计。已发消息。
  ③ **用户裁决**：**接受 C549 的 OVER-BAND**（5.6–15.8× HOL，§7.3 明批入档）；范围**只做 `nliLp_5490182221`**（1 条 sorry，491→490）；G0/G1 失败即停、不沉没。
  ④ **配额 resume（原 agent，非新派）**：`t11-engine-leaf-w1`（147/602，剩四棵大树 ~3.1 万叶）与 `s2-unitprice-probe-w1`（linarith 归因测试）已 resume；磁盘 155 GiB 可用。
- **2026-11-30（`c549-nlicert-emit-w1` 收线+落库 `5786e0bb`：tag 10 = atan 进 NLI6；机制 GO / 成本 NO-GO（5.6–15.8×））**：
  ① **复核（编排者亲验）**：快照 SHA 96/96、0 symlink；patch 3 文件 +946/−0（AtanN 888 新 + Sound 57 + Steps 1）`git apply --check` PASS；既有 4 条 soundness 陈述/证明零改动；冻结 kit 未改。
  ② **亲编亲探**：我按 AtanN→Steps→Sound→SegKit→AccKit→Probe→AccDataCommon→MatanS→CostBase→CostDecide→Cell6→AuditSeg→SegChain→SegAudit→AccCheck229→AccCheck264 重编 **16/16 rc=0/0 error**（AccCheck229 123 s / AccCheck264 158 s）；**12/12 探针**（9 条命名声明 + 三叶件）干净：11 标准三 + `c549Check` `[propext]`；C549 叶 1125 亲编 rc=0；16 oleans 回灌主池。
  ③ **机制 GO**：tag 10 不新增构造子（`NNode.op=10`）；atan 数据层 order-19/17 Taylor 窗口 + 奇延拓 + 跨零 min 取 0；`stepAtanN` 与 `stepSqrtBoxN` 同形；5/5 叶（角 + 浅，含负参数/跨零）rc=0 标准三。
  ④ **成本 NO-GO（钉「当前表示/当前 checker」）**：整叶 **11.7–18.1 CPU·s/叶（中位 15.5）⇒ 5.7–7.6 CPU·h = 11.9–15.8× HOL**；decide 本体 ≈5.5 ⇒ **2.68 CPU·h = 5.6×**；GO 线 ≤1.44 CPU·h / ≤2.95 CPU·s·叶未达（kernel 差 1.9×）；对 compact 8.9–11.8×、老形 31–48×。剩余杠杆：SAFE-CSE 共享 dVB/dPB（可砍 ~40% 乘；additive tag 12 + ~150 行）/ 依赖切片（dErr 全矩阵限制）/ 2^-128 网格（动陈述须 SF）。**C549 仍 OVER-BAND**（最佳已知 2.68–7.6 CPU·h vs 0.48）。
  ⑤ **caveat（PR-70 家族）**：最终叶装配 `c549LeafAux sStepC hstepC` 在 93 节点撞 Step-4 elaborator maxRecDepth 墙（未抬 option）；三件各自独立成立、叶定理未装配。PR-70 H1 式（绕开大常量、直接 `checkNLI6_sound` + `rw` 局部假设）是候选修法，未做。
  ⑥ **偏差**：+946 行超 §7 ~450 指引（未卡死；超出 = 从冻结 kit 复制进库的 ~140 行 Taylor 块 + 负 atan/跨零三路 case）；车道建议 Taylor 块拆独立库文件。
- **2026-11-30（`tsk-s1-close-w1` 收线+落库：S1 点对偶 soundness 闭包 `ad5b341f`；前置 PointTMFG `890d5c0b`）**：
  ① **复核（编排者亲验）**：快照 SHA 11/11、0 symlink；S1 patch apply PASS（新文件 1605 行）；前置 `PointTMFG.lean`（785 行）与 b-realize 交付 sha `7c56a41c…` 逐字节相同，一并落库（`890d5c0b` 前置 / `ad5b341f` S1）；纯新增、未触任何既有文件。
  ② **亲编亲探**：4.36 岛编译 PointTMFG rc=0/0 error（5.7 s / 5.2 GB）、PointTMFGSound rc=0/0 error（7.2 s）；**26 条 `#print axioms` 全清**——24 条标准三，2 条纯改写引理 `[propext]`（严格更强）；关键 gate `checkPosTMFG_sound` = 标准三。oleans 已回灌主 4.36 池。
  ③ **判词**：S1 闭包完成——`checkPosTMFG_sound` 消掉 `checkPosPt_sound` 的三个圆整假设（hDual ← `evalPtDual_sound` 11 构造子归纳、hHW ← `FG.hwFG_spec`、hLin ← `FG.linTerm_spec`）；`CurvTab.Valid → 0 < evalReal ρ` 全链闭合。
  ④ **诚实条件**：`PtDom`（abs 零穿越：`.abs` 分支 `c+r≤0` 容许 x=0 时网格取 −gd、实侧取 gd，闭包不等价 ⇒ 这正是 T1b「守卫可判」的来由，非纯口径）；盒 `wf`；`hwFG` 网格粗粒度前提（生成叶 `S=−min_e+128` 保证；checker 侧 `fgCeilD` 替换件 soundness 已证，留 DEF-FIX/SF）。
  ⑤ **HOL 对照**（file:line 已入 DELIVERY §4）：`PtDual.Sound` ↔ `m_lin_approx`（`multivariate_taylor.vhl:33`）、`gd/gd_spec` ↔ `partial`、`evalPtDual_sound` ↔ `eval_lin_approx`/`gen_partial_poly`、`checkPosTMFG_sound` ↔ `m_taylor_interval` + `eval_m_taylor`；同信任类，无 STRUCTURAL-DIFF。
  ⑥ **Tsk 状态更新**：**S1 硬前置已消**；剩余 = N=16 全族重检（4–5 h）+ S2 政策（tier-ii vs R2；unitprice 探针在飞）+ straddle 选择；量产时序裁决仍等 unitprice 与用户点头。
- **2026-11-30（Text 清理续作：w2 发车，只删 256 条 SF 未点名的安全项）**：
  ① **`text-noncone-stub-cleanup-w2` 发车**：范围 = TRIAGE 中 `action=NOT-ACTIONED ∧ class∈{DELETE,DELETE-CLUSTER} ∧ decl 不在 statement-fix-proposals.md` 的 **256 条**（以重算为准）；排除 45 条 SF 点名（冻结风险）、66 条 KEEP、`PERMUTES_TRIVIAL`、LP 骨架；死簇闭包 + 全仓零引用复核；双工具链闸 = 4.36 capstone 面逐字节 `b27852cb…` + 4.32 根面 589 `b2b6ebff…` + 根 olean 逐字节比较（任一不等即停）。已发消息。
  ② **挂起待裁**：45 条 SF 点名项需先解冻/保留决定；官方 census pin 漂移（repo-token 43,860≠43,421、cone 937≠498）建议后续 re-pin 工单。
- **2026-11-30（`text-noncone-stub-cleanup-w1` 收线+落库 `bf4bdb7f`：删 73 条非锥死 stub；SF-26 保留；口径 ERRATA 79→444）**：
  ① **复核（编排者亲验）**：快照 SHA 109/109、0 symlink；patch `c8294d1f…` apply PASS；按 diff 精确数 **73 条声明（10 def + 63 theorem）**，全 `lean/` 零残留引用（rg 全仓 0 文件）。
  ② **SF-26 裁决**：`PERMUTES_TRIVIAL`（PackingAuto5:135）是 2026-09-30 用户批准的「冻结黑名单、永久记账」，车道原补丁删除——**按冻结保留**（回滚该 9 行），实际删 73 而非 74。
  ③ **闸（编排者亲跑）**：4.36 六模块重编 rc=0/0 error（LocalAuto11 314 s / LocalAuto38 49 s / 余秒级），**我的 olean 与车道 pool436 逐字节相同**；capstone 面 after 探针 rc=0、标准三、sha `b27852cb…` 与 before **逐字节相同**；4.32 根面 `Kepler.the_kepler_conjecture_e2e` **589 行、sha `b2b6ebff…`**（`.lake-432` base 与 pool overlay 逐字节同）。落库后 6 个 olean 回灌主 4.36 池，主池复探针仍 `b27852cb`。根 olean 逐字节同 ⇒ 验收面零变化。
  ④ **口径 ERRATA（纠我同日「79」）**：79 是窄 grep 行命中；官方 `scripts/sorry_census.py` = Text 锥 **444 声明**（车道 triage 另记 443 声明 / 445 token，±1 为口径边界；窄模式漏 85%）。本补丁后 Text 锥 ≈**371** [derived]；全树 stub ≈ 19,314 LP + 371 + 495 NLI ≈ **20,180**。**官方 census `--check` 在本补丁前已 FAIL**（repo-token 43,860 ≠ pin 43,421、cone 937 ≠ 498）——既有漂移，本车道未碰 pin/census；建议后续 re-pin 工单。
  ⑤ **续作候选（待用户裁）**：TRIAGE 443 行 = dispatch 65 + cluster 11 + beyond 367；其中 **301 条 DELETE**（45 条被 `statement-fix-proposals.md` 点名=冻结风险，**256 条可安全续删**：LocalAuto13 40 / LocalAuto1 35 / LocalAuto4 35 / LocalAuto22 27 …）+ **66 条 KEEP**（有活消费者/文件内探针）。
  ⑥ **副作用**：lake trace 会判 732（4.36）/1,109（4.32）下游 stale（源改动所致）；根 olean 已证逐字节同，验收面不受影响；6 模块 olean 已回灌。4.32 闸用 `a5f45bbc^` 源（.lake-432 olean 对应版本）+ 删除规格，HEAD 源在 4.32 下未验证（预存迁移状态，非本补丁引入）。
- **2026-11-30（用户批：compact 63–71 CPU·h 仅记录不执行（不 block 任何事）；C549→NLICert 重发射发车）**：
  ① **compact 记账确认**：compact 63.1–70.8 CPU·h 已入 §8（`8dffe253`）；用户裁决**现在不做**。确认无阻塞面：C549 不在验收锥、无车道/验收依赖 compact，纯「以后重启 C549 时的最优表示」预案。
  ② **`c549-nlicert-emit-w1` 发车**（用户明批）：C549 92 节点 DAG → NLI `NLICert`（tag 0–7 + 新增 **tag 10 = atan**；`NNode.op` 是数字 tag，additive 分支不需新构造子）+ `dAtan`/`stepAtanBoxN`（~60–100 行，照 `stepSqrtBoxN`/`stepMatanBoxN`）+ C549→NLI 发射器（~300–500 行）。目标 = 绕开 per-channel 字面量引理、用 checker `decide` 直核；判据 = 三口径实测（NLI-cert vs compact 138.1 vs 老形 486–557 CPU·s/叶）+ 全案外推（1,756 叶）对 HOL 0.48 CPU·h；GO 条件 = 可信路径 ≤3×（≤~2.95 CPU·s/叶）。回归闸：若改在库 `NLI6/{Sound,Steps}.lean`（additive），NLI6 全闭包重编 + 既有 soundness 探针标准三 + wt0/wt1 复跑。止损 450 行/3 轮，钉卡点不判数学。已发消息。
  ③ 在飞 6 车道（wt0w / T11 ENGINE 19 / Text stub 清理 / NLICert / 其余 C549 两条已收），Lean 3 槽排队。
- **2026-11-30（`c549-accchain-batch-w1` + `c549-leafcost-dist-w1` 双收线：批处理两条路判死、compact 3.3–4.3× CPU、分布非重尾、3 叶 inv 洞两路互证）**：
  ① **复核（编排者亲验）**：两条快照 SHA 91/163 全 OK、0 symlink；主仓 tracked 全程零改动；compact 证书（`C549L1747.c549_leaf_1747_compact_pass`）本人探针 rc=0、标准三；分布 `stats_summary.json` 与 emittable 普查原文复核（3 叶 80/506/1677、`inv/b/zero-cross`）。
  ② **Acc 链判词**：A 结构 NO-GO（四重不匹配，含 `evalStep` 无 `Real.arctan`，C549 DAG 有 1 atan/1 sqrt/2 inv）；B 方法 NO-GO（chain2 299.64 vs 2×compact 290.96 = 1.030×，kernel 可加；RSS +4.56 GB/叶线性 ⇒ k=8/16 超护栏）；D = PAUSE_COST。**批处理不是成本杠杆**。
  ③ **compact = 新最优 CPU 口径**：删 per-channel 字面量引理、v 链保留、4 VBr + 1 slack 各一 decide ⇒ 3.3–4.3× CPU（485.75–557 → 129.55–145.48 CPU·s/叶），multi8 138.1 CPU·s/叶、8.78 GB；**wall 中性**（老形靠多核并行，compact 单核，3 槽 wall ~flat）。全案 compact 外推 **63.1–70.8 CPU·h**（老形 237–271）——CPU 轴改善 3.3–4.3×，但对 HOL 0.48 CPU·h 仍 **131–148×**，wall 仍 ~40–52× ⇒ **C549 维持 OVER-BAND（表示层）**。
  ④ **叶成本分布（P0）**：mean 558.37、median 556.06、CV 3.68%、非重尾；normalized 全案 **239.04 CPU·h [236.07,242.27]**（「236」是中心不是最坏），保守上界 267.39；3 槽 wall 19.9–34.0 h 依有效核数。**「角叶=最坏」假设撤销**（角叶比均值低 ~1%）。
  ⑤ **inv 洞两路互证（ERRATA 加固）**：precision 车道的镜像缺口（`jet6_v2.inv_box` 无跨零守卫）被 leafcost 车道全量 emittability 普查独立证实且定量：恰 3 叶不可发射、叶 80 rc=1+sorryAx；全案忠实叶数 **≥1,756**（3 叶重切 +0.17% 成本）；这 3 叶 search 判定 UNRESOLVED（无效 `UB['second']`）；**修法 = search 叶测试加 unary-box 前置条件**（未做，候选小车道）。
  ⑥ **C549 成本图景（当前表示）**：老形 239–272 CPU·h / compact 63–71 CPU·h；wall 20–26 h（3 槽）；对 HOL 0.48 CPU·h 仍两个数量级。剩余未测杠杆 = NLI `NLICert` 重发射（tag 10 atan + `dAtan`/`stepAtanBoxN` 60–100 行 + 发射器 300–500 行，Acc 车道止损未做）+ 叶测试守卫重切（≥1,756 叶）。C549 立项依据仍不成立（§7.2：预算/平台不判数学，但成本带宽是设计判据）。
- **2026-11-30（用户令「这个技巧记录一下」→ 登记册 PR-70）**：4.36 elaborator δ-展开「当作项使用的常量」证书体（`P<k>pass` 陈述绿、应用爆默认深度；`@[irreducible]` 无效，展开的是 `sStepG` 非 wrapper）；有效修法 = 绕开贵常量、用底层原件就地重推 `sRoot` 形 + `rw` 局部假设收口（wt0w-f263-fix-w1 H1，全候选矩阵 V0–V9+P1 实测后选定）；与 CQITNPEA `by decide +kernel`（`2627fd51`）同族。入 `docs/pitfall-register.md` PR-70。
- **2026-11-30（用户批：T11 ENGINE-LEAF 发 + Text 非锥 stub 侦查清理发）**：
  ① **`t11-engine-leaf-w1` 发车**（更正：ENGINE-LEAF 剩余 **19 条**，非 18——`8405387449` 已由 `terminalv11-close-w1` 闭合于 Nli.lean:3184、atlas 已不在 open）：legacy `T11Glue`/`T11Proofs` 内联 + 在树 `Cases.*`，陈述冻结、零新禁词；闸 = 4.32 Nli.lean rc=0、警告 **491→472**、19 条标准三、根面 589 `b2b6ebff…` 不变、回灌 Nli→Assembly→Final、atlas 重生成 + `--check` 472；4.36 记 N/A（f263/Tsk 在飞）。已发消息。
  ② **`text-noncone-stub-cleanup-w1` 发车**：侦查 `Kepler/Text` 非 LP 的真实 deferred stubs（预计 ~60–70 条声明；79 为含注释的行命中数），逐条引用对表，`DELETE`/`DELETE-CLUSTER`/`KEEP`/`WIRE-TRIVIAL` 分类；可删者出 patch，双工具链闸（4.36 `textCapstone` 标准三不变 + 4.32 根面 589 不变）；**LP 骨架 19,314 明令不删**（LP 车队资产）。已发消息。
  ③ 在飞 8 车道（unitprice / S1 / wt0w / C549 成本三条 + 本批两条），Lean 3 槽排队。
- **2026-11-30（`shard-precompile-436-w2` 收线：三闸全 PASS + 主池 580/580 回灌完成）**：
  ① **复核（编排者亲验）**：快照 633 文件 SHA 全 OK、0 symlink、126 MB；主仓 tracked 零改动（lane 期间 HEAD 由编排者推进，车道零写入）。主池回灌：`artifacts/oleans` 88 件显式映射到 `Kepler/Graphs/CertShards/{QuadR,PentR3}/`，87 件新建 + K000 同字节（0 diff），`CertShards` 493→**580/580**、0 symlink。
  ② **闸**：87/87 rc=0/0 error；每件独立探针公理 = 标准三 + 自身 nativeDecide（恰 4 条），公理陈述 sha vs `docs/trust-base.tsv` **88/88 MATCH**；本人主池探针 `quadr_shard_540` / `pentr3_shard_4` 复现「恰 4 公理」。
  ③ **成本勘误**：87 件 1,891.3 s = **0.525 h**（88 件 0.624 h），vs 预测 4–8 h = **0.07–0.11×**。偏差解释成立：预测锚取各族最重件，剩余 shard 多为高序号尾部小件（中位 1.4 s）；QuadR.K000 三点互证 4,478.36 s（4.32）→325.33 s（pilot）→355.07 s（本道）= 12.6–13.8×，机制无漂移；第二遍 0.657 h 可复现。
  ④ **产物**：`prod436_bundle_r88.dylib` sha `75a4c417…`（1,131 成员 = pilot 1,043 + 88，124,051,424 B）；pilot bundle `410fc87c…` 未动。边界：`TopReplayPentShardS013`（>24 GB 单独窗口）与五个聚合模块未建（扩展 bundle 已备）。
  ⑤ **编排者自踩入库**：按扁平文件名直接 cp 导致 88 个 olean 落到主池根（`QuadR_K*.olean`），已确认全为新建常规文件后删除并用显式树映射重灌；登记册 **PR-69**。此前多轮「manifest 回灌」均为树形，本批是首次遇到扁平工件命名。
- **2026-11-30（用户批「P0/P1 都做」：C549 成本三车道发车；Tsk 裁决推迟）**：
  ① **`c549-leafcost-dist-w1`（P0）发车**：分层抽样 ≥24 叶（含角叶对照 + ≥5 浅叶）测 4.36 岛编译 wall/CPU/RSS，给分布与全案外推（替代「角叶×1,753=236 CPU·h」最坏外推）；至少 3 叶 `#print axioms` 标准三。已发消息。
  ② **`c549-accchain-batch-w1`（P1 批处理）发车**：复用已落库 NLI6 Acc（`foldTopIsB`/`checkNLI6AccRoot`）为 QInterval/HOL2Jet6 叶设计链式证书，8–16 叶 pilot vs standalone 实测比；结构不匹配则 ≤3 轮/≤450 行止损并钉死不匹配 + 替代方案。已发消息。
  ③ **`c549-precision-rightsize-w1`（P1 精度右尺）发车**：`roundB=2^256` → 2^-64/2^-96/2^-128 参数化（冻结 kit 只读、新变体新文件名），每档重跑 M10+M19 搜索 + 角叶/中位叶发射实测，给精度×叶数×成本 Pareto 与推荐；soundness 不许放松。已发消息。
  ④ **Tsk 量产裁决（N=16 重检 / tier-ii vs R2 时序）按用户令推迟**：等 `s2-unitprice-probe-w1` + `tsk-s1-close-w1` 收工后再议；期间不动作。
  ⑤ 在飞 7 车道（unitprice / S1 / shard-precompile / wt0w + 本批 3），Lean 3 槽排队；本批零落库预期。
- **2026-11-30（`mv2-onebox-pilot-w1` 收线：C549 一箱 NO-GO 钉死 `m_taylor` 通道 + 忠实搜索 1,753 叶 + 角叶内核 PASS + 卡 ERRATA 2；WKGUESB PAUSE_COST）**：
  ① **复核（编排者亲验）**：快照 SHA 24/25（唯一 FAIL = SHA256SUMS 自引用自哈希，其余全 OK）、0 symlink；无 patch、零 Lean 落库、主仓 tracked 零改动。**亲跑** `#print axioms Kepler.Text.TaylorSecond.C549N1.c549_corner_leaf_pass` = `[propext, Classical.choice, Quot.sound]`（probe `/tmp/orch_mv2_verify/`；LEAN_PATH = lane island + 4.36 base 池）；cert 36,893 行/92 节点，零 `sorry`/`native_decide`/`axiom`/`admit`；kit SHA `aed63e5f…` 与 `lean/scripts/qitnpeaemit/kit/QitnpeaKit6.lean` 逐字节同；`logs/c549_leaves.json` 复核 1,753 行。
  ② **C549 一箱 NO-GO（§7.2 钉对象）**：钉死 **HOL `m_taylor` 形（entrywise-abs 二阶误差项）通道族**——`eval_m_taylor_error` 对 `ddf` 取 `iabs_interval`（`informal_taylor.hl:126-147`），故 `U ≥ f(c)+Σw|∂f(c)|+½Σww|f_ij| = −0.662+0.428+0.909 = +0.675 > 0`，margin（真 sup −4.83e−4 @ 角）不可挽回 ⇒ 该通道族一箱不闭成立（数值判定：点值精确、Hessian 范围为 46,656 网格+150k 采样；翻转需 err 降 ~74%，非采样误差可及；非内核证书）。**不覆盖** sign-aware 二次型包络/高阶/单调性等其它 sound 表示（未测，不得外推）。我方 kit 一箱另因 sqrt 跨负 + atn |arg|≤1 断言在构建期失败。
  ③ **卡 ERRATA 2（C549「1 cell」作废）**：`azure/ineqs.txt`（23,237 行）= **prep 子例注册表**（每行 `(prep-<id>,<k>)` + 域表达式含 bisect/frac），C549 恰 1 行全盒无二分——prep 行数不是证书叶数；`verify_ineq0`（`m_verifier_main.hl:524-596`）验证时**重跑** `Informal_search.construct_certificate`（max_depth=200、max_width=1e-10）+ `m_verify_list`；`FormalVerifier.tex:412` 行 `5490182221 & 4 & 1726 & 1533` 列 = id/precision/total/formal（pp=4；1533 s formal，小 case 0.05–0.9 s ⇒ 必为大树）；**HOL 真实叶数未在归档日志打印 = UNRESOLVED**（1,726 s 本身仍正确）。上一轮「4 cells→1 cell」修正只改了数字、没改「一箱」判读，本轮一并作废。
  ④ **我方忠实搜索新口径**：M10 均值判叶 + M19 最宽维二分（kit 通道语义，2^-256 精确有理）全盒 **1,753 叶**闭合（深 34，帽 64，叶上界 [−0.689,−9.90e−5]）；旧 G3 管线 212,798 叶 ⇒ **121.4×**；卡投影 1–10³ 实测 1,753（略超上沿）。角叶（含 sup 点）box = x1,x4∈[6.313675,6.3504]、x2,x3∈[4,4.036725]、x5,x6∈[4,4.07345]、upper −9.897e−5，内核证书 PASS（标准三）；成本 75.88 s / 485.75 CPU·s / 7.42 GB vs HOL 整 case 1,726 s（单叶 vs 整 case，STRUCTURAL-DIFF 已标）。
  ⑤ **WKGUESB case-140 = PAUSE_COST**（§7.2：不判数学）：根盒 4 条 sqrt 析取上界全正；f_gamma 构建期败于 kit `atnUnaryBox` |arg|≤1（膨胀通道 [−3.543,4.071]，真值 |·|≤0.88）；帽 64 / ~20 min 止损时 **3,125 盒未闭**（x2≈x3 对角区 sqrt 差通道）；消除三件 = atn |t|>1 盒变体 / 对角通道紧化 / 更深预算；未做 Lean 发射。WKGUESB 仍 OVER-BAND，本判否不触及原命题。
  ⑥ **卡状态**：C549 带宽判词需按新轴重判（HOL 叶数 UNRESOLVED）；新卡前不得引用 OVER-BAND 或 WITHIN-BAND 任何一侧。
- **2026-11-30（`nli-debt-atlas-w1` 收线 + 落库：机读债图 `scripts/nli_debt_atlas.py` + `docs/nli-debt-atlas.tsv`，491 自检刹车）**：
  ① **复核（编排者亲验）**：快照 15 文件 SHA 全 OK、0 symlink；patch 3 文件 +1,318 行、`git apply --check` PASS；应用后 `python3 scripts/nli_debt_atlas.py --check` rc=0（`stubs: Nli.lean 461 + KcSplit 30 = 491 == pq 491`、`split_map: 496 = 445 open + 51 closed`、`atlas rows: 491`）。脚本纯标准库、`--check` 零写入。
  ② **产物**：默认 TSV 491 open 行；`--include-closed` 542 行（491 open + 51 closed，证据在快照 `nli-debt-atlas-full.tsv`）。`engine_tag` 分布：CORNER-TABLE 184 / LP-GATED 156 / FARM-EMIT 85 / CERTTM2-ENGINE 30 / ENGINE-LEAF 19 / ZTGIJCF4-KIT 10 / VACUOUS-IDS 3 / KC-GEOM-BRIDGE 2 / GLUE-CANDIDATE 1 / MATH-REDUCE 1 / UNKNOWN 0。
  ③ **口径发现（文件头已补注）**：pq 491 = 37 rest + 4 Tsk + **4 直挂 + 1 hLP** + 445 子债；桩台账 491 = 37 rest + 4 Tsk + **5 `*Ids` 桩** + 445 子债。总额同、成员不同（4 直挂由 `*Ids`/子债装配、hLP 为 `:= by sorry`，均非 `:= sorry` 桩）——**两种分解不可互换**。
  ④ **刹车**：pq 491→490 或已闭清单 51→50 均 rc=1、打印差值、不写目标文件（车道实测）。
- **2026-11-30（`kc-geom-bridge-map-w1` 收线：Kc 四件几何桥降级为「接线 + 2 小引理移植」；Kc 30 债重估 ≈1,000–1,550 行 [EST]，主阻塞在证书层）**：
  ① **复核（编排者亲验）**：快照 MAP.md（489 行）/EVIDENCE.tsv（78 证据行）SHA OK、0 symlink；零 Lean、主仓 tracked 零改动（HEAD `d1ebd2f9`）。抽验 6 个 FQN 行号全对（`wk_azimDart_eq_dihV` `Part01:1829`、`DIHV_EQ_DIH_Y_4PT_B` `LocalAuto38Bridge:604`、`coplanar_delta_y_zero_p18` `LocalAuto21:235`、`DELTA_Y_POS_4POINTS` `LocalAuto38:1390`、`dih_y_mono_p22` `LocalAuto22:5415`、`properties_fully_surrounded` `Planarity:2437`）；3 个待移植名（`delta_x_pos` / `fully_surrounded_diag_not_in_dart` / `sigma_fan_not_fixed`）确不在树；`nliLp_2570626711 := sorry` 于 `Nli.lean:4408`、`lpIneqStatement_123` 于 `LpIneqProps:1424` 确认。
  ② **判词：「按名字零命中 ≠ 语义缺失」**。四件中 I/III/IV = ≤3 步已证引理组合（I = `wk_azimDart_eq_dihV` + `DIHV_EQ_DIH_Y_4PT_B`；III = `properties_fully_surrounded` + `coplanar_delta_y_zero_p18` + `DELTA_Y_POS_4POINTS`；IV = `lpIneqStatement_123` + `dih_y_mono_p22` + `delta_x_pos` 移植）；II 的 6 条子合取 5 条直接命中，仅剩 `2h0 ≤ y4` 需移植 `fully_surrounded_diag_not_in_dart` + `sigma_fan_not_fixed`（≈50–120 行；底层 `card_orbit_le`/`PROPERTIES_TRIANGLE_FAN`/`yk_invFunFFanPairExt_apply`/`p6g_fullySurrounded_conforming` 全在库，同型 `yk10_diag` 已于 `Part02:4441` 证过）。**`kcblrqc-slice1-w1` 的「补桥 = sigma_fan/Cayley–Menger 多车道形式化」对四件本身不成立（ERRATA 已回写 §1 该行）**。
  ③ **重估**：几何桥（G1–G7）≈**160–345 行 [EST]**（真新数学仅 G2+G7 ≈100–200，余为接线）；Kc 非几何 27 条 ≈**700–1,150 行 [EST]**（`lp_data` 20 条事实的线性组合；`q3/q4` 的 `ineq119/120_tauVEF` 全库未命中需重装）⇒ **Kc 30 = 3 几何 azim 原子 + 27 非几何，总账 ≈1,000–1,550 行 [EST]**，不再是「多车道形式化」量级。**行数不是主阻塞**：3 几何原子与 27 非几何原子都依赖 **9–11 条机器不等式证书**的证明（`5735387903` 零证书 / `5490182221` 族已删 / `2570626711` 仅 p200 279/1,880,802 叶小样 / `4652969746` / `3296257235` 等），全部 `:= sorry`（LP 127 家族内）。
  ④ **同源性澄清**：`nliLp_2570626711` 同源只到件 IV 假设层（→ `CertifiedIneqHolds` → `lpIneqStatement_123` = `ineq.hl:1812-1823` 钉死盒）；件 I/II/III 与之无关，且闭合后仍缺 G7（`delta_x_pos`）才能接 `azimDart`。**证书层与几何桥互相独立**，不可互当借口。
  ⑤ UNRESOLVED 限定「当前树 `d1ebd2f9` / 仅语义文本核对」：未编译；G2 端口行数或升 150–250；`delta_x_pos` 在复用钉死盒证书路线下必需（改宽盒直接证书则 G7 可省但需新证书）；全盒重发 CPU 成本未实测（沿用 ≈10,800 CPU·h 级 [EST]）。
- **2026-11-30（LP 尺寸资产重钉 + 42-6D 口径澄清 + 三车道发车）**：
  ① **LP 未应用资产（防再错）**：`lp-packed-single-leaf-w2`（2026-11-19）b2 单叶 **395,784 B vs A0 19,404,032 B = 2.04% / 49.0×**（两轮独立验收 bounded GO、字段/公理逐字节同、0 新公理、wall 1.055–1.213×；**不车队化**）⇒ 42,889 bound 叶磁盘 ≈**17 GB**（非 987 GB / 1.2 TB）。**仍未应用**：b2 车队化/量产化（2–4 周）+ 覆盖桥 2,500–5,000 行 + 193 模块池恢复（重编 4–6 h）+ 真实门槛 **750–1,250 CPU·h / 2 车道 16–26 天**。资产快照 `lp-packed-single-leaf-w2`（`gen_arm2.py`、`b2/`）。**纪律：此后任何 LP 排产引用磁盘必须写 ≈17 GB 口径**；campaign §1.7 hLP 附注 / §1.29 及本文件两处旧文已同批勘误。
  ② **42-6D 口径澄清**：「42/47 是 6D」= **2026-11-29 `nli-checker-census-w1` 的 top-level 债务表普查**（47 = 46 `nli*` + 1 hLP）。今天 491 = **46 top-level + 445 具名子债**——拆分不改底层 ineq 对象的维度，故 42 个 top-level 6D 家族仍成立；但**叶级载荷远大于 42**：Tsk 一族即 6,612 叶、Ox 一家 184 γ4、T11 一族 104 条。445 子债构成：**318 条在 6D 家族内**（184 Ox γ4 + 104 T11 + 30 Kc）+ **127 条走 LP 管线**。P3 的「42 族逐族 1-cell pilot」是**族级指南针**，不是 42 个 1-cell 即完工。
  ③ **三车道发车（用户批「发」）**：`kc-geom-bridge-map-w1`（零 Lean：四 HOL 引理 ↔ Text 语义级映射，判 Kc 是接线还是多车道形式化）；`wt0w-f263-fix-w1`（Lean：613 f263 leaf 深度墙的生成器侧整文件重生成，双工具链闸，触碰已落 wt0 源——最高谨慎）；`nli-debt-atlas-w1`（零 Lean：`scripts/nli_debt_atlas.py` + `docs/nli-debt-atlas.tsv`，491 自检刹车）。已发消息。
  ④ 在飞：7 车道概念（kc-map / wt0w / atlas + unitprice / S1 / shard-precompile / mv2-pilot），lean 槽 3 路排队。
- **2026-11-30（`nli-436-nontsk-migrate-w1` 收线 PARTIAL + CQITNPEA 端口落库 `2627fd51` + 258 olean 回灌）**：
  ① **复核与回灌（编排者亲验）**：快照 627 文件 SHA 626/626、0 symlink；`olean_manifest.tsv` 3,169 行（258 NEW + 2,911 REUSED + 0 UPDATED）→ **主 4.36 池按 manifest 补齐全部缺失项**（Banks 35 个 olean 就位，含车道早期阶段 REUSED 件）。**亲验 Nli.lean @4.36 阻塞面 = 仅剩 `BankWt0W`**（Tsk Close 出范围），与车道报告一致。
  ② **banks 14/14 重编 olean 与原池逐字节相同（UPDATED=0）**——4.36 源级干净、零 proof 改动；第 15 件 `PackIneqTskXLLIPLSClose` import Tsk 族（用户排除范围）scoped UNRESOLVED。NonTskGate 三探针全标准三。
  ③ **CQITNPEA 端口落库 `2627fd51`**：2 处 `by decide` → `decide +kernel`（4.36 elaboration 深度；陈述/数据零改动）。**双工具链闸（编排者亲验）**：4.32 rc=0/0 error、`_pos` 标准三、**根面 589 `b2b6ebff…` 逐字节不变**；4.36 rc=0/0 error、同定理标准三（olean 已回灌）。`decide +kernel` 语法在 4.32 编译模块有先例（TopReplayHexShardS030 等）。
  ④ **最后一个非 Tsk blocker = Wt0W f263 深度墙（UNRESOLVED 待批）**：33 个生成 `*Passes*.lean` 的 613 个 `P<k>leaf`（f263 形）默认深度全挂，同文件 `P<k>pass`（`@checkNLI2_sound`）与 `decide +kernel` 全过；5 种 proof-only 写法全败（4.36 拒绝 theorem 设 reducibility）。**修法在生成器**（`@[irreducible] def` 或取消 f263 形 leaf）——但会触碰已落库 wt0 模块（双工具链共享源、4.32 验收链上游），**待用户批**；`maxRecDepth` 未动。
  ⑤ **会计口径更新**：「≈100 h 非 Tsk 墙」撤回（precompile 13.889× ⇒ shard ≈4–8 h + `f1702294` 后 Graphs 出 NEED 集）；396 非 Tsk = 302 已建 + 93 Graphs（辅助、不再阻塞）+ 1 Tsk Close。
- **2026-11-30（用户三裁决：单价探针发 + S1 发 + gamma23 Phase 1 落库）**：
  ① **`s2-unitprice-probe-w1` 发车**（前置第 8 条：1 个中位 tree-cell 的 R2 核内 decide 实测，钉 ±2×；不可行形态如实收线也是决定性信息）。已发消息。
  ② **`tsk-s1-close-w1` 发车**（S1 点对偶 soundness 闭包，680–960 行，m2b WORKORDER T0/T1a/T1b；陈述冻结、新增引理入 DELIVERY 表；§8 HOL 对照）。已发消息。
  ③ **gamma23 Phase 1 + 前置落库 `cba1c50d`**（用户批「落」；五模块依赖前车道未落的 Atn2Kit/Cell3/Pocket，一并落共 8 文件）。闸：8 文件依赖序 4.36 岛 rc=0/0 error/0 sorry 警告；**编排者亲跑 60 定理 + textCapstone 探针：0 error/0 sorryAx、全标准三**；textCapstone 不变；零 maxopt。叶子 L1/L2 仍待裁（本批不含叶子闭包；编排者意见 = L2）。
  ④ 在飞 lean 车道 6（banks / precompile-shard / mv2-pilot / unitprice / S1 / gamma23 已收），3 槽排队。
- **2026-11-30（`gamma23-quartic-w1` 收线：逐槽路线 NO-GO（方法钉死）+ Phase 1 资产 + ERRATA×4；叶子 L1/L2 与落库待用户裁）**：
  ① **复核**：快照 SHA 79/79、0 symlink；patch（含前车道 3 前置）与 patch-own（5 模块）对当前 HEAD apply 均 PASS、纯新增；20 条审计声明全标准三（车道模块级审计，编排者亲跑在落库闸补）。
  ② **NO-GO 钉死方法**：独立逐槽包络装配（含一元四次极值）在不细分前提下于 Gate 盒窗口不可行（m=1 ≤−0.48 / m=0 ≤−1.78 vs 需 >+0.0094）；损失源 = 槽相关性被装配丢弃（a1/a3 可行 sup 2.19–2.92 vs 极小点 π/2，占 85%）。工单前提经精确有理 Bernstein 证书反而加强（12 槽全单调）。sub=8 仍 −1.30，更细未测。
  ③ **ERRATA×4**（前车道）：叶余量 ≤0.0024 非 0.0135；槽全单调（前报非单调）；`pocket_g23_of_data` 57% y1 范围前提矛盾（已补 m=0 孪生）；Gate 盒不在 D6>0（需证明）。gamma23-solidangle 行已同批更新。
  ④ **叶子决策待裁**：(L1) 旧叶余量 0.0024 下确界 UNRESOLVED vs (L2) 真口袋叶余量 0.0217（cover 充分，PocketIface 已实现）。编排者意见：**取 L2 + 落库 Phase 1 五模块**（纯新增标准三、PocketIface 即 L2 形态、旧叶路线已死无保留价值）。
- **2026-11-30（用户四裁决落执行）**：
  ① **AGENTS §4 新增 ②c**（用户令「precompileModules 事情记录到 AGENTS.md，搞错很多次了」）：shard 重建/迁移必须走 precompile 口径（13.889× 实测、580/580 7.184 h、4.36 pilot 12.97× GO；裸岛无此收益；禁无口径估 100 h 级；`TopReplayPentShardS013` 25.77 GB 例外须单独窗口）。
  ② **4.36 非 Tsk 继续（实建 15 banks）**：mandate 已发 `nli-436-nontsk-migrate-w1`（含剥离事实 `f1702294` + 15 模块清单 10,380 行 + 「≈100 h 墙」表述 ERRATA，防重做搞错）。已发消息。
  ③ **shard precompile 路复活**：`shard-precompile-436-w2` 发车（87 R shard、复用 `lean436-precompile-w1` harness、禁碰 `TopReplayPentShardS013`）。已发消息。
  ④ **hol-search 一箱试点**：`mv2-onebox-pilot-w1` 发车（C549 整域一箱 + WKGUESB 最宽叶；卡即验收点；缺口件 = 均值形式精确二阶误差项）。已发消息。
  ⑤ **Tsk 终决待用户批编排者意见**（S1 发 + 单价探针先发、量产按档 ii 先行不等 R2、R2 升级看探针结果）——未派发。
  ⑥ 在飞 lean 车道 4（banks / precompile-shard / mv2-pilot / gamma23），3 槽信号量排队。
- **2026-11-30（用户问「precompile 对 Graphs 特别有用」+「NLI 锥暂剥 Graphs」：ERRATA + 剥离落库 `f1702294` + 4.36 缺口重定界）**：
  ① **precompile ERRATA（纠编排者上轮口头错答）**：`QuadR.K000–K079` **就是** CertShards 那 580 olean 本身（同一批）。仓库实测记录：`precompileModules`+`--load-dynlib` 在这些 shard 上 **13.889×**（三族 **580/580、7.184 h**，2026-11-22/23 Phase D PASS；`Hex.K008` 606.00→**46.74 s** 12.97×、`HexR.K001` 2,216.29→**170.97 s** 12.96×；4.36 pilot `lean436-precompile-w1` 同 12.97× 判 GO）。**是 2026-11-27 用户裁决「停掉 4.36 precompile / Tsk replay，直接升级 4.36」（`MIGRATION-436.md:5`）搁置的**，故当前 4.36 池未接入、车道量到的是裸岛成本。**⇒ 平台决定口径修正：87 R shard 的 4.36 重建 ≈4–8 h（precompile 路），不是 ≈54–109 h（裸岛）；`TopReplayPentShardS013` 25.77 GB 窗口问题仍在。** 编排者上轮「precompile 救不了（指令画像 1.7e10 instr/s）」的推断忽略 per-process 原生编译摊销——实测 13× 即该摊销量，勘误入档。
  ② **NLI 锥剥离落库 `f1702294`**（用户指令「就像 Text 剥离 NLI」）：取证 shard 唯一消费者 = `CertHex/CertQuad/CertPent` → `TameClassification` → 仅被 `Kepler/Graphs.lean` 聚合 import；Nli.lean 对 `Kepler.Graphs.*` 限定引用 = **0**（几何名全在 Text），`GoodListDefs` 只 import 具体子模块 ⇒ 聚合 import 为悬挂边，删除。闸：4.32 岛 rc=0/0 error/警告 461 不变、回灌 Nli→Assembly→Final rc=0、T11 五件标准三、根面 589 `b2b6ebff…` 逐字节不变。
  ③ **4.36 NLI 缺口重定界**：剥离后 4.36 编译 Nli.lean 的阻塞从「87 shard + 6」变为 **15 个 `Nli.Banks.*` 模块（10,380 行；2/17 已在 4.36）**——不含 Graphs、不含 Tsk。**非 Tsk NLI 锥 4.36 的真实剩余 = 建 15 个 banks + 若干依赖，量级为小时级（待实测），与 shard 重放解耦。**
- **2026-11-30（E1 重发射落库 `d9db52d0` + `hol-search-recon-w1` 收线）**：
  ① **E1 重发射（nli6d-repr 收线审计驱动）**：车道 `LANDING_NOTE` 纠编排者取证——`Cert6Defs` 并非零 tag-7（位置参数构造子致 grep 失察；`ctrlCert` 6 + `termCert` 1 + `fctrl229` 6），**8 个 jet 字面量在树内为错值**（termCert 根 + ChainData264 h2/h8–h13；g/e 通道 84/86 分子异、值通道同）；可靠性结论不变（无定理为假：inv 由 dInv 自算，错值仅被 termCheck 宽裕终端容忍）。应用 `reemit.diff`（2 文件 8 行）后全量重闸：41 文件 rc=0、**53 探针 0 error/0 sorryAx**（42 `[propext]` 含修正数据上的 `check264Acc`/`termCheck`/`mChainPre1`，`chainRootEq264` `[propext, Quot.sound]` 与车道预期一致，10 标准三）；`textCapstone` 不变。附带记账：Step-5 链路线死路（`link264_1` 内核判 false）⇒ 保留但已被 Acc 路线重覆盖；`cert6.py` 第二处不忠实（nth_tail 越界语义）UNRESOLVED；`chain6.py/seg6.py` 不在树内 UNRESOLVED。
  ② **`hol-search-recon-w1` 收线（方向 1）**：22 机制全带 file:line；HOL 压叶 = 陈述层除维 + 域层自适应二分/非中心切 + **叶层均值形式 + 精确二阶误差项**（C549 整域一箱闭合）；**生产证书 mono 零使用**。四族卡片：C549 1 cell（ERRATA：「4 cells」系 pp 精度参数列误读，已回写；**ERRATA 2（2026-11-30 `mv2-onebox-pilot-w1`）：「1 cell」亦作废——prep 注册表误读，HOL 验证时重跑搜索，叶数 UNRESOLVED；我方忠实搜索 1,753 叶，见本文件 §8 新条**）；WKGUESB 叶轴 427×/D5 4.07×（256.8 h 出处 UNRESOLVED）；LP 结构性不可比；Tsk 时间轴 WITHIN-BAND。试点建议 = order-2 centered 均值形式一箱（C549 全域 + WKGUESB 最宽叶）；我方缺口 3 件（均值形式精确二阶误差项 / 内核 mono-corner / quad 三件）。
  ③ **`tsk-s2-study-w1` 正式收线**（SHA 36/36）：J5 按「进程退出 0 行、不重启」记账；新硬事实 = **根盒 AD 恰 64/199 D2-NONE 且松表方向反 ⇒ S2 无全核内闭合形态**（已喂 `s2-valid-design-w1`）；D1 = 0.874× PARITY。
- **2026-11-30（用户战略裁决：方向 1、2 两条研究发；Tsk 先做方向 2）**：
  ① **用户裁决**（对编排者六方向战略分析的批复）：方向 1（搜索侧保真移植侦察）与方向 2（S2 二阶证书 kit 设计研究）发车；Tsk 岔路 = 先做方向 2（S2 设计研究），T1（S1 闭包）与 Design P 量产**均暂缓**，straddle 维持保守（C2 不单独建，等 S2 研究结论同判）。方向 3（统一语义桥）排队等方向 1；方向 4（空洞审计）/方向 5（平台决定）/方向 6（机读债图）待后续裁决；C549 原样重发、LP 794.8 CPU·h 裁决、J5 thin 分裂均暂缓。
  ② **`hol-search-recon-w1` 发车**（零 Lean 只读原版；hol-parity-analyst）：HOL 降维机制考古 + 四族 PARITY CARD（C549/WKGUESB/LP/Tsk）+ 叶数对齐可行性（试点族 ≤3× HOL 叶数研究级闸）。已发消息。
  ③ **`s2-valid-design-w1` 发车**（零 Lean 或只读探针）：`CurvTab.Valid` discharge ≥3 路线设计（AccKit 核内化 / 分 shard 层级 / Bernstein / checkNLI6 oracle），GO 判据 = 全族无条件闭合 ≤3× HOL。已发消息。
  ④ 在飞 5 车道概念（gamma23 续作 / nli-436-nontsk-migrate / tsk-s2-study 收尾附记 / 两新研究），Lean 并发 ≤3。
- **2026-11-30（用户批「批」：6D 三批落地波 批1+批2 落库）**：
  ① **批 1 `ed756f2c`**（纯新增 27 文件 4,971 行）：根级前置 `CellSound.lean`（82 行）+ `Wt0MatanData.lean`（216 行 dmatan 版，与已落库 Wt0W/ 525 行 wform 版并存不同名；两份重编 olean 与 `nli436-base` 池**逐字节相同**）；lift Steps 1–3b 10 件；Step-4 15 件。**`Measure264Blocked.lean` 不落**（设计内负证据：源自述 not part of buildall、故意撞默认 maxRecDepth）。闸：27 文件岛编译全 rc=0；**11 条 soundness 全标准三**零 sorryAx（`checkNLI_sound`/`fold_sound`/`stdStep_sound`/`checkNLI6_sound`/`checkCell6_sound(_exists)`/`checkBox6_sound`/`CellSound.checkCell_sound(_exists)`/`stepMatan_soundN`/`dMatanOK_factsN`）；4.36 根面 `Kepler.Assembly.textCapstone` 标准三不变；禁造边 0、无 maxRecDepth/maxHeartbeats 抬升。
  ② **E1 影响面取证（编排者亲读 Sound.lean）**：`checkNLI` = `Fold (evalStep cert) nodes []` 取根 `dSlackOk`，每节点 jet 由 `evalStep` **从子节点重算**；tag 5（inv）走 `dInv cert.wq A`、**不读不比节点字面量**，只有 tag 7（literal）用 `nd.lit`；`Cert6Defs` **零 tag-7 节点**（literal 字段全 `dZeroJet 6` 占位）⇒ **E1 的错值只在 Python 模拟器侧，从未进入 Lean 数据**；Step-4/5 所有 `[propext]` 定理检查的是正确语义下的真命题，原样落库安全。E1 ERRATA 的作用 = 以后发射不再误判预算（D6 探针证伪模拟器等式 = checker 按设计工作）。
  ③ **批 2 `852f204d`**（纯新增 9 Lean + 3 Python）：Step-5 分段 fold 九件（Step-5 `Audit.lean` 与已落库 lift `Audit.lean` 同名异文 ⇒ 改名 **`AuditSeg.lean`**，无 importer）+ `pipeline/nli6d/{cert6,acc6,budget6}.py`（cert6 带 E1 ERRATA）。闸：9 文件依赖序编译全 rc=0；**15 条探针全绿**（`checkNLI6Seg_sound`/`checkNLI6Chain_sound`/`foldLinksB_sound`/`foldFullIsB_sound`/`foldFullB_sound` 标准三；`firstLink264`/`preCheck264_1/2`/`link264_3/4/5` `[propext]`）。
  ④ **批 3 `e1dc1891`**：Acc 7 件 + **整体迁移 `lean/Nli6d/` → `lean/Kepler/Text/TaylorSecond/NLI6/`**（41 文件 `git mv`、54 条 import 改写、全树零外部引用核实）+ 全量重编（旧 Nli6d olean 清除）。**路径坑（§7.1-19 复发）**：迁移后 `Kepler.*` 模块被 LEAN_PATH 首个含 `Kepler/` 的 entry（`nli436-base` 池）独占解析、找不到新 olean ⇒ 把该池 130 个 Kepler oleans 中主 4.36 池缺失的 **56 个回灌**（74 个重叠逐字节相同、零冲突、零 symlink），LEAN_PATH 改主池单路径。闸：**Acc 7 模块全定理公理审计 51 条零 sorryAx**（40 `[propext]` + 11 标准三；`check264Acc`/`check264AccRoot`/`leaf264acc`/`leaf229acc` 在内）；`textCapstone` 不变。**6D 三批波收口：NLI6 基座（Fin n checker + 3D/6D soundness + 分段/累加器双 checker + 证书数据 + 发射器）全数在库，41 条 6D 债的量产路由打通。**
- **2026-11-30（`tsk-s2-study-w1` 主体到件：Tsk 岔路决策门事实面齐；编排者独立复算核实）**：
  ① **复核**：`data/envelope_summary.csv` shard-env 169 表 **0 flip** / global-env **4,527 flip**（= 4,527/5,212 = 86.9%）；`straddle_decomp.csv` 1,400 行独立复算 **lb>0 = 1,066 / lb≤0 = 334**（落 26 shard；车道口径「30 个 all-straddle shard」为 all-straddle 计数、略异不影响结论）；镜像交叉核对 4 项逐位一致（车道自报）。J5 收线附记 + SHA256SUMS 待车道补（进程已退、`thin_split.csv` 0 行）。
  ② **判词**：S2 = **档(ii) per-shard 包络** GO（紧度损失 med 1.20× / max 1.69×，证书数据 33×↓，信任类不变）；档(i) 核内 checkD2 **NO-GO**（7.25–10.74× HOL）；档(iii) 全局界 **NO-GO**（86.9% 叶 lb≤0）。**straddle 1,400 全部 0 真 CROSS**（区间 + B&B + C2 三级梯子，C2 最小 margin 1.53e-3）⇒ 1,066 直算候选 + 334 thin 回落（21.17%→5.05%）。投影：现状 2.31× / import-min 1.78× [EST] / **C2 消除 1.37–1.66× [EST] WITHIN-BAND**。Design P = **GO-CONDITIONAL**（七前提）。J5 thin 分裂：单叶试点二级细分 0 闭合（fy 下探吃收益）⇒ 倾向不可行，消除计划不依赖。
  ③ **待用户裁决**（Tsk 岔路）：straddle 走 **a 保守**（不做 C2，2.31× / import-min 后 1.78×）或 **b 消除**（C2 DEF-FIX 车道，1.37–1.66×）；以及 T1（S1 闭包 680–960 行）是否发。
- **2026-11-30（`terminalv11-close-w1` 收线+落库 `c25ef645`：5/5 CLOSED，SORRIED 496→491）**：
  ① **复核与闸（编排者亲验）**：快照 SHA 全 OK、0 symlink；patch −5 行恰为五条目标 `:= sorry`、+353 行零禁词；岛 rc=0/0 error/**警告 461**（编排者复编同值）；亲跑 6 行探针：5 条全标准三、前台 T11 唯一 sorryAx（104 未闭传导）；回灌 Nli→Assembly→Final rc=0；根面 589 sha `b2b6ebff…` 不变。
  ② **车道关键自查（登记册候选）**：首版 stale-base patch 以工单基线 `088cc10c` 为 a 侧，主仓中途落库 `6ed400a5` 后 `apply --check` 仍 PASS 但内容会**静默回退 46 条 ox3q1h 真证为 sorry**——车道废弃首版重拼至当前面。新雷区候选：「apply --check PASS ≠ 无回归；patch a 侧基线落后于 HEAD 且触碰同文件时必须 splice 重拼 + diff 内容级复核」。
  ③ **两处披露偏离**：+2 行 import（证书顶模块在库、活锥内原零 importer）；+3 行 `set_option maxHeartbeats 1000000 in`（4.32 本机 200k 默认心跳 deterministic timeout，legacy 原文件同款；kernel 验证不受影响）。记账链 46→542→496→**491**（445 未闭子债 = 184 Ox γ4 + 127 LP + 104 T11 + 30 Kc；已真证 51）。
- **2026-11-30（`nli6d-repr-w1` GATE PASS：6D 岔路闭合——三杠杆全不需要、big264Cert 默认限额全 decide；未落库）**：
  ① **复核**：快照 167 文件 SHA 全验、0 symlink；patch 纯新增 7 文件（`lean/Nli6d/Acc*`，相对 `c1b0210d`），当前 HEAD apply PASS；主仓 tracked 零改动；4.36 工具链、guard 全程、0 禁造边。
  ② **判词**：章程预判被 Phase-0 预算表推翻——`dInv`/`dSqrt`/`dMatan`/`dSub`/sum-`dAdd` 单 op 全部单独 decide（探针 D6–D10 全 `[propext]`）；Step-5 记录的 per-op 失败 = **E1 模拟器 `invFirst/invSecond` 语义错**（决定性，内核交叉核查证伪；含 Step-5 `h2`/`h13` 根在内所有 inv 发射字面量为错值，已修+重发射）+ **E2 压缩链 `idxGetG` 截断**；**真墙 = 累加器表示 O(k²)**（边界 ≈60–89 cells/decide），修复 `foldTopIsB`（全字面量累加器 + 只比新顶部 cells）信任类零让步；**`AccCheck264` 一发 decide 43.7 s/13.5 GB、19 定理全 `[propext]`**；`AccKit` 7 条 soundness 标准三零 sorryAx；229 acc 合成 33.1 s = 2.1× 一步式 WITHIN-BAND。
  ③ **未落库**：7 文件 import 未落库 Step-4/5 模块（`Cert6Defs`/`SegKit`/`CellSound`），单落不可编译；编排者建议**三批落地波**（Step-4 16 件 → Step-5 9 件 + `cert6.py` ERRATA → repr 7 件 + 路径迁 `Kepler/Text/TaylorSecond/NLI6/`，全纯新增），**待用户批**。
  ④ campaign Step-5 段 ERRATA 已入档。
- **2026-11-30（`ox3q1h-linarith-w1` 收线+落库 `6ed400a5`：46/46 CLOSED，SORRIED 542→496）**：
  ① **复核与闸（编排者亲验）**：快照 SHA 15/15、0 symlink；patch −46 行全为 `sorry` 尾、+322 行零 `sorry|axiom|native_decide|admit`；岛编译 rc=0/0 error/**警告 466**（编排者复编同值）；编排者亲跑 47 行探针：46 条全 `[propext, Classical.choice, Quot.sound]`，唯一 sorryAx 行 = 前台 `nliOx3q1h`（184 γ4 未闭传导）；回灌主池 Nli→Assembly→Final 全 rc=0；根面 589 sha `b2b6ebff…` 不变。
  ② **方法（资产复用零新数学）**：树内已有真资产 `Ox3q1hLin46.lean`（ox3q1h-nogate-w1 落库，tracked；只被 `lean/legacy/` 引用、不在闭包内 ⇒ 不能引名也不许加 import）46 条陈述与目标逐字同一（仅外层括号差，46/46 程序化核验）；配方内联（`nb17_hminus_bounds` + π d20 紧夹逼 + `h0`/`hplus` rfl + linarith）。
  ③ **工单括注勘误**：警告 466 = Nli.lean 单文件 512−46；工单误写「542−46」（两文件总账口径），给定值本身正确。SORRIED 记账链 46→542→**496**（37 rest + 4 tsk + 4 直挂 + 450 未闭子债 + 1 hLP；文件口径 466+30）。
- **2026-11-30（`kcblrqc-slice1-w1` 收线：UNRESOLVED 停手 + 接口注记勘误）**：
  ① **复核**：快照 SHA 17/17、0 symlink；主仓 tracked 零改动（无 patch，不存在假关闭）；岛基线编译 rc=0 / 0 error / 30 条 sorry 警告；冻结与红线自查 PASS（池复制式排除 shadow 外指 symlink、无 `lake build`、无 `exec`）。
  ② **判词**：`nliKcblrqcAzimNontri`（`2570626711`）不能由幸存 legacy 证书闭合——差异 1 = `C2570626711p200` 是 **279 叶角子盒小样**（`0588df21f`「全量 1,880,802 叶——只做小样」）非全案盒覆盖；差异 2 = 前台体几何层陈述、HOL 桥四件全零命中。**切片①从「可闭项」除名**；SORRIED 542 不变；连带 `nliLp_2570626711` 同卡。
  ③ **勘误落地**：`NliKcblrqcSplit.lean` 接口注记 comment-only 修正（编排者链复编 KcSplit→Nli→Assembly→Final 全 rc=0、根面 589 sha `b2b6ebff…` 同哈希）；pq §1 / campaign §1.28 同波修正。
  ④ **排产移交**：闭合需「全量重发（农场级 [EST]，对齐 RECON §2.2 G1 口径 1.88M 叶）」或「区域结构化 + 几何桥新数学」，均超单车道权限，与 LP 127 切片②③④ 同等 F4 资源裁决位。
- **2026-11-30（`direct-split-w1` 落库 `088cc10c` + 三件可闭项解封发车）**：
  ① **复核与闸（编排者亲验）**：快照 SHA 43/43、0 symlink；patch −4 行恰为四前台 `:= sorry`、前台陈述单行逐字冻结、+498 `:= sorry`（496 子债 + 2 处与警告口径对账见 SORRIED_ACCOUNTING）；编排者亲跑前台四债 `#print axioms`：主池（拆前）/ lane 池（拆后）逐字节相同；回灌主池 KcSplit→Nli→Assembly→Final 全 rc=0（首跑 nli rc=1 系编排者脚本顺序错——先编后拷，非代码问题）；根面探针 589 行 sha `b2b6ebff…` 与基线/wt0/import-min 一致。
  ② **记账**：锥传导 46→**542**、文件直挂 50→**542**（512+30 编译器警告精确吻合）；Kc 拆 30 非 28（AzimTri Lo/Hi 两证书件、5735387903 与 5490182221 各一），= recon 估 541 差 1 的来源；文件/锥两口径数值巧合相等但构成不同（文件含 5 条锥外 Ids 骨架、锥含 hLP）。
  ③ **解封发车（用户已批「拆完立即解封三件可闭项：好」）**：`ox3q1h-linarith-w1`（46 条 n0 列）/ `terminalv11-close-w1`（3 MATH-REDUCE + 2 GLUE）/ `kcblrqc-slice1-w1`（2570626711 legacy 证书接线，原子留无盾模块硬约束），全 4.32.2 ≤1 Lean、已发消息。UNRESOLVED 移交：Kc 27 条行级原子 ↔ 25 条 registry id 对位（RECON §8）。
  ④ **在飞 7 车道**（nli6d-repr / gamma23-quartic / nli-436-nontsk-migrate / tsk-s2-study 零 Lean + 3 新收尾），Lean 并发 ≤3 走护栏信号量。
- **2026-11-30（用户批：四直挂全拆 + 三件可闭项解封 + T0 Tsk S2 研究；两车道发车）**：
  ① **`direct-split-w1`**（≤1 Lean；4.32.2；`/tmp`；快照）：四直挂债拆 per-id/per-fact（Kcblrqc 28 / Ox3q1h 230 / TerminalV11 100+9 / LpIneqs 127）；前台陈述冻结、子债禁 `True` 占位；闸 = Nli.lean 4.32 岛 + 根面 589 形状不变；SORRIED 记账显式。**落库后**编排者发三件可闭项收尾车道（Ox3q1h 46 linarith / TerminalV11 3 MATH + 2 粘合 / Kcblrqc 切片①）。
  ② **`tsk-s2-study-w1`**（零 Lean；快照）：S2 三档定量对比（逐叶 / per-shard 包络 / 全局界；K/straddle/CPU·h）+ straddle 1,400 叶拆解 + S2 证书形式推荐 + Design P 量产 GO/NO-GO 前提。**这是 Tsk 岔路（Design P 量产 vs M1 P3 维持）的决策门**；T1（S1 闭包）未批，等 T0 结果。
  ③ **并发**：在飞 6 车道概念（non-Tsk / nli6d-repr / gamma23-quartic / direct-split / tsk-s2-study 零 Lean），Lean ≤3。
- **2026-11-30（`c549-kcblrqc-recon-w1` 收线：C549 资产已删勘误 + 拆债建议 46→541）**：
  ① **复核**：快照 3 文件 SHA 全验/0 symlink；关键断言编排者抽查——删除 commit `47f67379`（2026-11-20，用户批「把握大的话删了吧」，11,916 文件/7.92M 行）、`Nli.lean:1759` stale 注记、`5735387903` 全库无证书（仅注释/清单引用）。
  ② **四直挂拆债记账**（非 SF，T1 展开波先例）：Kcblrqc +28（46→**75**）；四条全拆细粒度 46→**541**；验收语言只看根面公理集 ⇒ 拆债对验收式零影响。立即可闭三件：Ox3q1h 46 linarith / TerminalV11 3 MATH / Kcblrqc 切片①。
  ③ **C549 处置建议**：不建议原样恢复（最优 529 CPU·h 是 fallback 且证书已删需重烤+SF-42 尾波）；两条 azim ineq 挂 Route B dih 族第一批（cover 规模 pilot 先行）；LP 127+切片②③④ 等 F4 资源裁决。
  ④ **勘误入账**：`Nli.lean:1759` 注记 comment-only 修正（4.32 岛复编 rc=0/0 error）+ campaign §1.8 / trust-base ERRATA。
- **2026-11-30（`import-min-land-w1` 收线 PASS（scoped）→ 编排者落库 `ba840736`）**：
  ① **验证**：21/21 Base + 10/10 共享库 + 7/7 Tsk 链 rc=0；15 direct = 9 PASS + 6 NOT-VERIFIED（重型家族/既有缺陷，**0 import 回归**）；umbrella fallback 用量 0；4.32 四名核对 + **实编 4.32.2 PASS**；3-slot pilot **20.55 GB ≤24** / 1.41× 2-slot 吞吐 / pressure 1。
  ② **落库**：patch（与 `import-min-w1` 逐字节同 sha256 `90c0c5d3…`）apply + commit **`ba840736`**（`Basic.lean` 1 行 + `TskPrelude.lean` 11 行）；编排者抽编 `Kepler.Assembly.IneqPilot`（主仓源、lite 树）3.84 s、标准三。6 NOT-VERIFIED（Assembly/Nli 闭包、TskXLLIPLSClose、BiefjhuClose、ZTGTrioSignsCert、Gamma4SignAtomEval）的重编归入未来 Tsk/4.36 迁移时点。
- **2026-11-30（用户三连批：γ23 一元四次 / C549 recon / 6D 表示层 DEF-FIX；三车道发车）**：
  ① **`gamma23-quartic-w1`**（≤1 Lean；4.36；`/tmp`；快照）：修正叶 `pocketG23` 的每槽一元四次极值路线；Phase 0 数值预算表 → 引理 + 有理数据 → 决定性实例化。
  ② **`c549-kcblrqc-recon-w1`**（零 Lean；快照）：`KcblrqcIneqDef` 内容清单 + 28 G4 接线 + C549 资产盘点 + 路线 A/B/C 对比（含 SORRIED 记账影响与缺 features 清单）。
  ③ **`nli6d-repr-w1`**（≤1 Lean；4.36；`/tmp`；快照）：6D 表示层 DEF-FIX 立案 `docs/def-fix-charters/nli6d-repr/CHARTER.md`；三杠杆（tag-7 literal hand-off / 无除法一元数据 / balanced terminal）；决定性闸 = big264Cert 默认限额全 decide；解锁 41 条 6D 债批量。
  ④ **并发**：6 车道概念在飞（non-Tsk / import-min-land / γ23 / C549 recon / nli6d-repr + 已收线各条），但 **Lean ≤3**（recon 零 Lean；guard 3 槽）。
- **2026-11-30（`6d-segmented-fold-w1` 收线：PARTIAL——Phase 1 完整；Step 4 墙表征修正；open 是逐 op 而非分段）**：
  ① **回执/复核**：快照 `~/c17_backup/lane_snapshots/6d-segmented-fold-w1/`（155 文件 + `SHA256SUMS`，SHA 全验、0 symlink；主仓 `git status` 0 @`c1b0210d`）；patch 9 文件（`lean/Nli6d/*`）`git apply --check` PASS。编排者独立复编 `SegKit` 3.59 s / `SegChain` 3.69 / `p7_fold_take` **13.35 s（take 240 默认限额 decide）** / `ChainCheck264` **40.07 s / 9.41 GB**；`checkNLI6Seg_sound`/`checkNLI6Chain_sound` **标准三**（probe）；六链定理 `[propext]`；全源 `maxRecDepth`/`maxHeartbeats` = 0。
  ② **表征修正**：Step 4 的「264 撞 `maxRecDepth`（229 过）」错误归因——fold 本身不是墙；墙 = **jet 数据 force**（`dVB`/`dPB`/`dErr` 沿数据链嵌套；预算 ≈60 mul 链积 / ≈11 sum 加法）。
  ③ **open/下一步**：`dSqrt`/`dInv`/线性求和 `dAdd` link 10-node head 也挂——**逐 op**（`qi_inv` 除法与 `dVB` force 本身在预算内）；更细分段无解 ⇒ 下一杠杆是**表示层**（tag-7 literal hand-off、无除法一元数据、balanced terminal——**改变对象，DEF-FIX 级决定**）。依赖未落库的 Step-4 `Nli6d/*` 集，**现状不可落库**；不落库不 push。
- **2026-11-30（用户明批 import-min 落地验证；发 `import-min-land-w1`）**：
  ① **车道** `import-min-land-w1`（默认 ≤1 Lean；4.36；`/tmp`；快照 `~/c17_backup/lane_snapshots/import-min-land-w1/`；已发消息）：15 direct + 21 Base + ≤46 fallback 构建；4.32 四个 prelude 名字核对（不同名给 toolchain-conditional 修法）；3-slot pilot（3 Lean / 总 RSS ≤24 GB / pressure <2）。
  ② **落库授权**：用户明批「PASS 后你批 patch 落库」；PASS 后编排者 apply + commit（`Basic.lean` 1 行 + `TskPrelude.lean` 11 行）。
  ③ **并发**：6D Step 5 / 非 Tsk 迁移 / import-min 落地验证 = 3 车道在飞；Lean 仍 ≤3；3-slot pilot 用全局 3 槽。
- **2026-11-30（`gamma23-solidangle-w1` 收线：kit GO + `txqtpvcPocket` ERRATA + 方法级 NO-GO）**：
  ① **回执/复核**：≤1 Lean；4.36.0；快照 `~/c17_backup/lane_snapshots/gamma23-solidangle-w1/`（33 文件 + `SHA256SUMS`，SHA 全验、0 symlink；主仓 `git status` 0 @`94a12416`）；patch 3 模块 `git apply --check` PASS。编排者独立复编 `Atn2Kit` 3.85 s / `Cell3` 8.78 / `Pocket` 4.11，3/3 rc=0/0 error/0 sorryAx；34 声明标准三。
  ② **ERRATA**：`txqtpvc-6d-w1` 的 `txqtpvcPocket`（无条件 γ23>0.0171）**为假**——反例 `y=(2.60,2.40,2.38,2.79,2.40,2.39)`：γ23=0.012284（模型复核同），dih 出窗；bank 仍真（disj4/5/6 成立）。修正叶 `pocketG23` 带 `1.946≤dih≤2.089`；16.6k in-window 样本 min γ23=0.0306（margin 0.0135，采样未证）。
  ③ **HOL 考古/NO-GO**：`reference/flyspeck/` 无 T5/G1-G2 solid-angle terminal；TXQTPVC 是 Merge_ineq bank 条目（`ineq.hl:1241`），唯一 γ3f 下界由 7 个 bank 供给 ⇒ workorder 的前提证伪。独立逐 dih 包络 NO-GO（整盒 −4.18 vs +0.0171；512 cell −0.895，≈310× 损失）；剩余路线 = 每槽 `R=−Δ4/√(4x1D6)` 的 2/3 变量单调性 ⇒ 一元四次极值。不落库；SORRIED 46 不变。**注**：`Pocket.lean` docstring 的量化数字（−2.08/50×/0.04）滞后于 `DELIVERY`（−4.18/310×/0.0135），以 DELIVERY 为准，Lean 陈述不受影响。
- **2026-11-30（`import-min-w1` 收线 GO：固定 import 费 3.5→1.7 s，−52%；未应用）**：
  ① **回执/复核**：快照 `~/c17_backup/lane_snapshots/import-min-w1/`（348 文件 + `SHA256SUMS`，SHA 全验、0 symlink；主仓 `git status` 0 @`5369fd90`）；patch 2 文件（`Basic.lean` 1 行 + `TskPrelude.lean` 11 行）`git apply --check` PASS。
  ② **实测（编排者独立）**：empty `import Mathlib` 3.55 s / 5.77 GB vs `import Kepler.Interval.TskPrelude` **1.71 s / 2.77 GB**；`PointTMFG` 2.89 s；leaf410 **26.73 s / 7.36 GB**，`check`=[propext]、`pos`=标准三。lane：Tsk 链 12/12、非 Tsk 16/16、18/19 shared；4 行 prelude 闭包 2,586 vs 8,712。
  ③ **状态/边界**：6,612 叶省 ≈3.38 CPU·h（Design P 14.57→11.2 h；M1 51.6→48.2 h）；7.35 GB/叶 ⇒ 3 slot 可行（未测）。blast radius `reach(Basic)=7,990`，非 Tsk 边界 15 direct + 21 Base，worst-case ≤46 文件；**build-surface 改动未应用，需用户明批**。另：主 `.lake` strip + `FillParams.lean:438` 4.36 `String.trim` 既有缺陷（已转告非 Tsk 车道）。
- **2026-11-30（用户明批 Step 5 / γ23 / 4.36 非 Tsk；并问 import 与 6,612 叶；四车道发车）**：
  ① **`6d-segmented-fold-w1`**（≤1 Lean；4.36；`/tmp`；快照 `~/c17_backup/lane_snapshots/6d-segmented-fold-w1/`）：264 节点 6D `decide` 默认 `maxRecDepth` 墙；Phase 0 分段设计 → 分段 checker + soundness 标准三 → 264 节点/首真实 6D 叶；禁提 `maxRecDepth`；450 行/3 轮。
  ② **`gamma23-solidangle-w1`**（≤1 Lean；4.36；`/tmp`；快照）：TXQTPVC pocket 的 γ23 下界（solid-angle/`solX`/`vol3f456`/γ3 和，T5/G1-G2 类）；先 HOL 考古 + 主仓引理盘点；kit 标准三 → pocket → 与 dih/rad2X/eta cover 组合尝试 `txqtpvcClosed`；800–1200 行/3 轮。
  ③ **`nli-436-nontsk-migrate-w1`**（≤1 Lean；4.36；`/tmp`；快照）：只做 Graphs 96 + TaylorSecond 233 + CQITNPEA 1（+闭包）；TskXLLIPLS 5,934 排除；构建/对账/剩余 blocker；不做 stub 冒充全文件 gate。
  ④ **`import-min-w1`**（≤1 Lean；4.36；`/tmp`；快照）：`Kepler.Interval.Basic:1 import Mathlib` 是 3.5 s 地板的根因；实测 `Mathlib` 6.34 / `Mathlib.Tactic` 1.71 / `Mathlib.Data.Real.Basic` 0.89；目标 Tsk 闭包最小 prelude + blast radius。
  ⑤ **并发**：4 车道在飞，但 Lean 仍 ≤3（`orch_guard` 3 槽，每车道 ≤1）；Phase 0 零 Lean 先行。
- **2026-11-30（`wt0-land-432-w1` 收线 GO 并落库 `dfa7d044`：wt0 bank 4.32 关债，SORRIED 47→46）**：
  ① **回执/复核**：4.32.2；快照 `~/c17_backup/lane_snapshots/wt0-land-432-w1/`（236 文件 + `SHA256SUMS`，SHA 全验、0 symlink）；patch 58 文件 +123,762/−4，`git apply --check` PASS at `101c46ca`；57 源文件与快照逐字节同；禁造边扫描仅注释。**基线漂移 ERRATA**：车道任务书为 48→47，运行期 `d579b5ea` 已落 RQWUDDU；patch rebase 到 `101c46ca`，按当前债基 **47→46**。
  ② **编排者 gate（olean 复用路径）**：57 个 lane-built olean（57/57 RC=0、36 审计）留在 `/tmp/wt0-land-432-w1/pool`；编排者独立重编 `BankWt0W` → `nliCell3QZECFICwt0_uncond` 标准三；重编真实 `Nli`（rc=0/0 error/0 sorryAx）→ `nliCell3QZECFICwt0` 与 `nliRestRQWUDDU` 均标准三；重编 `Assembly`/`Final`（rc=0）；`Wt0LandAudit` 36/36 标准三、0 sorryAx；根面 `sha256 b2b6ebff…` 与落地前基线**逐字节相同**（589 = 585 + 标准三 + sorryAx）。
  ③ **状态**：`:= sorry` 53→52（`theorem … := sorry` 51→50）；**SORRIED 46 = 45 nli* + hLP**；`nliCell3*` 全闭。57+3 olean 回灌 `.lake-432`（0 symlink），该池根面同 sha256。未 push。
- **2026-11-30（`txqtpvc-6d-w1` 收线：BLOCKED——bank 真但 pocket 只余 γ23 支，需 T5/G1-G2 solid-angle 下界；mirror kit 标准三）**：
  ① **回执/复核**：≤1 Lean；4.36.0；快照 `~/c17_backup/lane_snapshots/txqtpvc-6d-w1/`（34 文件 + `SHA256SUMS`，SHA 全验、0 symlink；主仓 `git status` 空 @`727eb9e7`）。编排者独立复编：`Mirror` 5.10 s / `Eta134` 6.68 / `Demo` 3.53 / `Gate` 3.51，全 rc=0、0 error、0 sorryAx；24 条声明标准三。模型侧复核 pocket 点：disj1 **+0.059956**（阈值 0.0171），disj2–6 全负（−0.0645/−0.0785/−0.0645/−0.0645/−0.0691）；300 随机点 **0 全六假**。
  ② **结论**：pocket `y1∈[2.477,2.544]`、`y4∈[2.80,2.828]`、`y2..y6∈[2,≈2.33]` 上 disjuncts 2–6 全假、仅 `gamma23Full8X (h0cut y1) > 0.0171` 真 ⇒ workorder 的「mirror + 2-cell + Or cover」不够；γ23 分解为两个 solid-angle defect（≈0.03 each），闭包需 T5/G1-G2 类下界（估 800–1200 行）。dih 失败区是弯曲 5-D 带（vertex-only 103 leaves/46 unresolved），非 y4 slab。`lt` 支 vertex-certifiable；`gt` 支 `ψ=(−Δ4)/√(4x1Δ)` 六变量严格单调 ⇒ 每 cell 一角点。
  ③ **交付/状态**：`Mirror` 331（mirror 等式 + `tan 0.5183<0.58`、`0.393<tan 0.3752`、`2.089<π/2+0.5183`、`π/2+0.3752<1.946`）+ `Eta134` 198（1.34² 圆柱）+ `Demo` 52（非空性）+ `Gate` 57（`txqtpvcPocket` 显式 Prop）；修首版 gt 证书过强 9×。不落库；`nliRestTXQTPVC` 仍 sorry，SORRIED 47 不变。
- **2026-11-30（`tsk-opt-b-realize-w1` 收线：GO-CONDITIONAL——floor 2.39 s PASS；landed-N 15.74 s FAIL；S1/S2 + N=16 全族重检为硬前置）**：
  ① **回执/复核**：≤1 Lean；4.36.0；快照 `~/c17_backup/lane_snapshots/tsk-opt-b-realize-w1/`（58 文件 + `SHA256SUMS`，SHA 全验、0 symlink；主仓 `git status` 空 @`ed4e8fa2`）。编排者独立复编：`PointTMFG` 5.66 s/0 error/0 sorryAx；axioms 探针 3.44 s（`checkPosPt_sound`/`FG.mem_*` 标准三）；kBox0 S=64 5.99 s（empty 3.66 ⇒ **floor 2.33**）、`pt_check`/`pt_pos` 标准三；straddle 探针 3.77 s 且 `pt_check=false`；`f16_evalReal_eq` 3.75 s 标准三；landed L6385 回落 **29.69 s**（`check`=`[propext]`、`pos` 标准三、peak 10.57 GB）。
  ② **关键结论**：2.62 s 只在 **N=16 F16 AST** 成立（floor 2.39）；真实 landed AST N=128/2048 floor **15.74 s**（6×）；straddle **21.17 %**（1,400/6,612）非 15 %，回落 landed 30.20 s；K 274.4/201.1（B 的 40–70 ERRATA，sound lb 6.4–7.9e-3）；投影 N=16 + 回落 = **14.57 CPU·h = 2.31× HOL**（WITHIN-BAND；direct-only 1.72×；landed-N 6.28×）；D1 0.877× PARITY。**m2b STOP 是口径错位**（模块 wall 6.30 vs floor 带；B 记账含 import 3.4）；**m2b `.trans` arctan 导数 `ofDOne=0` 是真 soundness 缺陷**，本 lane 换 162 条证书化网格倒数修复。
  ③ **状态**：不量产、不落库；硬前置 = N=16 全 6,612 叶核内重检 + S1/S2 闭包（`FG.mem_recip`/`mem_sqrtC`/`ofInterval` 不存在，~680–960 行 + S2 政策）；`pt_pos` 仍带 hM/hDual/hHW/hLin 四 Prop。SORRIED 47 不变。数字入 `docs/compile-speed.md` §3.6。
- **2026-11-30（`rqwuddu-432-port-w1` 收线 GO 并落库 `d579b5ea`：RQWUDDU 4.32 关债，SORRIED 48→47）**：
  ① **回执/复核**：≤1 Lean；4.32.2；快照 `~/c17_backup/lane_snapshots/rqwuddu-432-port-w1/`（33 文件 + `SHA256SUMS`，SHA 全验、0 symlink）；主仓在落库前 `git status --porcelain` = 0；patch 5 文件 +1,522/−1，`git apply --check` PASS at `46bc9eea`。
  ② **port**：`DihT2/Kit` 536 + `DihT2/RqwudduVerts` 508 + `Rqwuddu/EtaBranch` 179 + `Rqwuddu/Close` 296；**delta 仅 `Close.lean` 1 行 import**（`Kepler.Text.PackingAuto21.Part01` → 4.32 monolith `PackingAuto21`，`bank_RQWUDDU`/`eta_y` 同定义；CO 前 split `cbe8273d`）。`Nli.lean` 植入 import + `nliRestRQWUDDU := rqwudduClosed`（陈述 `bank_RQWUDDU` 未改）。
  ③ **编排者独立落库闸**（`APPLY=1` → 4 模块 + `Nli.lean` 全 rc=0/0 error/0 sorryAx；probe 两条标准三；`Assembly`/`Final` rc=0；根面 `names=589 native=585 prolext/choice/quot=1 sorryAx=1 => PASS`；`:= sorry` 54→53）。首跑 FAIL 是**闸脚本缺 `mkdir -p`**（两个新模块目录不存在，Kit 编译成功后写 olean 失败；非证明问题），补建后 `LAND_GATE=PASS`；探针原文 `[propext, Classical.choice, Quot.sound]`。
  ④ **状态**：SORRIED **47 = 46 `nli*` + 1 hLP**（2026-11-30 声明级；`K_REACH`/`MODULES` 待仪器复跑）；未 push。在飞仍 3 条（wt0 landing / Tsk pilot / TXQTPVC），Lean ≤3 护栏未破。
- **2026-11-30（用户明批 Tsk Design P pilot + TXQTPVC；两车道发车）**：
  ① **`tsk-opt-b-realize-w1`**（≤1 Lean；4.36；`/tmp`；快照 `~/c17_backup/lane_snapshots/tsk-opt-b-realize-w1/`；`agent_d4a83a05`）：2–3 个真实 TskXLLIPLS 叶落地 Design P（point Taylor + 单位 Hessian 曲率表）；目标 ≤2.62 s/叶、K=40–70、15% straddle 梯子；标准三；全 6,612 叶 4.36 投影 + PARITY CARD（1.84×）；不量产。
  ② **`txqtpvc-6d-w1`**（≤1 Lean；4.36；`/tmp`；快照 `~/c17_backup/lane_snapshots/txqtpvc-6d-w1/`；`agent_4a58f351`）：RQWUDDU kit + **c>π/2 mirror** + 2-cell split on y4 + 6 disjuncts `Or` cover；目标 `txqtpvcClosed : bank_TXQTPVC` 标准三；4.36 声明级 gate `Kepler.Assembly.nliRestTXQTPVC`；超「mirror+2-cell+Or」即停。
  ③ **并发**：在飞 4 条（wt0 landing / RQWUDDU port / Tsk pilot / TXQTPVC），但 **Lean 进程仍 ≤3**（`orch_guard` 3 槽；每车道 ≤1）；Tsk/TXQTPVC Phase 0 零 Lean 先行，Lean 阶段按槽排队。
- **2026-11-30（用户明批 RQWUDDU 4.32 port；发 `rqwuddu-432-port-w1`）**：
  ① **车道**：`rqwuddu-432-port-w1`（≤1 Lean；4.32.2；`/tmp`；快照 `~/c17_backup/lane_snapshots/rqwuddu-432-port-w1/`；`agent_10730b72`）已发消息。把 `nli-dih-t2-w1` 的 4 模块 port 到 4.32，替换 `Nli.lean:1581` 的 `nliRestRQWUDDU := sorry`（陈述不变）→ 标准三；与 wt0 landing 独立，落地后 SORRIED 再 −1。
  ② **约束**：`.lake-432` 55 GB 只读；复制式 merged pool/0 symlink；4.36→4.32 proof-only 修；450 手写行/阶段；主仓零写。
  ③ **并发**：wt0 landing + RQWUDDU port = 2 Lean（槽 2/3）。
- **2026-11-30（用户明批 4.32 landing；发 `wt0-land-432-w1`）**：
  ① **车道**：`wt0-land-432-w1`（≤1 Lean；4.32.2；`/tmp`；快照 `~/c17_backup/lane_snapshots/wt0-land-432-w1/`；`agent_acefd410`）已发消息。目标：wt0 全资产（checker/w-form/cell0+7 cells/R1/cover/`BankWt0W`）落进主仓 4.32 NLI 树，替换 `Kepler/Nli/Assembly/Nli.lean:140` 的 `nliCell3QZECFICwt0 := sorry`（陈述逐字不变）→ **SORRIED 48→47**。
  ② **方案**：Phase 0 `LANDING_MAP.md`（目标路径 `Kepler/Text/TaylorSecond/Wt0W/…`、flat import 重写、`.lake-432` 55 GB 只读 + 复制式 merged pool/0 symlink）；Phase 1 gate 模块 `Kepler.Assembly.nliCell3QZECFICwt0` 标准三；Phase 2 `patch.diff` + 编排者落地 gate（Assembly/Final 岛 + 根面 589 名称不变、`sorryAx` 因余 47 条仍在）。
  ③ **约束**：主仓 tracked 与 `.lake-432` 零写；不改陈述/定义；不加公理；不提 `maxRecDepth`；450 手写行/阶段。
  ④ **下一步建议**：等 landing 结果后给（预期：RQWUDDU 4.32 port 47→46 / TskXLLIPLS 4.36 迁移 / TXQTPVC / 264 段化 fold / 6D 批量）。
- **2026-11-30（`wt0-wform-w1` 收线：DONE——wt0 bank 无假设；5 cell 全 kernel 真件）**：
  ① **回执/复核**：≤1 Lean；4.32.2；快照 `~/c17_backup/lane_snapshots/wt0-wform-w1/`（310 文件，SHA **309/309 OK**，0 symlink）；主仓零改动。编排者独立重建 `AuditW` 4.54 s（**1,247 行**：408 hcheck `[propext,Quot.sound]` + 839 标准三、0 sorryAx）、`Audit80` 3.60 s（162/162 标准三）、`AuditCell13` 3.84 s（380：125 `[propext,Quot.sound]` + 255 标准三）、`AuditPhase12` 3.56 s（17）。
  ② **w-form**：`dWp`/`dWOK`/`dVPt t ql qh`/`dMatan … ql qh`；sqrt 数据 **tag-8 payload `p1=ql,p2=qh`**（2^−256 外舍入；`MatanTab`/`replaceMatan`；`pkey`/`SqrtTab` 未动）；一阶/二阶 `dB13`/`dB2` 未改（landed `matanD`/`matanDD` 符号引理对 t>0 全域）。`ql=qh=dZero` 时与 DEF-FIX 前逐位同数据 ⇒ cell0/1/3 证书源文本 byte-identical（`cmp`）。
  ③ **决定性/5 cell**：cell2 pass0（shipped −1.360e−2）**24.4 s**、cell5 pass0 m3（t=2.540644856，shipped −1.678e−2）**16.1 s** 均 `checkNLI2=true`；cell2/4/5/6/7 = **60/64/84/40/160 pass** + 59/63/83/39/159 glue；5 roots 标准三；**`nliCell3QZECFICwt0_uncond : bank_QZECFICwt0` 无假设、标准三**。
  ④ **数字（ERRATA）**：**D1 = 613/520 = 1.179× ⇒ PARITY**（lane 误标 WITHIN-BAND；≤1.2 是 PARITY）。章程 §6 的 **526/1.012× 漏算修复叶**——实际 cell2/4/5/6 各 +3/+2/+1/+1、cell7 77→160 ⇒ 613；若 `0<t≤1` 也用 w-minus 可到 **523/520=1.006×**（章程禁止，留后续 DEF-FIX）。**D5 = 11,341 s vs 8-cell HOL 1,959.22 s = 5.79×**（OVER-BAND vs 3×，优于 wt0 已批 11.8×；17.5 s/pass vs 16.4，+6.7%；峰值 9.43 GB；2 次 exit-137 为恢复事件，checkpoint 续跑无重算）。手写 ~317 行。
  ⑤ **状态**：wt0 bank **资产级已闭**（cell0 + 7 cells + R1/cover + w-form 全标准三、0 sorryAx）；主仓 `nliCell3QZECFICwt0` 仍 sorry，**SORRIED 48 不变**。落库需 4.32 landing lane（把 wt0 资产接进 `NliBanks18`/`Nli.lean`）或 4.36 迁移。
- **2026-11-30（`nli-cone-436-migrate-w1` 收线：声明级 GO；文件级 4 imports/55–60 CPU·h；Gamma4VolY 修）**：
  ① **回执/复核**：≤1 Lean；4.36.0；快照 `~/c17_backup/lane_snapshots/nli-cone-436-migrate-w1/`（297 文件，SHA **296/296 OK**，0 symlink）；主仓零改动。编排者独立重建 `gate/NliRqwudduGate.lean` **3.72 s / 5.85 GB**：`Kepler.Assembly.nliRestRQWUDDU` = **标准三、0 sorryAx**；独立 gamma probe **3.62 s**：六条 `g4dDVolY*_ge` 标准三。两个 patch `git apply --check` PASS。
  ② **声明级 GO**：78 模块最小闭包从源 strict-island 重建 **2,505 s**；4.36 首次编译 27 个 `Kepler.Nli.*` **1,043 s**；`NliRqwudduGate.lean` = `Nli.lean` 的 exact post-patch declaration（同 `Kepler.Assembly` 命名空间/`bank_RQWUDDU` 陈述/`rqwudduClosed` 证明）。
  ③ **文件级 NO-GO（scoped）**：真实 `Nli.lean` 只差 **4 个 direct imports**——Graphs 96（3 `BUDGET_CAP`）/ TaylorSecond 233（800k 行）/ TskXLLIPLS 5,934（≈48 h）/ CQITNPEA 1（census BLOCKED）⇒ **6,265 模块 / 1.36M 行 / ≈55–60 CPU·h 串行**。`MIGRATION_MAP.md` + `work/migration_map.tsv`（9,163 行，L0–L7/W1–W4/resume recipe）。
  ④ **Gamma4VolY 修**：`Gamma4VolY.lean` 6 处 `le_div_iff₀ (by positivity)` 在 4.36 失败（`positivity` 只给 `0≤12√deltaY`；`obtain` 清 `hb`）⇒ hoist `hdY : 0 < deltaY := g4d_deltaY_pos hb` + `mul_pos`；19 行 proof-only，陈述不变；修前六条 `g4dDVolY*_ge` 带 `sorryAx`，修后标准三（编排者 probe 独立验证）。
  ⑤ **状态**：RQWUDDU 在 **4.36 声明级**已闭；4.32 根面 `nliRestRQWDU` 仍 `sorry`（SORRIED 48 不变）；全 `Nli.lean` 落库需补 4 个 imports（多车道 55–60 CPU·h）或 4.32 port。`LEAN_PATH` 首 `Kepler/` 独占（PR-36/9）已再次实测；merged `poolm` 2,911 oleans/3.5 GB。
- **2026-11-29（用户明批 w-form DEF-FIX + NLI cone 4.36 migrate；两车道发车）**：
  ① **w-form**：`docs/def-fix-charters/matan-wform-branch/CHARTER.md` 立案（`t>1` 值支 `atan(q)=π/4+atan((q−1)/(q+1))`，`q=√t`，有理 sqrt 数据；正/负支 byte-identical；5 cells 目标 526/520=1.012×）。
  ② **`wt0-wform-w1`**（≤1 Lean；4.32；`/tmp`；快照 `~/c17_backup/lane_snapshots/wt0-wform-w1/`；`agent_0cd977ae`）：Phase 2 决定性 cell2 首败叶 + cell5 pass0 m3；Phase 3 重发射 cell2/4/5/6/7，消 bank 的 5 个 cell root 假设；700 手写行/3 轮。
  ③ **`nli-cone-436-migrate-w1`**（≤1 Lean；4.36；`/tmp`；快照 `~/c17_backup/lane_snapshots/nli-cone-436-migrate-w1/`；`agent_3c640d17`）：`closure436.py` + census 算 `Nli.lean` 闭包；最小闭包 4.36 迁移 + `nli-dih-t2-w1/patch.diff` 落 RQWUDDU（目标 `#print axioms nliRestRQWUDDU` 标准三）；`MIGRATION_MAP.md` 可续跑全 cone 图；1,500 手写行/3 轮。
  ④ **并发**：2 Lean（槽 2/3）；主仓只读；不碰 264 段化 fold / checker landing / TXQTPVC。
- **2026-11-29（`wt0-cells7-r1-w1` 收线：R1 GO；cover 成；cell1/3 kernel 真件；5 cells BLOCKED on w-form）**：
  ① **回执/复核**：≤1 Lean；4.32.2；快照 `~/c17_backup/lane_snapshots/wt0-cells7-r1-w1/`（137 文件，SHA **136/136 OK**，0 symlink）；主仓零改动。编排者独立重建 `NliWt0Bridge` 4.78 s（3 std3）、`Wt0SibCover` 5.70 s（3 std3）、`AuditCells7` 3.78 s（**258/258 std3、0 sorryAx**）；3 个 olean 与车道逐字节同。cell1/cell3 的 pass 模块未从源重建（~38 min；审计用的是车道 olean，源哈希与快照同）。
  ② **R1 已闭**：`wt0_pc3_eq_f263 (y4 y5 y6) (0<y4) (0<y5) (0<y6) : pc3 y = f263 ![y²]`——全域，比 `inCell0` 版更强。
  ③ **7-cell cover**：`cover8`/`hrest_cells7`/`nliCell3QZECFICwt0_cells7` 标准三，bank 只余 **5 个 cell root**（cell2/4/5/6/7）；`hrest`/`hbridge` 已消；cell1（66/65）与 cell3（59/58）为 kernel 真件。
  ④ **卡点（表示缺口，非数学 NO-GO）**：cell2/4/5/6/7 的失败叶 DP matan 实参 `4a1Δ/Δ4²` 达 2.0–2.7，shipped `dP3` 点态误差 0.1–1.5（cell5 pass0 m3: t=2.541，P3 下界 −0.897 vs 真值 0.634）；三轴各分裂一次仍 −1.59e−2 ⇒ **细分无解**。修法（待批 DEF-FIX）：值通道加 `t>1` **w-form** `atan(q)=π/4+atan((q−1)/(q+1))` + 有理 sqrt 数据 `ql²≤t≤qh²`；零 Lean 模型：失败叶 3/2/1/1/24，cell7 77→160，全 cover **526/520 = 1.012×**（band 内）。
  ⑤ **下一步**：w-form DEF-FIX 章程（新 tag-8 值支 + sqrt 数据 + 5 cell 重发射）；批了才能收 wt0 债。主仓零改动。
- **2026-11-29（`nli-dih-t2-w1` 收线：GO——RQWUDDU proof 闭；未落库）**：
  ① **回执/复核**：≤1 Lean；4.36.0；快照 `~/c17_backup/lane_snapshots/nli-dih-t2-w1/`（33 文件，SHA **32/32 OK**，0 symlink）；主仓零改动；`patch.diff` `git apply --check` PASS。编排者独立重建 4/4：`Kit` 11.74 s、`RqwudduVerts` 11.70 s、`EtaBranch` 5.02 s、`Close` 6.05 s；全 rc=0/0 error/0 sorryAx；`rqwudduClosed : bank_RQWUDDU` = 标准三。
  ② **两个设计发现**：(a) `dihP T2 := 4x1Δ − T2·(max Δ4 0)²` 仍凹且 ≥ 原证书，唯一 `Δ4<0` 负顶点是 `π/2` 支已排除的钝角 ⇒ 角盒降为 **1 cell/32 顶点**（原 6-cell 估计作废）；(b) 参数化在 `T0 ≥ tan c`，`c` 只进一个 `tan c < T0` 引理。
  ③ **ERRATA（6d cover）**：`6d-rqwuddu-w1` §Q3 的 4 圆柱 `y≥2.726` + 角盒 `y≤2.725` 漏了 `(2.725,2.726)` 带；本 lane 角盒扩到 **2.726**（= `EtaBranch` 角，零修改复用），cover 闭合；seam margin +50.1 → +29.5（正）。
  ④ **Kit 范围**：6 条 dih-only 债里只有 **RQWUDDU** 的 binding obstruction 是裸 `dih > c`；PEMKWU（失败集非盒形）、TEWNSCJ/v2400（无纯 dih 支，需 gamma23/rad2X）不能由本 kit 闭；**TXQTPVC** 下一（bad band `dih∈[1.946,2.089]`，2-cell split + c>π/2 mirror ≈150 行）。
  ⑤ **落地状态**：patch 未 apply；`Nli.lean` 的 Assembly 级 4.36 编译未做（`Gamma4Feed` 等不在 4.36 pool；4.32 legacy 不认 4.36 模块）⇒ 主仓 `nliRestRQWUDDU` 仍 `sorry`，**SORRIED 仍 48**。落库需 4.32 port 或 NLI cone 4.36 migrate（另批）。
- **2026-11-29（用户明批通用 T2 dih + wt0 7 cells/R1；两车道发车）**：
  ① **`nli-dih-t2-w1`**（≤1 Lean；4.36.0；`/tmp`；快照 `~/c17_backup/lane_snapshots/nli-dih-t2-w1/`；`agent_1bec3463`）：census T2 `dih` op / `u·matan(u²)` transform + G6 析取；参数化 `c²=tan²(c)` 多项式栈（复用 RQWUDDU scout 的 runbook/`dihYAt_sound`/`EtaBranch`）；首个闭环 RQWUDDU，再试 PEMKWU/TEWNSCJ；**1,500 手写行/3 轮**止损（用户明批超 450）。
  ② **`wt0-cells7-r1-w1`**（≤1 Lean；4.32.2；`/tmp`；快照 `~/c17_backup/lane_snapshots/wt0-cells7-r1-w1/`；`agent_d6099aa0`）：Phase 0 抽 7 cell 盒（440 pass + 433 glue，route-R 卡 80/63/57/59/62/83/39/77 减 cell0 80）；Phase A 7 cell roots（不依赖 R1）；Phase B R1 `hbridge`；Phase C 仅 R1 GO 时证 `hrest` 使 bank 无假设；R1 NO-GO 时 Phase A 仍交付；450/阶段。
  ③ **并发**：2 Lean（槽 2/3）；主仓只读；不碰 264 段化 fold / checker landing / tri5。
- **2026-11-29（`wt0-matan-neg-w1` 收线：DONE——pass 79 无条件；cell0 80/80；bank 去 h79）**：
  ① **回执/复核**：≤1 Lean；4.32.2；快照 `~/c17_backup/lane_snapshots/wt0-matan-neg-w1/`（138 文件，SHA **137/137 OK**，0 symlink）；主仓零改动。编排者独立从源重建 7/7：`Wt0MatanData` 3.96 s、`Wt0MatanNegSound` 4.08 s（9 定理全标准三）、`Wt0MatanSound` 3.87 s、`Cell0Passes4` **330.69 s**、`Cell0Glue` 19.39 s、`BankCell0_432` 3.83 s、`Audit80` 3.73 s；**7 个 olean 与车道逐字节相同**；Audit80 **163 声明全标准三、0 sorryAx**。
  ② **实现**：tag-8 `dMatan` 三支（正支 byte-identical；负/跨零支 `dNegP` order-9 artanh `[1+s/3+…+s⁴/9, …+s⁵/(1−s)]`，`s=-t`；**无 sqrt、无新字段/tag**）；`dMatanOK` 改 `-1<lo` 两端；`Wt0MatanNegSound` 390 行 9 定理（`dNegP_mem`/`dVPt_mem`/`dValue_hull`/`dPointMD_mem`/`dPointDD_mem`/`dFBr_mem`/`dSBr_mem`/`contDiffOn_matan_gt2`/`matanUnaryBoxG`），全标准三；第一/二阶用 landed `lkB_matanD_strictMonoOn`/`lkB_matanDD_antitoneOn`（不是未证假设）。
  ③ **决定性闸**：`C16check_true`（shipped C16 cert 文本未改）15.46 s `[propext, Quot.sound]`；`P79ncheck_true` 15.36 s；低角 `L16check_true` 仍 true。**不需要重发射**。
  ④ **cell0/bank**：`Cell0Passes4` 的 P79 从条件变 `P79hcheck := by decide +kernel`，`P79pass`/`P79sRoot_f263`/`P79leaf` 无条件；diff 仅 P79 块，passes 0–78 **229,864 字符** + cert **11,089 字符** byte-identical；`cell0_root : ∀ x ∈ G0Box, 0 < f263 x`；`cell0_hcell0` 无条件；bank `nliCell3QZECFICwt0_of_cell0` 去 `h79`，`hbridge`（R1）/`hrest`（R2）保留。成本 pass 模块 **1,333.98 s**（+1.5%）、D5 **9.60×**（vs 9.62×）；`maxHeartbeats 4e6` 披露（同 landed TaylorSecond，无 `maxRecDepth`）。
  ⑤ **判词/下一步**：**wt0 cell0 已无条件（80/80）**；wt0 债仍未闭——剩 7 sibling cells（440 pass + 433 glue）+ R1 桥；R3 的 `2·hminus` 界不在本定理签名（状态不变）。DEF-FIX 实施偏差（sqrt-free、全局单调性、无 `t.hi<1`、无重发射）入 `CHARTER_NOTES.md`，全部为加强。
- **2026-11-29（`6d-rqwuddu-w1` 收线：NO-GO；eta 半件标准三；dih 半边 900–1200 行）**：
  ① **回执/复核**：≤1 Lean；4.36.0；快照 `~/c17_backup/lane_snapshots/6d-rqwuddu-w1/`（26 文件，SHA **25/25 OK**，0 symlink）；主仓零改动。编排者独立 typecheck `Kepler/Nli/Rqwuddu/EtaBranch.lean` **6.14 s / 0 error / 73.9 G / 5.93 GB**，三条 `#print axioms` = 标准三、零 sorryAx；独立复跑 `opt_rq.py` = **+1.965703e−3** @ `(2.463508844,2,2.726963896,2,2,2.726963896)`，与 campaign §9.4④ 逐位同；`ivl_rq.py` 宽 0.02 过、0.05 起 `None`；远角 `dih=0.6064/A=−0.1536` 复核。
  ② **四问**：`dihY` 只在 `> 0.76` 终端；`dihYAt` value-only 结构可用但 `deltaI` 在必需格 `[-1530.6,3194.2]` 丢 Δ 符号 ⇒ guard=false；两个 η 支纯有理且已落 `etaY_sq_gt_two_of_cell`；析取用 5 格 cover（3 格 A-box 有 2 顶点 A<0）；**bank 真、无需 SF**（真域 `2·hminus=2.463508844`，spurious slice 在真域外）。
  ③ **卡点**：dih 半边需 `c²=tan²(0.76)` 多项式栈 **900–1200 行**（2–3× 450 行止损）+ `Interval.Sqrt`/NliBanks6/8/Qitnpea 全树车道池重建；`nliRestRQWUDDU` 仍 `:= sorry`，债务未闭。
  ④ **下一步**：park 或专项 `rqwuddu-P-w1`（runbook 在 DELIVERY）；**不要**再派区间引擎车道。census 的 cheapest-5（含 RQWUDDU 0.01 h）是 **T1/T2/T5 之后**的引擎口径，不是单债车道。
- **2026-11-29（用户明批 RQWUDDU；发 `6d-rqwuddu-w1`，Phase 0 先纠前提）**：
  ① **前提核对**：`bank_RQWUDDU`（PA21:823-833）结论是 `dihY > 0.76 ∨ eta_y y1 y2 y6² > 2 ∨ eta_y y1 y3 y5² > 2`；census ops = mul 41/div 3/add 22/sub 19/sqrt 3/`call:atn2` 1/pi 1/cmp 3/or 2，**无 `matan`**（matrix 的 “matan 1” 是 atn2 臂误标）；Step 4 的 `NLI6`/emitter 无 dih/atn2 与析取终端。census §5.2/§5.5 已写：RQWUDDU 需 **T2 dih + T5/G6 终端**，0.01 h 是 G1/G2/G4 **之后**的引擎口径。
  ② **车道**：`6d-rqwuddu-w1`（≤1 Lean；4.36.0；`/tmp`；快照 `~/c17_backup/lane_snapshots/6d-rqwuddu-w1/`；`agent_f4f1aec5`）已发消息；**Phase 0 零 Lean 硬闸**：答死 `dihYAt_sound` value-only 复用、`eta_y` 两多项式、3 路 cover vs 专用终端、`hminus`/spurious slice 是否使 bank 为假。GO 才施工；BLOCKED 即报 SF/DEF-FIX，不自造大 schema。
  ③ **并发**：负支 matan + RQWUDDU = 2 Lean（槽 2/3）；主仓只读；不碰 264 段化 fold / wt0 7 cells。
- **2026-11-29（`nli-6d-step4-w1` 收线：PASS；6D 首叶 15.8 s；73 s [EST] 不成立（合成类））**：
  ① **回执/复核**：≤1 Lean；4.36.0 + Mathlib `fc4f59e577fe`；快照 `~/c17_backup/lane_snapshots/nli-6d-step4-w1/`（60 文件，SHA **59/59 OK**）；编排者独立复编 `Audit6S4` 3.25 s（全标准三、0 error）、`MeasureAnchor` **15.79 s / 133.6 G / 8.88 GB**、`Measure264Blocked` rc=1（默认 `maxRecDepth`，7.04 s / 74.4 G）；主仓零改动、SORRIED −0。
  ② **API/公理**：`NLI6.matanSJetN`（`Wt0MatanSound.matanSJet` 维度无关搬移，178 行）、`checkBox6_sound`/`checkCell6_sound`（102 行，复用 `CellSound`）、`hstep6`、`leafAux` 全标准三；`anchorCheck` 229 节点 `decide +kernel` = `[propext]`。
  ③ **首叶成本**：229 节点全强制 / 6 matan = **15.81 s / 134.0 G / 8.27 GB**；decide = 95.9 G / 12.6 s；matan 6/叶 4.4–4.8 G、terminal 0.08 G、6D `dMul` 1.29 G / 0.18 s。**264 外推 141 G ≈19 s decide / ≈22 s wall**（lane 的 12.5/16 s、0.11 s/mul 与日志不自洽，**ERRATA**）；**73 s [EST] 不成立**，但只判合成类——真实 wt0-class 叶的 matan 输入私有子树被 literal floor 杀掉，未测。
  ④ **结构卡点**：264 节点一次性 `decide +kernel` 在默认 `maxRecDepth` 下挂（229 过、249/264 挂，7–8 s abort；四种 DAG 形状同）；未提 option。**Step 5** = 分段 fold（≤200/段 + literal 交接 + `Fold.append` 桥）+ 真实债 emitter（RQWUDDU 104/1）。
  ⑤ **下一步**：`6d-rqwuddu-w1`（首个真实 6D 债，104/1，优先级最高）；264 段化 fold 作为其后的通用件。主仓/assets 未落库。
- **2026-11-29（用户明批负支 matan；立案 DEF-FIX 章程 + 发 `wt0-matan-neg-w1`）**：
  ① **章程**：`docs/def-fix-charters/matan-neg-branch/CHARTER.md`——当前 tag 8 `dMatan` 只实现正支；P79 顶角 child 真值为负 ⇒ 任何闭子盒 `dVB.lo<0`；批准加负支/跨零支（优先扩展 tag 8，正支路径与 79 个证书不变），闸门按序为负支 ops 标准三 → **`C16check_true`（决定性）** → P79/cell0/bank 去 `h79`。
  ② **车道**：`wt0-matan-neg-w1`（≤1 Lean；4.32.2；`/tmp`；快照 `~/c17_backup/lane_snapshots/wt0-matan-neg-w1/`；`agent_3e6ad150`）已发消息；Phase 0 零 Lean 设计先行，Phase 2 失败即停，Phase 3 不动主仓。
  ③ **并发**：6D Step 4 + 负支 matan = 2 Lean（槽 2/3）；主仓只读；不碰 7 sibling cells/R1/R3/wt1。
- **2026-11-29（`wt0-pass79-fix-w1` 收线：BLOCKED——所要求的细分不存在；cheap-P3 正支表示的极限）**：
  ① **回执/复核**：≤1 Lean；4.32.2 island；快照 `~/c17_backup/lane_snapshots/wt0-pass79-fix-w1/`（25 文件，SHA **24/24 OK**）；编排者独立复编 3 探针：`P79orig_check_false` 5.21 s、`C16check_false` 4.25 s、`L16check_true` 14.25 s，全 rc=0/0 error/`[propext, Quot.sound]`，oleans 与车道逐字节同；独立复跑精确模型逐字复现 pass-0 slack `3.815766639793401367e−3`；主仓零改动、SORRIED −0。
  ② **障碍（精确分数）**：P79 顶角 `x=(485510066029/80000000000)³` 处 matan child 真值为负——node 67 `−8.191444713e−4`、node 205 `−4.539610125e−2`；`dMatanOK`（`Wt0MatanData.lean:170-172`）要求 `0<A.v.lo` 且 `0<(dVB A).lo`，`dVB` 是子盒可靠包络 ⇒ 任何含该点的闭子盒必 `dVB.lo<0`，与切分无关。收缩 `[hi−w/2^k,hi]³` k=1..10 六节点全拒、root slack 恒正 1.542e−2…1.671e−2；4×4×4 网格 60/64 过、失败恰 `(2,3,3),(3,2,3),(3,3,2),(3,3,3)`；偏心 cert（c=低角/顶角）全拒。
  ③ **Kernel**：角盒 `C16check_false`（1/16，外舍入）、低角对照 `L16check_true`（同发射管线）、shipped `P79cert` `P79orig_check_false`；三者标准三。`gen_pass8.run_pass` 只查 `invOK/dSqrtOK`+slack，不查 `dMatanOK` ⇒「模型 80/80」与 kernel 失败不矛盾。
  ④ **保持条件**：0 子盒、总 pass 数仍 80；`cell0_root`/`cell0_hcell0` 仍带 `h79`；bank `nliCell3QZECFICwt0_of_cell0` 仍带 `h79`，R1/R2/R3 不变；D5 增量 0。
  ⑤ **判词/下一步**：这是当前 cheap-P3 **正支括号**的 NO-GO，不是数学假命题（角点 `f263=1.671170015e−2>0`）；需**负支 matan DEF-FIX/新定义**（4.36 Text 先例 `W1DC_15867_LRRRR_zero_0.lean:29-43` 的 `lkB_matan_neg_pt` artanh 括号 + 角括号），待用户裁决；不得再发「细分 P79」车道。
- **2026-11-29（用户裁决：发 pass 79 修复 + 6D Step 4）**：
  ① **`wt0-pass79-fix-w1`（≤1 Lean；4.32）**：精确模型细分 `RRRR` 盒，使每个子盒 `dMatanOK` 通过且 slack>0；生成子 pass + glue；`cell0_root`/`cell0_hcell0` 去 `h79`；bank 保留 R1/R2/R3；不改定义、不走 DEF-FIX。
  ② **`nli-6d-step4-w1`（≤1 Lean；4.36）**：`matanSJetN` + `checkCell6` + 最小 6D emitter + 首个真实 6D 叶实测（合成 264 节点等价或 RQWUDDU），分解 matan+terminal，回答 73 s/叶 [EST]。
  ③ **并发**：两条 Lean，槽位 2/3；主仓只读；不碰 7 sibling cells/R1/R3/wt1。
- **2026-11-29（`wt0-cell-80-w1` 收线：79/80 pass + 79/79 glue；cell0 D5 9.62×；bank 仍带 3 个显式假设）**：
  ① **回执**：≤1 Lean；4.32；快照 `~/c17_backup/lane_snapshots/wt0-cell-80-w1/`（167 项，SHA **167/167**）；编排者独立从源重建 `Cell0Glue` **19.03 s**、`BankCell0_432` **3.59 s**，probe：`cell0_root`/`cell0_hcell0`/`cell0_pc3`/`nliCell3QZECFICwt0_of_cell0` 全标准三；主仓零改动、SORRIED −0。
  ② **Phase 0（4.36）**：廉价 P3 叶拼出（`Wt0Instance` 20.99 s、`Leaf` 3.24 s、标准三），但 **`sRoot_f263` 的传输在 4.36 下 6 种消费形式全撞 maxRecDepth**（`rw [←h]`/`simpa only`/`h ▸`/`have`/`congrArg`/局部重推）——4.36 elaborator 对 `SJet ctx.D ctx.c ctx.wQ` 的 defeq 检查病理，恰好是 cell 架构的基础 ⇒ **非单点、回退 4.32**（`TOOLCHAIN.md`）。
  ③ **Phase 1**：`CellShare8` 497 行（tag 8 cell kit，无 oracle）；80 pass 分 4 模块 **1,314.68 s / 16.04 T instr / 9.34 GB**；**79/80 无条件标准三**；**pass 79（id 158, `RRRR` 深角盒）kernel 拒绝**——`dMatanOK` 6 节点全拒（加宽值盒下端点负 −1.59e−3…−1.66e−1），盒比深层叶宽 4–16×；python 精确模型 80/80 fold+slack（最差 3.544e−3）⇒ **表示/证书极限，非数学假命题**；pass 79 以显式 `hcheck` 假设交付。marginal **16.23–16.39 s/pass**（比 pilot 7.1 高：真实 tag-8 `dMatan` 每 pass 多算 6 节点 ≈9 s——这是去掉 oracle 的代价）。
  ④ **Phase 2**：79/79 glue（满二叉树单坐标 1-D 切分，hull/体积/轴 3/4/5 机器复核）`Cell0Glue` 19.13 s；`cell0_root (h79)`/`cell0_hcell0` 标准三；bank `nliCell3QZECFICwt0_of_cell0 (h79) (hbridge) (hrest)` 标准三，**3 个显式假设**：R1 `pc3 y = f263 ![y²]` 公式桥、R2 cell0 之外区域（bank 盒共 **8 cell = 520 pass + 512 glue**，cell0 只 1/8）、R3 `2·hminus ≤ 2.4635088…`（现 `nb17` 差 1.1e−5）。
  ⑤ **六维**：**D5 cell0 = 1,419.44 s / 147.508 = 9.62×**（OVER-BAND；优于 emitter 单叶 72.9×，差于 oracle pilot 4.30×）；**D3 3.62×**（OVER-BAND 1.21×）；D4 30.2 MB；**D6 163 声明全标准三、零 sorryAx**；无 `axiom/sorry/admit/native_decide`/提限。
  ⑥ **判词**：**wt0 债未闭**——cell0 只覆盖 1/8 盒、pass 79 条件、bank 绑 R1/R2/R3。下一步（待批）：先解 pass 79（改叶树/证书，或 DEF-FIX matan 步），再 7 sibling cells + R1 桥 + R3 收紧。
- **2026-11-29（`nli-6d-lift-w1` 收线：Steps 1–3 PASS；`checkNLI6_sound` 标准三；小型 6D decide 默认限额）**：
  ① **回执**：≤1 Lean；4.36 island；快照 `~/c17_backup/lane_snapshots/nli-6d-lift-w1/`（85 文件，SHA **85/85**）；编排者独立 probe：`checkNLI6_sound`/`fold_sound`/`stdStep_sound` 标准三；statement 与 `INTERFACE.md` §1 一致（`NNode 6`、`Jet 6`）；独立复编 `Probe` **3.85 s / 44.08 G / 5.93 GB / 0 error**；主仓零改动。
  ② **模块**：`TaylorN` 407（**默认 heartbeats**，3D 的 `maxHeartbeats 4000000` 不需要）/`Jet6` 196/`Jet6Check` 66/`Sem` 623/`Steps` 448（**零 `fin_cases`**，3D 有 27 处）/`Sound` 470/`Probe` 162。A′：full-matrix `e : Fin n → Fin n → QI`、`eL`、`List.finRange` fold、只在 n=6 实例化。
  ③ **小型 6D decide**：`toyCheck = true` + 负控 `badCheck = false`，**默认限额**（无 maxRecDepth 绕法），`[propext]`；Δ **0.08–0.20 s / 1.14 G instr / +41 MB**（≈0.19 G instr per 28-channel node，含 terminal + 一个 sqrt）。⇒ 28 通道的 fold 本身在默认限额下可归约。
  ④ **3D 路径不变（强证据）**：未改任一共享模块；池 olean `GenericSound 890661e1…`、`Wt0InstanceND 9ed6158e…`、`Wt0Check b0f60529…` 与基线逐字节同（编排者亲验哈希）；`hcheck0` 标准三 22.18 s / 7.50 GB / 251.1 G。
  ⑤ **偏差（DELIVERY）**：`dErr` 用全二重和（同精确值）、`Sem` 623 行（超 600 一行）、无具体 `stepMatan`（同 3D，tag 8 在实例层）、probe 用 sqrt、Taylor 重述（3D 语句不能实例化到 n≠3）、op=9 仅 arm 1。
  ⑥ **Step 4 剩余**：`matanSJetN` ~70 行、6D emitter、`checkCell6` ~60 行、首个真实 6D 叶实测（matan 6/叶 + terminal 未测，**73 s/叶 [EST] 仍 open**）。
- **2026-11-29（用户裁决“都发”：wt0 80-pass 生产 + 6D Steps 1–3；两车道已发消息）**：
  ① **`wt0-cell-80-w1`（≤1 Lean）**：Phase 0 先在 4.36 用 `nli-436-depth-fix-w1` 的 4-hunk 修法 + P3 拼完整叶并实测；出现非单点结构问题才回退 4.32（用户已授权）。Phase 1：80 pass（per-pass cQ/wQ + 9 sqrt 端点、共享 DAG/对齐），先 3/10 pass 样本 checkpoint。Phase 2：79 glue + `nliCell3QZECFICwt0` bank 接线；标准三/零 sorryAx；报 D5/D3/D4。
  ② **`nli-6d-lift-w1`（≤1 Lean；4.36）**：A′ Steps 1–3（数据层 ~600 / step 引理 ~500 / `checkNLI6_sound` + 小型 6D decide ~900；`Jet(n)` full-matrix `e`、`List.finRange` fold、只在 n=6 实例化、3D 路径 byte-identical）；不做 Step 4；每 Stage ≤600 行且 3 轮 checkpoint。
  ③ **并发/边界**：两条 Lean，槽位 2/3；主仓只读；不碰 wt1/221/QITNPEA；生成代码豁免 450 行，手写仍受限。
- **2026-11-29（`nli-436-depth-fix-w1` 收线：4.36 maxRecDepth 已解决，无需回退；wt1 提限不是 Dlt 驱动）**：
  ① **回执**：≤1 Lean；快照 `~/c17_backup/lane_snapshots/nli-436-depth-fix-w1/`（198 文件，SHA **198/198**）；编排者独立复编固定文件 **22.94 s / 274.3 G / 7.60 GB / 0 error**，`wt0_generic_pass`/`hcheck0`/`hstep0` 标准三；主仓零改动。
  ② **wt0 wrapper 修复（proof-only 4 hunks）**：最小复现 `Repro.lean:17` 的 elaboration maxRecDepth（需要 **1140–1145**，默认 1000）；`hstep0` 两处 `simp only [sStep0]` 后加 **`dsimp only [ctx0]`**，最终定理改 **`@checkNLI2_sound pre0 wt0Cert ctx0 sStep0 hstep0 hcheck0`**。陈述 byte-identical、无 `set_option`、无新公理。olean 复现 `4d3d7ab3…`。**消费方注意**：常量在默认深度下不可直接当项用（`example := wt0_generic_pass` 仍失败）；用 `@checkNLI2_sound …` 重推或 `hcheck0`/`hstep0`。**矩阵**：只有 `@…`/`by exact @…`/`by refine @…` 可行；plain/`show`/`change`/`let`/`have`/`simpa`/`Eq.mp`/named args/`apply @`/`sStep0D`/`abbrev ctx0` 全失败；诊断 = 绑定器下 `sStep0`/`NNode2.op`/`nthOptG` 的 delta 展开。
  ③ **wt1 pilot 提限定性（ERRATA）**：提限**不是** Dlt 字面量驱动——`s_pos` 2^-200 需 1200–1300（2^-20 默认过）；`chk` 真数据 5000 过、4000 挂；把 `dltJS` 换成小合成 jet 后 4000 仍挂；全文件 8000 过（33.9 s/8.13 GB/标准三）。⇒ **Dlt 数据化不会去掉提限**（它只可能省成本）；2,000,000 是 ~250× 余量。wt1 pilot 的“剩余杠杆 #1”按此勘误。
  ④ **`DCMatan:714–718`**：4.36 tracked 源 `No goals to be solved`；`try push_cast`/`try ring` rc=0 标准三（`dMatanD_mem`/`matan_deriv_eq` 等），patch 干净可 apply。**必要且充分**。
  ⑤ **池 ERRATA**：`/tmp/nli436-base/pool` 的 `CellKit.olean` 旧于 pilot（缺 `Wt1Cell.checkPair`）；重建 `CellProbe15869` 须把 `/tmp/wt1-cell-pilot-436-w1/olean` 放 LEAN_PATH 首位；池 `DCMatan.olean` 来自 `htwo` 源。
- **2026-11-29（`wt0-cheap-432-w1` 收线：PASS；全叶均值 10.74×，优于接受带 11.8×）**：
  ① **回执**：≤1 Lean；4.32.2；快照 `~/c17_backup/lane_snapshots/wt0-cheap-432-w1/`（95 文件，SHA **95/95**）；编排者**独立从快照源重建 9/9 RC=0、0 error**（`Wt0Instance` 22.34 s / 7.33 GB；`Wt0AlignP` 58.62 s / 8.43 GB），亲跑 probe：`wt0_leaf_e2e`/`wt0_leaf_f263`/`sRoot_f263`/`hfP`/`wt0_generic_pass`/`stepMatan_sound` 标准三；`dMatan`=`[propext, Quot.sound]`；`dP3` 无公理；零 sorryAx；主仓零改动。
  ② **全叶**：`wt0_leaf_e2e : ∀ x ∈ w0Box, 0 < (sRoot wt0Cert ctx0 sStep0).f x`，**无假设**、结论逐字同；`Wt0Instance` 853 行在 4.32 原样编译（**4.36 的 maxRecDepth 阻塞在 4.32 不存在**，无需拆分）。
  ③ **D5（4 次）**：raw 22.21–24.92 s、net 18.63–21.34 s ⇒ **10.10–11.57×，均值 10.74×**；编排者独立重建 22.34 s → net 18.76 → **10.17×**。instr **279.2 G** vs 基线 320.35 G（**−12.9%**），decide 288.04→247.09 G。**优于用户接受的 11.8×**。
  ④ **正确性**：root slack 精确 **3.815766639793401367e−3**（`gen/repro_final.py` 复现，all-constant 变体 −1.559e−2 被拒）；`hcheck0` 默认限额 `decide +kernel` 通过；`dMatan` 节点 68/253 对模型 literal bit-exact；全链 9 模块干净池重建 rc 0。
  ⑤ **4.32 差异**：`Wt0MatanData`/`GenericSound` 与 4.32 基线逐字节同；唯一语义改动是 `dB1_le_hi` 改用已落库 `Kepler.NliBanks11.nb11_arctan_le_self`（4.32 Mathlib 无 `Real.arctan_le_self`，标准三）。
  ⑥ **边界/下一步**：未做 80 pass、79 glue、bank 接线。单叶已 PASS；**80-pass 生产线（含 per-pass cQ/wQ、9 sqrt 端点、79 glue、assembly）是独立车道，需再批**；6D Steps 1–3 仍待批。
- **2026-11-29（`nli-6d-step0-w1` 收线：A′ = GO；P4 是探针算错；73 s/叶 [EST] NOT CONFIRMED）**：
  ① **回执**：≤1 Lean；4.36 island；快照 `~/c17_backup/lane_snapshots/nli-6d-step0-w1/`（182 文件，SHA **182/182**）；编排者独立复编 **P4b/P5 RC=0、0 error**；主仓零改动。
  ② **判词**：**A′ GO**。P4 原“失败”是探针 RHS 写成 `2` 而 `roundQI` 存 `2*2^256`——`decide` 已完整归约只是判 false；修正后 full-matrix `e : Fin n → Fin n → QI` 在字面 n=6 下 4 例全闭合（含转置访问 `eL 1 5`），**3.24 s / 38.1 G / 5.88 GB，默认限额**。P1 `Finset.sum` PASS（补 2 import）；P2 fold PASS；P3 triangular PASS；P5 generic `clm_apply_eq_sum_coordN` PASS（标准三）；P6 split：`∑` on `QR` **无法陈述**（缺 `AddCommMonoid`，实例问题非内核）⇒ 数据面用 `List.finRange` fold。Clone B 也过（3.21 s）但不必退。
  ③ **6D 数据节点成本**：`dAdd ≈1.6 ms`、`dMul ≈2.5 ms`（200 节点链，真实量级 `~2^250`；3D 对照 1.2/3.7 ms，**3D/6D 在测量精度内不可分**）；RSS 由 import 决定（5.88 GB），节点本身不加内存。
  ④ **对预研的勘误**：**73 s/叶 [EST] NOT CONFIRMED**——其算术项 `0.06×3.05×258≈47 s` 比实测数据面（258 节点 ≈0.4–0.65 s）高 70–115×；即便按 3D 折叠残差外推，6D 算术块 ≈6 s。叶级 73 s 只可能由 `matan`+terminal 主导，**Step 4 必须实测**；41 债 440 h 的 `[EST]` 因此偏保守，先不据此排产。
  ⑤ **下一步**：6D 主车道 Steps 1–3（A′ 数据层/step 引理/fold+soundness，约 1,150–1,300 行 + 666 rename）待批；Step 4 首债实例另发 emitter lane。
- **2026-11-29（用户裁决：接受 wt0 全叶 ≈11.8×；发 `wt0-cheap-432-w1`）**：
  ① **裁决**：接受 cheap matan P3 的 **≈11.8× 全叶 D5**（OVER-BAND 例外，仅 wt0；3× 带不变）。记录口径：raw ≈25.3 s / net ≈21.8 s，对 HOL 1.84385 s/pass。
  ② **发车**：`wt0-cheap-432-w1`（≤1 Lean；**4.32 回退**，用户已授权 maxRecDepth 无解时回退）：P3 从 4.36 移植到 4.32，重建 `Wt0Instance`/`Leaf`/`LeafF263`/`Wt0AlignP`/`sRoot_f263`；全叶无假设、逐字同；标准三/零 sorryAx；实测 raw/net D5；slack 3.815766639793401367e−3。**本轮只做单叶**；80 pass + 79 glue + bank 接线是后续独立车道（需再批）。
  ③ **边界**：不碰 6D/wt1/221/80-cell；主仓只读；不提限；止损 450 行/3 轮。
- **2026-11-29（`wt0-matan-cheap-w1` 收线：Phase 0 GO、Phase 1 闸 FAIL；全叶 ≈11.8×，非 8.96×）**：
  ① **回执**：≤1 Lean；4.36 island；快照 `~/c17_backup/lane_snapshots/wt0-matan-cheap-w1/`（119 文件，SHA **119/119**）；编排者独立 probe：`hcheck0`/`hstep0`/`stepMatanBox`/`matanSJet`/`stepMatan_sound`/`dMatan` 全标准三、`dP3` 无公理、零 `sorryAx`；`stepMatanBox` 的 10 通道形状保留（数据常量换成 `dP3/dB13/dB1/dB2`，最终叶陈述不变）；主仓零改动、SORRIED −0。
  ② **Phase 0（零 Lean，GO）**：v 通道可宽 δ* = 0.136/0.164/0.137/0.444/0.608/0.595（68/122/172/206/229/253），最小 **≈27% 值尺度**、≥5.75× 现值宽度；e 通道最不敏感（δ*=1 仍有余量）；slack 对 δ **严格线性**；ideal-box floor **6.714e−3**，shipped P9 只花 2.01e−3 ⇒ **2.2 s/node 不是精度买来的**（修正我之前的假设）。**可复算缺口（UNRESOLVED）**：最终 3.8158e−3 的全常数变体脚本未随快照；编排者跑 `phase0b.py` 得候选 P3gmd 4.407e−3 / P3gmdC 3.922e−3 / P3constBf 4.355e−3（趋势一致），已请车道补模型+日志并重算 SHA。
  ③ **Phase 1（P3 表示）**：`uC.value` 用已落库 `lk_matan_direct` 的 **P3 hull**（order-3/5），`first`/`second` 用常数 `[-1/3,0]` / `[0,2/5]`，`uB.value=[0,1]` 常数且不进入 10 通道；root slack **3.815766639793401367e−3（基线 4.703e−3 的 81.1%）**，`hcheck0 = true`；**编排者亲跑 `gen/repro_final.py` 复现精确值**（SHA 123/123）。**负结果**：全常数 value 变体（value `[0,1]`）slack **−1.559187e−2 ⇒ FAIL**，value 必须保留 P3 hull。`phase0b.py` 候选 P3gmd 4.407e−3 / P3gmdC 3.922e−3，趋势一致。
  ④ **成本（实测，4.36 同口径）**：`Wt0Check` 23.32→**20.08 s / 230.7 G**（旧 265.3 G）；六节点合计 12.77→**9.53 s / 105.6 G**（2.13→**1.59 s/node**）；全字面量 floor 10.55 s/125.1 G。
  ⑤ **闸 FAIL**：六节点 ≤3 s、net ≤11 s 均未达。**残余 9.5 s 是冻结的 `hComp matan` Hessian 形状本身**——6 条 `(uB.second×PBq_j)×PBq_i + uB.first×e_ij`，PBq ~520-bit、乘积 ~1040-bit、每节点 10 次 `roundQI`；换到最便宜 box 仍 ~1.5 s/node。这是该表示的**实测下界**，不是数学 NO-GO；源级去重无效（与旧 lane“sharing dPB 不付”一致）。
  ⑥ **单位 ERRATA（重要）**：lane 报的 **8.96×** 是 `Wt0Check` **decide 模块**口径（raw 20.08 / net 16.48 s）；wt0 债的全叶还要加 `hstep0`（41.56 G）与 wrapper/最终应用（≈13.5 G）⇒ 投影 **≈285.8 G ≈25.3 s raw / 21.8 s net ≈11.8×**。旧 13.5× → 新 **≈11.8×**（−13%），不是 8.96×；引用必须写单位。
  ⑦ **后续**：wt0 单叶仍 OVER-BAND（>3×，也超 5× 特批面）。若继续追，唯一剩余杠杆是**改表示**：scalar-curvature 通道（6 Hessian → 1 标量曲率界，10→5 通道），先用 `gen/model.py` 做零 Lean 斜率探针；不改表示则 wt0 停在 ≈11.8×。4.36 wrapper 仍 maxRecDepth（见 `nli-436-depth-fix-w1`）。
- **2026-11-29（用户裁决：发 6D Step 0；maxRecDepth 尽量解决，实在不行回退 4.32）**：
  ① **`nli-6d-step0-w1`（≤1 Lean；4.36；已发消息）**：编译 `probe/P1–P6`（229 行），判 `Finset.sum`/`List.finRange`/triangular `e`/**full-matrix `e`（P4 生死项）**/generic rename/generic def at n=6；P4 fail ⇒ 实测 clone B；附 ≤100 行 6D 单节点成本探针。禁提限；200 行/2 轮。
  ② **`nli-436-depth-fix-w1`（≤1 Lean；4.36；已发消息）**：最小复现 wt0 wrapper；系统尝试 named args/`show`/`refine @`/`let`/`Eq.mp`/`abbrev`/显式 sStep/`conv`/重构 binder 呈现（逻辑陈述不变，签名变化逐字报告+互转）；交付物禁 `set_option`。定性 wt1 pilot 提限是 Dlt 字面量还是 fold 深度（只判定）。无解出 `FALLBACK.md`（4.36 干净面 vs 4.32 wrapper + 消费方拆分用法）。止损 450/3。
  ③ **并发**：matan-cheap + 上述两条 = **3 Lean 上限**；主仓只读；两条都不碰 221/80-cell。
  ④ **工具链政策**：用户新授权——4.36 是默认，但 maxRecDepth 实在无解时 wt0 leaf wrapper **可回退 4.32**；回退面与消费规则以 `FALLBACK.md` 为准。
- **2026-11-29（`nli-6d-lift-recon-w1` 收线：推荐 A′ generic-style `Fin n`、只实例化 n=6；41 条债 440 h [EST]）**：
  ① **回执**：零 Lean；快照 `~/c17_backup/lane_snapshots/nli-6d-lift-recon-w1/`（23 文件，SHA **23/23**）；主仓零改动。
  ② **选型**：**A′**——`Jet(n)` = `v : QI` + `g : Fin n → QI` + **full** `e : Fin n → Fin n → QI`（数据无 dependent proof；`JetEq` 去掉 `h : j ≤ i`），generic `d*`/`step*` 语句但只在 `n=6` 实例化，3D `JetD`/wt0 路径 **byte-identical**。理由：没有 4/5/8D 债；避免把唯一已测 3D 叶（24.0 s/251 G）放回 4.36 已失败的 soundness 应用关键路径；full-matrix Hessian 同时降 elaboration 深度；arm/sqrt 字段可直接进新 record。行数 A′ **1,150–1,300** + 666 rename + 150 probe（clone B 1,912–2,200）。
  ③ **审计**：17 文件 / 1,254 声明 / 8,684 行；core+tag8 = **325 decls / 4,256 L**（FREE 235/2,175、BINDER 21/666、INDEX 60/1,318、STRUCT 9/97），逐声明 `AUDIT.tsv`。
  ④ **成本**：`f_arith = 3.05`（2.80 add → 3.33 inv/sqrt）、`f_matan = 1.94`（P9/gM/gMD/gMDD 标量链不随 Hessian 增），聚合 **2.55** ⇒ **census ×2.5 数值对、理由错**。6D wt0-class 叶 **≈73 s [EST]**（3D 实测 28.41 s）、6D bank 中位 181 s（23–290）；42 债 **5,338 h [EST]**（4,975–5,755），WKGUESB 4,898 h ⇒ **其余 41 条 440 h**（410–475）。
  ⑤ **Step 0（未编）**：`probe/P1..P6`（229 行）回答 `Fin n`/`Finset` 归约；P4（full-matrix `e` 在 `decide` 项里）失败 ⇒ A′ 死、退 B。`WORKORDER.md` 给结果→选型决策表；Step 1–3 一条车道（4.36、island、≤450 L/闸），Step 4 需新 `nli-6d-emitter-w1`。
  ⑥ **风险**：`Fin n`/`Finset` 归约；**4.36 maxRecDepth 墙**（28 通道更重；PAUSE，绝不提限）；单箱一模块时 olean **50–80 GB**；6D per-box RSS 8–12 GB ⇒ **≤2 并发**。
  ⑦ **ERRATA**：checker 资产**只在快照/pool**，主仓 git 无 `Wt0JetKit.lean`/`GenericSound.lean`（`git log --all` 空，`ba632657` 仅 docs）⇒ 任何 6D lane 必须从快照 source 建，最终需一个 landing lane；`branch_pos` 不需要 checker 终端（= `dSlackOk` on `add(cst c, expr)`）。
- **2026-11-29（`wt1-cell-pilot-436-w1` 收线：NO-GO；33.3 s vs 28.98 闸，且依赖提限）**：
  ① **回执**：≤1 Lean；快照 `~/c17_backup/lane_snapshots/wt1-cell-pilot-436-w1/`（132 条，SHA **131/132**，唯一失败是 `SHA256SUMS` 自哈希项）；编排者用其 4.36 池独立 probe：`Top_pos`/`chk`/`pairOK`/`fun_eq`/`box_eq_w1F3Z` 全标准三、零 `sorryAx`；`Top_pos : ∀ x ∈ D, 0 < w1F3Z x`；主仓零改动、SORRIED −0。
  ② **闸双 FAIL**：`t_box` **32.84 / 33.77 s**（阈值 28.982，均值 33.3）；同日 4.36 L1 **47.35 s（590.9 G instr）** ⇒ 比值 **0.694 / 0.713**（阈值 0.476）。RSS 8.13 GB、0 error、olean 2,745,056 B vs L1 3,391,440 B（0.81×）、源码 101,869 B/箱（0.35×）、instr 348.3 G（0.589×）。
  ③ **信任违规（决定性）**：`maxRecDepth 2,000,000` + `maxHeartbeats 32,000,000` 是必需的——删除后 4.36 在 `s_pos/s2_pos` 与 **`chk` decide 本身** rec-depth 失败。与姊妹车道的 4.36 最终应用超深一致：**本形态在默认深度下不可收**。
  ④ **4.36 迁移资产（GO 部分）**：46/46 闭包模块 single-file island 全 RC=0（≈700 s 串行；最重 `NliBanks20` 169.2 s；RSS 6.0–6.6 GB）；**1 处 proof-only 源修**：`DCMatan.lean:714-718` 的 `convert h using 1; push_cast; ring` 在 4.36 已无目标，改 `try push_cast; try ring`（陈述不变）。`env.sh` + 76 copied + 46 self-built oleans 在快照。
  ⑤ **归因**：`§0+§2+§3a/§3b+数据+checkPair decide` 27.79 s；同文件 shape-only（DC 惰性）9.93 s ⇒ **fold DC 物化 ≈18 s**（recon 估 6.7–10）；soundness+terminal+桥 +5.4 s；两条对齐 `rfl` 3.3 s；**per-box 地板 29.89 s 仍超闸**。
  ⑥ **止损超**：手写 pilot 833 行（237+596）> 450；Dlt 角照抄 L1 §3a/§3b（131 KB）未数据化，是最大剩余项与提限来源；in-decide 通用 slack 两次失败，终端仍 L1 字面量。
  ⑦ **判词/后续**：NO-GO；**wt1 债已闭（L1 6.30×），本条只影响 cell 成本**，暂不续投。若重启，第一刀 = **Dlt 角数据化**（150–250 kit 行，估计 18–22 s 且去提限）→ Pt value-only → 对齐 shape-level → 字面量 `norm_num`。优先把 4.36 迁移图与 `DCMatan` 修法复用到 6D/其它债。
- **2026-11-29（`nli-checkcell-generic-w1` 收线：`checkCell_sound` 落快照标准三；4.36 共享池 READY；wt0 leaf wrapper 4.36 blocker）**：
  ① **回执**：≤1 Lean；快照 `~/c17_backup/lane_snapshots/nli-checkcell-generic-w1/`（184 文件，SHA **184/184**）；编排者独立 probe：`CellSound.checkCell_sound`/`checkCell_sound_glue`/`NLI2.checkBoxN_sound`/`checkCellN_sound`/`…_exists` 全标准三，`checkCell_sound_exists` = `[propext, Quot.sound]`；`GenericSound.lean` 与 `wt0-dmatan-w1` 快照 `cmp` **IDENTICAL**；共享池 manifest 从 `/tmp/nli436-base` 复验 **138/138 OK**；主仓零改动。
  ② **Step 0 闭包（4.36）**：13 个 Kepler 模块，7 缺失全 RC=0 / 0 error / 0 sorryAx（`Wt0HOL2Kit` 3.62 s、`Wt0RoundKit` 3.31、`Wt0JetKit` 4.33、`Wt0MatanData` 3.49、`GenericSound` 3.85、`Wt0MatanSound` 3.42、`Wt0InstanceND` 4.09 + `Wt0Check` 24.03 s/251 G）；`Wt0JetKit` 必须用 `wt0-jet-box-w1` 1609 行版（含 `mem_of_QR_le`/`sqrt2_mem_of_QR`）。池 `/tmp/nli436-base/pool`（138 oleans，复制式、0 symlink，`READY` 最后写）。
  ③ **4.36 blocker（UNRESOLVED，范围=wt0 4.32 端到端 wrapper）**：`Wt0Instance` 的最终
  `wt0_generic_pass := checkNLI2_sound pre0 wt0Cert ctx0 sStep0 hstep0 hcheck0` 在 4.36 撞 elaboration `maxRecDepth`（tactic/term、改述 `ctx0.D`、`sStep0D` 重定型、abstract wrapper、`simpa [ctx0]` 均试过；禁 `set_option`）。`hcheck0`/`hstep0` 本身绿、标准三。消费方暂用 `Wt0Check.hcheck0` + `Wt0InstanceND.hstep0`；checker base 与 cell 层不受影响。
  ④ **Cell 层（Step 1）**：`CellSound.checkCell_sound` 对 `β/E` 全泛型（无维度/通道耦合）；
  `NLI2.checkCellN_sound` = `checkBoxN` + cover 组合，`checkNLI2`/`checkNLI2_sound`/`sRoot`/`NLICert2`/`NNode2` 未动。2–3 箱探针：每箱一次 `decide +kernel`，cell 用 `simp`+`rfl` 线性组装，无 cell 级 decide。
  ⑤ **打包实测**：真实 wt0 264 节点 **24.03 s / 251 G / 7.0 GB** per decide；3 箱同 cert **23.84 s**（kernel term sharing），不同箱可加；fold-only 11.5 s、终端 `dSlackOk` **+13 s**；合成 cert 到 1,200 节点/6 matan **6.64 s**，1,200 节点以下无节点上限。建议：一箱一次 decide；wt0 80 箱 ≈**32 min 串行 / 16 min 双车道**；wt1 221 箱 50–82 min（2–3 车道）；2 并发内存安全（6–7.5 GB/box vs 24 GB 帽）；221 箱一 decide 仍禁（加法耗时、无 checkpoint、单点失败）。**口径注**：24.03 s 是单个完整 cert 的 per-decide，「80 箱 32 min」是**不同 DAG/cert** 的上界；wt0 80 pass 共享 DAG 形状、仅常量不同（cell pilot 实测边际 7.10 s/pass），全量仍按 cell pilot 4.30× 口径（≈10 min + 固定），两者不冲突，引用必须写单位。
  ⑥ **ERRATA（同日，matan-cheap 闸）**：`wt0-matan-cheap-w1` 的 Phase 1 闸原写“≤7 s net”低于 non-matan 地板 **9.35 s net**，不可达；修正为**六节点合计 ≤3 s ∧ 全叶 net ≤11 s（≈6.0×；stretch ≤10.5 s）**。Phase 0 已判 **GO**（最小可宽 ≈27% 值尺度；P3gmd 预测 ≈0.25 s/node、slack 4.407e−3 = 基线 93.7%）。
- **2026-11-29（用户问“6d现在能发吗”；裁定：6D 主车道不发，先发零 Lean 预研 `nli-6d-lift-recon-w1`）**：
  ① **不发主车道的两条硬理由**：Lean 槽已满（wt1 pilot + checkCell + matan-cheap = 3 上限）；且两个设计前置未回——`CellSound` 的 cell API 形态、matan-cheap 的 6D 单价判词。
  ② **已发**：`nli-6d-lift-recon-w1`（零 Lean，不占槽）：逐声明审计 `Fin 3`/10 通道绑定 → 三案选型（泛型 `Jet n` / 6D 特化克隆 / 混合）→ 28 通道成本模型 → 与 cell/arm/终端/schema 的接口 → `WORKORDER.md`（Step 0 用最小探针回答 `Fin n` 内核归约）。
  ③ **顺序**：等 checkCell 与 matan-cheap 收线、槽位释放后，按预研推荐的选型发 6D 主车道；不在三条在飞车道里插队。
- **2026-11-29（`nli-checker-census-w1` 收线：42/47 债是 6D；下一道门是 6D jet lift，不是 tag）**：
  ① **回执**：零 Lean；快照 `~/c17_backup/lane_snapshots/nli-checker-census-w1/`（16 文件，SHA **16/16**）；编排者复算 `matrix.tsv` class **1/42/4**、round-trip **wt0 264/264 + wt1 152/152**、`opcost.tsv` 锚点与 `wt0-dmatan-w1/GATE.md` 逐项一致；主仓零改动。
  ② **分类**：① tags 0–8 覆盖 **1**（`nliCell3QZECFICwt0`，唯一 3D）；② 差新 tag **42**（`dih`/`atan2` arm 家族；1 条另需 `ite/bump`）；③ 形态不匹配 **4**（Ox3q1h 230 / TerminalV11 109 / LpIneqs 127 / Kcblrqc 28）；④ **0**。
  ③ **结构性发现**：42 条是 **6 维盒**，`NLI2.checkNLI2` 是 `Fin 3 → ℝ`（10 通道）⇒ **「零新 tag 可直接做的下一批」= 空**；先决条件是 **6D jet lift（28 通道）**，tag 不是瓶颈。wt1 的 `u·matan(u²)` 变换可消 `dih`，但只在 wt1 盒族验证过。
  ④ **成本**：`matan` **2.22 s / 26.8 G 每节点 [实测]**（wt0 6 节点 +13.3 s/+161 G），sqrt 2.86 G、inv 0.25 G、mul/add/sub 0.62 G；**matan 主导 41/42 条**（wt0 46%，RQWUDDU 26%）。42 条算术债总 `[EST]` **≈2,084 h（3D）/≈5,210 h（6D）**，其中 WKGUESB 独占 **1,912 h** ⇒ 其余 41 条约 **172 h / ≈430 h**（与 HOL ~5,000 CPU·h 同量级；wt0 13.5× 是单叶结论，不是全战役结论）。
  ⑤ **排期（仅输入）**：T0 6D lift → T1 `matan_arm` 字段（12 ids，非 12 tag）→ T2 `dih`/变换 → T3 sqrt `Nat` 见证 → T4 `ite/bump` → T5 析取终端 → T6 registry。Cheapest-5（6D 后）：RQWUDDU 0.01 h、BIXPCGW7… 0.43、QITNPEA1_1_1 0.44、PEMKWU 0.53、ZTGIJCF4 0.55。Schema v0 缺口 G1–G11 入 `SCHEMA_GAPS.md`。
- **2026-11-29（用户裁决：发 A1+A2、B2、wt0-matan-cheap；三车道已发消息）**：
  ① **`nli-checker-census-w1`（零 Lean；A1+A2 合并）**：47 债 tag/形态/**算子成本**矩阵（新增成本列：matan ≈2.2 s/node 是实测锚点）+ 证书 schema v0 + wt0(264)/wt1(152×2) round-trip。判词只作排期输入，不做数学判定。
  ② **`nli-checkcell-generic-w1`（≤1 Lean；默认 4.36）**：Step 0 先把 4.36 island 闭包（Wt0RoundKit/Wt0JetKit/LeafKit/LeafGenKit/W1aFJet/GenericSound…）建好并发布只读池 `/tmp/nli436-base/pool`（`READY` 最后写）+ `MIGRATION_MAP.md`；Step 1 落参数化 `CellSound.lean` + `NliCellSound.lean`（复用未改陈述的 `checkNLI2_sound`）+ 2–3 箱 decide 探针 + `CellPacking.md`。
  ③ **`wt0-matan-cheap-w1`（≤1 Lean；默认 4.36）**：Phase 0 零 Lean 用 `gen/model.py` 做 6 节点分通道 slack 灵敏度（<5% 即 NO-GO 收线）；Phase 1 才写 Lean（endpoint+单调 hull 或降阶+余项），闸 ≤0.5 s/node ∧ leaf ≤7 s net。
  ④ **并发**：wt1 pilot + B2 + matan-cheap = 3 Lean 上限；A1/A2 零 Lean 不占槽。`wt0` 80-pass cell 仍冻结（4.30× 为 oracle 形态）。
- **2026-11-29（`wt0-dmatan-w1` 收线：6 个 matan 节点全部无条件；tag 8；代价 +13.3 s/叶 ⇒ wt0 单叶 ≈13.5× HOL，5× 基数作废）**：
  ① **回执**：≤1 Lean；快照 `~/c17_backup/lane_snapshots/wt0-dmatan-w1/`（177 文件，SHA **177/177**）；编排者**从快照源码独立重建** 9 模块 **9/9 RC=0 / 0 error**（`Wt0Instance` 25.73 s / 7.36 GB；`Wt0AlignP` 59.70 s / 8.43 GB），亲跑 `#print axioms`：`wt0_leaf_e2e`/`wt0_leaf_f263`/`sRoot_f263`/`hfP`/`wt0_generic_pass`/`stepMatan_sound`/`stepMatanBox` = 标准三；`dMatan` = `[propext, Quot.sound]`；`dP9` 无公理；零 `sorryAx`。主仓零改动、SORRIED −0、未落库。
  ② **陈述不变**：`#check` 输出与 baseline 独立 diff **IDENTICAL**（9 条通用声明）；`GenericSound` diff = 13 行（1 import + `| 8 =>` 分支 + docstring）；`MatanOracle` 删除；leaf 由 6 假设 → **0 假设**，结论 `0 < (sRoot wt0Cert ctx0 sStep0).f x` 与 baseline 逐字同。无 `axiom`/`sorry`/`admit`/`native_decide`、无 `maxRecDepth`/`maxHeartbeats`（源码 grep 仅命中 docstring）。
  ③ **代价（实测）**：leaf `Wt0Instance` 12.33 → **28.41 s / 320.4 G**；decide-only 10.96 → 24.35 s；六个 `dMatan` 节点 **+13.3 s / +161 G ≈ 2.2 s/node**。root slack 6.3038537656581e−3 → **4.7030352588378855e−3**（保留 **74.6%**），`dSlackOk = true`；node 229/253 的 bracket 从 emitter 精确区间（0.742–0.778 / 0.739–0.766）变宽到 **0.666–0.862 / 0.629–0.879**（数据驱动只能用 child 外舍入区间）。
  ④ **判词 / ERRATA**：lane 报 “≈11.7×” = 5.07 × 28.41/12.33，**把 net 比率乘了 raw 墙钟比**；按与 5.07× 同一 net 口径（raw − import 地板 3.58 s）复算 = 24.83 / 1.84385 = **13.5×**（raw 15.4×）。**用户已批的 5× 只覆盖 oracle 形态，而 oracle 形态不能关 wt0 债** ⇒ wt0 当前 **OVER-BAND**。cell pilot 4.30× 同为 oracle 形态；80-pass cell 含 dMatan 外推 **≈11.9×** ⇒ **#38（wt0 80-cell 全量）在 matan 成本解决前不得派单**。
  ⑤ **下一步（待批）**：`wt0-matan-cheap-w1`——六节点占净成本 ~50%，两条未测杠杆：① 降阶 + 余项（slack-aware；先用 `gen/model.py` exact 模拟器做零 Lean 灵敏度，看 bracket 可宽多少）；② endpoint/monotone hull（`DCMatanMono` 形态，wt1 已用于 6 matan）。闸：≤0.5 s/node ∧ root slack > 0 有裕量；目标 leaf ≤7 s net（≈3.8×），stretch ≤5.5 s（3×）。
- **2026-11-29（用户裁决：NLI 新车道默认 Lean 4.36；批 wt1 1 箱 pilot）**：
  ① **工具链**：新 NLI 车道（当前仅 **wt1 / wt0**）默认 **Lean 4.36.0 + Mathlib `fc4f59e`**；缺的 4.36 olean/依赖就地补（单文件 island，禁 `lake build`）。既有 NLI 代码不触碰可不动，需要时 case-by-case migrate；不要求全 NLI 一次性升级。已入 `AGENTS.md` §1。
  ② **发车**：`wt1-cell-pilot-436-w1`（≤1 Lean；1 箱 `W1DC_15869_LLLLLLL_zero_0`；默认 4.36；闸 `t_box ≤28.98 s`；标准三/零 sorryAx；止损 450 行/3 轮；迁移修法另报）已发消息；主仓只读。
  ③ **边界**：不碰 221 量产/glue；不走 4.32 olean；不改陈述/定义（除 SF/DEF-FIX）。
- **2026-11-29（`wt0-cell-pilot-w1` 收线：PASS；cell D5 4.30×；对齐可共享、cQ/wQ/sqrt 端点不可共享）**：
  ① **回执**：≤1 Lean；快照 `~/c17_backup/lane_snapshots/wt0-cell-pilot-w1/`（43 文件，SHA 43/43）；编排者独立复编 `CellPilot` **25.76 s / 312.7 G / 6.90 GB / 0 error**；`ProbeAx2` 全标准三、零 `sorryAx`；主仓零改动、SORRIED −0、未落库。
  ② **共享边界**：函数/DAG 形状/`hfoldP`/`hpos`/`hpre`/`sRoot_f263` 对齐可共享（`sRoot_f263_share`，无 per-pass `Wt0AlignP`）；**9 个 sqrt 节点的四端点与 cQ/wQ 必须 per-pass**。exact replay：pass-0 节点共享 **79/80 失败**（node 44 `dSqrtOK`）；union-widen **61/80 失败**；cell-wide 单 pass slack 失败。R1 卡“DAG/cQ/wQ cell-shared”假设被推翻。
  ③ **D5**：cell module marginal **7.10 s/pass**；`(80×7.10+58.35+4.60+3.38)/147.508 = 4.30×`，在 5× 接受内。若 per-pass 对齐则 **35.5×**；共享对齐是关键。
  ④ **D3/D4**：cert 源 7.5 KB/pass → **603 KB/cell**（R1 卡 24–58 KB 的 10–25×）；cert olean 155 KB/pass → **38 MB/cell**（R1 0.07–0.35 MB 的 108–542×）；full pass olean 479 KB/pass → 63.9 MB/cell。R1 卡的 cell D3/D4 目标未达，原因同上。
  ⑤ **残余**：仅 3/80 passes kernel-checked，其余 77 由 exact replay；per-pass context proofs 可模板化但未模板化；6 matan 仍假设；79 glue 未动。
- **2026-11-29（`wt1-cell-checker-recon-w1` 收线：GO pilot-gated；D5 中心 2.29× / 4,886 s）**：
  ① **回执**：零 Lean；快照 `~/c17_backup/lane_snapshots/wt1-cell-checker-recon-w1/`（10 文件，SHA 全验）；主仓零改动、SORRIED −0。
  ② **算子集**：152 节点/箱 = 16 叶（3 coord + 4 constDC + 4 constI + 5 constQ）+ 87 mul + 21 add + 9 sub + 13 inv + 6 matan；**无 sqrt/atan/log2/ite 树节点**。需 **12–13 个新 tag**（7 matan value + 5 matan partial + 1 Dlt corner），全部落在已落库 `_mem` 引理上。
  ③ **cell 形态**：`checkCell := bs.all checkBox`；每箱一次小 `decide`（全体 221 箱单 `decide` 外推 ~1.5 TB RSS，禁止）。`Wt1Glue.cover_all_flat` 无需重做，只加 `∀ b ∈ allCerts` 对齐。`checkCell_sound` = `List.all` + `fold_sound` + per-tag `stdStep_sound` + `dcT2_pos` + cover。
  ④ **D5**：落库 60.84 s/箱 = 非根 36.91 + 根事实 13.3 + 终端 0.48 + import 2.45–3.66；cell 去掉声明面/import，fold 只算一次。中心 **22.11 s/箱 × 221 = 4,886 s = 2.29×**；乐观 1.40×、保守 2.85×；M1 形态 32.62 s/箱 = **3.38× NO-GO**。3× cell 预算 6,405 s / 28.98 s per box。
  ⑤ **D3/D4**：D3 43.5×→~2.9×（cover 3,010,287 B = 62%，地板 1.82×）；D4 3.63→~1.8 MB/box（0.50×）。对齐 `fEval = w1F3Z/O` 箱无关，2×57.3 s 一次。
  ⑥ **pilot**：1 箱 `W1DC_15869_LLLLLLL_zero_0`；闸 `t_box ≤28.98 s` 且 `t_box/t_L1_same_day ≤0.476`；2 个回归箱（one-mode + `dMatanDHullCross`）；止损 450 行/3 轮。**4.32.2 only**（4.36 无 TaylorSecond olean，不得 `lake build`）。
- **2026-11-29（发 `wt0-dmatan-w1`：补 matan/atan tag，discharge 6 个 MatanOracle）**：
  ① **回执**：≤1 Lean；已发消息；用户明批「补 checker tags：发车」。
  ② **目标**：加 matan/atan tag + `dMatan` soundness，复用 `matan_endpoint_bracket`；discharge wt0 6 个 `MatanOracle`（68/122/172/206/229/253），终局 leaf 无条件；不改 `checkNLI2` 陈述；标准三/零 sorryAx。
  ③ **边界**：不碰 80-cell/glue；止损 450 行/3 轮；主仓只读、不落库。
- **2026-11-29（用户裁决：接受 wt0 5× 并启动 cell；P3 现状勘正；发 wt1 cell checker 侦查）**：
  ① **5× 例外**：用户明批 wt0 D5 **5.07× HOL** 作为 3× 带例外；仅限 wt0，不推广到 47 债。对齐 `Wt0AlignP` 57.3 s / 1.31 T / 8.51 GB；若 264 节点/cQ/wQ cell-shared 则一次付，80 pass + 一次对齐 ≈**5.46× wall**。
  ② **`wt0-align-w1` 收线 PASS**：默认 `maxRecDepth=1000` 下 `sRoot_f263 : (sRoot …).f = f263`；`wt0_leaf_f263`/`wt0_leaf_f263'` 标准三；`wt0_leaf_generic` byte-identical；编排者独立复编 **57.30 s / 1.31 T / 8.51 GB / 0 error**。**ERRATA**：根因是 **`List.length`**，不是 `Nat.sub`（字面量 `0 = 263-1-262 := rfl` 通过；`bigL.length = 264 := rfl` 失败）；`idxAt` 同时绕过 length/sub。
  ③ **P3 现状勘正**：W3 cases-swap 于 **2026-11-23 已批**；首案 `C2125338128M` 已落库 `ce1b9c87`（132-shard/46,099 叶/95,022 行 → 729 系数 Bernstein 单证书 + 16,275 行，**−78,747 行 / −82.9%**）；剩余四族 `C4680581274deltacayleytr0`/`C6184614449`/`C2073661826`/`CJNTEFVP_1` 仍旧 shard；`shard-math-roadmap` 的“未批缓行”已过期。
  ④ **发车**：`wt0-cell-pilot-w1`（2–3 pass cell packaging；≤1 Lean；确认对齐 shareability + cell D5）与 `wt1-cell-checker-recon-w1`（零 Lean；wt1 221 箱 checker 的算子/cover/D5/kill conditions）已发消息，并行；主仓只读、不落库。
- **2026-11-29（`wt0-fused-checker-w1` 收线：NO-GO；fused net-neutral 9.2–9.8 s；unsound ceiling 8.50 s > 5.53 s；3× 在本架构不可达）**：
  ① **回执**：≤1 Lean；快照 `~/c17_backup/lane_snapshots/wt0-fused-checker-w1/`（162 文件，SHA 全验）；编排者独立复编 `Wt0Fused` **13.25 s / 160.61 G / 6.83 GB / 0 error**；主仓零改动、SORRIED −0、未落库。
  ② **结果**：fused `Wt0Fused` net **9.2–9.8 s / 119.6–119.8 G** vs baseline 9.82–9.87 s / 118.9–119.1 G ⇒ **净中性（instr +0.4%）**；`FusedSound.lean` 457 行、`checkNLI3_imp_checkNLI2` 标准三；`checkNLI2`/`Wt0Instance` byte-identical。fused 在隔离 check 里确实便宜（81.1 vs 85.1 G），但实例被 Hessian 通道吃回。
  ③ **决定性上界**：unsound ceiling（所有 inv/sqrt side-condition 去掉）仍 **8.50 s / 103.7 G = 4.6× HOL**，比 5.53 s 高 **1.54×** ⇒ **任何 fused-read 变体都进不了 3×**。分解：fold 22.8 G；单个 Hessian 通道 **56.9 G**；`dSlackOk` +62.3 G；elaboration 2.7 s；侧条件重算 15 G。`Ent` 缓存设计在默认 `maxRecDepth` 撞限，已否决（不提限）。
  ④ **剩余唯一杠杆 = DAG 分段**：slack 成本对深度超线性（prefix 224 nodes 21.6 G vs 264 nodes 85.2 G；**last 40 nodes 63.6 G**）。在 ~20 个 boundary literal 处切段、每段一次 `decide`、用 `fold_sound` 抽 root `JetEq` 粘合；需 generic root-`JetEq` 提取 + 分段实例 **~250+ 行**，超本轮 stop-loss，**待用户批**。
  ⑤ **判读**：wt0 仍 5.07× HOL；3× 带下 OVER-BAND。fused 不是路；下一步只有「分段」或「接受 5.07× 例外/换表示」。
- **2026-11-29（用户明批「Wt0直接做吧」：发 wt0 fused checker + AlignKit idxAt 两条 Lean 车道）**：
  ① **回执**：`wt0-fused-checker-w1`（≤1 Lean；目标 net ≤5.53 s/pass = 3×；fused single-read；不改 `checkNLI2`；止损 450 行/3 轮）与 `wt0-align-w1`（≤1 Lean；`idxAt` + 字面位置 + invariant；默认 `maxRecDepth`；终局叶回归 `f263`；止损 450 行/3 轮）均已发消息，并行；主仓只读。
  ② **边界**：不落库、不闭债；6 matan 假设、无 80-cell/glue；禁 native/sorry/axiom/提限；两条各 ≤1 Lean，总 ≤3。
  ③ **判读**：fused 若 ≤5.53 s 则 wt0 进 3× 带；若仍 ~7 s 则记 NO-GO（3.8×）；align 若在默认深度闭合则 `(sRoot …).f = f263` 可落地。
- **2026-11-29（`qitnpea-centered-card-v2` 收线：OVER-BAND，记录并暂停；D5 33.5×–121.2× HOL）**：
  ① **回执**：卡 v2 完成；零 Lean；快照 `~/c17_backup/lane_snapshots/qitnpea-centered-card-v2/`（6 文件，SHA256SUMS 5/5）；主仓零改动、SORRIED −0。
  ② **D5**：73 叶合计墙钟 **33.5×–121.2× HOL（point 66.3×）**；CPU 口径 **250×–905×**；3× 带只允许 **1.8–6.5 叶**，73 叶超 **11–40×**。模型：M1 卡片 v1 每叶 459.97–1332.33 s × 73 = 33.5–96.9×；M2 节点×通道 910.96 s/叶 × 73 = 66.3×；M3 仅通道 1665.41 s/叶 × 73 = 121.2×。
  ③ **其余维**：D1 `STRUCTURAL-DIFF`（73 证书 vs 309+308；sound 312+311；1 叶死，R3 72.708346 = 预算 2,156.6×）；D2 `STRUCTURAL-DIFF`（105 通道 × 227 节点 vs 28 × 415；扁平 0.877×、节点计 0.480×）；D4 `STRUCTURAL-DIFF`（单叶 olean 444,822,416 B 实测；center 66.6 GB [EST] vs literal 下界 106.2 MB = 627×）；D3 `UNRESOLVED`；D6 `UNRESOLVED`（未建）。
  ④ **判词**：整卡 **`OVER-BAND`**，按 2026-11-29 用户裁决记录并暂停，不投 Lean 战役；重启需用户明批。
  ⑤ **ERRATA（对 card v1）**：interval 通道不是单个有理数——实际 **182 有理数/节点**（28 点值 + 77 区间×2）；227 节点**包含** 13 个 poly 节点（415 − 201 + 13）；`QitnpeaTaylor6.lean` 只在 emitter-v2 快照、不在主仓。均不改判词。
- **2026-11-29（用户裁决：带宽 2×→3×「基本合格」；QITNPEA 记录并暂停；wt0 计划按 3× 重估）**：
  ① **带宽**：`AGENTS.md` §7.3 与 `docs/hol-parity-gate.md` §3 改为 ≤1.2× `PARITY` / 1.2–3× `WITHIN-BAND`（用户口径「基本合格」）/ >3× `OVER-BAND`（仅用户明批）。旧 2× 带下的判词保留为历史；新判词按 3× 重算。
  ② **wt0 影响**：generic checker 9.35 s = **5.07× HOL**，仍 >3×；但结构下界 5.1 s = **2.77× HOL < 3×**，所以 3× 新带首次高于地板。要进带需把 9.35 s 压到 **≤5.53 s**（3×），差 1.69×；lane 的 fused 估计 ~7 s（3.8×）不够，需更强单读或换表示。**不派 Lean，等用户批**。
  ③ **QITNPEA**：用户裁决「记录并暂停」。73 叶 / 0.877× / 根 R3 72.7083 入档；不投 Lean 量产；card v2（零 Lean，`hol-parity-analyst`）在飞，仅作记录。
  ④ **D5 cell 口径**：仍待用户批；按新 3× 带重算，cell 门槛 = 3 × 147.508340 = **442.5 s**（1.2× 仍 177.0 s）。当前 cell 751.5 s = **1.70× over 3×**。
- **2026-11-29（`qitnpea-delta-bernstein-w1` 收线：UNRESOLVED；根 R3 有限 72.7083、73 叶、内容 0.877×；1 叶仍死；≤30 需 affine）**：
  ① **回执**：`agent_3d7e0216` 完成；零 Lean；快照 `~/c17_backup/lane_snapshots/qitnpea-delta-bernstein-w1/`（64 文件，SHA256SUMS 63/63 全验）；主仓零改动、未落库、SORRIED −0。
  ② **根因勘正**：根盒不是 DELTA 松，而是 `sqrt`→`inv` 链的双重过估：`VB(sqrt(4x·DELTA))` = `[-112.3,298.0]` vs 真值 `[65.6,114.7]`。**natural operation ranges**（单调 sqrt/inv/atan、双线性 mul、和 add，与 Taylor 包络取交；两者都 sound ⇒ 交 sound）单独把 t=1/2 的 R3 从 9.082 压到 0.4192（21.7×），106→85 叶。
  ③ **exact poly nodes**：DELTA/delta4/4x·DELTA 用精确多项式节点（二阶偏导多线性 ⇒ E 通道精确；三阶偏导为常数 ⇒ T 通道点区间），再 1.04–1.41×；85→**73 叶**，节点 415→227。
  ④ **实测**：根 `R3_cert = 72.7083`（有限，但仍是 5.60× 预算 3.3716e-2 的 **2,156×** ⇒ 1 叶路线死）；自适应 73 叶、145 cells、73/73 CLOSED、max depth 10、最坏余量 −1.5195e-3；内容 **7,665 vs 8,736 = 0.877×**（node-aware 0.480×）。**编排者独立复跑 `DATA/dfs_p.py 900 24 … DELTA+D4+P 1`：145 cells / 73 leaves / 0 fails / 262.7 s，depth hist `{4:2,5:10,6:25,7:14,8:11,9:9,10:2}`、worst −1.5195e-3 / worst path 与车道输出逐位相同**（`/tmp/orch-delta-verify/`）。
  ⑤ **atan2 否决**：sound（0 validation failures）但 1.01–1.34× 更差；chained `P^-7/2 = P^-5/2·s^-2` 的 `s^-2` 在 sqrt 值包络上是 factor-3.1，而直接 `P^-7/2` 在 `P∈[4298,13159]` 上是 factor-52。
  ⑥ **≤30 gate**：UNRESOLVED（73 ∈ [30,106]）。λ-scan 显示 ≤30 需 λ≤0.28（R3 每 cell 均匀再压 3.6×）；point-value floor 4 叶 ⇒ 结构未封死，缺口是九项 summand 的 cancellation（root 13.64×、N13 22.06×），只有 affine/centred 跨 summand 表示能破。
  ⑦ **ERRATA**：`DELTA` 真值范围是 `[171.789482, 518.048343]`（两端点在角点取得），不是 `[171.8,580.3]`；580.27 是 mul-tree 包络上端。此前 probe 行的“真值 580.3”作废。
  ⑧ **下一步**：card v2 可按 73 叶/105 通道/227 节点/0.877× 写，但 73 > 30，需用户明批是否接受 73 叶目标；若坚持 ≤30，需另立 affine/centred 表示（通道数、emitter、checker 全变）。不派 Lean pilot。
- **2026-11-29（`wt0-generic-literal-w1` 收线：字面量路线 NO-GO，net 9.35 s = 2.6× over；根求值地板 ≈5.1 s > 3.7 s，2× 在本架构不可达；`f263` 对齐 BLOCKED、修法已定）**：
  ① **回执**：`agent_d0abcbf7` 完成；快照 `~/c17_backup/lane_snapshots/wt0-generic-literal-w1/`（66 文件；SHA256SUMS 65/65 匹配，仅自身条目不可自洽）；主仓零改动、SORRIED −0、未落库。
  ② **checker 自身 `dOp` 产出**：`gen/dump_lits.lean` 输出 264 jets 十字段；node 263 `v.lo.n` 与 `s_264` `gate_eval` 逐位一致（887509423340669686594694494730237286389804406886938015689178185715945181823）。此前 emitter/checker 通道错配（node 44 `e00/e10/e11`、45 `e11`、58 `e00`）不再出现。
  ③ **变体实测**：per-node 字面量 + `evalStep2` 校验 = **27.46 s / 344.4 G（2.1× 回归）**；per-node 字面量仅 elaboration（不校验）= 9.88 s / 148.2 G；root literal + `decide (rootLit = root)` = 13.64 s / 159.7 G（≈ baseline）；baseline 恢复后 13.16–13.21 s / 158.4–159.3 G / 6.83 GB。**编排者独立复编 `Wt0Instance.lean`：12.87 s / 159.2 G / 6.82 GB，rc=0，0 error**（probe import 3.52 s / 40.0 G）⇒ net ≈**9.35 s / 119.2 G**。
  ④ **地板判词**：kernel 无 memoisation ⇒ 字面量只省 projection、不省求值；`decide (rootLit = root)` 与 computed-root `dSlackOk` 同价 ≈5.1 s net。任何 sound root check 都要付这 5.1 s，**2×（3.7 s）在本 one-decide 架构下不可达**；“去掉未用梯度通道/单读 `dSlackOk`”最多再省 ~30%，仍 ≈7 s net。**这是 Gate 不可达，不是本轮未达成**；按 §7.3 需用户裁决（重定带宽 / 换表示 / OVER-BAND 特批），编排者不自批。
  ⑤ **`f263` 对齐 BLOCKED**：`AlignKit.lean`（248 行，标准三）已证 `fStepStd`/`stdStep_f`/`fold_map_f`/`sRoot_f_eq`；concrete `Fold fStep0 wt0Cert.nodes [] = some [f263, …, f0]` 在单 `rfl` 与 128 元累加器处均撞 `maxRecDepth`。隔离：`acc128.length = 128 := rfl` OK、`nthOptG acc128 125 = some f2 := rfl` OK、**`acc128.length - 1 - 127 = 0 := rfl` FAIL**（编排者用 128 个 def 独立复现）。根因 = `idxGetG` 的 `prev.length - 1 - i`（`Nat.sub` 非尾递归，深度 ∝ min(m,n)），不是函数展开。最小 sound 修法：`def idxAt (prev) (pos) := nthOptG prev pos` + 每节点位置 `k-1-n.a` 作字面量（浅 `Nat.reduceSub`）+ fold invariant `prev.length - 1 - n.a = pos`；不改陈述、不提限，属 `AlignKit` 一件 + 一条不变量。
  ⑥ **边界**：6 matan 仍为假设、`dMatan` 未做；无 80-cell/glue；零 native/sorry/axiom/提限；未闭债。下一步需用户裁决（④ 的 Gate 与 ⑤ 的修法 lane）。
- **2026-11-29（发 `wt0-generic-literal-w1`：cert 字面量 + `evalStep2` + `f263` 对齐；用户明批“好”）**：
  ① **回执**：`wt0-generic-literal-w1` = `agent_d0abcbf7`；≤1 Lean；已发消息；与在飞零 Lean DELTA 探针并行。
  ② **目标**：把通用 soundness 实例的 net 8.9 s 压到 ≤3.7 s。① cert 从 checker 的 `dOp`/`s_264` 产出（`dag_grid` 的 emitter 通道在 node 44 `e00/e10/e11`、45 `e11`、58 `e00` 与 checker 不同）；② cert 携带 per-node jet 字面量 + `evalStep2` 校验，消掉 `dSlackOk` 对 fold 的重复 force；③ 在默认 `maxRecDepth=1000` 下证 `(sRoot …).f = f263`（nf-alignment，不提限），终局 `wt0_leaf_pass` 仍关于 `f263`。
  ③ **边界**：6 个 matan 仍为假设、不做 `dMatan`；不做 80-cell/glue；禁 native/sorry/axiom/limits；止损 450 行/3 轮；主仓只读、快照 `wt0-generic-literal-w1/`；不闭债、不落库。
- **2026-11-29（`wt0-generic-sound-w1` 收线：`checkNLI2_sound` 闭合、425 行、标准三；实例 net 8.9 s = 2.4× over；修法预计 ~3.0 s）**：
  ① **回执**：`agent_b7bbbee2` 完成；快照 SHA 全验；主仓零改动、SORRIED −0、未落库。
  ② **通用 soundness 闭合**：`NLI2.checkNLI2_sound`（`GenericSound.lean` **425 行**）标准三、零 sorryAx；`fold_sound`/`stdStep_sound` 覆盖 tags 0–6，`stdStep` = 7 条 `step*`；wt0 实例 = **一个 `decide +kernel` + 一次应用**，264 个 `JetEq` 链消失。
  ③ **独立复编（编排者亲跑）**：shell 3.19 s/38.15 G；`Leaf.lean` 3.17 s/38.5 G；`Wt0Instance.lean` 12.12 s/155.9 G、6.69 GB ⇒ **net 8.9 s/117.8 G**；`wt0_generic_pass` 标准三、`hcheck0` [propext, Quot.sound]、`hstep0` 标准三；82,626 B 源/3.14 MB olean。与车道 8.5 s/118 G 一致。
  ④ **差距**：net 8.9 s vs 3.7 s（2×）= **2.4× over**；但已是 JetEq 叶 net 11.2 s 的 **0.76×**。分解：fold data 3.0 s/25.9 G；fold root 的 `dSlackOk` 8.1 s/85 G（kernel 每次投影重新 force fold）；literal root slack ≈0。
  ⑤ **修法（已定位，原型回滚）**：cert 携带 per-node jet 字面量 + `evalStep2` 校验 `n.lit = dOp children`；因 `dag_grid.json` 的 emitter 通道与 checker `dOp` 在 node 44 `e00/e10/e11`、45 `e11`、58 `e00` 不一致而回滚。cert 必须从 checker（`s_264`）产出；预计 **~3.0 s net，进 2×**。
  ⑥ **caveat**：`wt0_generic_pass` 是关于 `(sRoot …).f`，不是 emitter 的 `f263`；两者同函数，但 `(sRoot …).f = f263` 在默认 `maxRecDepth=1000` 下非 `rfl`（264 步 fold 归约超限；闸禁提限），需 nf-alignment。**这不是 soundness 问题，是终局陈述对齐问题**，落地前必须解决。
  ⑦ **快照卫生**：`logs/i5/i6/i7/i16/i17` 是中间迭代，含 `sorryAx`/`hcheck0` 当公理的旧版；**最终接受的是 `i14.out` + 编排者 `orch_instance` 复跑**（标准三）。已在快照加 `ORCH-NOTE.md` 说明，避免误读。
- **2026-11-29（发 `qitnpea-delta-bernstein-w1`：DELTA/Bernstein 收窄；用户明批“好”）**：
  ① **回执**：`qitnpea-delta-bernstein-w1` = `agent_3d7e0216`；零 Lean；已发消息；与在飞 `wt0-generic-sound-w1` 并行。
  ② **目标**：接 `qitnpea-r3cert-probe` 的根盒失败：`DELTA` 区间 67% 相对宽（`[114.05,580.27]` vs 真值 `[171.8,580.3]`），`inv(sqrt(4 x_i DELTA))` 跨零；96.6% 根 R3 来自 6 个 `DIH_i` atan 分支。试 Bernstein/exact-range `DELTA` 节点、`atan2` 改形、centered/affine 兜底；目标根 `R3_cert` 有限、叶数 ≤30、内容 ≤1.0×（312×28 基线）。
  ③ **GO/NO-GO**：GO（≤30 叶 + ≤1.0×）⇒ card v2；30–106 叶或 1.0–1.27× ⇒ UNRESOLVED；根仍不可认证 ⇒ 归档 centered 路线。
  ④ **边界**：零 Lean、主仓只读、不跑 Lean；不派 QITNPEA Lean pilot；D5 cell 口径仍待用户批；SORRIED −0、AXIOM 585 不变。
- **2026-11-29（`qitnpea-r3cert-probe` 收线：1 叶 NO-GO（根盒不可认证）；106 叶 GO-CANDIDATE，内容 1.27× 回归）**：
  ① **回执**：`agent_45bb31af` 完成；零 Lean；主仓零改动；快照 39 文件 SHA 全验；digest `335897c5…`。
  ② **1 叶路线死因**：order-3 interval jet 在 141/415 节点停于 `inv`，其参数 `sqrt(4·x_i·DELTA)` 的包络 `[-112.3, 298.0] ∋ 0`；根因是 `DELTA` 的区间依赖 `[114.05, 580.27]`（中心 347.158，67% 相对宽），`4·x_i·DELTA` 放大到 `[2482.2, 14763.6]`。**`R3_cert(root)=+∞`，不是膨胀系数，是表示域失败**；任何“根盒 1 叶”的卡都不能发射。
  ③ **N13 叶盒可认证**：`R3_cert=5.859749e-3`，是叶点值 5.520443e-5 的 **106.1×**，但只占根预算 `5.60×6.0235e-3=3.373e-2` 的 **0.1738**；所以“叶尺度 R3”本身是小的，问题在根盒的区间依赖。
  ④ **106 叶 GO-CANDIDATE（实测）**：用 `f(c)+q_max+R3_cert(B)` + 自适应二分，**106 叶闭全根盒**（211 cells，max depth 10，worst margin 4.68e-4），比 312 叶基线 **少 2.94×**；`q_max` 必需（106 叶中只有 1 叶靠 plain `VB` 闭）。但每叶 **105 通道** vs 28 ⇒ 证书内容 **11,130 vs 8,736 = 1.27× 回归**；按 §7.3 这是 WITHIN-BAND 回归，必须声明并给消除计划，不能当净收益。D5 仍取决于 per-leaf 成本；用旧 emitter（444 s/叶）会是 106×~564 s ≈ 16.6 h ≈ 59× HOL，仍 OVER-BAND；只有 checker 路线才可能进带。
  ⑤ **膨胀归因**：6 个 `DIH_i = π/2 + atan(−d4_i/sqrt(4 x_i DELTA))` 分支合计占根 `R3_cert` 的 **96.6%**（T4..T9）。下一步零 Lean 选项：Bernstein-DELTA 节点、`atan2` 改形、或更细的根盒二分；目标是把 DELTA 的区间宽度压下来，减少叶数/内容。
  ⑥ **边界**：这不是“centered 路线全死”，是“整盒 1 证书”死；106 叶是另一张卡（D1/D2/D3 单位都变），需 card v2 + 用户批。**不派 QITNPEA Lean pilot**。
- **2026-11-29（wt0+QITNPEA 两个 vertical slice 发车；用户明批：跳过 channel-level JetEq，开通用 `checkNLI_sound`）**：
  ① **回执**：`wt0-generic-sound-w1` = `agent_b7bbbee2`（≤1 Lean）；`qitnpea-r3cert-probe` = `agent_45bb31af`（零 Lean）；两条已发消息，互不抢 Lean 槽。
  ② **wt0 pilot**：用一个 `evalAll` 归纳不变量替代 264 个逐节点 `JetEq`；范围 tags 0–6（不含 matan/atan）；复用 7 条 spec 引理 + `dInvOK`/`dSqrtOK`；wt0 实例保留 6 个 matan 假设。目标 = 从 15.30 s / net 11.6 s 压向 0.4 s 数据路径，≤3.7 s（2×）；gate = 标准三、零 sorry/axiom/native、无 limits、450 行/3 轮止损。
  ③ **QITNPEA 探针**：order-3 interval jet 算 **DAG-certifiable** `R3_cert`，与 6.0235e-3 点值和 5.60× 预算 3.373e-2 比；按 1 叶 ≤5× / 3 叶 10× / 8 叶 30× / 28 叶 100× 判；这是 centered route 的唯一决胜测量。
  ④ **边界**：两条都不闭债、不落库；wt0 不做 80-cell/glue，QITNPEA 不做 Lean pilot；D5 cell 口径仍待用户批；`wt0-bridge-w1` 仍待批。SORRIED −0、AXIOM 585 不变。
- **2026-11-29（`qitnpea-centered-card-w1` 收线：UNRESOLVED；真函数 R3 3.76×；DAG-certifiable R3 是决胜未知）**：
  ① **回执**：`agent_48fcd500` 完成；快照 15 文件/152 KB，`shasum -c` **14/14 OK**；主仓仅编排者 docs dirty，本车道零编辑、零 commit。
  ② **判定 UNRESOLVED（预注册）**，不是 Lean pilot 的 Go。**真函数 box-sup R3 在根盒 = 3.76× 点值**（R3_box 2.2659e-2 vs R3_point 6.0235e-3，复现 recon 的 6.0235e-3）⇒ 根 bound **−1.106e-2 < 0**，1 叶在采样下成立，但离根盒失败阈值 **5.60×** 只剩 **1.49×** 余量。
  ③ **最大未知 = DAG-certifiable R3**：56 个三阶偏导经 416 节点区间 DAG 传播的膨胀从未测；唯一先例 `ddf` 是 **17.2–24.7× 幅值 / 107–192× 区间** ⇒ 可能是 3–28+ 叶、D5 直接 OVER-BAND。**最便宜的决胜测量 = Python order-3 interval jet（零 Lean，1–2 天）**，把 `R3_cert` 与 6.0235e-3 和 5.60× 预算比；30× kill line 太松，真实 stop-loss 是 **5.60×**。
  ④ **D1 = STRUCTURAL-DIFF，不是 1:1**：整盒 1 张 centered 证书 vs HOL 309 pass/308 glue；k-scan 实测 1 叶 ≤5×、3 叶 10×、8 叶 30×、28 叶 100×。**309 本身是污染搜索叶数**（正确 SAFE-CSE replay 312/311），不得当干净分母。
  ⑤ **D5 口径分叉**：墙钟 1 叶 **0.458–1.328×**（WITHIN-BAND）/ `墙钟×核数` **3.42–9.92×**（OVER-BAND，需用户明批）；当前 312 叶 **138.1× 墙 / 1,031× CPU**（CPU/wall 7.468× 实测）。**D4**：当前 444.8 MB/叶，centered 460.7–1,334.5 MB [EST]，自身可实现下界 0.13–1.25 MB ⇒ 字面量路线是下界的 **370–1,070×**，只有内核重算 checker 可能接近。**D6**：1.04× 的“船运标量 R3、只证端点算术”**不是标准三**（新 oracle 面）；remainder 推导必须被内核逐通道/标量检查。
  ⑥ **卡内 ERRATA（对 recon/旧账）**：62.2× 是 order-1 replay；recon §2.2 的 `A` median −7.1e-2 不复现（DATA 为 −1.0586e-1；B/C/比值复现）；recon §2.8 的 scalar-R3 trust 说法错误；617 = 309+308 不是 312+311；138×/38.5 h 是墙钟、CPU 是 1,031×。
  ⑦ **下一步**：零 Lean `qitnpea-r3cert-probe`（order-3 interval jet，测 DAG-certifiable R3，1–2 天）；通过后再谈 Lean pilot。当前**不派** QITNPEA Lean pilot。
- **2026-11-29（`wt0-jet-box-w1` 收线：完整 264 叶编译、标准三；258/264 证明 + 6 matan 假设；net 11.6 s = 3.1× over 2×）**：
  ① **回执**：`agent_17fb5c6b` 完成；快照 SHA 全验；主仓零改动、SORRIED −0、未落库。
  ② **comp 节点突破**：`stepSqrtBox`/`stepInvBox`（boxes opaque + 四个 `rfl` 数据等式）落地；6 节点 sqrt 探针 **4.17 G net**（sqrt 节点 **2.86 G**，原 15.3 G），inv 24 节点 **0.25 G/节点**，mixed 28 节点 **0.26 G/节点**。**根因不是 box 形状，是 inline `(by decide)` 在 `sqrtUnaryBox` 参数里重复 5×**（每次重跑 `Decidable` 实例搜索）；命名 side facts 后即降。
  ③ **完整 264 叶**：`leaf263_lit4` rc=0，**258/264 `JetEq` 证明 + 6 个 matan 节点为显式假设**（已验证字面量；`dMatan` 未做）；`wt0_leaf_pass`/`eq263` = **标准三**，`wt0_leaf_root` = [propext, Quot.sound]；root `X263.v.lo = 887509…823 = hv263`；**15.30 s / 210.0 G / 7.40 GB / 1,654 行 / 130,082 B / olean 2,728,376 B**。
  ④ **D5 仍不过**：net 11.6 s vs 3.7 s（2×）= **3.1× over**；vs 2.2 s（1.2×）= **5.3× over**。瓶颈已从 comp 节点转为 **`JetEq` 链的超线性 elaboration**：1–130 节点 0.31 G/节点、200–263 节点 **1.47 G/节点**；同 DAG 纯数据 `s_264` 仅 **0.4 s / 11–13 G**（证明链是 checker 的 13×）。原因是每个 step 引理的 `ha.g i`/`ha.e i j` 投影重复展开父 `JetEq` 证明项。
  ⑤ **下一杠杆**：per-node **channel-level `JetEq`**（九个定长引理，链变线性，est. **5–6 s**，仍 >3.7 s）或通用 **`checkNLI_sound`**（结构性，目标回到 0.4 s 数据路径；即“完全复刻 HOL NLI”计划的 P1 核心）。`dMatan` 100–150 行可把 6 个假设变成真证明，但不解决链成本。
  ⑥ **边界**：完整 264 叶是**条件定理**（6 matan 假设），不是无条件 pass；无 80-cell/glue/bank；D5 cell 级口径仍待用户批。
- **2026-11-29（发 `qitnpea-centered-card-w1`：QITNPEA centered order-2 六维卡；用户明批“好”）**：
  ① **回执**：`qitnpea-centered-card-w1` = `agent_48fcd500`；`hol-parity-analyst`；零 Lean；已发消息；与在飞 `wt0-jet-box-w1` 并行，不抢 Lean 槽。
  ② **对象**：QITNPEA case 13031（`f1<0 ∨ f2<0`），HOL 309/308/1003.303690 s；当前 312/311、444.11 s/叶；centered 模型 = 中心 `f/∇f/H` + 严格三阶 remainder，根盒 order 2 过（−2.769e-2）⇒ 312→1 叶（30× 松则 8）。
  ③ **卡必须钉死的口径**：D1 **不是 1:1**（证书单位从 309 pass 改成整盒 1 证书，记 DIFFERS/STRUCTURAL-DIFF，不得冒充 PARITY）；D2 是新证明方法（不是 HOL replay）；D3 不给 per-pass HOL 分母（314,875 B 是七共享机制文件）；D5 分 1 叶（0.46–1.33×）与 8 叶（3.7–10.6×）两档；D6 标准三、零新公理。
  ④ **pilot gate**：严格 box-sup 三阶 remainder（不是 point value）；28 中心 + 56 三阶字面量/节点；`#print axioms` 标准三、零 sorryAx；remainder 膨胀 >30×、>450 行/3 轮、或源 >~30 MB 即停。
  ⑤ **边界**：只读主仓、只写 `~/c17_backup/lane_snapshots/qitnpea-centered-card-w1/`；不跑 Lean、不 commit；13 个 atn-blocked 叶是 range-reduction，不并入本卡；SORRIED −0、AXIOM 585 不变。此卡不构成 Lean pilot 开工许可，pilot 需用户再批。
- **2026-11-29（`nli-hotaylor-recon-w1` 收线：3–6 阶 NO-GO；QITNPEA order-2 centered 312→1；WKGUESB 非阶数可达）**：
  ① **回执**：`agent_f54374bc` 完成，**零 Lean**；主仓起止干净（HEAD 6c5beabe→b783dc3f 仅他人 docs commit）；快照 66 文件/3.3 MB，`shasum -c` 全验，SHA256SUMS digest `0801acc8…`。
  ② **QITNPEA（case 13031）**：**3/4/5/6 阶 = NO-GO，0× 叶数**。当前 bound `U = f_hi + Σw|∇f| + ½Σww|H|_box` 的 `C` 占 `B+C` **72%**，但 `ddf` 通道比真 Hessian 宽 **107–192×**（6,552/6,552 区间跨零），`R3(point)/C = 0.002`。根盒阶数梯：p=1 **+4.001e-3 不过**；**p=2 −2.769e-2 过 ⇒ 1 叶**；p=3/4/5 同 1 叶。312→1（remainder 30× 松则 8 叶），per-leaf 1.04–3× ⇒ net **13–104×**。**ERRATA**：QITNPEA 的 62.2× 是 order-1 `bb_arb` replay（14,676–19,234 叶 vs 309）；**order-2 SAFE-CSE 已是 312/309 = 1.01×**，叶数轴早已由表示闭合，不是阶数问题。
  ③ **WKGUESB**：**3–6 阶 = NO-GO，0× 叶数**。decision depth 处 remainder 占 bound **93.6%**（err median 0.435 vs slope 0.030），74.9% 的 depth-18 单元靠 `var_lt`；`--err-zero` 可闭到 **1,345 叶**、`--w-zero` **1,253 叶** ⇒ 69–74× 叶数余量，但嵌套链（200×21 层）实测 per-step 指数 k: 7.56→7.26→2.56→…→**0.42→0.51**，即 `err ~ w^0.45`——渐近是 **guard/branch-point 项**，不是 Taylor 幂；提高阶数只乘到已被支配的 Taylor 部分。且 2,501 个 TM 尝试中 1,271 个 `div越零`（47% 内部节点），1,253 叶是 **divisor-validity 地板**，与阶数无关。
  ④ **跨对象结论**：**“一阶 centering 值 100×；五阶 raising 值 0”**。Kill/GO gate：QITNPEA 满足 GO（312×/3× = 104×，30× remainder 下 39×/3× = 13×）；WKGUESB 不满足。affine arithmetic 未直接测，但 QITNPEA 的杠杆本质是 centered derivatives + 严格下一阶 remainder。
  ⑤ **边界**：QITNPEA 的 1 叶是根盒采样/point remainder（乐观），严格证书需 box sup；13 个 `atn` blocked 叶是 `|t|>1` range-reduction 问题，与本结论正交。本车道已按 GO gate 建议 **PARITY CARD + bounded pilot**，但**未发卡、未派 Lean**；需要用户批准。
  ⑥ **对既有结论的修正**：landscape 的 R3“高阶 Taylor”对这两个对象**作废**；QITNPEA 的叶数 62.2× 是旧 order-1 口径；WKGUESB 的 427× 仍是真叶数，但其 74× 余量不是阶数可达。SORRIED −0、AXIOM 585 不变。
- **2026-11-29（checker Round 2：(c) 零收益、(b) 止损、`dMatan` 未做；转 `wt0-jet-box-w1`）**：
  ① **回执**：`agent_da36fed7` Round 2 完成；快照 57 文件 SHA 全验；主仓零改动、SORRIED −0、未落库。
  ② **(c) 通道限制：零收益（负结果）**。28 个 comp 节点的父类只有 `inv→mul` 14、`sqrt→mul` 12、`matan→mul` 6、`sqrt→add` 3；`add`/`sub` 加十通道，`mul` 读 `v`/`g`/`e`（且 `dVB` 又用 `v/g/e`）⇒ 只证消费通道仍要证十通道。未实现，避免白工。
  ③ **(b) box-parameterised step：设计+草稿，未落（§7 止损）**。成本定位：`eq44` ≈14 G 全在 `stepSqrt` 应用的两个 inline `sqrtUnaryBox` 证明项；数据路径 `straight44`/`generic44` ≈0。设计 = 命名 `uC44/uB44` + 四个 `rfl` 数据等式 + `stepSqrtBox`/`stepInvBox` 把 boxes 作 opaque 参数。两个引理写到只差一个冗余 case，集成时第二轮同一区域触发止损，kit 回滚 v10；**草稿正文未入快照**（只有 `ROUND2.md` §2 形状）。
  ④ **本轮落地**：16 个 `stepSqrt` side-condition 折成两个 `dSqrtOK` 检查，sqrt 节点 20.7 G → **15.3 G**（−26%）。`dMatan` 未做（预算给 b）；完整 264 叶未装配（22 sqrt/inv ≈7–13 s > 3.7 s）。
  ⑤ **Round 2 复测**：shell 4.08–4.12 s/47.0–48.3 G；`gate19` 4.19 s/50.30 G；`generic19` 4.16 s/49.31 G；`gate44` 4.54 s/61.90 G；`s_264` 4.37 s/58.11 G。Net：10 节点 0.07 s/2.0 G（1.2×）；264 节点 0.25–0.29 s/9.8–11.1 G。机器本轮慢 ~10%。
  ⑥ **转派**：`wt0-jet-box-w1` = `agent_17fb5c6b`（≤1 Lean；已发消息）。任务 = 按 ROUND2 §2 重写 `stepSqrtBox`/`stepInvBox`，先 6 节点 sqrt 探针目标 ≤4 G/节点，再做 inv + 10 节点混合，过则装配完整 264 叶（通用 `NLICert` + wt0 实例 soundness），目标 ≤3.7 s（2×）/≤2.2 s（1.2×）；不做 `dMatan`/80-cell/glue；止损 450 行或 3 轮；主仓只读、快照 `wt0-jet-box-w1/`。
- **2026-11-29（checker 修复轮：matan 全匹配、root=hv263；通用 `NLICert` 落地；忠实 264 节点 net 0.39–0.58 s）**：
  ① **回执**：`agent_da36fed7` 完成；快照 56 文件 `SHA256SUMS` 全验；主仓零改动、SORRIED −0、未落库。
  ② **matan ERRATA 已解**：根因 = oracle 调了旧 3/2 项 `gP_direct/gP_u`，叶用的是 kit-true **P9（5/4）/PU9（5/6）**；改用 `hol2_sem_arith.matan_endpoint_bracket` 后，6 个 matan 节点（68/122/172/206/229/253）与叶 `uC*/hv` **全部逐位一致**；重生 `s_264` 证得 `(X263.v.lo).n = 887509423340669686594694494730237286389804406886938015689178185715945181823` = 叶 `hv263`。旧 `837388…`/`418694…` 两条记录作废，`ERRATA-ACK.md` 已记录并撤回。
  ③ **通用 `NLICert` 层（A pivot 落地）**：`NNode`/`NLICert`（box + cq/wq + 绝对操作数下标 DAG）、`evalStep`/`evalAll`/`checkNLI`（tag 0 cst, 1 coord, 2 add, 3 sub, 4 mul, 5 inv, 6 sqrt；atan 预留）、`dBoxOK`；7 条 spec 引理一次证（`qadd_spec`/`qsub_spec`/`qneg_spec`/`qmul_spec`/`qiabs_spec`/`qround_idem`/`qle_spec`）。wt0 是首个实例，cert ≈5 KB，kit olean 2.9 MB；无 `Rat`/`Dyadic`/`IExpr`/`2^n`/gcd，标准三。
  ④ **Gate（同协议）**：10 节点 **net 0.04 s / 1.9 G ⇒ 1.2× PASS**；generic `NLICert` 10 节点 net ≈0.01 s/1.2 G；**忠实 264 节点 net 0.39–0.58 s / 11.1–12.8 G，5.81 GB RSS**（258/264 内核重算 + 6 matan `dLit`）， axioms `[propext, Quot.sound]`。
  ⑤ **剩余性能墙**：sqrt comp 从 20.7 G 降到 **15.3 G**（16 个 side-condition 折成两个 `dSqrtOK` 检查，−26%），但 22 个 sqrt/inv 节点仍 ≈16 s > 3.7 s。待试：(b) 按节点特化 `stepSqrt_k`/`stepInv_k`；(c) 只证父节点消费的通道（v/g 或 e）而非十通道全等；(a) comp 通道改 `dLit` + 紧凑等式——**这会让 comp 不再是重算，需用户裁决**。`dMatan`/`stepMatan` 100–150 行机械件未做，当前 6 个 matan 是已验证字面量。
  ⑥ **边界**：通用 `checkNLI_sound`（对整语言归纳）是另一条车道；生产 264 叶、80-cell、glue 均未动；D5 cell 级口径仍待用户明批。
- **2026-11-29（`wt0-jet-checker-w1` 收线：10 节点 gate 1.2× PASS；264 节点 matan 数据 ERRATA，0.37 s 不能算 D5）**：
  ① **回执**：`agent_da36fed7` 完成；`Wt0JetKit` **1,190 行**，`kit.log` RC=0、标准三；零 `native_decide`/`sorry`/`axiom`、无 `maxRecDepth`/`maxHeartbeats`（只 `autoImplicit false`）；主仓零改动、快照 SHA 全验。
  ② **10 节点 gate PASS**：`gate19` 3.81 s / 50.18 G − 同 import 5 定理空壳 3.77 s / 48.27 G = **净 0.040 s / 1.91 G ⇒ ≤83 ms 档，1.2× PASS**。`gate19` 的 10 个节点（cst/coord/add/mul）值 **10/10** 与叶 `hv` 一致（15/16 为负 `qB`，按符号解析后一致）。
  ③ **264 节点 ERRATA（我交叉核对发现）**：`s_264` 的 6 个 `matan` 节点（68/122/172/206/229/253）的 oracle `v` 与叶 `hv` **全部不匹配**；oracle 区间明显更宽。根 `X263` = `837388992931878033822108973307571501914720601069083224647573520332063352262`，叶 `j263.v.lo` = `887509423340669686594694494730237286389804406886938015689178185715945181823`；`Evidence.md` 的 `418694…` 与两者都不符。⇒ **车道“checker 数据与叶 hv263 逐位相同”撤回**；`s_264` 的 **0.37 s / 11.3 G 只是吞吐测量，不是忠实 264 节点回放**，不得作 D5/正确性证据。节点 44（sqrt）与全部 cst/coord/add/mul 匹配，故障局部化在 6 个 matan 字面量。
  ④ **真实性能墙（仍然成立）**：`gate44` 显示一个 `stepSqrt` 应用 + 16 个 side-condition 参数 ≈ **19 G instr**；22 个 sqrt/inv 节点（不含 6 个 matan）≈ **16–20 s**，超 3.7 s。修法候选：side condition 并入单次 `decide`、按节点特化 `stepSqrt`/`stepInv`、或用叶自身 `hv/hg/he` 字面量给 comp 节点做紧凑等式。
  ⑤ **下一步（续派同车道）**：① 用叶自身字面量重生 6 个 matan `dLit`（或实现精确 `dMatan` 并验等），重跑 `s_264` 与 `hv263` 对比；② 攻 22 个 sqrt/inv 的 elaboration，目标 28 comp ≤ ~2 s；③ 通过后再测完整 264 节点叶。SORRIED −0、未落库；10 节点 gate 结论保留。
- **2026-11-29（`wt0-checker-parity-card-w1` 收线：R1 预注册 = UNRESOLVED；D5 cell 口径待用户批；R1 无 glue 机制）**：
  ① **回执**：`agent_a3caa584` 完成，**零 Lean**；主仓起止干净（开工 80b3eb36、收工 dbd63cd8；期间只有编排者 +6 行派单记录）；快照 3 文件 `SHA256SUMS` **3/3 OK**：`PARITY_CARD_R1_checker.md`（sha256 `65bf2afa…`）/`EVIDENCE.md`/`OPEN_QUESTIONS.md`。
  ② **判词**：**UNRESOLVED（预注册）**，卡明确不声称 gate 已过、不声称 264 节点会 ≤3.7 s、不声称 D3/D5 进带。分维：D1 `PARITY`（计数 80 pass+79 glue : 80+79）但覆盖率 **1/80 重建 pass、0/79 glue、0/1 桥**；D2 `STRUCTURAL-DIFF`（SD-2）+ `DIFFERS`（中间组织，终局陈述不变，**须走 SF 备案**）；D3 `UNRESOLVED`；D4 `STRUCTURAL-DIFF`（SD-1，下界 **0.07–0.35 MB/cell [EST]**，`checkJet_sound` 证明项未测）；D5 `UNRESOLVED`（现状同口径 **72.86×**）；D6 `PARITY`（类别，待 264 节点 `#print axioms` 回填）。
  ③ **D5 口径提案（关键待决）**：cell 级 = `t_cell(80 pass 单模块) / 80 ↔ 147.508340 / 80`（`/80` 在比值中相消）。预算：HOL 1.843854 s/pass ⇒ 2× cell **295.0 s**、1.2× **177.0 s**。现状单叶 134.34 s ⇒ 72.86×；cell [EST] 10,747.2 s。**单叶模块口径算术不可行**：3 模块/叶地板 10.20–10.86 s > 3.69 s；1 模块/叶只剩 0.068–0.288 s（1.2× 低于 3.40–3.62 s 地板）。摊薄地板后的 gate 精确值为 **138 ms（2×）/82 ms（1.2×）**，比工作单 140/83 ms 紧 1.1–2.1%。
  ④ **两个硬前置（Q1/Q2）**：**Q1 = 用户批准 cell 级 D5 口径**——不批则 per-leaf 口径算术 OVER-BAND，**264 节点车道不发**；**Q2 = 10 节点 gate 仍在飞，结果未知**。此外卡点出：**R1 只定义 pass 证书单位，没有 glue 机制**，即使全绿，D1 覆盖上限 = 80 pass + 0 glue，79 glue 必须另立卡/机制（Q8）。
  ⑤ **ERRATA（卡内记录）**：行数 50,551 应为 **50,552（单文件）/50,576（3 模块合计）**，字节 3,576,945 精确；`ERRATA-ORCH.md` 的 pq 引用 `:736`/`:755` 是旧行号，实际为 **`:751`/`:770`**（快照已改）。
  ⑥ **边界**：本卡不构成 264 节点开工许可；不改信任计数（585/48 不变）、零新 `native_decide`/`axiom`；kill conditions 11 条（gate >300 ms、soundness >450 行、源 >27 KB、>14 ms/节点、需要 `Rat`/`Dyadic`/`IExpr`、任何 native 回退、提高 limits、olean >1.2× 下界等）。
- **2026-11-29（发 `wt0-checker-parity-card-w1`：R1 checker 的六维卡，零 Lean；用户明批“第二顺位发”）**：
  ① **回执**：`wt0-checker-parity-card-w1` = `agent_a3caa584`；`hol-parity-analyst`；零 Lean；已发消息；与在飞 checker 车道并行，不抢 Lean 槽。
  ② **目的**：按 AGENTS §7.3“卡片先行”，在任何 264 节点 checker Lean 车道之前，先把 R1（一叶一 `checkJet`，Int/2^256 内核重算）的六维预注册写死：D1 80/79、D2 严格二阶/SAFE-CSE 不变、D3 分“实例 vs 七机制文件 314,875 B = 11.4×”与“per-pass UNRESOLVED”两口径、D4 0 proof object vs KB 级 olean、D5 提议 **cell 级**口径并显式标“待用户批准”、D6 标准三/零新公理。
  ③ **必须写进卡的硬约束**：D5 单叶模块口径地板 3.40–3.62 s/模块，3 模块 = 10.2–10.8 s > 3.7 s 2× gate；cell 级 target 296 s（2×）/176 s（1.2×）；10 节点 gate 结果**未知**，卡不得写成已 PASS；kill conditions = 净时间 >300 ms、soundness >450 行、源 >27 KB、>14 ms/节点、需要 `Rat`/`Dyadic`/`IExpr`、任何 `native_decide` 回退。
  ④ **边界**：只读主仓、只写 `~/c17_backup/lane_snapshots/wt0-checker-parity-card-w1/`；不跑 Lean、不改主仓、不 commit；SORRIED −0、AXIOM 585 不变。桥 `wt0-bridge-w1` **仍未获派**（用户本次只批第二顺位）。
- **2026-11-29（`nli-numeric-landscape-w1` 收线：Lean 不是算术慢；两条轴；R1 checker / R3 叶数 / R4 仅对照）**：
  ① **回执**：`agent_9e72244e` 完成，**零 Lean**；主仓 `git status --porcelain` 起止为空（HEAD 8c48b135→ce9d4e0b，期间由另一发送者推进）；快照 4 文件 `SHA256SUMS` **4/4 OK**：`LANDSCAPE.md`/`WHY-LEAN.md`/`RECOMMENDATION.md`/`SOURCES.md`。
  ② **判词**：**“Lean 在数值证书上比 HOL 退步明显”不成立**。wt0 单叶 134.34 s 里**算术只占 0.001%**（0.44–1.77 ms）；同口径 72.9×（wt0）/136.8×（QITNPEA 444.11 s vs 1003.303690/309）来自 **7,782 条逐字面量声明 + proof term + elaborate**，不是内核算得慢。DTT 必须落 proof term 是结构性的，但“每条算术一条 term”不是：CoqInterval 的反射证明项只有 **2 步**。
  ③ **两条轴（本次最重要）**：**叶数轴**与**单叶成本轴**必须分开。wt0 叶数 1:1、单叶 73×；WKGUESB HOL 234 叶 = 256.8 CPU·h，我们 **92,952 TM + 7,039 裸区间 + 9 未闭 ≈ 100,000 叶 ⇒ 427× 叶数**，但单叶 kernel ~30 s 比 HOL 3,950 s/叶便宜 **~100–130×**，净 4.07×（kernel 697/256.8 = 2.71×）。QITNPEA 一阶重放 14,676–19,234 叶 = 62.2×。**修错轴 = 白干。**
  ④ **别人怎么做**：**Coq/Rocq CoqInterval**（反射 + `BigIntRadix2` + 可调 Taylor；同批 Flyspeck 风格题 `cos_cos_d8` 2.79 vs HOL 87.78 s = 31.5×、`rel_err_geodesic` 3.10 vs 229.54 s = 74×；MT8/MT9 HOL timeout）；**Isabelle** `Approximation` 显式信任 oracle（`Approximation.thy:981`），Flyspeck 枚举用 8 条 `by eval`（codegen 信任）；**HOL** LCF 内核内算、0 proof object，自报比 informal C++ 慢 **~3,000×**（arXiv 1301.1702 摘要，编排者复核原文）。**没有**公开的 Flyspeck NLI Lean 移植，也**没有** Lean-vs-HOL NLI benchmark。
  ⑤ **Lean 侧现状**：**LeanCert**（2026，Apache-2.0）提供 `kernel`（`decide +kernel`，never falls back）与 `native`（`native_decide`）双模式，支持 exp/log/sin/cos/sqrt/atan/erf 与 Rational/Dyadic/Affine 区间；Mathlib **`inclusion`**（2026-09-07 `c3eae70b9a`）以“可内核计算”为目标；**`bv_decide`** 是 verified LRAT checker + 一次 `verifyBVExpr … = true`（1 条公理，与 `native_decide` 同类）。本仓实测：`Rat.add/mul/sub/inv` 是 `@[irreducible]`、`Rat.floor` 同 ⇒ `decide`/`rfl` 在 ℚ 上 STUCK（checker 车道 2026-11-29 独立回执）；`Nat.sqrt` 基于 WF 递归，内核不归约（`docs/architecture.md:201`）；native 比 kernel 快 **~300×**（区间叶）/4–5 个数量级（枚举），代价 1 公理/计算。
  ⑥ **路线（`RECOMMENDATION.md`）**：**R1 = 一叶一个 verified checker（Int/2^256 定点、内核重算整条区间电路、一次 `decide`）＝首选**，与在飞 `wt0-jet-checker-w1` 同一形态；**R2 合并字面量**最多 ~1.5×（`qB 0` 57.36%、全零 lemma 15.7%，top-50 仅 7.15%），只作旁证；**R3 高阶 Taylor/仿射算术**修的是**叶数轴**（QITNPEA 62×、WKGUESB 427×），需 SF/DEF-FIX + PARITY CARD，**对 wt0 叶数 1:1 不是杠杆**；**R4 `native_decide`** ~300× 只能作上界对照，违反 AGENTS §2，不交付。
  ⑦ **口径与证据强度**：wt0 单叶是 **RECONSTRUCTED-LEAF**，不是原 80 认证成员；HOL 单 pass 1.84385 s 是 80 pass 平均，原版 spread 0.05–15,226 s；CoqInterval 表值按 `[paper]` 引用（车道自行标了部分 HOL 值为 `?`，编排者未能抓取 PDF 表格二次核对）；跨 prover 数字是**类比**，不是我们的验收线，验收仍是 `#print axioms` + PARITY CARD 六维。R1 的 3.7 s/2.2 s 是成本 gate，10 节点 >300 ms 只记“当前表示/引擎/预算下 UNRESOLVED”，不外推成数学 NO-GO。
  ⑧ **边界**：未发新车、未改主仓、未跑 Lean；SORRIED −0、AXIOM 585 不变。checker 仍在飞（10 节点 gate 未出）；R3 的零 Lean 侦察（CoqInterval Taylor model / LeanCert `Engine/TaylorModel` / AFP `Taylor_Models`）只在报告里列为建议，未派。
- **2026-11-29（`wt0-cost-recon-w1` 收线：1.14 M instr/源字节；import 地板 3.4–3.6 s；路线 (a) NO-GO / (b) 仅“内核重算”形态 GO）**：
  ① **回执**：`agent_1034d17b` 完成，**零 Lean**；主仓 `git status --porcelain` 起止为空（HEAD 中途 869521c1→2debdfff，由另一发送者推进），工作树未动。产物 `~/c17_backup/lane_snapshots/wt0-cost-recon-w1/`：`COST_MODEL.md`（511 行）/`RECOMMENDATION.md`（259 行）/`data/`（4 个可复跑脚本 + 12 表，`run_all.sh` 复现；`SHA256SUMS` 26 文件全验）。
  ② **成本模型**：134.34 s 里**算术只占 0.001%**（22,152 次 big-int 乘 + 7,224 端点加 + 10,560 舍入 ≈ **0.44–1.77 ms** 原生）；总成本 ≈ **1.14 M retired instructions / 源字节（±10%）+ 每模块 ≈40 G 固定地板**，5 点回归。反证：ProbeE66（精确）数字位数 2.26×、源字节 1.27×，指令数只有 ProbeG66 的 **51%** ⇒ **贵的是每条 lemma 的脚本行数/目标数，不是数字大小**。
  ③ **import 地板（第二条硬实测）**：`roundkit.log` 117 行 7 定理 = **3.62 s**；`audit.log` import 全叶 154.8 MB olean + `#print axioms` = **3.40 s**（只差 0.22 s）⇒ 任何 import 这套闭包的模块地板 ≈3.4–3.6 s。**3 模块/叶 = 10.2–10.8 s > 3.7 s 2× gate；2.2 s 1.2× gate 低于单模块地板** ⇒ 现状打包“叶内容清零也过不了”。
  ④ **叶子形状（复核与 ERRATA）**：7,782 lemma + 1 定理；`qB` token 8,522（已独立复算三文件和 = 8,522），其中 **4,888 = 57.36% 是 `qB 0`；2–70 位 0 条**（网格双峰：0 或满 256-bit）；**1,222 条全零 lemma（15.7%）505,231 B**（已独立复算三文件和 = 1,222），仍走完整 6–7 行 floor/ceil 仪式；top-50 只占 7.15%，成本是长尾非头部。精确叶最大 token **106,013 位**（A0 的 105,135 是旧抽样值，ERRATA）。
  ⑤ **路线 (a) per-literal `decide` on `Int`：NO-GO 作 2× 主方案**。2× 要 36.4×、1.2× 要 61.1×；0.475 ms 按现状 0.257 ms/B 单核只买 ≈12.6 B，而一条最小声明 150–210 B（差 12–17×）；即使成立证明项下界 1.17–1.63 MB ⇒ **D3 仍 3.7–5.2×**。保留 20 lemma 廉价旁证（`wt0-decide-int-w1` gate：≤0.48 ms/lemma 为 2×，>1.0 ms 止损）。
  ⑥ **路线 (b) verified checker：只在“不落端点字面量、内核重算整条区间电路”形态 GO**。264 节点 = 12 个有理输入 + ≈8 KB DAG + 15,816 次 256×256 乘（原生 0.44–1.77 ms）+ 一次 `decide`；源可 3.58 MB → 5–10 KB，允许解释器开销 2,000–8,000×。**naive checker 不可行**：ZTG `HullTreeC` 实测 **3,396 s / 1,023 节点 = 3.32 s/节点**（512 叶 + 511 内部节点，`ztg-trio-signs-w2/Evidence.md:202`），264 节点 ≈877 s（比现状还差 6.5×）；Tri 文档锚 0.30 s/节点 ≈79 s 也仍差 1.7×。慢因静态定位：`Dyadic.ble`/`DInterval.mul` 每次比较重算 `2^(Δe)`（`Interval/Basic.lean:105,109,144`）+ `IExpr` AST 解释 + `Rat` 路径。
  ⑦ **ERRATA（输入与旧账）**：任务书/旧账的“`HullTreeC` 135 node-evals/s”错约 **450×**（真实 0.301 node-evals/s）；“895 节点”应为 **511 节点**；pq §8 前条 ZTG 记录的“512 叶 / 895 节点”按此更正，**3,396 s / 1,023 = 3.32 s/节点**，ZTG 证书与标准三结论不受影响。
  ⑧ **D3 口径 ERRATA（卡未改；本编排者先误、后复核）**：314,875 B 是**七个直接二阶/CSE HOL 机制文件的合计**（pq 2026-11-26 两条记录明写“非完整传递闭包”），**不是单文件、也不是 per-pass 生成数据**；cost-recon 只搜单文件所以报“不可复核”，我据此写出的“若整 cell 合计 ⇒ 909×”**作废**——七个文件是 80 pass 共享的算法机制，除以 80 得 3,936 B/叶不是同口径（文件不随 pass 缩小）。HOL 每 pass 的生成脚本/数据不在 checkout ⇒ **D3 的 per-pass 同口径值 UNRESOLVED**。卡的 11.4× 是“我方生成叶 vs HOL 共享机制”，口径同样错配；但 **D5 ~73× 独立成立，不落库判词不变**。
  ⑨ **下一步**：cost-recon 的 10 节点 gate 已于本轮转达 `wt0-jet-checker-w1`（净时间、空壳对照、instructions、30 节点深度校正、固定点 Int）；checker 回执实测 **kernel `decide` 在 `ℚ` 上 STUCK**（`Rat.add/mul/sub/inv` 是 `@[irreducible]`，`Rat.floor` 同样卡住）⇒ Int/Nat 定点不是偏好而是必需，与模型一致。SORRIED −0、AXIOM 585 不变；未落库、未改主仓。
- **2026-11-29（发 `nli-numeric-landscape-w1` 联网调研；用户问“Lean 在数值证书上是否退步、别人怎么做”）**：
  ① **回执**：`nli-numeric-landscape-w1` = `agent_9e72244e`；零 Lean；已发消息。
  ② **问题**：HOL 147.508340 s 是整 cell（80 pass/79 glue），我们 134.34 s 是单叶；同口径 ~73×。判断这是 Lean 的结构劣势，还是 LCF 不落 proof object / `native_decide` 信任 / `Rat` extern / `norm_num` 证明项 / kernel big-int 的取舍。
  ③ **范围**：Lean `norm_num`/`decide`/`native_decide`/`ofReduceBool`/`Rat`/`Float`/`bv_decide`；CoqInterval/Flocq/`vm_compute`；Isabelle `Approximation`/`by eval`；HOL `formal_ineqs`；Flyspeck/Kepler NLI 迁移案例；Lean Zulip/Mathlib issues/arXiv/CPP/ITP。
  ④ **产出**：`LANDSCAPE.md`/`WHY-LEAN.md`/`RECOMMENDATION.md`/`SOURCES.md`；在“不许 `native_decide`”口径下给 2–3 条路线与预期倍数；无网络则写 `NETWORK-BLOCKED`，只用本地 `reference/`。
  ⑤ **边界**：不改主仓、不跑 Lean、不落库；不把“Lean 慢”直接判成不可用；所有比值写清单叶 vs 整 cell。
- **2026-11-29（wt0 成本对齐双发：`wt0-cost-recon-w1` + `wt0-jet-checker-w1`；用户明批「0 2 发」）**：
  ① **回执**：`wt0-cost-recon-w1` = `agent_1034d17b`（零 Lean）；`wt0-jet-checker-w1` = `agent_da36fed7`（≤1 Lean）；两条已发消息，互不抢 Lean 槽。
  ② **目标口径**：HOL 整 cell 147.508340 s（80 pass/79 glue）⇒ 每 pass 1.84385 s；单叶 ≤3.7 s = 2×、≤2.2 s = 1.2×。现状 134.34 s/叶 ⇒ 需 36×/60× 提速；7,782 lemma × 17.3 ms。
  ③ **cost-recon**：零 Lean 分类 7,782 lemma（`floor/ceil_div_eq_of`、`norm_num`、unary box、`hVB/PB/sum/err/slack`）、位长分布、top-50、成本代理；对比 per-literal `decide` on `Int`（break-even ≤0.475 ms/lemma）与 verified checker（需 ≥1,430 ops/s；ZTG `HullTreeC` baseline 135 ops/s）；输出 `COST_MODEL.md`/`RECOMMENDATION.md` 与 checker 的 10 节点 gate。
  ④ **jet-checker**：`JetCert` 数据 + `checkJet : JetCert → Bool` + `checkJet_sound`（一次证、标准三）；固定点 `Int`/dyadic，kernel 路径禁 `Rat`/`native_decide`；**10 节点 gate**：`decide` ≤0.1 s ⇒ GO，0.1–0.3 s ⇒ 仅 264 pilot，>0.3 s 停；目标单叶 ≤3.7 s、数据 ≤100 KB；不碰 80 叶/glue/bank/Assembly。
  ⑤ **边界**：两条都不改主仓、不落库、不减债；`wt0_leaf_pass` 陈述不得改；SORRIED −0。D5 的正确口径仍是 ~73×（单叶 vs 整 cell 的 0.91× 已入 ERRATA）。
- **2026-11-29（wt0 emitter v2 收线：单叶 PASS；D3/D5 双 OVER-BAND；D5 0.91× 口径 ERRATA）**：
  ① **单叶 PASS**：264 节点二阶叶 3 模块（P1/P2/P3），编排者独立复编 **RC=0 / 0 error / 134.34 s / 8.44 GB**；oleans 37,903,376 + 52,236,808 + 64,612,584 B；`wt0_leaf_pass` = 标准三、零 `sorryAx`（P3 尾 + 独立 Audit 双证据）；A0 grid gate 460 B/lemma、3.58 MB 投影（精确对照 54.55 MB / 7,010 B/lemma）。
  ② **D3 = 3,576,945 B vs HOL 314,875 B = 11.4× ⇒ OVER-BAND**（车道卡写 10.9×，口径略差）。
  ③ **D5 口径 ERRATA**：HOL 147.508340 s 是**整 cell 80 pass/79 glue**（`urban out/1/13050/2/13099/stdout`：`pass=80`、`glue=79`、`Time 147.508340`）；我方 134.34 s 是**单叶**。同口径每 pass：HOL 1.84 s vs 我方 134.34 s ⇒ **约 73×**；整 cell [EST] 80 × 134.34 s ≈ **2.99 h / ≈73×**。车道 PARITY_CARD 的“同时长同量级 / 0.91×”是单叶 vs 整 cell 的错比，**D5 也是 OVER-BAND，不是 PARITY**。
  ④ **未闭**：六维桥 `wt0_13067_LLLLLLLL_pass` 仍 1 error（`fTop_eq`：`ring` 进不了 `√`/`matan` 参数内部）；1/80 pass、0/79 glue；SORRIED −0；未落库（D3/D5 双超带宽）。
  ⑤ **下一步**：先 `wt0-bridge-w1`（半天，只证 `fTop_eq`），再 2 叶 sibling + 1 glue pilot；80 叶量产在 D3/D5 双明批或换表示（checker/volume）之前不发。
- **2026-11-28（ZTG trio w2 落库 `0f325dd5`：全盒 vol 证书 + 条件桥；96 张路线证伪）**：
  ① **资产**：`lean/Kepler/Nli/Kernels/Ztg/Trio/ZTGTrioSignsCert.lean`（1,710 行 / 1.06 MB，生成）与 `ZTGTrioSignsBridge.lean`（139 行）新增；8/8 数学成立（124 采样/region，`f''·√Δ` ∈ [−6.48,−1.65]、`f'·√Δ` ∈ [+0.271,+5.35]），但 **0/8 scaled 义务真证**。
  ② **证书**：`ztgVolY2_y6_scaled_le` 在 `ztgBox 1 0 0 0` 全盒上，512 叶 / 895 节点 `HullTreeC`；8 条公理 6 标准三 + `volTree_6_covers`/`volTree_6_box` = `[propext, Quot.sound]`，零 `sorryAx`；编排者独立复编 RC=0 / 0 error / 3,724 s / 8.17 GB / olean 9,105,128 B（与车道 3,396 s/8.34 GB 同量级，慢因与其它车道并行）。
  ③ **桥**：`ZtgTrioScaledSigns`（8 条无根式 scaled 义务）→ `ZtgTrioSigns` → 三条债级 `_of_scaled`；6/6 标准三，独立复编 3.63 s / 5.87 GB / olean 74,592 B。剩余数学内容精确冻结为 8 条 scaled 义务。
  ④ **负结果（方法级）**：96 张（24 region×4 片）路线被 32 个 region/分支中 **24 个 ≥0**（max +4.10）证伪；`vol` 与 `SD` 强负相关，合并 `vol+SD` 分子 ≥1.6e5 单项式（SD 40,206 / DihY2 1,759 / vol 77）⇒ 本机不可行。`SD` 是唯一硬墙；下一步 = 零 Lean 考古 `dih_y`/`sol_y` 对称恒等式 + `f'` 两条 mono 的 scaled 正规形。
  ⑤ **边界**：三债未闭（Assembly 仍 `sorryAx`，与基线逐字同）；D3 未动；SORRIED −0。两文件 apply 前同样以 untracked 出现在主仓（PR-68 现象），内容与 patch 逐字节同。
- **2026-11-28（SignCert V4 y6 全窗口 `hcurv` 落库 `f433312e`；51 盒 / 430 行）**：
  ① **资产**：`lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignWindow.lean`（430 行）新增；`curv6_nonpos_window : ∀ t ∈ Ioo 2 2.4635, g4cpCurv6 (5/2)(9/4)(5/2)(11/4) 2 t (−50/13) ≤ 0` 与 5 条支撑声明全部标准三，零 `sorryAx`；主仓无 importer，Text/Final 维不变。
  ② **方法不是 centered**：TM 在 `w=1/256` 的 `err=15977.3`、loBound ≈ −1e5（`(A·u)²≈2.5e11` 与 ~9 个数量级相消）；符号导数 344,189 节点、K≈1.6e3 ⇒ 30–60 min/盒。两者都判结构性/成本不可用。
  ③ **实际证书**：51 个自适应 dyadic 盒（宽 15…40/4096，零重叠，覆盖 `[2,631/256] ⊇ (2,2.4635)`），每盒 1 条内核 `decide` + 1 条 `SignCertIcc.glue`；最小余量 +0.000901（盒 3）。
  ④ **独立验收**：编排者独立复编 RC=0 / 0 error / **644.94 s / 6.46 GB / olean 664,240 B**；6 条 `#print axioms` 全标准三。patch 内容 SHA `c8bb2b72…` 与编译源逐字节同。
  ⑤ **流程 ERRATA**：车道 DELIVERY 的“用户明批 Run the 51-box closure”属实，但批准发生在车道内，因 UI 未同步到编排者；用户 2026-11-28 已确认。收线时主仓有一个未跟踪的 `Gamma4SignWindow.lean`（与 patch 同内容，apply 前已存在）——untracked 不是 tracked 改动，但破坏了编排者的 clean-tree 假设，记一笔。
  ⑥ **边界**：不闭任何债；12 片 V4 批量和 5D 盒未动；SORRIED −0。
- **2026-11-28（wt0 单叶 emitter v2 发车；用户明批选项 2）**：
  ① **回执**：`wt0-emitter-v2-w1` = `agent_a97a6596`；≤1 Lean；主仓 tracked 只读；工作树 `/tmp/wt0-emitter-v2-w1`、快照 `~/c17_backup/lane_snapshots/wt0-emitter-v2-w1/`；无 timeout。
  ② **目标**：把 QITNPEA emitter v2 配方移植到 wt0 的 264 节点二阶叶（case 13067 / node id 8 / `LLLLLLLL`；盒、CSE、439 行 kit 逐字节不动）。**不是** 80/79 量产、不接 Assembly、不减 SORRIED。
  ③ **A0 gate（零 Lean）**：compile9 60 条 error 行分类（41 `dependsOnNoncomputable` + 3 `rfl` + 11 type mismatch + 4 unknown + 1 application；DELIVERY 的“15”= 3+11+1 非机械）；52.8 MB / 7,724 lemma = 6.8 KB/lemma 归因；264 节点值是否 2^256 网格；10 节点 `roundQI`/`roundJet` 小实验 vs 精确字面量压缩，gate 每 lemma ≤1.5 KB、整叶投影 ≤8 MB。不过就停并交 residual。
  ④ **A1**：最多一枚 264 节点叶、3 模块；v2 模板 `qB z` + `floor_div_eq_of`/`ceil_div_eq_of` + `hw3` 分支界 + `hslack`；验收宽 error 扫描 + olean 文件名 + `#print axioms`（标准三、零 sorryAx）；PASS 只算 RECONSTRUCTED-LEAF 机制样例，D3 仍 OVER-BAND 时不落库。
- **2026-11-28（SignCert 缺口 A/B 落库 `c308f097`；样本 hcurv 部分，1,404 行）**：
  ① `Gamma4SignAtomEval.lean` RC=0 / 0 error（宽 error 扫描）/ 101.1 s / 6.94 GB / olean 19.4 MB；49 条标准三 + 2 个内核 `decide` `[propext, Quot.sound]`，零 `sorryAx`；无 importer。
  ② **缺口 A**：`dih2y1..6_eval` 6/6；12 个 x 原子（`dihX1..6`、`dih2x1..6`）12/12；11 个叶子恒等式 11/11。**缺口 B**：`lm_eval` 六腿 + `dihY1_eval` + `g4cpD2_6_eval`（L=−50/13）+ `g4cpS2_6_eval` + 单条 `g4cpCurv6_eval`。
  ③ **缺口 C 部分**：样本 `hcurv` 在 `(2, 2.017578)` 用 8 个重叠子盒 + `SignCertIcc.glue` 真闭；`#eval` 实测 `0−curv6` 首盒 O(w)（Σ|f'|≈90），w≤1/256 ⇒ 全窗口 119 个无重叠盒（119/119 过，min lo=+0.1467），单盒 ≈11 s/5.8 GB ⇒ ≈22 min/≈480 行（超 450 行线，需明批）；centered form ≈11 盒/130 行。
  ④ **ERRATA**：467 KB 恒等式不需要 `div_eq_div_iff`+非零假设；真因是 `Dyadic.toReal` 的 `(↑4:ℝ)` vs `OfNat 4` 和 `simp` 展开 `deltaX/upsX`。正解全展开 + `push_cast` + `ring`；组合原子用 `generalize` 分层（12 条全展开 108 s/13.7 GB，分层后整文件 8.25 s/6.31 GB）。
  ⑤ **验收雷区**：`grep -c "error:"` 漏 `error(lean.dependsOnNoncomputable):`（olean 静默不写）；`lean -o` 文件名必须等于模块名。验收三件 = 宽 error 扫描 + olean 存在 + `#print axioms`。
- **2026-11-28（ZTG Bernstein 预认证：6-D 当前表示 UNRESOLVED，顶点 1-D GO；解耦-4/W3 勿发 Lean 量产）**：
  ① **A 解耦-4 36 片 hstep 6-D `f''≤0`**：数学真值 36/36 严格负（最坏 −0.2631，余量 0.263），但原子 Bernstein + 乘积网格的 sound 上界 1 盒 +38.0…+170.7、32 盒 +8.4…+33.1、实测 p=2.1–2.6 ⇒ k*=7.6–22.8/坐标、2.6e4…6.1e6 盒/片、合计 ≈**1.8e3 CPU·h**（0.33 s/盒）⇒ **UNRESOLVED（当前表示）**。
  ② **B W3 7 片**：真值 −0.2561…−0.3909；1 盒 +100.0…+243.3、32 盒 +19.7…+41.8、k*=11.4–14.5 ⇒ ≈**2.7e2 CPU·h** ⇒ 同 UNRESOLVED。
  ③ **C 顶点 1-D GO**：dec4 **36/36 片 = 1,152/1,152 顶点全闭**（1,131 原子 + 21 清分母整多项式，deg N=411/deg D=405，单片无二分）；W3 **5/7 片**，s5/s6 的 4 个 poly 角部分完成。
  ④ **新代数资产**：`f''=Σ A^e c_e`、`A³f''=c₋₃+c₋₁W`（有理、无 atan/√）；与定义级 40 dps 二阶差商对表 43/43，worst rel **1.05e−15**；Δ>0 全 43 盒由 729 系数包络闭合（Δ∈[123.85,618.84]）；独立复现先验 +44.9/+8.94 → **+41.94/+9.36**。
  ⑤ **新负结果/坑**：非切片坐标单调性与凸性均假（每片 2–4 个 `∂f''` 变号、对角二阶导变号）⇒ 顶点降维路封死；6-D 包络宽度由 4 个 `1/(A³u_au_b)` 交叉项主导；kink 权重 `L=−50/13`（不是 −25/13），`recon1.py` 的 `L·DihY2` 写法错误、W/P 表缺 slot 6，不可复用。
  ⑥ **判词**：数学侧无精确反例，A/B 的 UNRESOLVED 只限定当前表示与预算；**不要据此发解耦-4/W3 的 Lean 量产车道**，下一步需换表示（全分子 Bernstein/SOS 或新分量分解）。
- **2026-11-28（ZTG trio 8 符号车道：0/8，但结构定理 `f''=√Δ·V` + pilot 内核验收）**：
  ① 主仓零改动、无 patch；三债 `#print axioms` 仍 `[propext, sorryAx, Classical.choice, Quot.sound]`（与基线逐字同），Assembly 未动。
  ② **结构定理**：8 个字段的 `f''`/`f'` 机械解析成 AST（独立 mpmath 对表 1e-51/2e-8）；`f'' = √Δ·V` 且 V 无根式（所有 106 个 sqrt 的 radicand 都是 `Δ` 或 `4y_i²Δ`；`U≡0` 在 124 点精确）⇒ `f''≤0 ⟺ f''·√Δ≤0`，后者纯有理式，sqrt 闸门消除。
  ③ **量化负结果（限定当前表示）**：整条 `f''` 34,017 IExpr 节点/106 sqrt/83 div；一阶 TM 每维 ks=1/2/3 全失败（`W(Δ)=372` vs `Δ(center)=300`、`Δ≥177`）；单项 `volY2/2`（849 节点）256 盒 err ~50×真实变化、err 只线性随盒宽降 ⇒ 整表达式需 ~10⁴ 盒；**不是数学判否**。
  ④ **pilot 已通**：`(ztgVolY2_y6/2)·√Δ ≤ −1/5`（region 1）16 个 `checkPosTMHull … := by decide` 全 PASS + IExpr 桥 + 代数收口；RC=0/0 error/30.8 s/7.40 GB/olean 2.72 MB/288 行；`expr_eval`/`vol_scaled_of_poly` 标准三，`chk0..16`=`[propext, Quot.sound]`。16 盒 v0=−0.2、81 盒 v0=−2（真 sup −3.32）。
  ⑤ 剩余机械项：pilot 的 16 路 `inBox→boxMem` `linarith` 簿记（4 轮未过已止损）、另 3 片模块、24 region×4 片≈96 张证书；8/8 后才动 Assembly D3。下一车道载体 = “分量·√Δ 标量多项式” + `checkPosTMHull`（`TMParams.empty`）+ `SignCert.mono/glue`。
- **2026-11-28（QITNPEA 309 叶数据侦察：309 是污染叶数，sound 覆盖 312/311）**：
  ① **导出**：case 13031 的 309 叶盒/路径在现有产物中 **0/309**；唯一真实 per-leaf HOL 资产 = 同族 13037 的 248 叶全导出（`fat1-terminal-export-w1/out/result_tree_2028.json`，495 节点，逐叶盒/通道/Taylor）。
  ② **重建**：SAFE-CSE 复放器确定性（两次全跑逐字节同）；13031 全树 = **312 pass / 311 glue**（617 节点，38.78 s / 36.4 MB，叶盒两两不交且体积和精确等于根盒）；首叶与 `first_pass_leaf.json` **19/19 全等**；312 叶全部通过 `qitnpea-leaf-v1` schema，emitter v2 原样接受干跑。
  ③ **ERRATA（关闭 UNRESOLVED）**：原 azure/HOL informal `f/df` 被 CSE 级联改指污染。独立 80 位 Decimal：真值 `f1=−0.080415628`、`∂1f1=−1.634e−5`；原版导出 `f=−0.086072444`、`∂1f1=−2.0226e−2`；SAFE-CSE 复放与真值 1e−8 内一致。13037 真实根盒重放 **495/495 路径盒/glue 轴/split 点逐位同**，仅 17 个判定不同、231/231 共同 pass 叶 `f/df/upper` 不同；legacy-CSE 消融 199 glue / 0 pass。⇒ **309/308 不再作为 Lean 目标，sound = 312/311**。
  ④ **kit 风险**：312 叶 279 PASS / 27 NOTPASS / 6 atn ERROR；NOTPASS 分裂 1 次全过，atn 叶分裂 2–4 层后仍 13 blocked ⇒ 可闭 364/377。根因 kit `errq/2` 松 ~5.8e−3、`atn_box` 只覆盖 `|t|≤1`；13037 的 248 叶同类（214/22/12）。
  ⑤ **成本**：数据侧 8 case <20 min；Lean 312 叶 ≈38.5 h 串行 / ~12.8 h@3、3.4 GB、≈138× HOL ⇒ 量产需 parity 卡 + 用户明批。下一步未开工：kit atn 分支、emitter f2/参数化名；原 309 权威数据需重跑 instrumented HOL（需明批动工具链）。
- **2026-11-28（ZTG trio C1/D1/D2 落库 `fb114ed1`；C2/C3 冻结为 `ZtgTrioSigns`）**：
  ① 三个新模块在 `lean/Kepler/Nli/Kernels/Ztg/Trio/`（namespace 仍 `Kepler.Text`）：`ZTGTrioSecond`（457 行，C1：`ztgDTrioFirst/Second_y1..y6` + 6 `HasDerivAt` + 6 `HasDerivAt2` + 6 连续；复用 `Gamma4ConcavePieces` 的 `2 ≤ yᵢ ≤ 2.8285` 括号，**省 ~26 条 wide 链**）、`ZTGTrioBank`（347 行，36 角 + 8 条 per-slice 假设 + `_of_slice`）、`ZTGTrioConcave`（702 行，`ZtgTrioSigns` 8 字段 + 三条债级 `_of_signs`）。
  ② 编排者独立复编 3/3 RC=0 / 0 error / 0 warning；**48/48 `#print axioms` 恰标准三**；无 `sorry`/`axiom`/`native_decide`；无 importer ⇒ Text/Final 锥不变。
  ③ **债未闭**：三条 Assembly 债仍 `[propext, sorryAx, Classical.choice, Quot.sound]`（与基线逐字同）；D3 未动、删除面 0。
  ④ C2/C3 实测：`f''` max −0.1665/−0.1376/−0.1707/−0.1433/−0.1179/−0.1364；mono min +0.01797/+0.03047。**卡点（精确闭式 + 朴素 IA）**：整盒 `f''` IA 上界 +3.88（k=2 +2.92、k=3 +2.46），`f'` IA [−0.87,+0.76]（k=3 下界 −7.40）⇒ 误差比余量大 20–30×，需多项式分子 + 多维 Bernstein/单调性证书（与 `ztg-joint6-sign-pilot-w1` 同构）；**不是数学判否**。`Kepler.Nli.Core.SignCert` 可作封装层。
  ⑤ 下一步（未授权不自动）：专用车道证 `ZtgTrioSigns` 8 字段 → 三条 `_of_signs` 即闭三债；D3 仍需 Assembly 三行 body 的真证。
- **2026-11-28（SignCert 接口 + V4 y6 smoke 落库 `7f470376`；PARTIAL）**：
  ① `Kepler.Nli.Core.SignCert`（151 行）：`IntervalCert`（`lo'`/`hi'`/`mem`/`nonpos`）/`SignCert` 谓词 + `ofInterval`/`weaken`/`mono`/`const_nonpos`/`add`/`glue`（严格重叠 `b' < b`，无连续性假设）+ toy `-(t-3)^2`；4.32 1.87 s / 2.88 GB，4 条公理全标准三。
  ② `Gamma4SignSmoke`（306 行）：样本 `(5/2,9/4,5/2,11/4,2)`；`volY2_eval` = C.2 实值恒等式（IExpr 影子 ≡ `g4cpV2_6`）；`volY6_check` 内核 `decide` = `[propext, Quot.sound]`；`volY6_neg`/`volY6_signCert` = `g4cpV2_6 < 0` 在 `(2,2.4635)`；5.17 s / 6.03 GB，6 条标准三。编排者独立复编 2/2 RC=0 / 0 error，10 条探针公理与车道逐条同。
  ③ **负结果**：分腿组装死路（`curv6_le_of_legs`：三腿只到 −0.22，真值 −0.327）⇒ `hcurv` 必须联合求值；单盒 `Δ` 自然扩张 `[55.9,540.1]` vs 真值 `[236.2,332.7]`，按 O(w²) 估 8–32 子盒，`SignCert.glue` 已备。
  ④ **缺口**：A = 6 个 `ztgDihY2_y*` 的 C.2 原子（`dihX6_eval` 残差 467 KB，需 `div_eq_div_iff` + 非零假设）；B = `g4cpD2_6` 的 `ℓmfun` 常数 + `L·g4dDDihY1`。**ERRATA**：`g4cpCurv6` 求导后无 arctan（只需 `√Δ`）；`IExpr.const` 只吃 `Dyadic`，`2.4635=4927/2000` 无 dyadic 表示，V4 片表角点不能直接当 `const`。
  ⑤ **不闭合任何债**；建议下一步专用车道闭缺口 A（最小样本 + `div_eq_div_iff`，约 240 行），再定标 8–32 子盒，之后才评估 12 片批量。12 片批量现在不做。
- **2026-11-28（CornerTable 通用件落库 `a159ee20` + QITNPEA 首实例）**：
  ① 通用 `Kepler.Nli.CornerTable`（163 行）：`RowCert`（`check`/`val`/`bound`/`sound` 严格界）+ `checkRows`/`checkRows_decide`/`checkRows_sound` + 异质 `checkTable`/`checkTable_sound` + `cornerLB_two`/`cornerLB_two_table`；只用 `List`/`Bool`/`ℝ`，零 QITNPEA 依赖。
  ② QITNPEA T1–T4 拆 4 模块（Core 244 / Poly 615 / Row 221 / Table 161 行），8 条公开 statement 与快照**逐字相同**；`checkRows_sound` 改走通用 `cornerLB_two`（陈述不变）。4.32.2 车道 5/5 RC=0；编排者独立复编 5/5 RC=0 / 0 error（警告 3 条：exponent threshold ×2、push_cast no-op ×1，均继承快照）。
  ③ 公理：`checkRows_decide` = `[propext]`（来源 `Dyadic.ble/blt` 的 `Int` 比较 decide 分量）；`cornerLB_two` / `rowComp_sound` / `dihYAt_sound` / `sqrtD_sound` / `checkRows_sound` = 标准三；新增 **`cornerLB_two_closed`** 由 `Gamma4Val` 的 `g4v_pi_bounds_d8`/`g4v_mm1_bounds`/`g4v_mm2_bounds` 消去三条 bracket，**无外部输入、标准三**。
  ④ 无 importer（`rg` 0）⇒ Text/Final 锥不变；根面 589/48 不受影响。边界：仍是两角点样本，不闭合 309 case / 13 债；ox3q1h/ZTG 复用需自备行级 `checkRow ⇒ threshold < val` 引理。
- **2026-11-28（QITNPEA emitter v2 单叶重发 + 工具件落库 `2cee63b7`）**：
  ① 三探针基线复现：正向 `ProbeHev`/`ProbeHw6Fix`/`ProbeSlack` 3/3 RC=0 标准三；负向 3/3 失败且错误数与 D **逐项相同**（3/3/2）。
  ② emitter v2（`jet6_v2.py` + `emit_leaf_v2.py`）把 case 13031/N13 的同一 SAFE-CSE 重建首叶（416 节点：49 rat / 146 mul / 101 add / 48 neg / 17 coord / 12 sqrt / 26 inv / 6 atn / 5 cst / 5 sub）重发：4 模块串行 RC=0 / 0 error / 444.11 s / 峰值 9.55 GB；30,171 lemma + 932 def，10.94 MB 源。`#print axioms case13031_n13_pass_v2` = `[propext, Classical.choice, Quot.sound]`。
  ③ soundness：11,648 通道 + 44 unary + 2,905 VB/PB 字面量 **0 mismatch**；`v54` 与 D `litKit` 逐位相同；slack 字面量 `+2.0295168891597635e-3`（比 v1 发射值 / D kit 参考均低 2.279e-8，方向安全）；sqrt 盒最小余量 +1.73e-12 / +2.01e-13。
  ④ 负结果：单文件 416 节点 RSS 19.5 GB 时主动 kill（4 模块切分，≤~110 节点/模块）；atn 平凡 sound 参数使 slack 变 **−5.42e-3**；`Fraction` 打印须 `numerator/denominator`；2^-256 尺度 ℝ `norm_num` 不可靠（ℚ + `exact_mod_cast`）；`(((a:ℚ)/b):ℝ)` 会把 coercion 推进除法。
  ⑤ 判词：**restart gate PASSED for ONE leaf**；仍非原 309 认证成员，case/bank/债 0；工具件与 kit 副本、叶 JSON、soundness checker 落 `lean/scripts/qitnpeaemit/`，重发逐字节复验（整叶 + 4 片 + 3 探针 + soundness.json）。
- **2026-11-28（LP id-binding 单叶 pilot PASS：资产落库 `b28f85ac`，章程 ERRATA E1–E5）**：
  ① `PilotPin.lean`（49 行）构造 `LpTerminalPin "204880136538_t0000"`：`graphId`/`ti`/`idCanonical := by decide` + Data 五元组 + `dual_check`/`gamma_lt`；`pilotPinned = ⟨pilotPin⟩`、`pilotCertified = LpTerminalPin.toCertified pilotPin`。编排者独立复编全链 6/6 RC=0（LPFarkas 2.6 + LPCert 13.2 + LPSchema 4.2 + Data 54.5 + Assembly 44.9 + PilotPin 4.9 = 124.2 s），三条公理全标准三；olean 19,720 B。
  ② 负向 N1–N5：错 id / 错 `idCanonical` / 跨 graph 均类型错误；N4 反命题 decide 可证；N5 诚实边界 = pin 只钉 id↔(graphId,ti)，不钉 payload 归属（`LPCert` NEEDS ② 仍另案）。
  ③ **ERRATA**：E1 174 骨架文件自带片装配，pinned 化必须同时发 `lpAll<Chunk>Pinned` + 冻结桥（旧末条 `exact lpT<last>` 依赖 id 盲 defeq）；E2 infeasible pin 已存在 `LPSchemaFarkas.lean:179`（`LpInfeasCert = case + core`，更强），189 叶缺 `case` 字面量；E3 pinned 叶闭合是 `⟨pin⟩`，`toCertified` 只在片装配层；E4 pin 不关 NEEDS ②；E5 `.lake-432/.../shadow/` 4 条自指链，copy 开池后须删并核查 symlink=0。
  ④ 章程已更新（§3.2 / §4 / §5 / §8.1 / §10 / §11）；模板与 README 落 `lean/scripts/lppin/`。不改任何叶目标、不减 sorry、LP-debt 42,889 不变。
- **2026-11-28（ZTG joint-6 prep + Corners 重发：199 代作废，176 正确，Corners 落库 `54c45b67`）**：
  ① prep 的 16 行义务 = 5 已落 + 2 部分 + 9 缺；但 P2 审计 **ERRATA**：正确 12 位置枚举 = **440 原子 / 176 orbit**，已落 176 rep 每个 orbit 恰 1 个 rep ⇒ **无需替换任何 atom 模块**；199 代多出的 23 rep 是 S[10]/S[11] 错排列的虚 orbit（PREP 的「23 NEW」作废）。
  ② P2：重发 `ZTGTrioCorners`（4,871 行 / 509 decl）RC=0 / 0 error，**509/509 公理标准三**，`check_cover_v2` **144/144**，36 角陈述 **36/36 逐字节不变**；旧 17 条 term 陈述在 3 个样本为假（旧 `linarith failed` 是正确行为）。落库 `54c45b67`；无消费者、cone-neutral、根面 589/48 不变。
  ③ 剩余 trio 工作 = **C1** w=2 二阶闭式、**C2** 6 片 f''、**C3** 2 片 mono、**D1** trio bank、**D2** 两搬运、**D3** Assembly（6 项）；`ztg-joint6-trio-w2` 已就绪。
- **2026-11-28（LP 索引盲谓词 DEF-FIX：用户批方向 A + 章程 + 1c pilot）**：
  ① `LpTerminalCertified (_id)` / `LpTerminalInfeasibleCertified (_id)` 的 id 盲缺口：一张证书可见证全部 43,078 条（42,889 bound + 189 infeasible）。章程 `docs/def-fix-charters/lp-id-binding/charter.md`；方向 A = 叶目标升级到 `LpTerminalCertifiedPinned` / `LpTerminalInfeasibleCertifiedPinned`，最终 `lpArchiveCertificates` / `lpArchiveCertificatesDebt` 陈述逐字节不变；`LPCert` 是 Assembly 零 import/零被 import 的旁挂层，根面 589/48 不变。
  ② `lp-pin-1c-w1`（Lean，≤1）：`PilotCM204880136538` 的 id `"204880136538_t0000"` 单叶 pin（`graphId`/`ti`/`idCanonical`/`lp`/`d`/`Y`/`D`/`G`/`check`/`bound`）+ `LpTerminalPin.toCertified` + 负向类型证据 + olean/墙钟/RSS + 生成器模板；不做批量、不改主仓。
  ③ 后续：189 infeasible re-target → 42,889 bound generator（LP 数据仍 deferred-compute）；F 的 LP 压缩卡 D1 以本 DEF-FIX 为前提。
- **2026-11-28（QITNPEA V4 凹性件落库 `a74707fb` + 三探针 `qitnpea-hol2-probes-w1`）**：
  ① V4：花名册 **11→12 片**（补 `y4 ∈ L2=[2,2hmin]`）；`Gamma4ConcavePieces.lean` 1,736 行（6 条二阶导闭式 + 6 条实值恒等式 + 6 条 `ConcaveOn` 归约 + 12 条片定理），4.32 单编 RC=0 / 0 error（38 s / 6.9 GB），抽检 4 条标准三；条件式（`hcurv`/`hcont`/`hΔ` 作假设），**不减债**；剩 `hcurv` 的 5 维可判定符号证书。
  ② 三探针：kit RC=0、30 条标准三；`hev`/`hw6`/`slack6` 按现发射器全 FAIL、按最小修法各自 PASS；restart gate **BLOCKED as emitted**；emitter v2 五条规格（`round_out`、`qB z`、逐节点 `floor_eq_of`/`ceil_eq_of`、分支界 `hw6`、一元盒精确 `isqrt`）；`atn`/`inv` 仍 UNRESOLVED。
  ③ 快照：`qitnpea-v4-concave-w1/`、`qitnpea-hol2-probes-w1/`；主仓只多 `Gamma4ConcavePieces.lean`，无 downstream ⇒ Text/Final 锥与根面不变。
- **2026-11-28（NLI 重分诊 + 证书压缩侦察）**：
  ① `nli-retriage-greenlist-w1`：48 债 = GREEN 11 / WAIT 34 / NO-GO 1 / BLOCKED 2；GREEN 前 3 = ZTG joint-6 trio（−3，0.85）、joint-6 W2+W4（−2，0.70）、ZTG 解耦-4（4 债，0.30）；8 条 ERRATA（Assembly 行号锚失效、§8 “11/13” 与花名册不符、`Kepler.Targets.Wt2A` 不存在、DEBTS ZTG 10 行过时等）。
  ② `cert-compaction-scout-w1`：族 A `TskXLLIPLSAtan1*`（6,612 叶 / 615,415 行 / 1.63 GB olean）+ 族 B LP（349,380 行）；三档合计 **987,616 → 50,400 行、80.4 MB → 1.8 MB，仓面 2,681,089 → ≈1.744M（−35.0%）**；Tsk 族 83.3% 字节不可压，紧凑化对行数 −98%、字节 −16%、T1 olean 无效；3 个审批点 = 生成物 policy 扩面、`LpTerminalCertified` 索引盲谓词 DEF-FIX、olean 测量窗口；QITNPEA 表件 `checkRows_decide`/`cornerLB_two`/`rowComp_sound` **只在快照、不在主仓**。
  ③ 快照：`nli-retriage-greenlist-w1/`、`cert-compaction-scout-w1/`。
- **2026-11-28（R3 sym 切维探针 `nli-r3-emitter-probe-w1`：NO-GO + RECOST 下界 ERRATA）**：
  ① 零 Lean，主仓零改动；`bb_arb` 单进程、确定性、逐字节复跑。`--gsplit2`（straddle 感知切维）实测 IYOUOBF **−3.28%** / RIBCYXU **+0.24%**（200k 节点），预登记门槛 ≥20% 未达 ⇒ **NO-GO**；`--gsplit` 附带 RIBCYXU +9.12% 但两债反号，只留低优先候选。
  ② **归因推翻**：HOL 原版同为 widest-dim + midpoint（`informal_search.hl:28-49`、`:190-201`、`informal_taylor.hl:60-76`）；HOL 叶经济来自 `Cell_pass` 二阶 Taylor + `Result_mono` 塌缩，不是切维。
  ③ **硬发现**：`bb_arb` 是 DFS 叶栈；两债在 400k 节点（200k 叶）仍未闭合，根的一个孩子整棵未展开 ⇒ 收敛叶数 >200k、结构上 ≥400k；F2b 1,116/1,033 h 是**下界**，真实 ≥2,132/≥2,010 h（≥187.5×/≥268.5×）。`RECOST.tsv` 的 `bb=TRUNC` **29/34 行**叶数/核时均为下界；`build_recost.py:12-13` 的 “unclosed <1% ⇒ tree complete” 对栈引擎无效。F2b 解冻前先用一条跑到 CLOSED 的代表债校准。
  ④ **PARITY**：D1 >2,500×/>2,083×、D5 ≥187.5×/≥268.5× 均 OVER-BAND；整卡 OVER-BAND，设计无效（§7.3）。
  ⑤ 6 条 ERRATA 已落 `docs/nli-campaign.md §9.4/§9.5/§9.6`；快照 `~/c17_backup/lane_snapshots/nli-r3-emitter-probe-w1/`（DELIVERY/PARITY_CARD/Evidence/data/logs）。
- **2026-11-28（NLI reorg P5-b `73f4a70f`：`NliBanks21` 搬入 NLI 树 + 221 W1DC 生成物重钉）**：
  ① `Kepler/NliBanks21.lean`（397 行）`git mv` → `Nli/Banks/Cell3/NliBanks21.lean`，blob `4b4927bd…` 全等，旧路径不建 shim；6 个 tracked consumer（`TaylorSecond/{DltCornerWide,M8Kit,W1DC15873,W1aFJet}`、`Wt1TowerDeriv`、`Wt1TowerSymm`）+ 2 个 legacy（`Wt1Edges`、`TaylorSecond/W1DCTermPilot`）只改 import 行。
  ② **生成器/manifest**：`gen_m9.py:556` 模板 import 改新路径（`mk_l1.py`/`boxes221.json` 未动）；`gen_all.py` 新增显式 `--write-manifest`（默认仍 verify-only；与 `--check/--only/--verify-manifest` 互斥，实测 RC=2）；`manifest.sha256` 重钉 221 行、幂等（两次 0 改动）；**漂移仅 import 行**（221/221 换回旧行后 sha256 恰等于旧 manifest，bad=0）。
  ③ **验证（4.32）**：254 模块反向 import 闭包重编 RC=0 / 0 error（7,005 s；221 W1DC = 6,792 s、均值 30.7 s/箱、7.3–7.5 GB/箱，单编峰值 8.99 GB）；合并 P6 后（P6 52/52 源与 `12196186` 逐字节同；合并池重编 `NliBanks11` 5 s / `NliBanks21` 7 s）编排者亲跑根面 `#print axioms Kepler.the_kepler_conjecture_e2e` **589 行、sha256 `b2b6ebff…`、diff 空**（两次：合并池 + `.lake-432` 整池同步后）；新路径样本标准三、旧路径负探针 RC=1。
  ④ **闭包/闸**：Text 锥 **885、Final 9,165 均不变**；`check_acceptance_targets` PASS、`sorry_census --check` PASS（43,421 / 498 / 496 / 53 / 48 / 48 / 42,889 全不变）；`make gen-wt1` 写 221 件（mismatch 0）、`make check-wt1` 0 bad，主仓重生成 221 件与车道编译集逐字节相同。
  ⑤ **池状态**：`.lake-432` 整池 `rsync -a`（305 文件 / 1.83 GB；现 9,487 olean），旧路径 `Kepler/NliBanks21.olean` 按策略保留但无 import 引用。
- **2026-11-28（NLI reorg P6 `12196186`：36 个 NLI-only Text 模块搬入 NLI 树）**：
  ① 36 件 / **74,812 行**（14 件 9,205 + 用户扩单 22 件 65,607）`git mv` 到 `Nli/Kernels/Gamma4`（14）、`Nli/Kernels/Ztg`（9）、`Nli/Kernels/Ztg/Trio`（7）、`Nli/Banks/Tsk/PackIneqBiefjhu`、`Nli/Banks/Cell3/W1DCAssemblyFinal`；namespace 不变 ⇒ FQN 全不变。
  ② 77 条 import 切新路径（**54 文件** = 44 非 legacy（29 个搬移件仅改自身 import 行 + 15 个集外，含 `Assembly.lean`、`Nli/Assembly/Nli`）+ 10 个 legacy import-only）；7 件纯 R100，其余 R098/R099 仅 import 行；**+77/−77 全为 import 行**。
  ③ **验证**：52/52 模块 4.32 编译 RC=0 / 0 error / 0 warning（3,129 s；CornersK 565.6 s / CornersP 542.2 s / Final 13.6 s，大件 RSS 19–20 GB 单进程串行、与 P5-b 错峰）；编排者亲跑根面 `#print axioms Kepler.the_kepler_conjecture_e2e` **589 行、sha256 `b2b6ebff…`、与 P6 前 diff 空**；旧 W1DC olean 链经重编 `NliBanks11` 仍可加载，clean 池负探针旧模块名 unknown。
  ④ **闭包/闸**：36 件对 Text 锥闭合（锥内 0 件）⇒ default **885 不变**、Final **9,165 不变**；`check_acceptance_targets` PASS、`sorry_census --check` PASS（43,421 / 498 / 496 / 53 / 48 / 48 / 42,889 全不变）。
  ⑤ **provenance**：`CornersK/P`（`probe/kp_gen.py`）、`CornersHM`（`probe/w1b_gen.py`）、`ZTGG4Corners`（`probe/g4_corner_gen.py`）等为外部/机器生成物，生成器不在仓内，重跑会写回旧 `Kepler/Text/` 路径；本笔纯搬移、内容零改动。
  ⑥ 221 个 W1DC 的重生成/重编归并行车道 P5-b；本笔验证池保留旧 olean，未触发证书农场。
- **2026-11-28（NLI reorg P5 `20de99c2`：删 58 shim、全树 import 切新路径）**：
  ① 146 条旧 import 切到 `Kepler/Nli/*`（**78 文件**：69 个非 legacy = 51 个 NLI 树内模块 + 18 个外部消费者（`Assembly.lean`、`NliBanks21`、9 个 `W1DCAssembly*`、2 个 `BoxTree*Rows`、ZTG/TaylorSecond kits），加 9 个 legacy 文件仅改 import 行）；**58 个旧路径 shim 全部删除**。
  ② **改动面**：136 文件 **+146/−262**，每一行改动都是 import 行；非 import 行 0 改动。
  ③ **验证（4.32）**：69/69 非 legacy 模块按 DAG 拓扑编译 RC=0 / errs=0（1,508 s；`NliSqrt8` 295 s、`ZTGIJCF4Dih` 175 s、`FhbG3posEndpoint` 269 s，与 P2 持平），`Final` RC=0；编排者亲跑 `#print axioms Kepler.the_kepler_conjecture_e2e`，P5 前后均 **589 行**、sha256 均 `b2b6ebff…`、**diff 空**；`textCapstone` 标准三；FQN 探针从新路径直连通过。
  ④ **闭包/闸**：default Text **885 不变**；`Kepler.Final` **9,199 → 9,165（−34 = 锥内 shim 数）**，fresh checkout 8,932；`check_acceptance_targets` PASS、`sorry_census --check` PASS（43,421 / 498 / 496 / 53 / 48 / 48 / 42,889 全不变）。
  ⑤ **残留断言**：58 个旧路径文件 0、旧模块名 import 0（含 legacy 与 gitignored 文件）；`NliBanks21` 原地保留与 `gen_m9.py` 未动（P5-b 未做）；Assembly import 未裁剪。
- **2026-11-28（NLI reorg P4 `502414b0`：Assembly NLI 债区出栈）**：
  ① `Assembly.lean` 第 188–1842 行（**113 个声明** = 97 个 `nli*` 命名（4 个 private）+ 14 个非 nli private `w2*` helper + 2 个 LP 查询服务引理）原样搬入 `Kepler/Nli/Assembly/Nli.lean`（1,756 行）；Assembly **1,972 → 318 行**，只留声明头/import/open、7 个 Contravening 投影、6 个 `proj_nli_*` 投影和尾部 9 个装配定理。
  ② **零改动证据**：搬块 1,655 行是新区块内唯一连续逐字节子串（sha256 `8c8a9544…`）；新 Assembly = 前缀 + 1 行 `import` + 后缀逐字节成立；声明名集合 113/113 相等、Assembly 保留恰好 22 个。
  ③ **验证（4.32）**：Nli 42.4 s / Assembly 6.1 s / Final 6.1 s 全 RC=0、0 error；重编 `Final.olean` 与 `.lake-432` 基线逐字节相同；编排者亲跑 `#print axioms Kepler.the_kepler_conjecture_e2e`，候选与 P4 前基线均 **589 行**、sha256 均 `b2b6ebff…`、**diff 空**；`textCapstone` 4.32/4.36 均标准三；FQN 探针从新模块只 import 即可解析 `Kepler.Assembly.*`。
  ④ **脚本**：`scripts/sorry_census.py` 的 Assembly 债区改为文件集 `("Kepler/Assembly.lean","Kepler/Nli/Assembly/Nli.lean")`，分桶名固定，输出仍 444+53+1；SORRIED=48 / cone-decl=496 / asm-decl=53 / asm∩map=48 不变。
  ⑤ **口径**：default Text 闭包 **885 不变**；`Kepler.Final` **9,198 → 9,199（+1）**；`check_acceptance_targets.py` PASS、`sorry_census --check` PASS。新 Assembly 318 行（工单估 ~320）。`attribute [-instance] dartDecEq3` 两模块各保留一次，实测无重复报错。
- **2026-11-28（NLI reorg P2+P3 `6377ee30`：58 树内模块 + 8 legacy 资产搬入 `Kepler/Nli/`）**：
  ① **搬移**：58 个树内手写 NLI 模块 `git mv` → `Kepler/Nli/Banks/{Rest,Tsk,Cell3,Ztg}/` + `Kepler/Nli/Kernels/{BoxTree,Tsk,Qitnpea,Ztg,Ox3q1h,Cell3}/`；旧路径留 58 个 2 行 shim（`import` 新模块）；namespace 不变 ⇒ 全部 FQN 不变。8 个 legacy 真资产（10 源文件 → 7 目标，`NliWt0Corner`+`NliWt0LogKit` 合并为 `Kernels/Cell3/Wt0.lean`，两 namespace 逐行 verbatim）拉回；legacy 源删除，不建 shim（迁出前全树零 importer）。
  ② **零改动证据**：58/58 + 8/8 blob SHA 全等；改动面 = 58 A + 58 M(shim) + 8 R100 + 1 R088 + 1 D，`docs/`、`Nli/Core/*`、生成物零改动；apply 后 `write-tree` 与车道 index tree `7622889f…` 全等。
  ③ **验证**：4.32 + `.lake-432` 复制池单文件编译 **155/155 RC=0 / errs=0**（32 min 墙钟）；7 条 `#print axioms` 全 = `[propext, Classical.choice, Quot.sound]`；default 闭包 **885 不变**、`Kepler.Final` **9,164→9,198（+34，零丢失）**；`check_acceptance_targets` PASS、`sorry_census --check` PASS（SORRIED=48 / cone-decl=496 / asm-decl=53）。
  ④ **未搬**：`NliBanks21`（227 扇入，P5-b）、`Text.Gamma4SharpRoute`（永久留 Text）、51 个生成物；被搬模块内部 import 仍走 shim（P5 再切）；`PackingAuto21/Part01` 的 91 个 `bank_*` 陈述未动。
- **2026-11-28（NLI P1 `cd33c431`：Core 抽取 + 删 TextCapstone 死 import）**：
  ① `Kepler/Nli/Core/{Monotone,Sqrt2}.lean` 收编 A1–A5 五簇规范副本（保留原 FQN，`autoImplicit false`）；`NliBanks12/19/22`、`Text/Gamma4Deriv` 删本地副本改 import（+154/−61，证明体零改动）。
  ② `TextCapstone.lean:47/48` 两条零引用 import 删除；Text 锥 **892→885** 模块 / 678,581 行 / 885 oleans；Final 闭包 **9,164**。
  ③ 验证：legacy 模块走 4.32 + `.lake-432`，Text 锥走 4.36；5 条 `#print axioms` 全部标准三；`check_acceptance_targets` PASS；`sorry_census --check` PASS（SORRIED=48、cone-decl=496）。
  ④ 10 份 private 副本保留（本模块证明体引用，P1 不改证明体）；P2–P4 未施工。
- **2026-11-28（代码整理五连：A3 / B5 / B3 / C1a / C1b；用户指示「你自己安排 sub agents 做」）**：
  ① **A3 `42812b30`**：删 `reprove-legacy-unsafe`（唯一 `rm -rf .lake/build`，4.36 下会清空 868 个锥 olean）；`Kepler` lib 保留（单模块 target 提供者），lakefile 明写 DO NOT BUILD；`check_acceptance_targets.py` 守卫强化为 5 条断言（22 PASS）。
  ② **B5 `976ad111`**：95 个零引用死叶模块（111,483 行）`git mv` → `lean/legacy/`（全 R100）；13 个候选因被生成物/生成器/`auto_gate` 根引用而保留；悬空 import 0，闭包逐元素不变。
  ③ **B3 `d3c952df`**：16 组重复引理 → `Kepler.Text.ListKit`；47 模块 +243/−510，净删 53 条声明；49/49 编译目标 PASS，探针标准三。
  ④ **C1a `cbe8273d` / C1b `64634c92`**：8 个 >10k 行文件拆成 23 个 part + 8 个 shim，模块名与下游 import 不变；声明多重集逐文件相等；310 条 private 提升；22+10 模块编译 PASS。
  ⑤ **口径**：Text 锥 **892 模块 / 681,376 行 / 892 oleans**（迁移日 868 / 680,239）；`Kepler.TextCapstone` 重编 7.0 s，`#print axioms` 仍 `[propext, Classical.choice, Quot.sound]`；SORRIED 48 / 根面 589 不变。4.32 仪器基线未重跑（B3 净删 37 声明，复跑时可能小幅漂移）。


> 当前仅保留最近 **20 个日期条目**；迁出的旧窗口原文见
> [`history/changelog-archive-3.md`](history/changelog-archive-3.md)。
> 续号有缺号与历史重叠，以日期条目和 commit 为准，不按续号推测完整性。

- **2026-11-27（4.36 Text 锥收线：868/868 oleans；`textCapstone` = 标准三）**：
  ① **构建**：`KeplerText`（root `Kepler.TextCapstone`）闭包 868 模块全部编过；复用源码一致的
  4.36 olean 170 个，新编 698；调度器 694 次尝试（634 直接 OK，60 首轮 FAIL 全部修复后重编），
  成功串行墙钟 ≈0.92 h / 峰值 RSS 6.4 GB（3 槽并行，`-M 24576 -j 1`）。
  ② **验收**：`#print axioms Kepler.Assembly.textCapstone` = `[propext, Classical.choice, Quot.sound]`
  （无 `sorryAx`/native）。
  ③ **闸**：`check_acceptance_targets` PASS（defaultClosure=868、Final closure=9,138、Final 不在
  默认闭包）；`sorry_census --check` PASS（SORRIED=48 基线）；`docs/sorry-census.tsv` 已按 4.36
  Text-only 口径重生成。
  ④ **修法**：两批 proof-level 4.36 兼容（Set/Real 结构、stale Decidable 实例的 show 重述、
  `interval_cases` generalize→omega/rcases、J 表 ite split→by_cases、`setSum`/Bool.rec、List API
  漂移）；明细 `docs/MIGRATION-436.md` §4.1。无数学陈述改动。关键 commit：`6fb8178e`（LocalAuto20）、
  `5fff234d`（LocalAuto24）、`8682e5e4`（LocalAuto33）、`7b45b06f`（LocalAuto29）、
  `0cdd035a`（LocalAuto18）、`1a96a193`（LocalConcl）、`59c4167e`/`6400002d`（List API）、
  `9886085f`（TextCapstone）。

- **2026-11-27（Text-only 入口落库 `9cd83ba4`：Assembly 7,409→1,972；TextCapstone 868 模块；根面 589 不变；续1651）**：
  ① **结构**：`Assembly.lean` 的 Text 章（接口 defs + helper 块 + `textCapstone`）逐字搬入新模块 `lean/Kepler/TextCapstone.lean`（6,195 行 / 741 imports / namespace `Kepler.Assembly`）；Assembly 7,409→1,972 行并 `import Kepler.TextCapstone`。NLI/LP 骨架与全根保留。
  ② **import 收窄**：`Text/TameSpine/TameList1`、`GoodGraph` 的 `import Kepler.Graphs` 换成 21 个核心 Graph import（import-only）；窄闭包 **868 模块**，不含 CertShards / Top* / Tsk / TaylorSecond / Archive shard。
  ③ **验证**：`TextCapstone` **11.06 s / 6.38 GB / 0 error**；`Assembly` **36.20 s / 8.84 GB / 0 error**；`#print axioms textCapstone` = 标准三；`assembly` = **588**（585 native + 标准三，0 sorryAx）；`the_kepler_conjecture_e2e` = **589**（585 + 标准三 + sorryAx）。Final 闭包 9,138（+1 新模块），根面不变。
  ④ **闸**：`check_acceptance_targets` / `sorry_census`（repo-token 43421、cone 498、asm∩map=48）/ `trust_manifest`（585/585）全 PASS。证据见 `docs/wrapup/TEXT-ONLY-BUDGET.md` §2.2 与 `/tmp/textcap_split/`。

- **2026-11-27（e2e 地图重跑：基线 AR；SORRIED 51→48；仪器 506.43 s / 10.10 GB；续1650）**：
  ① **换装**：`docs/e2e-reachability-map.tsv` **9,686 行**（旧 12,795）；`K_REACH 315,346` / `SORRIED 48` / `K_AXIOM 585` / `MODULES 9,034` / `UNIVERSE 387,267` / `COVERAGE 81.4286%`；口径 II **290,368 / 48 / 585 / 335,356**。
  ② **SORRIED 51→48**：closed 恰 `{nliCell3QZECFICwt0sqrt8, nliCell3QZECFICwt1, nliCell3QZECFICwt2A}`、added ∅；48/48 与 `docs/obligations.tsv` 精确相等；AXIOM 585 名单逐行同序 0/0。
  ③ **跨基线不可比**：全口径 `K_REACH` 2,108,657→315,346 是 2026-11-19 cases 压缩（`CQITNPEAx3725403817` 的 2,777-shard replay 树 → 3 张 Bernstein 叶，源 −97.6%）；口径 II 39,125→290,368 是 wt1 `Text.TaylorSecond` 生成证书（~251k 声明）入锥；COVERAGE 98.5%→81.43% 是旧 Cases 声明留在 import universe 但不在 proof-term 树内。债务轴看 SORRIED/AXIOM。
  ④ **闸**：`trust_manifest.py --check` PASS（585/585、tiling、pins）；`sorry_census.py --check` PASS（map 48、stale-豁免 0、asm∩map=48）；`check_acceptance_targets.py` PASS。仪器命令**不要加 `--run`**（脚本无 `main`，`--run` 在脚本执行完后 rc=1）。
  ⑤ **文档联动**：pq 头、README、map md 基线 AR、`INTERFACES-NLI`、`REPRODUCE`、`obligations.tsv` 头；`sorry_census.py` 的 `EXPECT_MAP_SORRIED` 51→48。证据 `/tmp/reachmap_20261127.out`（已换装为 map TSV）。

- **2026-11-27（Probe A PASS；W5 LP/NLI 接口文档落库；续1649）**：
  ① **条件 capstone 实测**：`kepler_of_computational_half` / `assembly` = **588 = 585 native + 标准三**，**无 `sorryAx`**；`textCapstone` = 标准三。⇒ `ComputationalHalf` 保持 `hNL`/`hLP` 两字段，48 条义务不变；589 根面的 `sorryAx` 恰被条件化移除。证据 `~/c17_backup/lane_snapshots/capstone-probe-w1/`（`DELIVERY.md`、`Probe.lean`、`evidence/`）。
  ② **环境修复**：主仓 4.32 `.lake` 缺 `Graphs/ArchiveData/Pent.olean`（重编 1,756 s / 20.86 GB 峰值，单槽）与 `C1965189142aHullT5..T15.olean`（串行：T5 1,032 / T6 1,298 / T7 850 / T8 620 / T9 222 / T10 318 / T11 436 / T12 404 / T13 407 / T14 308 / T15 131 s；峰值 8.8–11.8 GB）。fresh `Assembly.olean` **49.19 s / 9.50 GB / 12,766,368 B**，装回 `.lake`（旧件备份 `/tmp/capstone_probe/backup/`；`LEAN_PATH` 岛因 §7.1-19 独占解析不可直喂）。后续大件缺失先报告，不无界重建整池。
  ③ **文档**：`docs/wrapup-plan.md` §3 回填 PASS（`bba8fa76`）；`docs/wrapup/INTERFACES-LP.md`（W5，`6193c13b`，含 b2 ERRATA E8）；`docs/wrapup/INTERFACES-NLI.md`（W5，`8f8c06ab`，47/47 名单与 `obligations.tsv` 对表）。
  ④ **账不动**：SORRIED 48 / AXIOM 585 / 根面 589 不变；`obligations.tsv` 仍为 DRAFT，等仪器重跑后由 W2 填 HOL 映射与 hash。

- **2026-11-27（LP scout 收线：NO-GO-NOW；42,889 叶 0 闭合 / 715 CPU·h / 987 GB / +1 TB 闭包；续1648）**：
  ① **判词**：`NO-GO-NOW`。不是预算不足，是**验收方式自毁**——全关后根面 import 闭包 +1 TB，`#print axioms` 跑不起来；部分关减 `sorryAx` 恒为 0（全有全无）。**推荐不带 LP 收工**，hLP 作为 48 条义务之一。
  ② **好消息（机制全通）**：39 文件 / 423,745,951 B 证书齐备；在库 `parse_lpcert.py` 全量重放 = 19,715 图 / 43,078 终端 / 189 infeas / 19,237 单终端图，`LPIds` 43,078 唯一、零缺零重；**189 infeasible 已闭**（Farkas checker + 189 模块 + 标准三，`7ba6b5b7b`）；单记录端到端 `PilotCM204880136538` = **87.03 s / 27.3 MB olean / 标准三 / 0 sorryAx**；id 钉定 schema 已落库（`LPSchema:333/358/362`，`LPAll:553` 未接）；覆盖桥 `LPCoverage.lean` 267 行 / 10 条真证在快照未入仓（成环）。
  ③ **缺的只有 42,889 bound 叶**：中值 **715 CPU·h**（下 369 / 上 1,036）、**987 GB** olean（832–1,171；**磁盘数字见 ⑥ ERRATA E8：b2 49× ⇒ ~17 GB**）、2 车道 **≈15 天**；覆盖桥 2,500–5,000 Lean 行（中值 4,000；HOL 2,333 行）、8–13 车道周；全关 **3–5 个月**。`STRUCTURAL-DIFF`：HOL 15 h 求值 vs 本仓 715 CPU·h 内核重放 ≈48×，产物字节 ∞。
  ④ **池**：`Kepler/LP` 仅 6 olean、`Text/LP` 空、`T*.olean` 0；无副本，copy-only 不存在，只能重编（4–6 h / 5.2 GB）；`find .lake -type l` = 7 全无害（farm 死链已清）。
  ⑤ **ERRATA**：E1 `LpTerminalInfeasibleCertified := True` 已过期（现 Farkas 存在形）；E2 `Text/LP` = 185 项（174 叶 + 11）；E3 bound 分段 = 4,362 + 19,290（189 infeas 另计）；E5 `binary/` = 39 文件；E6 `git ls-files reference/flyspeck` = 0（404 MB 在盘不在 git）。产物在 `~/c17_backup/lane_snapshots/lp-hLP-scout-w1/`（`LP-SCOUT.md` / `cost-model.md` / `inventory.tsv` / SHA）。
  ⑥ **ERRATA E8（用户 2026-11-27 指出；编排者 brief 遗漏）**：27.3 MB 是旧 A0/PilotCM 模板，不是已做过的尺寸优化形态。`lp-packed-single-leaf-w2`（2026-11-19）b2 单叶 = **395,784 B vs A0 19,404,032 B（2.04% / 49.0×）**；wall/A0 1.055×（编排者同窗两轮）/ 1.213×（车道自测），六声明/字段等价/公理逐字节同、0 新公理、RSS 8.25 GB；但它是**单叶 bounded GO，未车队化**（目标源 `T114084514923t0000` 不在主仓 tracked 集，无可落 patch；生成器/解码器只在快照 `gen_arm2.py` + `b2/`）。⇒ 42,889 × 0.396 MB ≈ **17 GB**（不是 987 GB/1 TB），`#print axioms` 闭包可行；CPU 修正 **750–1,250 h**（b2 1.05–1.21× × 715 h 中值）、2 车道 **16–26 天**；覆盖桥 2,500–5,000 行不变；b2 车队化 2–4 周 ⇒ **3–4 个月**。**LP 判词仍 `NO-GO-NOW` 进“有限资源收工”，但理由是 3–4 个月的时间/桥，不是“1 TB 磁盘不可行”**。池恢复范围 = **193 个模块**（189 T* + 4 顶层；源全 tracked），不是重放 42,889 叶。

- **2026-11-27（round 3 收线：OK 12 / 新 BLOCKED 4；CertP 4.36 26.28 GB 破 24 GB 护栏；C-FAIL；续1647）**：
  ① **round 3（1,006 目标）**：**OK 12 / BLOCKED 4 / DEFERRED_BY_BLOCKER 986 / DEFERRED 4**；6 件已落库修复 **6/6 RC=0** 复现（`PackingAuto13` 260.06 s、`Wt1MatanDDAnti` 4.96 s、`ConformingAuto8` 4.35 s、`ConformingAuto14` 4.59 s、`ConformingAuto16`、`TaylorSecond.MatanDDNegTransport`）。
  ② **CertP 专项**：4.36 **OK 750.92 s / 峰值 RSS 26.28 GB（24.47 GiB）**，`-M 24576` 不足、需 **`-M 28672`**。**单件突破 AGENTS §4 的 24 GB 总 RSS 护栏** ⇒ acceptance 必须**独占窗口、单槽**，并单列记录。**用户 2026-11-27 明批「先批了吧」**：仅 CertP 单件、`-M 28672`、pressure <2、记录峰值；不推广到其他件。
  ③ **4 个新 blocker（已转 fixer，`agent_dcedc2c8`）**：`PackingAuto15`（下游 977，37 errors：`dependsOnNoncomputable` `rogers` + `Function expected at` ×29 + simp ×5 + rewrite ×2）、`ConformingAuto18`（548，`:700:8` `if_pos` 同族）、`TaylorSecond.MatanDMonoNegKit`（234，`:99:6` `fun_prop`/`ContinuousOn` 同族）、`CQITNPEA…3817`（门 Assembly/Final，`:129:58` maxRecDepth，先试 2000）。**231 W1DC 仍全 DBB，但无 W1DC 专属失败点**；门在 1)/3)。
  ④ **C-FAIL**：轴网格 K=8 sound **44.4% < 50%**（containment 99.7% 叶跨 slab）；树盒 d=2 61.3% / 24.72 h、d=3 86.0% / 25.85 h，均 <95%。**用户 2026-11-27 明批「走 d」**：D = 现行 landed `checkPosTMHullP`（M1 P3），零新代码、无条件 589；`OVER-BAND` 4.4× HOL 明批入账。**成本订正**：28.1 h 是 checker-only 地板（15.3 s/叶）；**整模块验收按 census 实测 29 s/叶 = 51.6 h 串行，2 车道 ≈25.8 h 墙钟**；FG 15.14 h 仍因 S2 核外不可用。
  ⑤ 580 仍在 93/580 后续跑；主仓 zero 改动。

- **2026-11-27（fixer 台账闭合 24/24；round 3 早期 BLOCKED=0；W1DC 冒烟 NOT_READY；续1646）**：
  ① **台账**：`fixed.tsv` 24 行 = 24 LANDED / 0 pending；`fixes/` 24 patch；链条 `dc5410c5`(3) → `9b973d29`(1) → `50b37b04`(9) → `78f87cda`(3) → `27131f24`(1, SF-113) → `1af316e0`(4) → `c27de576`(2) → `aa154f55`(1, CertP)。
  ② **round 3 早期**：`BLOCKED=0`（CertP 落库后最后一条清掉）；`OK 8 / DEFERRED 4 / DBB 4`，仍在早期；剩余阻塞为采样/预算边界（TskXLLIPLS、TopBoundsHex、TopReplayPent、CertHex/Pent/Quad），按既定裁定不动。
  ③ **W1DC**：8 kit 仍无 olean，`w1dc_smoke.sh` 预检 `NOT_READY` 退出（未起 lean）；等 round 3 编出 kit 段再跑最小盒 `W1DC_15873_RRLR_zero_2`。
  ④ 580 从 93/580 续跑；C 子格研究在飞；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（CertP 落库 `aa154f55`；round-3 2 件落库 `c27de576`；round 3/580 恢复；续1645）**：
  ① **CertP**：用户批；`set_option maxRecDepth 2000`；**4.32 独占 rc=0 / 0 error / 847.61 s / 25,635,405,824 B = 23.87 GiB**；4.36 rc=0 / 673.61 s / 23.84 GiB；`peel4`/`pos_of_pos_mul`/`certP_pos` 标准三、0 sorryAx；一行 option，无陈述/证明改动。
  ② **round-3 2 件**：`ConformingAuto16`（rewrite 位 `have hface` + `rw`；4.32 14.37 s）、`TaylorSecond/MatanDDNegTransport`（typed `ContinuousAt` haves；5.14 s）；4.32 **2/2 RC=0**；落库 `c27de576`。
  ③ **恢复**：census round 3 从 26 行续跑（同步 2 件 patched 源；CertP 3 下游加入）；580 从 **93/580** 续跑。
  ④ native 调研已收线：**维持 585**（见 §1/§3.5）；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（native 调研收线：维持 585；CertP 4.32 独占验证启动；round 3/580 暂停；续1644）**：
  ① **native 调研**：85–91 h 只省 **1.4–2.5 h（2–3%）**，最好 6.4 h（7%）；Tsk native 367/384 s（**12× / 3.66× 慢**，IR 解释器）；W1DC 0.71=0.71；Shard1/Hull 负收益；全族 ~715 h（8× 更差）、**+~44k 公理**。Top\* 10–16×、GoodList 10.4×，但 +305 公理且把 2026-11-06 内核化倒回。**维持 585，不做**。
  ② **CertP**：用户批；patch `set_option maxRecDepth 2000` 已 apply 主仓（**未 commit**）；4.32 独占验证在跑（约 12+ min、RSS ~11 GB 仍升），pass 后 commit。
  ③ **为腾窗口**：census round 3 暂停在 26 行（OK 8 / BLOCKED 2：ConformingAuto16、MatanDDNegTransport；fixer 已修待落）；580 暂停在 **93/580**；CertP 后落 2 件 + 恢复两车道。
  ④ SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（round-2 4 件落库 `1af316e0`；CertP 试验 N=2000 成功，待批落库；round 3 发车；续1643）**：
  ① **4 件落库**：`PackingAuto13`（`private noncomputable def sltZ` + `open scoped Pointwise`；4.32 203.85 s）、`ConformingAuto8`（5.19 s）、`ConformingAuto14`（4.74 s）、`Wt1MatanDDAnti`（5.00 s，**解锁 231 W1DC**）；编排者 4.32 **4/4 RC=0 / 0 error**，4.36 fixer 双验；纯 proof-body/def 修饰/scope，无陈述/生成器改动。
  ② **CertP 试验**：`set_option maxRecDepth 2000`（文件级），**全文件 rc=0 / 0 error、673.61 s / 23.84 GiB**；`peel4`/`pos_of_pos_mul`/`certP_pos` = 标准三、0 sorryAx；patch 未落库。**风险：RSS 仅余 ~160 MB（必须独占槽）；4.32 未实测**。待用户批准落库。
  ③ **round 3 发车**：census 同步 4 件 patched 源，重跑 **997 DBB + 4 DEFERRED**（含 231 W1DC）；CertP 3 下游仍 DBB。
  ④ 580 precompile 38/580；C 子格 S2 研究在飞；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（用户选 C：2×/4×/8× 子格 S2 研究发车；续1642）**：
  ① **定义**：每 shard 根盒沿单轴切 K 等宽 slab，叶按中心归入；每 shard 试 6 轴取最优；表数 199×K，kernel 20 s/表；可选自适应二分。
  ② **目标**：**≥95% lb>0 且总 ≤25 h**；K=8 仍 <50% 或总 >30 h ⇒ **C-FAIL → D（M1 P3 28.1 h）**。
  ③ **交付**：`SUBCELL.md` + CSV + 脚本 + SHA；零 Lean、主仓零改动；结果等用户裁决。
  ④ 其他：fixer 4 blockers + CertP 在飞；580 precompile 38/580；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（wt0 与 QITNPEA 整体状态入战役文档；用户暂停；续1641）**：
  ① **用户裁决**：暂停 wt0 与 QITNPEA 两条任务，不启动新 agent、不自动 resume。`docs/nli-campaign.md` 新增 §10，汇总 route R/旧角点路线冻结、HOL 复刻、SAFE-CSE 首叶、二阶 kit、全部 Lean 未闭合边界与重启门槛；§0.2、§8、§9.3–9.5 的当前指针已同步，历史路线卡不再视为现行派单。
  ② **最终口径**：wt0 保留 80/79 Python 候选树与 439 行标准三二阶 kit，Lean 0/80 + 0/79；QITNPEA 保留 SAFE-CSE 首叶和六维标准三 kit，Lean 单叶 0/1、case/bank 0。两任务均无 patch、无 SORRIED 减债；不得以 kit 成功、Python 正余量或含 sorryAx 的错误输出冒充闭合。其它项目在飞车道不受影响。
- **2026-11-27（S1/S2 工单：S2 核内义务判死；FG 15.14 h 与 589 冲突；round 2 新增 4 blockers；续1640）**：
  ① **S2 实测**：cell 粒度 4,575 叶中 **3,846 = 84.1% `lb ≤ 0`**（中位 −1.77e-2，最坏 −1.04e-1）+ **64/199 shard 根盒 d2 直接失败**（2,037 叶无表）；叶粒度 6,612 条 **+36.7 h → 52 h = 8.2× HOL**；证书化逐节点爆炸。S1 可闭（200–280 行）；T0/T1a/T1b 合计 680–960 行。
  ② **结论**：`CurvTab.Valid` 保持命名 Prop + 核外义务 ⇒ 根定理**条件于 S2**（或加公理），与「`#print axioms` = 589 的无条件验收」冲突；**15.14 h 不能按原契约落地**。等用户裁 **A** 外部 S2/改契约、**B** 叶粒度 52 h、**C** 中间子格 2×/4×/8× 研究、**D** 止损用 M1 P3 28.1 h；T0/T1 暂缓。
  ③ **round 2**：13/13 修复重编 RC=0 + 6 直接下游 OK = **19 OK**；新增 **4 blockers**：PackingAuto13(979)、ConformingAuto8(553)、ConformingAuto14(552)、Wt1MatanDDAnti(250，门住 231 W1DC)；已转 fixer，优先 PackingAuto13 + Wt1MatanDDAnti；CertP 仍 BLOCKED；round 3 待 4 件修完。
  ④ 580 precompile 38/580；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（用户选定 FG 15.14 h 方案；批 CertP 有界 maxRecDepth 试验；续1639）**：
  ① **FG 裁决**：用户「就用 fg 15h 这个方案」= 接受 8.245 s/叶 × 6,612 = **15.14 h**（**2.39× HOL，明批超带宽**），替代当前 51.6 h。验收计划相应 ≈ **49–54 h `[EST]`**（precompile 19.1–23.3 + FG 15.14 + W1DC 3.7 + Top\* 1–2 + 其它 ~10）；**S1/S2 未证，15.14 h 是目标非现状**。
  ② **下一步**：S1（点对偶包络，570–720 行）/ S2（曲率表，400–700 行）证明 + DEF-FIX/量产；`tsk-opt-m2b-w1` 先出零 Lean tier 工单（单 tier >700 行或 3 轮卡死即停）；等槽位再发第一 tier。
  ③ **CertP**：用户批**一次有界 `set_option maxRecDepth` 试验**——`nnL6_10110` 局部 2k→5k→10k，测所需深度/wall/RSS；>10k 或 >20 min/24 GB 停；结果回来再批是否落库；主仓不动。
  ④ 580 precompile 38/580；census round 2 在跑；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（W1DC 冒烟零 Lean 预准备；8 kit olean 未齐，排队 round 2 后；续1638）**：
  ① **目标**：`Kepler.Text.TaylorSecond.W1DC_15873_RRLR_zero_2`（2,971 行，最小盒）；8 个 Kepler kit = `W1aFJet` / `NliBanks21` / `DCJet` / `DCMatanMono` / `DCSqrtLit` / `DltCornerWide` / `LeafKit` / `MatanC1`；assembly 另加 `Wt1Glue` / `NliBanks19`。
  ② **脚本** `scripts/w1dc_smoke.sh`：零 Lean 预检（deps.tsv 解析，缺 olean 打印 `W1DC_SMOKE_NOT_READY` 并退出、不起 lean）；齐了才 4.36 编译一次 + 最小失败点 + R1–R14 分类；W1DC 类不改源/生成器/证书数值。
  ③ **现状**：8 个 kit 均不在 fixer 池，冒烟天然排在 round 2 后；槽位 2 lean + slot1 被占，不起第 3/4 个。下游计数：13 件修复覆盖 ~7,500 模块；W1DC 若出 blocker 优先最小失败点。
  ④ CertP 不动，等用户裁 `maxRecDepth`；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（census round 1 对账收线；round 2 重跑 1,011 DBB（含 231 W1DC）发车；续1637）**：
  ① **round 1 终值**：OK 1,008 / REUSED 100 / BLOCKED 14 / BUDGET_CAP 3 / DBB 1,011 / SAMPLED-OUT 7,001 / PENDING 0（driver "nothing pending; done" 09:34:30）；13/14 已落库（`dc5410c5`/`9b973d29`/`50b37b04`/`78f87cda`/`27131f24`），只剩 CertP。
  ② **round 2**：census 车道恢复，同步 13 件 patched 源 + 删旧 olean，重跑 **1,011 DBB**；**231 个 W1DC 全在 DBB**（Wt1TowerKit 解锁），是真正的 4.36 适配压力段；CertP 的 3 个下游仍 DBB。
  ③ **fixer**：watcher 继续 10 min；新 BLOCKED 按独立 repo 双版本 + 公理三路 + patch；**W1DC 冒烟暂不做**（580 + native 调研 + census round 2 已占 3 lean）。
  ④ **CertP 决策仍待用户**：有界 maxRecDepth 试验 / 拆重生成 / 暂缓；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（PackingAuto9/Wt1TowerKit/ContraFanDeep 落库 `78f87cda`；SF-113 PackingAuto12 落库 `27131f24`；剩 CertP 待裁 maxRecDepth；续1636）**：
  ① **落库**：`PackingAuto9`（private hyp `rogers V ul v` → `v ∈ rogers V ul`；4.32 6.62 s / 4.36 8.01 s）、`Wt1TowerKit`（positivity lambda hoist；7.15/20.45）、`ContraFanDeep`（linarith hoist + 显式 `h1''`；23.97/41.89）——编排者 4.32 **3/3 RC=0 / 0 error**，fixer 4.36 RC=0。
  ② **SF-113**：`ROGERS_INTER_V_LEMMA` 公开假设印刷形 `rogers V ul v` → `v ∈ rogers V ul`；HOL `marchal2.hl:626` 原文应用形、`Iff.rfl` 零语义；4.32 12.13 s RC=0 / 4.36 26.48 s RC=0；patch 存档 `docs/statement-fix-proposals-patches/113-packingauto12-set-membership.patch`；落库 `27131f24`。
  ③ **剩 1 = `CQITNPEA…CertP`**：26,777 行生成证书；`by_cases` 从 `:19075` 起 **100 条同型 max recursion depth**（每 15 行一条），census wall **614.53 s / RSS 19.27 GB**；4.32 olean 存在（700 MB）；文件只设 `maxHeartbeats 4000000`，未设 `maxRecDepth`。**唯一旋钮 = `set_option maxRecDepth`（车道禁令，需用户批）或重生成/拆浅（生成器/信任面改动）**；请用户裁决：(a) 批一次有界 maxRecDepth 试验（如 10,000，局部到失败块，测所需深度 + wall/RSS）；(b) 拆/重生成；(c) 暂缓。1,011 DBB 等此件。
  ④ SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（census 完成 9,137 行：14 BLOCKED；9 件 Text 修复落库 `50b37b04`；续1635）**：
  ① **census 完成**：9,137 行全 final = **OK 1,008 / REUSED 100 / BLOCKED 14 / BUDGET_CAP 3 / DBB 1,011 / SAMPLED-OUT 7,001**；lean wall **12.73 h**；OOM/PENDING 0。BUDGET_CAP = `PentR.K001`、`BoundsHexS000`、`S013`。
  ② **公理**：30 OK 样本全标准（29 三标准 + 1 `[propext,Quot.sound]`）、0 sorryAx；5 叶 4.32/4.36 形状 5/5 same；CertShards 12/12 逐名对 trust-base；Top\* 9 件无 native 公理。
  ③ **9 件已修落库 `50b37b04`**：ConformingAuto1/7/12/13、LocalAuto4、LocalAuto13、P22EdgeCount、PolyAuto3/5；纯 proof-body/scope，无陈述/定义/生成器改动；编排者 4.32 亲跑 9/9 **RC=0 / 0 error**，fixer 4.36 双版本 RC=0。**剩 5 blocker**：PackingAuto9/12、`CQITNPEA…CertP`（max recursion depth，101 errors）、ContraFanDeep（linarith）、Wt1TowerKit（positivity）；1,011 DBB 待修后复跑。
  ④ SORRIED 48 / AXIOM 585 不变；census 快照 1.9 GB / 13,735 哈希 / 0 symlink。

- **2026-11-27（QITNPEA Lean 单叶最终验收：PARTIAL + STRUCTURAL-STOP；续1635）**：
  ① **有效 kit**：`agent-mc80k1cf` 交付 127 文件，编排者 SHA **126/126 PASS**（manifest 自身不计）、无 patch。`QitnpeaTaylor6.olean` 实测 552,192 B，`QitnpeaKit6.olean` 3,994,736 B；kit_compile96 恰 30 条公理输出、无 sorryAx/error，全标准三。六变量 taylor6/taylor26、Fin-6 jet、mem_VBq6/mem_PBQ6、组合子、pos_of_slack6、atnUnaryBox 与常数链为可复用真证资产。
  ② **叶仍未证**：叶 olean 不存在；leaf_compile1–10 全 RC=1，末轮 7 错（hev/heb roundOut-defeq、hw6 三轴、slack6 rfl），`case13031_n13_pass` 含 sorryAx。Python slack 0.00203 只是生成器值；原 f1 定义桥未闭，case/bank 0、SORRIED −0。kit_compile96/leaf10 后按 §7 收线，不再重发或文本修补。
  ③ **后续仅建议**：若用户继续，先把 hev、hw6、slack6 分别做成最小独立探针，通过后才允许重发同一叶，kit 不动；不自动续派，不判 QITNPEA 或 HOL 二阶路线 NO-GO。
- **2026-11-27（QITNPEA Lean 单叶触发结构性止损；续1634）**：
  ① **结构**：已有 kit_compile1–96、leaf_compile1–10 与大量文本手术，远超三轮止损；原 `agent-11` resume / `agent-mc80k1cf` 只整理交付，不再编译、重发或修补。
  ② **有效与未证边界**：kit_compile96 显示六维二阶 kit 多条标准三（atan/pi/sqrt/constants/mem_VBq6/mem_PBQ6/h*6/q6Box_seg/pos_of_slack6 等），kit 80,825 B 可归档；但 leaf_compile10 仍有 hw、hCoord6 wQ 推断、HOL2Jet6 目标和 slack6 rfl 失败，case13031_n13_pass 含 sorryAx。故 Lean 单叶 0/1、case/bank 0、无合格叶级公理，不能拿 kit 成功掩盖叶失败；不判 QITNPEA 或 HOL 二阶路线 NO-GO。
- **2026-11-27（STRADDLE 全量：21.17%，摊销 8.245 s/叶 = 15.14 h = 2.39× HOL；直算代表全族不成立；续1633）**：
  ① **全量 census**（零 Lean，主仓零改动；6,612 叶 / 199 shard，31.0 s，4.7 ms/叶）：**straddle 1,400 = 21.17%**（M2 40 叶样本 15% 偏乐观 +6.2 pt）；`GUARD-NONE` **0**；仅 **2 条** guard 路径（`lrlrllllllr` 1,249 叶、`lrlrlrlllr` 151 叶）；**145/199 shard 无 straddle**（含 73.5% 叶），30 shard 100% straddle；median 54 `.ite`/叶。
  ② **摊销**（叶级 dispatch）：6.30 直算 + 21.17%×15.49 = **8.245 s/叶 = 15.14 h = 2.39× HOL**；M2 直算 + 实测 p = 10.20 s / 18.73 h / 2.95×；**FG 摊销收益仅 1.24×**；族级 dispatch 8.74 s 更差。p 不可压（两条结构性 guard，分裂无效）；≤1.2× 需直算 **≤1.09 s/叶**；集合范数 ~4.2–4.6 s ⇒ ~1.9–2.0×；N=32 4.46× 更差。
  ③ **判词**：**直算代表全族不成立；OVER-BAND 成立且更差**。S1/S2/量产/CertTM/585/契约改动均未做；交付 `STRADDLE.md` + `straddle_all.csv`（6,612 行）+ sample + `p6_straddle.py` + SHA。
  ④ **等用户裁决**：接受 2.39×（需明批超带宽）/ 集合范数 / 维持 M1 P3 4.5× / 止损。SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（用户明批 native_decide + precompile 专项调研；`native-decide-research-w1` 发车；续1632）**：
  ① **用户要求**：专门调研「放开使用 `native_decide` 并多用 `precompileModules`，能快多少编译时间」。
  ② **车道**：`agent_3b69e406`，≤1 Lean；probe TskXLLIPLS 2 叶（典型+最重）、W1DC 1 箱、Interval Cases 典型 + `C6096597438b/Shard1`、Hull 1 件；Top\* 引用已有 A/B；LocalAuto/ZTG/PA 说明 native 不适用。
  ③ **输出**：分族 + 总量三档（只 native / native+precompile），对表 **85–91 h**；新增公理数（逐族件数）、根面 **589→589+N**、bundle 构建成本/峰值、信任类别后果；不改验收契约/不落库。
  ④ **已有锚点**：native 固定费 **2–5 s**；S005 4.05× / S054 1.67× / S017 10.8× / S030 0.63× / S013 >35.7× / BoundsS000 >1,813×；证据 `~/c17_backup/lane_snapshots/kn-native-ab-20261127/`。SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（用户批测全叶 guard straddle；kernel vs native A/B：Top\* 家族信任溢价 ~10–16×；续1631）**：
  ① **用户裁决**：「测 guard straddle」——`tsk-opt-m2b-w1` 转 STRADDLE（同一 `agent_136ccdb4`，**零 Lean**，≤3 h）：修复后 FG 值链上测全族 6,612 叶；先核对 M2 原 40 叶 **6/40 = 15%**，全量 ≤3 h 则全跑、否则 1,000 叶分层；≤5% ⇒ 6.3 s 可代表全族，~15% ⇒ **2.23× OVER-BAND**；不做集合范数/S1/S2/量产。
  ② **kernel vs native 同件 A/B**（4.36 island，同源只换 tactic；每条 native 探针 +1 公理，**不落库**）：`TopReplayQuadShardS005` 9.64→**2.38 s**（4.05×）/ `HexS054` 8.71→5.21（1.67×）/ `HexS017` 56.75→**5.27 s**（10.8×）/ `PentS030` 2.86→4.53（**0.63×，native 更慢**）/ **`PentS013` >160.9 s @24.0 GiB → 4.51 s（>35.7×）** / **`BoundsHexS000` >3,682 s cap → 2.03 s（>1,813×）**。native 固定费 2–5 s、内存 1.6 GiB 级；kernel 交叉点约 5–9 s。
  ③ **总量**：Top\* 106 件（Hex 55 / Pent 31 / Quad 6 / BoundsHex 14）census **1.63 h**（含两个 cap）；GoodListShard 199 = **1.09 h**、ArchivePreShard 198 = **0.17 h** ⇒ 503 件 kernel shard ≈ **2.89 h**。native 同族 ≈0.1–0.15 h，但 +106 公理 ⇒ 违反零新增契约，**不采用**；证据 `~/c17_backup/lane_snapshots/kn-native-ab-20261127/`。
  ④ SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（M2b v2.1：修两个真 bug、两叶闭合；kBox0 6.30 s / T149 6.00 s > 5 s ⇒ `STOP`；续1630）**：
  ① **值链分叉 = 两个真 bug**（`p5_diff.py` 同输入逐节点比值+半径）：**reciprocal 负分母符号**（生成器算出 `+⌈P2/|c|⌉`，应为 `−`；Lean 检查加 `0 ≤ q·c`）；**`ofInterval` 对精确点未给 `r=0`**（“点 1”的格点球是 `⟨2^S,2⟩`，`atan1K` 的 `c=2^S ∧ r=0` 判据永不成立 ⇒ 落 `arctanI`，x=1/N=16 仅 ~2% 精度）。修复后 **0 分叉**，`fy/lin/curv/lb` 与 M2 **逐位相同**（2.4505043659e-02 / 2.4655241899e-03 / 1.4114395778e-02 / +7.8940265344e-03）。
  ② **实测**：kBox0 **6.30 s**（复测 6.65）/ T149 **6.00 s**（复测 6.25）；user 4.35/4.22；RSS **5.79 GiB**；`pt_check` / `checkPosPt_sound` / `FG.mem_mul` 均 **标准三**；RC=0 / 0 error / 零 axiom-sorry-native_decide；`patch.diff` 新增 `PointTMFG.lean` **780 行**，对 `89dab07b` apply --check PASS，主仓 tracked 零改动。
  ③ **判词 = `STOP`（按工单 >5 s 带）**：M2 8.78→6.30 wall（**1.39×**）/ user **1.56×**；`FG.mul` = 1 大乘 + **2 `ediv` + 2 小乘 + ~5 加**，184,838 原语（2.08×），单价 76.4→23.5 µs/op（3.2×）。折算 6,612×6.30 s ≈ **11.6 h ≈1.83× HOL `[EST]`**；若 15% straddle 回落 15.49 s → ≈14.1 h ≈ **2.23×（OVER-BAND）**。
  ④ **唯一量级杠杆未做**：集合范数半径（每节点一个 `R`+`S`，`S'=S_A·S_B`）原语 ~184.8k→~95k，按实测单价折 **4.2–4.6 s**（仍不进 PASS，且需新 S1 接口）。S1/S2/量产/CertTM/585/4.36 均未做。**下一步四选一等用户确认**：接受 6.3 s / 集合范数 / N=32 / 止损。SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（用户明批：全量 575「按你建议批」+ M2b「选 1」；两车道恢复；续1629）**：
  ① **用户裁决**：575 按编排者建议——先补 `CertData.PentTop`/`QuadTop` 两模块 + `QuadR.K000` dyn 对照（~20–40 min），PASS 后全量 575；M2b 选 **1**（修值链分叉再测）。
  ② **`lean436-precompile-w1` Phase 2（`agent_7e945d65` 恢复，≤1 Lean）**：2A 补 bundle + `QuadR.K000`（census 基线 4,478 s）dyn 对照，`QuadR.K000` >40 min 或失败即停；2B 全量 575 串行（`-M 24576 -j 1 --load-dynlib`），每件记 RC/errors/wall/RSS/axioms/statement-hash，tsv 每 25 件 flush、每 50 件或 2 h 报进度；不改源、不接生产、`BUDGET_CAP` 单列、>24 GiB 不放宽、>3 件同因停。
  ③ **`tsk-opt-m2b-w1` v2.1（`agent_136ccdb4` 恢复，≤1 Lean）**：只查/修 `ofInterval`/`fgCeilD`/atan1K 格点层；kBox0 闭合后测 T149；**≤3.4 s PASS / 3.4–5 s BAND / >5 s STOP**；不做 S1/S2/量产/585；结果只交 RESULTS，等用户确认。
  ④ **资源/边界**：census 继续；三槽信号量 + 总 RSS 24 GB 闸仲裁；主仓零改动；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（TopReplayPentShardS013 记 `BUDGET_CAP` 非 BLOCKED：kernel `-M 24576` 上限 / 24.0 GiB；acceptance 单槽重跑；续1628）**：
  ① **实测**（census.tsv / fixer 09:20）：`TopReplayPentShardS013` wall 160.86 s、**RSS 25,769,902,080 B = 24.0 GiB**、error 1「(kernel) excessive memory consumption」；同族 S010–S026 除 S013 全 OK（S024 最大 19.6 GB）；同源 4.32 olean 存在（2026-11-23）⇒ **census 运行时内存预算中止，不是 4.36 代码/证明错误**。源为 `gen_top_shards.py` 机器生成 25 行，**不改源/不重生成分片**。
  ② **处置**：census.tsv 该行改记 **`BUDGET_CAP`**（reason=kernel `-M` memory cap），SUMMARY 列入 **acceptance 未覆盖项**；fixer `known_blocked.txt` 放行、不重复报警。**现在不做 >24 GiB 独占跑**——会越 24 GB 总 RSS 硬闸，独占大内存窗口需用户明批；acceptance 阶段单槽 `-M 0` 重跑并实测峰值。
  ③ **口径**：Top\* 106 件 census 全编完成 = **104 OK + S000 `BUDGET_CAP`（>60 min）+ S013 `BUDGET_CAP`**；族 ≈1.6 h（含 S000 3,682 s）。S013 **不计入代码 BLOCKED**；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（precompile 4.36 pilot = GO：Hex 12.97× / HexR 12.96×；全量 575 投影 19.1–23.3 h；全量待另批；续1627）**：
  ① **实测**（同岛、`-M 24576 -j 1`）：`Hex.K008` 606.00→**46.74 s**（**12.97×**，同岛配对 13.75×）；`HexR.K001` 2,216.29→**170.97 s**（**12.96×**，配对 13.86×）；额外 `Hex.K076` 12.40→3.85 s（3.22×，小件固定费 ~2 s）。**R 族不受益的担心不成立**（12.96× ≈ 非 R 12.97×）。
  ② **bundle**：1,041 模块 = 39 Kepler + 1,002 package + 204 toolchain；lean 2,943 s + clang 221 s + link 57 s = **53.7 min**，峰值 **19.40 GB**（`ArchiveData.Pent` 1,065 s；`HexTop` 946.75 s / 16.93 GB），<2 h / <24 GB，未 `BUDGET_EXHAUSTED`；dylib 100,723,280 B / 70,762 symbols / 0 duplicate。
  ③ **信任面**：两件 `#print axioms` = **标准三 + 各自 1 条同名 native ax**；陈述哈希 `342480f0016e8cb5` / `62793dbe4a10fbd6` **MATCH** `docs/trust-base.tsv`；更强——**olean base/dyn/census 三者逐字节相同**；零新增 axiom/sorry/native_decide/extern，零手写 C，0 symlink，主仓零改动。
  ④ **投影**：全量 575 **19.1–23.3 h**（236–290 h 的 **10.1–15.2×**，含一次性构建；两种模型一致），落在 **≤25 h** 目标内，远优于 58 h 最低线。
  ⑤ **UNRESOLVED / 边界**：Pent/Quad 族未在本 bundle 下跑（需补 `CertData.PentTop`/`QuadTop` 两模块，+~20 min；本次 census 占 23.3 GB 槽未取）；`QuadR.K000`（4,478 s census）未做 dylib 对照，尾部情形估 **35.2 h**（CONDITIONAL 带，仍 <58 h）；生产 bundle 未接入正式构建；计时受 1–2 并发车道影响 ±5%。**全量 575 待用户另批**（续1616 边界：pilot GO 后才谈全量）；SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（wt0 算术侧修复最终验收：STRUCTURAL-STOP + OVER-BAND；续1626）**：
  ① **验收**：`agent-3ww7uxc0` 交付 26 文件，编排者 SHA **26/26 PASS**、无 patch；kit sha256 与旧版逐字节一致（c7a448cf…）。52,838,847 B/45,712 行叶、D3 ~168× 实测一致；10 轮全 RC=1，compile9 两条公理含 sorryAx/RC=1，Lean 单叶 0/1、候选树 0/80 + 0/79，SORRIED −0，不可落库。
  ② **有效与未证边界**：替代算术小探针（norm_num/展开/字面量、hwid）可用；compile9 最少 15 错，剩余两类虽称已修但**未再编译**，不得写成接近通过。compile10 还含 hv 重构回归，修正同样未验收。
  ③ **重要 ERRATA**：旧镜像 matan 端点括号形状（gP_direct 3/2、gP_u 3/3）与冻结 kit（P9 5/4、PU9 5/6）不符，旧 manifest 数值对 kit 不可证；本轮改 kit-true 后 slack 5.765e-3→6.304814e-3 仍正，但只说明数值余量，不是 Lean 证明。工程失败限定当前发射器/证明表示，不判 wt0 或 HOL 二阶路线 NO-GO；后续等用户裁决。
- **2026-11-27（M2b Fixed-Grid v2 收线：`UNRESOLVED / WALL-NOT-MEASURED`；单叶 wall 未取得；投影 ≈4.5–5 s；等用户确认；续1625）**：
  ① **交付**：`~/c17_backup/lane_snapshots/tsk-opt-m2b-w1/`——`PointTMFG.lean` **787 行 / ~60 声明**，单文件 `lean -o` **RC=0 / 0 error**，零 `axiom`/`sorry`/`native_decide`/extern；主仓 tracked 零改动（HEAD `89dab07b`），`patch.diff` `apply --check` PASS。`#print axioms Kepler.Interval.checkPosPt_sound` = **`[propext, Classical.choice, Quot.sound]`**（`FG.mem_mul` 同）。
  ② **已证舍入引理**：`mem_add/neg/sub`/**`mem_mul`**、`le_of_mem/ge_of_mem/abs_le_of_mem/mem_of_bounds`、四条 Euclidean 取整界、`ptLoBound_spec`；未证 `mem_recip`/`mem_sqrt`/`mem_ofInterval`（与 M2 同级 S1 余额）及两条显式取整假设 `hHW`/`hLin`。
  ③ **判词 = UNRESOLVED / WALL-NOT-MEASURED（非 PASS 非 WALL-FAIL）**：M2 同车道重测 kBox0 = 8.78 s（M2 8.61 s，环境一致）；Fixed-Grid 原语 **184,838** vs M2 88,753 = **2.08×**（`ediv` 43,960 + `abs` 43,960 全部来自半径路径）。**单叶 wall 未取得**——kBox0 探针 `decide` 不闭合，连只跑 `evalPtDual` 的 `dualOnly` 也在核内早退 `none`（`#print axioms` 带 `sorryAx`，user≈基线 1.97 s）；已排除证书向量/消费序，未排除 `ofInterval`/`fgCeilD` 逐位一致性；镜像 `fy=2.73` 与 M2 `2.45e-2` 不一致、`curv` 一致 ⇒ 值链某节点分叉。修复顺序在快照 `UNRESOLVED.md` §1。
  ④ **投影不利（非判词）**：184,838 原语 × 实测单价（Int.add 6 / Int.ediv 48 / Int.mul+ediv 98 µs）≈ **4.5–5 s/叶**；DESIGN §3.4 的「× = 1 mul + 1 shift」只在不要半径时成立，而不要半径不 sound ⇒ 3.4 s 目标预计不可达。
  ⑤ **两条负结果**：`atan1K` 点值检测必须下沉到格点层（`c=2^S ∧ r=0`）——Dyadic 端点 `⟨2^164,−164⟩` 永不为语法 `(1,0)`，落 `arctanI` 在 x=1、N=16 只有 2% 精度；`chopCeilTo` 不能当“取到格点”用（`e₀ ≤ d.e` 时原样返回）。不做 S1/S2、T149、量产、CertTM/585、4.36。**下一步四选一（修值链再测 / 接受 ~4.5–5 s 重评 / N=32 fallback / 止损）等用户确认，未确认前不动**。SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（wt0 算术侧修复触发结构+parity 双止损；续1625）**：
  ① **结构**：已有 leaf_compile1–10，最新 RC=1/maxErrors=100（8.83 real/37.01 user/6.20 GB max RSS），远超三轮止损；当前仍有系统性的语法/作用域/未解目标错误。leaf_compile9 的 pass 公理输出含 sorryAx 且 RC=1，只是错误污染，不是定理。
  ② **parity**：当前 `Wt0_13067_LLLLLLLL.lean` 实测 **52,838,847 B**，即使对 HOL 七直接机制文件 314,875 B 也约 **168×**，D3 OVER-BAND，未获用户明批。原 `agent-10` resume / `agent-3ww7uxc0` 只整理交付，不再编译、重发、改 kit 或提高 limits。旧二阶复放/439 行 kit 仍是有效输入，但本轮 Lean 单叶 0/1、候选树 0/80 + 0/79，SORRIED −0；不判 wt0 或 HOL 二阶路线 NO-GO。
- **2026-11-27（census 实测撤销 Top\*Shard 抽样：9 件 3.2–33.2 s，106 件 ≈1–2 h；全量重放下修 303–532 h；续1624）**：
  ① **实测（4.36 census 单 lean，证据 `/tmp/lean436-census-w1/census.tsv`）**：9 件抽样 **9/9 OK / 0 error**——TopBoundsHex S001 3.90 s、S013 3.18 s（S000 **60 min cap 未结束**，`BUDGET_CAP` 非失败）；TopReplayHex S000 33.20 / S027 21.07 / S054 8.71 s；TopReplayPent S000 17.17 / S030 2.86 s；TopReplayQuad S000 7.23 / S005 9.64 s。公理形状：`TopBounds*` = `[propext]`；`TopReplay*` = 标准三；**均无 native_decide 公理**（`decide +kernel`，与文件头一致）。
  ② **ERRATA（续1622）**：前条「`TopBoundsHexShardS000` 31 min 未结束 ⇒ 106 件 50–60 h」是把单件异常外推整族，**作废**。9 件 sum 107 s / mean 11.9 s ⇒ 整族 **≈1–2 h**（105 件 ≈0.3–0.6 h + S000 >1 h）。
  ③ **执行变更**：`skip.tsv` 撤掉全部 97 行 `Top*` `SAMPLED-OUT`，driver 恢复真编 106 件（比抽样更强、成本可接受；仍属 census，**不等于 acceptance 通过**）。
  ④ **预算修正**：全量 4.36 shard 重放 = CertShards 237–465 + Top\* 1–2 = **238–467 h**；加 TskXLLIPLS 51.6 + W1DC 3.7 + 其余 ~10 ⇒ **≈303–532 h 串行**（原记 352–590）。瓶颈仍为 CertShards R 族（222–450 h）；**Top\* 不再是 precompile 方案 A 的缺口**，若 pilot GO，剩余验收串行 ≈ **83–92 h `[EST]`**。SORRIED 48 / AXIOM 585 不变。

- **2026-11-27（用户明批 M2b Fixed-Grid；`tsk-opt-m2b-w1` 发车；结果后等用户确认；续1623）**：
  ① **用户裁决**：「M2b：批，结果回来之后，等我确认再进行任何下一步」。
  ② **车道 `tsk-opt-m2b-w1`（ZCode `agent_136ccdb4`，≤1 Lean）**：只换值链表示（Fixed-Grid `Int` 单格点、尾数 ≤310 bit、对齐 0），保留 `PtDual`/`CurvTab.Valid`/`checkPosPt_sound` 形状，S1/S2 仍为 Prop 假设；kBox0 + worst-case T149 两叶 `decide`，目标 wall **≤3.4 s**、RSS ≤10.5 GiB、标准三、lb>0；**不做 S1/S2、不量产、不测 4.36、不做 C**。
  ③ **边界**：结果回来只交 `RESULTS.md` + 快照，**不进入下一步**；等用户确认后再决定 S1/S2/量产/止损。主仓零改动；`patch.diff` 只加新文件。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（census 第三慢族：Graphs Top\*Shard 106 件 `decide +kernel` ≈50–60 h；抽 9 件；全量上修 287–525 h；续1622）**：
  ① **对象**：106 = `TopReplayHexShard` 55 + `TopReplayPentShard` 31 + `TopBoundsHexShard` 14 + `TopReplayQuadShard` 6；源码 0.8–0.9 KB、`gen_top_shards.py` 单模板，**内核 `decide +kernel`**（非 native_decide）。实测 `TopBoundsHexShardS000` **31 min 未结束** ⇒ 106 件 ≈ **50–60 h**。
  ② **裁决 (a)**：抽 **9 件**（TopReplayHex 3 / TopReplayPent 2 / TopReplayQuad 2 / TopBoundsHex 2），每件 60 min cap（超时 kill 记 `BUDGET_CAP`）；其余 97 件 `SAMPLED-OUT (Top*Shard, full at acceptance)`；任一失败 → 整个 106 回队列。
  ③ **precompile 不覆盖**：106 是 `decide +kernel`；4.32 的 **13.889× 是 native_decide 分片**，dylib 不加速核归约 ⇒ 这条不省时。全量 4.36 shard 重放 = CertShards 237–465 + Top\*Shard 50–60 = **287–525 h**（不含 TskXLLIPLS 51.6 / W1DC 3.7 / 其它 ~10）⇒ acceptance 计划进一步承压；`ArchivePre*Shard` 198 件 avg 3 s 已全绿，单列为非慢族对照。
  ④ 不自批 acceptance 变更；数先记清，等用户裁决。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（QITNPEA SAFE-CSE 首叶进入 Lean；续1621）**：
  ① **用户明批与回执**：`qitnpea-hol2-lean-leaf-w1`，原 `agent-11` resume / `agent-bsemn8sn`，TASK/六维卡先落新快照。固定已独立验收的 case 13031 首叶（DFS node13/depth12/f1、pp=6、upper=-61279551481/8000000000000），不搜索、不换叶、不额外细分。
  ② **施工边界**：复用 wt0 二阶 kit 的中心值/梯度/盒 Hessian/w-膨胀，泛化到六维 6 一阶 + 21 下三角二阶；SAFE-CSE 仅作共享表示，算术优先 norm_num/显式展开/字面量证明，避免 extern-Rat decide/rfl。原 f1 定义桥未证只能记显式机制件，不预支 case/bank 覆盖；完成一片或三轮止损即返回，不做第二片/glue/Assembly。
- **2026-11-27（Design P 一盒原型收线：WALL-FAIL 8.61–8.82 s；根因 Fixed-Grid 未实现；其余硬指标全 PASS；续1620）**：
  ① **交付**：`PointTM.lean` **558 行 / 38–40 声明**，单文件 `lean -o` RC=0 / 0 error / 0 warning / 0 sorry；`patch.diff` 纯新增，对主仓 `d6fb5b74` `git apply --check` PASS；主仓 tracked 零改动。
  ② **硬指标**：`checkPosPt_sound` axioms = **标准三**；叶 `pt_check` = `[propext, Quot.sound]`；RSS **6.194 GiB**；K = **150.6–301.8**（sound 区间二阶 AD，40 叶样本；阈值 550）；lb>0 **34/34** 非 straddle（min +7.83e-3）；12/12 = 11 叶 PointTM 直接闭合 + 1 叶 straddle 回落现 TM。straddle 实测 6/40 = 15%，**分裂无效**（1 级 12/12、2 级 24/24 子盒仍 straddle）⇒ 回落现 TM 15.49 s/叶；全族摊销 **0.85×8.61+0.15×15.49 = 9.6 s/叶**。
  ③ **WALL-FAIL**：kBox0 **8.61 / 8.80 / 8.82 s**（user 6.71–6.87），worst-case T149 8.82 s；目标 ≤3.4 s。**根因不是 op 数**（实测 **88,753** vs B 投影 84,766 = **1.047×**），而是 **75.6 µs/op vs B 标定 31 µs（2.44×）**：原型沿用非规范化 `Dyadic`（指数到 −1790、尾数 10²–10³ bit），**DESIGN §3.4 的 Fixed-Grid 未实现**；`ptChop=−170` 无效（8.38→8.61）。Fixed-Grid（Int 单格点、尾数 ≤310 bit、对齐 0）预计 **~2.75 s**。相对 M1 P3（15.49 s）：wall **1.80×**、user **2.01×** 改善。
  ④ **UNRESOLVED**：`checkPosPt_sound` 的 **S1**（点对偶包络归纳 + 链式法则）与 **S2**（曲率表）仍是命名 `Prop` 假设，非 axiom；已证 = 实数侧归约 + `mem_mulF/mem_absB/mem_chop/abs_le_absHi`；S1 估算 **570–720 行**、tier-0 `D2` **400–700 行**；`CurvTab.Valid` 仍是语义 Prop、非 `decide` 义务；4.36 未测；原 AST（N=4096）单叶 `decide` 在 4.32.2 内核栈溢出。
  ⑤ **下一步（等用户批）**：**M2b Fixed-Grid 一盒 v2**——只换值链表示（Int 单格点、尾数 ≤310 bit），不动 S1/S2，验证 wall ≤3.4 s；PASS 后再投 S1/S2 证明（~1,000–1,400 行），FAIL 则 N=32 fallback。C 不做。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（QITNPEA SAFE-CSE 首叶 PASS；续1619）**：
  ① **结果**：`agent-icdajfoq` 找到 case 13031 首个重建 pass：DFS node 13/depth 12/全左脊/f1，upper = **−61279551481/8000000000000 ≈ −7.66e-3**；13/13 访问节点 SAFE-CSE 开/关 value/first/second/error 逐位一致。通用探针 legacy 17→15、safe=off=17；delta 恢复 347.158…（legacy −152.605…）；旧“根盒 f2 除零”确认为污染伪影。
  ② **编排者独立复核**：SHA **24/24 PASS**；亲跑 `probe_safe_cse.py` 与 `verify_first_pass.py` 均 RC=0、pass f1、通道/存档逐位一致；另从根盒重放记录中的 12 次分裂，精确重建全部 lo/hi/y/w 端点。搜索 13 节点/wall 3.19 s/RSS 14.2 MB，CSE 求值 on 154,212/off 177,568。
  ③ **边界**：仅 **RECONSTRUCTED-LEAF**，不称识别原 309 叶或同序首叶；真实 azure 项形是否触发 legacy 怪癖、safe 提交集与原版是否逐位同仍 UNRESOLVED。零 Lean/零 sorry 变化、无第二片/glue/Assembly；下一棒若进 Lean 需另卡，先复用 wt0 已验证二阶 kit 的六维泛化。
- **2026-11-27（用户明批 Design P 一盒原型；`tsk-opt-m2-w1` 发车；续1618）**：
  ① **用户裁决**：批 Design P 一盒 Lean 原型（「批」）；只验证架构 sound + 单叶 ≤3.4 s，不进入量产。
  ② **车道 `tsk-opt-m2-w1`（ZCode `agent_0df70760`，≤1 Lean）**：新文件 `Kepler/Interval/PointTM.lean`（~350 行，不改 CertTM）：`PtDual`(1+6) + `evalPtDual` + `ptLoBound` + `checkPosPt` + `CurvTab.Valid` + `checkPosPt_sound`；复用 M1 `nsqrt`/`transOn`；worst-case 叶（guard-straddle + 高 K）单叶 `decide`；验收 **wall ≤3.4 s ∧ RSS ≤10.5 GiB ∧ 标准三 ∧ K ≤550 ∧ 12/12 lb >0 ∧ straddle 梯子可行**；K >550 试单元细分（u² ÷4），wall 超限记 `WALL-FAIL`，不调参硬凑。
  ③ **边界**：只做原型；不重发射 6,612 叶、不碰 585/CertTM、不跑全量；主仓零改动，`patch.diff` 对新文件 `git apply --check`；4.36 侧可选附测，缺 olean 记 UNRESOLVED 非失败。PASS 后才谈量产（DEF-FIX + 新卡）；N=32 仍为 fallback；C 不做。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（wt0 同叶算术修复与 QITNPEA 安全 CSE 首叶双发车；续1618）**：
  ① **wt0 `wt0-hol2-arith-leaf-w1`（用户明批；`agent-10` / `agent-qz31d8mc`；≤1 Lean）**：沿用已验收的 pp=3/6 二阶复放、274/518 CSE 数值一致、439 行 kit/十条标准三；固定 `LLLLLLLL`，只换约 170 处 ℚ decide/rfl 侧条件为 norm_num/显式展开/字面量证明。先小探针再改全叶，kit hash、数值、盒、CSE 不动；三轮止损，不做 sibling/nocse 第二件/glue/Assembly。
  ② **QITNPEA `qitnpea-safe-cse-leaf-w1`（用户明批；`agent-11` / `agent-icdajfoq`；零 Lean）**：SAFE-CSE 只共享结构相等的真实重复子式，先在通用探针/delta/根盒及 DFS 每访问节点验开/关 value/first/second/error 一致，再按原 pp/max_depth/最宽轴二分找 case 13031 首个 pass。标 RECONSTRUCTED-LEAF；原版 CSE 怪癖的真实 azure 触发仍 UNRESOLVED，不称逐位复刻；禁 camlp5、额外细分、旧 19k 叶和第二片。
  ③ 两卡与 TASK 已先落各自新快照，均换 fresh agent 避免旧调试循环；完成单件或止损即返回，不自动续派。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（CertShards R 族 2/6 实测：HexR 37 min、QuadR 74.6 min；全量 ETA 上修 237–465 h；主队列优先；续1617）**：
  ① **实测**：`HexR.K001` = 2,216 s（37 min）✅；`QuadR.K000` = 4,478 s（74.6 min）✅；`PentR.K001` >70 min 未结束，90 min kill 记 `BUDGET_CAP`（非失败）。已审计 **11/11**（9 非 R + 2 R）全绿：axioms = 标准三 + 1 条同名 manifest ax，无 `sorryAx`/`Lean.ofReduceBool`。
  ② **全量 ETA 上修**：R 360 件按实测 37–75 min = **222–450 h**，加非 R 14.6 h ⇒ **237–465 h**；先前 236–290 h 只覆盖低端。**precompile 是唯一现实路径**（4.36 pilot 在飞，不干扰其池/进程）。
  ③ **执行**：先恢复主队列（Text 1,000 / Graphs 非 shard ~330 / Assembly 3），主队列跑完再补 PentR2/PentR3/HexR2/Quad 各 1 件（90 min cap）；SUMMARY 记 `R-FAMILY-SINGLE-SAMPLE 2/6 (HexR, QuadR)` + 4 族 `NOT-SAMPLED / BUDGET_CAP (acceptance)`，**不得写成全量通过或失败**。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（用户明批 precompileModules；`lean436-precompile-w1` 发车；续1616）**：
  ① **用户裁决**：CertShards 验收走 **A（precompile）**——「当然需要 precompileModules」；B（按族抽样 + 585 逐名审计）保留 fallback。
  ② **车道 `lean436-precompile-w1`（ZCode `agent_7e945d65`，≤1 Lean）**：4.36 下先做 **1 非 R（Hex.K008/K006）+ 1 R（HexR.K001）** 对照；按 4.32 `prod/build_prod.sh` 模板构建 4.36 dylib 闭包 + `--load-dynlib`；记录 baseline vs precompile 的 wall/CPU/RSS、dylib 构建成本/峰值、模块清单与三哈希；`#print axioms`/陈述逐条对 `trust-base.tsv`；判定 **≥10× GO / 5–10× CONDITIONAL / <5× NO-GO**；全量 575 投影目标 ≤25 h（最低 ≤58 h）。
  ③ **边界**：先 pilot，不跑全量 580；先 Hex 不碰 `PentData`（4.32 峰值 24.52 GB）；主仓只读；不改验收契约；全量 580 仍待 pilot GO 后另批。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（CertShards 全量 4.36 重放实测外推 236–290 h；acceptance 计划触发 >100 h 闸；续1615）**：
  ① **实测（4.36 单 lean，census 车道亲测）**：非 R 族 Hex n=6 = 75.9 / 23.5 / 166.7 / 606 / 304 / 12.4 s（mean 198、median 119、max 606）；Pent n=4 = 771.9 / 259.5 / 29.1 / 11.9 s（mean 268、max 772）⇒ 非 R 215 件 ≈ **14.6 h**（8–36 h）。R 族 `HexR.K001` = **2,216 s（37 min）**；`QuadR.K000` **>62 min 未结束**；R 360 件按 2,216 s → **221.6 h**，按 3,720 s → **372 h**。**全量 575 件 ≈236–290 h（10–12 天单车道）**。
  ② 按 §7.2 记 **`BUDGET_EXHAUSTED`**（限定当前引擎/当前预算；不判数学、不判原命题）。**验收契约「Final 闭包 4.36 全编 + 589」若要求全量 shard 重放则不可行**；替代方案必须用户批：**A)** 4.36 重建 `precompileModules` native 闭包（4.32 三族 580/580 实测 **13.889×**；若同效 → **17–25 h**；R 族是否受益未测）；**B)** 按族抽样重编 + **585 逐名公理审计**（`#print axioms` ↔ `trust-base.tsv`），不承诺全量重编。车道内不自批 A/B。
  ③ census 继续 (b)：R 族各 1 件，`QuadR.K000` 90 min 上限（kill 记 `BUDGET_CAP`），随后恢复 Text / Graphs 非 shard / Assembly。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（CertShards R 变体成本修正：35–52+ min/件；抽样降为 R 族各 1 件；续1614）**：
  ① **9 件样本全绿**：RC=0 / 0 error / 0 sorryAx；`#print axioms` = 标准三 + 1 条同名 manifest ax，**无 `Lean.ofReduceBool`**，与 `docs/trust-base.tsv` 逐名对上。非 R Hex 5 件（K001 76 s / K002 23 / K008 606 / K042 / K076）+ Pent 4 件（K003/K004/K075/K145）。
  ② **R 变体成本爆炸（实测）**：`HexR.K001` **35 min**；`QuadR.K000` **52+ min 未结束**（100% CPU、低 RSS、纯求值）⇒ 先前「218 s 均值」只覆盖非 R Hex 形态；**R 族慢 10–20×**。
  ③ **裁决改为 (b)**：R 族各 1 件（HexR/QuadR/PentR/PentR2/PentR3/HexR2，若 Quad 同形则 +1），样本总数 ≥15–16，reason `CertShards R-FAMILY-SINGLE-SAMPLE`；**任一 R 件失败 → 该 R 族整体回队列**（不是全 575）；`QuadR.K000` 90 min 上限，超时 kill 记 `BUDGET_CAP`（非失败），换该族最小 id 快速件。
  ④ **全量 575 ≈35 h 估计作废**：按 R 360 件（HexR 219 + QuadR 80 + PentR2 30 + PentR 16 + PentR3 10 + HexR2 5）与非 R 215 件（Pent 141 + Hex 62 + Quad 12）分族重算；**若 >100 h 立即报编排者**——acceptance 计划可能改为「按族抽样 + 585 逐名公理审计」，不再承诺全量 4.36 重编。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（CertShards 抽样裁决：24/575，全量 ≈35 h 留 acceptance；续1613）**：
  ① **实测成本**：census 已编 4 件 `Graphs.CertShards.Hex.K001` 75.9 s / K002 23.5 / K006 166.7 / K008 606.0；K009 为 REUSED。剩余 **575 件**（HexR 219 / Pent 141 / QuadR 80 / Hex 62 / PentR2 30 / PentR 16 / Quad 12 / PentR3 10 / HexR2 5），源码均 ~1 KB、合计 0.6 MB，成本全在 `native_decide`；均值 **218 s/件**（23–606），全编 ≈ **34.8 h**（18–48 h 区间）。
  ② **裁决 = 抽样，不全编**（与 TskXLLIPLS/W1DC 同口径）：样本 **≥24 件（含已编 4）**，9 子族每族 ≥2，小族取 min/max + 中间；其余 551 标 `SAMPLED-OUT`（reason `CertShards homogeneous sample 24/575 (trust base; full at acceptance)`）；**任一抽样件失败 → 整族 575 件回队列**；抽样件除 RC/error/sorry 外**必须记 `#print axioms` 与 585 manifest 对应**（`native_decide` 的 `Lean.ofReduceBool` 是否同形），不能只看 RC。
  ③ **SUMMARY 口径**：全量 575 ≈35 h 单列为 acceptance 预算；census `0 BLOCKED` 不含被抽样排除的 551 件；585 逐名公理审计仍为 acceptance 必做项。W1DC 231 全编、Text 1,000 全编不变。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（census 根链 DEFERRED 边界确认：T\* 抽样不是 bug；续1612）**：
  ① fixer 报 `Kepler.Interval.Cases.TskXLLIPLS` = `DEFERRED_BY_BLOCKER`（dep `TskXLLIPLST10 SAMPLED-OUT`），根链 `TskXLLIPLS → PackIneqTskXLLIPLSClose → Assembly → Final` 在 4.36 census 中未编。**判定：既定抽样边界，不是编译失败**；census 的 `BLOCKED=0` 仍有效，但只覆盖已编模块。
  ② **精确计数（census 车道用 `deps.tsv` 去重实算，替换「≈5,700+」EST）**：**196 个 SAMPLED-OUT T\* 的叶并集 = 6,310 个不同 PLeaf**；**199 个 T\* 合起来 = 6,412 = 全部 PLeaf（无遗漏）**。补编 196 个 T\* = 全量 6,412 叶重放（~29 s / 10.3 GB 每叶，≈51.6 h 串行），属 acceptance 阶段，不在 census。
  ③ **3 个 T 模板样本边界**（写进 SUMMARY）：`T1` = Leaf6485–6511（27 个）、`T63` = Leaf4506–4549（44 个）、`T150` = Leaf1651–1683（31 个），并集 **102**。
  ④ **处置**：不提升、不补编、不改 sampling（T\* 仍 3/199）；census SUMMARY 必须写清覆盖矩阵 + 根链 DEFERRED + 全量重放预算 + `0 BLOCKED` 的边界；fixer 只记录不改。W1DC 231 全编不变。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（wt0 严格二阶单叶最终验收：PARTIAL + STRUCTURAL-STOP；续1611）**：
  ① **独立复核**：`agent-vcgwo770` 交付 50 文件，编排者 SHA **50/50 PASS**、无 patch、主仓零改动、SORRIED −0。亲跑 `replay_leaf2.py` RC=0：CSE off/on 求值 518/274、字段完全一致，pp=3 upper = −1965937/400000000 < 0，pp=6 = −381196223947/64000000000000 与存档逐位一致；精确镜像 slack +0.005765。kit olean 实测存在且为 869,400 B，日志十条全标准三。
  ② **真实边界**：二阶 kit（439 行）与复放是有效资产，但 CSE 264,788 B / nocse 467,656 B 叶均未编译通过，Lean 单叶 0/1、候选树 0/80 + 0/79，无叶级 `#print axioms`。leaf_compile8 RC=1/maxErrors=100、4.88 real/5.68 GB，按 §7 收线；最终三 Lean 文件无 limits 提升和禁造边。
  ③ **下一通道**：首个工程阻塞已定位为生成叶的 ℚ 算术侧条件（170 处 decide + rfl/slack + 括号条件），不是 Taylor 模型层爆炸；主环境 decide-on-ℚ 可用性仍 UNRESOLVED，不作环境归因。若用户继续，只换侧条件证明表示（如 norm_num/显式展开/先验字面量证书），保持已验证 kit 与二阶模型不动，不自动续派、不判数学 NO-GO。
- **2026-11-27（wt0 严格二阶单叶触发结构性止损；续1610）**：
  ① **有效进展**：二阶复放 pp=3 upper≈−0.004916 通过、pp=6 与存档一致；`kit_olean3.log` 显示通用二阶 kit 的 mem_VBq/mem_PBQ/hRat/hCst/hCoord/hAdd/hSub/hMul/hComp/pos_of_slack 标准三。CSE 叶源 264,788 B、nocse 467,656 B 已生成，但都只是未验证材料，不能等同单叶通过。
  ② **止损**：已连续 `leaf_compile1–8`；最新 RC=1、maxErrors=100，仍有大量 decide stuck/linarith/application mismatch（4.88 real、5.68 GB maximum RSS）。依 §7，原 `agent-9` resume / `agent-vcgwo770` 只整理证据，不再编译、重发或提高深度。真实覆盖仍 Lean 单叶 0、候选树 0/80 + 0/79；工程阻塞限定当前发射/证明表示，不判 wt0 或 HOL 二阶路线 NO-GO。
- **2026-11-27（Track B 完成：Design P GO，地板 15.0→2.62 s，D5 1.63–1.84× WITHIN-BAND；续1609）**：
  ① **Design P（`tsk-opt-b-w1`，零 Lean）**：点 Taylor（`f(y)`、`∇f(y)` 精确 dyadic 前向 AD）+ **单元级 Hessian 曲率表**（= HOL `m_taylor_error` 结构），取代逐节点 W² 累加；[模型] **84.7k 原语/叶 → 2.62 s/叶（5.7×）**，超过 4.4× 目标。地板解剖 [实测 kBox0 N=16]：467,867 原语/叶，`ble` 55%、`mul` 123,926、`imul` 23,600（48.6% 零操作数）；31 µs/原语单参数自洽（15.0 s/467,867 与 `.trans` 边际两点）。
  ② **候选判词**：两级自然区间 0/12 闭合（相消 27×）死；惰性/零跳过 1.65× 不够；粗导数界死（幅度相消 27×、shard 斜率 19× 膨胀）；均值形式紧度持平；**点 Taylor+曲率 5.7× 采纳**。两条新事实：现 `err` **过证 300×**（真二阶余项中位 2e-3·fB0 vs err 0.72·fB0），换曲率后 lb 4.6e-3→1.6–2.8e-2（12/12 叶）；**ERRATA 对 A**：`ite_both=0` 是计数器假象（`STATS` 只在 `evalFill2D:844` 自增），活路径实测 **6/40 叶有未定 guard**。
  ③ **D5 投影 [模型]**：2.62+0.31+3.4 import = 6.34 s/叶 ⇒ 6,612 叶 **11.6 CPU·h（1.84×）**；叶树合并 −11.8% ⇒ **10.3 h（1.63×）**；decide-only 4.8–5.4 h（0.76–0.86×）⇒ **WITHIN-BAND**。残项 = 3.4 s/叶 import（C 不做）；D1 0.88×、D2/D6 PARITY、D3 25× 现状（目标形态 ≤4 MB，未实施）、D4 STRUCTURAL-DIFF（最小 olean 未测）。
  ④ **唯一真风险（UNRESOLVED §1）**：严格二阶 AD 的膨胀因子 K 未实现；实测幅度型 K=40–70 vs 容差 550（余量 8–13×），严格实现会更大；>550 则需按 u² 细分单元（成本不变、单元数 ×4）。另有 15% guard-straddle 叶需梯子（+15% 叶 vs 回落 15 s/叶），未比较。
  ⑤ **建议（等用户批）**：发一盒 Lean 原型 `tsk-opt-m2-w1`（零到一盒）：`PtDual`(1+6)+`checkPosPt`+`_sound` ~350 行（复用 M1 `TskProbe0SelfCert` 的 `nsqrt`/`transOn`），worst-case 叶单叶 `decide` 实测 wall ≤3.4 s + 21 分量曲率表；**不先做 N=32**（作 P 失败 fallback）；C 不做。SORRIED 48 / AXIOM 585 不变。
- **2026-11-27（QITNPEA 严格二阶单叶最终验收：PARTIAL + STRUCTURAL-STOP；续1608）**：
  ① **验收**：`agent-xsjt70pe` 交付 21 文件，编排者 SHA **21/21 PASS**、无 patch、主仓零改动、SORRIED −0。另亲跑 `ocaml cse_probe.ml` 与 `ocaml cse_run2.ml` 均 RC=0：通用 `a+(g+g)` 探针确实变为 `ref0+(ref0+ref0)`；delta 复放产生 25 refs，`f0 = r3 + neg(r3*x6)`，与交付记录一致。
  ② **关键边界**：该现象证明原版 `find_and_replace_all` 算法在这些输入上存在级联改指，且本复放 value 通道被污染；**真实 azure 项形是否触发仍 UNRESOLVED**，不得判 HOL 原证或 QITNPEA 有错。首个 pass 盒未重建，DFS 左脊无 pass 且被输出上限截断；Lean 0 行、0 公理输出，CSE 成对消融未完成。
  ③ **工具链止损**：camlp5 8.05.04 下 pa_j.ml 约 60 处兼容修补后 `ocamlc` 仍 RC=2，按 §7 收线，不再改 Parser。后续等用户选择：提供兼容 HOL 环境以确认真实项形，或明确允许语义保持的 CSE 修复后再做单叶；不自动续派，不判数学 NO-GO。
- **2026-11-27（QITNPEA 严格二阶单叶触发结构性止损；续1607）**：
  ① **机器现状**：平台时限时无存活本车道进程，快照只有 TASK/PARITY_CARD，`/tmp` logs/out 为空，未见 Lean 样例。车道先调 CSE 引用、数值级联/sqrt，再多轮修改 HOL `pa_j.ml` 兼容层，补丁两次误删/损坏后重同步；已超 §7 三轮结构性止损线。原 `agent-8` resume / `agent-xsjt70pe` 只整理证据，不再 Parser 改造、编译、DFS 或新工具链施工。
  ② **边界**：可交付仅限有文件/输出支持的原版语义、Python/OCaml 数值与 CSE 探针；首个 HOL pass 盒若无完整证据也须 UNRESOLVED。不得把“Python/OCaml 逐位一致”外推成单叶成功或 Lean 覆盖；阻塞限定当前复放/工具链表示，不判 QITNPEA 或 HOL 二阶路线 NO-GO。后续等用户裁决。
- **2026-11-27（Track A 完成：N/叶树/精度都动不了地板；Track B 发车；续1606）**：
  ① **Track A（`tsk-opt-a-w1`，零 Lean）完成**：位精确引擎在 kBox0 逐位复现 M1（N=16 lb `+8.57929462e-4`、N=8 `−7.491e-3`、节点/ΣN 同）；**成本模型订正**：kernel 只走 live `ite` 分支，`ΣN_visited = 93·N`（原 AST 121,344 项，非字面 189,184），`cost_leaf ≈ 15.0 s + 1.055e-4·ΣN_visited`，复现 P0/P2/P3 与 landed 29.16 s/叶。
  ② **Q1 全族 6,612 叶 [实测]**：`N_min = 16` 6,609 叶、`32` 3 叶（kBox2933/2078/1607）；N≤8 全族不可行；N 从 2048/128 降到 16/32 ⇒ ΣN −81×，**51.1 → 27.8 CPU·h** decide-only（+import 57.3 → 34.1 h）= **4.41× / 5.40× HOL**；全族安全统一 N=32 ⇒ 28.1 / 34.4 h（4.46× / 5.44×）。**Q2**：粒度 −80→−24（56 bit）40/40 样本仍正，但 D5 **0%**、D2 仅 −3.3% ⇒ 不是杠杆。**Q3**：叶树自底向上只合并 12.2% 节点，实测省 ≈674 叶（6,612 → ≈5,833，−11.8%）；独立 B&B 在 7/12/19/47 叶四档精确复现落地叶数 ⇒ 落地树已最优；更细分裂不划算（15 s/叶 vs ≤12.8 s 省）。**Q4**：HOL 只暴露 2 单元（y1 95.01% 切，y1=2.8195635、x=7.94994；文档 7.951434357936 为 x-space 假设，**ERRATA**），两半 lb −7.9e4/−3.2e11 ⇒ 2-piece 无捷径。**Q5**：三杠杆叠加最好 **3.89× / 4.77×**（24.6 h decide / 30.1 h +import）；≤2× 需地板 ≤3.16 s（−79%），≤1.2× 需 ≤0.41 s。
  ③ **Track B 发车（ZCode `agent_a852a202`，零 Lean）**：目标地板 15.0 → ≤3.4 s（≥4.4×），评估 two-tier 便宜预检、惰性/必要性跳过、更粗导数界、替代 Taylor 模型、checker/证明形状；交付 `DESIGN.md` / `PARITY_CARD.md` / `EVIDENCE.md` / `UNRESOLVED.md`；判定 GO / CONDITIONAL / NO-GO；输入 = A 的 `tb_decomp.csv` / `tb_nodes.csv` / `q1_leaves.csv`；**不依赖 C**。
  ④ **工程可选（未批）**：AST 统一 N=32（DEF-FIX，−40%，4.46×/5.44×）是 A 给出的最大单笔确定性收益，等用户裁决是否走 DEF-FIX；C（模块合并）按用户裁决不做。SORRIED 48 / AXIOM 585 不变。
- **2026-11-26（wt0 严格 HOL 二阶+CSE 单叶发车；续1605）**：
  ① **用户明批与回执**：`wt0-hol2-cse-leaf-w1`，全新 `agent-9` / `agent-u45hh3gd`；TASK 与六维卡先落快照。固定 case 13067 的重建候选叶 `LLLLLLLL`（node id 8），与旧一阶失败件同盒，复放 pp=3、upper6=-0.005956190999171875；标 RECONSTRUCTED-LEAF，不冒充原运行已识别叶。只做一片及 CSE 消融，不做 sibling、glue、全 cell 或 Assembly。
  ② **路线**：原非 poly `mk_funs` 二阶中心 Taylor + 真 CSE；前三坐标为 `[1,1]`，可在直接 x 空间用三变元 `taylor3_upper` + `nb18_unfold` 精确桥接，不改原六维命题、不绕 y 空间。禁 dcT2、换叶/换盒、额外细分、自有精度及任何 heartbeats/maxRecDepth 提升；旧复放器/盒数据可复用，旧 4M 一阶生成器不可复用。
  ③ **同口径基线**：case 13067 实际在 `ineqs.txt:13066`，注册行 **1,070 B**；原 cell 80/79/147.508340 s 由 urban `:1104-1129` 复核。七个直接二阶/CSE 文件合计 314,875 B（非完整传递闭包）。共享 kit、生成器、单叶数据分别实测，禁止混用基线；量产仍未放行。
- **2026-11-26（wt0 STRUCTURAL-STOP 最终验收；续1604）**：
  ① **交付与真实覆盖**：`agent-8li7yv9o` 返回 PARTIAL + STRUCTURAL-STOP；编排者 SHA **40/40 PASS**，无 patch，主仓零改动、SORRIED −0。原 cell0 的 80/79 Python 候选树保留；Lean **0/80 pass、0/79 glue**，无通过叶、无 case 级 `#print axioms`。leafA RC=134 stack overflow、37.51 real/346.53 user/16.93 GB；Bisect8 RC=1，连续 8 轮触发 §7 止损。
  ② **路线与合规边界**：一阶 dcT2 不是 HOL 二阶中心 Taylor，D2 = DIFFERS。最终 `gen_wt0.py:403` 与两叶源 `:35` 仍实际含 **`set_option maxRecDepth 4000000`**；虽编译失败且未作为修复采纳，也只能归档为失败证据，**不是合规候选、不可落库**。`probe_compile.log` 首行明示是事后转录，不能冒充原始 stdout 日志；环境探针不影响 0 件结论。
  ③ **后续**：不自动续派。若用户继续 wt0，建议另开严格 HOL 二阶单叶卡，复用有效 80/79 树和 matanDD 资产，不修补当前一阶超大生成表示；不判 wt0 或 HOL 路线 NO-GO。
- **2026-11-26（用户裁决 TskXLLIPLS 优化「先 A 后 B，C 不做」；`tsk-opt-a-w1` 发车；续1603）**：
  ① **用户裁决**：先 **Track A**（零 Lean 的叶树/N/精度 Pareto 研究），A 出数后再做 **Track B**（惰性包络设计 + 新 PARITY CARD）；**Track C 不做**（2 车道验收、29 叶/模块合并、精度 Lean pilot 等工程项暂停）。
  ② **Track A 任务（ZCode `agent_b28f1038`，零 Lean）**：用 `pipeline/interval/tmexact.py` 位精确引擎 + `orig_tree_probe.py`，回答 Q1 最小 N 分布（≥40 叶分层，覆盖 Atan1PLeaf/FamA/T\*）、Q2 精度余量、Q3 分裂启发式有界 B&B、Q4 2-piece cut/HOL 树对照、Q5 Pareto 与 Track B 输入；先复现 kBox0 P3（N=16, lb≈+8.579e-4）再外推；主仓零改动，快照 `tsk-opt-a-w1`；单盒结论不得写成全族。
  ③ **目标口径调整（依据续1598/§8）**：3.5 s（1.2×）改为 **stretch**，第一目标 **≤2×（5.86 s/叶 ≈10.8 CPU·h）**；若 A 证明叶树/精度单独收益 <1.3×，则 B 必须主攻 per-node 6 维包络惰性化。SORRIED 48 / AXIOM 585 不变。
- **2026-11-26（wt0 最小 Lean 件触发结构性止损；续1602）**：
  ① **机器证据**：当前无存活 wt0 Lean 进程。`leafA_compile.log` = Stack overflow、RC=134、37.51 real/346.53 user/16.93 GB maximum RSS；`bisect8.log` RC=1，仍有 maximum recursion depth 与 `end`/namespace 错误。已连续 Bisect1–8，依 §7「三轮结构性卡死即止损」，原 `agent-6` resume / `agent-8li7yv9o` 只整理交付，不再编译、调参或提高深度。
  ② **路线差与真实覆盖**：当前生成件改用一阶 `dcT2` + 盒上梯度，不是原 HOL 二阶中心 Taylor 终端，记 D2 DIFFERS；两叶各约 1.074 MB。原 80/79 Python 候选树仍有效，但 **Lean 0/80 pass、0/79 glue**，无通过叶、无 case 级 `#print axioms`、SORRIED −0。判词限定当前一阶超大生成表示，不判 wt0 或 HOL 路线 NO-GO；后续是否改做严格 HOL 二阶单叶由用户决定。
- **2026-11-26（`docs/compile-speed.md` 转为活文档；增补族级成本/M1/L1/6,612 叶说明；续1601）**：
  ① **文档**：`docs/compile-speed.md` 从“2026-11-21 基线存档”改为**编译速度专题活文档**（最后更新 2026-11-26）。新增 §0 一分钟现状；§1.1 闭包 9,137 的族级成本普查（TskXLLIPLS ≈55 h、W1DC L1 3.73 h、Shard 671/最大 1,911.9 s、Hull 1.92 h、TopReplay 0.91 h、LocalAuto 1.55 h、CertShards p50 6.6 s、ZTG/PA/Pent/PentTop/CertD/CertP 锚点、import 地板 8.6 h、4.36 全量重放 ≈74 h 串行）；§3.3 实验台账（W1DC L1 成功、M1 失败、Planarity 拆分、`-j2`/import kit/precompile/负结果）；§8「为什么是 6,612 叶而不是几个」（HOL 7,763 单元、D1 0.852×、引擎差 10×、少叶需更强包络或新数学）。§4/§5 同步补「不要把叶当冗余」「M1 后续 / 模块合并 pilot / census 抽样边界」。
  ② **维护规则**：本页为编译速度数字的持续出处；pq 只记结论并链接；数字带日期/来源，实测与 `[EST]` 分开；构建/驱动改动仍需用户明批。
  ③ 同步 `docs/README.md` 导航注。SORRIED 48 / AXIOM 585 不变。
- **2026-11-26（QITNPEA 严格 HOL 二阶+CSE 单叶发车；续1600）**：
  ① **用户明批与回执**：用户选择严格原版叶模型，新车道 `qitnpea-hol2-cse-leaf-w1`，全新 `agent-8` / `agent-o2zedfd1`；TASK 与六维卡已先落快照。只做 case 13031 一个 Lean 二阶 Taylor+CSE pass 与同盒 CSE 消融，完成一片即返回，不做第二片、glue、其余 case 或 Assembly。
  ② **原版锚点**：非 poly 实际路径为 `m_verifier_main.hl:129-354` 的递归 `mk_funs`，不能拿根表达式直接 Hessian 或现成三变量 `taylor3_upper` 冒充；组合规则锚定 `m_taylor_arith2.hl:138,254,514,768,1198`，终端界见 `informal_taylor.hl:80-103,121-154` / `m_taylor.hl:1179-1229`，真实 CSE 选择与 `Int_ref` 顺序见 `eval_interval.hl:194-264`。叶盒若确定性重建必须标 `RECONSTRUCTED-LEAF`，不得从旧 19k 树挑叶冒充原 309 叶。
  ③ **同口径 D3 基线**：case 13031 注册行实测 **1,344 B**（`ineqs.txt:13030`），8 case 行 11,772 B；七个直接二阶/CSE 文件合计 314,875 B（非完整传递闭包）。旧卡 25,464 B 属不同对象，不沿用。目标标准三/封闭 decide 单列，禁旧一阶 hull-TM、19k 量产、自设 rung/N/out/1e-9 精度或额外细分。
- **2026-11-26（QITNPEA HOL replay 最终验收：PARTIAL + OVER-BAND；续1599）**：
  ① **验收**：`agent-5m43u52i` 交付 35 文件，编排者 `sha256sum -c` **35/35 PASS**；无 patch，主仓零改动、SORRIED −0。直接复核 urban `stdout:1890-1936`：case 13031 = **309 pass/308 glue/1003.303690 s**，入口 pp=6 与 eps=1e-10 见 `main_verifier.hl:18,34`。bb_arb 日志 RC=0、19,234 叶/38,467 节点；HullTreeD 编译 RC=0/4.62 s、maximum RSS 5.65 GB（peak footprint 831 MiB）、olean 270,704 B。
  ② **真实边界**：19,234 叶只是外部搜索；leaf0 的 40,960 B 参数文件无换行结尾且末行截断，stage-B 从未发射，故 **0 条内核叶判定、0 覆盖树、0 case 级 `#print axioms`**。D5 仅能记投影 ≫2×，单叶 decide 成本 UNRESOLVED，不写成实测。判词仍为 PARTIAL + OVER-BAND，不判原命题或 HOL 路线 NO-GO；后续等用户裁决，不自动续派。
  ③ **交付 ERRATA（不影响判词）**：当前快照 `wc -c` = 6,699 + 9,777 + 260,803 + 360,275 = **637,554 B**，D3 = **25.037×**，不是文档的 638,057 B/25.06×；case 13031 实际在 `azure/ineqs.txt:13030`（`:13031` 是 case 13032）。此处只登记勘误，保持已校验快照不 retro-fit。
- **2026-11-26（TskXLLIPLS M1 收线：(b) FAIL、route a 量产 NO-GO；续1598）**：
  ① **M1a 归因（4.32 主口径，单盒 `kBox0`，5 变体）**：P0（R=4096/原 AST/`kParams0`）**28.13 s / 25.16 user / 9.37 GiB**；P1（R=64）28.17 s ⇒ **R 贡献≈0**（R 只喂 `evalPointTM`，本盒 60 个 `ite` guard 全走区间判定，点路径从未进入）；P2（ΣN 189,184→94,592）20.73 s；P3（N 固定 16，ΣN=2,288，landed checker）**15.49 s / 13.46 user / 7.35 GiB** ⇒ N 是唯一杠杆但饱和，**地板 ≈15.3 s** 来自每节点 6 维 `dfB` 包络算术（19,666 节点 × 6 `DInterval.mul`），与 N/R 无关。N=16 是该盒最小可过（lb≈+8.579e-4；N=8 已负）。
  ② **M1b 自证 checker（618 行，主仓零改动）**：核内精确 `⌊√n⌋` + mantissa/granularity/N 全核内重算，证书 **0 个 Int**；`probe_check` = `[propext, Quot.sound]`、`probe_pos`/两条 soundness = 标准三；与 Python 独立回放**逐位相同（322/322 bit）**。但 **wall 17.80/19.79 s、7.64 GiB**——自证化 +2.1~4.1 s user（~100–130 次核内 `nsqrt`）。
  ③ **判词**：(a) PASS；(b) **FAIL**（17.80/19.79 s > 3.5 s，5.1–5.7×；RSS 达标但两条须同时）；(c) PASS。按卡判 **`BUDGET_EXHAUSTED`**（限定当前表示/当前引擎/当前预算、1 盒 × 5 变体），**不判数学 NO-GO**。量产 **NO-GO**：即使 P3 的 N=16 全族可用，6,612 × 15.3 s ≈ **28.1 h** vs HOL 6.313 h = **4.5×**，仍 >2×；且 N=16 跨叶未验证（本盒仅证本盒最小 N=16），全族需重发射 + 逐叶 lb 复核。D2/D3 维度成立（每叶 0 证书 Int），失败只在 D5。
  ④ **下一步（仅记录，未发车）**：唯一可能改 (b) 的方向 = per-node 6 维包络算术**惰性化**（新架构，需新 PARITY CARD + 用户明批）；次选核内开方换 Newton（把 +2~4 s 压到 <0.5 s，不改变 15.3 s 地板）。任一都不自动开车道。卡片/设计勘误：`89×2048+54×128` 实为 **189,184**（非 188,032）；AST 节点 **19,666**（非 19,614），均不影响判词。
  ⑤ **4.36 侧本轮 BLOCKED**（该车道作用域内无 4.36 Mathlib oleans；全局 `/tmp/lean436-trans-workaround-w1/repo/.lake/packages` 可用，如需 4.36 复核另发最小探针）。主仓 tracked 零改动；HEAD 漂移 `738dbb68`→`5924ccab` 为并行车道 docs-only。快照 `~/c17_backup/lane_snapshots/tsk-certunit-m1-w1/`（含 SHA256SUMS；`patch.diff` 4 文件 +677 行，对 `738dbb68`/`5924ccab` `git apply --check` PASS）。
- **2026-11-26（QITNPEA HOL replay 触发 OVER-BAND 停车闸；续1597）**：
  ① **机器现状**：第二次平台时限后无存活 QITNPEA lean/bb_arb/python 探针；leaf0 仅已有 40,960 B stage-A 参数，`params3.txt` 为空，stage-B 内核样例未见完成证据。规格恢复与 bb_arb 外部树已交付，但 14,676–19,234 叶不等于 Lean case 闭合。
  ② **独立停车原因 = parity，不是平台超时**：当前卡实测 D3 = 638,057 B / HOL 25,464 B ≈ **25.1×**；D2 明示 Lean 一阶 hull-TM 与 HOL 二阶 m_taylor **DIFFERS**；D5 全案投影亦 ≫2×。依 §7.3「>2× = OVER-BAND，设计无效，只能用户明批；任一转差即停」，原 `agent-7` resume / `agent-5m43u52i` 只整理 PARTIAL + OVER-BAND 交付，不再跑 stage-A/B、网格或扩算；此前 qitnpea-y6 单片的超带宽批准不转移。后续由用户决定明批当前探针，或改做严格 HOL 二阶+CSE 表示。
- **2026-11-26（fixer 收线：4 件 MECHANICAL、零 SF/DEF；W1DC 成本订正 3.73 CPU·h；同质生成族普查；续1596）**：
  ① **`lean436-fixer-w1` 收线（ZCode `agent_dcedc2c8`，22:14；13 次 10-min 轮询无新 BLOCKED）**：4 个 blocker 全部 MECHANICAL 且均已在此前落库——`dc5410c5`（Basic:87 `norm_num [minSmoothness]`→`simp`；DCKit:216 scoped linter option；Taylor3:131 `Set`-as-structure → `filter_upwards` + `first | …`）与 `9b973d29`（CertTM:1648 `Real.ofCauchy` 字面量 positivity）。本轮重验双版本 RC=0、公理同基线：CertTM 4.36 在 23 个 `ex*` 上 `Quot.sound` 更小，0 新公理/0 sorryAx；Taylor3 仅 2 条无害 linter 警告。**零 SF / 零 DEF-FIX / 零 UNRESOLVED**（`SF_CANDIDATES.md` 空；UNRESOLVED 仅 UPSTREAM_MISSING 停车单）。下游 4.36 实测 Arithmetic 2.09 / Coordinate 1.63 / Glue 1.67 / Bounds 1.82 / InvSqrt 1.87 s，`Cases.C1965189142aHullBase` 23.3 s / 5.78 GB、`HullTreeC` RC=0；census 独立复核 `C1965189142aHullBase`/`TskXLLIPLSAtan1Base` OK。传递下游：CertTM 6,846、Basic 249、Taylor3/DCKit 240，并集 7,093/9,137；验收路径 `CertTM → C1965189142aHullBase → C1965189142aHull → PackIneqBiefjhuClose → Assembly → Final`。快照 `~/c17_backup/lane_snapshots/lean436-fixer-w1/`（112 文件 + SHA）。
  ② **W1DC 成本订正（撤回 10.9 h 口径）**：`fe1ec17f` 已把 221 箱换成 L1（整树 `rfl` 替换逐节点 ev/p/op）。当前 3,124–3,697 行/箱、**55–67 s CPU/箱、olean ~3.6 MB**；总 **13,445.5 s CPU = 3.73 CPU·h**（单车道投影 10,970 s = 3.05 h）。L1 前 `wt1-bulk-a/b/c` 的 169–189 s、39,028 s = 10.84 CPU·h **作废**。census 的 W1DC 抽样指令已撤销，改 **221 盒全编**（才能验 9 个 `W1DCAssembly*` + `W1DCAssemblyFinal`）。
  ③ **全仓同质生成族成本普查（回答用户 2026-11-26 提问）**：除 TskXLLIPLS（6,819 × 29 s ≈ 55 h）外，按实测：W1DC **3.73 h**；`Interval/Cases/*/Shard*` 671（31 MB、48,663 条 `by decide`；最大 `C6096597438b/Shard1` 1,911.9 s / 10.9 GB；EST 2–6 h）；`*Hull*` 18（14 实测 318–1,176 s / 9.6–12.5 GB = 1.92 h）；`Graphs/TopReplay*` 96（87 实测 0.91 h；最大 `TopReplayPentShardS013` 719.9 s / 22.17 GB）；`Text/LocalAuto*` 91（`LocalAuto35` 1,093.1 s / 10.0 GB；90 件 1.55 CPU·h）；`CertShards` 580（p50 6.6 s / 1.6 GB；一件 1,477 s）；`ZTG*` 26（`ZTGJoint0000CornersP` 503.5 s / 21.25 GB）；`PackingAuto*` 27（`PackingAuto21` 483.5–519.1 s / 16.3–16.5 GB）；`ArchiveData.Pent` 1,294.6 s / 20.57 GB、`CertData.PentTop` 973.2 s / 15.48 GB；`CertP` 380.4 s / 22.2 GB、`CertD` 62.8–92.3 s；`BernsteinRoot1100` 348 s / 17.2 GB。另有 Mathlib import 地板：9,137 × 3.4 s / 5.5 GB ≈ **8.6 CPU·h**。排序：TskXLLIPLS 55 h ≫ W1DC 3.7 h > per-case Shard/Hull 4–8 h（EST）> Graphs 重放与 Text 巨件各 1–2 h。内存分级：Pent/PentTop/TopReplayS013/ZTGJointP/PA21/CertP **16–22 GB 单槽**；Hull/CertD/LocalAuto35 10–12.5 GB 双槽；W1DC ~6 GB（EST，import 地板主导）三槽；TskXLLIPLS 10.3 GB 双槽。
  ④ **census 现状**：22:14 OK **412** / REUSED **100** / BLOCKED **0**（round 1）；仍在 TskXLLIPLS 叶族抽样段；W1DC 在 `build_order.txt:8318`。SORRIED 48 / AXIOM 585 不变。
  ⑤ **T\* 结构实测与抽样修订（census 车道回报，2026-11-26）**：`TskXLLIPLST*` 不是纯叶聚合器——每个 T* 直接 import 自己那段**连续 PLeaf 块，实测 21–48 个/盒（平均 ~29）**。因此 16 盒 T* 样本会拖入 506 个 PLeaf（≈4.1 h）；实际取 **3 盒**（T1/T63/T150，覆盖三段不同叶区，叶并集 102，≈0.8 h）给模板 verdict，其余 196 个 T* 标 `SAMPLED-OUT`（reason=template sample）。叶族 83/6,412 全 OK → `HOMOGENEOUS-SAMPLED`，剩余 6,329 叶 `SAMPLED-OUT`。影响面：`TskXLLIPLS` 下游仅 3 模块（唯一直接消费者 `PackIneqTskXLLIPLSClose`）；**真实 4.36 acceptance 仍需全量 6,412 叶重放**（29 s/10.3 GB 每叶 ≈ 51.6 h 串行），单列 SUMMARY 的 acceptance 预算、不得写成 census 已覆盖。W1DC 已确认 **0 skip、231 模块全编**。
- **2026-11-26（wt0 HOL 复放 PARTIAL 验收并续发最小 Lean 件；QITNPEA 原车道恢复；续1595）**：
  ① **wt0 规格/复放交付**：case 13067 已恢复一棵与 urban 体积指纹及计数一致的 80 pass/79 glue Python 候选树；编排者独立核对 159 节点、80 个唯一叶路径、根盒中点分裂覆盖及 80 个负 `upper6`。这只是复放资产，Lean 仍 **0/80**，未接 Assembly、SORRIED −0、无 patch 落库。SHA 21/22（`STATUS.md` 校验和过期）；“精确 dyadic”勘误为“精确有理（非全 dyadic）”；探针 RC 原缺输出日志，均交原车道补正。
  ② **wt0 最小 Lean 覆盖件续发（用户明批「好，启动继续吧」）**：原 `agent-6` resume / `agent-i4223hjk`。选两个 children 均为 pass 叶的父 glue，真实证明所需子叶与父分裂（通常 2 pass + 1 glue），逐条公理/RC/成本留档后返回；不自动量产 80 叶，不以假设 sibling 或单 pass 冒充覆盖。
  ③ **QITNPEA 平台中断恢复**：原 `agent-7` resume / `agent-0kpjkx9r`；先固化 checkpoint，再做有限真实 Lean 子覆盖验收。已有外部搜索树（19,234 叶及优化变体）不等于内核 case 闭合，更不等于 `QITNPEA1_1_2` 8 case 完成；不扩量产。
- **2026-11-26（TskXLLIPLS 证书单位 PARITY CARD：D2/D3/D5 OVER-BAND；route a 仅 GO-for-M1；续1595）**：
  ① **六维（`~/c17_backup/lane_snapshots/tsk-certunit-parity-w1/PARITY_CARD.md`，基线 `ed3a68d5`）**：D1 义务数 **PARITY**（HOL 7,763 证书单元 / 2 subdomain 定理；我方 6,612 叶单元，0.852×）；D2 证书单位 **OVER-BAND 2,131×**（HOL 11 bit/单元 vs 我方 23,440 bit/叶）；D3 源码字节 **OVER-BAND 29.3×**（HOL 2.388 MB vs 我方 69.85 MB；手写规则 0.599 MB 反而 0.25× 更好，超量全在生成数字文本）；D4 产物字节 **STRUCTURAL-DIFF**（HOL LCF 0；我方 1.706 GB，可实现下界 894 MB，1.91×）；D5 计算成本 **OVER-BAND 12.38×**（HOL **6.313 CPU·h** / 2.928 s/单元；我方 **78.19 CPU·h** / 29.16 s/单元）；D6 信任类别 **PARITY**（我方只用标准三；HOL 发行版另装 1 条 `deserialization` 公理 + 23,242 md5 白名单）。
  ② **关键机制发现（推翻“R 是大头”假设）**：`R=4096` 只作用于 ≤60 个 `ite` 越界点求值（`CertTM.lean:7011-7015`）；真正成本是 AST 自带的 `.trans` 级数 N（实测 89×2048 + 54×128 = **188,032 项/单元** vs HOL ~7,150）。且证书里的 220 个 Int 全部**证明无关**（`evalReal` 丢弃 `.trans` 的 N/out 与 `.sqrt` 的 s₁ s₂，`Expr.lean:175-176`；`Dyadic.sqrtI`/`DInterval.recip` 对任意合法参数 sound）⇒ 证书可缩到只剩分区树（≈11 bit/单元）。HOL 2 段切点可复现（x = `496964647371/62500000000` = 7.951434357936），段内 7,763 单元树只记录计数 ⇒ `UNRESOLVED`，替代为沿用既有 6,612 叶树。
  ③ **判定与闸**：现状设计 D2/D3/D5 **OVER-BAND，按 §7.3 编排者不得自批**；route (a) **仅 GO for M1**（1 盒、~6 次编译、目标 wall ≤3.5 s / RSS ≤10.5 GiB / 必交 P0-P1-P2 归因）。M1 三条同时达标才谈量产；未达标记 `BUDGET_EXHAUSTED`（限定当前表示/引擎/预算），不判数学 NO-GO。
  ④ **`tsk-certunit-m1-w1` 已发车**（ZCode `agent_86d1a721`，≤1 Lean）：M1a 归因探针 + M1b 自证 checker 原型（新文件，禁改 CertTM/HOLD 区）；主口径 4.32（与 D5 基线同口径），附测 4.36；交付 RESULTS/patch/SHA。
- **2026-11-26（Wave 2.5 首批 4 件落库；CertTM hold 用户明批；census 解锁；续1594）**：
  ① **`dc5410c5` TaylorSecond 三件**（来自 `lean436-fixer-w1`）：`Basic:87` `norm_num [minSmoothness]` → `simp`（4.36 丢 `irreducible_def`，顺带消除报错路径注入的伪 sorryAx）；`DCKit:216` scoped `set_option linter.constructorNameAsVariable false in`；`Taylor3:131` `Set` 在 4.36 为 structure，`hset` 改 `filter_upwards` + `first | exact hiff | exact propext hiff`。4.32 RC=0（2.41/3.31/3.15 s）、4.36 RC=0（2.07/2.96/2.78 s）；编排者亲跑 4 声明公理同基线（标准三）。
  ② **`9b973d29` CertTM（HOLD-AREA，用户 2026-11-26 明批）**：`arctan_residual_sup` 的 `hcont` 内联 `positivity` 在 4.36 目标展开为 `Real.ofCauchy` 字面量；把 `hne : ∀ x, 1 + x ^ 2 ≠ 0` 提成 `have`。proof-body only；4.32 RC=0/33.92 s/6.19 GB、4.36 RC=0/33.63 s/6.32 GB；`arctan_residual_sup`/`exBoxIteHull_wf`/`exIteHull_valid` 公理同基线；`exIteHull_strict_none` 4.36 `[propext, Quot.sound]` → `[propext]` 为**既有 4.36-vs-4.32 形状差**（非本 patch 引入，已记录）。仅机械适配，不涉 TM3/Mono*/D 层路线或量产。
  ③ **census 解锁**：CertTM 传递下游 6,846/9,137；已通知 `lean436-census-w1` 把 4 个 patched 源 + 4 个 4.36 olean 同步进其 repo/pool、把 4 行标 OK 后继续多轮拓扑；通知 `lean436-fixer-w1` 在 `fixed.tsv` 记 `LANDED` 并继续轮询新 BLOCKED。两车道仍只读主仓、不落库。
  ④ 通知前 census 状态：OK 240 / BLOCKED 3 / REUSED 100 / DEFERRED_BY_BLOCKER 6,839。fixer 已交付 `RECIPES.md`（R1 minSmoothness、R2 linter recursion、R3 Set-as-structure、R4 Real-literal positivity）与空的 `SF_CANDIDATES.md`。
  ⑤ **叶族成本实测与抽样裁决（census 设计，2026-11-26）**：`Kepler.Interval.Cases.TskXLLIPLS*` 在闭包内 **6,817 个模块**，实测 **~29 s / ~10.3 GB RSS** 每个（9.4 KB 生成源、2 import、`decide` 深求值）⇒ **~55 CPU·h 串行**，全闭包 ETA 60–70 h，远超原「数小时到一天」估计。裁决：**不放宽每车道 ≤1 Lean**；同质叶族改**分层抽样**（`Atan1PLeaf` 6,412 抽 64 等距 + 最小/最大各 10；`TskXLLIPLST*` 199 抽 16；其余小族全编），抽样全绿则记 `HOMOGENEOUS-SAMPLED`（明确不等于全量 OK）并从队列移除，未跑行标 `SAMPLED-OUT`；抽样任一出错则整族回队列。全量叶重放留 acceptance 阶段：建议 **2 车道各 1 lean**（2×10.3=20.6 GB < 24 GB），`-j2` 仅作建议未批。叶族公理形状另抽 5 个做 4.32/4.36 对照（GoodList 型漂移输入）。
- **2026-11-26（Lean 4.36 Wave 1-A 落库 + 根面复验 + 编排者 lake build 事故自报；续1593）**：
  ① **`planarity-split-w1` 完成/落库 `3119ded7`**：`Planarity.lean` 应用 patch 11 三处 proof-only 适配 + 把 `azim_cone_of_combo` 拆为 6 条新 private 声明（`sin_sub_combo1/2`、`azim_combo_frame`、`azim_combo_axis_false`、`azim_combo_off_align`、`azim_combo_off_bounds`）；原声明签名/陈述 7 行逐字节不变，删除体内未使用死代码。4.36 **@5M（未调高）RC=0/0 err/43.69 s/3.32 GB**（拆分前实测 6,582,885 hb > 5M）；4.32 RC=0/34.23 s/3.29 GB；105 条公开定理公理三路逐条相同（标准三，无 sorryAx）。DIFFERS（器级）：7 个新 private 常量、mangled 下标平移，全库无 `_private.Kepler.Text.Planarity.*` 引用。
  ② **岛内根面复验（含 Wave 1 全部 landing）**：`PackingAuto2→6→7→8→Assembly→Final` 逐一 `lean -o` RC=0（Assembly 95.79 s/9.33 GB，Final 5.39 s）；`#print axioms the_kepler_conjecture_e2e` = **589 = 585 native + 标准三 + sorryAx**，与 `root-baseline.axes` **逐名相同**。主工具链仍 4.32.2。
  ③ **编排者事故自报（AML-1）**：为刷新主仓 `.lake` 误跑 `lake build Kepler.Final`；主 `.lake` 自 11-23 未与今日 20 笔 landings 同步，Lake 拖出大闭包并 **12 路 lean 扇出 / 28.5 GB / swap 6.8 GB**（被 `planarity-split-w1` 观察并中止其非验收诊断）。编排者立即 `TaskStop`，**0 残留 lean / 0 孤儿**，压力回 1；随后改走**岛协议**（上述 6 模块 + Final，单进程 `-o`）。教训：本仓任何"刷新主 cache"的 `lake build <单模块>` 都可能拖出全树扇出——验收一律岛协议，主 `.lake` 保持只读直到正式切换。
  ④ **升级 blocker 现状**：`11` 已闭；`16/18/19 / Auto8 / Assembly` 已落；剩余 = `PackingAuto14`（缺 `PackingAuto12` 等 4.36 olean）、`NliBanks21` 尾段（Auto9–21/PolyAuto*/Gamma4*/NliBanks3–21）、GoodList（已定位，文档化漂移）、4.36 全量 census + 585/Final 4.36 验收。Wave 2 census 等两条 nli replay 车道让出槽位后发。
- **2026-11-26（Lean 4.36 Wave 1-B/C 落库 + GoodList 漂移定位；续1592）**：
  ① **`assembly-pattern-w1` 完成/落库 `cd841d84`**：`Assembly.lean` 三处 `have hif` 由 `unfold …; simp only [Equiv.ofBijective_apply]; rw [coe_toFinset]` 改为 `hs` + `hset_{e,n,f}` + `hmem` + `show extendPerm … (bijOn_res …) d = _` + `rw [apply_extendPerm_of_mem hmem, if_pos hd]`；陈述/签名零改动。**先测后修**：fragment 探针 4.32 RC=0 / 4.36 RC=1（6 err，`Equiv.ofBijective_apply` 不点燃）→ 修后 4.36 RC=0；4.32 全模块 RC=0/0 err/98.97 s/9.34 GB；编排者亲跑公理 baseline vs candidate `diff` 空（`assembly` = 标准三 + 585 native）。4.36 全模块仍缺 `Kepler.NliBanks16` 等 38/43 import，证据止于 fragment（UNRESOLVED 已限定）。inventory：23 文件 / 80 处，0 个模块已有 4.36 olean。
  ② **`packing-chain-w1` 完成/落库 `ffd65d0a`**：18/19 + Auto8 三文件（+5/−5，proof-body only）。Auto8 根因 = 4.36 Mathlib 把 Set 逐点运算收进 `scoped [Pointwise]`（两侧显式标注仍报同一 `VSub` 实例错，机器反证在快照 Evidence），改 `Set.image2 (fun p q : V3 => p -ᵥ q)`。4.32 编排者亲跑 6/7/8 RC=0（22.10/20.50/4.59 s）；4.36 车道 24.52/33.05/4.16 s；公理 12 声明（含 4 私有）`diff` 空。Auto14 @4.36 BLOCKED：首个缺失 `Kepler.Text.PackingAuto12`（10/11/12 未适配），11 处同模式点未测，不写“无需改动”。
  ③ **GoodList 漂移已定位（一轮探针，按用户裁定不再深挖）**：`#print axioms goodListB` 4.32 `[propext, Quot.sound]` → 4.36 `+Classical.choice`。三分量二分：`glB1`（Nodup）两版无公理、`glB2`（`∀ l ∈ L, l ≠ []`）两版无公理、**`glB3`（`∀ d ∈ listOfDarts L, (d.2,d.1) ∈ listOfDarts L`）4.32 `[propext, Quot.sound]` → 4.36 `+Classical.choice`**。源在 core：4.32 `Init/Prelude.lean:972` 的 `class inductive Decidable` → 4.36 `Init/Prelude.lean:1146` 的 **structure**（`decide`/`reflects_decide`）+ 4.36 `Init/Core.lean:1141` 的 `decidable_of_decidable_of_iff`，经 `Init/Data/List/Basic.lean:851` 的成员实例进入。不是我们的证明形式，也不是 Mathlib 实例。**可选消除路径（探针已验证）**：把第三合取项改成布尔扫描 `.all (fun d => (listOfDarts L).contains (d.2,d.1))`，4.36 下**无公理**；但改 `goodListB` 本体 = 定义改动，须走 DEF-FIX 通道，当前不做。根面 589 不变。
  ④ **主仓 `.lake` 清理**：删除 2026-11-19 事故遗留的自指 symlink `Kepler/LP/W6Align/W6Align`（目标=其父目录，循环）；`.lake` 余 7 条正常链接（包内 4 + shadow 3）。
  ⑤ **在飞**：`planarity-split-w1` 仍跑；与另一会话的两条 nli HOL replay 车道共享 ≤3 lean 护栏。
- **2026-11-26（Lean 4.36 Wave 0 落库 + Wave 1 三车道发车；续1591）**：
  ① **SF-112 / patch 16 落库 `0caffebc`**：`PackingAuto2` 六处陈述 `mcellSet V X` → `X ∈ mcellSet V`（`QZYZMJC_concl`/`KIZHLTL3_concl`/`TSKAJXY_statement`/`GRUTOTI1_concl`/`REUHADY_concl`/`REUHADY_concl_version2`）+ 一处证明体 `setOf`（:2779）；分级 A，HOL `pack_concl.hl:185/210/224/294/306/325` 原文即应用形。闸 `GATE_MODE=STATEMENT-FIX SF_ITEM=112` → GATE-PASS；4.36 岛直编 RC=0/0 err/28.18 s/6.32 GB；`TSKAJXY_statement` 公理原/候选一致 `[propext, Classical.choice, Quot.sound]`，五 sorry 声明仍 `sorryAx`；解锁 71 个 import 下游（含 18/19）。存档 patch `docs/statement-fix-proposals-patches/112-…patch`。
  ② **pin 与口径 `8de76453`**：新增 `docs/lean-4.36-pin.md`（toolchain commit `611c117b…` + mathlib `fc4f59e5…` + 8 包 rev + cache 9,117 + 切换检查单 + 未决 5 项）；`lakefile.toml` 的 Final 闭包注释 8,869 → **9,137**（实测 `scripts/check_acceptance_targets.py`；1,249 是模块 `Kepler` 闭包，口径无误，不是 ERRATA）。
  ③ **Wave 1 三车道发车（异步，≤3 lean）**：`planarity-split-w1`（ZCode `agent_7283d025`，Planarity 拆 2–4 private lemma，5M 不调）、`packing-chain-w1`（`agent_c983bc09`，18/19 + Auto8 VSub + Auto14 同模式）、`assembly-pattern-w1`（`agent_3dc88ca4`，Assembly 三处先测后修 + 80 处 inventory）。全部复制式 / 主仓零改动 / 禁 lake build。
  ④ **用户 2026-11-26 裁定（本项已拍）**：GoodList `+Classical.choice` 漂移 = **记录 + 一轮实例定位，不当切换硬阻塞**（根面 589 不变；漂移只影响「good_list 零公理」叙述）。探针设计（排在 Wave 1 之后，不超 3 lean）：先用最小文件 `import Kepler.Assembly.GoodListDefs` + `#print axioms goodListB` 在 4.32/4.36 对照——若 `def goodListB` 本身在 4.36 已含 `Classical.choice`，则漂移源在它自己的三处 `decide` 项（与 shard 证明无关），再用三个同形小 def 逐项二分；若 `goodListB` 干净，才回到 shard 层做 `trace.Meta.synthInstance`。census（~1 天机器时间）等 Wave 1 收线后发。
  ⑤ **两 nli 改走 HOL 原版复刻首件（用户明批）**：`wt0-hol-replay-w1`（`agent-6` / `agent-psiqcu0q`）只做 `(prep-QZECFIC wt0,0)` 的真实 Taylor pass/glue 与原 80/79 cell 覆盖；`qitnpea-hol-replay-w1`（`agent-7` / `agent-r0ek0a6b`）只做 `QITNPEA1_1_2` 一个有完整原版规格的 case。两卡与 TASK 已先落各自快照；不走 route R、角点电池、11 片、456 点，不接 Assembly，pp/分裂/终止参数不自创。与既有 Wave 1 共享 ≤3 lean 护栏，编译排队，不扩量产。
- **2026-11-26（Lean 4.36 兼容补丁 15 笔逐笔验收并落库；续1590）**：
  ① **逐笔 commit**：01 `577c3754`；07 `0b0e942f`；03 `d34abf8c`；04 `535a8d60`；02 `3c9e8b8c`；08 `07f2caa0`；05 `ba222bfc`；06 `f1ab403d`；09 `64721101`；10 `c01fff8d`；12 `8a7be704`；13 `682f5826`；14 `1aed8889`；15 `ba3aa0ce`；17 `ab382e5c`。每笔均先应用候选、4.32/4.36 单文件 RC=0、相关公开/私有 `#print axioms` 通过、根面公理列表与基线逐名一致后才独立 commit；逐笔证据见 `~/c17_backup/lane_snapshots/lean436-landing-w1/LANDED.tsv` 与 logs。
  ② **最终岛验收**：`Kepler/Assembly.lean` RC=0 / 106.60 s，`Kepler/Final.lean` RC=0 / 5.85 s；编排者亲跑根面 = **589 = 585 native + 标准三 + `sorryAx`**，与开工基线逐名相同。SORRIED 48 / AXIOM 585 不变，主工具链仍 **4.32.2**，未做 139、585 全量或版本切换。
  ③ **未纳入**：`11` Planarity 在原 5M heartbeats 下仍 BLOCKED（20M 仅诊断）；`16` 含陈述印刷形 DIFFERS 但无 SF 立案，`18/19` 依赖其 4.36 适配，三笔均未落。GoodList `+Classical.choice` 漂移、`PackingAuto8` VSub、Assembly 三处同模式仍是升级 blocker；K009 实测无公理漂移。
- **2026-11-26（wt0 R1 与 QITNPEA y6 首件收线：均未减债；续1589）**：
  ① **wt0 `UNRESOLVED`**：y4 `MonotoneOn ... [2.01,2.30]` 未证，保留 `wt0_delta_bounds`、`wt0_small_matanD_bracket` 两条标准三辅助定理；卡点是三 sol 槽聚合 dSE 的相关性紧包络，不能外推原命题或 route R 为假。主仓未落辅助 patch，SORRIED −0。
  ② **QITNPEA `BUDGET_EXHAUSTED`**：14 个置换元组的截零探针均 some/lo 正、运输 elaboration errors=0，但内核检查/olean 生成在 16 GB memcap 被终止；`curvCheckClamp_decide`、C.2、ConcaveOn 与 consumer 未闭。D3=150,022 B（2.946×）按用户「超过 2× 还好，先继续」仅对当前单片记 USER-APPROVED，不是 D3 达标或量产授权。SHA 80/80，SORRIED −0。
  ③ **边界**：两条均未接 Assembly、未做 11 片/456 点/农场，后续均等用户指令，不自动 resume。下一条：续1588。
- **2026-11-26（Trans 兼容 patch 应用并推送 `999aadb5`；升级 blockers 车道发车；续1588）**：
  ① **应用与双版本验收**：候选 patch 已应用，源与 `Trans.offline.lean` 逐字节一致（+242/−5）。4.32 `lake build Kepler.Interval.Trans` RC=0/20.51 s；4.36 直编 RC=0/35.57 s、峰值 6.04 GB。五计算证书均恰 `[propext]`，五 `_real` 均标准三；`Kepler.Final` 重编并亲跑根面 **589 = 585 native + 标准三 + sorryAx**。commit/push `999aadb5`，主工具链仍 4.32.2。
  ② **新 lane 回执**：`lean436-blockers-w1` = 原 `agent-3` resume / `agent-qeyxbrsn`；任务书已同批落快照。目标 = 同一份源在 4.32/4.36 通过的候选补丁，先 `exLn_eval` 原等式离线证明，再 Conic/Geom/Graphs/Packing 破类，随后 CFW 短链、NliBanks21/实际大证书、K009/GoodList 两形状公理漂移，并形成 MIGRATION。
  ③ **边界**：本车道不直接升级/改主仓，候选 patch 验收后才落库；禁 native_decide/sorry/skipKernelTC/深度或心跳当修复、禁全139/全库，≤1 Lean。Trans 解决不等于整仓升级，剩余 API/elaboration/信任/根面逐项判。下一条：续1587。
- **2026-11-26（Lean 4.36 升级绕法收线：完整生产 Trans 双版本通过；整仓仍留 4.32.2；续1587）**：
  ① **实质突破**：`lean436-trans-workaround-w1` 用**离线中间值 + 小 `decide` + `taylorIter.eq_2` + `rfl`** 消除五个 `maxRecDepth` 硬破；只改五个 pilot 证明体（+237 行），全部声明、陈述、模块路径、API 保持不变，不是隔离/删测试。完整 `Trans.offline.lean`：4.36 **RC=0 / 22.27 s**，4.32 **RC=0 / 24.33 s**；五计算证书双版本均恰 `[propext]`，五 `_real` 均标准三，生产抽样亦标准三。零 native_decide/新公理/skipKernelTC/提高深度。
  ② **验收与边界**：SHA **157/157**、`git apply --check` PASS；主 patch 未应用、未 commit。消费者静态复核表明五组 pilot 仓外无引用，但生产仍经 Final→Assembly→CQITNPEA→Trans，故绕法有生产意义。通用 norm_num/simp+decide 因公理漂移未采用；模块隔离只作备选。
  ③ **整仓判词**：仍暂留 **4.32.2**。`exLn_eval` 深递归尚无离线原等式修复（其演示隔离后的 CFW 短链双版本通过）；Conic `lintegral_add_compl` 隐参名 A→s、Geom elaboration 3–25×、GoodListShard 公理漂移、585/139/Final 根面均未解决或未重验。建议把 patch 作为独立升级准备候选，下一轮先处理 exLn/Conic/实际证书抽样，**不把 Trans 单点成功写成整仓可升级**。下一条：续1585。
- **2026-11-26（wt0 R4/R2 落库推送 + R1 y4 代表单调核发车；续1586）**：
  ① **R4/R2 落库**：`NliWt0LogKit` + `NliWt0Corner` 以 **`65d8039a`** commit/push。两个单模块构建均成功，源文件 warning/error=0；最终 `#print axioms Kepler.NliWt0Corner.wt0_corner_pos` 仍恰 `[propext, Classical.choice, Quot.sound]`。R4+R2 共35定理，SORRIED 48 / AXIOM 585 不变，不接 Assembly。
  ② **R1 回执**：`wt0-r1-core-w1` = 原 `agent-0` resume / `agent-jh56tuws`；新卡 `routeR-R1-y4-v1` 与任务书已同批落快照。唯一目标为 `MonotoneOn (fun y4 => pc3 y4 y5 y6) (Icc 2.01 2.30)`（y5/y6 同盒），在新模块重建5–6位槽导数括号，private `nb18_step0` 只作模板。
  ③ **边界**：只做 y4 代表件，不做 y5/y6、R3/R5、Assembly、T2/农场；约450行或三轮结构性卡死即交班，缩核/换表先更新卡。开工前 lean=0/pressure=1，≤1 Lean；全定理公理与D1/D3/D4/D5实测后交付，首件 SORRIED −0。下一条：续1587。
- **2026-11-26（用户批准账本瘦身 + NliBanks18/20 公共引理复用试点；续1585）**：
  ① **账本瘦身**：pq 从 **2,738→543 行**（58.8 KB）；§1 由 69 行旧表改为当时 3 条真实在飞 + 4 条最近完成，§8 由 343 个日期条目保留最近 20。新增 `history/priority-queue-inflight-2026-11-26.md` 与 `history/changelog-archive-3.md`（323 条）；独立校验 **343=20+323，全部条目逐字同序、§1 原文保留**，并更新 `docs/README.md` 与 pq 的归档链接。
  ② **helper 试点**：删除 NliBanks18/20 两份私有 `*_nonneg_of_deriv` 副本，所有 5 个调用点改调 `Kepler.NliBanks12.nb12_nonneg_of_deriv`；零新增 import、公开陈述不变。单模块 `lake build Kepler.NliBanks18` / `Kepler.NliBanks20` 分别 PASS（97.73 s / 212.45 s），独立直编与 NliBanks27 消费编译（55.86 s）均 RC=0/error=0。
  ③ **公理验收**：修改前后对照 `Kepler.NliBanks18.nb18_bank` 与 `Kepler.NliBanks27.bank_wt2A` 均恰 `[propext, Classical.choice, Quot.sound]`；零新增 sorry/axiom/native_decide，SORRIED 48 / AXIOM 585 不变。wt0 首件在同基线上另复验通过（续1584）。
  ④ 本批未提交 commit；用户另问的 **不 retro-fit 全部旧证明到 NliKit.BoxTree** 仅作架构边界解释，不重开已闭合件。下一条：续1584。
- **2026-11-26（wt0 R4+R2 首件完成：35/35 标准三；独立复验通过；续1584）**：
  ① `wt0-route-r-first-w1` 完成 R4 log kit 5 定理与 R2 有理角点 30 定理，最终 `wt0_corner_pos : (17/100000:ℝ) < pc3 (201/100) 2 2`。源码 **505 行 / 22,653 B**，olean **4,121,888 B**，顺序编译 **20.81 s**；35/35 恰 `[propext, Classical.choice, Quot.sound]`，零 sorryAx/native_decide，首件不接 Assembly、SORRIED −0。
  ② 编排者验收：SHA **15/15**、`git apply --check` PASS、快照 symlink=0；另从最终交付源独立重编 R4/R2（R4 5.34 s、R2 15.45 s，均 RC=0/error=0/warning=0），且在 NliBanks18 helper 整理后无回归。patch 与证据留快照，**未落主仓、未 commit**。
  ③ 全 route R 仍 **UNRESOLVED**：R1/R3/R5 未施工，R3-i/ii 未选，D2/D4 下界未闭合；只具备另立 R1 工单与六维卡的工程条件，**不自动发车**。下一条：续1583。
- **2026-11-26（代码/文档组织只读审查收线：不建议大重构；文档纠偏 > 账本瘦身 > 两文件去重；续1583）**：
  ① **交付验收**：`repo-hygiene-review-w1` 交付 REPORT/CODE_REVIEW/DOCS_REVIEW/RECOMMENDATIONS/INVENTORY，SHA **5/5**；142 处 path:line 静态检查通过，真实采样覆盖 Text/NliBanks/Gamma4/TaylorSecond/W1DC/NliKit/Assembly/Interval/Graphs/LP 与生成器，零 Lean/主仓改动。编排者另 spot-check README/PLAN/pq/campaign，P0 漂移当前仍成立。
  ② **代码结论**：规模主要在证书与生成物（221 个 ignored W1DC 即 777,090 行），不全仓拆 Assembly、统一两种 DC/生成证书、import 最小化或重排编号模块。最小安全去重 = NliBanks18→20 复用 `NliBanks12.nb12_nonneg_of_deriv`（现有闭包已含）；17 项 arctan 约 96.7% 同构但需独立 pilot/PARITY；Assembly 三对私有桥只随必要改动顺带。
  ③ **文档结论**：README 仍指引已禁 `make build/check/reprove`，PLAN 横幅 51、pq M0/M3 49、hNL 48、LP 根面不可复跑与现行 48/恢复完成冲突；campaign 的 wt2A 未证/wt1 旧卡/456 每债/旧在飞亦需纠偏。§1 混历史、§8 超窗，按既定规则机械迁 history，入口数字尽量改 pq 指针。两个 tracked `.pyc` 可独立清理，pipeline 证据不动。
  ④ **处置**：报告仅建议，用户之后决定；本线不执行重构/清理。Top 3 = 文档安全与状态纠偏 → 账本瘦身 → 两文件 helper pilot。SORRIED 48 / AXIOM 585 不变。下一条：续1582。
- **2026-11-26（用户派发 Lean 4.36 升级绕法评估；续1582）**：
  ① **回执**：`lean436-trans-workaround-w1` = `agent-3` / `agent-ik9hahnb`；任务书已同批落快照。当前 4.32.2 不动，本机已有 4.36.0，无需下载；旧 `lean436-pilot-w1` 的 139 模块、Trans 五处内核 decide/maxRecDepth 与其余升级为唯一基线。
  ② **优先假设**：五个失败点位于 Trans 末尾 pilot 区，先核真实消费者与生产闭包，评估把 pilot 隔离到可选模块而保持生产 API/陈述不变；有真实消费者时再测证明型算术、浅递归/分块、离线数据+内核小检查。禁止 native_decide、skipKernelTC、删生产义务或用更深上限冒充修复。
  ③ **边界**：≤1 Lean、memlim/三槽、复制式岛，主仓/toolchain/.lake/旧快照只读；不重复旧四轮战役或已知 SIGABRT。若 Trans 解开，仅小样本核 ConicCapVolume/NliBanks/CFWGKMBZ 等剩余阻塞，仍单列 elaboration 3–25×、GoodListShard 公理漂移和 585/根面未验；不把单点成功写成整仓可升级。SORRIED 48 / AXIOM 585 不变。下一条：续1581。
- **2026-11-26（QITNPEA 首波准备线验收并续入 y6 受限 Lean 首件；续1581）**：
  ① **准备线验收**：`qitnpea-wave1-prep-w1` 交付 `wave1-slim-v2` 卡/工单/证据/11 项 ERRATA；SHA **4/4**。编排者独立复核 HOL 三源 1,992 hash 双射与 family 1,942 case、D3 四段 **25,464 B**（严格 2×=50,928）、stdout JSON 与准备线逐字节一致，并复跑 25 个债务-轴-片 SAMPLE（全负但非证明）。当前实测 **OVER-BAND**，slim 仅为条件式 WITHIN-BAND 目标。
  ② **关键修正**：456=144+96+216 是首波合计，N=40 投影 **37.24 min 首波合计**；53,753 B 两点 kit 加字面表至少 2.79143×，必须程序化生表且生成器计入 D3。y2/y5/y6 上端改 **2.4636**，避免 2.4635 截真盒；二阶闭式与 CFWGKMBZ `deltaY>0` 可复用，wide 定理不能用于 y4>2hplus；局部凹性必须消费带 hx 的 `boxInf_le_of_slice_min`，不能用过强包装。
  ③ **首件回执**：`qitnpea-wave1-y6-w1` = 原 `agent-1` resume / `agent-m4s5djo4`；任务书已同批落快照。≤1 Lean，开工前 lean=0/pressure=1；做两行回归、D3 瘦身/生表最小接口、y6 曲率/ConcaveOn/真实消费探针，全部新 Lean+生成器源 **≤50,928 B**，超标记 PAUSE_COST；不做其余片/456 点/Assembly，SORRIED −0 / AXIOM 585 不变。下一条：续1580。
- **2026-11-26（wt0 route R 准备线验收并续入 R4+R2 Lean 首件；续1580）**：
  ① **准备线验收**：`wt0-route-r-prep-w1` 交付 `routeR-v1` 六维卡/工单/证据/ERRATA；SHA **9/9**，编排者独立重跑 `recompute_hol.py`/`recompute_corner.py` 均与交付日志逐字节一致。整卡保持 **UNRESOLVED**，只允许 R4+R2 最小首件，不支持 R1/R3/R5 或量产。HOL 基线复核 = 8 cell / 520 pass / 512 glue / **1,959.218513 s**。
  ② **关键新发现**：R4 不是零存量，`NliBanks12:291` 负支双侧括号 + `Interval/Trans:1676,1737` atanh 级数/尾界可薄适配；R2 目标 `17/100000 < pc3 (201/100) 2 2` 的余量仅约 **8.278e−6**，NB18 常量件为 private 且过宽，须从公开 Gamma4Val 新证紧 K1/K2。另登记 R 编号、旧 a1 探针代值、trig 投影加法与 D3 字节口径 ERRATA。
  ③ **首件回执**：`wt0-route-r-first-w1` = 原 `agent-0` resume / `agent-eexkljz0`；任务书已同批落快照。≤1 Lean，开工前 lean=0/pressure=1；只做 R4+R2，全定理公理审计并回填 D1/D3/D4/D5，不做 R1/R3/R5/Assembly/T2/农场，SORRIED −0 / AXIOM 585 不变。下一条：续1579。
- **2026-11-26（用户派发 1 个代码/文档组织只读审查 subagent；续1579）**：
  ① **回执**：`repo-hygiene-review-w1` = `agent-2` / `agent-dqbczl3x`；任务书已同批落快照。用户明确要求只读、汇总建议后再决定下一步，本车道不执行重构/文档修改。
  ② **范围**：目录与 import 组织、手写/生成/证书代码分层采样；大面积重构必要性；重复候选按可安全抽取/需 pilot/不要抽/生成器层分桶，至少追一个消费者；文档入口层/账本层/历史层与过时项。
  ③ **边界**：零 Lean/lake/build/地图仪器，主仓与旧快照只读，不干扰 QITNPEA/wt0 两条准备线；产物仅快照 `REPORT.md` + `CODE_REVIEW.md` + `DOCS_REVIEW.md` + `RECOMMENDATIONS.md` + 轻量清单/SHA。SORRIED 48 / AXIOM 585 不变。下一条：续1578。
- **2026-11-26（A/L3 1 箱 M1 实测 = NO-GO；wt1 停在 B；QITNPEA 456 / wt0 R 编号两处 ERRATA；续1578）**：
  ① **A/L3 M1 NO-GO**：`a-l3-m2-probe-w1` 全量 25.91 s / 6.51 GB / RC=0；box-only 14.94 s；
  同日 L1 对照 71.04 s（机器慢 1.43×）；主判据 `r = 25.91/9.661 = 2.68×`；决定性单元 =
  一次 shape 表内核求值 3.07 s vs 落库 1.12 s（2.74× 原始 / 1.92× 漂移校正）；
  M1 >10 s 触发卡 §2.3 止损，**M2 未启动**；全量投影 33–43 s/箱 = 3.4–4.5×。
  ② **结构原因**：内核只归约 `List`/`Option`/`match`，`Array.get` 不归约；动态索引查表每节点
  ≤152 步 + 每 op 一次 match；唯一出路是按节点特化 run = 落库 L1 形态本身。**判词范围 =
  本求值器设计（索引式 List 表机）的值通道 M1**；不外推到原命题/其它求值策略。
  ③ **数据/信任**：50 个落库 DC 字面量 0 不符；17 条 axioms 全标准三、0 sorryAx/native_decide；
  0 error。缺口：`boxTopF=w1F3Z` 不能 rfl、M2 未做、只 3 个 matan 臂、两套 shape 表、
  每箱数据 4,967 B（S4 级）、olean 1,316,616 B（0.371×）。
  ④ **ERRATA-1（QITNPEA 口径）**：首波 456 = **144+96+216 合计**，不是每债 456；
  D5 4.9 s/点 × 456 ≈ **37 min 合计**；旧「37 min/债、13 债 8 h」（续1573/1574）作废。
  ⑤ **ERRATA-2（wt0 R 编号）**：以旧执行卡为准 **R1 核 / R2 角点 / R3 墙 / R4 log kit /
  R5 装配**；施工次序 R4→R2→R1→R3→R5；handoff 旧版 §3.2 漂移已改。
  ⑥ **处置**：wt1 停在 B（`7b0ae9bd`），不再投 L1/杠杆②/A；三线中 wt1 线转维护，Lean 槽给
  QITNPEA/wt0。两条零 Lean 准备线（续1577）继续。SORRIED 48 / AXIOM 585 不变。下一条：续1577。
- **2026-11-26（用户明批「先发车 QITNPEA 和 wt0，wt1 等那边结果」；两条零 Lean 准备车道已发；续1577）**：
  ① **用户裁决**：QITNPEA / wt0 现在发车；wt1 不新增任务，只等既有 `a-l3-m2-probe-w1` 结果，不重复派 A 探针。
  ② **QITNPEA 回执**：`qitnpea-wave1-prep-w1` = `agent-1` / `agent-m9lp0l0h`；任务书已落快照同批。零 Lean 更新首波 PARITY CARD + 下一条首件工单：D3 机械缩减、y6 曲率表单片、456=144+96+216 首波合计与 D5 口径勘误；不生成全表、不量产。
  ③ **wt0 回执**：`wt0-route-r-prep-w1` = `agent-0` / `agent-fmxghi0p`；任务书已落快照同批。零 Lean 新建 route R 六维卡 + R4 log kit/R2 有理角点首件工单；统一 R1 核/R2 角点/R3 墙/R4 log/R5 装配，T2/DC 与 38,011 叶农场禁行。
  ④ **后续闸**：两卡由编排者验收后直接续入对应 Lean 首件；首件绿 + 卡更新前不量产。两车道主仓 tracked/`.lake` 只读、零新增公理；SORRIED 48 / AXIOM 585 不变。下一条：续1576（A/L3 派单回执见 §1 与 `a0586c13`）；再下一条续1575。
- **2026-11-26（B on wt1 落库 `7b0ae9bd`：221 生成模块移出 tracked；我独立 221/221 逐字节复现；验收自检修复并 PASS；续1575）**：
  ① **落库**：221 个 `W1DC_*.lean` `git rm --cached`（65,404,398 B / 777,090 行；工作区保留、olean 不失效）；
  新增 `lean/scripts/wt1emit/{boxes221.json, gen_m9.py, dcrep.py, node_table.py, mk_l1.py, gen_all.py,
  manifest.sha256, README.md}` + `check_wt1_generated.py` + `Makefile` 的 `gen-wt1`/`check-wt1` +
  `.gitignore`。干净 checkout 必须先 `make gen-wt1`。
  ② **我独立复现（不是引用车道快照）**：从 `3dd1d16c` 的 `git archive` 树打 patch、**删空 221 个文件**、
  `gen_all.py` 重发 → **221/221 与 HEAD 逐字节相同**（`diff` 0 行；65,404,398 B / 777,090 行），
  生成 17.4 s；二跑 `up-to-date=221 written=0`。`mismatch=0`（生成器对 manifest 硬校验）。
  ③ **闸**：`make check-wt1` OK；`make gen-wt1` 幂等（mtime 保留）；`git check-ignore` 221/221，
  6 个负控（`W1DC15873`/`W1DCBridge`/`W1DCTermPilot`/`W1DCAssemblyFinal`/`W1aFJet`/`DCKit`）不误伤；
  `make acceptance-check` **PASS**（修了 pre-existing census pin：wt1 闭合后 repo/cone 各 −1，
  43422/499→**43421/498**；`nliCell3QZECFICwt1` 入 `EXEMPT_STALE_SORRIED`；`acceptance-check`
  依赖 `gen-wt1`，覆盖干净 checkout）；根面 **589 = 585 native + 标准三 + sorryAx**，
  与 L1 审计规范化逐名同（我亲跑，`/tmp/orch-b-verify/root_audit_after_b.log`）。
  ④ **B 车道抽样链**：6 箱 × 8 条 axioms 全标准三；9 case + final 标准三（4.83–15.77 s）；
  `Assembly` 岛 olean 12,764,936 B sha `a98361d8…` 与 `.lake` 现值同；0 error。
  ⑤ **三本账（B 车道实测）**：① box-module tracked 65,404,398 → **242,908 B = 0.147×**；
  ② wt1 tracked 总账 → **4,558,615 B = 2.754×**；③ 章程字面（tracked + 构建期生成）→
  **69,963,013 B = 42.27×**（几乎不变）。**D1/D2/D4/D5/D6 不变；wt1 `OVER-BAND` 判词不动。**
  B 是体积/可审计性净收益，不是 parity 修复。
  ⑥ 未做全 221 重编（字节相同、现有 oleans 有效；全量 13,445.6 s CPU / 单车道 ≈3.7 h）。
  下一条：续1574。
- **2026-11-26（L3 探针卡 + B 口径注记收线：D5 判据钉死、D3 cover 地板 2.21×、B 三本账；UNRESOLVED D5；续1574）**：
  ① **卡落库**：`~/c17_backup/lane_snapshots/parity-l3-b-prep-w1/{PARITY_CARD_wt1_l3_probe.md,
  PARITY_NOTE_wt1_b_refactor.md, EVIDENCE.md, SHA256SUMS}`（`l3-probe-v1`；零 Lean；主仓零改动）。
  ② **D5 判据（主判据 `r = t_full / 9.661 s` = HOL 2,135.001/221）**：≤1.5×（≤14.49 s）GO；
  1.5–2×（14.49–19.32）带条件；>2× NO-GO；并报 `t/49.64`、`t/60.29`、`221t/2,135`。
  **M1 值通道 6–9 s 是陷阱**（不含 part 12.66 s，会假绿）；**只有 M2 全量可做 GO**，
  EST **12–26 s = 1.3–2.7×**；E1 复用 21.5–25.5 s（2.2–2.6×，NO-GO）、E2 共享 12.2–17.3
  （1.26–1.79×，唯一进带假设）、S3p 物化 part 15.7–19.7（1.63–2.04×，兜底）。
  **part 通道 12.66 s 是唯一大头。**
  ③ **D3 关键发现**：证书层 S1（端点 154.5 B/箱）**0.44–0.48× PARITY**；S3p 2.36–2.41×；
  S3 3.62–3.67×。**整 wt1 因 cover/装配 3,654,359 B 有 ≥2.21× 地板 ⇒ L3 单独不可能让整 wt1
  D3 ≤2×**（不重构 cover）；1.5–2.5× 带 = per-box 数据 11–18 KB。
  ④ **D4**：S1 50–120 KB/箱 = 1.13–2.71× 自身下界；**终端 `dcSlack` 不通用化 ⇒ +400 KB/箱 ≥8×**
  （`PD_terminal.olean` 400,352 B）；checker 一次性 0.5–3 MB。D2：S1 端点若可行 = 1.0–1.2× 下界，
  可闭合 L1 卡 UNRESOLVED #3；S3p/S3 仍 32–53×。
  ⑤ **B 口径注记（三本账）**：① box-module tracked 65,404,398 → **248,324 B = 0.15×**；
  ② wt1 tracked 总账 69,719,108 → **4,456,468 B = 2.69×**；③ 章程字面（tracked+构建期生成）
  69,719,108 → **69,860,866 B = 42.20×（几乎不变）**。**不得只报 0.15×**；B 不改 D1/D2/D4/D5/D6，
  wt1 `OVER-BAND` 判词不动。生成物 221/221 逐字节同（B 车道在飞快照；落库后重验 olean sha 221/221）。
  ⑥ **两处我的口径勘误**：(a) 派单写「tracked source 69,058,757 → 0.2–0.3 MB」——69,058,757 含
  cover/装配 3,654,359，B 不覆盖；0.2–0.3 MB 只对应账①；(b) 我此前「每箱 314 `_mem` / 16 `by decide`」
  是 `_mem :` / `:= by decide` 的窄计数；卡按声明/全部 `decide` 计为 329/98，属计数口径差。
  ⑦ SORRIED 48 / AXIOM 585 不变。下一步：B 落库后派 A 的 M2 1 箱探针（等用户指令）。下一条：续1573。
- **2026-11-26（QITNPEA 单表+反射最小样品：链条成立；D1 0.081×、D5 0.14×；D3 逐波 2.11×/家族 0.73× 待裁决；两处卡 ERRATA + 探针 V6 误判纠正；续1573）**：
  ① **样品绿（我亲跑复核）**：`qitnpea-table-probe-w1`（快照 34 文件 + `SHA256SUMS` + `ORCH_ERRATA.md`；
  主仓零改动）；四文件 1,095 行 / **53,753 B**；`cornerLB_two`（两角点 γ4 下界）标准三；
  `checkRows_decide`（一次内核判定覆盖两行表）= `[propext]`；`rowComp_sound`（行反射，任意行）标准三。
  我亲跑 `scripts/build.sh` **RC=0 / 0 error**，axioms 逐条一致（`logs/orch_build_rerun.log`）。
  ② **两处设计级卡 ERRATA**：(a) **`ℚ` 内核不可归约**（`Rat.blt` 卡死）⇒ 表/包络必须建在
  `Kepler.Interval.Dyadic`（`⟨m:ℤ,e:ℤ⟩`）；(b) **atan 已落库**：`Kepler.Interval.arctanI`
  （`Interval/Trans.lean:1251`，sound `:1274`）是全域、纯 `Int`、内核可归约的包络；U2 的真缺口只有
  sqrt 尾数，已用燃料 `isqrt`（`T1_core.lean:47-104`）+ `Dyadic.sqrtI` 闭（soundness 借 `sqrtI_sound`，
  isqrt 只负责完备性）。
  ③ **六维实测回填**：D1 **3/37 = 0.081×**（卡 0.46×）；D3 **53,753 B**：逐波 2.11×
  （超 2× 线 5.5%）、家族 0.73×（13 债共享同一 kit）；D4 **1.77 MB**（STRUCTURAL-DIFF 不变）；
  D5 **4.9 s/角点（N=40）⇒ 456 角点 ≈ 37 min/债**（卡「5–20 s」低约 100×；vs HOL 15,490 s =
  **0.14×**，仍 PARITY；N=10 约 25 min/债）；D6 PARITY（零新公理/零 `native_decide`）。
  ④ **凹性腿**：二阶导闭式**已落库**（`Gamma4Concave.lean:130…361` 六条、`ZTGJoint0000DihSecond.lean:95-140`
  六条、`Gamma4DerivSecond.lean` 六条），无 `ConcaveOn γ4`；`Gamma4Concave` 头注自记 ∂²γ4 两项
  O(3) 相消到 O(0.03) ⇒ 值层证书目标，正是本 kit 可复用处（11 片 `ConcaveOn` 仍待证）。
  **卡 ERRATA #1 的「无二阶导资产」作废。**
  ⑤ **我纠正探针一处误判**：探针称 `Gamma4Val.olean` 陈旧不可加载、把 π/mm1/mm2 括号做成假设。
  亲测 `import Kepler.Text.Gamma4Val` **RC=0**，`g4v_pi_bounds_d8`/`g4v_mm1_bounds`/`g4v_mm2_bounds`
  均标准三 ⇒ 三条假设可由 import 直接消去（探针 V6 与 `Gamma4ValP` 改名重建作废；
  `logs/orch_g4bracket_probe.log`）。
  ⑥ **待用户裁决**：D3 口径——**逐波 2.11×（OVER-BAND，超 5.5%）vs 家族 0.73×（PARITY）**；
  机械缩减已定位（`rowComp_sound` 展开式 + `solSumI_mem`/`dSumI_mem` 的 List 形，约 3–8 KB
  ⇒ 乐观 45 KB = 1.8×）。**第一波仍缺 V4 的 11 片 `ConcaveOn`，不是「样品绿即 −3」**；
  13 条债里 11 条 γ4-基可用此机，两条 γ3 债例外。
  ⑦ SORRIED 48 / AXIOM 585 不变；样品未落主仓。下一条：续1572。
- **2026-11-26（L1 PARITY CARD 回填：OVER-BAND（D5 6.30×，用户明批 B）；两处数字 ERRATA；Final 根面重编闭环；续1571）**：
  ① **卡片落库**：`~/c17_backup/lane_snapshots/holparity-wt1-l1-backfill-w1/PARITY_CARD_wt1_value_L1.md`
  （`value-L1-v1`，基线 `fe1ec17f`；+ EVIDENCE/SHA256SUMS）。六维：D1 `PARITY` 0.357×；
  D2 `STRUCTURAL-DIFF`（每箱命名内容 8,144 B vs 可重算下界 154.5 B = 52.7×；旧 33,265 B/215×）；
  D3 机制层 `PARITY` 0.40× / 章程字面 `OVER-BAND` 42.1×（旧 88.4×）；D4 `STRUCTURAL-DIFF`
  不达自身下界（3,632,744 B/箱 vs 44–440 KB ⇒ 8.3–81.9×）；D5 `OVER-BAND` **6.30×**；
  D6 `PARITY`（1,768 + 11 审计点全标准三）。**判词 = OVER-BAND，用户明批 B 仅覆盖本次替换。**
  ② **数字复核（与续1570 对表）**：13,445.6 s（0.1 s 舍入）；6.2977×；单车道 5.1384×；
  墙 77.07 min = 2.166×；221 箱 olean 802,836,336 B（均 3,632,744；含组装 808,972,600 B，−43.27%）。
  ③ **ERRATA-1（我的）**：行数不是 `~782k/−48%`——那是「每箱均值×221」投影；落库 221 件精确
  **777,090 行 / 65,404,398 B ⇒ −50.68% 行 / −53.94% 字节**。
  ④ **ERRATA-2（我的，动作）**：续1570 ②「10 个组装模块 + Assembly + `Final` 全部重编」里的
  Final 实为 `W1DCAssemblyFinal`；`Kepler/Final.olean` 未重编（mtime 11-23）。**已闭环**：
  08:26 岛协议重编 `Kepler/Final.lean`（RC=0 / 6.17 s / 8.32 GB / olean 129,912 B）→ 回灌
  `.lake`（sha256 `12c60f2f…`）→ 重跑根面探针 = **589（585 native + 标准三 + sorryAx）**，
  与 08:11 输出**规范化后逐名相同**（旧日志省略 `Kepler.` 前缀，纯 pretty-printer 显示差异）。
  证据：`~/c17_backup/lane_snapshots/wt1-l1-close-w1/{final_compile.log,root_audit.log,rootface_min.lean}`。
  ⑤ **证据缺口（非数字错）**：C 车道 raw 重发射 `cmp` 的 `raw/` 目录未入快照（报告称 73/73）；
  分析车道独立复算 prefix §0–§2b、terminal §5、4 根事实陈述均 **221/221** 相同 ⇒ 结论不受影响。
  ⑥ **单调性**：四计费维（D5/D4/D3/D2）全改善；**唯一转差 = 峰值 RSS 均值 +2.2%**
  （5.948→6.077 GiB，整树 `part` 中间项更大），按 §7.3 记录上报，不改变 D5 判定与护栏。
  ⑦ **杠杆结论**：①（字面量操作数）不推荐——只买 D5 且把 D2/D4 打回；②（声明面瘦身）唯一四维
  同向但叠加 ① 后仍 2.1–2.9× >2× ⇒ **wt1 不再投入**；未来只在复用同一证书单位的 bank 上先做
  1 箱探针（3–5 天 + 重编；须先出卡、用户明批）。
  ⑧ 在飞：QITNPEA 单表最小样品探针。SORRIED 48 / AXIOM 585 不变。下一条：续1570。
- **2026-11-26（L1 形态落库 `fe1ec17f`：221/221 绿；D5 18.28×→6.30×；续1570）**：
  ① **三车道 L1 重发射全绿**：A 74/74（55.10–62.85 s，olean 3.415–4.819 MB，行 3,040–3,641）+
  B 74/74（58.3–67.3 s，3.54–3.77 MB）+ C 73/73（56.99–62.76 s，3.16–3.84 MB）；
  每箱 8 条 axioms 全标准三、0 error/0 sorryAx；`gen_m9.py` sha256 三车道一致 `05e5f9bd…`，
  `mk_l1.py` 原样 `ba30fc7a…`。**raw 重发射与落库文件逐字节相同**（A 74/74、C 73/73 实测）⇒ L1 是纯形态替换。
  ② **落库 `fe1ec17f`**：221 个模块替换为 L1（813,189 deletions + 14,651 insertions；删 957 条/箱
  逐节点 `ev_/p_/op_`，整树 `rfl`）；10 个组装模块 + `Assembly`（岛协议 41.02 s / 9.48 GB / 0 error /
  olean 12,764,936 B）+ `Final` 全部重编；根面 **589 = 585 native + 标准三 + sorryAx 不变**；
  `nliCell3QZECFICwt1` 仍标准三。
  ③ **实测回填（重要，订正预估值）**：总编译 **13,445.5 s CPU**（A 4,480.1 + B 4,520.3 + C 4,445.1）
  ⇒ vs HOL 2,135.001 s = **6.30×**（单车道投影 10,970 s = 5.14×；三车道并行让单箱 49.6→61 s）；
  墙 3 车道并行 ≈77 min ⇒ **2.16×** HOL 单进程。olean 均 ~3.6 MB/箱（合计 ~796 MB，−44%）；
  行数 ~782k（−48%）。**D5 仍 OVER-BAND（6.30×），用户已明批 B；D4 仍超自身可实现下界
  （3.6 MB vs 77.5–440 KB/箱，8–46×）。**
  ④ 机制勘误入册 **PR-66**：bash `$PPID` 是启动快照，循环里的 `[ "$PPID" = 1 ]` 在 reparent 后
  不触发；逐轮孤儿自检必须 `ps -o ppid= -p $$`。另：`python3 -I` 不把脚本目录加入 sys.path，
  `gen_m9.py` 需用 `runpy` + 显式插入生成器目录。
  ⑤ 下一步：PARITY CARD 回填 L1 实测（分析车道）+ **QITNPEA 单表最小样品探针**
  （1 片凹性 + 2 角点 + 可计算 dyadic atan 包络，验证 456→3 表、D1 0.46×/D3 1.9×）。
  SORRIED 48 / AXIOM 585 不变（wt1 已关闭，形态替换不改债务）。下一条：续1569。
