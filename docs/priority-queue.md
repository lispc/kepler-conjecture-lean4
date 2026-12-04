# priority-queue.md — 当前待办优先级队列（长期维护）

> **CANONICAL** — 全仓实时状态与数字的唯一出处（文件头指标 + §0–§8）；其它文档只引用不抄。
>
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

> **近期重点（2026-12-02 用户定调；同日 HOL T1 审计后 v2 修订）**：**TaylorCert 证书携带
> Hessian/Taylor model 层**——目标是把叶数做到 HOL 量级；第一实例 = **Variant A 仿射多项式 +
> 全箱 Hessian 区间**（HOL `m_taylor_interval` 同形）；Variant B（二次 + 三阶余项）= 新对象
> （`NO-COUNTERPART`）。
> **ERRATA（`taylor-cert-hol-t1-w1`）**：①「HOL 7,318 叶」是 azure 语句箱数，真实 pass 叶
> **1,601,434**（OXLZLEZ 230 prep 箱 → 7,318 语句箱 → 中位 199 叶/箱）；②「HOL 372.5 CPU·s/叶」
> 是每语句箱成本，每 pass 叶 **1.402–3.606 s**；我方 269.61–338.92 s/叶 = **75–242×
> OVER-BAND**（旧「0.72–0.91×」是单位错，差 103–266×）；③ Hessian 是**全箱**包络
> （`second_bounded`），不是点值；多项式部分是**仿射**，二阶只进 `err/2`；④ oracle 72 叶
> 不是同对象，只作上限探针，不作 parity 验收锚。
> 章程（v2）：`docs/taylor-cert-layer.md`；证据快照
> `~/c17_backup/lane_snapshots/taylor-cert-hol-t1-w1/`（`PARITY_CARD.md` §E、`SPEC_NOTE.md` §C）。
> 不做单族捷径；先把通用工具磨锐利，再批量收债。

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
- **SORRIED 367（2026-12-03 声明级，`qitnpea-rad2-terminal-close-w1`：`nliRestQITNPEA1_1_2` 真证并接线（rad2 3,757 叶 sound `pCheckTerm` + g4 513 叶合并成 4,270 叶 MTree，`Nli.lean` `:= sorry` → `:= QitnpeaTermMerge.merge_bank_QITNPEA1_1_2`，`c9b00f80c`）；前值 368 = `iyouobf-hl23-assembly-w1` `nliTskIYOUOBFsharpv2` 真证；更前 369 = `t11-mainonly-emitter-w1` `nliT11_5550839403` 真证；更前 370 = `ox-derive-72-w1` 72 条 Ox declaration 级派生，其中 28 条 alias-only 按用户 2026-12-02 裁决计入；更前 442 = `sharp-exact-pilot-w1` OMKYNLT 真证）
  = Assembly 367 + Text 0**；文件直挂口径 **364**（`Nli.lean` 339 + `NliKcblrqcSplit.lean` 25）。
  构成：35 `nliRest*` + 3 `nliTsk*` + 4 直挂（`nliKcblrqcIneqDef` / `nliLpIneqs` /
  `nliMainNonlinearTerminalV11` / `nliOx3q1h`，陈述冻结仍传导 sorry）+ **324 未闭子债**
  （107 Ox γ4 + 117 LP + 75 T11 + 25 Kc）+ 1 hLP；已真证子债 172 条
  （46 Ox 线性 + 5 Ox 包含派生 + 72 Ox 派生 + 33 T11 + 10 LP + 5 Kc）。
  **桩口径注（2026-12-03 `qitnpea-rad2-terminal-close-w1` 后）**：机读台账 **364** =
  35 rest + 3 Tsk + **2 条真实 `*Ids` 桩** + 324 子债；三条 VACUOUS 影子
  （Ox/Main/Pack）已退役。与本节「4 直挂 + 1 hLP」的关系为
  **文件桩数 364 + 3 = 验收锥 367**——4 直挂与 hLP 非 `:= sorry` 桩，
  两条真实 `*Ids` 仍在文件桩内，**两种分解不可互换**。
  `python3 scripts/nli_debt_atlas.py --check` 即该校验（含 pq SORRIED 正则对账刹车）。
  **口径注（2026-11-30 编排者核对；同日 ERRATA 修正）**：本节 SORRIED（写注时 472；
  现行值以本文件头最新条目为准）是**验收锥**
  （根面/`textCapstone` 证明项）口径。全树源码 stub ≈**20.25k** = **19,314** LP 叶骨架
  （`Kepler/Text/LP/LPLeafRoot*`，deferred-compute、未建 olean、不在 Text capstone
  闭包）+ **444** Text 锥声明（官方 `scripts/sorry_census.py` 口径；**此前本注写的
  「79」是窄 grep 行命中、漏 85%，已 ERRATA**；`text-noncone-stub-cleanup-w1`
  `bf4bdb7f` 删 73 条后 ≈**371**；`text-noncone-stub-cleanup-w2` `4cbd06fd` 删
  256 条后 ≈**115**）+ 476 NLI。「Text 0」指 capstone 证明项零 sorry
  （`#print axioms` 标准三），**不是源码 token 数**；Text 444/371/115 均不在验收锥内，
  闭合/删除不改根面。
  记账链：46（`dfa7d044` wt0 真证）→ 542（`088cc10c` 四直挂拆 496 具名子债，粒度细化
  零新增）→ 496（`6ed400a5` Ox 46 线性）→ 491（`c25ef645` T11 5）→ 472（`t11-engine-leaf-w1` T11 ENGINE-LEAF 19）→
  471（`7a948d74` G5 `nliLp_5490182221` 真证）→ 466（`9d9fc63a` T11 切片 A 5 条真证）→
  465（`86446ef9` T11 切片 B）→ 462（`b418312e` Kc 波次 A 3）→ 459（`f14347b5` Kc T0 三原子）→
  457（`686e353b` T11 纯代数 2）→ 456（`52002892` FHB rest 22）→ 453（`2b3e462a` LP×3 同 id 桥）→
  445（`4e2837be2` nli-reductions 8 派生）→ 443（`4e77a269d` `kc-geom-bridge-w1` 2 条 Kc azim 桥）→ 442（`sharp-exact-pilot-w1` T11 OMKYNLT 真证）→ 370（`ecd21a266` ox-derive-72 的 72 条 declaration 级派生）→ 368（`iyouobf-hl23-assembly-w1` IYOUOBF 真证）→ **367**（`qitnpea-rad2-terminal-close-w1` `nliRestQITNPEA1_1_2` 真证，现行）。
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

核心阅读：[`architecture.md`](architecture.md)（证明主线叙事与书版差异）、
[`nli-campaign.md`](nli-campaign.md)（nli 数学路线与负结果）、
[`nli-829-hessian.md`](nli-829-hessian.md)（829 数学/算法/Lean/成本专题）、
[`handoff-2026-11-18.md`](handoff-2026-11-18.md)（复现命令、易失池、快照索引）。
（原 `hf-proof-map.md` 已归档：[`archive/lane-archives/hf-proof-map.md`](archive/lane-archives/hf-proof-map.md)。）

---

## 0. 当前里程碑

| 里程碑 | 当前状态 | 下一步 |
|---|---|---|
| M0 / 根面与可达图 | **wt2A 后仓面 SORRIED 49 / AXIOM 585**（`1ec06b28`，2026-11-20；根面 589 HEAD 精确态复现于 `84c3b4b4` 后，§8 续1425/1428） | 所有落库后重跑仪器；数字只在本文件头和地图维护 |
| M1a / Text 清债 | **完成：Text 0** | 不重开旧 Text 战役；历史矩阵见 §2.1d |
| M1b / 接口 | hTC 0；**hNL = 4 直挂（`nliKcblrqcIneqDef` / `nliLpIneqs` / `nliMainNonlinearTerminalV11` / `nliOx3q1h`，陈述冻结仍传导 sorry）+ rest/Tsk 顶层 + 未闭子债；hLP 1**——现役总额与构成只在**本文件头**维护，本节不复制计数 | 主攻 nli 数学压缩；LP 独立处理 |
| M2 / 信任基座 | 585 定格；manifest 数据源/生成器钉定已完成 | 抽样 replay、Docker 一键复现与最终公理断言，重算窗口另批 |
| M3 / 北极限 | **目标 = 零 `sorryAx`**；剩余构成 = `nli*` + 1 hLP（计数与记账链见**本文件头**；sqrt8、wt2A、wt1、RQWUDDU、wt0、IYOUOBFsharpv2 等已闭） | 先数学归约与复用，再证剩余计算核心；不以生成行数作为进展 |

### 0.1 剩余债务边界

- **hNL**：现役计数不在本节存数——SORRIED 总额与构成一律以**本文件头**为准。
  （历史口径备查，非现役值：2026-12-01 时点曾为 443 = 36 rest + 4 tsk + 4 直挂 +
  398 未闭子债 + 1 hLP；更早「48 条」为 2026-11-27 基线 AR 快照；11-30 拆债改
  记账粒度后各代分解不可互换。）
  逐条路线和已证负结果以 [`nli-campaign.md`](nli-campaign.md) 为准；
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
**表头约定（2026-12-01，repo-hygiene-exec-w1）**：同车道收线时把发车行**原位改写**为
完成态，不另起第二行；同名两行只允许「发车行 + 收线行」时序留痕且状态不得互相矛盾
（本日已删 `t11-bfarm-pilot-w1`、`wkguesb-scope-pilot-w1` 两条收线后遗留的过期在飞行）。

完成、暂停与旧已完成车道行已按月份机械迁至
[`history/lanes-2026-11.md`](history/lanes-2026-11.md) 与
[`history/lanes-2026-12.md`](history/lanes-2026-12.md)（2026-12-03 重组；
原「最近完成」导航表一并迁入，本节只留真实在飞/未收线行）。

| 车道 | 回执 | 唯一目标与止损 |
|---|---|---|
| `lp-dat-fleet-w1`（在飞-二并发） | **在飞（2026-12-04 09:10 用户「停一个lean」→ **w3 [2,5] 停止**、s5 checkpoint **1,996/5,361**；剩 **w1 [0,3,6]（s3→s6）+ w2 [1,4,7]（s4→s7）** 2 组 2 lean；腾出的槽已被并行 829 lane（`Hess2Slot` 编译）使用，全局 lean 仍 3；08:58 用户「Resume」自 **25,209/42,889（58.8%）**、0 失败 幂等续跑；断点证据：`logs/PAUSED_20261204` / `logs/STOP_W3_20261204` + done 快照 tar **25,209 JSON/6.4 MB/SHA `a02b1a8e…`** 在 `~/c17_backup/lane_snapshots/lp-dat-fleet-w1/PAUSE-20261204/`；监控 agent 只监控、不自动重启）** | 并行 worker 分片组 **[0,3,6] / [1,4,7] / [2,5]**（**[2,5] 暂停中**），每 worker 顺序跑组内 shard（`fleet_driver.py --shard i --nshards 8 --no-raw`，跳过 `SHARD_DONE`）；每 driver 串行 1 lean，在跑 2 lean（+并行 829 1 lean，全局上限 3）；LP 每叶 ~2 GB ⇒ 总 ~4–6 GB；全库投影 **51.3 CPU·h / 1.97 GB oleans**；只产 packed checker 量产/成本账本，**不写语义桥、不接线**；任一 worker 连续 3 失败/磁盘 <100 MB/RSS 不可缓解即停该 worker 并报告；平台中断按恢复事件 resume；2026-12-04 08:58 resume 已执行，同三组 `run3_group.sh "0 3 6" / "1 4 7" / "2 5"`（**分组串必须整体引用，脚本只读 `$1`**）幂等续跑；09:10 起 w3 暂停，resume 单组 `run3_group.sh "2 5"`；剩余 ~17.5k 行（w1 5.7k + w2 8.4k + s5 3.4k），s7 为关键路径 ≈11 h |
| `fhb-hybrid-full-w1`（已暂停） | **暂停（2026-12-03 23:10 用户令；checkpoint **85/411** rc=0/err=0；快照 **726 文件/10 MB/0 symlink**、SHA 725 条全 OK；agent `agent_b920eaed…` 已收尾）** | 用户令让位 LP 三并发；driver/lean/monitor 已 kill，`logs/PAUSED_20261203` 已写；**85 叶累计 wall 8,449.4 s（2.35 h）/ CPU 8,003.1 s（2.22 h）/ max RSS 9.48 GiB；γ4 均值 193.8 s/叶、η 7.2 s/叶**；剩 **326 叶（γ4 274 + η 52）**，ETA ≈**14.9 h 墙钟**（此前 9–11 h 偏乐观）；L78 暂停时被 kill、无 olean/stats，后续从 L78 重试；resume 用 `work/run_leaves.sh work/list_all.txt`（按 leaf_stats 跳过）；不动 certtm/主仓 |
| `qitnpea-sibling-census-w1` | **完成：三盒合计 23,866 叶≈68.93 CPU·h；GO/CONDITIONAL/GO（2026-12-03 用户「两个侦查发」；agent `agent_b69bf00b…`；零 Lean；快照 108 文件/SHA 107 OK/0 symlink）** | 精确有理 B&B（与 rad2 同分裂规则，guide→逐叶 exact→float 乐观叶重搜），按 μlmfun kink 切 8/4/2 cells：**(1,1)** 3,478 = 855 rad2 + 2,623 g4、深 5–16、**9.88 CPU·h**、GO；**(1,0)** 12,547 = 739 + 11,808、深 8–24、**41.46 CPU·h**、CONDITIONAL（>10k 叶但 ≤20k/160 h）；**(2,0)** 7,841 = 3,769 + 4,072、深 9–19、**17.64 CPU·h**、GO。合计 **23,866 叶 = 5,363 rad2 + 18,503 g4、68.93 CPU·h、wall@3 23.08 h**；即使 g4 全用 wide 18.51 s 也每盒 <80 h（14.2/61.4/24.5）。**校准**：同一管线对已落库 (1,2) 逐字节复现（guide 4,204 叶 `identical`；exact 452 pass/16 bad → 4,220 = 3,757 rad2 + 463 g4，与 rad2-fleet 集合逐元素相同）；三盒覆盖体积和 = 1.0、互不交、217 叶独立抽样 0 违例、重跑逐字节一致。**关键**：g4 支必须用真 lmfun（kink y=2.52），all-linear 单 DAG 在 (2,0) 不收敛且给出伪「两支同假」；`H_mono` 下角 −68.87/−119.03/−40.93 均负 ⇒ 无单调性捷径；与 4,270 叶树**零体积重叠**。**ERRATA**：工作单 `2*hminus=2.4627328` 是弱界，仓库标准三实际 **2hmin∈[2.4635,2.46352]**（根 2.463508844180…）。**caveat**：tight B′ 仅 `|t|≤1/2` 生效，26–35% 样本 `|t|>1/2` ⇒ g4 实际 10.96–18.51 s，12.4 s 为规划值。**建议**：发 Lean 车道，复用 rad2/g4 装配，三盒 3 条声明，SORRIED 367→364。 |
| `ox-ribcyxu-9disj-scout-w1` | **完成：9 析取装配 GO；单位 ERRATA（2026-12-03 用户「两个侦查发」；agent `agent_0f24c696…`；零 Lean；快照 52 文件/SHA 全 OK/0 symlink）** | **9 析取**（HOL `ineq.hl:183-200` = Lean `PackingAuto21/Part01.lean:279-289`）：`gamma4>0 ∨ 8` 个严格 cmp（y1<y2/y1<y3/y1<y4/y1<y5/y1<y6/y2<y3/y2<y5/y2<y6）；其否定合取 = 有序锥 C，体积份额 **1/24**。**HOL 两层**：bank 本身是 96 片 interval 证书（`prep.hl:35448`、`ineqs1.txt:5794-5889`），**21,133 pass 箱、56,136.9 s≈15.6 CPU·h**；wlog/ordered-cone 是 `merge_ineq.hl:1524` `REAL_WLOG_SIMPLEX`（下游，不参与 bank 证明）。**Lean 缺口**：`ribCone`+`bank_…_of_cone` 40–60 行、`RibConeLeaf/Tree/covers_cone` 170–250 行、assembly 40–60 行 ⇒ **250–370 行机械件，无新数学，不需要 γ4 对称**。**真实 Lean 覆盖**：锥 cert 叶 **N≈4,073–5,002**（未收敛，需 Phase 0）；packed B′ 10.96 s/叶 ⇒ **12.2–15.2 CPU·h = 0.78–0.98× HOL**；**per-leaf 4.12× >3× ⇒ D5 OVER-BAND，需用户明批**；exact 149–240 h NO-GO（表示）。**ERRATA**：21,133 是 HOL pass 箱、不是 Lean 叶，58.7 CPU·h 是单位混乘；rcyd V6「19k 叶/127 h」是 3,600 s 截断快照（18,570 accepted 仅覆盖 3.666% 体积，全盒 ≥5.06e5 叶 ≈3,370 h）；`γ4/2>0.0057` 在 RIBCYXU 盒 **为假**（min 4.1169e-5，QITNPEA 常数差 139×）。**建议**：先发 Phase 0 零 Lean 锥覆盖跑到收敛拿 N_cert；同时请用户批 per-leaf 4.12×；批了且 N≤15,366 再走 packed B′ 锥 fleet。 |
| `829-aware-m2a-polysafe-w1` | **完成：三件套弱次可加、4 箱全域最优（2026-12-03 用户「1 2 做」；agent `agent-84ni7bla`；零 Lean；快照 150 文件/SHA 全 OK/0 symlink）** | 统一 R0 + Fraction 精确盒，8 配置×4 箱全 DONE：sub0 1,974→**1,782（−9.7%）**、sub3 4,626→**2,994（−35.3%）**、sub4 12,475→**7,191（−42.4%）**、sub278 2,807→**1,541（−45.1%）**；合计 **21,882→13,508（−38.3%）**，叶/HOL pass 0.390→0.241。12 个组合格全部 ≤ 各单件，零抵消；aware×M2a 增益重叠 0–9.2%，polysafe 与两者近似正交（\|重叠\|≤31 叶），所以降幅不可直接相加。aware 增益全为 f2c_tight，f1b 仅 sub278 触发 8 叶。33/33 精确体积守恒、4 格确定性、4,704 个 50-dps 点 0 违反、444 叶精确有理复核 0 失败；unsound b=0.900 检出 57/240 premise 违反。D5 旧标尺投影 7.2–11.3 CPU·h=0.76–1.18× HOL，非实测 Lean 成本。4/333 箱 NUMERICAL_ONLY；M4 是独立更强路线，不把 M4 与三件套降幅再相加，后续应直接评 M4+aware。 |
| `829-coarse-prep-w1` | **在飞（2026-12-04 用户「起个 sub agent 尝试下」；原agent-5三次执行前平台失败，fresh agent-12回执 `agent-7etd49xh`；2h平台时限后resume回执 `agent-8dkccl7b`；零Lean；快照 `~/c17_backup/lane_snapshots/829-coarse-prep-w1/`）** | 同M4b/widest/CAP做粗预处理A/B：A0当前333（224,317叶/1.52h）→ A1根盒无预处理 → A2深度4/8/12截断 → A3自底向上父盒闭合合并；比较总叶/evals/guards/wall/CPU而非只比起始盒。精确覆盖/checkpoint/确定性/50-dps/负控，CAP只报BUDGET_EXHAUSTED，不判数学；先PARITY CARD，不量产；**接手复核（2026-12-04）：A3 父盒合并 0/332 accepted（`merged_leaves=224,317` 与基线逐叶同）、A1 根盒 BUDGET_EXHAUSTED（14,996 叶/30k evals 未闭）、A2_d4 已见单盒 11,724 叶（≈17.5×）与多个 BUDGET_EXHAUSTED ⇒ 粗预处理/父盒合并方向负，叶数 224,317 不动**；A2_d6..d12 收尾中 |
| `829-f1-checker-w1` | **完成：f1 检查器 + 真实叶 + 3 负控（2026-12-04 编排者接手后派发；agent `agent_a01a4bb5…`；4.32.2；快照 49 文件/SHA 全 OK/0 symlink；编排者亲验 9/9 标准三并落库）** | `CheckF1.lean` 119 行：`f1F x := 4*(x 0)*Df x − (833/1000)*(d4f 0 x)^2`（x-space；`deltaT` 22 项/`d4T0` 10 项与引擎 `DELTA_P`/`D4I_P[0]` 支撑+系数全同）、`checkF1`（只走 `pevT1` 两表，无 AtomEnv/brackets）、`checkF1_sound`。`LeafF1_0.lean` 72 行：真实 f1 叶（**sub3** path `LLLLLFFF` 深 13；cert 端点与精确有理镜像逐位一致）。`NegCtlF1.lean` 90 行：3 负控（f2 叶盒/原始 f1 叶/正区盒全部 `none`）+ 正区点内核见证。**成本：单次 checkF1 ≈7.5–7.8 s / +1.1 GB，与叶深（8/12/14）与余量无关**（编排者复编：CheckF1 4.94 s、LeafF1_0 20.33 s、NegCtlF1 27.31 s）。**关键偏差**：sub0 的 124 叶全为 f2（首个 f1 叶在 sub3）；Taylor-1 分离求值因 `4x₁Δ−0.833Δ₄²` 相消/丢相关性，原始叶镜像 hi=+28.06（引擎 −195.4），沿 x4 对半一次即闭（hi=−277.39）⇒ 发射器需 raw→失败切一刀，f1 舰队按 ~2× 检查数 ≈**362 CPU·h** 量级（待采样定标）；未做根桥（另车道）。**定标完成（FLEET-CALIBRATION，524 张 f1 叶：sub3 2 / sub4 52 / sub278 470）**：v1 Taylor-1 分离求值 raw 闭 **2.3%**、≤2 刀 **7.3%**、adaptive 1,033 CPU·h 仅覆盖 7.3% ⇒ **v1 不可用于舰队**；合并多项式 `1000·f1=4000·x₁Δ−833·Δ₄²` 展开 **46 monomials**（整数系数 [-7332,7332]），同一 `pevT1` 镜像 raw 闭 59.2%、≤2 刀 76.9%、单 check ×4.47 ⇒ ~2,770 CPU·h 覆盖 76.9%，仍不够；根因 = 引擎 `f1_hi` 是 **Taylor-2**（value+Σw|g|+½Σww|H|）而 `pevT1` 仅一阶 ⇒ **v2 = 合并多项式 + `NLI6.taylorN_upper`**，已发 `829-f1-t2-w1`
| `829-root-bridge-scout-w1` | **完成：根桥施工图 + 4 条新机器证据（2026-12-04 编排者接手后派发；agent `agent_a83efc5c…`；零 Lean；快照 11 文件/SHA 全 OK/0 symlink）** | `ROOT-BRIDGE-MAP.md`（557 行）+ `EVIDENCE.md`（1,427 行，E1–E44）：根桥本体 **600–900 行、全标准三**；唯一分析输入 `atn2 A B = arctan(B/A)`（A>0）已有公共定理（`T11Pilot/Common.lean:34`）；L3 只需 `sol0r_eq`+`const1_eq_arctan` ~10–15 行；L1 域条件只要 P>0；表↔SphereKit 双端核（42 点精确全等：`deltaT`=deltaX，`d4T_i`=deltaX4∘σ_i）且 `f1F(y²)/f2F(y²)` 数值 ≤2.3e-15（56 点）；333 子盒=332-split 精确树（体积恰 1，E43）；`nliLp_8293089898` 接口无需 implication（按 `nliLp_5490182221` 同款接线）。**新负结果**：引擎 scan333 的叶盒 float→有理有 **332/333 向内 1-ulp**（最坏 8.6e-16），`Leaf0.leafBox` 甚至超出 subbox0 ⇒ 引擎叶集**不是精确 cover**，叶场必须按 `out/subbox_split_tree.json` 精确有理重放。**风险**：叶场经济性（224,317 × 单价 ⇒ ~1,200 CPU·h 量级，2–2.7× HOL），建议根桥先落、叶场单独 pilot 定价 |
| `829-root-bridge-w1` | **完成：根桥 L1–L8 + `lpIneq099_of_cover`（2026-12-04；agent `agent_d95779e7…`；4.32.2；快照 34 文件/SHA 全 OK/0 symlink；编排者亲验 12/12 axioms 标准三并落库）** | `RootBridge.lean`（313 行，11 定理）：`dihF i(y²)=dihY(σ_i y)`（域仅 `GoodAt`，无需 `d4²<P`）、`rhoF_sq`、`const1r_eq_const1`（池 `Common.olean` 有 `const1_eq_arctan`，R6-UNRESOLVED 关闭）、`eval_deltaT`/`eval_d4T`/`deltaX_perm`、`f1F_sq`/`f1_bridge`、`f2F_sq`/`f2_bridge`（`GoodAll`）、`sq_mem_rootBox829`（陈述盒→根盒 `[4,3969/625]^4×[90601/10000,1521/100]×[4,3969/625]`）；`Assembly/Hess829RootBridge.lean`（48 行）：`lpIneq099_of_cover`。**偏差 E-1**：封面 payload 必须带 guard `f1F x<0 ∨ (f2F x<0 ∧ GoodAll x)`（根盒含 Δ≤0 点：`Δ(4,4,4,4,12,4)=0`、`Δ(4,4,4,4,1521/100,4)=−488241/2500`）；**E-2**：`NegCtl.rootBox` 是 subbox0，根盒新建 `rootBox829`。编排者复编 RootBridge 6.49 s、Assembly 4.94 s，全标准三。未碰叶场/MTree/`nliLp` 接线 |
| `829-f1-t2-w1` | **完成：f1 Taylor-2 检查器 + 7 真实叶 + 3 负控（2026-12-04；agent `agent_cf0ac725…`；4.32.2；快照 70 文件/SHA 全 OK/0 symlink；编排者亲验 10/10 模块 RC=0、axioms 全标准三并落库）** | `F1PolyT.lean`（46 monomials，`1000·f1=4000·x₁Δ−833·Δ₄²`；`f1PolyT_eval` by `ring`）；`CheckF1T2.lean`：v=`pevPoint`、g=6 个 `pevPoint (pdiff)`、H=21 个 `pevT1D 1 (∂ᵢ∂ⱼ)`、`ub=v.hi+s1Of(g)+s2Of(H)`，`checkF1T2_sound` 经 `NLI6.taylorN_upper`；**精确镜像 524/524=100% raw 闭**（含 sub3 `LLLLLFFF`；H 用 mono 时 86.6%）；**7/7 真实叶内核闭合**（sub3×2 + sub278×5，含最紧余量 −4.95）；负控 3/3（f2 叶盒/正区平移/放宽盒，各带 `f1>0` 内核见证，c 盒内两号并存）；**单叶 22.0 s / 7.20 GB**（两阶段 mono→T1 变体 10.8 s / 6.36 GB）；**f1 舰队投影 87,483×22 s=534.6 CPU·h（100% 覆盖），两阶段 ≈335 CPU·h**；未做数值 QR pin（未约分 (n,d) 对，以镜像界+`isSome`+soundness 代替）；不动根桥/叶场 |
| `829-proof-replay-w1` | **完成：架构成立但当前粒度不提速；止于h2（2026-12-04；agent `agent-fdt69vhn` / agent-10；快照75文件/SHA全OK/0 symlink；编排者亲验）** | `Replay.lean` 957行标准三：QR交叉积Int证书+节点mem+Taylor胶，emitter不可信，内核不执行checker，终端为语义enclosure。独立重编 `FullH2`：**24.48 s/7.51 GB、4258证书/2.77MB**，user+sys≈92.4 s；相对Phase2 h2份额25–29 s仅wall平价，CPU更差且部分wall收益来自elab多核。瓶颈转为elaboration/解析（≈3ms/证），不是内核算术。12条关键 `#print axioms` 亲跑：7条标准三，4负控零公理、1 `[propext,Quot.sound]`；5篡改负控全拒。NormNum/IsRat在256-bit约4.2 s/节点，判不采用。31件patch（Replay入池候选）apply-check PASS；**整叶guard/dih/g2/v/总装未完成，124复核未触发、未接根、未全333**。不继续当前粒度全叶扩张；后续仅评数据驱动Prog反射/证书瘦身。 |
| `829-f2-twostage-census` | **完成：负结果 + ERRATA（2026-12-04；agent `agent_a01a4bb5…`；零 Lean；快照 `F2-TWOSTAGE.md` + `out/f2_twostage.json`）** | 样本 **436 张 f2 叶**（sub3 158 + sub278 178 + sub4 100）：镜像 full 闭合 436/436、`b_full≡ub` 逐位、**余量 b_full∈[−0.48,−0.09]、s2 全正**（这是 f2 舰队余量证据，保留）。**ERRATA（编排者核实）**：T1 界 `v+s1(g2)` 数值上 436/436 更小，但 **不 sound**——`NLI6/TaylorN.lean:47` 的 `taylorN_upper` 假设 `hg` 是**中心梯度** `\|partial1 f c\|≤g`、`he` 才是整盒 Hessian；丢 s2 = 丢二阶余项。故「h2 可省、f2 570 CPU·h」结论**作废**，h2 不可省；f2 仍 **1,137 CPU·h**。b_T1 余量/比值数据只作算术记录，不作舰队依据 |
| `829-aware-m4-w1` | **在飞（2026-12-04 派发；agent `agent_76ab9c03…`；零 Lean；快照 `~/c17_backup/lane_snapshots/829-aware-m4-w1/`）** | aware 约束 + M4b 组合 A/B：`ctx829.py` 的 f2 包络换 `hess829.m4b_f2_upper`，A0 先逐位复现 4 箱基线；A/B 4 箱 + 全 333 箱，报叶数增益（每 10% ≈114 CPU·h）与 Lean 含义（aware 前提通道是否值得做）；≥10% 才推 Lean |
| `829-dyadic-backend-w1` | **完成：Dyadic独立复验1.33×，未落库（2026-12-04；agent `agent-af2utbyp` / agent-11；快照110文件/SHA全OK/0 symlink；编排者亲验）** | 最小DY+生尾数快速路径，固定2^-256、Phase2 DAG/f2F/树/guard，`checkLeafF=checkLeafS`无条件字面等、ub漂移0。**编排者串行重编：Phase2 39.72 s/10.08 GB → Dyadic 29.89 s/8.59 GB（1.33×、RSS−15%）**；相对最初95.64 s累计3.20×。车道3轮交错为1.47×，以独立复验1.33×为当前口径。29条 `#print axioms` 亲跑：27标准三，negctlF_inward/exp仅 `[propext]`；独立镜像124/124、六负控（含内舍/错指数）通过。设计负结果：Nat.log2守卫4.8×负优化、DY包装0.91×；生尾数直写才有效，whnf归约步数主导而非GMP。36件patch apply-check PASS，未接根/未全333；塔内<5%未F化，t1radG/s1/s2与c1/π/atan回落基线。 |
| `829-hessian-dag-w1` | **完成：DAG+多项式专用化累计2.12×，未落库（2026-12-03；resume agent-9 `agent-9mdjxzvs`；快照112文件/SHA全OK/0 symlink；编排者亲验）** | 固定2^-256/QR/QI/f2F/树，Phase1共享原子环境DAG与Phase2均逐值等于基线。**编排者独立串行重编：基线95.64 s/17.14 GB → Phase1 62.44 s/12.53 GB（1.53×）→ Phase2 45.15 s/10.08 GB（累计2.12×、增量1.38×、RSS−41%）**，三叶RC0。Phase2完成 `qmulS` 符号快捷乘法与 `pevT1S` 按次数字燃料；静态pdiff经缓存判不必要，Horner会破坏逐值相等未做，零次幂余项未做，不冒充全覆盖。17条关键 `#print axioms` 亲跑：16条标准三，`negctlA_correct=[propext,Quot.sound]`；独立镜像124/124与三负控通过，错节点/错值/guard/系数负控齐全。30件patch apply-check PASS；复现脚本陈旧路径已修，未改数学源。仍未接`lpIneqStatement_099`、未落库、未全333；45 s/叶仍不具量产条件。 |
| `829-hessian-precision-w1` | **完成：96-bit 保闭合、证书−62%，内核提速无效；未落库（2026-12-03；agent `agent-677yc8ut` / agent-8；快照 81 文件/SHA 全 OK/0 symlink；编排者亲验）** | `roundQIk` 局部泛化 + `checkLeafAdaptive_sound`，不改公共 roundB。独立镜像复核 sub0 96/128/256 **各124/124**，自适应全在96闭合，max ub漂移1.529e-26；96 bracket数据1,674位 vs256 4,391位（−62%）。同代码96 vs256约1.071×，但参数化96 vs原基线同时段113.68/115.08=**0.988×平价**，RSS约17 GB不变；参数化256还有约8%开销。成本由 k-无关项图遍历、pevT1/t1radG/atan与s1/s2精确有理链主导，攻DAG/多项式专用化。编排者独立 Probe96 RC0/95.72 s、13条 `#print axioms` 全标准三；五负控（缩/内舍bracket、错精度、guard、系数）全拒。22文件patch apply-check PASS，未落库、未接根、未全333。 |
| `829-hessian-lean-w1` | **完成：M4b Lean soundness + 真实叶端到端，未落库（2026-12-03；agent `agent-i2sl7m6n` / agent-7；4.32.2；快照 51 文件/SHA 全 OK/0 symlink；编排者亲验）** | 21 个纯新增 Lean 文件于 `Hess829/`，`patch.diff` apply-check PASS。实际选 **M4b 全闭式**（kit 206 节点证书不存在，M4a 反而需先造 DAG）：`checkLeaf_sound`、`partial1_dihF/gExpr`、`partial2_hExpr/f2F` 等真证；真实 sub0 f2 叶 0 的 `leaf0_sound : ∀x∈leafBox.set, f2F x<0` 由内核 `decide +kernel` 闭合。**编排者独立重编 Leaf0 RC=0/84.17 s，并亲跑 15 条 `#print axioms`，全部 `[propext, Classical.choice, Quot.sound]`、零 sorryAx**；3 个 Lean 负控拒绝，独立精确镜像 124/124 f2 叶重闭。单叶内核成本约 83–84 s/15 GB，若机械乘全量 224,317 叶约 5,172 CPU·h（单叶外推，非 fleet 实测）⇒ 旧 packed 投影不能沿用，量产前必须优化 kernel/共享计算。ups 未认证即拒绝，N-form 回落未做；停在 f2F 叶负，`lpIneqStatement_099` 根接线未做、SORRIED 不变。 |
| `829-sparse-hessian-w1` | **完成：M4b 全 333 箱扫描 333/333 DONE（2026-12-03；resume `agent-5`，回执 `agent-pzb09ekn`；零 Lean；快照 75 文件/SHA 全 OK/0 symlink）** | **全量实测（NUMERICAL_ONLY）**：总叶数 **224,317**、evals 448,301、guards 30,878，f1/f2 闭叶 39%/61%，0 BUDGET_EXHAUSTED/0 ERROR；研究引擎 **5,477.8 CPU·s≈1.52 CPU·h**，3 分片 wall≈36 min，单箱 median 16.8 s/p95 29.4 s/max 38.3 s（idx246，1,581 叶），无病态箱。叶/HOL urban pass=0.080；packed 旧标尺投影 **119.6–186.9 CPU·h=0.26–0.41× HOL output / 0.20–0.31× urban**，较 hard3 投影 854,819 叶减少 **73.8%**；这是投影，不是已实现 Lean 成本。333/333 体积守恒（max rel 1.39e-14）、29 箱确定性 0 mismatch、8 个新箱 3,753 闭箱 50-dps 0 违例、缩 H 负控 126/126 检出。HOL sub↔JSON idx 映射未建，只作聚合/分布对照。阶段 1：A=ups·ups、E/Q 坍缩 + Euler 归约使同箱二阶项较 M2a 缩小 6.5–37×，4 箱同树 19,401→1,431；gaware 净变差 1.1%，widest 默认。Lean 规格 L-M4.1–L-M4.9 已交，`829-hessian-lean-w1` 已交付 soundness+真实叶但单叶内核约 84 s，量产前须降本；未与 aware 组合，不外推其它不等式。 |
| `829-disj-constraint-w1` | **完成：原型有效（2026-12-03；原 `agent-avsf5qan`，平台时限后 `agent-up7evasd` 收线；零 Lean；快照 38 文件/SHA 全 OK/0 symlink）** | 假设感知 B&B 在固定 4 箱全部 DONE、单调减叶：sub3 4,626→3,660（−20.9%，叶/HOL 1.120→0.886）、sub0 1,974→1,970、sub4 12,475→8,470（−32.1%）、sub278 2,807→1,745（−37.8%）；合计 21,882→15,845（**−27.6%**）。增益 **100% 来自 f1≥0 对 f2 的约束收紧，f2c_guard=0**；C1 定量 Δ 下界 + C2 `dih1≥atan√0.833`，函数形/常数形取 min，构造性保证 baseline 剪枝。覆盖体积=1；50-dps oracle 178 求值 0 不符、exact 复核 120 闭叶 0 失败、960 叶内点 0 违反；b=0.75/0.833/0.90 剂量响应且 unsound 0.9 被检出。4 箱 D5 投影 **8.45–13.20 CPU·h = 0.89–1.39× HOL**（原 1.22–1.91×）；全 333 未外推。Lean 规格在 DELIVERY §5；θ 精确下界须 π/4 或更高阶 atan。 |
| `829-dih-envelope-w1` | **完成：M2a 原型有效（2026-12-03；原 `agent-j8mq12rv`，平台时限后 `agent-oa8g6gbe` 收线；零 Lean；快照 48 文件/SHA 全 OK/0 symlink）** | **M2a（紧 atan 值/二阶通道注入现 Taylor）**：4 箱全部 DONE，sub0 2,098→1,897（−9.6%）、sub3 4,626→3,943（−14.8%）、sub4 12,463→10,814（−13.2%）、sub278 2,774→2,747；合计 21,961→19,401（**−11.7%**），单叶成本持平、信任面零新增。atan 宽度 ≤2.2e-11，50-dps 外包 157 点 0 违例，紧点扰动负控无误闭。**下一瓶颈 = 深度前沿二阶项占总宽 72–79%**，不是 atan 值精度；优先结构化稀疏 Hessian/按梯度贡献选轴。M1/M2b/M3 单用作判据叶数 ≥1.4–2.4×；M1 预筛仅余量富余箱 13–26% 有用，f1 IA 预筛 0 闭合。Lean 规格已交付；不外推全 333。 |
| `829-affine-jet-w1` | **完成：表示层负结果（2026-12-03；agent `agent-25b0eaj6`；零 Lean；快照 65 文件/SHA 全 OK/0 symlink）** | **min-range 一阶/二阶 affine + 共享噪声符号不纳入 829 TaylorCert**：5 箱各自 B&B 全劣于 packed Taylor-2，R2f 合计 ≥82,117 叶 vs R0 25,943（≥3.2×）；f2 主导箱 4.3–8.5×、f1 主导箱 1.9×。f1/Δ 紧 14–26%、guard 大减，但 f2 占基线叶 88%，叶盒总包络 R0 0.522 vs R2f 0.715（1.37×），余项由 `Δ4·rsqrt(4xΔ)` 主导。50-dps 抽检 84 叶 0 unsound closure，全部 NUMERICAL_ONLY；kernel 成本未测。可借鉴融合 rsqrt（affine 内省 9.3%）与 order-2 多项式精确性；不外推全 333。**索引勘误**：recon 的 HOL 最慢 sub278 = JSON idx2，非 idx278。 |
| `829-poly-split-w1` | **完成：polysafe 最优（2026-12-03；原 `agent-1zbewks8`，平台时限后 `agent-ki2e5fvt` 收线；零 Lean；快照 72 文件/SHA 全 OK/0 symlink）** | **正确形态 = f1/f2 分治**：safegrad 四箱全胜或持平（−0.2…−4.8%）；polysafe（+深度≤6 Bernstein）最优，sub278 2,807→2,585（−7.9%），8 张 f1b 叶替代约 100 TM 叶。**朴素梯度/误差贡献选轴在 f2 上灾难退化**（sub0 26.8k evals 仅闭 8% 体积），前瞻 13 evals/节点不偿。f1 = 46 单项式/总次数 4；Bernstein TM 叶 120/120 闭合但 ~58 KB vs TM ~4.6 KB，价值在粗层而非逐叶替代。局部 SOS 小箱精确 CERTIFIED（margin 19.75），整箱 EXACT_FAIL（引擎/预算+正角区，不判数学 NO-GO）；sub278 角点 max f1=+1929 ⇒ 整箱单证被数学排除。覆盖 Fraction 守恒、确定性 4×、100/100 精确复核、f1b 15/15 通过；不外推全 333。 |
| `ox-d4-envelope-scout-w1`（Ox Variant A 的 ∂⁴F sound 包络 scout） | **完成（报告已交；parked 等后台收尾）：四路线 NO-GO；TM-AD(1) 条件 GO（2026-12-03 用户「发」；零 Lean；快照 116 文件/SHA OK/0 symlink；主仓零写入）** | **Phase 0**：F DAG 390 节点；∂⁴F 符号 DAG 61,581/21 根；自然区间逐位复现 153,842（H44 167,180）；真值阶数谱 ∂⁴F≤5.04、∂⁵F≤75、∂⁶F≤994、∂⁷F≤1.6e4、∂⁸F≤3.2e5；证书只容许 5.8×（H11 均匀）/15.5×（H11 逐项）/3.05×（H44 逐项）。**四路线（256 盒）**：① 自然+细分：最坏 153,842，需 k=32（H11，1.05e6 盒）/k=1024（H44，1.1e12 盒）⇒ 不可行；② centered：B5 sound 2.2–3.8e5（真值 75，缺口 4,600×）→ 88,617/97,155；即使理想 B5=75 给 21.1，H11 过、H44 仍不过；③ affine：`#757=inv((1+u²)²)` 余项 ±176 跨 0；kit `e` 的 `1−t` guard 同源但无真跨零（自然 [1.47,2.44] vs 真值 [1.75,1.97]）；④ Taylor 1/2/3：sound B6 1.4–1.5e7（缺口 1.4e4×），且 k=4 逐阶理想界 21.1→36→88→>100 发散。**共同根因**：∂⁴F = 14 个 dihedral 项（每项 10²–10⁴）之和，真值仅 5；可靠化缺口 ≤2,300× 且随阶恶化（∂⁵ 4,600×、∂⁶ 1.4e4×）。**TM-AD(1)（四路线之外，新实测）**：一阶仿射 Taylor-model jet AD；k=4 **132/141**（比区间 jet 好 86×）、k=8 78/83、k=16 50/53；逐项界下 k=8 H11 slack +0.57、k=16 两槽均过（65,536 盒，H44 余量 +0.017）；16 盒抽样 k=4 H11 11/16、H44 2/16；校验 1,260 盒点×分量 0 违例、独立点校验 max|Δ|=8.3e-8。**132 不得当已证界**（原型未形式化）。**建议**：下一车道 `ox-d4-tm2-w1`（零 Lean，1–2 天）：TM-AD 升二阶（28 系数/分量），目标 k=4 两槽 ≤29；若不够再评 TM-3/换证书形式。**限定 n1_i30/CertA 6，非数学 NO-GO**。 |
| `qitnpea-rad2-terminal-close-w1`（QITNPEA rad2 sound 终端 + 4,270 叶合并 + 接线） | **完成+落库 `c9b00f80c`：`nliRestQITNPEA1_1_2` 真证（SORRIED 368→367）（2026-12-03 用户「发」；agent `agent_dc30b5ad…`；≤1 Lean；4.32；基线 `d9c1b6722`；快照 794 文件/SHA 全 OK/0 symlink）** | **终端**：rad2 DAG tags 0–5（无 sqrt/atan）复用已落库 `pRuleWith`/`pCheckTerm`（margin 0），非新 hybrid；桥 `QitnpeaRad2Align.f91_eq_target : f91 x = yOfX rad2X x − 2`（标准三）⇒ `0<f91 ⟹ rad2>2`，**不需要 δ>0**。**实测**：单叶 7.11 s/6.28 GB（exact 14.24 s）；16 叶 3.2 s/叶；fleet **235/235 rc=0**、2.95 h wall/3.53 h CPU（**3.39 s/叶**）、max RSS 7.75 GB；4,270 叶 MTree **69.39 s/18.18 GB**（513 g4 + 3,757 rad2 各一次、4,269 内点、`okB` 单次 kernel true、`rad2_length=3757`）；全量 **7,532 探针** std3 7,530 + `[propext,Quot.sound]` 1 + `[propext]` 1、0 sorryAx/0 error；Nli 岛编 91.18 s/13.20 GB。**编排者闸**：patch 241 diff apply-check PASS；FleetR2_000 重编 42.00 s/8.07 GB、Align 5.40 s、TermMerge 4.61 s、树 70.87 s/18.19 GB、审计重跑 9.29 s（同上计数）、wired Nli 95.79 s/13.33 GB rc=0；亲跑 `#print axioms Kepler.Assembly.nliRestQITNPEA1_1_2` = 标准三、零 sorryAx。**边界**：主仓 `.lake` 全量重建 235 模块 ≈3 h 由编排者按需跑；585 native 未触碰；其余 367 债不变。 |
| `mvt-collapse-checker-w1`（HOL 式单调端点代入/corner-collapse 检查器节点） | **完成+落库 `85d8446e0`（2026-12-03；agent `agent_0d98fe4b…`；≤1 Lean；4.32；快照 30 文件/SHA OK/0 symlink）** | **判词**：新可选节点 + `checkCollapseCert_sound` 已落（561 行；标准三、零 sorryAx；零既有定义改动）；合成 1D `f=x²`、2D `f=xy+1/2` 端到端 PASS，负控 5 条全拒。**829 实测**：sub3 根盒 `collapseHiAxis3`/`collapseLoAxis4` kernel true（`∂₃f1∈[709,2757]`、`∂₄f1∈[−1362,−375.7]`），但父/面同分辨率 slack 仍 false（单步不闭合）；**HOL 忠实多目标 collapse 在 sub3/sub0/sub5 三盒 0 触发**（f1 的 `dPB` 定号、f2 同轴跨 0），叶数零下降（4626/1974/1104 同前）；per-target 混合目标会产生**不健全假覆盖**（负控）。**边界**：全 333 箱未测；真实 829 `JetEqN` 未形式化；多轴单一包装/一般 `hfun` 归纳未做。`patch.diff` 26,895 B 纯新增，apply-check PASS；probe 行已剥。 |
| `tag11-packed-soundness-w1`（packed checker 的 tag-11 wide-atan soundness） | **完成+落库 `e59147b83`：soundness 已补，成本未降（2026-12-03；agent `agent_a34b6106…`；≤1 Lean；4.32；快照 35 文件/SHA OK/0 symlink）** | **做法**：不动既有文件，新增**并行 wide chain** `PackedRuleXWide` 370 行 + `ToyPackedWide` 224 行，目标 `NliUnifiedX`：vocab `s1TagOK ∨ op=7 ∨ op=11`（窄 case 委派 `pRuleX_sound`；8/9 仍拒）、tag-11 分支 delegated `packJet/evalStep`（`dAtanWide` 无 guard）+ `wfP_packJet_dAtanWide`、`pKidsOK_s1KidsOKX`、`pCheckNodesXW_soundWith`/`pCheckX_nliCheckW`/`pCheckXW_validA`；`pjWfB_sound` 既有。**实测**：5 条关键定理独立 probe 标准三、零 sorryAx；合成 `|x0|>1` `toyPackedValid` 标准三；真实 413 节点 γ4 叶（14 tag-11）`g4NliCheckW` 标准三、21.31 s/7.91 GB；**`pCheckX`+soundness marginal 13.36 s/叶**（比 exact 211.8 s 便宜 15.9×，但与 delegated rule-layer 同——14 个 tag-11 仍走 exact `dAtanWide`）；10/10 消费者重编 rc=0。**判词：necessary but not sufficient**；要进 2–5 s/叶必须做 **genuinely packed atan**（`atan x=16·atan(halfatn4 x)` 复用 `AtanHalf.lean`，或 `|t|>1` 的 `π/2−atan(1/x)` 符号分支 + 真实宽值括号；`pAtanJet` 的 `[-1,1]` 常量正是全 packed 为假的原因）。UNRESOLVED：4,220 叶未全测；genuinely packed atan 未做；real-leaf `ValidA` 条件于 exact `sStepX` fold（fold 资产未建）；7.49 s/叶未独立复现（pilot 同 cert 是 14.70）。 |
| `ox-wave0-align-w1`（Ox Wave 0：413 节点对齐/cover 移植，RIBCYXU 首件） | **完成+落库 `1a8b8d70b`：模板/单叶闭环；完整 bank STOP（2026-12-03；agent `agent_5210c7b2…`；≤1 Lean；4.32；快照 96 文件/0 symlink）** | **Phase 0**：`sRoot` 形 **MATCH**——RIBCYXU 的 413 节点与 QITNPEA L0000 逐节点同，仅 14 个 atan tag10→11；**656 = census MODEL 勘误**（无 landed cert；实际发射件全 413，post-CSE leaf-invariant）；14-atn2 实例全在 `QitnpeaAlignKit`；Δ 全盒 ≥128.06，无 Δ≤0 分支。**Phase 1**：`OxRibcyxuData` 413 tag11 cert + `checkNLI6M 1/10` + 反箱负控 133.74 s/11.17 GB；`Bridge` box-free 12.68 s；`Align` 4.94 s；全标准三。**Phase 2**：16 叶 exact pilot mean 176.60 s、marginal **172.85 s/叶** ⇒ 21,133 叶 ≈**1,014.7 CPU·h**，超 80 h 闸 ⇒ **STOP**；hybrid `pCheckTermH` 12–15 s/叶（投影 70–88 h）但缺 tag-11 链（今已由 `PackedRuleXWide` 补上，13.36 s/叶 ≈78 h）。**结构缺口**：9 析取（γ4 ∨ 8 coord-cmp）的 wlog/ordered-cone 未建；完整 bank 不闭，`nliTskRIBCYXUsym` 仍 sorry。**编排者闸**：3 模块从源重编 201.2/18.3/7.3 s rc=0；8 条关键定理 probe 标准三/`[propext]`、零 sorryAx；probe 行已剥。**ERRATA（2026-12-03 `ox-ribcyxu-9disj-scout-w1`）**：21,133 是 HOL pass 箱数（96 片），**不是 Lean 覆盖叶**；「21,133 叶 ≈1,014.7 CPU·h」是单位混乘，作废。真实锥覆盖 N≈4,073–5,002 cert 叶（待 Phase 0 收敛），exact 149–240 h、packed B′ 12.2–15.2 CPU·h；全盒 Lean 覆盖 ≥5×10^5 叶。单叶/16 叶 marginal 172.85 s 仍有效。 |
| `tag11-halfatn-packed-w1`（tag-11 真正 packed atan：tight 值通道 B′） | **完成+落库 `4744a38f1`：21,133 叶投影 58.7 CPU·h（80 h 闸内）；2–5 s/叶未达（2026-12-03；agent `agent_64b4b1bb…`；≤1 Lean；4.32；快照 56 文件/0 symlink）** | **ERRATA**：landed `pAtanJet` 值通道是常量 `[-1,1]`（`PackedJetX.lean:182-186`），`pVB`/`dAtanOK` 只是 guard ⇒ 路线 A（halfatn4 重写）仍须新值通道且 413→763 节点（≈12.7 s/叶）+ 新 bridge，被否。**路线 B′（采用）**：checker-level tight tag-11 值通道 `f=x−x³/3+x⁵/5−x⁷/7 ≤ atan x ≤ x−x³/3+x⁵/5` on guard `\|t\|≤1/2`（14 个真实参数 −0.23…−0.40），定向舍入 packed 求值，guard 外回落 delegated；**DAG 零改动、零新 bridge、消费者不变**。新增 4 文件 1,170 行：`PackedAtanTight` 619、`PackedRuleXTight` 337、`ToyTight` 70、`OxLeafTight` 144。**编排者闸**：4 文件主池 rc=0（6.21/4.71/4.75/22.61 s，max 7.61 GB）；`pRuleXT_sound`/`pCheckNodesXT_soundWith`/`pCheckXT_nliCheck`/`pCheckXT_validA` 标准三；`OxLeafTight.check`/`tightOnly` `[propext]`（tightOnly 证 14 个 tag-11 **全走 packed 分支**）、`valid`/`nliCheck` 标准三；零 sorryAx。**成本**：`pCheckXT` marginal **10.96 s** vs landed wide 18.51 s（**1.69×**）；16 叶 pilot 152.83 s ⇒ **9.55 s/叶**；RIBCYXU 21,133 叶 = **58.7 CPU·h**（73% of 80 h；比 13.36 s/叶基线便宜 3.1×、比 exact 17.3×）。UNRESOLVED：2–5 s/叶未达（残余是 399 个非 atan 节点的 packed 算术 ~7–8 s）；21,133 全量未跑；`\|t\|>1/2` 叶回落旧成本；9 析取 bank 未建；`γ4/2>0.0057` 未重跑（需 133.7 s exact fold）；未接线，SORRIED 不变。**ERRATA（2026-12-03 `ox-ribcyxu-9disj-scout-w1`）**：RIBCYXU「21,133 叶 = 58.7 CPU·h」是 HOL pass 数 × 我方 per-leaf 的单位混乘，作废；真实锥 fleet N≈4,073–5,002 cert 叶 ⇒ packed B′ **12.2–15.2 CPU·h（0.78–0.98× HOL）**，per-leaf 10.96/2.657=**4.12×** 属 **OVER-BAND，需用户明批**；per-leaf 10.96 s 与 16 叶 9.55 s 仍有效。另「γ4/2>0.0057」在 RIBCYXU 盒 **为假**（min 4.1169e-5）。 |
| `qitnpea-packed-terminal-w1`（QITNPEA packed 终端 + 512 g4 叶 + 513-leaf CoverTree） | **完成+落库 `1ea9e6d94`（2026-12-03；agent `agent_927df639…`；≤1 Lean；4.32；快照 134 文件/SHA OK/0 symlink）** | **判词**：hybrid 终端 `pRuleH`（packed tags 0–7 + tag 10 delegated + `semTrace` + guard transfer）sound/紧/12–14 s/叶；全 packed `pCheckXTerm` **假**（`pAtanJet` value 常量 `[-1,1]`，kernel 实测 false），delegating 34 s/叶太慢。**Fleet**：33/33 rc=0，**7,983.8 s = 2.22 h**，mean 241.9 s/模块，**15.56 s/叶**（含固定成本），max RSS 9.88 GB，0 error；513/513 cover leaves，missing/extra 0，两次生成逐字节同。**Axioms**：全量 **1,029 探针**（513 `TermBank` + 513 `Term` + 3 cover）编排者独立重跑，逐行 `[propext, Classical.choice, Quot.sound]`，非标准三 0、sorryAx 0、error 0。**编排者闸**：机制件从源重编 Kit/PackedTerm/Sound/Bank/Shape/Hybrid 4.7–5.2 s、Leaf 39 s、Cover 6.6 s、FleetT_00 203.9 s/10.44 GB，全 rc=0；`patch.diff` 42 新文件 apply-check PASS@`4520414df`（落库 41 个 Lean，audit 探针留快照；6 个文件的 `#print axioms` 已剥）。**边界**：字面 `g4_half` 假（513 箱仅覆盖 stmtBox 体积 **8.84%**）⇒ 交 `g4_cover_pos` + `assembly_bank_of_cover`（rad2 假设接口）；**不接线 `Nli.lean`，SORRIED 不变**。 |
| `taylor-cert-layer-w1`（TaylorCert：证书携带 Hessian/Taylor model 层） | **已发（2026-12-02 用户「同意。发。」；21 条子车道全部收线——format-bench / checker `56311c8e9` / generator / HOL T1 / pilot `7b4828c6e` / hmem-trace `9f1e6709f` / tighten / jet-trace `69b682f19` / s1-checker `421a63dca` / t11-generic `f1fd44734` / oxfamily-ext `82ba02959` / mono-search / packed-checker / cse-hints / unit-audit / ox-atan2-encoding / nli-unified `b1ae49303` / packed-sound `0917184ba` / ox736 `084d102f0` / c549-pilot `fc70c23a6` / t11-branch-portfolio）** | Phase 0（零 Lean，1–2 周）：证书格式（**Variant A 仿射+全箱 Hessian / Variant B 二次+三阶余项，分列**）+ Python 生成器原型 + **分开扫 `ε_H`（Hessian 箱包络）/`ε_3`（三阶余项）→ 叶数曲线**；Phase 1（Lean，3–6 周）：`tmCheck` 局部检查器 + `soundness`（标准三/零 sorryAx）+ **Variant A 实例** + `leafCheckWith` 的 `w` 接入；Ox pilot 族 **3× HOL 叶数**（整 prep 箱 6,963 叶；≤100 叶为 stretch）、总 CPU·h ≤当前 1/10、数据 ≤600 B/叶、每叶 checker ≤4.3 s、负控拒绝；**不做单族捷径、不调分裂规则、不做 order-3 朴素 Taylor、不做 Lean 内全 affine**；章程 `docs/taylor-cert-layer.md`（v2）；≤1 Lean；kill = Phase 0 2 周无格式/基准、Phase 1 3 轮结构卡死 |
| `t11-batchb-quickwin-w1`（T11 Batch B：cayleytr + 2x） | **排队（等 Lean 槽；census 建议优先）** | 2 条快赢：`cayleytr`（~300 行 cayley 代数）+ `4680581274_2x`（~80 行接线，0 新叶——**复用 `3665919985` 的 S3 证书，需与 3665 成对做**；原第 3 条 `5550839403` 已真证落库 `2fb9a8426`）；Batch B ≈20–50 CPU·h；标准三、零 sorry、不改陈述；kill = 1 周/450 行/3 轮 |
| `t11-boxb-batch-w1`（T11 Batch A：Box B 10 条纯 taum） | **排队（Batch B 后；需 T11Pilot 生成器扩展）** | 10 条 Box B 纯 taum 第一析取全域正（margin +0.00078…+0.164）；census P1 明细：`2468307358`（~400 叶）、`1008824382`/`8875146520`/`1948775510`/`2565248885`/`2320951108`/`7997589055`/`7903347843`（~1,100 叶各）、`5546286427`（~2,000 叶）、`3665919985`（~1,500 叶）；每件 300–500 行 + gen，**合计 ≈132 CPU·h / ~10,600 叶**（`t11-bfarm-pilot` 校准）；`2468307358` 前车道超时被停，估计打折；标准三、不改陈述；kill = 2 周/450 行/3 轮 |
| `t11-boxb-emitter-w1`（零 Lean：T11Pilot 生成器 mud/flat 扩展） | **可发（零 Lean；当前 subagent 槽有 1 空）** | 按 census：扩展 T11Pilot 生成器支持 Box B 10 条 taum 的 mud/flat 形状；只做生成器/数据，不跑 Lean；产出 10 条发射好的 Lean 源 + 自检；为 Batch A 预铺；kill = 1 周 |
| `nli6-common-ctx-w1`（共享 mkCtx 合并 pilot，按审计收窄） | **低优先级，仅记录（用户 2026-12-02：有用但低优先级，先记录不派发；等槽/批取消）** | 按 `kit-redundancy-audit-w1` 收窄：只合并 **2 份同证 `mkCtx`**（`T11Pilot/Common:216` ↔ `IxpotpaCollapseKit:128`，4 文件 ≈1.7 KB），`FhbSeamKit6:169` 真变体不动；**`sol0V` 不合并**（同名不同值，勘误）；标准三、不改陈述/FQN；小步 Lean |
| `nli6-leafkit-w1`（C549 族生成器级去重，审计主工单） | **低优先级，仅记录（用户 2026-12-02：有用但低优先级，先记录不派发；等槽/批取消）** | 新增 `NLI6/LeafKit6.lean`（import AccKit，闭包零新增）+ 瘦叶模板，改 `gen_c549_fleet.py` 整族重发射 1,983 叶：18 个不变量 5,868→1,152 B/叶，净省 **9.35 MB（全树 2.45%）**；FQN/陈述零改动（def-alias 接共享体）；先 1 叶 A/B（首/中/末 + 80/506/1677 抽样）再全量；重编下界 **5.96 CPU·h**，连带重验 C549G5 18 + `Nli/Assembly/Nli` + 根面；kill = A/B 不一致 / 单叶 >450 行 / 3 轮 |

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

- **2026-12-04（`829-root-bridge-w1` 收线并落库：根桥 361 行，12/12 标准三）**：① **交付**：`Hess829/RootBridge.lean`（313 行，11 定理）+ `Assembly/Hess829RootBridge.lean`（48 行，`lpIneq099_of_cover`）；编排者复编 RootBridge 6.49 s / Assembly 4.94 s，12/12 axioms 标准三、零 sorry。② **关键偏差 E-1**：封面 payload 不是无 guard 的 `f1<0 ∨ f2<0`，而是 **`f1F x<0 ∨ (f2F x<0 ∧ GoodAll x)`**——根盒确实含 Δ≤0 点（`Δ(4,4,4,4,12,4)=0`、`Δ(4,4,4,4,1521/100,4)=−488241/2500`），f2 支转换只在 `GoodAll` 下成立；发射器叶合约按此形态。**E-2**：`NegCtl.rootBox` 是 subbox0 非根盒，根盒新建 `rootBox829`（`[4,3969/625]^4×[90601/10000,1521/100]×[4,3969/625]`）。③ 接线：拿到 `∀ x∈rootBox829.set, Cover829 x` 后可 `exact lpIneq099_of_cover hcover`（同 `Nli.lean:5383` 款）；未碰 `Nli.lean`/叶场/MTree。

- **2026-12-04（f2 两阶段普查 ERRATA：h2 不可省）**：① **数据**（436 张 f2 叶，sub3/4/278）：镜像 full 闭合 436/436、`b_full≡ub` 逐位、余量 **b_full∈[−0.48,−0.09]**、s2 全正——f2 舰队余量证据保留。② **ERRATA**：车道曾报「T1-only 闭 436/436、h2 可省、f2 570 CPU·h」，**不成立**——`taylorN_upper`（`NLI6/TaylorN.lean:47`）的 `hg` 是**中心梯度**、`he` 是整盒 Hessian；`v+s1(g_center)` 缺二阶余项，不 sound；`s2≥0` 只说明 b_T1 更小并非可证。h2 不可省，f2 仍 **1,137 CPU·h**。③ 优化现状：f1 两阶段（mono-H→T1-H）535→335 **有效**；f2 无此捷径；aware+M4 在测（唯一减叶杠杆）；Dyadic 已否（<5%）。④ 829 诚实地板 ≈**1,470 CPU·h**（f2 1,137 + f1 335）。

- **2026-12-04（`829-coarse-prep-w1` 平台2h恢复）**：fresh agent-12超时按恢复事件处理，resume回执 `agent-8dkccl7b` 已送达。已核对工作区存在A0复现、A1根盒run、A2 d4/6/8/10/12各3 shard JSONL、merge_summary/test与family/tree_nodes等checkpoint，非空转、不判失败；先核最后工具结果与DONE/EXHAUSTED/ERROR，再补缺，不重跑已有数据。随后完成A3、汇总/验证/SHA并回答333能否减少。


- **2026-12-04（用户「先别发射，继续优化」→ 两条测量在飞）**：① **冻结**：829 发射器/车队不启动；根桥车道继续（数学件）。② **f2 两阶段普查**（agent `agent_a01a4bb5…`，零 Lean）：h2 占 45,315 qi op 的 21,086（≈47%），测跳过 Hessian 的 T1 界 `v.hi+s1(g2)` 在 ≥300 张 f2 叶上的闭率；T1 stage ≈15 s，报告两阶段 CPU·h 模型。③ **aware+M4 A/B**（agent `agent_76ab9c03…`，零 Lean）：`ctx829.py` 集成 `m4b_f2_upper`（A0 先逐位复现 4 箱基线），4 箱 + 全 333 箱测 aware 减叶；≥10% 才考虑 Lean 前提通道。④ **已否**：Dyadic 补全（塔内 <5%、c1/π/atan 每叶十余处，收益可忽略）；**已在手**：f1 两阶段 10.8 s（535→335 CPU·h）。⑤ 待用户裁：3 路并发需 RSS ≤7.9 GB 或 24 GB 规则例外（墙钟 ×1.5，CPU 不变）。

- **2026-12-04（`829-f1-t2-w1` 收线并落库：Taylor-2 f1 检查器，raw 100%）**：① **交付**：`F1PolyT` / `CheckF1T2` / `LeafT2_0..6` / `NegCtlT2`（10 文件/896 行纯新增；编排者按依赖序复编 10/10 RC=0，7 叶 20.8–24.7 s/7.2 GB，负控 3/3，axioms 全标准三子集，`decide` 检查为 `[propext, Quot.sound]`）。② **闭合**：精确镜像 **524/524 raw**（sub3/4/278 全 f1 叶，含 v1 失败叶）；7/7 真实叶内核闭合（最紧余量 −4.95）。③ **成本**：单叶 **22.0 s / 7.20 GB**（两阶段 mono→T1 10.8 s / 6.36 GB）；f1 舰队 **534.6 CPU·h @100% raw**，两阶段 ≈335 CPU·h。④ **829 总量重估**：f2 ≈1,137 + f1 ≈535（或 335）= **1,472–1,672 CPU·h ≈ urban 2.5–2.8× / output 3.2–3.7×**；2–3 并发 ⇒ ~3–4 周墙钟。⑤ 待做：根桥（在飞）、发射器（精确有理 split 树 + f1/f2 分支）、cover 树/MTree、`nliLp` 接线。

- **2026-12-04（根桥 scout 收线：施工图 + 精确 cover 负结果；发根桥 Lean 车道）**：① **scout 结果**（agent `agent_a83efc5c…`，零 Lean，快照 11 文件/0 symlink）：根桥 **600–900 行全标准三**；唯一分析输入 `atn2 A B = arctan(B/A)`（A>0）已有公共定理（`T11Pilot/Common.lean:34`）；L3 只需 `sol0r_eq`+`const1_eq_arctan` 胶水；表↔SphereKit 42 点精确全等（`deltaT`=deltaX、`d4T_i`=deltaX4∘σ_i）；`f1F(y²)/f2F(y²)` 数值 ≤2.3e-15（56 点）；333 子盒=精确 332-split 树（体积恰 1）；`nliLp_8293089898` 接线无需 implication。② **新负结果**：引擎 scan333 叶盒 float→有理 **332/333 向内 1-ulp**（最坏 8.6e-16），`Leaf0.leafBox` 超出 subbox0 ⇒ 引擎叶集**不是精确 cover**，发射器必须按 `out/subbox_split_tree.json` 精确有理重放（或补边界薄片）。③ **发 `829-root-bridge-w1`**（agent `agent_d95779e7…`，回执已送达）：L1–L8 + `lpIneq099_of_cover`；资源闸 LP 2 + T2 1，编译前查全局 lean <3。④ 叶场定价仍待 T2 结果。

- **2026-12-04（f1 定标否证 v1 → 发 Taylor-2 车道 `829-f1-t2-w1`）**：① **定标**（524 张引擎 f1 叶：sub3 2/sub4 52/sub278 470）：v1 Taylor-1 分离 raw 仅 2.3%、≤2 刀 7.3%（1,033 CPU·h 只覆盖 7.3%）⇒ 不可用；合并多项式 T1 raw 59.2%、≤2 刀 76.9%、单 check ×4.47 ⇒ ~2,770 CPU·h 覆盖 76.9%，仍不够。② **根因**：引擎 `f1_hi` 用 Taylor-2（`sum2q`+`errq`），Lean `pevT1` 仅一阶 ⇒ 必须上二阶。③ **发 `829-f1-t2-w1`**（agent `agent_cf0ac725…`，回执已送达）：46-monomial 表 + `pevT1D` 的 value/6 梯度/21 Hessian + 复用 `NLI6.taylorN_upper`/`s1Of`/`s2Of`，目标 raw 闭率 ≥95%、单叶成本待测（>60 s 或 <50% 如实报）；≥6 真实叶含 sub3 raw 叶。④ 资源：LP 2 lean + 本车道 ≤1 = 3 槽满。

- **2026-12-04（829 续：发根桥 scout + f1 舰队定标）**：① **`829-root-bridge-scout-w1`**（agent `agent_a83efc5c…`，零 Lean，回执已送达）：只读钉死陈述↔Hess829 的 8 组引理（dih/rho/const1/poly/f1 重写/f2F/域映射/cover 接口），产出 `ROOT-BRIDGE-MAP.md`。② **f1 车道追加定标**（同 agent `agent_a01a4bb5…` 恢复）：sub3 全 f1 叶的 raw/1 刀/2 刀分布 + 87k 叶 CPU·h 投影 + `f1Poly` 合并多项式镜像（是否消切分），产出 `FLEET-CALIBRATION.md`。③ 资源：LP 2 lean；两任务均零 Lean（f1 定标若需探针先报告）。④ 现状：829 落库链 `6d0d0f0ee`（生产链）+ `df75e830e`（f1 检查器）；根桥、发射器、车队仍未做，SORRIED 367 不变。

- **2026-12-04（`829-f1-checker-w1` 收线并落库：f1 分支检查器 + 真实叶）**：① **交付**：`CheckF1.lean` / `LeafF1_0.lean` / `NegCtlF1.lean`（281 行纯新增；编排者亲验 9/9 条 axioms 标准三、3 模块 RC=0、快照 49 文件/0 symlink）。② **成本**：单次 f1 check ≈7.5–7.8 s / +1.1 GB，与叶深/余量无关；f1 叶 ≈8.7 万 ⇒ v1+切分 ≈**362 CPU·h** 量级（对比 f2 ≈1,137 CPU·h）。③ **两偏差（已立证）**：sub0 的 124 叶全 f2（首个 f1 叶在 sub3 `LLLLLFFF` 深 13）；原始 f1 叶在 Taylor-1 分离求值下因 `4x₁Δ` 与 `0.833Δ₄²` 相消丢相关性而不闭（hi=+28.06 vs 引擎 −195.4），沿 x4 对半一次即闭（−277.39）⇒ 发射器按「raw→失败切一刀」设计，或做合并多项式/affine 乘积的 v2 检查器（可选）。④ 只接 x-space `f1F`；y-space 根桥未做、SORRIED 不变。

- **2026-12-04（829 接手续：coarse-prep 负结果 + 发 `829-f1-checker-w1`）**：① **coarse-prep 否证**：332 个 Iarg 内部父盒 M4b 闭合 **0/332 accepted**（`merged_leaves=224,317`），父盒合并无叶数收益；A1 根盒 BUDGET_EXHAUSTED（14,996 叶/30k evals 未闭）；A2_d4 已见单盒 11,724 叶（≈17.5× 该盒基线）与多个 BUDGET_EXHAUSTED ⇒ 粗预处理方向负，A2_d6..d12 收尾不改结论；**224,317 叶是当前前沿**。② **发 `829-f1-checker-w1`**（agent `agent_a01a4bb5…`，回执已送达）：新模块 `CheckF1.lean` + 真实 f1 叶 + ≥2 负控；f1 只需 `pevT1` 纯多项式区间（无需 AtomEnv/brackets），预计 ≤1–2 s/叶；不做根桥。③ 资源：LP 2 lean + 本车道 ≤1 lean = 3 槽满，pressure 1。

- **2026-12-04（接手 829：生产链落库 + f1 检查器缺口发现）**：① **独立复编（编排者亲跑）**：`Leaf0F` RC=0 **30.12 s / 8.59 GB**、3 条 axioms 全标准三；`CheckF` RC=0 4.79 s / 2 条标准三；`NegCtlF` RC=0 22.42 s / 6 条（4 标准三 + `negctlF_inward/exp` 仅 `[propext]`）；统一入口 RC=0 4.54 s——与车道快照口径逐项一致。② **落库**：`Hess829/` **34 模块 + 入口**（9,120 行纯新增）+ 专题 [`nli-829-hessian.md`](nli-829-hessian.md) + README/campaign 导航；`git diff --check`、`nli_debt_atlas.py --check` PASS；未接根、SORRIED 仍 367。③ **接手审计新发现**：`Hess829/` 全树**无 f1 检查器**（grep `f1` 0 命中），而引擎 224,317 叶中 **39%（≈8.7 万）靠 f1<0 闭** ⇒ 量产前必须新建 f1 检查器（纯多项式，Δ/Δ4 已在 `Poly`/`HEval` 层）；f2 叶 61%×29.89 s≈**1,137 CPU·h**，全量≈**1,160–1,190 CPU·h ≈ HOL 2.0–2.6×（3× 带内）**，真正约束是 8.59 GB/叶 ⇒ 2–3 并发、~2 周墙钟。④ 接手 `829-coarse-prep-w1` 监控（A3 父盒合并若成立可直接砍叶数）。

- **2026-12-04（829 专题文档与生产代码收拢；34/34主仓岛编+29公理探针全绿）**：① 新增 [`nli-829-hessian.md`](nli-829-hessian.md)，集中数学/HOL/M4/全333/Lean/成本/负结果/代码地图/剩余根桥与量产缺口；导航接入docs README、nli-campaign与pq。② 生产收拢为 `Hess829/` **34模块 + 统一入口**：剔除无消费者Leaf0H/NegCtlH，保留DAG等价证明所需Hoist；Replay与生成数据留快照不入生产。③ 主仓按依赖序 **34/34 RC=0**，统一入口另编RC0；编排者亲跑29条 `#print axioms`，27条标准三、negctlF_inward/exp仅 `[propext]`，零sorryAx。④ `git diff --check`、atlas、专题相对链接与禁造边静态检查PASS；未接829根、SORRIED不变，未提交。

- **2026-12-04（用户「起个 sub agent 尝试下」→ 发 `829-coarse-prep-w1`）**：实验 = 同M4b/widest/CAP比较A0当前333（224,317叶/1.52h）、A1根盒、A2深度4/8/12截断、A3父盒闭合才自底向上合并；判定总叶/evals/guards/wall/CPU而非起始盒数，精确覆盖/checkpoint/50-dps/负控，CAP只报BUDGET_EXHAUSTED。原agent-5连续三次执行前平台失败、零实验输出，不判失败；改fresh agent-12，成功回执 `agent-7etd49xh`，不重复旧状态、不量产。


- **2026-12-04（`829-proof-replay-w1` 收线：架构成立但当前粒度不提速，止于h2）**：① **资产**：`Replay.lean` 957行标准三，QR交叉积Int证书+节点mem+Taylor胶；emitter不可信，终端为语义enclosure，内核不执行checker。31件patch（Phase2 30 + Replay）apply-check PASS。② **独立复验**：`FullH2` RC0，**24.48 s/7.51 GB、4258证书/2.77MB**，user+sys≈92.4 s；对Phase2 h2份额25–29 s仅wall平价，CPU更差且部分wall收益来自elab多核。瓶颈转为elaboration/解析（≈3ms/证），不是内核算术。③ **信任**：12条 `#print axioms` 亲跑，7条标准三，4负控零公理、1 `[propext,Quot.sound]`；错端点/缩区间/丢guard/错节点/错系数全拒；快照75文件/SHA全OK/0 symlink。④ **负结果**：NormNum/IsRat在256-bit约4.2 s/节点，不采用；&&巨项打包也更慢。⑤ **边界**：整叶guard/dih/g2/v/总装未完成，124复核未触发、未接根、未全333；不继续当前粒度全叶扩张，后续只评数据驱动Prog反射/证书瘦身。当前最佳仍是Dyadic 29.89 s。


- **2026-12-04（`829-dyadic-backend-w1` 收线：独立复验1.33×，累计3.20×，未落库）**：① **独立串行**：Phase2 39.72 s/10.08 GB → Dyadic 29.89 s/8.59 GB（**1.33×、RSS−15%**），相对最初95.64 s累计3.20×；车道3轮交错为1.47×，当前以独立复验为准。② **等价/信任**：固定2^-256，`checkLeafF=checkLeafS`无条件字面等、ub=0漂移；29条 `#print axioms` 亲跑，27标准三、内舍/错指数负控仅 `[propext]`；独立镜像124/124、六负控通过。③ **机理**：Nat.log2守卫4.8×负优化、DY包装0.91×，生尾数直写才有效；whnf归约步数主导，GMP本身不是主要成本。④ **交付/边界**：36件patch apply-check PASS；SHA清单自引用已由原agent排除，现110/110 OK/0 symlink。未接根/未全333；塔内<5%、t1radG/s1/s2与c1/π/atan仍基线回落。不构成数量级，proof-replay继续在飞。


- **2026-12-04（用户「停一个lean」→ LP 三并发降为二并发）**：09:10 停 w3（group `"2 5"`，s5 checkpoint **1,996/5,361**，wrapper/driver/lean 全 kill）；保留 w1 `"0 3 6"`（s3→s6）+ w2 `"1 4 7"`（s4→s7）2 组 2 lean；腾出的槽位当即被并行 829 lane 的 `Hess2Slot` 编译占用（全局 lean 仍 3、pressure 1）；写 `logs/STOP_W3_20261204`（s5 幂等续跑，单组 `run3_group.sh "2 5"`）；剩余 ~17.5k 行（w1 5.7k + w2 8.4k + s5 3.4k 暂停），关键路径 s4→s7 ≈11 h；监控照旧只监控。

- **2026-12-04（用户「Resume」→ LP 三并发恢复）**：① 08:58 重启三组，`run3_group.sh "0 3 6" / "1 4 7" / "2 5"`（**分组串必须整体引用**；脚本 `G="$1"`，空格拆分传参只会跑首 shard——08:57 首次尝试即因此三组立刻退出，属操作 ERRATA）；复核 3 bash + 3 driver + **恰 3 lean**，pressure 1，`/tmp` 26 GB。② 从 **25,209/42,889（58.8%）、0 失败** 幂等续跑：s3 4,990、s4 2,252、s5 1,884 起步，s0/s1/s2 跳过 `SHARD_DONE`；残余 ~17.7k 行 ≈26 CPU·h / 8–10 h @3（尾部 s7 等 s4 为 2 路）。③ 新监控 agent 只监控、**不自动重启**（前例 `agent_d818de0a…` 因误判外部事故尝试重启已 TaskStop）；完成协议不变（8×`SHARD_DONE` → 汇总/axioms 形状/快照刷新/0 symlink）。④ 只产 checker/成本账本，不写语义桥、不接线。

- **2026-12-04（用户「停一阵子。我干点别的」→ LP 三并发暂停）**：① **暂停**：3 个 `run3_group.sh` + 3 个 `fleet_driver.py` + 残留 2 个 lean 全部 kill，`pgrep lean` 清零；checkpoint **25,209/42,889（58.8%）、0 失败**（s0/s1/s2 各 5,361 全 `SHARD_DONE`；s3 4,990、s4 2,252、s5 1,884；s6/s7 0）；累计约 **25 CPU·h**（日志每 10 行抽样 user=×10；投影 51.3 CPU·h）；`logs/PAUSED_20261204` 已写。② **快照**：全部 done JSON 打包 **25,209 个 / 6.4 MB / SHA `a02b1a8e…`** + gen/logs/manifest/run3_group.sh → `~/c17_backup/lane_snapshots/lp-dat-fleet-w1/PAUSE-20261204/`，0 symlink，tar 内 JSON 数与 done 计数一致。③ **事故**：监控 agent `agent_d818de0a…` 把编排者 kill 误判为「外部事故」并试图自行重启三组（实际未起进程，pgrep 空），已 `TaskStop`；此后该 lane **只等用户指令再 resume**。④ resume = 同分组 `work/run3_group.sh` 幂等续跑（done/ 跳过，残余 ~17.7k 行 ≈26 CPU·h / 8–10 h @3，尾部 s7 等 s4 为 2 路）；只产 checker/成本账本，不写语义桥、不接线，主仓零改动（docs 除外）。

- **2026-12-04（用户「A b 发 sub agents」→ 发 `829-proof-replay-w1` + `829-dyadic-backend-w1`）**：① **A proof-replay**（`agent-fdt69vhn` / agent-10）：以Phase2 45.15 s/10.08 GB为基线，先算术微基准+h2垂直切片，外部/Meta计算数值DAG但逐节点生成内核可检证明（NormNum/Qq/区间soundness），终端可直接v/g/H+taylorN_upper，避免全checker `decide`；有效才整叶，分项elab/kernel/证明字节，不预设10×。② **B Dyadic**（`agent-af2utbyp` / agent-11）：固定256-bit，最小mantissa·2^exponent+有向shift/normalize，参考LeanCert v4.32.2.1/Apache2但不引整库/native；保留Phase2 DAG/f2F/guard，真实Leaf0+124镜像+内舍/错指数负控。两线均先PARITY CARD、≤1 Lean、主仓零改动、零新公理/sorry/native_decide，交standalone+incremental patch；不全333。回执均已送达；当前外部已有3个Lean，任务书明确等guard空槽再编。


- **2026-12-04（829 kernel 降本网络调研：优先证明重放与 Dyadic，未发车）**：① **首选架构**：当前 Bool checker + `decide +kernel` 让内核执行约4.5万区间op；[lean-smt](https://arxiv.org/html/2505.15796v1) 明确指出 Lean 对大型 verified checker 不快并选择 proof replay，[Mathlib `NormNum.deriveRat`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Tactic/NormNum/Core.html) 可在 Meta 层算 ℚ 并返回 `IsRat` 证明 ⇒ 候选 = Meta/离线生成数值证明 DAG + `checkLeaf_sound` 终端，不再让内核重放全部计算。② **数值后端**：[LeanCert](https://github.com/alerad/leancert) 有同4.32.2 release、Rational/Dyadic/Affine、受检AD与kernel-only路；其 [`Dyadic.lean`](https://raw.githubusercontent.com/alerad/leancert/v4.32.2.1/LeanCert/Core/Dyadic.lean) = mantissa·2^exponent + 有向shift/normalize，正对本项目分母膨胀，但源码的数量级说法主要指native，kernel-only必须重测，仓库当前无此依赖。③ **HOL原版直接先例**：[Solovyev–Hales 2013](https://arxiv.org/html/1301.1702) 每条形式浮点运算产生不等式定理、固定进制算术、基本op缓存、逐证书节点最低精度；父盒二阶导界复用与同域相似不等式共享是其后续候选。父H复用只可能去掉当前h2约60%成本（理想约2.5×），不能单独当10×。④ **边界**：[Lean Nat文档](https://lean-lang.org/doc/reference/latest/Basic-Types/Natural-Numbers.html) 证实内核Nat本身用GMP，瓶颈是通用检查器/QR项归约而非“没有大整数库”；[Coq Interval](https://coqinterval.gitlabpages.inria.fr/) 的native/vm与LeanCert native均涉及不同信任/执行机制，不能复制成禁用的native_decide。⑤ **建议**：同45.15 s Phase2真实叶上先做 proof-replay pilot 与 Dyadic pilot（分开测elab/kernel/证书字节/124闭合/负控），再评父H引用；不先全333、不用并行/precompile冒充CPU降本。


- **2026-12-03（用户「829已停，把 FHB 停了，三并发跑 LP」）**：① **FHB 暂停**：`run_leaves`/`compile432`/lean/`monitor_resume` 已 kill；checkpoint **85/411** rc=0/err=0（零失败、axioms 全干净），`logs/PAUSED_20261203` 已写；剩余 ~326 叶留待后续。② **LP 三并发启动（编排者直接起，避免等待）**：runner `work/run3_group.sh`，3 worker 分片组 **[0,3,6]/[1,4,7]/[2,5]**（PIDs 44889/44890/44891，日志 `logs/fleet/group_*.log`），每 worker 串行 1 lean、总计恰 3 lean（全局上限），`full_s0` 从 **2,784/42,889** 幂等续跑（启动时 3 drivers/3 leans/pressure 1）；LP 每叶 ~2 GB ⇒ 总 ~6 GB；投影 51.3 CPU·h / 1.97 GB oleans；`agent_d818de0a…` 转为监控/汇总，不再重复启动。③ **纪律**：三并发是用户明批的 per-lane ≤1 例外，全局 ≤3 lean/24 GB 不变；任一 worker 连续 3 失败/磁盘 <100 MB 即停该 worker；不写语义桥、不接线、主仓零改动。④ 回执 = 消息已送达（`agent_d818de0a…` 已转执行；`agent_b920eaed…` 转收尾暂停）。
- **2026-12-03（`829-hessian-dag-w1` 收线：DAG+多项式专用化，编排者亲验累计2.12×）**：① **独立串行计时**：基线95.64 s/17.14 GB → Phase1共享原子环境DAG 62.44 s/12.53 GB（1.53×）→ Phase2 45.15 s/10.08 GB（累计**2.12×**、增量1.38×、RSS−41%），三叶RC0；与车道交错2.20×同量级。② **数学/实现**：whnf缓存已消43×文本重复；显式env减少缓存命中遍历。Phase2完成 `qmulS` 符号快捷乘法 + `pevT1S` 按次数字燃料，均逐值等于基线；静态pdiff判不必要，Horner破坏逐值相等未做，零次幂余项未做。③ **编排者亲验**：17条 `#print axioms` 中16条标准三、`negctlA_correct=[propext,Quot.sound]`；独立镜像124/124、三负控通过，错节点/错值/guard/系数负控齐全。④ **交付**：30件patch apply-check PASS；快照112文件/SHA全OK/0 symlink。复现时车道scripts混入旧lane路径，已修正并补DELIVERY说明，数学patch未变。⑤ **边界**：未接`lpIneqStatement_099`、未落库、未全333；45 s/叶仍不具量产条件。


- **2026-12-03（用户「可以」→ LP fleet 排队恢复；FHB 完成后自动开）**：`lp-dat-fleet-w1` 恢复 agent `agent_d818de0a…` 已起；等待 `/tmp/fhb-hybrid-full-w1/logs/ALL_DONE`（FHB 411/411 时由恢复 agent 写；`ALL_STOP` 则不启动），随后 `NSHARDS=8 bash gen/run_fleet_shards.sh` 从 `full_s0` 2,784/42,889 幂等续跑。投影 51.3 CPU·h / 1.97 GB oleans、@1 Lean 2+ 天；只产 checker/成本账本，不写语义桥、不接线；连续 3 失败/磁盘 <100 MB/RSS 不可缓解即 STOP。FHB 当前 81/411、零失败、axioms 全干净。
- **2026-12-03（找回两个晚间重计算车道：`fhb-hybrid-full-w1` + `lp-dat-fleet-w1`；补建缺失 FHB 快照；resume FHB）**：① **车道定位**：`fhb-hybrid-full-w1`（checkpoint **72/411**，L72 RETRY 为暂停信号；剩余 ~339 叶≈9–11 CPU·h、γ4 10.2 GB/叶）与 `lp-dat-fleet-w1`（`full_s0` **2,784/42,889** done；全库投影 **51.3 CPU·h / 1.97 GB oleans**；2+ 天 @1 Lean）。② **发现问题**：FHB 的 `~/c17_backup/lane_snapshots/fhb-hybrid-full-w1/` **目录缺失**（DELIVERY 声称存在但只有 /tmp 副本）；已补建快照 **705 文件/10 MB/0 symlink**（不含 14 GB pool432，写 `POOL_MANIFEST.txt` + 重编 recipe）。LP 快照完好。③ **决定**：**先 resume FHB**（`agent_b920eaed…`，从 72/411 续跑，direct debt ROI：`nliRestFHBVYXZv2a`+派生 `a`）；**LP 暂缓**——它只产成本/checker 账本（无语义桥不闭债）、要占用一个 Lean 槽 2+ 天，且与 FHB/829-DAG 并发有 >24 GB RSS 风险（FHB 10.2 + LP 2 + 829 15 ≈27 GB）；等 FHB 收线或 829 清槽后再开。④ 回执 = 消息已送达；FHB ≤1 Lean、不设超时、不改主仓。
- **2026-12-03（DAG 平台中断恢复 + 多项式专用化正式续派）**：原 `agent-74gpwq39` failed 按恢复事件处理，resume 同一 agent-9，新回执 `agent-9mdjxzvs` 已送达。快照已有 Phase1 FINAL：B1 hoist≈1.06×、B2共享原子环境 DAG 交错≈1.61× wall/RSS−27%，whnf缓存已消43×文本重复，等价性/124镜像/负控/标准三；这些数字**待编排者亲验**。恢复先核对最后工具结果、补finalize/SHA，不重跑Phase1；随后执行用户「并吧」Phase2 多项式专用化（按次数/常数一次式、静态pdiff、共享幂表/Horner值+六偏导、跳无效乘法、QI.mul四积共享），固定256-bit并分项报告。

- **2026-12-03（`qitnpea-sibling-census-w1` 收线：三盒 23,866 叶≈68.93 CPU·h，GO/CONDITIONAL/GO；校准逐字节复现 (1,2)）**：① **叶数/成本**（精确有理 B&B，按 lmfun kink 切 8/4/2 cells）：`(1,1)` 3,478 = 855 rad2 + 2,623 g4、9.88 CPU·h、**GO**；`(1,0)` 12,547 = 739 + 11,808、41.46 CPU·h、**CONDITIONAL**（>10k 叶但 ≤20k/160 h）；`(2,0)` 7,841 = 3,769 + 4,072、17.64 CPU·h、**GO**；合计 **23,866 = 5,363 + 18,503、68.93 CPU·h、wall@3 23.08 h**；g4 全 wide 18.51 s 时每盒也 <80 h（14.2/61.4/24.5）。② **校准**：同一管线对已落库 `(1,2)` **逐字节复现**（guide 4,204 叶 identical；exact 452 pass/16 bad → 4,220 = 3,757 rad2 + 463 g4，与 rad2-fleet 集合逐元素相同）；三盒覆盖体积和 1.0、互不交、217 叶独立抽样 0 违例、重跑逐字节一致。③ **关键**：g4 必须用真 `lmfun`（kink y=2.52），all-linear 单 DAG 在 `(2,0)` 不收敛且伪「两支同假」；`H_mono` 下角 −68.87/−119.03/−40.93 均负；与 4,270 叶树零体积重叠。④ **ERRATA**：`2*hminus=2.4627328` 是弱界，实际 **2hmin∈[2.4635,2.46352]**（根 2.463508844180…）。⑤ **caveat**：tight B′ 仅 `|t|≤1/2`，26–35% 样本超界 ⇒ g4 10.96–18.51 s。**建议**：发 Lean 车道，三盒 3 条声明，SORRIED 367→364；快照 108 文件/SHA 107 OK/0 symlink。
- **2026-12-03（`829-hessian-precision-w1` 收线：96-bit 保闭合/证书−62%，但内核提速无效；编排者亲验）**：① **精确性**：`roundQIk` 局部泛化 + `checkLeafAdaptive_sound`；独立镜像复核 sub0 96/128/256各 **124/124**，自适应全在96闭合，max ub漂移1.529e-26；96 bracket数据1,674位 vs256 4,391位（−62%）。② **成本负结果**：同代码96 vs256约1.071×，但参数化96 vs原基线同时段113.68/115.08=**0.988×平价**，RSS约17 GB不降；参数化256约8%开销。瓶颈是 k-无关项图遍历、pevT1/t1radG/atan与s1/s2精确有理链，继续攻DAG/多项式专用化。③ **编排者亲验**：Probe96 RC0/95.72 s，13条 `#print axioms` 全标准三；五负控（缩/内舍bracket、错精度、guard、系数）全拒；快照81文件/SHA全OK/0 symlink，22文件patch apply-check PASS。④ **边界**：未落库、未接`lpIneqStatement_099`、未全333；不把证书压缩当作时间收益。

- **2026-12-03（`ox-ribcyxu-9disj-scout-w1` 收线：9 析取装配 GO；21,133/58.7 h/127 h 三处单位 ERRATA）**：① **结构**：RIBCYXU = `gamma4>0 ∨ 8` 严格 coord-cmp（y1<y2/y1<y3/y1<y4/y1<y5/y1<y6/y2<y3/y2<y5/y2<y6）；否定合取 = 有序锥 C，体积 **1/24**。② **HOL 两层**：bank 本体是 96 片 interval 证书（`ineq.hl:183-200`、`prep.hl:35448`、`ineqs1.txt:5794-5889`），**21,133 pass 箱 / 56,136.9 s≈15.6 CPU·h**；wlog/ordered-cone 是 `merge_ineq.hl:1524` `REAL_WLOG_SIMPLEX`，下游使用、**不参与 bank 证明**。③ **Lean 缺口**：`ribCone`/`bank_…_of_cone` + `RibConeLeaf/Tree`/`covers_cone` + assembly = **250–370 行机械件，无新数学**，不需要 γ4 对称。④ **实测/投影**：锥 cert 叶 **N≈4,073–5,002**（未收敛，Phase 0 需跑到收敛）；packed B′ 10.96 s/叶 ⇒ **12.2–15.2 CPU·h = 0.78–0.98× HOL**；per-leaf **4.12× >3×，D5 OVER-BAND，需用户明批**；exact 149–240 h NO-GO（表示）；D1/D6 PARITY，D2–D4 STRUCTURAL-DIFF。⑤ **ERRATA**：21,133 是 HOL pass 箱不是 Lean 叶（58.7 CPU·h 作废）；rcyd V6「19k 叶/127 h」是 3,600 s 截断快照（18,570 叶仅 3.666% 体积，全盒 ≥5.06e5 叶 ≈3,370 h）；`γ4/2>0.0057` 在 RIBCYXU 盒 **为假**（min 4.1169e-5，与 QITNPEA 常数差 139×）。⑥ **建议**：Phase 0 零 Lean 锥覆盖收敛 → 拿 N_cert；同时请用户批 per-leaf 4.12×；批且 N≤15,366 才走 packed B′ 锥 fleet。快照 52 文件/SHA 全 OK/0 symlink。
- **2026-12-03（用户「并吧」→ 多项式专用化并入 DAG 车道，待当前实例收线续派）**：追加范围 = Phase1 纯 DAG/hoist 后，Phase2 做按实际次数/常数一次式快捷路径、静态 pdiff、共享幂表/Horner 一趟值+六偏导、跳零次幂/零系数/乘1、QI.mul 四端点积共享与符号快捷路径；固定 256-bit，两阶段分项报告 wall/RSS/124叶闭合与标准三。调用 resume `agent-9` 返回「实例仍运行，不能并发」⇒ **追加指令尚未送达，不伪记派单**；不另开重复 agent，待完成通知后 resume 同一 agent-9。

- **2026-12-03（用户「做你上面说的 1 2」→ 发 Hessian DAG 与自适应精度两条 A/B）**：① `829-hessian-dag-w1`（`agent-74gpwq39` / agent-9）：固定 256-bit/QR/QI/f2F/树，先分阶段与 op 计数，再做循环不变量提升 + 单叶共享 DAG；同 Leaf0、sub0 124/124 精确镜像、负控、标准三，隔离共享求值的 wall/RSS 收益。② `829-hessian-precision-w1`（`agent-677yc8ut` / agent-8）：保留原 AST/QR/f2F，只泛化 roundQIk 与叶精度 k，测96/128/256同 Leaf0和124叶闭合，96→128→256最终124/124，内舍/错精度/丢 guard 负控。两线均先 PARITY CARD、≤1 Lean、主仓零改动、零新公理/sorry/native_decide，交 standalone + incremental patch；不混变量、不做全333 fleet。回执均已送达。

- **2026-12-03（`829-hessian-lean-w1` 收线：M4b Lean soundness + 真实叶；编排者亲验，未落库）**：① **资产**：21 个纯新增文件于 `Hess829/`，`patch.diff` apply-check PASS；实际选 M4b 全闭式而非 M4a（kit 206 节点证书不存在）。`checkLeaf_sound`、一阶/二阶 dih/f2 闭式、Taylor-2、atan/原子包络均真证；真实 sub0 f2 叶 0 得 `leaf0_sound : ∀x∈leafBox.set, f2F x<0`。② **编排者亲验**：从源重编 Leaf0 RC=0/84.17 s；15 条 `#print axioms`（leaf0/checker/三负控/关键导数与包络）全部 `[propext, Classical.choice, Quot.sound]`，零 sorryAx；独立精确镜像 124/124 f2 叶重闭，三负控拒绝；快照 FINAL 段后写导致 PROGRESS 单项 SHA 失配，已由原 agent 仅重建 SHA256SUMS，现 51/51 OK/0 symlink。③ **成本闸**：单叶内核 decide 约 83–84 s/15 GB；机械乘 224,317 叶约 5,172 CPU·h（单叶外推，非 fleet 实测），旧 119.6–186.9 h packed 投影**不能沿用**，量产前须优化 kernel/共享计算。④ **边界**：ups 未认证即拒绝，N-form 回落未做；停在 f2F 叶负，`lpIneqStatement_099` 根接线未做、SORRIED 不变，patch 未落库。

- **2026-12-03（用户「两个侦查发」→ 发 `qitnpea-sibling-census-w1` + `ox-ribcyxu-9disj-scout-w1`）**：① **QITNPEA 同族 census**（零 Lean）：`(i3,i4)=(1,1)/(1,0)/(2,0)` 三盒精确 B&B 叶数/覆盖/成本，复用 rad2 车道工具与已落库 4,270 叶树；投影锚 rad2 3.39 s/叶、g4 ~12.4 s/叶；每盒 GO/CONDITIONAL/PAUSE_COST。② **Ox 9 析取 scout**（零 Lean，hol-parity-analyst）：逐字 8 个 coord-cmp + γ4 支、HOL wlog/ordered-cone file:line、Lean 缺口签名与行数、与 21,133 叶 fleet（58.7 CPU·h）及 rcyd ~127 CPU·h 的关系、PARITY CARD + 工单 + GO/NO-GO。③ 回执 = 消息已送达（两个 agent 已起：`agent_b69bf00b…` / `agent_0f24c696…`）；均零 Lean、主仓 tracked 零改动、快照 0 symlink、不设超时。④ 运力：subagent 2 个新车道；Lean 槽 0 占用（另 `829-hessian-lean-w1` 独立在飞）。
- **2026-12-03（`qitnpea-rad2-terminal-close-w1` 收线：rad2 3,757 叶 sound 终端 + 4,270 叶合并 + 接线；`nliRestQITNPEA1_1_2` 真证；落库 `c9b00f80c`；SORRIED 368→367）**：① **终端**：rad2 DAG 仅 tags 0–5（1 个 inv，无 sqrt/atan），复用已落库 `pRuleWith`/`pCheckTerm`（margin 0），无需新 hybrid；桥 `QitnpeaRad2Align.f91_eq_target : f91 x = yOfX rad2X x − 2`（标准三）⇒ `0<f91 ⟹ rad2>2`，不需 δ>0。② **实测**：单叶 7.11 s/6.28 GB（exact 14.24 s）；16 叶 3.2 s/叶；fleet 235/235 rc=0、2.95 h wall/3.53 h CPU（3.39 s/叶）、max RSS 7.75 GB。③ **合并**：`MTree` KD-tree 4,270 叶（513 g4 + 3,757 rad2 各一次，4,269 内点，深度 ≤20），`okB` 单次 `decide +kernel` true、根盒 = `coverRoot`、`rad2_length=3757`；`hcov` → `assembly_bank_of_cover` → `merge_bank_QITNPEA1_1_2`。④ **审计**：7,532 探针 std3 7,530 + `[propext,Quot.sound]` 1 + `[propext]` 1、0 sorryAx/0 error；编排者主池独立重跑（树 70.87 s/18.19 GB、审计 9.29 s、wired Nli 95.79 s/13.33 GB rc=0），亲跑根探针标准三、零 sorryAx。⑤ **记账**：SORRIED 367 = 35 rest + 3 Tsk + 4 直挂 + 324 子债 + 1 hLP；文件桩 364（Nli 339 + KcSplit 25）。边界：主仓 `.lake` 全量重建 235 模块 ≈3 h 按需跑；585 native 未触碰。
- **2026-12-03（`829-sparse-hessian-w1` 全 333 箱 M4b 扫描收线：333/333 DONE，研究引擎 1.52 CPU·h）**：① **全量**：224,317 叶、448,301 evals、30,878 guards，f1/f2 闭叶 39%/61%，0 BUDGET_EXHAUSTED/0 ERROR；总 CPU 5,477.8 s≈1.52 h，3 分片 wall≈36 min，单箱 median 16.8 s/p95 29.4 s/max 38.3 s（idx246），无病态箱。② **PARITY**：叶/HOL urban pass=0.080；packed 旧标尺（1.92–3.0 s/叶）投影 **119.6–186.9 CPU·h=0.26–0.41× HOL output / 0.20–0.31× urban**，较 hard3 的 854,819 叶减少 73.8%；实测研究引擎与 Lean 投影严格分列。HOL sub↔JSON idx 无映射，只作聚合/分布对照。③ **验证**：333 箱输入恰 idx0..332 且根盒有理体积=1；333/333 闭叶体积守恒 max rel 1.39e-14；29 箱确定性 0 mismatch；8 个新箱 3,753 闭箱 50-dps 0 违例；缩 H 负控 126/126 检出（首轮根箱 guard 空转已 ERRATA）。④ **边界**：快照 75 文件/SHA 全 OK/0 symlink；NUMERICAL_ONLY，不是证书，未与 aware 组合，不外推其它不等式；`829-hessian-lean-w1` 继续实测 soundness/真实叶成本。

- **2026-12-03（用户「现在也能同时做Hessian lean实现？起个sub agent？」→ 发 `829-hessian-lean-w1`）**：回执 `agent-i2sl7m6n`（agent-7）已送达；与全 333 M4b 数值扫描并行但写目录隔离。目标 = M4 Lean soundness + 一张真实 829 闭叶端到端，优先 M4a 复用 kit v/g、替换 e/H 通道；形式化 L-M4.1–L-M4.9 所需闭式恒等式、guard/ups 回落、Taylor-2/f2 组装与可判定检查器，精确有理真实叶 + 错误系数/丢 guard/缩 H 负控，逐定理 `#print axioms` 零 sorryAx。基线 `51c9ca0866`、4.32.2、≤1 Lean、主仓零改动；先 PARITY CARD，零新公理/sorry/native_decide，不改陈述，不把单叶 f2 证明冒充整条 829 已闭。

- **2026-12-03（`829-aware-m2a-polysafe-w1` 收线：三件套弱次可加、零抵消，4 箱 −38.3%）**：① **统一 R0 全矩阵**：8 配置×4 箱全 DONE，三件套逐箱 sub0 1,974→1,782、sub3 4,626→2,994、sub4 12,475→7,191、sub278 2,807→1,541，合计 **21,882→13,508（−38.3%）**，叶/HOL pass 0.390→0.241，且每箱均为最优单配置。② **交互**：12 个组合格全部 ≤ 各单件；aware×M2a 增益重叠 0–9.2%，polysafe 与两者近似正交（\|重叠\|≤31 叶），所以百分比不可相加。aware 增益全为 f2c_tight，f1b 仅 sub278 触发 8 叶。③ **验证**：33/33 精确体积守恒、4 格确定性、4,704 个 50-dps 点 0 违反、444 叶精确有理复核 0 失败；unsound b=0.900 检出 57/240 premise 违反；快照 150 文件/SHA 全 OK/0 symlink。④ **成本边界**：D5 旧标尺投影 7.2–11.3 CPU·h=0.76–1.18× HOL，不是实测 Lean 成本；4/333 箱 NUMERICAL_ONLY。M4 是独立更强路线，不把 M4 与三件套降幅再相加，后续直接评 M4+aware。

- **2026-12-03（用户「要不先333箱扫描Hessian，估计下总时间？」→ 全 333 箱 M4b 扫描发车）**：resume 原 `agent-5`，新回执 `agent-pzb09ekn` 已送达；复用 `829-sparse-hessian-w1` 的 M4b/widest 引擎与既有推导，不重跑四箱基线。逐箱 checkpoint 记录 DONE/BUDGET_EXHAUSTED/ERROR、leaves/evals/guards/闭叶原因/wall/CPU/覆盖，汇总总时、分位数与最慢箱，并与 HOL 同 333 箱 pass/CPU 对照；本阶段仍为零 Lean、NUMERICAL_ONLY 研究引擎扫描，实测时间与任何 packed/Lean 投影分列，不把扫描当证书或直接量产。

- **2026-12-03（`tag11-halfatn-packed-w1` 收线：tight packed atan B′；RIBCYXU 投影 58.7 CPU·h；落库 `4744a38f1`）**：① **ERRATA**：landed `pAtanJet` 值通道是常量 `[-1,1]`（`PackedJetX.lean:182-186`），路线 A halfatn4 重写仍须新值通道 + 413→763 节点（≈12.7 s/叶）+ bridge，被否。② **B′**：checker-level tight atan 值通道 `x−x³/3+x⁵/5−x⁷/7 ≤ atan x ≤ x−x³/3+x⁵/5` on `|t|≤1/2`、定向舍入 packed、guard 外回落 delegated；DAG 零改动、零 bridge。③ **资产**：4 新文件 1,170 行（PackedAtanTight 619 / PackedRuleXTight 337 / ToyTight 70 / OxLeafTight 144）。④ **编排者闸**：4 文件主池 rc=0（6.21/4.71/4.75/22.61 s，max 7.61 GB）；`pRuleXT_sound`/`pCheckXT_nliCheck`/`pCheckXT_validA` 标准三，`check`/`tightOnly` `[propext]`（14 个 tag-11 全走 tight），`valid`/`nliCheck` 标准三、零 sorryAx。⑤ **成本**：`pCheckXT` marginal 10.96 s vs wide 18.51 s（1.69×）；16 叶 152.83 s ⇒ 9.55 s/叶；21,133 叶 = **58.7 CPU·h（73% of 80 h）**，较 13.36 s/叶基线 3.1×、exact 17.3×；2–5 s/叶未达（399 非 atan 节点 ~7–8 s floor）。⑥ **边界**：全量未跑；`|t|>1/2` 回落；9 析取 bank/`γ4/2>0.0057` 未做；未接线，SORRIED 不变。
- **2026-12-03（`829-sparse-hessian-w1` 收线：M4 结构化 Hessian 原型，4 箱较 M2a 减叶 92.6%）**：① **代数**：A=ups·ups、远槽 E 坍缩、基底槽 Q 坍缩 + Euler 齐次归约，21 个 Hessian 元改用小尺度原子求值；同箱二阶项较 M2a 缩小 **6.5–37×**。② **同树 B&B**：sub0 1,897→124、sub3 3,943→160、sub4 10,814→499、sub278 2,747→648，合计 **19,401→1,431（−92.6%）**；M4b 单叶 f2 3.9–5.0 ms（M2a 37–45 ms），4 箱 f2 机时约 1,842 s→7.8 s。③ **验证**：147 条精确/50-dps 推导核验、294 Hessian 元直接微分、907 个 M4b 闭箱对抗采样均 0 违例；极值遗漏/结构扰动/Δ≤0 guard/ups 回落负控有效；快照 60 文件/SHA 全 OK/0 symlink。④ **边界与负结果**：4/333 箱、全部 NUMERICAL_ONLY，未与 aware 组合、不是 Lean 证书；gaware 选轴合计净变差 +1.1%， widest 保持默认；展开单项式 IA 与通用 N-形式不作主路线。⑤ **下一闸**：Lean 规格 L-M4.1–L-M4.9 已交；剩余包络瓶颈转为一阶/值通道，先做 M4 Lean 单元件，再评 aware 组合与全 333 扫描。

- **2026-12-03（`ox-wave0-align-w1` 收线：模板/单叶闭环；完整 bank STOP；落库 `1a8b8d70b`）**：① **Phase 0**：`sRoot` 形 MATCH（413 节点与 QITNPEA L0000 逐节点同，仅 14 atan tag10→11）；656 = census MODEL 勘误（实际发射件全 413）；14-atn2 实例全在 `QitnpeaAlignKit`；Δ 全盒 ≥128.06。② **单叶**：`OxRibcyxuData` 413 tag11 cert + `checkNLI6M 1/10` 133.74 s/11.17 GB、`Bridge` 12.68 s、`Align` 4.94 s，全标准三；编排者重编 201.2/18.3/7.3 s、8 定理 probe 标准三/零 sorryAx。③ **pilot**：16 叶 exact mean 176.60 s、marginal 172.85 s/叶 ⇒ 21,133 叶 ≈1,014.7 CPU·h ⇒ STOP；hybrid `pCheckTermH` 12–15 s/叶（70–88 h）缺 tag-11 链。④ **结构缺口**：9 析取（γ4 ∨ 8 coord-cmp）的 wlog/ordered-cone 未建；完整 bank 不闭、未接线；SORRIED 不变。⑤ 快照 96 文件/0 symlink；patch 3 文件 1,688 行 apply-check PASS。

- **2026-12-03（用户「发」→ 发 `tag11-halfatn-packed-w1`）**：① **依据**：tag-11 soundness 已落 `PackedRuleXWide`，但 delegated exact 仍 13.36 s/叶；Ox exact 172.85 s/叶；RIBCYXU 21,133 叶需 ≤13.63 s/叶才进 80 h 闸，2–5 s/叶才现实。② **路线**：A（优先）emitter-level halfatn4 重写 `atan x = 16·atan(halfatn4 x)`（`AtanHalf.lean`；重写后仅 tag-10 atan、\|·\|≤0.0985，`pAtanJet` 紧）+ `Fcert_eq_target` 用 `arctan_halfatn4`；B checker-level `pAtanWideHalfJet`。③ **验收**：真实 413 叶（14 tag-11）sound packed 终端 + `γ4/2>0.0057`（标准三、零 sorryAx）；单叶 >8 s 或两轮卡死 STOP；16 叶 pilot 投影；不做 21,133 全量、不接 9 析取 bank。④ 回执 = 消息已送达；快照 `~/c17_backup/lane_snapshots/tag11-halfatn-packed-w1/`。⑤ 运力：subagent 3/5（rad2-close + 本车道 + 829 四线）；Lean 上限 3。

- **2026-12-03（`tag11-packed-soundness-w1` 收线：soundness 补上，成本未降；落库 `e59147b83`）**：① **资产**：不动既有文件，新增并行 wide chain `PackedRuleXWide` 370 + `ToyPackedWide` 224，目标 `NliUnifiedX`；vocab `s1TagOK ∨ op=7 ∨ op=11`、tag-11 delegated `dAtanWide` 无 guard + `wfP_packJet_dAtanWide`、`pCheckX_nliCheckW`/`pCheckXW_validA`；5 条关键定理独立 probe 标准三、零 sorryAx。② **实测**：合成 `|x0|>1` `toyPackedValid` 标准三；真实 413 节点 γ4 叶（14 tag-11）`g4NliCheckW` 标准三、21.31 s/7.91 GB；**`pCheckX`+soundness marginal 13.36 s/叶 = exact 211.8 s 的 1/15.9，但与 delegated rule-layer 同**（tag-11 仍走 exact `dAtanWide`）。③ **判词**：necessary but not sufficient；要 2–5 s/叶必须 genuinely packed atan（halfatn4 `atan x=16·atan(halfatn4 x)` 或 `|t|>1` 的 `π/2−atan(1/x)` + 真实宽值括号；`pAtanJet [-1,1]` 常量是全 packed 为假的原因）。④ 10/10 消费者 rc=0；4,220 叶未全测；real-leaf ValidA 条件于 exact `sStepX` fold。⑤ 快照 35 文件/SHA OK/0 symlink。

- **2026-12-03（用户「1 2 做」→ 发 829 联合原型与稀疏 Hessian 两条零 Lean 实验）**：① `829-aware-m2a-polysafe-w1`（`agent-84ni7bla`）：统一 R0 做 M2a/aware/polysafe 的全 ablation，实测三项是否互补或抵消，禁止把既有 −27.6%/−11.7%/−7.9% 直接相加。② `829-sparse-hessian-w1`（`agent-3tsl0k7d`）：针对 M2a 诊断的二阶项占宽 72–79%，推导 dih/taum 闭式一二阶导、共享 Δ 和交叉项抵消，比较 second/上界/叶数/成本。两线均先 PARITY CARD，固定 sub3/0/4/278，精确覆盖+50-dps+扰动负控；不全量 fleet，CAP 只报 BUDGET_EXHAUSTED。

- **2026-12-03（`829-poly-split-w1` 收线：polysafe 最优；朴素梯度选轴退化）**：① **切分**：safegrad 四箱全胜或持平（−0.2…−4.8%）；polysafe（+深度≤6 Bernstein）最优，sub278 2,807→2,585（−7.9%），8 张 f1b 叶替代约 100 TM 叶。朴素梯度/误差贡献选轴在 f2 上灾难退化（sub0 26.8k evals 仅闭 8% 体积），前瞻不偿。② **f1**：46 单项式/总次数 4；Bernstein TM 叶 120/120 闭合但 ~58 KB vs TM ~4.6 KB，价值在粗层大区而非逐叶替代。局部 SOS 小箱精确 CERTIFIED（margin 19.75）；整箱 EXACT_FAIL（当前引擎/预算+正角区），sub278 角点 max f1=+1929 ⇒ 整箱单证被数学排除。③ **验证**：覆盖 Fraction 守恒、确定性 4×、100/100 精确复核、f1b 15/15 通过；快照 72 文件/SHA 全 OK/0 symlink。④ **接口**：f1 走粗 Bernstein+细 TM，f2 走 dih/约束包络；不外推全 333。

- **2026-12-03（`829-dih-envelope-w1` 收线：M2a 4 箱 −11.7% 叶；剩余瓶颈为二阶项）**：① **M2a**：sub0 2,098→1,897、sub3 4,626→3,943、sub4 12,463→10,814、sub278 2,774→2,747；合计 21,961→19,401（−11.7%），全部 DONE，单叶成本持平、信任面零新增。② **机制**：π/4 与 1/t 归约 + 12 项级数，atan 宽 ≤2.2e-11，value/second 通道注入现 Taylor；50-dps 外包 157 点 0 违例，紧点扰动负控无误闭。③ **诊断**：深度前沿包络宽度 **72–79% 来自二阶项**，atan 值精度不是剩余主墙；下一步 = 结构化稀疏 Hessian / 按梯度贡献选轴。④ **负结果**：M1/M2b/M3 单用作判据叶数 ≥1.4–2.4×；M1 预筛仅富余箱 13–26% 闭合、过渡箱 0，f1 IA 预筛 0。⑤ Lean 规格已交；快照 48 文件/SHA 全 OK/0 symlink；不外推全 333。

- **2026-12-03（`829-disj-constraint-w1` 收线：假设感知原型有效，4 箱 −27.6% 叶）**：① **逐箱**：sub3 4,626→3,660（叶/HOL 1.120→0.886）、sub0 1,974→1,970、sub4 12,475→8,470、sub278 2,807→1,745；合计 21,882→15,845（−27.6%），全部 DONE。② **机理**：C1 `Δ≥0.833·lo(δ4₁)²/(4·hi(x1))` + C2 `dih1≥atan√0.833`，函数形/常数形代入取 min；增益 **100% 来自 f1≥0 对 f2 包络收紧，f2c_guard=0**；构造性 baseline 剪枝。③ **验证**：体积覆盖=1；50-dps oracle 178 求值 0 不符、exact 120 闭叶 0 失败、960 叶内点 0 违反；b=0.75/0.833/0.90 剂量响应且 unsound 0.9 被检出。④ **D5**：4 箱投影 8.45–13.20 CPU·h = 0.89–1.39× HOL（原 1.22–1.91×），不外推全 333。⑤ **后续**：Lean 规格在 DELIVERY §5；θ 的 exact 下界须 π/4 或更高阶 atan。快照 38 文件/SHA 全 OK/0 symlink；平台时限后原 agent 恢复收线。

- **2026-12-03（`mvt-collapse-checker-w1` 收线：soundness 资产落库 `85d8446e0`；829 多目标 collapse 零触发）**：① **资产**：`CollapseCheck.lean` 561 行（可选 `CollapseCert` + `checkCollapseCert_sound`，标准三、零 sorryAx、零既有定义改动）；合成 1D `f=x²`、2D `f=xy+1/2` 端到端 PASS，负控 5 条全拒。② **829 实测**：sub3 根盒 `collapseHiAxis3`/`collapseLoAxis4` kernel true（`∂₃f1∈[709,2757]`、`∂₄f1∈[−1362,−375.7]`），但父/面同分辨率 slack 仍 false（单步不闭合）；HOL 忠实多目标 collapse 在 sub3/sub0/sub5 **0 触发**（f1 定号、f2 同轴跨 0），叶数零下降；per-target 混合目标会产生不健全假覆盖（负控）。③ **边界**：全 333 箱未测；真实 829 `JetEqN` 未形式化；多轴/一般 `hfun` 未做。patch 纯新增 26,895 B，probe 行已剥。④ **结论**：collapse 是通用 sound 资产，但**不是 829 的减叶杠杆**（在当前 f1/f2 多目标结构下）；829 的加速要回到代数化/Bernstein/separator 或单目标分支。

- **2026-12-03（用户「补吧」→ 发 `tag11-packed-soundness-w1`）**：① **依据**：Ox 413-DAG 有 14 个 tag-11 wide atan；packed checker 的 `s1TagOK = op≤6 ∨ op=10` 没有 tag 11，`pCheckX` 只能当 rule-layer；exact 终端实测 211.8 s/叶 ⇒ RIBCYXU 21,133 叶 ≈1,239 CPU·h。② **修法**（112-pilot §6.1）：vocab 扩到 `s1TagOK ∨ op=7 ∨ op=11`；tag 11 分支镜像 tag 10 但无 guard，`wfP (packJet X)` 由 `pjWfB_packJet → wfJet`；`pKidsOK_s1KidsOK` case + 穿 `pCheckNodesX_soundWith`/`pCheckX_nliCheck`。③ **验收**：14 tag-11 γ4 叶出 sound `pCheckX`（标准三、零 sorryAx）；合成 wide-atan + 真实 γ4 叶；成本对照 exact 211.8 s、rule-layer 7.49 s；若仍 ~14.7 s/叶则报「必要不充分」+ genuinely packed atan（halfatn4 或 `π/2−atan(1/t)`）路线。④ 回执 = 消息已送达；快照 `~/c17_backup/lane_snapshots/tag11-packed-soundness-w1/`。⑤ 运力：subagent 3/5（rad2-close + ox-wave0 + 本车道）；Lean 上限 3。

- **2026-12-03（829 三线平台时限恢复：resume 原 agent，不判失败）**：`829-disj-constraint-w1` / `829-dih-envelope-w1` / `829-poly-split-w1` 触发平台 2h 时限；已核对最后工具输出，均有实质进展，按 AGENTS §3 作为恢复事件续作，不收线、不判 NO-GO。恢复原 `agent-1/2/4`，新回执 = `agent-up7evasd` / `agent-oa8g6gbe` / `agent-ki2e5fvt`；要求先查后台进程和最后工具结果、成功实验不重跑，并同步此前为空的快照目录。

- **2026-12-03（用户「发」→ 发 `qitnpea-rad2-terminal-close-w1`）**：① **依据**：g4 半边已落库 `1ea9e6d94`（513 叶 + `g4_cover_pos` + `assembly_bank_of_cover`）；rad2 3,757 叶仍是 rule-layer `pCheckX`，需 sound 终端；合并接口 `assembly_bank_of_cover (rad2 : List QBox) h2 hcov` 已落库。② **范围**：rad2 终端优先 fully-packed `pCheckTerm`（92 节点 tags≤5、无 atan；全 packed 之前的 false 是 `pAtanJet` 造成），否则 hybrid `pCheckTermH`；单叶 + 16 叶 pilot（>20 s/叶或投影 >80 CPU·h STOP）；全量 3,757 叶 + `rad2 : List QBox` + `h2` + 与 `g4Leaves` 合并 `hcov`（4,270 叶/4,220 盒）；`nliRestQITNPEA1_1_2 := assembly_bank_of_cover …`（陈述冻结），SORRIED 368→367。③ **纪律**：≤1 Lean、主仓 tracked 零改动、不改陈述/定义、负控 1 拒 + 1 边界、patch 相对 `d9c1b6722`、快照 0 symlink。④ 回执 = 消息已送达；快照 `~/c17_backup/lane_snapshots/qitnpea-rad2-terminal-close-w1/`。⑤ 运力：subagent 3/5（mvt-collapse + ox-wave0 + 本车道）；Lean 上限 3。

- **2026-12-03（`829-affine-jet-w1` 收线：min-range affine 表示层负结果，不纳入 829 TaylorCert）**：① **5 箱全负**：R2f 合计 ≥82,117 叶 vs packed Taylor-2 的 25,943（≥3.2×）；f2 主导箱 4.3–8.5×、f1 主导箱 1.9×。② **机理**：f1/Δ 的相关性收益 14–26%、sqrt guard 大减，但 88% 基线叶靠 f2；叶盒总包络 R0 0.522 vs R2f 0.715（1.37×），余项由 `Δ4·rsqrt(4xΔ)` 的仿射偏差主导，在 6D 中放大成叶数。③ **证据**：R0 对 hard3 三箱逐位一致；100 随机盒×400 点+64 角 0 违例，50-dps 抽检 84 叶 0 unsound closure；全部 NUMERICAL_ONLY，kernel 成本 UNRESOLVED。④ **可借鉴**：融合 rsqrt（affine 内省 9.3%）、order-2 符号对纯多项式精确；不排除「高阶值通道+仿射梯度」混合。⑤ **索引勘误**：recon 的 HOL 最慢 sub278 对应 `subboxes_829.json` **idx2**，不是 idx278；两者均已测。快照 65 文件/SHA 全 OK/0 symlink。

- **2026-12-03（`ox-d4-envelope-scout-w1` 报告：四路线 NO-GO；TM-AD(1) 条件 GO）**：① **四路线 256/256 盒均做不出 ≤29 sound 界**（限定 n1_i30/CertA 6）：自然+细分需 k=32/k=1024（1.05e6/1.1e12 盒）；centered 的 B5 sound 2.2–3.8e5（真值 75，缺口 4,600×），理想 B5=75 也只让 H11 过、H44 不过；affine 在 `inv((1+u²)²)` 余项 ±176 跨 0；Taylor 1/2/3 的 B6 1.4–1.5e7，k=4 逐阶理想界 21.1→36→88→>100 发散。② **根因**：∂⁴F = 14 个 dihedral 项（每项 10²–10⁴）之和，真值仅 5，可靠化缺口 ≤2,300× 且随阶恶化。③ **新实测 TM-AD(1)**（一阶仿射 Taylor-model jet AD）：k=4 132/141（比区间 jet 好 86×）、k=8 78/83、k=16 50/53；逐项界下 k=16 两槽均过（65,536 盒，H44 余量仅 +0.017）；校验 1,260 盒点×分量 0 违例、独立点 max|Δ|=8.3e-8；**132 不得当已证界**（原型）。④ **建议**：`ox-d4-tm2-w1`（零 Lean，1–2 天）TM-AD 升二阶（28 系数/分量），目标 k=4 两槽 ≤29；若不够再评 TM-3/换证书。⑤ 快照 116 文件/SHA OK/0 symlink；主仓零写入；agent 仍 parked 等后台收尾。

- **2026-12-03（用户「四个都发」→ 发 829 四条零 Lean 算法实验）**：① `829-disj-constraint-w1`：假设感知析取 B&B，利用 `f1≥0⇒Δ>0` 与二面角阈值，不丢掉失败分支约束。② `829-dih-envelope-w1`：正切/有理 atan 界与直接 dih/taum 导数，替代通用 206 节点包络。③ `829-affine-jet-w1`：共享噪声符号的稀疏 affine/centered Taylor，量化相关性收益。④ `829-poly-split-w1`：f1 专用多项式证书 + 自适应/非中点切分。四线均先 PARITY CARD，固定 sub3/0/4/278，对照 leaves/evals/guards/wall/覆盖，复用现 AST 与 333 箱，禁全量 fleet；CAP 只报 BUDGET_EXHAUSTED，不作数学否证。回执 = `agent-avsf5qan` / `agent-j8mq12rv` / `agent-25b0eaj6` / `agent-1zbewks8` 均已送达；快照同名目录。原 `mvt-collapse-checker-w1` 继续，不重复派 collapse。

- **2026-12-03（文档重组：入口/账本瘦身、hf-proof-map 退役、nli-campaign 当前化；本 commit）**：① pq 2,331→349 行，§1 只留当前在飞/排队/记录项，完成与暂停行按月迁入 `history/lanes-2026-{11,12}.md`；§8 保 20 条，438 条旧日志原文迁 `history/changelog-archive-4.md`。② `hf-proof-map.md` 全文原样迁 `archive/lane-archives/`，原路径留 ARCHIVED 跳转；书版差异与定理范围分别并入 `architecture.md`、`statement-fidelity.md`。③ `nli-campaign.md` 重写为 111 行族级 LIVE 导航，原文存 `history/nli-campaign-2026-12-03-pre-reorg.md`。④ 两个 README 去除动态计数副本并统一 4.32.2 口径；主要文档补 LIVE/SNAPSHOT/GENERATED/CANONICAL 元数据；`docs/README.md` 改四区导航。⑤ 验证：atlas `365+3=368`、acceptance 22/22、186 条当前链接无真实断链、`git diff --check` 全 PASS；`sorry_census` 的 4 类 pin/旧仪器失败与干净基线相同，未在本次扩修。⑥ 共 29 文件；零陈述/定义改动（唯一 Lean 触碰为 `LocalAuto7.lean` 注释路径）。

- **2026-12-03（用户「都发」→ 发 `iyouobf-hl23-assembly-w1` + `ox-variantA-probe-w1`）**：① **IYOUOBF 收尾**：hL23 Phase 0/1A 已 GO（halfatn4、AtanHalf、Hl23Leaf2 标准三）；本车道做 Phase 2——桥路线二选一（TM-hull `IExpr` ~50 行 vs 生成式 ~1,600–1,800 行）、34 叶、`PosTree6`/`coversB` 装配到 `nliTskIYOUOBFsharpv2`（SORRIED −1）；补 `2hminus≤2.46352` 桥；不改陈述。② **Ox 换单位探针**：packed jet 的 6 槽已判不可排产，测试 TaylorCert Variant A 在 `n1_i30` 单槽/单盒上能否给出可用符号界；GO/NO-GO 只限该表示，不外推 107。③ 回执 = 消息已送达（两个 agent 已起）；运力 subagent 5/5（wt1、align、rad2、本两条）；Lean 上限 3。

- **2026-12-03（`iyouobf-hl23-tightatan-w1` 收线：方案 A halfatn4 GO；Phase 2 止损交班）**：① **Phase 0**：hL23 的 14-dih CSE 成 6 个 atan 参数；halfatn4 后 `|t|≤0.0543`、31 叶全部符号定/全 tag10；halfatn4 14-dih 31 叶（slack +3.31e-3）、6-dih 33；π/4 移位被否证（正参数 |u|>1；≥4.99e6 格）。**ERRATA**：hard3 的 `g4_oracle.gamma4` 把 y 而非 y² 喂 dih1（假值 −5.34e-2）；`gamma4_6edge` 才对。② **Phase 1A**：`AtanHalf.lean` 110 行（halfatn/arctan_halfatn4，标准三、6.99 s/5.61 GB）；`Hl23Leaf2.lean` 1,632 行（359 节点，6 tag10/30 sqrt/2 coord/2 tag7），主证 78.3 s/11.21 GB，`Check=[propext]`、`Pos=标准三`；3 负控全 false；landed AST slack −4.86e-4 被拒。方案 B（新 tag ~400–500 行）被 A 支配，未做。③ **Phase 2 未执行**：34 叶 B&B（≈44 min）、表达式桥（359 hstp+FoldPS ~1,400 行+闭式 200–400 行，或 TM-hull IExpr ~50 行）、`PosTree6`/`coversB` 装配 → `nliTskIYOUOBFsharpv2`；按 AGENTS §7 止损交班。④ patch 2 文件 apply PASS；快照 41 文件/SHA 41 OK/0 symlink；主仓零改动。

- **2026-12-03（`ox-hessian-law-e1e2-w1` 收线：宽度律；k^4 对 H11/H44 无解；signed atan'' 只救点盒）**：① **E1**：k=4 最坏盒中心点/盒中心 0.9981 / 0.9989 ⇒ 宽度律，无 δ² 中心抬升；根 H11 ~450× 膨胀来自上层乘积，不是单节点。② **E2**：H11.hi 89.52→8.687→4.411→2.603（k=4/8/16/32），H44.lo −96.76→−12.59→−8.486→−6.919；k→∞ 地板 **H11 +0.9387、H44 −5.4742** ⇒ 任何 k^4 都闭不了；4 单调槽 k≈21（1.9e5 盒/债，~2,700 CPU·h/debt，730–750× pilot）仍 OVER。③ **ERRATA**：下三角+镜像交集、`dSquare` 在精确有理 QI 下逐位恒等（0/2520、0/840、0/216）⇒ 只有成本节省，无精度；HOL scout 的“免费收紧”作废。④ **E3 signed atan''**：纯 signed 在宽盒上因 `V*V` 跨零更差；signed ∩ symmetric 后点盒 H44.lo>0 **4/64→64/64**、H11.hi<0 64/64，k^4 地板仍 H11 +0.8894/H44 −2.2196；剩余障碍 y1/y4，六轴 k≈16/34 或非均匀 180/950 ⇒ OVER 4–9 个量级；4 单调槽 k*→15.9（k=17：8.35e4 盒、1,207 CPU·h/debt，仍 248–326× pilot）。⑤ 结论：**Ox 6 符号槽在当前 packed jet 表示下不可排产**；下一步只有 y1/y4 centered/affine（新表示）或换 TaylorCert Variant A。快照 65 文件/SHA 64 OK/0 symlink。

- **2026-12-03（用户「都发」→ 发 `qitnpea-align-assembly-w1` + `qitnpea-rad2-fleet-w1`）**：① **主线**：对齐/装配 `nliRestQITNPEA1_1_2`——Phase 0 检查盒包含/8-case 必要性/`PackingAuto21` 模板/413 节点 `sRoot` 与 bank 函数差异；Phase 1 单叶（413 条 `hstp:=rfl` + `FoldPS` + chain→gamma4fgcy 桥）；Phase 2 整 cover 装配；不改陈述/定义，桥 >800 行或 3 轮卡死 STOP。② **辅线**：3,757 rad2 叶量产（rad2−2 92 节点 + packed；pilot 1.17 s/叶），失败二分、确定性/覆盖审计，与 g4 fleet 合并。③ **负控分层首次落地**：新规则 1 拒 + 1 边界；既有 checker 量产只留 1 个模块级拒绝控。④ **回执 = 消息已送达**（两个 agent 已起）；快照对应目录。⑤ 运力：subagent 5/5（wt1-rollout + E1/E2 + tight-atan + 本两条）；Lean 上限 3（信号量）。

- **2026-12-03（`qitnpea-tag10-fleet-w1` 收线：GO，成本进带；563/563 pCheckX）**：① **叶数**：468 float g4 → 463 精确（16 个精确失败各拆 2）；发射 563（463 + 100 repair，50/463 的 tag-10 slack 低于 γ4 阈值，各二分 1 次，0 still-bad）；最终 certified cover 513 叶（413 + 50×2），精确体积铺满 463 盒、0 问题。② **kernel**：37/37 模块 rc=0、563/563 `pCheckX=true`、567 探针全 `[propext]`、0 sorryAx；guard 0 失败（worst value 0.89476、inflated 0.96231、closest 3.86e-4）。③ **成本**：fleet 463 叶 1.0168 h wall/1.138 CPU·h；含 repair 1.2474 h/1.394 CPU·h；marginal 7.489 s/叶（probe 7.64，−2%）；加 rad2 1.22 h ≈ **2.51 h = 2.83× HOL**，0.94× 3× 带（2.66 h）——**成本目标达成**。④ **确定性**：两次生成 47/47 sha 相同；负控 2 拒 + 2 控。⑤ **仍未闭**：413 步 `sRoot` 对齐 + 8-case 装配未建；rad2 未实测。⑥ 快照 272 文件/SHA verified/0 symlink；主仓零改动、无 Lean patch。

- **2026-12-03（用户「发。两个方案都测下」→ 发 `iyouobf-hl23-tightatan-w1`）**：① **目标**：`nliTskIYOUOBFsharpv2` 唯一 open slot `hL23`（2D γ4>0；7/8 槽已闭，条件 bank 已落库）。② **方法**：HOL 的 **halfatn4** 归约（`halfatn x=x/(√(1+x²)+1)`，4 次后 |t|≤0.0985；`atan x=16·atan(halfatn4 x)`；`trig/atn.hl:9-11,43`、`atn_eval.hl:34-200`、`informal/informal_atn.hl:28-160`），不是 π/4 Möbius；π/4 仅作对照。③ **两方案都测**：A 发射器改写 `×16` + 恒等式（不改 checker）；B 新 `atanHalf` tag + soundness（加法，不动 `atanLo/atanHi`）；同叶比 s/叶/行数/DAG 节点/olean。④ **Phase 0** 先零 Lean 复算 14 个 atan 参数三列 + 29 叶 cover 对账。⑤ **回执 = 消息已送达**（agent 已起）；快照 `~/c17_backup/lane_snapshots/iyouobf-hl23-tightatan-w1/`。⑥ 运力：subagent 4/5（wt1-rollout + tag10-fleet + E1/E2 + 本车道）。

- **2026-12-03（文档清理：旧 T11 农场外推移入归档）**：用户令「旧农场的 99k–179k h 不要污染活跃文档」。① 新建 `docs/archive/scouts/t11-farm-old-extrapolation-2026-12-02.md`（旧农场外推的完整数字、来源快照与复现入口均在该文件内）。② 活跃文档改为指针：pq §1 `t11-quickwin-census-w1` 行、pq §8 两条、`docs/hf-proof-map.md` T11 性能条、`docs/nli-campaign.md` 0.0a T11 条；当前 T11 口径仍以 `t11-debt-map-w1`（12 条 339.2 h / 23 UNRESOLVED / 41 直挂 298.3 h）为准。③ 旧数字只保留在归档层，不再作为排产/parity 依据。

- **2026-12-03（`c549-full-reemission-w1` 收线并落库：1,983 叶 298→94 行，−68.46%；全量 rc=0）**：① **交付**：1,983 叶共享 DAG 重发，模块路径/namespace/23 声明/陈述逐字保持；复用 landed `C549Shared`，无新模块/new axiom/sorry；`sStepC`/`preC` 保持 landed body，消费端 `rfl`/`simp` 全过。② **验证**：30 叶样本 + 全量 **1,983/1,983 rc=0**、零 sorryAx；`c549Check=[propext]`、leaf 标准三；消费件 10/11 rc=0（Shard1111 75 叶标准三）；`C549W1/AlignKit6` rc=1 为 pre-existing drift（未改源同失败）。③ **成本**：行数 186,402 vs 590,934（−68.46%），olean 949.3 vs 2,666.1 MB（−64.4%），编译 4.61 user CPU·h；paired A/B user −8.3%。④ **闸**：patch 32 MB/1,983 diffs `apply --check` PASS；scratch 复现逐字节；编排者抽 0/991/1982 三叶岛编 rc=0（12.4–13.6 s/6.75 GB），axioms 全标准三/[propext]；`Nli.lean` 未动，根面应逐字节不变。⑤ 快照 4,161 文件/SHA 4,160 OK/0 symlink。

- **2026-12-03（用户批准；发 `ox-hessian-law-e1e2-w1` 零 Lean）**：① **目的**：HOL scout 指出 75× 有两种成本律——宽度 ∝w（k×75 ⇒ 8e9 盒）vs 中心偏移 ∝w²（k×8.7 ⇒ ~1.4e6 盒/债），差 5,600×，且 8e9 不是定值。② **E1**：最坏 k=4 子盒 `(0,0,0,0)` 中心点（w=0）重算节点 244 `e(3,3)`；点值 ~1e4 ⇒ 线性律，~1e2 ⇒ 平方律。③ **E2**：k=2/4/8/16 的 `max H11`/`max|e(3,3)|`/单调轴下界，拟合幂律。④ **附带**：零 Lean 实现下三角+镜像交集（HOL 21 vs 我 36 项）量化收紧；统计平方节点（`dSquare` 候选）；给三路成本粗估。⑤ **回执 = 消息已送达**（agent 已起）；快照 `~/c17_backup/lane_snapshots/ox-hessian-law-e1e2-w1/`。⑥ C549 全量 fleet 已完：**1,983/1,983 rc=0、0 失败**，等车道最终审计/patch。

- **2026-12-03（`hol-taylor-mul-scout-w1` 收线：HOL 无 centered/affine；S1–S6 NO-COUNTERPART；更正 di1 口径）**：① **事实**：HOL 二阶乘法是 raw interval product，`eval_m_taylor_mul`（`m_taylor_arith.hl:599`）/`eval_m_taylor_mul2`（`m_taylor_arith2.hl:254,307`）与我方 `dMul` 同形；全树无 affine/centered form。② **更正**：HOL 的 `di1` 是 `[df_lo−Σw|dd|, df_hi+Σw|dd|]`（`m_taylor.hl:1445,1448-1450`），与我方 `dPB`（`Jet6.lean:83`）同公式；此前「HOL 用真偏导界」作废，75× 不是规则差异。③ **NO-COUNTERPART**：HOL 生产验证器对 sqrt/atan 非多项式不输出 Hessian 符号（`convex_flag:=false`/`dummy_ddf`，`m_verifier_main.hl:340-352`；`informal_search.hl:201`；`prep.hl` 813 条 0 偏导目标）。④ **可照搬**：下三角+镜像交集（21 vs 36 项，免费收紧）、`dSquare`（`MK_M_TAYLOR_POW2'`）、最大 w 轴当前中心二分。⑤ **成本律**：宽度 ∝w（k×75 ⇒ 8e9 盒）vs 中心偏移 ∝w²（k×8.7 ⇒ ~1.4e6 盒/债），差 5,600×；E1/E2 零 Lean 30 分钟可判，8e9 不是定值。⑥ 快照 19 文件/SHA 19 OK/0 symlink；主仓零改动。

- **2026-12-03（用户「centered/affine 二阶乘法：看看 HOL 怎么做的」；发 `hol-taylor-mul-scout-w1`）**：① **问题**：Ox packed jet `dMul` 的二阶通道 `PB_a·PB_b` 放大 ~75×（中间 e≈−1.6e4 vs 真 |H|≈97），需要知道 HOL Flyspeck 的 Taylor/interval 乘法是 raw interval 硬吃、还是 centered/affine，以及能否照搬。② **范围**：`reference/flyspeck/` 的 `taylor.hl`/`interval*.hl`/`derivative.hl` 等，逐字公式 + file:line + 细分策略；与我们的 `dMul` 三通道逐条对照；先查重 `taylor-cert-hol-t1-w1`/`hard3-hol-deepdive-w1`/archive。③ **回执 = 消息已送达**（零 Lean，只写快照）；快照 `~/c17_backup/lane_snapshots/hol-taylor-mul-scout-w1/`。④ 运力：subagent 4/5（C549 + wt1-rollout + tag10-fleet + HOL scout）。

- **2026-12-03（用户批准 463 叶 tag-10 量产；发 `qitnpea-tag10-fleet-w1`）**：① **依据**：单叶探针 7.64 s/叶（tag-11 14.70 的 0.520），`dAtanOK` 14/14、468 叶镜像审计 0 失败（inflated 最坏 0.97073）、slack −1.1% 仍过、`pCheckX=true`（landed-sound）；投影 2.29 h = 2.59×，在 3× 带内。② **范围**：463 个精确 g4 叶，op 11→10，批量发射 + 逐叶 kernel `pCheckX`；失败叶二分 ≤2 次，>5% 失败 STOP；**不做 8-case 装配**（sRoot 对齐未建）。③ **回执 = 消息已送达**（agent 已起）；快照 `~/c17_backup/lane_snapshots/qitnpea-tag10-fleet-w1/`。④ **二阶 mul 建议（2026-12-03 HOL scout 后修订）**：HOL 无 centered/affine，`di1` 与我方 `dPB` 同公式（`m_taylor.hl:1445`）；6 个符号槽是 **NO-COUNTERPART**（HOL 非多项式不输出 Hessian 符号）。先零 Lean 跑 E1/E2 判 75× 是宽度律（k×75）还是中心律（k×8.7；8e9 非定值）；同时挂三个 HOL 忠实收紧项（下三角+镜像交集、`dSquare`、最大 w 轴二分）；centered/affine 只作为超越 HOL 的 Stage 2，不再当 parity 缺口的修法。

- **2026-12-03（`qitnpea-tag10-probe-w1` 收线：7.64 s/叶、投影 2.29 h = 2.59×，在 3× 带内；按 >7 s 预注册线 STOP）**：① **实测**：14 个 op 11→10，1 叶 13.82 s、4 叶 36.74 s ⇒ 边际 **7.64 s/叶**（tag-11 14.70 的 0.520，1.92× faster）；`pCheckX=true`，tag-10 是 landed-sound，不需要 tag-11 缺失引理；axioms `[propext]`。② **guard**：`dAtanOK` 14/14 true；468 叶全量镜像审计 0 失败（worst value |t|=0.89480、inflated 0.97073、closest 3.86e-4）；slack 0.021037→0.020802（−1.1%）仍过；负控 2 拒 + 2 控。③ **投影**：2.29 h = **2.59× HOL**，在 3× 带（2.66 h）内；γ4 463 叶全切可把 3.20 h 降到 2.29 h。④ **判词**：>7 s 预注册设计线触发 STOP，未发 fleet、未装配；不是数学否证；残余风险 = Python 镜像审计 + inflated margin 0.029，逐叶 kernel `pCheckX` 未跑。⑤ 快照 41 文件/SHA OK/0 symlink。

- **2026-12-03（`ox-valuedag-pilot-w1` 收线：4 角点证 + 6 符号槽 UNRESOLVED；5 文件落库）**：① **4 角点**：551 行/证，rc=0（52–90 s/11.8 GB），`Check=[propext]`、`Pos=标准三`，slack 4.1757e-4；4 负控全拒；π/4 移位救 atan 墙（4e-2→1.5e-7）。② **6 符号槽**：value 通道 k=4 256/256 过（worst +7.14），二阶通道 `dMul` 的 `PB·PB` 放大 ~75×（中间节点 e≈−1.6e4/−1.8e4、根 |H|≈97）⇒ 当前表示 UNRESOLVED，需 centered/affine 二阶 mul 规则；256 盒/债 ≈400 CPU·h ≈64× OVER。③ **对齐 ERRATA**：`AlignKit` 已覆盖 tag 0–7/10/11，「0 模板」应改为「缺实例+表达式桥」；数据级 posOkS 451/451、c01 折叠值在证书区间。④ **端到端缺口**：451 条 `hstp:=rfl` + `FoldPS` 平衡树 + chain→gamma4fgcy 表达式桥（`arctan_add`×9/dilog/ring）。⑤ **落库**：5 个新文件（OxValN1i30Corner0–3 + Neg）从最终版快照恢复并岛编；编排者独立 axioms 全标准三/[propext]。**ERRATA**：快照 `patch.diff` 是旧 `BadLo` 版（`⟨253635,99999⟩`），最终文件 `BadLo=⟨53,19⟩=2.65`，以快照 `lean/` 与落库文件为准；车道 09:14 误删主仓文件导致首轮编译中断，已解决。

- **2026-12-03（用户批准单叶 tag-10 packed 探针；发 `qitnpea-tag10-probe-w1`）**：① **依据**：编排者全量零 Lean 审计 468 个 g4 cover 叶——14 个 atan 参数全在 [−1,1]、每叶符号定、0 跨界/触零、max|q|=0.8948、距 0/1 最小余量 3.86e-4 ⇒ tag 10 的 `dAtanOK`（sign-definite + |t|≤1）应逐叶成立。② **任务**：pilot 同一 g4 叶，14 个 `atnw`(op 11) → `atn`(op 10)，其余不变；实测 wall/RSS/olean/`pCheckX`/axioms，对照 tag-11 **14.70 s/叶**；`dAtanOK` 全节点 true；负控 ≥2；若 tag-10 包络变松导致 γ4 正性不过，如实报并可同叶二分一次；**>7 s 或 dAtanOK 失败即 STOP**。③ **回执 = 消息已送达**（resume 原 QITNPEA agent，脚本/池复用）；快照 `~/c17_backup/lane_snapshots/qitnpea-tag10-probe-w1/`。④ 若 GO，后续 463 个 γ4 叶全量切 tag-10 的投影待实测后再报，不排产。

- **2026-12-03（`qitnpea-112-pilot-w1` 收线：OVER-BAND STOP；413 节点 ERRATA；tag-11 soundness 缺口）**：① **两闸均失败**：零 Lean cover 实测 **4,220 叶**（3,757 rad2 + 463 γ4，0 失败盒；16 个 γ4 叶精确复核差一点、各拆 2 叶）；单叶 γ4 packed **14.70 s**（exact 236.7 s）、rad2 packed 1.17 s ⇒ 全量 landed-sound **31.7 h = 35.8× HOL**、补 tag-11 后最好 **3.18 h = 3.58×**，均超 3× 带（2.66 h）。② **ERRATA**：γ4 值 DAG 实测 **413 节点**/14 tag-11（recon 说 675），「675⇒3.80 s/叶」作废；kink 全盒线性 lmfun 可行（4-cell 切分更差 4,375 叶）。③ **头号缺口**：packed 对 tag 11 无 soundness——`s1TagOK = op≤6 ∨ op=10`（`S1Trace.lean:169`），`pRuleX_sound`（`PackedRuleX.lean:118`）/`pCheckX_nliCheck`（:328）要求 `s1TagOK ∨ op=7`；运行时委派 `evalStep`+`pjWfB` 能过但成不了证书；修法 3 处簿记（`DELIVERY §6.1`），必要不充分。④ 另缺：`sRoot` 对齐未启动；`PackingAuto21.Part01` 不在 seed 池。⑤ 无 Lean patch；快照 134 文件/SHA 133 OK/0 symlink；判词限定 Route A 当前规格，不是数学否证。

- **2026-12-03（用户「1 3 发」→ 发 `mvt-collapse-checker-w1` + `ox-wave0-align-w1`）**：① **`mvt-collapse-checker-w1`**（≤1 Lean）：HOL 式单调端点代入 `collapse(i,side)` 可选新节点 + `collapse_sound`（200–400 行；HOL `m_verifier_main.hl:62`/`recurse.hl:189`；我方 `Jet.g`/`dPB`/`Sem.lean:558-560`）；合成单调例 + 829 真实子盒单叶；负控 1 拒+1 边界；829 单盒有/无 collapse 叶数对照（含 sub3=1.120×）；不做量产/接线；>400 行或 2 轮卡死 STOP。② **`ox-wave0-align-w1`**（≤1 Lean）：QITNPEA `9076aa55d` 的 413 节点 `sRoot` 对齐/`Fcert_eq_target`/CoverTree/assembly 移植到 Ox `gamma4fgcy` atn2 类；RIBCYXU（14-atn2，656 emitter/413 value DAG，21,133 叶）首件；单叶 exact `checkNLI6M` 基线（461 s/叶）+ 可用时 delegating packed terminal 对照；16 叶 pilot 测 marginal，投影 ≤80 CPU·h 才跑全量，否则 STOP 报投影；仅完整 bank 可闭才接线（SORRIED −1）；不假设 2.43 s/叶（432-DAG 锚）；不改陈述/定义。③ **回执 = 消息已送达**（两个 agent 已起）；快照对应目录。④ 运力：subagent 3/5（packed-terminal + 本两条）；Lean 上限 3。

：① **判词**：`nliTskIYOUOBFsharpv2` 已闭，全链标准三、零 sorryAx；U5 闭合（`√8≤2828427124747/10^12`、`2·hminus≤2.46352`、`2hplus=2.6508`）。② **路线**：桥选 (b) 生成式（(a) TM-hull 探针 5.62 s/5.73 GB rc=0 但需 ~400–500 KB halfatn4 `IExpr` + 重打覆盖网；rung-128 旧表示已判死，748 带/403 叶中 172 叶 kernel 假）；`Hl23Fun` 790 行、`Hl23Align` 2,252 行、34 叶（33 新 + `Hl23Leaf2`，campaign 29.3 min/avg 54.9 s，min slack +1.198e-3）、`Hl23Root` 218 行（`PosTree6` + `coversB:=rfl`）。③ **编排者闸**：patch `d7d5b934…` apply-check PASS@`e512975a3`；主池缺 T11Pilot 群（pre-existing）→ copy-only 补 148+37 oleans（0 symlink）；从源重编 Fun/Align/Root/Nli（10.6/30.6/12.7/125.0 s，max 12.80 GB）全 rc=0、0 error；抽叶 Leaf0/Leaf33 rc=0（64.0/73.5 s，11.21 GB）；亲跑 `#print axioms` 三条全标准三、零 sorryAx。④ **记账**：SORRIED 368、文件桩 365（Nli 340+25）、top stubs 41（36 rest+3 Tsk+2 Ids）；atlas `365+3=368`、`496=324+172` `--check` PASS，TSV 365 行。⑤ **池遗留**：T11Pilot 群 olean 需在主池重建（本轮 copy-only 已补）；不涉及源码/陈述。

：① **叶/覆盖**：3,757 = 3,736 float + 21 refined；与 g4 交叉复核 452 pass + 16 fail → 32 children（21 rad2 + 11 g4），16 parents + 32 children 与 tag-10 逐字节同盒；0 失败/0 二分；92 节点/叶、tags≤5；4,220 盒精确铺满、0 问题，final cover 4,270 叶。② **成本**：1.7767 h wall / 2.1549 CPU·h，max RSS 7.38 GB，marginal 1.389 s/叶；3,759 探针全 `[propext]`、0 sorryAx；min slack 1.84e-5。③ **ERRATA 落实**：`pCheckX` 标 rule-layer；单叶 exact 终端 13.17 s/7.15 GB（标准三，未量产）；全 exact ≈79 CPU·h ≈89× HOL；合并 rule-layer 成本 3.0241 h。④ **无 patch**（快照资产 1,038 文件/SHA 1,037/0 symlink，主仓 tracked 零改动）；payload 等 packed-terminal 后统一重发/接线。⑤ **下一步**：`qitnpea-packed-terminal-w1`（在飞，g4 半边）GO 后，把 rad2 半边也用 `pCheckXTerm` 重发，再 4,270-leaf CoverTree + `nliRestQITNPEA1_1_2` 接线（SORRIED −1）。

：① **表示 GO**：Variant A（`CertA 6`）在 n1_i30 k=4 最坏盒把 H11 宽度 **181.58→0.2822（643×）**、H44 **193.85→0.2007（966×）**；slack +0.8968/+0.0947；packed jet 不可判。② **Lean 数据级**：`tmCheckA slotCert=true` 5.10 s/5.75 GB，2 负控拒，axioms `[propext]`，零 sorryAx。③ **卡点**：`ValidA.h_mem` 的全箱 ∂⁴F sound 包络未决（自然区间 ±1.5e5=3e4×；TM-2/4 在导数级抵消处余项爆；kit `e` 撞 `inv` 守卫）；判据 max|∂⁴F| ≲29（≈6× 真值）未达 ⇒ **机器缺口，不是数学否决**。④ **边界**：单槽单盒不外推（其余 255 盒/107 债无依据）；`ValidA` 未建 ⇒ 不减 SORRIED、不接 bank、不改陈述；`patch.diff=NONE`；快照 44 文件/SHA 43/43/0 symlink，主仓 clean。⑤ **下一步（未发）**：∂⁴F sound 包络生成器（≤29）→ `ValidA` 槽量产 → 再谈 Ox 107。

：① **依据**：`qitnpea-align-assembly-w1` 已闭 413 节点对齐/桥/装配骨架（`9076aa55d`），并 source-check 证明 `pCheckX` 只是 rule-layer（不能证叶正性）；sound 终端 `checkNLI6M` 461 s/叶 ⇒ 512 g4 叶 ≈66 CPU·h（OVER）；唯一在带路径 = packed-terminal `pCheckXTerm := pCheckNodesX && dSlackOk wp (pFoldXWith … root)` + `coversJet`/`slackN_margin`（≈150–250 行，~8 s/叶 ≈1.2 h）。② **范围**：Phase 0 确认 transfer 签名/可证性；Phase 1 单叶 L0000 packed 终端对照 exact `L0000CheckM`（>15 s 或证不出即 STOP，不回落 exact）；Phase 2 共享 prelude 重发 512 g4 叶（target ≤1.5 h，>2.5 h 或 >5% 失败 STOP，两次生成逐字节）；Phase 3 513-leaf `CoverTree` + `g4_half : ∀ x, stmtBox x → γ4/2>0.0057`；**不接线 Nli.lean**（rad2 半边在飞，合并接口写 DELIVERY）。③ **纪律**：≤1 Lean、主仓 tracked 零改动、只新增文件、不改陈述/定义、负控 1 拒 + 1 边界、快照 0 symlink。④ 回执 = 消息已送达；快照 `~/c17_backup/lane_snapshots/qitnpea-packed-terminal-w1/`。⑤ 运力：subagent 4/5（rad2 + IYOUOBF + Ox + 本车道）、Lean 上限 3。

：① **对齐/桥闭**：413 节点 `sRoot` 对齐 + `chain→gamma4fgcy` 桥完成；`hfoldPS` 一步 `rfl`（11.7 s/6.1 GB，替代 ~2.5 MB 链）；`Fcert_eq_target` 965 行 `ring_nf`（14.8 s）。② **单叶端到端**：`checkNLI6M preC L0000Cert (57/5000)=true` **461 s/11.18 GB**；`L0000LocalBank : γ4/2>0.0057`；负控拒。③ **装配骨架**：`CoverTree`/`covers_point`/`assembly_stmt`/`assembly_bank` + 513 箱 inventory 内核核过。④ **编排者闸**：8 模块岛编全 rc=0（max 11.18 GB）；10 条关键定理独立探针标准三、零 sorryAx；新增 4,006 行全在 `TaylorCert/`，根面未动；SORRIED 不变。⑤ **ERRATA（重大）**：tag-10 fleet 的 `pCheckX=true` 只是 **rule-layer**（`PackedRuleX.lean:80-87`/`NliKit.lean:149-155` 无 root slack/term），**不能证叶正性**；此前「2.51 h = 2.83× 在带」作废，sound 终端 `checkNLI6M` 461 s/叶 ⇒ 512 g4 叶 ≈66 CPU·h（≈74× HOL）；packed-terminal `pCheckXTerm`（~150–250 行 + 共享 prelude 重发，~8 s/叶 ≈1.2 h）是唯一在带路径，待实现。已同步 rad2 在飞车道，要求交付如实标 rule-layer 并抽 1 叶测 exact。⑥ **剩余**：512 g4 叶 + rad2 半边 + 513-leaf `CoverTree` 实例（机械）。

：① **交付**：221 叶 B 形量产 **221/221 rc=0**，10,071.7 s（2.80 h）、45.57 s/叶；**194,389 行 = 0.250×**（旧 777,090）、olean **377.1 MB = 0.474×**；声明 221/221 零 diff。B 层共享 DAG 实测同 case **−410 行/叶**（879 vs 1,289），kill 阈值 ≥150 行；`Wt1LitCheck` 只加法 1,031→1,496（负臂/端点/跨零 hull），8 负控 + 6 B 负控。② **编排者独立闸**：patch sha `d10fa9b8…` apply-check PASS@`218f13a55`；`Wt1LitCheck` 岛编 rc=0（14.07 s/5.90 GB）、`Wt1SharedDag` rc=0（6.66 s/5.78 GB）；8 soundness 引理 + zero/one 抽叶独立重编全标准三、零 sorryAx；verify-manifest 221/0 bad、4 叶样本再生成逐字节；根面 `Final.lean`/`Nli.lean` 未动、无闭包消费者。③ **记账**：SORRIED 不变（369）；`Wt1LitCheck` 既有 5 条 soundness 未改。④ **纪律观察**：车道中途曾在主仓 tracked 写文件（Wt1LitCheck/Wt1SharedDag/wt1emit 脚本），已被叫停并回到「快照 + patch」，本轮落地全部由编排者 apply；后续车道继续按此执行。

- **2026-12-03（用户「Wt1 正式启动」→ 发 `wt1-litcheck-rollout-w1`）**：① **范围**：A 层 litcheck 量产——把 `lean/scripts/wt1emit/` 的生成器改为数据记录形式，重发全部 221 个 `W1DC_*.lean`（777,090 行；pilot 基线 0.368× 行、1.076× wall），声明逐字节不变；B 层共享 DAG 不批不做。② **必做**：Phase 0 审计 221 叶的 pos/neg/cross 臂与 lkB 端点（pilot 缺口），只允许加法扩展 `Wt1LitCheck`（改既有 API 走 DEF-FIX，本车道不做）；Phase 1 单叶声明逐字节 + rc=0；Phase 2 全量串行编译，任一 mismatch 即 STOP 回滚；Phase 3 更新 manifest/README、`check_wt1_generated.py`、assembly 岛编、顶层 axioms 标准三。③ **回执 = 消息已送达**（agent 已起，异步）；快照 `~/c17_backup/lane_snapshots/wt1-litcheck-rollout-w1/`。④ **用户追加 B 层（2026-12-03「把共享 DAG 做了」）**：范围加入 Phase 1b 原型（同 case 2 叶，新 tracked 共享模块，只加法，每叶再省 ≥150 行才 GO）；实测同 case 两叶（15866_LRR vs 15866_LRLRRL）从 §1 起 diff 2,147 行 ⇒ 证书盒相关，B 只能共享装配骨架，现实 300–400 行/叶、总量 ~200k–215k（0.26–0.28×），不是塌缩；B GO 则量产直接发射最终形式，NO-GO 回落 A-only 不阻塞。⑤ 运力：subagent 4/5（C549 + QITNPEA + Ox + wt1-rollout）、Lean 上限 3。




- **2026-12-03（`wt1-litcheck-pilot-w1` 收线：GO；模块落库）**：① **判词 GO**：pilot 叶 1,289 行 vs landed 3,506 = 0.368×，olean 0.536×，wall 39.45 s vs 36.65 s = 1.076×（kill 48.2 s PASS），RSS 1.28×；221 叶外推 ~285k 行、~406 MiB、~2.42 h（1.22×）。② **落库**：`lean/Kepler/Text/TaylorCert/Wt1LitCheck.lean` 1,031 行（原 1,053 行剥 22 条 `#print axioms` 探针；重编后 `sqrtCheck_sound`/`constCheck_sound`/`armCheck_sound`/`matanCheck_sound`/`dltCheck_sound` 独立探针全 `[propext, Classical.choice, Quot.sound]`、零 sorryAx；无 null/新公理；负控 6 条在快照）。③ **缺口**：`lkB` 负/零端点臂、cross-zero 叶、neg/cross hull 未测；Dlt 固定 2^-200 网格；B 层共享 DAG 未做、需用户另批。④ **设计教训入档**：tagged `LitData` 单一 match 会炸 4M heartbeats；struct literal 花括号不能跨行；禁 `rw` 复合 dSqrt/dMatanTightW 模式。⑤ 快照 25 文件/SHA 25 OK/0 symlink；主仓 tracked 仅本模块 + pq。