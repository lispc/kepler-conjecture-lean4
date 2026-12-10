# docs/ — 文档地图

> 规则：**当前 / 历史 / 归档** 三层分离。当前状态只有一个出处（`priority-queue.md`），
> 历史只搬不删，归档件是只读证词。路径一律用仓库根相对路径。
> 指标不手抄：数字要么带 commit + 日期实测，要么标 stale。
> 主要 LIVE 文档在文件头用 blockquote 标识 `LIVE` / `SNAPSHOT` / `GENERATED` /
> `CANONICAL`，并写明唯一出处或生成命令。

## 1. 当前状态与下一步

- **[`priority-queue.md`](priority-queue.md)** — **CANONICAL** 唯一 operational 账本：
  文件头实时指标（数字唯一出处）、里程碑对表（§0）、在飞车道（§1）、排队与工单
  （§2–§6）、最近日志窗口（§8）。完成/暂停车道行按月迁至
  [`history/lanes-2026-11.md`](history/lanes-2026-11.md) /
  [`history/lanes-2026-12.md`](history/lanes-2026-12.md)；更早日志窗口见 §4 历史区。
- **[`handoff-2026-12-09.md`](handoff-2026-12-09.md)** — **最新交接**（2026-12-09）：
  **结构杠杆总爆发**——`8293089898`（736 h）与 `WKGUESBsym`（374.7 h）两座巨债清零、
  全库普查 352 open 债 17,298 h → 3,886 h（0.63× HOL，102 条 ≥10×）、
  Ox 106 整族脱红（0.90–1.05× PARITY）、5 条杠杆实战验证、hLP 可能快路（5–8 h vs 280 h）、
  磁盘 ENOSPC 处置与 5 条新雷区；数字以 pq 为准。
  上一棒 [`handoff-2026-12-08.md`](handoff-2026-12-08.md)（2026-12-08；LP117 证书落库、
  Box B 9/9 就绪、triple 33 平坦乘数债级打破、γ23 双探针、mega accessor、PR-87/88）
  与更旧 handoff 见 §4 历史区。
- **[`nli-algorithm-playbook.md`](nli-algorithm-playbook.md)** — **★ LIVE PLAYBOOK（2026-12-10，所有新 NLI 车道开工前必读）**：
  什么类型的多项式/超越不等式用什么算法做——30 秒选型决策树、十大武器库（含 `BernPoly.lean`
  多元整数 Bernstein、`Has1DeltaZ`、`C549/C257` 单 `dih`、Route B 条件单调、`HAS1-SLAB`、
  L4 Schläfli+Padé、`TSKXLL` 6D→2D、`OxIsland`/K2T）、代码/olean 瘦身 5 条铁律与反模式速查。
- **[`nli-checker-inventory.md`](nli-checker-inventory.md)** — **★ LIVE（2026-12-10，NLI Checker 引擎总账与「黄金 4 件套」）**：
  明确 4 套官方活跃引擎（`BernPoly` / `K2T` / `Has1` / 紧凑 `OxIsland`）、历史活引擎冻结名单
  （`Interval` / `CertTM` / `Wt0JetKit` / `Packed*` 旧版）与已归档的 199 个死试验模块（含整套 `Hess829`）。
- [`nli-campaign.md`](nli-campaign.md) — **LIVE** nli* 非线性债族级路线导航
  （当前路线表、已验证负结果/不要重复路线、公共工具、下一道闸、证据索引；
  实时数字只引用 pq；2026-12-03 重组前全文见 §4 历史区）。
- [`nli-recost-2026-12-10.md`](nli-recost-2026-12-10.md) / [`nli-recost-2026-12-10.tsv`](nli-recost-2026-12-10.tsv) —
  **2026-12-10 全量 NLI `sorry` 耗时普查与重估**（309 条开放 NLI 桩实测标定、最大头批与 6 项优化杠杆）。
- [`nli-829-hessian.md`](nli-829-hessian.md) — **829 专题总览**：数学命题、
  M4 结构化稀疏 Hessian、全 333 箱扫描、Lean soundness、内核降本 A/B、
  当前 Dyadic 生产链、负结果与剩余根桥/量产缺口（2026-12-04）。
- [`hol-float-vs-exact.md`](hol-float-vs-exact.md) — **技术说明（2026-12-07）**：
  HOL Flyspeck 的浮点区间为什么 sound（形式侧全在 `:real`、浮点=base-200 截断浮点
  （LCF 规则+预证定理表+`arith_cache`，非硬件指令；2026-12-07 per issue#4 修订）、
  运行时被已证引理背书）、
  我方精确有理 kernel 重查贵几十倍的代价拆解、三条追平路线与 §7.3 接口（`file:line` 证据索引）。
- [`nli-ox.md`](nli-ox.md) — **Ox 专题**：107 γ4 子债 + 42 rest/Tsk、
  RIBCYXU 9 析取/aware、WKGUESB、值 DAG/S2a/x-space/m_taylor 路线、
  成本与 ERRATA（2026-12-04）。
- [`lp-campaign.md`](lp-campaign.md) — **LIVE LP 战役专题**（2026-12-05）：
  `hLP`/42,889 bound + 189 infeasible、checker/pin/叶装配/`LPCoverBridge`/
  `LpGeoCore`、88.133 CPU·h 实测账本、2 BLOCKED、LP117 边界；
  实时数字以 pq 为准。
- [`t11-campaign.md`](t11-campaign.md) — **LIVE T11 战役专题**（2026-12-06）：
  75 条 T11（35 `7550003505` triple + 40 直挂）、HOL 叶数/单叶基线、
  **`2_2_2` 定案（12.6×/A2 1.41× 均作废；sound m_taylor 10.4–18×；PARK）**、
  已验证负结果、Batch A/B/C 与证据索引；实时数字以 pq 为准。
- [`taylor-cert-layer.md`](taylor-cert-layer.md) — **近期重点：证书携带
  Hessian/Taylor model 层**（Variant A 仿射 + 全箱 Hessian 第一实例；章程 v2，
  2026-12-02 用户定调）。
- **债在哪**：`priority-queue.md` 文件头（唯一出处，此处不抄数字）+
  [`trust-base.md`](trust-base.md)（信任基座依据与逐类对照）+
  [`e2e-reachability-map.md`](e2e-reachability-map.md)（逐基线 SORRIED/AXIOM 清单）+
  机读台账 [`nli-debt-atlas.tsv`](nli-debt-atlas.tsv)（§4，由脚本生成）。
- [`DECISIONS.md`](../DECISIONS.md) — 用户裁决与长期政策（根级唯一 current 文档）。
- [`PLAN.md`](../PLAN.md) — 项目目标、锁定决策、阶段定义（**2026-10-10 计划快照，
  不是当前状态**）。

## 2. 数学路线与技术设计

- [`architecture.md`](architecture.md) — 证书格式、流水线、信任模型；含
  「书版叙事与形式化结构的稳定差异」节（星=扇+hypermap、4π−20sol0、Voronoi 正确形）。
- [`statement-fidelity.md`](statement-fidelity.md) — 与 Flyspeck
  `the_kepler_conjecture` 的逐条对照 + 定理范围说明（只证密度上界；
  FCC/HCP 取等不在当前陈述中）。
- [`text-hol-index.md`](text-hol-index.md) / [`text-hol-index.tsv`](text-hol-index.tsv) —
  **GENERATED（2026-12-10，`python3 scripts/gen_text_hol_index.py`）**：
  `Kepler.TextCapstone` 闭包内全部 798 个 `Kepler.Text.*` 模块 ↔ HOL Light `.hl` 双向映射、
  超大文件清单、`T0/T1/T2/T3` 下游 NLI/LP 编译爆炸层级与新增代码目录铁律。
- [`module-map.md`](module-map.md) / [`local-manifest.md`](local-manifest.md) /
  [`packing-manifest.md`](packing-manifest.md) — 章节 → 模块映射与移植清单
  （勾选表为写作时点快照；现役进度以 pq 为准）。
- [`phase6-spine.md`](phase6-spine.md) — 装配脊柱设计与 M5′ 历史路线。
- [`nli-hol-upgrade.md`](nli-hol-upgrade.md) — **HOL NLI 整体复核与提升（活文档，
  2026-11-29 起）**：复刻数学/算法/覆盖、不复刻 LCF 证明物化；R1 checker 架构、
  P0–P4 阶段、风险与决策日志（数字仍以 pq 为准）。
- [`wt1-campaign.md`](wt1-campaign.md) — **wt1 战役档案**（`nliCell3QZECFICwt1`
  已关闭：四层形态、R0–R12 历程、PARITY、勘误与复用清单；2026-11-26）。
- [`certshard-code-shape.md`](certshard-code-shape.md) — CertShards 重片同语义
  代码写法（2026-11-21；全部 DEF-FIX 候选，未施工；含负结果清单）。
- [`shard-math-roadmap.md`](shard-math-roadmap.md) — 编译量压缩路线（数学/算法层）；
  含「不要再试」清单（2026-11-21）。
- [`compile-speed.md`](compile-speed.md) — **编译速度活文档**：现状、族级成本、
  优化与实验台账（precompile 口径、Track A/B、Design P 等；实时数字见文内实测标注）。
- [`hol-parity-gate.md`](hol-parity-gate.md) — HOL 原版性能对齐章程与 PARITY CARD
  模板（AGENTS §7.3）。
- [`kepler-paper-review-zh.md`](kepler-paper-review-zh.md) — **零 Lean 论文对照（2026-12-05）**：
  2017 Forum Math. Pi 的 Flyspeck 论文中文摘要要点 + 按 `lean/Kepler` 顶层模块族的
  「得/失/未来启发」+ 5 条优先级建议（实时状态仍以 pq 为准）。
- 战略讨论稿（`strategy/`，历史前提被后续实测修正处以 pq 为准）：
  [`../strategy/nli-next-phase-20261123b.md`](../strategy/nli-next-phase-20261123b.md)、
  [`../strategy/nli-strategy-20261123.md`](../strategy/nli-strategy-20261123.md)、
  [`../strategy/nil-math-20261118-glm53.md`](../strategy/nil-math-20261118-glm53.md)、
  [`../strategy/trust585-pruned-kernelization-20261120.md`](../strategy/trust585-pruned-kernelization-20261120.md)。

## 3. 验收工具与复现

- **[`tools.md`](tools.md)** — 工具总入口：当前 NLI/Text 源图、HOL 单根 instrument、
  受 guard 的单模块编译与复制式岛、`#print axioms`、precompile/dylib、trust manifest、
  检索/补丁/哈希工具，以及已停止 olean 恢复链的交接位置。
- [`MIGRATION-436.md`](MIGRATION-436.md) — **Lean 4.36 迁移报告（2026-11-27）**：
  4.36 世界（Text 锥 885/885 oleans、`textCapstone` 标准三）现整体存档于
  `.lake-436`；默认工具链 2026-12-01 起为 4.32.2（见 pq 文件头与 AGENTS §1）。
- [`lean-4.36-pin.md`](lean-4.36-pin.md) — 4.36 依赖 pin 记录。
- [`wrapup-plan.md`](wrapup-plan.md) — 收工步骤规划（方向已批；条件 capstone +
  跨系统组合 + 义务 manifest）。
- [`wrapup/`](wrapup/) — 收工接口与复现件：
  [`INTERFACES-LP.md`](wrapup/INTERFACES-LP.md)、
  [`INTERFACES-NLI.md`](wrapup/INTERFACES-NLI.md)、
  [`REPRODUCE.md`](wrapup/REPRODUCE.md)（复现指南）、
  [`TEXT-ONLY-BUDGET.md`](wrapup/TEXT-ONLY-BUDGET.md)、
  [`TOP-KERNEL-106.tsv`](wrapup/TOP-KERNEL-106.tsv)。
- [`fill-worker-playbook.md`](fill-worker-playbook.md) — 工人纪律、闸规则、雷区表；
  [`pitfall-register.md`](pitfall-register.md) — 雷区登记册全文（§7.1 的出处）。
- [`lane-brief-template.md`](lane-brief-template.md) — 工单模板（§0 硬约束逐字复制）。
- [`../lean/scripts/auto_gate.sh`](../lean/scripts/auto_gate.sh) — 五道机械闸；
  SF 闸按路径读 `statement-fix-proposals.md`，**不要移动该文件**。
- [`statement-fix-proposals.md`](statement-fix-proposals.md) — SF 通道提案账本
  （顶部有编号索引；体量大、拆分延后；行数不在此登记，以文件实测为准）。
- [`def-fix-charters/`](def-fix-charters/) — DEF-FIX 执行章程。
- [`e2e-reachability-map.md`](e2e-reachability-map.md) — cone 可达图 + 指标定义 +
  历史基线叙事；[`global-reachability-map.md`](global-reachability-map.md) —
  union 多根快照；[`e2e-tree-visualization.md`](e2e-tree-visualization.md) —
  树页面数据口径与重建。
- [`trust585-kernelization-report.md`](trust585-kernelization-report.md) —
  585 信任基座 kernel 化评估（自包含评审文档；现行裁决 = 不拉进内核重放，见 AGENTS §1）。

## 4. 机读数据、历史与归档

### 机读数据（GENERATED；勿手改，按文件头命令重新生成）

- [`nli-debt-atlas.tsv`](nli-debt-atlas.tsv) — NLI `:= sorry` 桩机读台账；由
  `python3 scripts/nli_debt_atlas.py` 生成，`--check` 自检 open 数 + 3 = pq 文件头
  SORRIED，不一致拒写；`--include-closed` 出具名件全表。
- [`nli-obligation-nodes.tsv`](nli-obligation-nodes.tsv) /
  [`nli-obligation-edges.tsv`](nli-obligation-edges.tsv) — 义务归约与复用图；由
  `python3 scripts/nli_obligation_graph.py` 生成。
- [`sorry-census.tsv`](sorry-census.tsv) — 全树 sorry 普查（`scripts/sorry_census.py`）。
- [`trust-base.tsv`](trust-base.tsv) — 585 条 native 公理清单（`scripts/trust_manifest.py`）。
- [`e2e-reachability-map.tsv`](e2e-reachability-map.tsv) — 可达图仪器原样输出
  （基线口径见 [`e2e-reachability-map.md`](e2e-reachability-map.md)）。
- 带日期的机读报告（SNAPSHOT）：[`obligations.tsv`](obligations.tsv)（2026-11-27
  DRAFT，stale）、[`certificate-asset-inventory-2026-12-01.md`](certificate-asset-inventory-2026-12-01.md)
  （+.tsv）、[`nli-original-proof-retriage-2026-12-01.md`](nli-original-proof-retriage-2026-12-01.md)
  （+.tsv）、[`nli-obligation-symmetry-2026-12-01.md`](nli-obligation-symmetry-2026-12-01.md)
  （+.tsv）、[`nli-5735387903-double-bridge-2026-12-01.md`](nli-5735387903-double-bridge-2026-12-01.md)。
- [`nli-hol-arch-gaps.md`](nli-hol-arch-gaps.md) — **SNAPSHOT（2026-12-04）**：剩余
  367 NLI 债逐族补细 HOL 考古（WKGUESB/IYOUOBF/T11 40 直挂/rest 35/TerminalV11/
  LP117+hLP）× Lean 缺口矩阵（36 项）× 缺失模块 **P0/P1/P2**（21 项）；
  机读 TSV 与复跑脚本在快照 `nli-hol-arch-gaps-w1/`。

### 历史（只增不改；纠正加 ERRATA）

- [`history/`](history/)：
  [`changelog-archive-4.md`](history/changelog-archive-4.md)（§8 最近窗口之外的
  438 条，2026-12-03 迁出）、
  [`changelog-archive-3.md`](history/changelog-archive-3.md)（2026-11-26 迁出 328 条）、
  [`changelog-archive-2.md`](history/changelog-archive-2.md)（续306–989）、
  [`changelog-archive.md`](history/changelog-archive.md)（续1–344）、
  [`lanes-2026-11.md`](history/lanes-2026-11.md) / [`lanes-2026-12.md`](history/lanes-2026-12.md)
  （pq §1 迁出的完成/暂停车道行）、
  [`lanes-landed.md`](history/lanes-landed.md)（已落库车道总表，停更不再追加）、
  [`priority-queue-inflight-2026-11-26.md`](history/priority-queue-inflight-2026-11-26.md)、
  [`nli-six-lanes-2026-11-18.md`](history/nli-six-lanes-2026-11-18.md)、
  [`nkezbfc-final-2026-11-10.md`](history/nkezbfc-final-2026-11-10.md)、
  [`nli-campaign-2026-12-03-pre-reorg.md`](history/nli-campaign-2026-12-03-pre-reorg.md)
  （nli-campaign 2026-12-03 重组前全文，含旧 §1.1–§1.32、wt0/QITNPEA 战役与执行卡）。
- 旧 handoff（换 agent 交接的历史快照，数字按历史读）：
  [`handoff-2026-11-26.md`](handoff-2026-11-26.md)、
  [`handoff-2026-11-20.md`](handoff-2026-11-20.md)、
  [`handoff-2026-11-18.md`](handoff-2026-11-18.md)、
  [`handoff-2026-11-17.md`](handoff-2026-11-17.md)、
  [`handoff-2026-11-16.md`](handoff-2026-11-16.md)、
  [`handoff-2026-11-14.md`](handoff-2026-11-14.md)（OCBICBY 移交）、
  [`handoff-2026-11-13.md`](handoff-2026-11-13.md)、
  [`handoff-2026-11-12.md`](handoff-2026-11-12.md)、
  [`handoff-2026-11-06.md`](handoff-2026-11-06.md)（裁决/死路/环境坑正本，§0 现状表仍被引用）。

### 归档（只读证词；内部旧链接不回溯修复）

- [`archive/README.md`](archive/README.md) — 归档索引：仍被当前文档引用的
  scout / runbook 一页。
- `archive/scouts/` / `archive/handoffs/` / `archive/projects/` /
  [`archive/lane-archives/`](archive/lane-archives/README.md) — 只读。
  **`hf-proof-map.md` 已于 2026-12-03 退役归档**：全文在
  [`archive/lane-archives/hf-proof-map.md`](archive/lane-archives/hf-proof-map.md)
  （同目录附 `hf-proof-map-EVIDENCE.md`），原路径
  [`hf-proof-map.md`](hf-proof-map.md) 为 ARCHIVED 跳转页；当前证明主线叙事由
  [`architecture.md`](architecture.md) + [`nli-campaign.md`](nli-campaign.md) 承担。
- `archive/root/` — `STATUS.md` / `HANDOFF.md` / `DEBT.md` 的根级历史副本，
  冻结于 2026-10-23。
- 2026-11-18 重组前 pq 全文：
  [`archive/priority-queue-2026-11-18-pre-nli-math.md`](archive/priority-queue-2026-11-18-pre-nli-math.md)；
  更早队列/战术/J 战役表：
  [`archive/priority-queue-legacy-2026-10.md`](archive/priority-queue-legacy-2026-10.md)。
- [`scouts/`](scouts/) — 只剩**机器可读数据表**（14 个 TSV，见其 README）；
  侦察报告已全部归档。
- [`assets/`](assets/) — 产物、探针日志、草稿（不在文档索引内逐件登记）。

## 维护规则（三条）

1. **一笔落库 = 一条日志**：只在 `priority-queue.md` §8 追加（新→旧）；§8 超过窗口
   （当前约 20 条）时机械迁入 `history/` 或带日期的 `archive/` 快照，原文不改。
   2026-12-03 迁出窗口在 `history/changelog-archive-4.md`；更早依次见
   `history/changelog-archive-3.md`、`history/changelog-archive-2.md`、
   `history/changelog-archive.md`。
2. **数字只引用不抄**：同一指标不允许多个文档各写一份；引用时带
   `（实测 <commit>，<日期>）` 或标 `stale`。
3. **历史只搬不删**：`archive/` 与 `history/` 只增不改；需要纠正时加 `ERRATA` 行，
   不覆写原文。
