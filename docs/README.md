# docs/ — 文档地图

> 规则：**账本层 / 战役与规范层 / 历史归档层** 三层分离。所有实时数字唯一出处为
> [`priority-queue.md`](priority-queue.md)；历史归档只增不改，纠错加 `ERRATA`。
> 根级现行入口：[`AGENTS.md`](../AGENTS.md)（现行宪法）、[`DECISIONS.md`](../DECISIONS.md)（Active ADRs + 历史日志）、[`README.zh.md`](../README.zh.md)。

## 1. 实时账本与验收基线

- **[`priority-queue.md`](priority-queue.md)** — **★ CANONICAL 唯一实时运营账本**：
  文件头实时指标、里程碑表（§0）、在飞车道（§1）、排队与工单（§2–§6）、近期日志（§8）。
- **[`polishing-roadmap.md`](polishing-roadmap.md)** — **★ 后标准三打磨与长期发布路线图（Stages 1–5）**。
- **[`submission-readiness.md`](submission-readiness.md)** — **★ 公开 Lean 评测/提交平台调研与就绪度清单**（SAIR Mathathon P15 / `lean-eval` / `Prove2Me` / `Left to Solve` / `Sphere-Packing-Lean`）。
- [`trust-base.md`](trust-base.md) / [`trust-base.tsv`](trust-base.tsv) — 过渡态 585 `native_decide` 信任基座清单与校验（现正通过 `ProdCert` 逐族清零）。
- [`statement-fidelity.md`](statement-fidelity.md) — 与 Flyspeck `the_kepler_conjecture` 逐条陈述对照（顶层外部桥见 `lean/Kepler/DensityBridge.lean`）。
- [`statement-fix-proposals.md`](statement-fix-proposals.md) — SF 通道提案账本（**不可移动**，`auto_gate.sh` 按路径读取）；章程在 [`def-fix-charters/`](def-fix-charters/)。
- [`e2e-reachability-map.md`](e2e-reachability-map.md) / [`e2e-reachability-map.tsv`](e2e-reachability-map.tsv) — 仪器可达性基线与指标口径（配合 `sorry-census.tsv`、`nli-debt-atlas.tsv`）。
- [`handoff-2026-12-09.md`](handoff-2026-12-09.md) — 最新交接快照（更早 12 份交接档已归入 [`history/handoffs/`](history/handoffs/)）。

## 2. 战役活路线（LIVE）

- **[`nli-algorithm-playbook.md`](nli-algorithm-playbook.md)** — **★ 新 NLI 车道开工前必读**：
  30 秒算法选型决策树、十大武器库（`BernPoly` / `Has1` / `K2T` / L4 等）、代码/olean 瘦身 5 条铁律与反模式。
- **[`nli-checker-inventory.md`](nli-checker-inventory.md)** — **★ NLI Checker 总账与「黄金 4 件套」**：
  `ACTIVE` 官方 4 件套、`FROZEN LEGACY` 冻结名单（护住 16+ GB `.olean`）与 199 个已归档死试验模块。
- [`nli-campaign.md`](nli-campaign.md) — NLI 族级路线、负结果索引与公共工具。
- [`nli-recost-2026-12-10.md`](nli-recost-2026-12-10.md) / [`nli-recost-2026-12-10.tsv`](nli-recost-2026-12-10.tsv) — 2026-12-10 全量开放 NLI `sorry` 耗时普查与优化杠杆。
- [`nli-ox.md`](nli-ox.md) — Ox 103 债专题路线与实测成本。
- [`t11-campaign.md`](t11-campaign.md) — T11 战役路线与分诊。
- [`lp-campaign.md`](lp-campaign.md) — `hLP` 战役专题（42,889 bound + 189 infeas、`LpGeoCore`、`ModelSatR`、`M25`）。

## 3. 工程规范、代码地图与参考

- **[`text-hol-index.md`](text-hol-index.md)** / [`text-hol-index.tsv`](text-hol-index.tsv) — **★ GENERATED**（`python3 scripts/gen_text_hol_index.py`）：
  `Kepler.TextCapstone` 全部 `Kepler.Text.*` 模块 ↔ HOL Light `.hl` 双向映射、`T0/T1/T2/T3` 爆炸层级与目录铁律。
- [`architecture.md`](architecture.md) — 证书格式、流水线与信任模型总览。
- [`tools.md`](tools.md) — 验收与编译工具手册（单模块受护编译、岛协议、`AxiomAudit.lean`、precompile）。
- [`pitfall-register.md`](pitfall-register.md) — 完整高频雷区登记册（`AGENTS.md` §7 的全文出处）。
- [`MIGRATION-436.md`](MIGRATION-436.md) — Lean 4.36 Text 池迁移与 2026-11-28 重构记录（`.lake-436/` 存档说明）。
- [`compile-speed.md`](compile-speed.md) — 编译耗时与 precompile 实测台账。
- [`hol-float-vs-exact.md`](hol-float-vs-exact.md) / [`hol-parity-gate.md`](hol-parity-gate.md) — HOL 浮点区间 soundness 解析与性能对齐参考。
- [`fill-worker-playbook.md`](fill-worker-playbook.md) / [`lane-brief-template.md`](lane-brief-template.md) — 工人车道操作手册与工单模板。
- [`module-map.md`](module-map.md) / [`kepler-paper-review-zh.md`](kepler-paper-review-zh.md) — 蓝皮书章节映射与 2017 论文对照。

## 4. 历史与归档（只读，不是当前状态）

- [`history/`](history/) — 按月车道归档（`lanes-2026-11.md` / `lanes-2026-12.md`）与历史交接档（[`history/handoffs/`](history/handoffs/)）。
- [`archive/root/`](archive/root/) — 退役根文档（`PLAN-2026-10-10.md`、`STATUS.md`、`HANDOFF.md`、`DEBT.md`）。
- [`archive/strategy/`](archive/strategy/) — 2026-11 月战略讨论稿（原 `strategy/`）。
- [`archive/campaigns/`](archive/campaigns/) — 已完结战役或被替代方案（`nli-829-hessian.md`、`wt1-campaign.md`、`wrapup-plan.md`、`taylor-cert-layer.md`、`trust585-kernelization-report.md`）。
- [`archive/snapshots/`](archive/snapshots/) — 历史一次性快照与侦察报告；[`archive/scouts/`](archive/scouts/)、[`archive/lane-archives/`](archive/lane-archives/)、[`wrapup/`](wrapup/)。
