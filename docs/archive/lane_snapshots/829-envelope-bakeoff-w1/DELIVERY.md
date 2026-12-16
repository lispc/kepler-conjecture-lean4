# DELIVERY — `829-envelope-bakeoff-w1`（E2 包络烘焙赛）

> 车道：`829-envelope-bakeoff-w1`（2026-12-04 编排者按用户「只发e2」派发；
> E1 未发、未做）。零 Lean / 零 lake / 零 `native_decide` / 零新公理类；
> 主仓 tracked 零改动；工作区 `/tmp/829-envelope-bakeoff-w1/`；快照
> `~/c17_backup/lane_snapshots/829-envelope-bakeoff-w1/`（0 symlink）。
> 判据跑前定格在 `EXPERIMENT_CARD.md` §5；本车道的全部数字是 **NUMERICAL_ONLY**
> 研究引擎实测与 `PROJECTION`，不是 Lean 证书/已实现成本。

## §0 判词一览

| variant | ε_H（叶 median，4 探针） | ops/叶 | 叶数 vs A0 | 判词 |
|---|---|---|---|---|
| A0 Taylor-2（基线） | 13.86 / 10.19 / 8.95 / 9.36 | 1.00 | 1,431 | 基线 |
| A1 极大点中心 | 2.22–4.81（过） | 1.31× 子普查（过） | **20.1× / 42.6× / ≥30.1×CAP / 3.25×** | **NO-GO** |
| A2 Bernstein-2 | **12.79 / 9.76 / 8.66 / 9.36（过）** | 整叶口径 **1.22× 中央**（1.22–1.88 敏感带，UNVERIFIED）/ 子普查 2.95×（不过） | 探针 **−3.15%**；全 333 aware **−1.02%** | **per-leaf GO-CONDITIONAL；总量 1.208× ⇒ 不建议发射** |
| A3 Chebyshev-2 | 13.88（sub0 FAIL）/ 10.19 / 8.95 / 9.36 | 1.01×（过） | −0.07%（无收益） | **NO-GO** |
| A2o4 Bernstein-4 | 同 A2 | 整叶 3.41× / 子普查 22.4× | = A2 | **NO-GO** |

一句话：**A2 是唯一 ε_H 全过的包络，但收益只有 −3.15%（探针）/ 全 333 aware −1.02%，
每叶 +22%（整叶口径）⇒ 总量 1.21× 不省；A1/A3/A2o4 明确 NO-GO。E2 的「包络形换基拿 100×」
假设在 829-M4 上不成立——TaylorCert/kit 的 33–98 是 kit e-通道（Ox 叶集）口径；
本车道实测 M4b 在 829 叶上的 ε_H 已只有 8.9–13.9，剩余缺口是 Hessian 区间宽度
本身（≈|H|），不是多项式基。**

## §1 做了什么

1. 固定 829 根盒/333 子盒、widest B&B、f1 通道、CAP 30,000、guard 语义，
   **只替换 f2 二阶包络**；A0 = `hess829.m4b_f2_upper` 逐字（4 探针箱逐位复现
   `scan333.tsv`：124/160/499/648 叶、247/319/997/1295 evals）。
2. 实现 A1（极大点中心）/ A2（Bernstein-2，box-H minimax）/ A3（Chebyshev-2）/
   A2 order-4 仰升；全部 sound（Taylor 积分余项 + 显式区间余项；抽样 selftest 0 失效）。
3. 4 探针箱 × 4 配置全矩阵 + A2o4；aware 组合 4 箱；A2 全 333（aware 基线，3 分片）。
4. 卫生：精确覆盖（333/333，错盒负控捕获）、确定性（12 箱 × A0/A2 × 2 进程 0 diff）、
   50-dps oracle（1,270 闭叶 0 违例）、NC1 缩 Hessian（93/105 条目捕获）。
5. 组件分析（为什么 A2 只省 3%：sub0 的 `s2` 0.280→`rem` 0.237，其余箱 `rem` 0.09–0.20；
   Hessian 区间半宽 ≈ |H|，这是唯一缺口）。

## §2 关键数字

- 探针合计叶数：A0 **1,431**；A2 **1,386（−3.15%）**；A3 1,430（−0.07%）；
  A1 **≥26,416（sub4 CAP@30k）**；A2o4 1,386（=A2）。
- 探针 ε_H 中位：A0 13.86/10.19/8.95/9.36；A2 12.79/9.76/8.66/9.36；
  A3 13.88/10.19/8.95/9.36；A1 2.22–4.81。
- 探针 ops 子普查中位：A0 5.1k；A1 6.7k（1.31×）；A2 15.0k（2.95×）；
  A3 5.2k（1.01×）；A2o4 114.5k（22.4×）。整叶 0.67 ms/op 口径（锚 45,315 qi op
  ↔ 29.89 s/叶）：A2 ≈1.22× 中央（1.22–1.88 敏感带，UNVERIFIED）。
- aware 4 箱：A0 1,106 叶（f2 732）→ A2 1,061（−4.07%；f2 690，−5.74%）；
  A3 1,105（−0.09%）。
- 全 333 aware A2：**147,079 叶（−1.02%）**，f2 66,982（−1.72%）；333/333 DONE；逐箱 0 恶化（187 箱零增益）；ε_H 逐箱中位 med 8.32 / p90 12.89 / >13 箱 30；研究引擎 CPU 2,032.5 s（含诊断）。
- 系数规模：A2 729 = 3⁶（5.8/11.7 KB/叶）；A2o4 15,625 = 5⁶（125/250 KB/叶）；
  A3 28（0.22/0.45 KB/叶）。均 < 1e5 预筛线。
- 50-dps：1,270 闭叶 0 违例；NC1 缩 Hessian 93/105；错盒覆盖控制捕获；
  A0 复现/aware 复现逐位一致；确定性 24/24 记录 0 差异。

## §3 交付物

- `EXPERIMENT_CARD.md`（跑前卡 + 六维回填）、`BAKEOFF.md`（报告，含全 333 表）、
  `Evidence.md`（核验/卫生细节）、`DELIVERY.md`（本文）。
- 原始数据：`out/bb_probe4.jsonl|tsv`、`out/bb_probe4b.jsonl|tsv`（官方 A2/A3/A2o4）、
  `out/probe_matrix.tsv`、`out/components.tsv`、`out/scan_aware_bake_ab4_*.jsonl|tsv`、
  `out/scan_aware_bake_full333_A2_shard*.jsonl|tsv`、`out/oracle50_summary.json`、
  `out/summary.json`、`out/full333_A2_summary.json`、`out/full333_A2_perbox.tsv`、
  `out/total_cost.tsv`、`out/bb_det_{a,b}.jsonl|tsv`、
  `out/bb_smoke*.jsonl|tsv`（开发跑，标注非官方）。
- 可复跑脚本：`scripts/`（envelope/bb_bakeoff/scan_aware_bake/oracle50/oracle_check/
  coverage_check/analyze_bake/summarize/merge_full333 + 复制的引擎脚本）。
- 引擎与夹具：`kit/`、`derive/qforms.json`、`inputs/`（4 个只读输入）。
- 日志：`logs/`（probe4/probe4b/probe4b_o4/aware/full333/det/oracle/coverage）。
- `SHA256SUMS`：全快照逐文件校验（0 symlink）。

## §4 边界 / UNRESOLVED

- **A2 的 ops 判据取决于 op 口径**：包络子普查 2.95×（FAIL）/ 整叶 0.67 ms/op
  校准口径 1.22×（PASS，敏感带 1.22–1.88×，UNVERIFIED）。**条件**：发 Lean 车道前先做
  1 张叶的 Lean op 普查；Bernstein 每加权项 >2.2 qi op（≈>22k qi op 增量）即转 NO-GO。
- **总量不省**：全 333 aware 实测减叶 −1.02%（f2 −1.72%）× 每叶中央 1.22× ⇒
  总量 **1.208×**（子普查 2.920×；乐观端点 0.990×）；打平所需每叶倍率 = 1/0.9898 = **1.010×**，
  即 Bernstein 通道整叶开销须 ≤1.03%。GO 判据是 per-leaf；**总量建议不发射**。
- 未跑：plain M4b 全 333 A2（只跑 aware 口径）；E1/E3/E4/E5（用户只批 E2）；
  独立四阶 Taylor（BLOCKED：缺认证三/四阶导通道）。
- 数学范围：只判 829 f2 的这 4 种二阶包络在 widest B&B 上的叶数/成本/紧度；
  不判其它包络、不判其它不等式族、不判最终 Lean 成本。
- 主仓 `git status` 的 `M docs/priority-queue.md` 是编排者预先对本车道的登记，
  **不是本车道改动**；本车道未写任何主仓文件、未起任何 Lean 进程。
