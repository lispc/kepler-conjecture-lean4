# DELIVERY — jet3-pre-w1（Gate-0 Jet3 预研 + CertTM2 工作分解）

> 车道 `jet3-pre-w1`，2026-11-16。零 Lean、零主仓改动、零计算（除读文件）。
> 交付物：`JET3_PLAN.md`（主档）、`CERTTM2_WBS.md`（WBS）、本档。
> 工作区 `/tmp/jet3-pre-w1/`（空置——未产生需暂存的中间产物）。

## 0. 结论速览

1. **Jet3 GO 概率：偏高（~60–65%），且比 g4port 设想的更便宜。**
   依据（全部带出处，详见 JET3_PLAN）：
   - 判据不是"三阶导界是否存在"——它一定存在（1-D MVT 伸缩，无四阶项）；判据是
     **d2B 包络紧度**。三个供给器里 C1（符号 ∂² + 既有 `evalTMHullD2`）的紧度已被
     HOL formal_ineqs 以同一配方量产 23,237 叶背书（等效 safety 落在我们 s=3–10 区间：
     HOL 叶数 139/75/32 介于我们 s=3 的 30/22/10 与 s=10 的 81/60/47 之间，
     PILOT_RESULTS.md:59–62 + informal_taylor.hl:31–135）。
   - C1 的 Lean 侧资产 90% 已在树内且已量产：`derivIExprM`（C549Mono.lean:52）、
     `DerivSafeOnM`（:87）、`derivIExprM_hasDerivWithinAt`（:182）、
     `checkPosFaceLo/Hi_sound`（:438/:452，一阶 mono 折叠在 549 通道量产）、
     `evalTMHullD2/checkPosTMHull`（CertTM.lean:3814/4492）。**新数学只剩 2 件**
     （`taylor2_faceLo`、`concFace`），C1-最短路径 ~1.9–2.6k 行。
   - 下调概率的三件事：① ρ1（区间 wrapping 因子）完全未测；② pilot 端点非 dyadic
     （分母含 5^k），须外取整换盒（~1e-6 膨胀，伤不了宽盒、深叶要复核）；
     ③ p1/p2 的 MONO/CONC 宽维叶（w≈0.116）是 D3/包络预算瓶颈，余量 7.8e-4 的
     p1 MONO 叶对梯度包络宽度最敏感。
   - **修正 g4port 判词的一处**：其 CERTTM2_DESIGN 把"Jet3 三阶 AD"当唯一新机制、
     把 Gate-0 定义为"evalJet3 紧度 pilot"。本档把 Gate-0 重定义为
     **"d2B 供给器紧度 pilot"**（三供给器同测，C1 首选）——因为 HOL 的量产先例与
     树内资产都指向 C1；Jet3（三阶 T 槽）降级为"C1 太肥时的升级件"。这不改变
     GO/NO-GO 数学（s-曲线不变），但把"1 天探索"变成"半天施工"的目标达成方式变了：
     **先测 C1（半天内可判），Jet3 只在需要时上**。
2. **三份文件的路径**：
   - `~/c17_backup/lane_snapshots/jet3-pre-w1/JET3_PLAN.md`
   - `~/c17_backup/lane_snapshots/jet3-pre-w1/CERTTM2_WBS.md`
   - `~/c17_backup/lane_snapshots/jet3-pre-w1/DELIVERY.md`（本档）
3. **引理总数/行数**（JET3_PLAN §2.4 + WBS §7）：
   - C1-最短 GO 路径：~19 条引理、**1,900–2,600 行**（CertTM2.lean 单文件）；
   - +Jet3 全量（条件追加）：+~21 条（合计 ~40 条）、**+2,600–3,800 行**（Jet3.lean）；
   - 发射器 400–600 行 Python；数据模块 30–3,000 行/件（s*=10 档 p1 4.2k / p2 3.1k /
     p3 2.5k）。
4. **最大的一个风险**：**p1 的 MONO 宽维叶**（w≈0.116、余量 7.8e-4，leaves_p1.tsv
   bound 列最小值）——梯度包络宽度 `|H(c)|·w + ½D3w²` 与 `|g|` 同量级时叶直接开裂，
   裂开的是"宽维叶"意味着 B&B 回不到深叶（宽维不因细分变便宜：0.116/2 后仍是宽维
   循环 2–3 层）⇒ 这类叶是 s-曲线右尾（s=30 档 380 叶）的主要成分。缓解已在档内：
   P0 按叶型分层采样、P1 用 certified 包络重跑 B&B 取真叶数、旁路 = 接受灰区
   （10–30，仍在工单 10× 线内）或 A 形点/变差分离。

## 1. GO/NO-GO 判定表要点（JET3_PLAN §3.3 全表）

| 指标 | GO | 灰区 | NO-GO |
|---|---|---|---|
| s*(P) 三件（主判据，经 P1 重跑 B&B 定） | ≤10 | 10–30 | >30 |
| 叶数 vs 2×HOL | p1≤278 p2≤150 p3≤64 | <10× | ≥10× 或 s≥100 型不闭合 |
| ρ1 = D3_cert/D3_true 中位 | ≤3 | 3–10 | >10 |
| C1 HB 的 TM 余项占比 | <50% | 50–80% ⇒ 切 A 供给器 | >80% 且 A 亦肥 ⇒ 角点表 |
| 内核 decide/叶 | ≤3 min | 3–10 min | >10 min |
| 逐叶 300 点采样违例 | 0 | — | >0 ⇒ 修供给器（非路线死） |

## 2. 开放问题（全部已列 JET3_PLAN §5，此处按风险排序）

1. ρ1（C1/A 的 wrapping）未测——Gate-0 核心产出（P0/P1）。
2. |g|/|H|/|∂³| 绝对量级未落盘（g4port TSV 只有 bound/叶型）——§1.4 预算表代入待 P0。
3. p1 MONO 宽维叶的包络预算是否被 C1 满足（§0.4 风险）。
4. atan2→atan 链的安全谓词覆盖（`ups_x/delta_x4` 前提进 `DerivSafeOn2M` 的形状）。
5. kernel 波窗口内能否跑 P2 真探针（设计不依赖 P2，M4 外推可替代）。
6. 生产化时 `derivIExprM` 家族从 `Cases.C549Mono` 上移到 `Interval/` 的归属
   （走 SF/DEF-FIX 通道，Gate-0 不动它）。

## 3. 对 Gate-0 车道的工单建议（1 天 pilot，直接可派）

- **车道名**：`jet3-g0-w1`。工作区 `/tmp/jet3-g0-w1/`；产物进
  `lane_snapshots/jet3-g0-w1/`；禁 lake 全部子命令（唯一豁免：1 个 tiny 探针走岛协议，
  见下）；零主仓改动。
- **P0（2–3 h）**：拷 g4port scripts 进 /tmp，实现三供给器 dyadic 原型
  （C1 = `leanexpr.py` 的 IExpr + `derivIExprM` Python 镜像两连 + `tmexact.py` 的
  `evalTMHullD2/valueRange` 逐位复刻；A = 薄盒点 jet + 区间三阶 AD；B = tmtool 原样）。
  采样 `out/leaves_p{1,2,3}.tsv` 全部 188 叶（先按 2^-20 外取整 dyadic 化），
  按叶型分层（宽盒 MONO/CONC ×12、深叶 T2 ×30）。产出：每叶每分量的 ρ1 表 +
  HB 的 TM-余项占比。
- **P1（1–2 h）**：certified d2B 回灌 `engine_lipsch.solve`（只换 L3 来源，杠杆/SAFE/
  切维不动）→ 三件叶数 N(P) → s*(P)。**判停点**：对 JET3_PLAN §3.3 表出 GO/灰区/NO。
- **P2（3–4 h，可选，岛协议）**：p3 #147 最松 T2 叶的 C1 数据模块（~30–80 行生成）
  `nice -n 19 lake env lean -o` 直编 + `decide`；测 RC/wall-clock/RSS + `#print axioms`。
  护栏：lean 进程 ≤2 ∧ 总 RSS ≤20 GB ∧ pressure <2；kernel 波则顺延或砍（设计不依赖）。
- **P3（1 h）**：GO/NO-GO 备忘 + 实测数回填 JET3_PLAN §1.4/§3.3；灰区时给 Jet3.lean
  的启动建议（WBS W8）。
- **验收**：P1 的三件叶数表（机器输出）+ P2 的 `#print axioms`（编排者亲跑）+
  交付物落快照（patch/DELIVERY/Evidence）。

## 4. 口径与诚实声明

- 全文数字两类：【事实】带文件:行号（g4port 快照、主仓、Mathlib 包源码、Flyspeck
  原文）；ESTIMATE/【推断】均注明外推依据（行数/时间外推自 M1 标定，未编译实测）。
- 本车道零 lean 编译（连探针也未跑——guard 窗口让给在飞 kernel 波），所有 Mathlib
  名字以包源码读码为准而非 `#check`；探针期核对一遍即可。
- 未发现上游三阶先例（HOL formal_ineqs 止于二阶：`m_taylor_interval` 无 T 层、
  soundness 用 `has_bounded_second_derivative`）——"三阶是本仓新杠杆"如实入档
  （JET3_PLAN §4，AGENTS §8 纪律）。
