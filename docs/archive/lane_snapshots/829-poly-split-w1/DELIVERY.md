# DELIVERY — `829-poly-split-w1`（2026-12-03）

> 车道：`829-poly-split-w1`（用户 2026-12-03 明批四条 829 零 Lean 实验之一）。
> 主仓 `~/repos/kepler-conjecture-lean4` **tracked 零改动**；
> 工作区 `/tmp/829-poly-split-w1/`；快照 `~/c17_backup/lane_snapshots/829-poly-split-w1/`。
> 零 Lean、零 lake/auto_gate、零新 axiom/sorry/native_decide、零陈述/定义改动。
> PARITY CARD 见 `PARITY_CARD.md`（先行写好）；证据细节见 `Evidence.md`。

## §0 判词一览

| 项 | 判词 | 证据 |
|---|---|---|
| f1 精确多项式形（46 单项式，deg (4,2,2,2,2,2)） | MEASURED，AST↔展开互验 PASS | E2 |
| f1 低次证书：Bernstein（盒上精确网） | **FEASIBLE**：TM 叶粒度 120/120 一次闭合；但 ~58 KB/叶、精确检查 0.6 s/叶，均劣于 TM jet（~4.6 KB、97 ms）——**叶粒度不替代 TM** | E4.2 |
| f1 低次证书：精确 IA / Δ≤0 case | 叶粒度 0/120 可用（TM 叶是临界尺度）；整箱不可用 | E4.1/E4.2 |
| f1 低次证书：局部 SOS/DSOS | 小箱 **CERTIFIED**（完全精确可检：恒等式+LDL PSD+IA 残差，~18 KB）；整箱 sub278 两版 Putinar 均 EXACT_FAIL——**当前引擎+预算判负（ENGINE_LIMIT），非数学 NO-GO**；整箱 −f1 本就不恒正（正角区），Putinar 形式需先切角区 | E4.3 |
| 整箱单张证书（任一方法） | **不可用**：sub278 角点 f1=+1929>0（Bernstein bmax 精确命中该值）；f1<0 区与 f2 区必须分治 | E3/E4.1 |
| 切分策略：naive 梯度选轴（gradnear/combo/grad） | **f2 主导箱上灾难性退化**（sub0：≥13,409 叶 vs wide 1,974，6.8× 且 26k evals 只闭 8% 体积）；f1 主导箱上可用但仍劣于 wide | §3 |
| 切分策略：**safegrad**（f1 近闭用梯度轴，f2 近闭回退 widest） | 四箱全部 ≥ wide：sub0 +3 叶、sub3 −2%、sub278 −5%；**f1/f2 分治轴选择的正确形态** | §3 |
| 切分策略：**polysafe**（safegrad + 深度≤6 Bernstein 闭包） | **全场最优**：sub278 2,585 叶（−8% vs wide），8 张 Bernstein 叶替代 ~100 TM 叶 | §3 |
| 最优策略 vs HOL | sub278：2,585 叶 vs HOL 28,127 pass = **0.092×**；sub4：12,475 vs 21,382 = 0.58×；sub3：4,537 vs 4,132 = 1.10×；sub0：1,974 vs 2,472 = 0.80× | §3 |
| 确定性复跑 | 4 对 (subbox,policy) 双跑全字段一致：**PASS×4** | §4 |
| 覆盖精确性 | 每 run Σ叶体积+Σopen==母箱体积（精确 Fraction）；扰动 2^-40 负控必被捕获：**PASS** | §4 |
| 健全性抽查 | 抽样 100 叶（4 个叶集各 25）用精确 Fraction 后端复核闭包理由：100/100 确认 | §4 |

**一句话**：829 的 wide-midpoint TM 基线已经很强（0.1–1.1× HOL pass）；朴素梯度选轴在
f2（atn/sqrt）上必然退化，正确形态是 **safegrad/polysafe 的 f1/f2 分治**；f1 的纯多项式
证书（Bernstein/SOS）完全可行且精确可检，但在现成本模型下价值是**替代粗尺度 TM 闭包与
信任面简化**，不是叶数削减；整箱单张证书被 f1 的正角区数学性地排除。

## §1 复用与边界

- 复用 `hard3-leafcount-pilots-w1`：`f829.py/bb829.py/fastjet.py/subboxes_829.json/hol_persub_829.json`。
  本车道 `wide` 策略与其 `bb829.py` 在 sub0/sub3 上**逐字段一致**（交叉验证，E1）。
- `mvt-collapse-checker-w1`：无公开结果可读（快照为空目录），本车道不依赖、未重复其工单；
  组合建议见 §5。
- 与 `829-disj-constraint-w1`（在飞）边界：该车道做析取约束；本车道只做切分策略与 f1 证书。

## §2 Part A：f1 证书（详见 Evidence E2–E4）

f1 = 4x1Δ − 0.833Δ4²：46 单项式、per-var 次数 (4,2,2,2,2,2)、max 系数 2833。
三种精确证书形态实测（**不宣称全局 SOS 存在**）：

| 形态 | 证书内容 | 尺寸 | 检查成本（精确） | 适用域（实测） |
|---|---|---|---|---|
| 精确 IA（DAG 形） | 区间端点 2 有理数 | ~80 B | ~10 ms | 只在小箱（≲1/32 子箱）可用；TM 叶粒度 0/120 |
| Bernstein 网（盒） | 1215 有理系数（可由箱角重算） | ~58 KB（重算口径 ~100 B） | 0.6 s/叶（重算） | **TM f1 叶 120/120 闭合**；整箱被正角区排除 |
| 局部 SOS（Putinar，盒乘子） | λ0 + 28×28 有理 Gram（+6 个 7×7）+ 残差界 | ~18–29 KB | LDL 精确 <1 s | 小箱 CERTIFIED；整箱 EXACT_FAIL（引擎平台期 + 角区） |

结构结论（决定接口设计）：
1. **f1 的符号结构是「大区负 + 薄角区正」**（sub278：4000 采样全负，角点 u=(1,0,1,1,0,1)
   f1=+1929）。任何单张整箱证书在数学上不存在（该箱上 f1 变号）；正确形态是
   「Bernstein/SOS 闭 f1 负区 + TM-f2 闭角区」的分治。
2. Δ≤0 代数 case 在整箱与叶尺度都不可用（Δ 区间恒跨 0）。
3. f1 检查天然便宜（纯多项式）：精确后端 f1 97 ms vs f2 329 ms/叶（`logs/a4_exact_eval_cost.log`）。

## §3 Part B：切分策略矩阵（`out/strategy_matrix.tsv`，29 run 全量）

同包络（jet6 TM float 后端，公式与 kit 逐行同）、同闭包语义（f1→f2），只动切分。
DONE=完整覆盖（vol_ok=True, vol_ratio=1）；BUDGET_EXHAUSTED=撞 40k evals/1500 s 帽
（descent 为 20k evals 帽；只报预算，不判数学）。「vs wide」按叶数。

| subbox | 策略 | 状态 | 叶 | evals | guards | wall(s) | vs wide |
|---|---|---|---|---|---|---|---|
| 0 | **wide** | DONE | **1,974** | 3,947 | 25 | 178 | 基准 |
| 0 | safegrad | DONE | 1,977 | 3,953 | 42 | 186 | +0.2% |
| 0 | polywide | DONE | 1,974 | 3,947 | 25 | 232 | ±0（无 f1b） |
| 0 | grad | DONE | 3,669 | 7,337 | 42 | 286 | +86% |
| 0 | descent | EXH@20k | 1,422（闭 47% 体积） | 20,000 | 331 | 846 | 前瞻 13 evals/节点，eval 效率 5× 差 |
| 0 | gradnear | EXH@40k | ≥13,409（闭 8%） | 26,827 | 11 | 1500 | **退化** |
| 0 | frac | EXH@40k | ≥15,508（闭 2.5%） | 31,024 | 9 | 1500 | 退化 |
| 0 | combo | EXH@40k | ≥13,150（闭 1.6%） | 26,309 | 8 | 1500 | 退化 |
| 0 | poly | EXH@40k | ≥16,148 | 32,307 | 16 | 1500 | 退化 |
| 3 | **safegrad** | DONE | **4,537** | 9,073 | 35 | 451 | **−1.9%** |
| 3 | wide | DONE | 4,626 | 9,251 | 14 | 482 | 基准 |
| 3 | polywide | DONE | 4,626 | 9,251 | 14 | 491 | ±0（无 f1b） |
| 3 | poly | DONE | 8,479 | 16,957 | 25 | 857 | +83% |
| 3 | gradnear | DONE | 10,701 | 21,401 | 35 | 1063 | +131% |
| 3 | frac | DONE | 16,869 | 33,737 | 40 | 1408 | +265% |
| 3 | combo | EXH@40k | ≥15,722（闭 88%） | 31,448 | 39 | 1500 | 退化 |
| 3 | rand（负控） | EXH@40k | ≥13,493（闭 5e-5%） | 30,635 | 4 | 1500 | 灾难（depth_max 5,532） |
| 4 | **safegrad / polysafe** | DONE | **12,326** | 24,651 | 98 | 1122/1168 | **−1.2%** |
| 4 | wide / polywide | DONE | 12,475 | 24,949 | 45 | 1384/1230 | 基准（polywide 127 网 0 闭） |
| 4 | poly | EXH@40k | ≥14,528（闭 35%） | 29,067 | 28 | 1500 | 退化 |
| 4 | frac | EXH@40k | ≥19,997（闭 27%） | 40,001 | 111 | 1496 | 退化 |
| 278 | **polysafe** | DONE | **2,585** | 5,169 | 505 | 209 | **−7.9%** |
| 278 | safegrad | DONE | 2,672 | 5,343 | 577 | 190 | −4.8% |
| 278 | polywide | DONE | 2,694 | 5,387 | 394 | 234 | −4.0% |
| 278 | wide | DONE | 2,807 | 5,613 | 487 | 210 | 基准 |
| 278 | gradnear | DONE | 3,246 | 6,491 | 577 | 230 | +16% |
| 278 | poly | DONE | 3,288 | 6,575 | 501 | 341 | +17% |

四箱合计（DONE 口径）：wide 21,882 叶 vs HOL 同四箱 56,113 pass = 0.39×；
逐箱最优组合（wide/safegrad/safegrad/polysafe）21,422 叶 = **0.38×**。

读法：
1. **widest-midpoint 是难以击败的基线**；唯一稳定改进 = f1/f2 分治轴选择（safegrad）
   叠加粗层 Bernstein 闭包（polysafe）。改进幅度 2–8%，集中在 f1 主导箱。
2. **朴素「误差贡献选轴」对 f2 是反模式**：atn/sqrt 的 TM 梯度通道把轴选择引向
   无效方向（sub0 闭 26k evals 只覆盖 8% 体积）。「按上界下降选轴」（descent 前瞻）
   结果见 TSV。
3. Bernstein 闭包（f1b 叶）在深度 ≤6 处每叶替代 ~12–15 张 TM 叶（278：8 叶 ↔ ~100+），
   但网的重算成本 0.6 s/叶——**净 evals 降、净 wall 持平**。
4. guards（sqrt/inv 跨零）集中在 f2 求值；polysafe 在 278 上 guards 505 vs wide 487
   （Bernstein 不改变 f2 路径）。

## §4 验证（详见 Evidence E5）

- 确定性：`(0,wide) (278,polywide) (3,gradnear) (3,rand)` 双跑，除 wall 外全字段
  逐字节一致：**PASS×4**（`logs/ncheck_determinism.log`）。
- 覆盖：所有 DONE run vol_ratio=1.0（精确）；扰动负控：任一叶边界 ±2^-40 ⇒ 检查器
  必报 False：**PASS×2**（`logs/ncheck_coverage.log`）。
- 健全性：100 抽样叶（wide-sub0/sub3/sub4 + polysafe-sub278 各 25）精确 Fraction 后端复核：**100/100**（`logs/ncheck_soundness.log`）。
- 策略层负控：`rand`（种子随机轴）显著劣于 wide（见 TSV）。

## §5 接口建议（给 disj-constraint / dih-envelope / mvt-collapse 组合）

1. **给 829-disj-constraint-w1**：f1 侧不需要通用约束传播——46 单项式精确多项式 +
   Bernstein 网即可在 f1 主导箱替代约束求解；建议其约束层只对 f2（taum/dih）生效，
   f1 走 `polysafe` 的「粗层 Bernstein + 细层 TM」分工。f1>0 角区（sub278 型）必须
   留给 f2，不要试图用 f1 证书硬闭。
2. **给 dih-envelope（f2 侧）**：本车道实测 f2 的 TM 梯度通道对轴选择有系统性误导
   （§3-2）——dih 包络若提供更紧的 dih_i 区间，收益直接体现在占大头的 f2 叶
   （sub0/3/4 的 f2 叶占 88–100%）；建议 dih-envelope 的验收指标用
   「f2 叶数 × 单叶检查成本」而非界宽度本身。
3. **给 mvt-collapse-checker-w1（Lean checker）**：叶证书建议按 reason 分三类编码：
   `f1-TM`（只需 f1 jet，检查成本 0.3×f2）、`f2-TM`（全 jet）、`f1b`（Bernstein 网：
   只存箱角 + 声明，检查器由角点重算 1215 系数并验 max<0——重算逻辑是纯有理算术，
   kernel 可 decide 形态友好；单叶 ~0.6 s Python/精确，Lean 侧需评估）。
   树结构（切轴+二进分数 t=k/256）足以重构全部箱界，**体积守恒可作为 checker 的
   整体健全性条件**（Σ叶体积==母箱体积，本车道全程强制）。
4. **切分参数**：叶子节点全部可用「widest 轴 + 二进分数」表示；safegrad/polysafe 的
   树与本仓 HOL `break_case_log.hl` 的 `Iarg_bisect/Iarg_facet` 形状兼容（facet 分数
   0.5/0.6544 等 ↔ 本车道 t∈{k/256}），发射器可直接复用该编码。

## §6 未做 / 后续

- 29 run 全部入 TSV；`4/frac` 因平台恢复事件重跑一次（首跑结果丢失，复跑同帽）。
- 333 箱全量投影未做（工单禁全量 fleet）；4 箱合计 wide 21,882 叶 vs HOL 56,113 pass
  = 0.39×，与 hard3 的 0.31× 口径一致（箱型加权差异），不外推。
- SOS：需要真 SDP 求解器（本机无 scipy/cvxpy）才能在整箱尺度再试；当前判词限
  「Dykstra 交替投影引擎 + deg-1 乘子」。
- 遗留风险：float 后端健全性依赖 nextafter 外向舍入 + 50 叶精确抽查；发射到 Lean 时
  全部叶须精确后端重放（hard3 口径 1.92–3.0 s/叶）。
