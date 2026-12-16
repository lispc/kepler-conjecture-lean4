# DELIVERY — 车道 `829-disj-constraint-w1`（829 析取 B&B 假设感知化：零 Lean 实验）

> 用户 2026-12-03 明批四条 829 零 Lean 实验之一。零 Lean / 零 lake / 零 auto_gate /
> 零新增 axiom/sorry/native_decide；主仓 tracked 零改动；工作区 `/tmp/829-disj-constraint-w1`。
> 判词限定「当前表示 / 当前引擎 / 当前预算」（AGENTS §7.2）；cap 只报
> `BUDGET_EXHAUSTED`，不判数学 NO-GO。
> **先读 `PARITY_CARD.md`**（实验前写就，含 HOL 锚点与判定规则）。

## 0. 判词（先行）

**有效（在固定 4 箱测试集上）**：把 HOL `DELTA_X1_TAC_WIDE` 的「f1 ≥ 0 ⇒ Δ > 0 ⇒
dih1 ≥ atan√0.833」假设链以**约束代入**形式搬进析取 B&B 后——

| 箱 | 基线叶 | 假设感知叶 | Δ | HOL pass | 叶/HOL 基线→感知 |
|---:|---:|---:|---:|---:|---|
| sub3 | 4,626 | **3,660** | **−20.9%** | 4,132 | 1.120× → **0.886×** |
| sub0 | 1,974 | **1,970** | −0.2% | 2,472 | 0.799× → 0.797× |
| sub4 | 12,475 | **8,470** | **−32.1%** | 21,382 | 0.583× → **0.396×** |
| sub278 | 2,807 | **1,745** | **−37.8%** | 28,127 | 0.0998× → **0.0620×** |
| **合计** | **21,882** | **15,845** | **−27.6%** | **56,113** | 0.390× → **0.282×** |

- 增益**全部来自约束收紧（f2c_tight），不是 guard 解除**：4 箱 f2c_guard = 0
  （本引擎下原 f2 的 sqrt guard 在测试集上本就不阻塞闭叶，只触发 14–25 次/箱的细分）。
- 叶数单调不增是**构造性质**（逐节点 min(plain, 代入形) ⇒ aware 树是 baseline 树的剪枝），
  不是统计观察；sub0 的 −0.2% 与 sub3 的 −20.9% 都是该性质下的实测。
- 增益机理（归因到箱型）：f2c 闭叶集中在 **f1 符号跨界、δ4₁ > 0 已认证、dih1 值域
  下端低于 atan√0.833** 的节点——正是 baseline 被迫继续细分的节点。sub0 全箱
  dih1 下界已在阈值之上（约束不咬合），增益≈0；sub3 是目标箱型。

## 1. 机制（相对现算法的修正点）

现算法（`hard3-leafcount-pilots-w1/scripts/bb829.py`）在 f1 不闭合后丢弃 f1≥0 假设。
本车道按 HOL 原版机制修复（锚点见 PARITY_CARD §0）：

1. **节点上下文**：`lo_box(δ4₁) > 0`（从 f1 的 TM 构建免费取得）认证时激活，
   C1: `Δ ≥ lb_Δ = 0.833·lo(δ4₁)²/(4·hi(x1)) > 0`（`delta_ineq_delta4_x_squared2_wide`
   的定量形，`break_case_exec.hl:216-254`；纯代数不依赖 delta_ineq_v6）；
   C2: `dih1 ≥ atan(√0.833) = 0.7397811…`（`lindihpi_lt_y_small`，
   `lp_details.hl:1296-1345`，b=0.833）。
2. **约束代入**：`L_1 = max(VBlo(dih1), atan√0.833)`；
   `L_k = max(VBlo(dih_k), VBlo(dih_k'))`（k=2,3，`dih_k'` 用 lb_Δ 替换 Δ，
   需 `lo(δ4_k)>0` 认证）；f2'' = π(1+c1) − 0.026 − Σρ_k·L_k（常数形）与
   f2'（函数形，term1 = ρ1·θ、term_k = ρ_k·dih_k'）**两形并取 min**。
   两形互不逐点占优（实测 sub3：函数形 3,660 叶 < 常数形 4,233 叶；常数形在
   sub0 型节点中位宽度更紧）——这是本轮的机制迭代结论，min 规则兜底。
3. **完备性**：闭叶 = `hi(f1)<0`（全盒）∨ `hi(f2)<0`（全盒）∨ `hi(f2^{'或''})<0`
   （f1≥0 区域）；case split 恰好是 HOL 的 `ASM_CASES_TAC` 两支，无区域被丢弃；
   DONE 跑叶体积和 = 盒体积（逐箱断言，误差 < 1e-11 相对）。

## 2. 验证（三件套）

- **AST ↔ 独立 oracle**：`validate_ast.py`，4 箱 × 25 随机点，mpmath 50-dps
  （`oracle.py`，逐字 sphere.hl 定义），178 次逐支求值 **0 不符**（Δ≤0 点按
  析取第一支核对 f1<0 ✓）。
- **exact 后端闭叶复核**：`validate_leaves.py`，对 aware 闭叶按 path 重放盒、
  用 exact-rational kit 后端 + 有理 L_k（θ 取 7397/10000，`tan(0.7397)<√0.833<
  tan(0.7398)` 经 50-dps 认证）重建 f2'/f2''：52 叶（12 f1 + 24 f2 + 16 f2c_tight，
  sub3+sub0）**0 失败**；416 个叶内随机点 premise/析取违反 **0**。
  
- **确定性**：sub0/sub3 基线与 `hard3-leafcount-pilots-w1` 逐叶一致
  （1,974 / 4,626；同引擎同 split 序）；同输入重跑结果逐字节一致。

## 3. 负控（扰动剂量-响应，sub3）

| 剂量 b | 叶数 | vs 基线 | premise 违反（1,800 点 / 60 clamp 叶） |
|---:|---:|---:|---|
| 0.750（sound 弱） | 4,150 | −10.3% | **0** ✓ |
| 0.833（sound 真值） | 3,660 | −20.9% | **0** ✓ |
| 0.900（unsound） | 3,212 | −30.6% | **598 违反，47/60 叶检出** ✓ 探测器 firing |

单调剂量-响应 ✓；不可 sound 剂量被点采样探测器明确检出 ✓（实验装置有效）。

## 4. 成本与 D5 回填

- 每 eval 成本（float 后端，本机）：baseline ≈ 40–60 ms；aware ≈ 90–95 ms
  （每节点多 2 个代入形 TM 构建 + δ4_k 符号认证）。**每叶**成本 aware 反而更低
  （sub3：680 s/3,660 叶 = 186 ms/叶 vs 基线 552/4,626 = 119 ms/叶——单叶更贵但
  叶数 −21%；按 packed 证书口径每叶成本由 DAG 大小决定，代入形 f2'' DAG 更小）。
- D5 投影（叶数 × 1.92–3.0 s packed 每叶，沿用前车道标尺）：
  sub3 3,660 叶 = 1.95–3.05 CPU·h（HOL 同箱 1,715.2 s = 0.477 h —— 每叶成本差
  仍是主项，叶数比 0.886× 已进入 ≤1 带）。
  **4 箱合计**：15,845 叶 × 1.92–3.0 s = **8.45–13.20 CPU·h** [PROJECTION] vs
  HOL 同 4 箱 34,302.3 s = **9.53 CPU·h** ⇒ **0.89–1.39×**（基线叶数口径为
  11.67–18.24 h = 1.22–1.91×）——假设感知化把 4 箱投影从 >1.2× 带压进 1× 带下沿。
- 4 箱合计：基线 21,882 叶 → 感知 15,845 叶（−27.6%）；HOL 同 4 箱 56,113 pass
  （比值 0.390× → 0.282×）。
- **外推纪律**：n=4 固定箱（含唯一 >1× 箱与 HOL 最慢箱），不许外推全 333 箱；
  全量叶数仍 UNRESOLVED（前车道口径）。

## 5. Lean 逻辑规格（若编排者采纳，供 Lean 车道用）

新增证书叶型 `DisjLeaf829`（在 packed 检查器内）：

```
上下文: box B; 证书分量:
  (a) lo(δ4₁) > 0 的区间证书（δ4₁ 为多项式, kernel decide / interval tactic）
  (b) lb_Δ = 833/1000 · lo(δ4₁)² / (4·hi(x1))  （有理数, 由 (a) 一行代数）
  (c) θ = 7397/10000,  引理 θ ≤ atan(√(833/1000)):
      由 tan 单调性归结为 tan(θ) ≤ √(833/1000), 两边平方化为有理不等式 +
      tan 的 Taylor 上下界（库内已有 atanLo/atanHi 型件; 注意现 19 阶截断在
      s≈0.91 处松 ~7e-3, 必须走 π/4 移位或增加阶数——本实验实测该坑）
  (d) L_1 = max(VBlo(dih1), θ), L_k = max(VBlo(dih_k), VBlo(dih_k')) (k=2,3)
  (e) f2'' = π(1+const1) − 0.026 − Σ ρ_k·L_k 的 TM 上界 < 0（packed 常规）
数学依据（全部为已证定理的实例化, 零新增信任）:
  - delta_ineq_delta4_x_squared2_wide (break_case_exec.hl:216-254) 的定量形:
    f1(x) ≥ 0 ⇒ Δ(x) ≥ 0.833·δ4₁(x)²/(4x1) —— 纯 REAL_ARITH;
  - lindihpi_lt_y_small (lp_details.hl:1296-1345) b:=833/1000:
    f1(x) ≥ 0 ∧ Δ(x) ≥ 0 ∧ δ4₁(x) > 0 ⇒ dih1(x) ≥ atan(√0.833) ≥ θ;
  - dih 单调: Δ(x) ≥ lb_Δ ⇒ dih_k(x) ≥ dih_k'(x)（δ4_k > 0 时）;
  - ρ > 0（y ∈ [2,2.52]）⇒ f2(x) ≤ f2''(x) 于 {f1 ≥ 0} ∩ B。
闭叶 soundness: x ∈ B, f1(x) < 0 ⇒ 左支; f1(x) ≥ 0 ⇒ f2(x) ≤ f2''(x) < 0 ⇒ 右支。
```

## 6. 产物清单

- `PARITY_CARD.md`（实验前）；`DELIVERY.md`（本件）；`Evidence.md`
- `scripts/`: ctx829.py（机制）, run_boxes.py, oracle.py, validate_ast.py,
  validate_leaves.py, negative_control.py, scan_nc.py, analyze_width.py,
  make_tsv.py, replay.py
- `out/`: results.jsonl（4 箱 × 2 模式汇总）, leafcounts_ctx.tsv,
  nodes_*_{baseline,aware}.jsonl（逐节点日志）, nodes_3_aware_v1/v2（机制迭代存档）,
  nc_*.jsonl + nc_results_3.json（负控）, results_v1_aware.jsonl / results_v2_aware.jsonl
- `logs/`: run_boxes*.log, nc*.log
- `SHA256SUMS`（0 symlink）
