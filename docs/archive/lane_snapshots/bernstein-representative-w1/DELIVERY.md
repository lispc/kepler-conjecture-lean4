# DELIVERY — bernstein-representative-w1

- 日期 2026-11-18；起点 HEAD `4f9e12cd`；零 Lean、零主仓改动、零农场。
- 交付物：`work/`（原型 + 自校验 + 运行器）、`RESULTS.tsv`、`METHOD.md`、
  `logs/`（全部运行记录）。复现：见 §5。

## 0. Verdict（分形态裁决；判据按工单 ≤10³/10³–10⁴/>10⁴）

| 形态 | 裁决 | 关键证据 |
|---|---|---|
| **多项式义务的 Bernstein 引擎 + 数据落地**（ZTG 型 dih 义务、rad2/eta 守卫） | **GO**（前置一个 Lean 实测，见 §3） | 四债全部根盒 1 叶直接证书；ρ≈1.0017（对比 TM ρ1 中位 24.7）；witness ≤57KB/债；Python 端 0.42 s/债；守卫 1–3 叶毫秒级 |
| **超越函数通用后端**（整盒有理 √/atan 界 + 展成单一多项式分式） | **NO-GO**（本代表盒） | ε_√ = 5.944 vs 债 slack 2.2e-3（**2662× 超预算**）；组合 chord(S)⁵ 张量 **1.27e8 系数**；Q 整盒跨 −1 致 atan 经典界失效 |
| **全 37 债通用引擎**（含超越函数义务） | **灰区偏 NO-GO，直至杠杆 A 覆盖率逐债确认** | P1 探针显示 √/atan 债必须先做 ZTG 式精确代数化（零 ε）或自适应局部界 + 因子化 DAG；后者相对 bb_arb 的增量只在包络锐度 ρ，不在算法骨架 |

**一句话**：载体设想对**多项式半边成立且比预期好**（ZTG 的 32 角点
Jensen 结构被 6 维张量一步吃掉）；对**超越函数半边，"通用有理界后端"
按本探针形态不成立**——战略稿的杠杆 A（逐债代数化）不是可选项，是
门。`by decide` 内核重放成本仍未测（工单边界），是 GO 转 fully-GO
前唯一缺的数字。

## 1. 最关键测量（RESULTS.tsv 全文）

- **ZTG 四债**：leaves=1、nodes=0、witness 57142 B（1215 系数 × 47 B）、
  ρ_med=1.0017、wall 0.42 s（Python）。0_0_1_1（q=36/25）：2 次单调剪枝
  → 81 系数、2488 B、min_mn=45.89。
- **守卫（QZECFIC wt0）**：ite3（次数 (4,4,4)）3 剪枝后点叶负证书 11 ms；
  ite329（次数 (6,4,4)）2 节点 3 叶全解析 31 ms，ρ=2.1。
- **P1 探针（BIXPCGW9455898160 node0）**：N/S 精确值域可算（1215/21875
  系数）；ε_√=5.944（精确值域口径，2662× slack）；ε 曲线 ~4×/细分级，
  均匀细分到 slack 需 ~6.9e10 盒 ⇒ 必须自适应。
- 批判前提遵守：锚例 x(1−x) 外包比 2.0 已记录；全文用 ρ（包络/采样）
  无"零 wrap"措辞；P1 的 ε 为 float 定标值（证书需有理套，未实现，
  已标注）。

## 2. 与基线的同义务对照

- bb_arb 对 recost FARM 案的 TRUNC@200k 节点 ≈ 100k 叶/债（~1017 s）；
  本引擎在 ZTG 同义务上 1 叶。注意：**bb_arb 从未跑过 ztgG**（该债走了
  bespoke），故严格同义务的数字对照不存在——bespoke 对照 =
  32 角点 + 32 条 line 证书 + 31 步 Jensen 链（`NliBanksZTGIJCF4Dih.lean`
  5630-6052，行数见该文件头注记），本引擎以 1 叶 + 57KB 数据替代。
- 守卫义务无 bb_arb 对应物（bb_arb 跑整 case 含 log 分支，BLOCKED）；
  对照物是"分支剪枝职责"本身，1–3 叶。

## 3. 最适合的后续单叶 Lean 实验（定标 `by decide`，~半天）

**对象**：`ztgG(64/25)` 于 `1_1_0_0` 盒的根叶（1215 个精确有理 witness，
`logs/ztg_glue.jsonl` 同版数据可由 `run_ztg.py` dump）。

**最小接口（设计 A = witness 提供系数）**：
```lean
-- 一次性数学（战略稿 §4 口径，~1-2k 行）：
theorem bernstein_cert {n} (p : MvPolynomial (Fin n) ℚ) (box : Fin n → ℚ×ℚ)
    (c : Array ℚ)                 -- witness：Bernstein 控制系数
    (hident : toBernstein p box = c)   -- 内核验证恒等式 ← 成本主项
    (hnn : c.all (0 ≤ ·)) :        -- decide 扫一遍
    ∀ x ∈ box, 0 ≤ p x             -- basis_nonneg + 单位分解
```
数据形态（每叶）：`{ box : 6×(ℚ×ℚ), coeffs : Array ℚ }`——纯数据、
可机器审计、无证明结构。

**要量的数**：设计 A 的 `hident` 内核检查墙钟（1215 系数 × 46 单项式）；
对照设计 B（内核自算转换）与 81 系数剪枝叶、强制 8 叶细分版，得
成本-张量尺寸曲线。**及格线**：≤ 30 s/叶 ⇒ 4 债总重放 ≤ 分钟级，
数据路线成立；≤ 5 min/叶 对 ZTG 规模仍可收。若 ≪ 则优先全量数据化；
若 ≫ 则改"内核只验 min ≥ 0 + 恒等式走 ring/一次重写"的混合设计。

## 4. 是否值得做通用后端

- **多项式义务：值得**。一次性人审数学（基非负/单位分解/de Casteljau/
  差分/面切片，全部初等归纳，Mathlib 友好）对"50 次生成浪潮"的交换
  在 ZTG 型义务上是严格优势（bespoke 32 角点结构整体消失）。
- **超越函数义务：通用有理界后端不值得**（本探针 NO-GO）；值得的是
  **杠杆 A 工单**（逐债 ZTG 式代数化：54 个 dihY 节点 = 54 次
  `s·|Δ4| ≤ √(4x1Δ)` 式归约的可行性审查）+ 细分后局部界的因子化承载。
- IXPOTPA 维持 BLOCKED（战略稿 §8-4）不变；本车道未触及。

## 5. 复现

```bash
cd /tmp/bernstein-representative-w1/work   # 快照 ~/c17_backup/lane_snapshots/bernstein-representative-w1/work
python3 selfcheck.py                        # 42 项自检
python3 run_ztg.py --glue                   # 4 债（glue 变体同结果）
python3 run_ztg.py                          # 无 glue 变体
python3 run_guards.py                       # QZECFIC wt0 守卫
python3 p1_bixpcgw.py                       # P1 单节点探针（~96 s，N^5 主导）
python3 p1b_eps_curve.py                    # eps 细分曲线（0-2 级即可停）
```

## 6. 边界与未做

- 零 Lean 编译/lake build；`by decide` 成本未测（§3 给出了实验设计）。
- P1 的 √/atan 界为 float 定标；有理套（60 位括号，库内 ztg 同款）
  未实现。
- 守卫的 HOL 原名（rad2_x / eta_x 系）未确认，按族记录。
- 未跑全 37 债（工单明确禁止）；未推导 γ4 Hessian（另有车道）。
- 采样真域宽为采样口径（角点+中点+8 随机点/叶），非精确值域。
