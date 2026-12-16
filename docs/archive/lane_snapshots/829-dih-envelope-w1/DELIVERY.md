# DELIVERY — `829-dih-envelope-w1`（2026-12-03）

> 车道：`829-dih-envelope-w1`（零 Lean、零 lake、主仓 tracked 零改动；用户明批的
> 四条 829 零 Lean 实验之一）。工作目录 `/tmp/829-dih-envelope-w1/`，快照
> `~/c17_backup/lane_snapshots/829-dih-envelope-w1/`（SHA256SUMS，0 symlink）。
> 方法/验证细节见 `Evidence.md`；原版锚与六维判定见 `PARITY_CARD.md`；
> Lean 化规格见 `LEAN_SOUNDNESS_SPEC.md`。

## 0. 一句话结论

**三条专用包络路线全部实现并通过 50-dps 交叉验证与负控。单点最优 = M2a
（紧 atan 值/二阶通道注入现 Taylor 模型）：四箱全部 DONE，叶数 −1.0%～−14.8%
（sub0 −9.6%、sub3 −14.8%、sub4 −13.2%、sub278 −1.0%；合计 −11.7%），
单叶成本与基线持平，信任面零新增。
atan 值宽度不是剩余瓶颈：slack 分解显示深度前沿箱包络宽度的 ~72–79% 是
二阶误差项——这是叶数下不去的结构原因。纯值通道方法（M1 阈值/M2b/M3 MVT）
在同箱对比中便宜 ~120×（0.35 ms vs 41 ms）但界松 0.3–1.5，单独作判据叶数
≥1.4–2.4×（两箱 BUDGET_EXHAUSTED）；作 M2a 的预筛只在余量富余箱
（sub278 型）有 13–26% 闭合占比，在过渡面箱（sub0/3 型）零收益。**

## 1. 交付物清单

| 文件 | 内容 |
|---|---|
| `PARITY_CARD.md` | 六维卡（HOL 457.215 CPU·h / 2,787,684 pass 锚 + 实测回填） |
| `Evidence.md` | 资产来源、方法实现、7 组验证、已知限制 |
| `LEAN_SOUNDNESS_SPEC.md` | M1/M2/M3 的 Lean soundness 规格（引理 + 判定程序 + 数据格式；无 Lean 实现） |
| `scripts/dih_env.py` | 三方法核心库（M1 阈值表、atan_tight、M2a atn 盒补丁、M3 Cayley 梯度、delta_iv_tm） |
| `scripts/{selftest,validate_oracle}.py` | 验证与负控（全部 PASS） |
| `scripts/{bb_compare,compare_frontier,diag_slack,summarize}.py` | 竞速 / 同箱对比 / slack 分解 / 汇总 |
| `out/bb_compare.{tsv,jsonl}` | 4 箱 × 8 配置 B&B 竞速（cap 10,000；sub4 加长 cap 30,000） |
| `out/envelope_compare_{0,3,4}.tsv` | 前沿箱同箱对比（hi/guard/slack/wall/ivops） |
| `out/frontier_boxes_{0,3,4}.json` | 基线前沿箱原始数据 |
| `logs/` | 全部运行日志 |

## 2. 方法速览（原版锚）

- **M1 正切/平方阈值**（`lp_details.hl:1272-1345` `lindihpi_lt_small`）：
  认证 `dihᵢ ≥ π/2 − atan(ρ_k)` ⟸ 纯多项式比较 `δᵢ² ≤ ρ_k²·4xᵢΔ`（不开方、
  不算 atan；δᵢ≤0 支对称）。表 ρ_k=k/2048，k≤16384。
- **M2 紧 atan**（π 只进 π/4、π/2 端点）：tan(π/8) 分段 + π/4 归约 + 1/t 归约，
  12 项交错级数，全区间宽度 ≤2.2e-11（现 kit 10 项裸级数在 |t|≈0.9 处截断
  误差 ~7e-3）。M2a = 注入现 Taylor 模型（value + second 通道，first 本已
  exact，second 换 |atan''| 闭式极值）；M2b = 纯值通道。
- **M3 闭式 Cayley 梯度**（`OCBICBY.hl:220-222` ∂Δ/∂xⱼ=δⱼ，系数级机器验证；
  `:276+` dih 导数）：`∂dihᵢ/∂xⱼ = √P/(P+δᵢ²)·(δᵢP_,ⱼ/2P − ∂δᵢ/∂xⱼ)`，MVT 叶界。
  附带产物 `delta_iv_tm`（Taylor-1 Δ 区间）回喂 M1/M2b，guard 从 14/30 降到 0/30。

## 3. 实测

### 3.1 B&B 竞速（cap=10,000 evals/格；f2 单耗 = f2_wall/evals；wall 有 ±20% 机器噪声，叶数精确）

| sub | base | m2a | Δ叶数 | m1 / m2b / m3 / combo（值通道系） | combo2（M1→m2a） | combo3（+f1_IA 档） |
|---|---|---|---|---|---|---|
| 0 | 2,098 DONE | **1,897 DONE** | **−9.6%** | 全部 BUDGET_EXHAUSTED @~4,995 叶/10k evals（≥2.4×） | 1,897（m1 档 0） | 1,897（m1/f1_ia 档 0） |
| 3 | 4,626 DONE（=前行 4,626，复现✓） | **3,943 DONE** | **−14.8%** | 全部 EXHAUSTED @~4,995 | 3,943（m1 档 0） | 3,943（m1/f1_ia 档 0） |
| 4（cap 30,000 加长格） | **12,463 DONE**（24,925 evals） | **10,814 DONE**（21,627 evals） | **−13.2%** | 10k 格全部 EXHAUSTED（树真容 ~2.5×10k） | EXHAUSTED @10k | 10,814 DONE（m1/f1_ia 档 0） |
| 278 | 2,774 DONE | **2,747 DONE** | **−1.0%** | m1 3,878 / m2b 3,871 DONE（+40%）；m3 EXHAUSTED | 2,747（m1 档 292/1,135 = 26%） | 2,747（m1 档 357；f1_ia 档 0） |
| **4 箱合计** | **21,961** | **19,401** | **−11.7%** | — | — | — |

副产物：sub4 的 base DONE 数 12,463 把 `hard3-leafcount-pilots-w1` 投影中的
sub4 格从 CAP 下界（0.280× HOL pass）更新为实测 **0.583×**（12,463/21,382）。

单耗（f2_wall/evals，亚毫秒为值通道系）：base 42–45 ms；m2a 45 ms；
m1 0.22–0.38 ms；m2b 0.25–0.41 ms；m3 0.68–0.80 ms。
sub278 总 f2 机时：base 129 s / m2a 132 s / **m2b 1.95 s**（叶数 +40% 但单耗 −99%）。

### 3.2 同箱包络对比（基线前沿箱 30 箱/亚箱；slack = hi − oracle_max，越小越紧）

| 方法 | guards (0/3/4) | mean slack (sub0/3/4) | 单耗 | 区间运算数 |
|---|---|---|---|---|
| M0 基线 jet Taylor | 0/0/0 | 0.495 / 0.347 / 0.209 | ~40 ms | ~9,600 |
| M0v 纯 IA 值通道（kit atan） | **14/7/9** | 1.276 / 1.109 / 1.096 | 0.4 ms | ~800 |
| M1 阈值 | **0/0/0** | 0.811 / 0.536 / 0.502 | **0.33 ms** | **~230** |
| M2b 紧值通道 | **0/0/0** | 0.811 / 0.536 / 0.502 | 0.37 ms | ~380 |
| M2a Taylor+紧 atan | 0/0/0 | **0.460 / 0.330 / 0.194** | ~40 ms | ~9,600 |
| M3 MVT 梯度 | **0/0/0** | 1.532 / 0.747 / 0.640 | 0.7 ms | ~540 |

要点：M1 与 M2b 同紧度（阈值表粒度损失 < 1e-3，不可分辨）——M1 的免 atan
形式在同价位下严格占优（运算数 −40%）；M3 MVT 被 M1 支配；guard 面上
M1/M2b/M3（Δ 值区间判据 + Taylor-1 Δ）显著优于 kit 的 Taylor 膨胀 sqrt guard。

### 3.3 slack 分解（`diag_slack.py`，最深 15 前沿箱均值）

| sub | oracle | base hi | 一阶项 s1 | **二阶项 s2** | m2a hi |
|---|---|---|---|---|---|
| 0 | −0.294 | −0.099 | 0.042 | **0.157（占总宽 79%）** | −0.120 |
| 3 | −0.166 | −0.043 | 0.038 | **0.095（72%）** | −0.054 |

atan 值宽度贡献（m2a−base 差）只有 ~0.02；**剩余宽度主体 = 二阶误差项**
（atan 参数一阶梯度宽度的平方 × |atan''| 等），只能靠更小盒或结构化
Hessian 压缩。这同时解释了值通道系叶数膨胀与 m2a 叶数收益的上限。

## 4. 判定与建议

1. **落地方向 = M2a**（现 `TaylorCert` 的 atn 一元盒替换：L0.3 紧 atan 值 +
   L-M2 闭式二阶界）：叶数 −1%～−15%、单叶成本持平、信任面零新增、
   与现 kit 结构同构（最易 Lean 化）。规格见 `LEAN_SOUNDNESS_SPEC.md` M2 节。
2. **M1 作可选预筛**：仅在余量富余箱型（sub278 型，Δ 大、f2 深负）有
   13–26% 闭合占比（省 45 ms/次 → 0.4 ms）；过渡面箱型零收益、开销 ~1%。
   是否启用应按箱型自适应（可先跑一格 M1 探测）。f1 侧 IA 预筛**无效**
   （f1 的 IA 比其 Taylor 松得多，0 闭合）——负结果入档。
3. **不推荐**：M1/M2b/M3 单独作叶判据；M3 MVT 形（被 M1 支配）。
   M3 的价值在恒等式本身（`delta_iv_tm` 已回喂公共件 + Lean 规格的 L0.1）。
4. **下一步候选（超出本车道，按 §3.3 诊断排序）**：
   (a) **结构化稀疏 Hessian**：∂²dihᵢ/∂xⱼ∂xₖ 有闭式（δ、δ_,j、δ_,jk 全多项式 +
   公共 √P 因子），交叉项经共享 Δ 部分抵消，可证 |H| 界应显著紧于逐节点
   二阶通道的复合积——直击 72–79% 的二阶项；
   (b) **剖分策略**：按 ∂f2/∂xⱼ·wⱼ 贡献选轴（现按最宽轴）；
   (c) sub4 加长预算（cap 30,000）已完成：base 12,463 / m2a 10,814 均 DONE。
5. **PARITY 回填**：D1 叶数 −1%～−15%（未达 −30% 目标，差额卡在二阶项，
   见 §3.3）；D5 单叶成本持平；D6 信任面零新增。详见 PARITY_CARD 回填节。

## 5. 预算与纪律

- cap 截断格一律 `BUDGET_EXHAUSTED`，只报同预算竞速计数，不外推数学结论
  （AGENTS §7.2）；sub4 另跑 cap 30,000 加长格。
- 主仓 tracked 零改动；零 Lean/lake/auto_gate；无新 axiom/sorry/native_decide；
  未触碰 certtm/Mono*/D 层 hold；4/333 箱试点，非全量 fleet。
- 竞速同进程 f1 有跨方法缓存：跨方法 `wall_s` 不直接可比（±20% 噪声），
  比较口径 = 叶数（精确）与 f2_wall/evals（f2 从不缓存）。
