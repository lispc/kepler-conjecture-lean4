# DELIVERY — 车道 `829-aware-m4-w1`（2026-12-04）

> 编排者 2026-12-04 派单：测量 **aware 约束 + M4b Hessian 引擎**组合相对
> M4b 基线能减多少叶。零 Lean / 零 lake / 零 auto_gate / 零陈述·定义改动 /
> 零新 axiom·sorry·native_decide；主仓 tracked 零改动；工作区
> `/tmp/829-aware-m4-w1/`；快照 `~/c17_backup/lane_snapshots/829-aware-m4-w1/`
> （0 symlink + SHA256SUMS）。**NUMERICAL_ONLY**（float64 + 外向舍入 +
> 50-dps 抽查；不是证书）。判词限定「当前表示 / 当前引擎 / 当前预算」；
> CAP 未触发，无 BUDGET_EXHAUSTED，不判数学 NO-GO。

## 0. 判词（先行）

**aware 约束在 M4b 树上有效，全量减叶 33.76%（224,317 → 148,594），
同条件引擎成本同步下降 27.9%（2,801.6 → 2,019.3 CPU·s）；两维均不劣于
M4b 基线，成功判据达成。减叶 ≫ 10% 门槛 ⇒ Lean 侧 aware 检查器
（f1≥0 前提通道）值得立项。**

关键警告：**4 箱试点严重低估**（−22.7%，且 sub0/3/4 三箱 0 增益）；
全 333 箱 per-box median 19.4%、p90 64.9%、max 85.0%，收益集中在大叶箱。
任何 4 箱外推都不成立（本车道已实测）。

## 1. 做了什么

1. **PARITY_CARD 先行**（简版，见 `PARITY_CARD.md`）：对象、两引擎口径、
   成功判据（总叶数 + 总引擎成本均不劣于 M4b 基线）、零数学改动、
   NUMERICAL_ONLY、CAP 只报 BUDGET_EXHAUSTED。
2. **集成引擎**（`scripts/scan_aware_m4.py`）：
   - baseline 模式 = `scan333.solve` 逐行同路径（A0 锚）；
   - aware 模式 = M4b 全盒包络 + f1≥0 区域代换界 `h2m`（ctx829 语义：
     C1 `Δ≥0.833·lo(δ4₁)²/(4 hi x₁)`、C2 `dih₁≥atan√0.833`、signed k=1,2
     区域界），**不重建 AST**：f2″ 以角点值界计算（ρ 单调 + 常数 L_k），
     全浮点外向舍入；h2m 先算、通过即跳过 M4b（成本模型）。
   - 闭叶规则：`h1<0 ∨ h2(M4b)<0 ∨ h2m(aware)<0`，完备析取，aware 树
     ⊆ baseline 树（333 箱实测 0 反例）。
3. **A0**：baseline 4 箱与 `scan333.tsv` 逐位一致（含 vol_rel_err 浮点位）；
   全 333 baseline 同条件重跑亦 333/333 逐位一致（diffs=0）。
4. **A/B 4 箱**：1,431 → 1,106（−22.7%）；sub278 648→323（−50.2%），
   sub0/3/4 平（0.0%，1 叶改由 aware 闭）。
5. **全 333 M4b+aware**（3 分片）：**333/333 DONE**，224,317 → **148,594 叶
   （−33.76%）**；f1 38,679 / f2 68,154 / f2c 41,761；evals 296,855
   （−33.8%）；aware 激活 258,176 节点；f2c 闭叶 41,761 次跳过 M4b。
6. **同条件全量 baseline 重跑**（3 分片）：224,317 叶 / 448,301 evals /
   **2,801.6 CPU·s**；与 aware 对照 **cost 0.721（−27.9%）**，单 eval
   6.25 → 6.80 ms（+8.8%，被叶数下降覆盖）。
7. **验证**（全部 PASS）：
   - 体积守恒：333/333 精确（float 根盒 Fraction 精确相等；对有理根盒
     rel ≤ 1.29e-14）+ 2⁻⁴⁰ 扰动负控被捕获；
   - 确定性：4 箱 fresh-process 重跑 13 字段逐位 + 节点日志逐字节一致；
     4 试点箱跨进程/跨分片 13 字段一致；
   - 50-dps 点 oracle：4 箱全叶 8,848 点 + 条件 3,853 点 + 全量 180 箱
     1,440 点 + 全量 f2c 条件 72 点，**0 违例**（disjunction / aware 界 /
     premise 链三查）；
   - 缩约束负控 b=0.900：sub278 f2c 叶 80 个 f1≥0 点中 **122 个 premise
     违例被检出**（探测器有鉴别力），0.833 运行 0 违例；
   - aware 闭叶余量：h2m ∈ [−0.388, −1.559e-6]，median −3.34e-2，无贴边。

## 2. Lean 侧含义（判词）

- **值得做**（阈值 ≥10%，实测 33.8%）。检查器形态（每 f2c 叶，纯有理）：
  `lo(δ4₁)>0` 证书 + 有理 `lb` + θ 有理下界（`7397/10000 ≤ atan√0.833`）
  + 逐 k 盒 dih 下界或 signed 区域界（有理 sqrt/atan 围栏）
  + `C_hi − Σρ_lo·L_k < 0`。全部单调初等函数在有理点的区间界，
  与 kit `TaylorSecond` 的 `atn_box`/sqrt 围栏同型，**信任类别不变**
  （标准三目标；数学依据 = `delta_ineq_delta4_x_squared2_wide` 定量形 +
  `lindihpi_lt_y_small` b=0.833 + dih 单调 + ρ>0，与 kit-aware 车道
  `DisjLeaf829` 规格同源）。
- 单叶成本：f2c 检查 = O(10) 有理区间运算 + 2–4 个 atan/sqrt 围栏，
  预计与 M4b Taylor-2 叶检查同量级；按叶数投影（M4b 1.92–3.0 s/叶，
  [PROJECTION]）119.6–186.9 → **79.3–123.8 CPU·h（−40–63 CPU·h）**；
  f2c 检查器单价另需证书车道实测。
- 实施建议：全 333 箱统一开启 aware（53 箱零收益但成本极低：4 箱口径
  sub0 型 aware 开销仅为节点数 × 便宜界；无需按箱裁剪）。

## 3. 产物

- `PLAN.md`（实验设计）、`PARITY_CARD.md`（简版）、`AWARE-M4.md`
  （主报告）、`Evidence.md`（E1–E9）、`REPRO.md`、本件。
- `out/`：
  - `full333_aware.tsv`（333 箱逐箱：leaves/leaves_f1/leaves_f2/leaves_f2c/
    evals/guards/depth/wall/cpu/vol_rel_err/aware_active/aware_closed/
    m4b_skipped/base_* /gain）、`summary.json`、`cost_compare.json`；
  - `scan_aware_m4_{a0,ab4,det}.jsonl/.tsv`、`scan_aware_m4_full_shard{0,1,2}.*`、
    `scan_aware_m4_base333_shard{0,1,2}.*`（baseline 同条件重跑）；
  - 节点日志：`nodes_<sub>_aware_{ab4,det,full_shard*,nc}.jsonl`（叶带显式盒
    与闭叶界）、`nodes_<sub>_baseline_a0.jsonl`；
  - 点 oracle：`pointprobe_*.json`、`oracle150_sample.json`。
- `logs/`：a0_ab、cost_compare、det_run、probe_ab4_uniform、probe_ab4_cond、
  probe_nc_control、oracle150_full、volume_full、full_shard{0,1,2}、
  base333_shard{0,1,2}。
- `scripts/`：`scan_aware_m4.py`（新引擎）、`probe_aware_point.py`（oracle）、
  `check_volume.py`、`analyze.py`、`sample_full_probe.py`；复用件
  `hess829.py`、`dih_env.py`、`f829.py`、`rescan_ast.py`、`fastjet.py`、
  `ctx829.py`、`scan333.py`、`oracle_disj.py`、`oracle50.py`（上游原样）。
- `kit/`、`derive/qforms.json`、`inputs/scan333.tsv`、`out/subboxes_829.json`
  （只读输入拷贝）。

## 4. 纪律与边界

- 零 Lean/lake/auto_gate；主仓 tracked 零改动（`git status --porcelain` 空）；
  零新 axiom/sorry/native_decide；未触碰 certtm / Mono* / D 层 hold。
- 计算：3 python 分片（nice -n 19），无 lean 进程；无超时；CAP=30,000/箱
  全程未触发。
- 结论边界：prep-8293089898 的 333 个 break_case 子盒；不外推其它不等式；
  float 研究引擎 + 50-dps 抽查；Lean 化另立证书车道。
- 已知浮点约定：0.833 float（< 833/1000，安全方向）；0.026 与 kit 浮点后端
  同约定（与 scan333 完全一致，A0 逐位锚定）；θ 用 DE 紧 atan 有理级数界。
