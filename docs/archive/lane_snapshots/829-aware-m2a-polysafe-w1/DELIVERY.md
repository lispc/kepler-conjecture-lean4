# DELIVERY — 车道 `829-aware-m2a-polysafe-w1`（2026-12-03）

> 用户 2026-12-03 批「1 2 做」第 1 项：把三种已验证的 829 改进组合成统一
> 原型并**实测**（非相加外推）。零 Lean / 零 lake / 零 auto_gate / 零新
> axiom·sorry·native_decide / 零陈述·定义改动 / 不全量 fleet；主仓 tracked
> 零改动；工作区 `/tmp/829-aware-m2a-polysafe-w1/`。
> **先读 `PARITY_CARD.md`**（实验前写就）；方法与验证细节见 `Evidence.md`。
> 判词限定「当前表示 / 当前引擎 / 当前预算」（AGENTS §7.2）；全 32 格 DONE，
> 无 BUDGET_EXHAUSTED。

## 0. 判词（先行）

**三改进弱次可加、无抵消，组合稳定优于任何单件；「三件套」在全部 4 个
试点箱都是最优单配置。**

统一引擎（同一 R0 基线、同一 Fraction 精确盒、同进程口径，8 配置全矩阵，
`out/matrix.tsv`）：

| sub | R0 | 最优单件 | 最优组合 | 三件套 | HOL pass | 三件套/HOL |
|---:|---:|---|---|---|---:|---:|
| 0 | 1,974 | m2a 1,794（−9.1%） | 三件套 **1,782（−9.7%）** | 1,782 | 2,472 | 0.721× |
| 3 | 4,626 | aware 3,660（−20.9%） | 三件套 **2,994（−35.3%）** | 2,994 | 4,132 | 0.725× |
| 4 | 12,475 | aware 8,470（−32.1%） | 三件套 **7,191（−42.4%）** | 7,191 | 21,382 | 0.336× |
| 278 | 2,807 | aware 1,745（−37.8%） | 三件套 **1,541（−45.1%）** | 1,541 | 28,127 | 0.055× |
| **合计** | **21,882** | aware 15,845（−27.6%） | — | **13,508（−38.3%）** | 56,113 | **0.241×** |

交互作用（实测叶数 vs 加性预测，Evidence E4）：
- **互补为主、重叠有限**：aware×M2a 重叠 0–9.2%（两者同作用于 f2 包络，
  f2c_tight 主导箱重叠最大——百分比不可相加的实证：sub4 −32.1% 与 −13.3%
  相加外推 −45.4%，实测 −41.3%）；polysafe 与两者近似正交（|重叠| ≤31 叶，
  它动切分轴与 f1 侧 Bernstein，不共享 f2 余量）。
- **无任何抵消**：12 个组合格全部 ≤ 其每个单件。
- 增益归因可解释：f2c_plain = f2c_guard = 0（全矩阵），aware 增益全部是
  f2c_tight；f1b 只在 sub278 触发（8 叶替代 ~100+ TM 叶）；sub0 的 aware
  增益 ≈0（全箱 dih1 下界本就在阈值上）——与三个单件车道的机理结论逐一吻合。

## 1. 引擎锚定（统一基线的可信度）

R0 由本引擎同口径重测（**未**复用跨车道浮点基线），并精确复现三个前车道
的独立结果：R0 4 箱 = poly 车道 wide 逐叶一致；aware 4 箱 = disj 车道逐叶
一致；polysafe 4 箱 = poly 车道逐叶一致；m2a sub3 逐叶一致（sub0/4/278
±1~34 叶为 dih 车道 float 盒引擎的盒表示差异，方向量级一致）；unsound
剂量 b=0.900 sub3 = 3,212 与 disj 负控逐叶一致。见 Evidence E2。

## 2. 各箱型最佳组合与 Lean 接口建议

**单配置结论：三件套（aware + M2a + polysafe）在所有箱型最优，不需要按
箱型切换配置**；若按信任面/实现成本分期落地，优先级与箱型依赖如下：

1. **aware（最大单项，−27.6%）**：f2c_tight 叶型。Lean 接口沿用 disj 车道
   §5 规格（`DisjLeaf829`：lo(δ4₁)>0 区间证书 + 有理 lb_Δ + θ=7397/10000
   ≤ atan√0.833 的正切单调证书 + 代入形 f2′/f2″ TM 上界 < 0）。数学依据
   全部为已证定理实例化（delta_ineq_delta4_x_squared2_wide 定量形 +
   lindihpi_lt_y_small b=0.833 + dih 单调 + ρ>0），零新增信任。
2. **M2a（−11.7%，与 aware 叠加后再 −8~10 个点）**：atn 一元盒替换
   （π/4+1/t 归约 + 12 项级数 + 闭式 |atan″| 二阶界）。Lean 侧 = kit
   `atn_box` 的值/二阶通道替换，规格见 dih 车道 `LEAN_SOUNDNESS_SPEC.md`
   M2 节；本车道提供了**精确有理紧 atan 参照实现**
   （`scripts/validate_exact.py: atn_box_tight_exact`，有理截断界 + √3 有理
   bracket），可直接作为 Lean `decide` 形态的对照。
3. **polysafe（−2.1% 合计，但 sub278 型箱 −7.9%，且与 aware 叠加
   −44.6%）**：两个独立成分——
   - safegrad 轴（f1 近闭用 f1 梯度轴，f2 近闭回退 widest）：纯切分策略，
     **零信任面**（切分不改变闭叶判据）；树编码与 HOL `Iarg_bisect/
     Iarg_facet` 形状兼容（poly 车道 §5-4）。
   - f1b Bernstein 闭包：仅 sub278 型（f1 主导 + 角区）受益；叶证书 =
     箱角 + 声明，检查器由角点精确重算 1,215 有理系数验 max<0（纯有理
     算术，kernel decide 友好；实测 ~58 KB/叶、Python 精确重算 0.6 s/叶）。
     **只在 TM 双失败且深度 ≤6 处触发**（本车道实测：sub0/3/4 各 127 张
     网 0 闭合、开销 ≤96 s/箱；sub278 8 张闭合）。
4. **不建议**：按箱型自适应切换配置（三件套已全域最优，切换只省
   aware 的 aw_wall 开销——sub0 型箱 aware 每节点 +2 TM 构建换 −0.2%
   叶数；若 Lean 侧代入形证书检查成本敏感，可在「f2c 激活率 ≈ 0」的箱
   关闭 aware 代入，省 ~45% wall，叶数代价 ≤0.2%）。

组合 soundness（闭叶完备性）：叶判据 = hi(f1)<0（全盒）∨ hi(f2)<0（全盒）
∨ hi(f2′/f2″)<0（f1≥0 区域，C1/C2 链）∨ Bernstein bmax<0（精确有理，
全盒 f1<0）；case split 完备、无区域丢弃；体积守恒可作 checker 整体健全
性条件（本车道 33/33 run 精确成立）。

## 3. 验证（全部 PASS；细节 Evidence E6）

- 确定性：4 格双跑节点日志逐字节一致 + 结果 JSON（除 wall）一致。
- 覆盖：33/33 run 精确体积守恒 + 叶路径前缀自由 + 叶⊆根箱；扰动 2⁻⁴⁰
  负控 4/4 检出。
- 50-dps 点 oracle：sound run 抽样 4,704 点 0 违反（含 f2c premise 逐点
  验证）；unsound 剂量 b=0.900 负控 57/240 premise 违反，探测器 firing。
- 精确有理后端抽样复核：444 叶（f1 144 / f2 192 / f2c_tight 84 / f1b 24）
  0 失败；m2a 配置用精确有理紧 atan 镜像（同数学、非同代码路径）。

## 4. 成本与 PARITY 回填

- float 研究引擎：4 箱 wall R0 2,038 s → 三件套 2,944 s（+44%；aware 代入
  形构建占 44%）；evals −38.2%；cert 节点数 −30%。
- D5 投影 [PROJECTION]：13,508 叶 × 1.92–3.0 s/叶 = 7.2–11.3 CPU·h vs HOL
  同 4 箱 9.53 CPU·h = **0.76–1.18×**（R0 口径 1.22–1.91×；aware 单件口径
  0.89–1.39×）。三件套把 4 箱投影压到 1× 带内；单叶 packed 成本（代入形
  /f1b 叶）待证书车道实测回填。
- D1 回填：4 箱合计叶/HOL pass 0.390× → **0.241×**；sub0/sub3 两箱
  0.72×（此前 >1× 的 sub3 已压到 1 以下）。不外推全 333（§7.2）。

## 5. 产物清单

- `PARITY_CARD.md`（实验前）；`DELIVERY.md`（本件）；`Evidence.md`；`REPRO.md`
- `scripts/`：`uni829.py`（统一引擎）、`run_matrix.py`、`run_worker.sh`、
  `make_tsv.py`、`ncheck.py`、`oracle50.py`、`validate_exact.py`、
  `determinism.sh`；复用件 `ctx829.py`、`dih_env.py`、`bernstein.py`、
  `bb_strat.py`、`f829.py`、`fastjet.py`、`oracle_disj.py`、
  参照件 `bb829_baseline.py`、`bb_compare.py`
- `out/`：`matrix.tsv` / `matrix.json`（8 配置 × 4 箱 + 交互作用）、
  `result_<sub>_<cfg>.json` × 33、`nodes_<sub>_<cfg>.jsonl` × 33（全节点
  原始日志：叶带显式盒 + 分裂轴 + 闭包界，open 节点带 h1/h2/h2m 与轴）、
  `oracle50_sound.json` / `oracle50_unsound.json`、`a_poly_extract.json`（复用）
- `inputs/`：subboxes_829.json + 三前车道 DELIVERY 存档 + aware 结果存档
- `logs/`：worker_w0–w7.log、determinism.log、ncheck.log、oracle50.log、
  validate_exact.log
- `jobs/`：8 个 worker 任务清单（负载均衡记录）
- `SHA256SUMS`（0 symlink）
