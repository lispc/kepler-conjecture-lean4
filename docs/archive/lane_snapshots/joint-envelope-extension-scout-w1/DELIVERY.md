# DELIVERY — joint-envelope-extension-scout-w1（2026-11-19，零 Lean 数值/数学侦察）

> 车道判词均为**数值侦察结论**，不是证明。所有全局极值 = ESTIMATE（分层扫描 +
> 坐标下降 + mpf 60 dps 抛光 + argmin 处 ±1e-9 区间 iv 局部包围）；一切蕴涵算术与
> a_req 为**精确有理**。评估器 = `restcore.py`（nli-rest-math-audit-w1 转写原语，
> b0-joint-envelope-w1 复校 12 pin；lmfun factor-2 已由 gamma4X 的 clamped-lfun
> 写法天然正确）。交叉验证：#147 余量复算 3.0204879e−4 vs g4feas 公布 3.0205e−4 一致。
> 主仓零改动；本目录无 patch.diff（侦察车道）。

## 0. 判词总表

| 代表 | 判词 | 一句话理由 |
|---|---|---|
| R1 ox3q1h #147（(d,g) 平面） | **NO-GO（结构否证，ESTIMATE）** | 任何仿射 (dihY,γ4) 平面的可达上界 max≈−1.3116e−1 < 所需截距 a_req=+5.3435e−3；γ4+s·d 的最小点恰是 y-仿射项 A 的最大点（完全反相关） |
| R1' ox3q1h 全角（(d,g,y) 平面族） | **本次暂缓（不经济）** | 184 条 γ4 合取碎成 **125 个 record-group**（共享 slope+affine+y1 槽），共享因子仅 **1.47×**；且 B0-宽平面截距差 1e−2–1.4e−1，包络误差吃掉余量 |
| R2 QITNPEA1 六族（并盒常数平面 γ4 ≥ 23/2000） | **GO（数值，ESTIMATE）** | 真并盒 min γ4 ≈ +1.6989e−2（iv 局部证），一张常数面覆盖 1_0/1_1/2_0 三条在案债（及 1_2/2_1/2_2），证书余量 ≈ +5.5e−3 |
| R3 QITNPEA9939613598 | **单独走（不并入并盒面）** | 斜率 −0.00609451 < 0 使常数面在 d_hi=2.228 处精确短缺 −6.66e−3；斜率匹配平面 a=23/4000 可服务（余量 +5.7e−3 ESTIMATE）或直证 |
| B0 L1/L3/L5 → 三个代表盒外推 | **否证（精确算术 + ESTIMATE 输入）** | 三平面截距均远低于代表的 a_req（见 §5），不可复用 |

**SORRIED 不变**：51 = Assembly 50 nli + 1 hLP，Text 0。本车道零 Lean、零 patch。

## 1. 方法与代表盒选择

- R1 = ox3q1h 合取 #147 = `conjuncts.json[147]` ↔ PA25:242（raw 字符串逐字一致已核）：
  盒 y1∈[2.53635, 2.5527]、y2,y3,y5,y6∈[2, 2hmin]、y4∈[2, hminus/4+7/4]；
  陈述 γ4 − 0.090009·dihY − 0.013837·y1 − 0.073665·(y2+y3+y5+y6) + 0.755879 > 0。
  盒完全位于 lmfun 折面 y1=2.52 之上（内部光滑）。
- R2 = 非 fat1 QITNPEA：`bank_QITNPEA1_1_1`（w=2，y3,y4∈[2hmin,2hplus]），并扩到
  全族六条做共享分析（1_0/1_1/2_0 在案；1_2 属并行车道，仅计数值覆盖，不动其误差账；
  2_1/2_2 树内已证）。
- R3 = `bank_QITNPEA9939613598`（唯一带 dihY 斜率的非模板 QITNPEA 在案债）：
  γ4 − 0.00457511 − 0.00609451·dihY > 0 ∨ rad2>2，盒 y4∈[2hplus,√8]。

## 2. R1 详情：ox3q1h #147

- 直接余量复算：min H = **+3.0204879e−4**（argmin (2.53635, 2.46352, 2, 2, 2, 2.46352)，
  iv [3.01965e−4, 3.02133e−4]）— 与 g4feas 公布 3.0205e−4 一致。
- 精确量：A_min = −0.0053435131（⇒ 斜率匹配平面所需截距 a_req = +5.3435e−3）；
  A_max = +0.13146753（在角点 c₀=(2.53635, 2⁵) 取到）。
- **(d,g) 平面不可能性**：对任意斜率 s_k 的服务上界 B(s_k) = γ4(c₀)+s_k·d(c₀)+(s_j−s_k)·d̂
  （s_k≥s_j 取 d̂=d_hi=1.46373；s_k≤s_j 取 d̂=d_lo=0.98647）在 [−0.5,0.5] 网格上
  max = **−1.31159e−1**（在 s_k=−0.09 取到）≪ a_req。物理图像：min(γ4+s_j·d)=−0.13116 的
  点正是 A=A_max 的角点；F+A 反相关幅度 0.137，而 (d,g) 平面把 A 的信息全部丢掉。
  输入为 ESTIMATE，但缺口 0.136 比评估器误差（~1e−10）大 9 个数量级。
- ** census**：184 条 γ4 合取、44 个斜率组；按 (slope, γcoef, bumps, affine, y1槽) 归并 =
  **125 record-group**，组内 a_req 全部一致（无需再分）；共享因子 1.47×。
  B0-宽平面截距损失实测：s=−0.090009 时 min_B0 F = −0.14297（子盒 −0.13116）；
  s=+0.129913: +0.17874（组 a_req 上限 0.269）；s=−0.0469: −0.0644（组上限 0.0723）；
  s=+0.065103: +0.0896（组上限 0.177）。**没有任何 ox3q1h 斜率组能被 B0-宽截距覆盖**。
- **判词**：ox3q1h 全角的 (d,g,y)-空间联合包络 = 125 张量级分片仿射面（远超每盒 4 张的
  经济线，且多数盒跨 y1=2.52 折面），本次**暂缓**；这不否定整类路线——单盒直证或
  g4port 引擎（230 条 7,318 叶 ESTIMATE）仍是 ox3q1h 的候选。#147 本身的正解 =
  它自己的陈述（或 (d,g,y1,Σ) 坐标下的"平面"= 自身）。

## 3. R2 详情：QITNPEA1 族并盒常数平面（GO）

- 真并盒 U：y1∈[2hmin,2hplus]、y2,y5,y6∈[2,2hmin]、y3∈[2hmin,√8]、y4∈[2,√8]
  （六条族盒的超集，纯有理端点比较可证）。
- min γ4(U) = **+1.6989288e−2**（ESTIMATE，iv [1.69892e−2, 1.69894e−2]；
  argmin (2.46352, 2, 2.52, 2, 2, 2)，角点 Δ_min ≈ +177 无 junk）。
- 候选面（显式有理系数）：**γ4 ≥ 23/2000 = 0.0115**（常数面，s_k=0）。
- 服务算术（精确有理）：w=2 成员 a_req=0.0114 ⇒ 余量 +1.0e−4；w=1 成员 2_0
  a_req=0.0057 ⇒ +5.8e−3；全部六条 ⇒ 每张 +1.0e−4。证书自身余量（ESTIMATE）
  = min γ4 − 0.0115 ≈ **+5.5e−3**。
- **一条证书闭三条在案债**（nliRestQITNPEA1_1_0 / _1_1 / _2_0），数值上亦覆盖 1_2
  （并行车道目标，协调见 §7）与已证的 2_1/2_2。
- **最小形式化义务**：
  1. ∀ y∈U, γ4fgcy y lmfun ≥ 23/2000（唯一超越核证书；U 跨 y1=2.52 折面 ⇒ 证书法须
     分段或原生处理分段权重）。候选路线：g4port 二阶 Taylor B&B（Jet3 gate 未过，
     叶数 ESTIMATE）；或 §1.18 代数化机器（需按 t̂ 重锚，bB+ G3 失败件未修）。
  2. ΔX 下界（junk/definedness）：角点 Δ_min ≈ +177（float ESTIMATE）→ 多项式
     下界证书（Bernstein/区间，廉价）。
  3. 有理 glue：γ4 ≥ 23/2000 ⊢ γ4/2 ≥ 23/4000 > 57/10000（linarith 级）。
  4. 盒端点：`nb17_two_hminus_bounds`（树内已有）+ √8 槽的有理夹逼。
- 注：dihY 维度对本族**无用**（s_j=0）——"联合"在此退化为共享常数 γ4 下界；
  复用收益来自并盒 + 常数面，不来自 dihY trade-off。如实报告。

## 4. R3 详情：QITNPEA9939613598

- 修正盒（与 HOL ineq.hl:804 一致，PA21:714 实为 `2*hplus ≤ y4`，见 §6 ERRATA）：
  H min = **+6.8917e−3**（ESTIMATE，iv 佐证；argmin (2.46352, 2, 2, 2.6508, 2, 2)，
  rad2=1.838<2）；dihY∈[1.34065, 2.22826]。
- 与 B0 L3 同斜率（−0.00609451）但 L3 截距 −0.0142852 < a_req 0.00457511（差 0.0189，
  精确算术）→ 不可共享。并盒常数面亦不可（§0 表：−6.66e−3，精确）。
- 建议：斜率匹配平面 γ4 ≥ 23/4000 − (−0.00609451)·... 即 g + s_j·d ≥ 23/4000
  （= 0.00575；服务余量 +5.7e−3 ESTIMATE，证书在其自身盒上），或直接证该合取。
  单债，无跨债收益。

## 5. B0 L1/L3/L5 外推检查（精确算术，输入 ESTIMATE）

对三个代表盒的服务条件 a_k + (s_j−s_k)·d̂ + A_min > 0 全部失败：
L1（0.161517, s=0.119482）：#147 侧需 A_min>0.216（实际 −0.00534）；1_1 侧
0.161517−0.119482·1.58277−0.0114 <0；R3 侧同理负。
L3（−0.0142852, s=−0.00609451）：#147 需 0.165；R3 需 0.00458（差 0.0189）。
L5（−0.00569, s=0）：#147 需 0.168；1_1 需 0.0114（差 0.017）。
⇒ **B0 三张面不可外推**（与工单"不预设 L1/L3/L5 可直接外推"一致；根因是截距按
B0 自己的 (s,a_req) 云贴线拟合， Representatives 的点远在覆盖线之上）。

## 6. ERRATA（本车道）

- **撤回** 07:05 前后的一次误判：曾从一次工具读取认定 PA21:714 为
  `2 * hminus ≤ y4` 并推出"陈述与 HOL 不符 + 数值反例"。经 `sed`/python 直接复核，
  该读取有误；PA21:714（与 HEAD、HOL ineq.hl:804）均为 **`2 * hplus ≤ y4`**，
  陈述无 transcription 错误。误读期间生成的"反例"（H=−2.94e−3 ∧ rad2=1.778 于
  y4=2.52）属于**错误盒** [2hmin,√8] 上的计算，对该债无效，仅作留档
  （scripts/verify_9939613598.py，logs/verify_9939613598.log）。教训：陈述核对以
  `sed -n`/`python find` 落地复核为准，不凭单次分页读取。

## 7. 协调与边界

- 并盒平面 γ4 ≥ 23/2000 数值上覆盖 **QITNPEA1_1_2（fat1）** 的盒。并行车道
  `nli-algebraize-fat1-scout-w1` 正在为其建 6-slab 误差账——是否用并盒证书替代/
  接续由编排者裁决；本车道未动 fat1 的任何误差账。
- 未提取陈述的债（ZTGIJCF4 11 条、GLFVCVK4、cell3 四条、PEMKWU、IXPOTPA、
  TXQTPVC、TEWNSCJ、RQWUDDU、kcb 等）未进 (s,a_req) 云；ox3q1h 结论不外推给它们。
- 不宣称 35 债覆盖；不宣称任何路线覆盖数/加速比。
- `partial_convex_max`（m_verifier.hl 经 multivariate_taylor-compiled.hl:3237）适用
  条件 = 沿坐标 j 二阶偏导 ≥0（逐坐标凸）+两面界；对 γ4 在 B0 已被 §1.12 否证，
  在小子盒上需逐盒二阶导符号证书（g4-hessian 的闭式可服务）。Hales revision §5
  机制 = sharp 点锚定的单向 √/arctan 有理夹逼（局部紧），与本侦察的每盒证书口径
  相容，但无免费整盒推论。

## 8. 复跑

```
cd /tmp/joint-envelope-extension-scout-w1
python3 scripts/extract_ox3q1h.py      # census + 精确 a_req（data/ox3q1h_*.tsv）
python3 scripts/env_scan.py            # R1/R2/R3(初版, 盒误) 扫描（logs/env_scan.log）
python3 scripts/env_scan_extra.py      # R3 修正盒 + 真并盒 + 族成员 + B0-宽 F_s（logs/env_scan_extra.log）
python3 scripts/covering_table.py      # (s,a_req) 云 + 服务算术（data/covering_table.tsv）
python3 scripts/impossibility_147.py   # #147 的 (d,g) 平面上界扫描（logs/impossibility_147.log）
python3 scripts/verify_9939613598.py   # 撤回误报留档（错误盒上的 iv 计算，对真债无效）
```

## 9. 文件清单

- `scripts/`：extract_ox3q1h.py、env_scan.py、env_scan_extra.py、covering_table.py、
  impossibility_147.py、verify_9939613598.py（留档）、restcore.py + b0lib.py
  （自 b0 快照复制，未改）。
- `data/`：conjuncts.json（g4feas 复制）、ox3q1h_census.tsv、ox3q1h_slope_groups.tsv、
  covering_table.tsv、assembly_nli_sorry_list.txt。
- `logs/`：上述全部运行日志。
- 无 patch.diff（零 Lean 侦察车道，不伪造）。
