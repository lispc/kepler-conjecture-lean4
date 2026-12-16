# DELIVERY — 车道 nli-prep-w1（重启波）

2026-10-27。基线 `62888c6dd1205daf70e914f7125fba31583fdc30`（BASE_COMMIT.txt；
死前基线 `848d1fba` 为其祖先，`pipeline/` 两点间零漂移已核）。工作区
`/tmp/nli-prep-w1/repo`（cp -Rc APFS 克隆，含 .lake 热缓存；主仓 tracked 零改动）。

## 结论一览

| 项 | 结论 |
|---|---|
| 全案 4M 重解 | **19 残叶逐字复现**（TM att=36160 与死前完全一致；残叶集合 set-identical） |
| 关键发现 | 4M 平台期的「残叶」是**从未被直接求值的队列前沿盒**——预算耗尽时刚被二分入队；逐盒求解立即大量闭合 |
| 已闭叶 | **10/19 完整闭合**（leaf 9–18），其余 9 叶体积覆盖率 10–77%（精确有理体积账，§3a）；级联 c1–c3 共闭 **566+ 盒** |
| 精确复核 | round1 88,814 叶 + c2 375,626 叶 + c3 1,088,167 叶全 PASS（§3a 表）——**零 FAIL**（复核器先经历史假证书 0/16 阴性对照） |
| rad2X 样板链 | **E2E 全通：构建+探针标准三**。`CQITNPEAv2Rad2xSample_pos depends on axioms: [propext, Classical.choice, Quot.sound]`（8664 jobs 热缓存 fresh，新件 3.7s） |
| leaf17/18 闭叶发射 | **StageA/B 路线 E2E 全通**：`CQITNPEAv2Leaf17_pos` / `CQITNPEAv2Leaf18_pos` 同标准三——eta sqrt 支闭叶的完整 gen-11 链首次走通 |
| 精确复核总计 | **474 证书 / 1,552,607 叶全 PASS 零 FAIL**（含历史假证书阴性对照 0/16 与原案交叉抽查 13,285 叶） |
| 单调性通道 | **数学为真**（rad2X 对 y1..y6 严格递增，差分 30/30 正）；区间证书外推深度 7–8 可证 ⇒ 枚举不可行；**符号因式分解 = 下一波精确交接**（§4） |
| 障碍核心 | 未覆盖体积主体 = leaf 0 大盒的多曲面包络区（rad2X=2 曲面上方 324 盒 rad2x 永不可闭；eta/gamma/var_lt 曲面同域穿行）；c3 开放盒逐支精确诊断：全支跨 0/INDET + var_lt 全假（§3c） |

## 1. rad2X 支样板链（任务件 1，全链已到发射）

- 判据还原（符号执行 case RPN）：disj1 ≡ `2 − rhoX(y²)/(4·deltaX(y²))` 即
  bank 支 3 `yOfX rad2X < 2` 本形；纯多项式 + 常数除，无 sqrt/atan/ite。
- 样盒：hminus 全程 × y1∈[2.4, 2.4+1/128] × y2..y6∈[2, 2+1/128]（低角
  rad2X=1.5，离曲面裕量 0.5）。bb_arb 根盒直闭 1 叶（hit=main）→
  `verify_exact.py` PASS → `emit_lean` plain gen-11 →
  `Kepler.Interval.Cases.CQITNPEAv2Rad2xSample_pos`（disj 形，varLt 0 0 恒假占位）。
- **经验**：rad2x 判据在宽盒不可证（deltaX/rhoX 展开形依赖宽度灾难：
  w=1/80 判据区间仍 [−0.059,+0.66]，w=1/100 才定号）——**样板盒必须远离
  rad2X=2 曲面**；曲面层归单调性通道（§4）。
- 求解器语义钉死：收叶判据 = 命中支 prog 区间下端>0；var_lt = 分子分母精确
  交叉相乘；**cert 只在 rc=0（整盒闭合）写盘，rc=2 只打印未闭叶** ⇒ 逐盒
  求解法是本波证书策略（这是 spbug2 修复后求解器的既定行为，未改动）。
- 反例发现：rad2x 独立案整盒跑在 y1≥2.63 ∧ y2..y6≥2.58 处 rad2X≥2（真实
  COUNTEREXAMPLE，rad2x 支不盖全盒的正面证据）；哑 var_lt [0,0] 关停单目标
  早退会导致死区无限二分 → jetsam（rc=137），**rad2x 案必须逐盒小预算跑**。

## 2. 精确有理复核器（sound 纪律工具，`tools/verify_exact.py`）

- 全程 `Fraction` 无舍入区间求值；算子 = 多项式/div（分母跨 0→INDET）/
  sqrt（负底→INDET；isqrt+Newton 夹逼 <1e-35）/abs/atan（单调端点+半角归约+
  交错级数夹逼；π 走 Machin，宽 4.25e-50）/结构化 ite（<与 eq 双模式、跨 0
  取两支并集）；var_lt 判据按求解器同款分子分母交叉相乘。
- 验证三重：①数学核 20 项对拍 mpmath 80 位参照全过；②历史假证书阴性对照
  0/16 复现 nli-b 证伪；③浮点 2 万点抽查互证（leaf17 disj0 全正）。
- 坑：证书括号紧于对拍参照精度时，float 转换后严格不等号必死（参照须比
  括号宽 2+ 数量级）。

## 3. 切界叶 prep 通道（任务件 2）

### 3a. 逐盒级联（prep 剖分的可执行形态）

19 残叶逐盒求解（case.box=残叶盒，裸区间 100–200k 节点）→ 新前沿再逐盒 → …

| 轮 | 盒数 | 闭合 | 精确复核 |
|---|---|---|---|
| c1（19 残叶本体） | 19 | **9 整叶闭**（leaf 9–18） | 88,814 叶 PASS |
| c2（leaf 0–8 的 c1 前沿 128 盒） | 128 | 85 闭 / 43 开（**leaf 9 全前沿闭合 ⇒ 完整闭叶**） | 375,626 叶 PASS |
| c3（c2 前沿的 511 孙盒） | 511 | **380 闭 / 131 开** | 1,088,167 叶 PASS |

**精确复核总计：474 证书 / 1,552,607 叶全 PASS，零 FAIL**
（round1 88,814 + c2 375,626 + c3 1,088,167；另 rad2x 样板 1 叶 + 原案
交叉抽查 13,285 叶）。

**体积账**（精确有理，`tools/coverage.py`；兄弟盒互斥、并=父盒）：
leaf 9–18 = **100%**；leaf 0–8 = 10.3% / 34.3% / 8.8% / 16.8% / 48.8% /
76.6% / 37.5% / 26.2% / 75.0%；19 残叶总体积覆盖率 **17.94%**。
未覆盖主体 = leaf 0（占残叶总体积一半的大盒）的多曲面包络区。

闭合叶的命中支分布（c3 的 305,608 叶 + c2）：main（eta_y1y2y6）与
disj:0（eta_y1y3y5）为主 + var_lt 三支；**rad2x 支（disj:1）与 gamma 支
（disj:2）在残叶层零命中**（前者曲面层裕量 < 依赖宽度，后者 ite 守卫
跨 0 球算术不可判——尽管精确求值器在 leaf16 类盒证明 gamma 严格正
[+0.53,+0.81]）。TM 命中过不了精确闸（leaf17/18 首跑 hit=tm，改裸区间
重跑拿 disj:0）。

### 3b. 单调性通道（本波核心研究项）

- **数学事实**：rad2X 对 y1..y6 在残叶内严格递增（有限差分 30/30 正，
  梯度 0.15–0.47；抽查点含 leaf 0 盒内随机 5 点×6 维）。
- **曲面结构**（低角/高角 rad2X 精确点值）：leaf 0–6 低角 <2< 高角
  （rad2X=2 曲面穿盒）；leaf 7–9 低角 >2（整盒曲面上方，rad2x 永不可闭）。
- **证书障碍的精确量化**：G_i := rhoX_i·deltaX − rhoX·deltaX_i（单调性条件
  ∂rad2X/∂y_i > 0 ⟺ G_i > 0，deltaX>0）。纯区间证书的宽度/真裕量比随细分
  **超线性衰减**：66.5（w≈0.10）→ 9.98（0.005）→ 3.61（3e-4）→ 1.28（3e-5），
  外推深度 7–8 可证 ⇒ 曲面层需 2^40 级枚举，**枚举路线不可行**。
- **下一波精确交接**：G_i 的符号因式分解。结构：A=x1x4, B=x2x5, C=x3x6，
  rhoX = −(A²+B²+C²) + 2(AB+AC+BC)，rhoX_{1,4} = 2·(x4|x1)·(B+C−A)，
  rhoX_{2,5} = 2·(x5|x2)·(A+C−B)，rhoX_{3,6} = 2·(x6|x3)·(A+B−C)；
  目标 = ∀ y_i≥2（x_i≥4）: G_i > 0 的一条 Lean 私件（degree-6 多项式在
  物理域上的正性分解），一条覆盖全部曲面层盒，「端点即极值」随后机械化。
  实验数据（tools/mono.py + 本节比值表）即规格书。

### 3c. 硬核的分支归属

c2 前沿的开放子盒按 rad2X 曲面分类（低角/高角点值）：整盒曲面下 35
（rad2x 可闭）、**整盒曲面上 324**（rad2x 永不可闭，须 eta/var_lt/gamma）、
穿面 152。eta 系支（main/disj0）各只涉 3 变元（y1y2y6 / y1y3y5），曲面
剖分条件远好于 rad2x 的 6 维曲面——c3 的闭合主力正是它们。

## 4. 发射路线记录

- rad2x 样板：plain gen-11（v1 算子集直发）——**模块已入工作区**
  `lean/Kepler/Interval/Cases/CQITNPEAv2Rad2xSample.lean`。
- eta 支闭叶（leaf 17 例）：`--fill --stage-a` 出驱动（1 叶 4 pos 目标
  136 sqrt 槽）+ manifest（7 goals），`lake env lean --run` 跑 params
  （解释跑 5:40+ CPU 进行中，见 PROGRESS）→ StageB `--bbg --disj-gd`。
- leaf 10–12 的大 certs（74976/9856/3392 叶）：发射代价大（每叶一 decide），
  建议下一波求解时用更大预算收 1–2 叶整叶 cert，或 `--shard-leaves` 分片。

## 5. 阻塞点（环境）

1. ~~锁~~：**已解除**——A2 巨件被 jetsam 击杀一次（Shard2672, rc=137）后重试，
   我方三个小模块在其重试间隙全部过锁完成构建+探针（`out/build_*.log`）。
2. 根盒减残叶部分的证书：4M rc=2 不落盘（§1 语义），完整根盒 cert 需
   静态剖分逐盒收（APPLY.md §2.3）。
3. 下一波起点：c3 的 131 开放盒（`out/c3/*.log` rc=2 条目，c4 前沿）——
   级联脚本模式（`cascade2.sh`/`cascade3.sh`）直接换目录复用。

## 交付物清单（本目录）

- `DELIVERY.md`、`APPLY.md`、`PROGRESS.md`、`BASE_COMMIT.txt`、`MD5SUMS`
- `e2e_rad2x/`：样板模块、case、cert、StageA 驱动+manifest、构建+探针日志
- `cases_res/`：round1 闭叶（leaf10–18）case+cert；`cases_res/c2/` 级联证书
- `maps/`：19 残叶逐支精确区间诊断（`diag_cheap.txt`、`diag_disj2.txt`）、
  残叶盒（`residual19.json`）
- `tools/`：`verify_exact.py`（精确复核器）、`mono.py`（单调性）、
  `boxscan.py`（盒扫描）、`diagnose.py`（诊断）
