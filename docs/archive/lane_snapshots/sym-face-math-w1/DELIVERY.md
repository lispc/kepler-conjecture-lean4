# DELIVERY — sym-face-math-w1（WKGUESBsym Face 旁路数学侦察 + 4 case var_lt 数据债修复）

车道 `sym-face-math-w1`，2026-11-20。纪律遵守：**零 Lean 编译**（无 .lean 编译、无 #check 探针——
全部论证用纯 Python Fraction + mpmath 40–60 dps + bb_arb 有界单进程探针完成）；
主仓 tracked 零写入（emit_rpn/emitters 只读使用，产物全部落 /tmp 与本快照）；
certtm 未接触；shell 检索一律 `~/.kimi-code/bin/rg`。
证据分级：[exact] = Fraction 精确（多项式/分支判定）；[interval] = bb_arb/区间工具实测；
[sampled] = mpmath 40–60 dps 采样（FD 噪声 floor ≪ 报告值）；EST = 带锚外推。

---

## 0. 一句话判词

**任务 B（var_lt 数据债）：DONE——4 case 全部修好并通过形状级自检（AFTER == bank 方向逐位、
BEFORE == bank 反向逐位；box/prog 与 recost 快照逐字节相同）。**
**任务 A（Cert A 四条单调归约）：数学 GO（四条全真，裕度 +0.0926..+0.0946，比侦察口径更干净
——侦察的 3 条负 d2 被证为 float64 伪象）；但「旁路便宜 50–70×」的成本口径不成立：
唯一可行的载体（无 guard 闭式 + branch-pure 分片证书）实测可行（子片 1,597 叶、大片 A
45,297 叶双 CLOSED——翻案 AD 直证 NO-GO 的机理层），但叶数对片内裕度超线性
⇒ 全盒覆盖 ~60k–200k 叶 ≈ **700–2,200 CPU·h = 主路平价或更差，不是 15–25 CPU·h**。
建议：主路 F2b 仍为参考路线；旁路降级为「等两个便宜探针（P0-a 纯覆盖枚举 / P0-b 叶率
实测）再裁决」，P0 前不批 L0a 施工。**

---

## 1. 任务 B：4 case var_lt 数据债修复（机械管线，全绿）

### 1.1 修复 commit 定位（步骤 1）

- 修复 commit = **`392517111`**（2026-10-26 13:06，`git merge-base --is-ancestor` 确认在 HEAD 内）。
  diff 位：`pipeline/interval/emit_rpn.py:1018-1028`——`<` 析取项的 var_lt 端点写反
  2 行修复：`var_lts.append((expr[1][1], expr[2][1]))` → **`var_lts.append((expr[2][1], expr[1][1]))`**
  （注释原文：`orient_cmp("<",a,b) = sub(b,a)：lo=a=expr[2], hi=b=expr[1]`）。
- 修后生成器 = 现行 `pipeline/interval/emit_rpn.py`（HEAD 状态，零改动只读使用）。
- 方向契约（源码行引）：**`var_lt [i,j]` 的语义 = 析取项 `y_i < y_j`**——
  bb_arb 侧 `bb_arb.c:3356-3367`（关叶条件 hi(y_i) < lo(y_j) ⇔ 全盒 y_i < y_j）；
  Lean 侧 `CertDisj.lean:44`（`DisjGoal.eval (.varLt i j) ρ = ρ i < ρ j`）与 `:49`
  （`check = Dyadic.blt (box i).hi (box j).lo`）。

### 1.2 重发 4 case（步骤 2；产物 → 本快照 `emit_raw/` + `cases_fixed/`）

现行生成器重发（`--ids` 4 条 → `/tmp/sym-face-math-w1/emit_raw/`，零主仓写），
再按 **recost 同款端点规则** 窄化（`work/narrow4.py`，规则逐字复制自
`nli-recost-w1/scripts/narrow_cases.py`：2.4→2.4635、2.6→2.46352、1.2→1.23175、1.3→1.23176，
2^-30 网格外扩）→ `cases_fixed/`。

**关键保真事实**：重发 case 与 recost 快照（侦察用 `cases_narrow/`）**box / vars / prog /
prog-析取项逐字节相同**（4/4 [exact，json 逐字段比对]）——即 recost 的成本模型数字
（1,279 s、92,952 叶等）对修后 case 原样适用；唯一差异 = var_lt 方向。

### 1.3 before/after 方向对照 + 形状级自检（步骤 3；`work/verify_varlt.py`）

自检**不是纸面断言**：直接调用**真实发射管线代码** `emit_lean.build_goals(case, rpn)`
（`emit_lean.py:224-247`，`--disj-dummy` 路径的 RPN 配置）产出真实 Lean goal 文本，
与从 HOL 源 `reference/flyspeck/text_formalization/nonlinear/ineq.hl`（idv 行 183/223/281/1193）
正则抽取的排序析取项对照；bank 侧 `PackingAuto21.lean:321-322/:339/:348-350/:511-512`
逐字引用同一 HOL 数据（已对表）。

| case | BEFORE（repo 现状，2026-10-23 发射） | AFTER（修后发射+窄化） | bank 陈述方向 | 自检 |
|---|---|---|---|---|
| TSKAJXY-WKGUESB_sym | `[3,2],[5,2],[6,2],[4,1]` ⇔ y3<y2∨y5<y2∨y6<y2∨y4<y1 | `[2,3],[2,5],[2,6],[1,4]` ⇔ **y2<y3∨y2<y5∨y2<y6∨y1<y4** | 同 AFTER（ineq.hl:286-287） | AFTER==bank 逐位（含顺序）；BEFORE==bank 反向逐位 |
| TSKAJXY-IYOUOBF_sym | `[3,2],[5,2],[6,2]` | `[2,3],[2,5],[2,6]` | y2<y3∨y2<y5∨y2<y6 | 同上 ✓ |
| TSKAJXY-RIBCYXU_sym | `[2,1],[3,1],[4,1],[5,1],[6,1],[3,2],[5,2],[6,2]` | `[1,2],[1,3],[1,4],[1,5],[1,6],[2,3],[2,5],[2,6]` | y1<y2..y1<y6, y2<y3∨y2<y5∨y2<y6 | 同上 ✓ |
| QITNPEAv2_4003532128 | disj[3..5] = `[3,2],[5,2],[6,2]` | `[2,3],[2,5],[2,6]`（disj[0..2] prog 项不动） | y2<y3∨y2<y5∨y2<y6（:512） | 同上 ✓ |

输出 `logs/verify_varlt.log`：**VERDICT: ALL 4 CASES DIRECTION-FIXED AND BANK-CONSISTENT**。
发射链端到端语义对齐：`build_goals` 从同一 disj 数组取 `(.varLt i j)` goal 项（逐条核对
goal 文本含该 tag），`DisjGoal.eval` 展开为 `ρ i < ρ j` ⇒ AFTER case 发射出的 Lean 证明
与 bank 陈述同向可粘（BEFORE 则端到端自洽地证错向命题——与侦察 §2 结论一致）。

**结论（任务 B）**：数据债已修；4 个修后+窄化 case 在本快照 `cases_fixed/`，可直接进
F2b 发射链（成本口径不受影响）。无 CEX 风险维持侦察结论（主支全盒正，HOL 无析取版 QED
13,337 s 外部锚）。

---

## 2. 任务 A：Cert A 四条单调归约——数学稿

### 2.1 对象与结构（全部源码行引）

- γ4 = `gamma4fgcy y1..y6 lmfun`（`PackingAuto20.lean:123`）= volY − vol4f：
  volY = √Δ(y²)/12（Δ = `deltaX`，`SphereKit:46`）；
  vol4f = (2mm1/π)·[4×solY] − (8mm2/π)·[Σ_{i=1..6} lmfun(y_i/2)·dihY_i]（`PackingAuto20.lean:108`）。
  solY = 3×dihY − π（`SphereKit:109`）；dihY = π/2 + atn2(√(4y₁²Δ), −Δ₄)（`SphereKit:96/103`）；
  **lmfun h = if h ≤ h0 then (h0−h)/(h0−1) else 0**，h0 = 1.26（`PackingAuto2.lean:463`）。
  mm1 = sol0·√8/tau0 ≈ 1.0120809，mm2 = (6sol0−π)·√2/(6tau0) ≈ 0.0254145
  （C1 = 2mm1/π ≈ 0.6443107，C2 = 8mm2/π ≈ 0.0647175；sol0/tau0 闭式
  `PackingAuto2.lean:424`、`NliBanks18.lean:537`）。
- 盒（窄化后，dyadic 精确）：y1,y4 ∈ [2.650798, 2.828427]，y2 ∈ [2.009999, 2.463518]，
  y3,y5,y6 ∈ [2, 2.463518]；hminus 维：**prog 词法零引用 var0**（[exact，`rpn_mp.var_used`]
  ——重证侦察的词法扫描）。
- **盒上 lmfun 结构（[exact]）**：短维 y/2 ≤ 1.23176 < 1.26 ⇒ 全部在仿射亚临界支
  （w_i = (1.26 − y_i/2)/0.26，导数 −1/(2·0.26)）；长维 y/2 ≥ 1.3254 > 1.26 ⇒ 超临界支
  **w ≡ 0**（y1、y4 的两个 dihY 加权项恒零）。lmfun 折点 y = 2h0 = 2.52 在盒外
  （2.46352 < 2.52 < 2.6508）[exact] ⇒ γ4 在盒上除 atn2 分支面外逐段光滑、无 lmfun 折点。
- **atn2 分支结构**：dihY 的分支 1（arctan 支）条件 ⇔ 多项式不等式 **2Δ₄² < u₁₂₆·u₁₃₅**
  （[exact] 推导自 Gram 恒等式 **4x₁Δ + Δ₄² = u₁₂₆·u₁₃₅**，200 随机有理点 Fraction 逐位成立；
  该恒等式即 `Gamma4Env.lean` 分母结构）。18 个 dihY 实例（12 sol 内槽 + 6 W 槽，去重 14 个
  函数）在盒**角点**的分支判定（[exact] 64 角点 × 14 实例逐 Fraction）：
  长槽-1 实例 3/64 角点翻转（y1-hi 或 y4-hi 角）；短槽-1 实例 17/64 角点翻转
  （y3=y5=y6=lo 角）；内域采样翻转占比 ≈ 0.1%（长槽）/ ≈ 10%（短槽）[sampled 1500]。
  **Δ > 0 于全部 64 角点**（min = 2.559968）[exact] ⇒ volY/sqrt 结构全盒良定。
- **解析 kit 验证链**（`work/g4_core.py`，全部自检通过后数字才引用）：
  ① 12 个手抄多项式偏导 vs Fraction-FD（60×12 点）[exact]；
  ② Gram 恒等式 [exact]；
  ③ 解析 γ4 vs **case RPN（40–60 dps 逐点求值，分支判定精确）**：随机盒点差 1e-60
  （60 dps 下的精确相等）[sampled-精确一致]；
  ④ 解析 ∂γ4/∂y_k vs FD-of-RPN（全 branch-1 点，h=1e-7）：worst rel err **3.6e-14**；
  ⑤ 闭式 g₂ case（`case_g2_piece.json`，10,879 token，零 ite）vs FD-of-RPN 在分片上：
  rel err **1.4e-10**（= 30 dps FD 噪声 floor）[sampled]。

### 2.2 四条归约（逐条）

记 g_k = ∂γ4/∂y_k。**四条归约 = g_k > 0 于全盒（k ∈ {2,3,5,6}）**，则
γ4(y) ≥ γ4(短维压到下沿) = face 点（hard 区内线段保序 [推导]：压拢点 y2'=2.01 ≥ 2 =
y3'=y5'=y6'，线段上 y2_t−y3_t = (1−t)(y2−y3)+t·0.01 ≥ 0，四条同型）⇒ Cert B face 证书收口。

统一结构（四条同型，S4 对称）：

**(i) 数学稿（二阶符号论证）。**

g_k = y_k·DX_k(x)/(12√Δ) − C1·Σ_{12 sol 槽} 2y_k·D_s + C2·[−dihY_k/(2(h0−1))
+ Σ_{i 短} w_i·2y_k·D_{s_i(k)}]，其中 x_j = y_j²，
**D_s(x) = 2(δ_{s1}·Δ₄Δ + x₁Δ₄·∂Δ/∂x_s − 2x₁Δ·∂Δ₄/∂x_s)/(A·u₁₂₆·u₁₃₅)**，
A = √(4x₁Δ)（branch-1 闭式；`Gamma4Env.lean:22-25` 同形，常数域换宽盒）。

二阶归约核心事实（20 条混合偏导，[sampled 40dps FD-of-RPN，分支精确判定]）：

**d²γ4/∂y_j∂y_k > 0 对全部 20 对 (j,k)，k∈{2,3,5,6}，j≠k；min = +0.00921（d2(y4,y2)），
次薄 +0.01187（d2(y4,y6)）、+0.01372（d2(y1,y6)）；短对全正 +0.0310..+0.4169。**

⇒ g_k 对其余 5 维全部单调递增 ⇒ **min_box g_k = 1-D 曲线 g_k(其他维全 lo, y_k 自由) 上的最小**
[角点收拢结构；32-角 × 1-D 扫描全局最小与收拢角逐位吻合，见 (ii)]。

**侦察 3 条负 d2 判词（−0.0134/−0.0059/−0.0008）被推翻为 float64 FD 伪象**：
同一 case 数据在 40 dps、分支精确判定下 d2(y1,y2) ≥ +0.0368、d2(y1,y6) ≥ +0.0137、
d2(y4,y5) ≥ +0.0286（PR-47 合规：对 canonical 形式在非对称点复推后才落此判词，
锚点见 (ii)）。伪象来源：float64 中心差分跨 atn2 分支面 + 1e-9 级抵消噪声 vs 1e-3 级值。

**(ii) 数值锚（Fraction 精确锚 + 非对称点采样）。**

- 四条 1-D 收拢曲线（收拢角 = 其他维全 lo，[exact] 该四角 14/14 实例全 branch-1、
  分支余量多项式级）：
  | k | 收拢角处 g_k 沿 y_k 的 1-D min | 位置 | 全盒采样 min（2500 点+64 角） |
  |---|---|---|---|
  | 2 | **+0.092558** | y2 = 2.463518 (hi) | +0.09256 @ [2.6508, 2.4635, 2.0, 2.6508, 2.0, 2.0] |
  | 3 | **+0.093750** | y3 = hi | +0.09375 @ 同型换位 |
  | 5 | **+0.094628** | y5 = hi | +0.09463 |
  | 6 | **+0.093750** | y6 = hi | +0.09375 |
  h-稳定性（h=1e-4/1e-5/1e-6，60 dps）：spread ≤ 6.5e-10 [sampled]。
  （侦察的 +0.128/0.137/0.141/0.134 是 hm-固定 6k 采样未命中真角的弱界；真角更紧、更低，
  仍远离 0。）曲线在 y_k 上**单调降**（lo 端 +0.190..+0.195 → hi 端 +0.0926..+0.0946）。
- **S4 对称收拢**：γ4 在短维四元组上有 S4 作用 + (y1,y4) 对换不变（函数级，源码对称）。
  在**扩展对称盒**（四短维全 [2, 2.463518]，超集盒）上四条 g_k 的 min 逐位相等
  **+0.09256**，argmin 为彼此的置换角 [sampled 1200+64/条] ⇒ **四条归约 = 一条 canonical
  事实 + 3 条置换搬运用**（Lean 侧 4× 硬层变 1× + 3 个 ~100 行搬运用）。
- 非对称点锚（PR-47，60 dps FD-of-RPN）：
  - 点 (27/10, 21/10, 23/10, 271/100, 227/100, 21/10)：γ4 = +0.213292204311，
    g₂ +0.322081 / g₃ +0.222938 / g₅ +0.234808 / g₆ +0.325545；
    d2(y4,y2) +0.104101 / d2(y4,y6) +0.114011 / d2(y1,y6) +0.189998 /
    d2(y1,y2) +0.193242 / d2(y4,y5) +0.200549。
  - 点 (133/50, 51/25, 123/50, 14/5, 23/10, 209/100)：γ4 = +0.224990304898，
    g₂ +0.364459 / g₃ +0.177897 / g₅ +0.236691 / g₆ +0.356175；
    d2(y4,y2) +0.056412 / d2(y4,y6) +0.108492 / d2(y1,y6) +0.230383 /
    d2(y1,y2) +0.221427 / d2(y4,y5) +0.221446 / d2(y4,y3) +0.235718。
  - Cert B face 锚：face 角 (√8, 2.01, 2, √8, 2, 2) 处 γ4 = **+0.008533918**（60 dps，
    与侦察 +8.533918e-03 逐位一致；61×61 face 网格 min 同值 ⇒ face min 在该角）；
    其余 3 face 角 +0.0296/+0.0296/+0.0302 [sampled]。

**(iii) 可施工规格（逐条同型，故合并陈述；总规格见 §3）。**

- 引理形状（canonical 版，k=2）：
  `g4w_partial_y2_pos : ∀ y ∈ 对称盒, 0 < ∂γ4/∂y2`，展开 =
  `0 < g4dDVolY2 .. − g4dDVol4f2 .. (−1/(h0−1))`（**逐字同 `Gamma4VolY.lean:127-131`
  的陈述形状**，盒谓词换宽盒版 `g4wInBox`）。
- 证据类型：分支纯分片上的 **bb_arb TM 证书树**（见 §3.2 的载体裁定与实测）+
  分片覆盖清单 + emit_lean 发射（`--disj-gd`/FARM 管线同款）；**不是** atom-chain
  hand bounds（§3.1 NO-GO）、**不是** AD 直证（侦察 NO-GO，但见 §3.3 翻案注记）。
- 预计行数：见 §3.4 逐层表。

### 2.3 逐条状态表

| 归约 | 数学真值 | 裕度 | 二阶结构 | 载体可行性 | 状态 |
|---|---|---|---|---|---|
| R2（y2，压到 2.01） | TRUE | +0.092558 | d2(y_j,y2) ≥ +0.00921 ∀j | 分片树可行（实测 1,597 叶/子片） | **MATH-GO / 载体重标定** |
| R3（y3，压到 2） | TRUE | +0.093750 | d2(y_j,y3) ≥ +0.01897 ∀j | 同上（S4 搬运用） | 同上 |
| R5（y5，压到 2） | TRUE | +0.094628 | d2(y_j,y5) ≥ +0.02855 ∀j | 同上 | 同上 |
| R6（y6，压到 2） | TRUE | +0.093750 | d2(y_j,y6) ≥ +0.01187 ∀j | 同上 | 同上 |

卡点（如实账）：**不是数学，是载体成本**。四条归约没有一条在数学上卡死；卡的是
「把 +0.09 级盒级事实变成 Lean 证书」的代价（§3）。

---

## 3. 载体裁定与成本重标定（任务 A 的诚实账）

### 3.1 Route-1（RIBCYXU 式 atom-chain 平移）：**NO-GO [rigorous]**

`work/route1b_bounds.py`：把在树窄盒链（`Gamma4EnvAtoms → Gamma4Env → Gamma4Mono0 →
Gamma4Mono → Gamma4VolY`）逐环复刻为**严格 Fraction 区间算术**（多项式原子 =
multi-affine ⇒ 角点枚举精确 [exact]；upsX = 分凹 ⇒ 角点精确下界；√/商严格外扩；
C1/C2 由 sol0/tau0 有理包络），在宽盒/分片上直接证 g_k > 0：

| 分片粒度 | 每条事实最差片下界 |
|---|---|
| 全盒 | **−10.7** |
| shorts/2（16 片） | −5.11 |
| all/2（64 片） | −4.63 |
| shorts/4（256 片） | −2.90 |
| shorts/4+longs/2（1024 片） | −2.37 |
| shorts/8（4096 片） | **−1.86** |

收敛率 ≈ 每倍增 +0.5..0.7 ⇒ 追到 +0.09 需 **~2^4 次再倍增 ≈ 65k 片/事实**（4 条 ≈ 26 万片，
每片 100–200 行 hand-constants ⇒ 数百万行级）。**结构性死因**：窄盒链的紧度来自
1e-3 级盒宽（原子包络 10× 余量）；宽盒原子宽 ~100×，装配和 ±16 vs 真值 +0.09。
（校准史如实记：本车道两个中间 bug——C1 √8/√2 因子、区间除法符号混合序——均已修正后
才得上述数字；修正前数字偏乐观，修正后更差，不影响 NO-GO 判词，反而加强。）

### 3.2 唯一可行载体：无 guard 闭式 + branch-pure 分片证书树（**实测可行，成本平价**）

**新资产**：`work/build_g2case.py` 把验证过的 g₂ 解析闭式发射成 **零 ite 的 case**
（10,879 token；sol0/tau0/mm1/mm2 全符号展开成 sqrt/atan 原子——与管线同法，无有理近似；
π = 4·atan(1) 同现役 case）。在 branch-pure 分片上它与真值逐点相等（rel 1.4e-10）。

**实测（[interval]，单进程 nice 19）**：
- 子片 [shorts 2.3–2.4635]⁴ × [longs 2.6508–2.75]²（分支纯 [exact 64 角 × 14 实例，
  分支余量 4032）：`--tm --tm-div2` **CLOSED 1,597 叶 / 3,193 节点**（数百秒内，
  无 TM invalid）。
- **这翻案了侦察的 AD 直证 NO-GO 的机理层**：侦察 `case_ddy*.json` 是对 **ite-RPN** 做 AD
  （60 条 guard 全保留 ⇒ guard 跨 0 率 94–99% ⇒ hull 肥死）；无 guard 闭式 case 是
  **另一个 regime**——分片上无 guard、无 straddle，叶数与 face 证书同量级（210 → 1,597）。
- 大片 A（shorts [2.15, hi]⁴ × longs [lo, 2.75]²，纯 [exact，余量 287.5]，占短维范围 84%
  × 长维 44% ≈ 全盒体积 37%）：bb_arb 探针在跑（后台；结果补记 §5）。
- 分支纯覆盖图（[exact] 角点判定）：shorts ≥ 2.15 ∧ longs ≤ 2.75 = 纯；longs 全程或
  shorts < 2.15 = **不纯**（翻转区 = 长槽实例在 y1/y4-hi 角、短槽实例在其余短维低角）。
  ⇒ 剩余区域（长维 [2.75, hi] 条 + 短维 [2, 2.15] 带）需要 **branch-2/3 闭式 case**
  （新 L0 件：dihXf 非分支-1 值+导数闭式——在树零件，RIBCYXU 盒从未离开分支 1；
  形状同 D_s 推导，atan(X/Y) 型）+ 细分到逐片定支。

**成本重标定（锚 = 双实测：子片 1,597 叶（片内 min ≈ +0.20）、大片 A 45,297 叶（片内
min ≈ +0.10、37% 体积）——叶数对片内裕度**超线性**；40 s/叶 recost 口径）**：
canonical 事实全盒覆盖必含更低裕度带（真盒 min +0.09256 在其他短维 = 2 的角，
比片 A 更薄）+ 长维 [2.75, hi] 条（需 branch-2 新件）⇒ 总量 ≥ 片 A 的 45k，
量级 **~60k–200k TM 叶 ≈ 700–2,200 CPU·h**。对照主路 F2b ≈ 1,045 CPU·h：
**平价或更差，不是 50–70× 便宜**。「15–25 CPU·h」的旁路口径**不成立**——该口径假设了
Cert A 可用便宜闭式/AD 证书一次收口，实测叶数与主 case 同量级起跳。

### 3.3 什么仍然便宜（旁路里真正立得住的部分）

| 件 | 成本 | 依据 |
|---|---|---|
| Cert B（face 证书 → Lean） | **≈2.4 CPU·h**（210 TM 叶） | 侦察实测 + recost 口径；face case 在本快照 `cases_fixed/` 派生（`wkguesbsym-seg-scout-w1/work/case_face.json`） |
| bank 归约引理（of_reduce 形） | ~80–150 行，纯消费在树模式 | `Gamma4SharpRoute.lean:76-93`（IYOUOBFsharpv2 同形）逐字模板；`Gamma4WideKink.lean:135-160` 的 fold-min 泛化版同款 |
| 四条 mono 消费层（monotoneOn_of_deriv_nonneg + hasDerivAt） | ~4×(60–80) 行 + S4 搬运用 3×(~100) | `Gamma4Feed.lean:17-96` 逐字模板；`gamma4fgcy_hasDerivAt_y{k}`（`Gamma4Deriv8.lean:52-63`）**盒无关已落库**，宽盒实例的 deltaY>0/lmfun 可微前提全部成立（Δ>0 [exact 角点] + y_k/2 < h0 [exact]） |
| 1-D 收拢曲线证书 | 每条 ~几十叶 1-D | 曲线在 branch-1 纯区（收拢角 [exact] 14/14 纯），裕度 +0.09 |

⇒ 若未来 Cert A 的分片树成本被某个探针砍下来（§3.4 的两个便宜探针），
旁路总成本 = 2.4 + (曲线件) + (归约层 ~300–600 行) + Cert A 分片树——**Cert A 是唯一摆动项**。

### 3.4 施工规格草案（若走旁路；含两个先决探针）

**P0 探针（先决，均 ≤1 车道时）**：
- P0-a：大片 A + 长条/低短带的**最小纯覆盖枚举**（纯 [exact] 角点判定 +
  每片叶数 [interval]）——把 15–50 片的区间压死。若 ≤8 片 ⇒ 旁路 ~12k 叶 ≈ 130 CPU·h
  ⇒ 相对主路 8× 便宜，值得重启；若 ≥30 片 ⇒ 维持主路裁决。
- P0-b：1,597 叶子片的 **prescan 实测**（FARM prescan 通道跑一片）——校准 40 s/叶口径
  是否对 10.9k-op 闭式 case 偏保守（若实测 ~10 s/叶 ⇒ 总量再砍 3–4×）。

**分层规格（按 P0 结果启用）**：
| 层 | 内容 | 行数 | 证据类型 |
|---|---|---|---|
| L0a | dihXf branch-2/3 值+导数闭式 kit（`dihXf_b2_eq` 等，atan(X/Y) 型）+ 宽盒 Δ>0/分支纯引理 | 300–500 | 精确闭式 + nlinarith |
| L0b | bank 归约引理 `bank_TSKAJXYWKGUESBsym_of_reduce`（hmono 4 槽 + hface 槽） | 80–150 | 在树模式消费 |
| L1 | canonical g2_pos 分片证书树（发射：`build_g2case.py` 类生成器 → bb_arb → emit_lean）+ 3 个 S4 搬运用 | 生成码 ~250k–1M 行（60k–200k 叶 × 4–6 行/叶，随片数）+ 手写 ~600 | bb_arb TM 叶 + kernel decide |
| L2 | Cert B face 证书发射 + 1-D 曲线证书 ×4 | 生成码 ~1–2k | 同上 |
| L3 | `nliTskWKGUESBsym` bank 换 body + Assembly.lean:981 接线 | ~10 | — |

**验收**：`#print axioms nliTskWKGUESBsym` = 标准三 ∪（新增 bb_arb 叶的 ground decide 重放
——**注意：这些叶按 FARM §5.3 口径是 kernel decide 证书，不是 native_decide shard**，
不进 585 基座）；四条 mono 消费链每条 `#print axioms` 标准三。

**与主路的关系（建议）**：维持 nli-campaign §9.3 主路裁决（F2b ~1,045 CPU·h）；
旁路按 P0-a/P0-b 结果再裁决。**不建议**在 P0 结果落地前批 L0a 施工。

---

## 4. 方法与证据文件索引（快照根 = 本目录）

- `work/g4_core.py` —— 解析 kit（多项式原子 Fraction 精确 + 60 dps 闭式 + 解析偏导），
  自检五关全过（`logs/g4_core_selftest*.log`）。
- `work/rpn_mp.py` —— case RPN 的 60 dps 求值器（分支判定逐点精确）——**全部判词的
  ground truth 源**。
- `work/certA_probe.py` + `logs/certA_probe.log` —— §2.2 全部表（branch 图 / g_k 裕度 /
  20 d2 表 / 角点收拢 / face 锚）。
- `work/anchor_probe.py` + `logs/anchor_probe.log` —— FD 有效性（收拢角 0/14 off）+ h-稳定性 +
  非对称点锚 + 1-D 曲线 60 dps。
- `work/route1b_bounds.py` + `logs/route1b_fixed2.log` —— §3.1 NO-GO 校准（严格 IA）。
- `work/build_g2case.py` + `case_g2_piece.json` + `logs/bbarb_g2piece.log` —— §3.2 闭式 case
  （验证 1.4e-10）+ bb_arb **1,597 叶 CLOSED**。
- `work/verify_varlt.py` + `logs/verify_varlt.log` —— 任务 B 形状级自检。
- `work/narrow4.py` + `cases_fixed/*.json` —— 任务 B 修后 case（4 件）。
- `emit_raw/*.json` —— 修后未窄化原始发射（4 件）。
- `work/symbox_check.log` —— S4 对称盒验证；`work/flip_regions.log`、`piece_grid.log`、
  `piece_purity.log` —— 分支翻转区/纯度图。
- 探针总量：纯 Python ~40 min CPU + bb_arb 有界单进程 3 发（子片数百秒级 + 大片后台）；
  无 Lean、无槽位占用、certtm 未动。

## 5. 补记：大片 A 探针结果（已回填，[interval] 实测）

大片 A（shorts [2.15,hi]⁴ × longs [lo,2.75]²，占全盒体积 ≈ 37%，分支纯 [exact 余量 287.5]，
g₂ 片内 min ≈ +0.10）：bb_arb `--tm --tm-div2 --max-nodes 200000`：
**CLOSED 45,297 叶 / 90,593 节点 / 墙钟 17:44**（`logs/bbarb_g2pieceA.log`；
TM invalid 仅 27 = div 越零 27，div2 通道全救）。

**定标含义（把 §3.2 的区间压死）**：子片（短维 [2.3,hi]，片内最差 ≈ +0.20）= 1,597 叶；
大片 A（短维 [2.15,hi]，片内最差 ≈ +0.10，体积 ×1.9）= **45,297 叶（×28）**——叶数对
「片内裕度」超线性（越薄越炸）。canonical 事实的全盒覆盖必含**更低短维带 [2, 2.15]**
（真盒 min +0.09256 就在其他短维 = 2 的角上——比片 A 更薄）与长维 [2.75, hi] 条
（需 branch-2 新件）⇒ 全盒总叶数 ≥ 片 A 的 45k，量级估 **~60k–200k 叶 ⇒ 700–2,200 CPU·h**
（40 s/叶口径）。**裁决硬化：旁路证书成本 = 主路（1,045 CPU·h）平价或更差，
「15–25 CPU·h / 便宜 50–70×」正式不成立。** P0-a/P0-b 探针仍值得跑的唯一理由是把
60k–200k 的区间压死 + 校准叶率（若 10.9k-op 闭式 case 的 prescan 实测显著低于 40 s/叶，
量级可能降到 ~200–500 CPU·h——仍不到主路的 5× 便宜，不改变裁决方向）。

## 6. 诚实账与勘误

- 侦察 §0「旁路 ~15–25 CPU·h、便宜 50–70×」**经本车道成本重标定后不成立**（§3.2）；
  侦察 §4 的 3 条负 d2 判词为伪象（§2.2）；侦察的 g_k 采样 min (+0.128 家族) 被更紧的
  角点 min (+0.0926 家族) 取代——**方向不变、裕度收窄**，PR-47 流程（非对称点对 canonical
  复推）已走完才写判词。
- 本车道自身两处计算 bug（route1b 的 C1 因子、区间除法）在自检网内被抓出并修正，
  修正前后的 NO-GO 判词一致（§3.1）；`anchor_probe` 曾有一处盒外采样点（已修重跑，
  修后锚全正）。
- 未做/未决：L0a branch-2/3 闭式未推导成文（形状已知、量 ~300–500 行，P0 过闸才值得做）；
  低短带最小纯覆盖未枚举（P0-a 的内容）；**大片 A 结果待回填 §5**。
- 全部 [sampled] 数字在施工前须按采样结论纪律逐片/逐角以精确有理 + 区间收口
  （本车道已把可 [exact] 的部分——分支判定、Gram 恒等式、多项式偏导、64 角点 Δ/纯度——
  做成精确；采样仅剩闭式超越部分，其证书由 bb_arb/发射管线承担）。
