# DELIVERY — `signcert-curv6-centered-w1`（V4 y6 样本 `hcurv`：centered/mean-form recon + 全窗口闭包）

车道 `signcert-curv6-centered-w1`，2026-11-28。基线 **`0e526b65`**（主仓 main clean）。
工具链 **4.32.2**（NLI 锥 / `.lake-432` 口径），单 `lean` 进程，复制式池
`/tmp/signcert-curv6-centered-w1/pool/lean`（`cp -Rc` 自 `lean/.lake-432/build/lib/lean`，
删 `shadow/` 4 条外指链后 `find -type l | wc -l` = **0**）。
**主仓 tracked 零改动**（`git status --porcelain` 空），无 commit / 无 push。

**范围决定**：任务书的止损口径是"centered 需 >30 盒 ⇒ 停下给数据"。本车道把数据交回后，
用户 2026-11-28 明批 **"Run the 51-box closure"**（车道内问答），故执行了 51 盒全窗口闭包；
未自动退回 119 盒硬扫（51 盒是实测贪心划分，见 §4.1）。

---

## 0. 判词（一句话）

**全窗口 `hcurv` 已闭**（样本 `(2, 2.4635)`）：新模块
`lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignWindow.lean`（**430 行**）用 **51 个自适应 dyadic 盒**
（宽 15/4096…40/4096，即 1/273…1/102，非均匀；均匀最优需 ≈65 盒 @ w = 1/140，前车道 119 盒 @ w=1/256）
+ `checkPos` 内核 `decide` + `SignCertIcc.glue` 零重叠闭链收成 `SignCert`，再 `weaken` 到 `(2, 2.4635)`。
**centered / mean-form 路线经精确 recon 判定为结构性不可用**（不是盒数问题）：
Taylor model（`tmHullLeafProbe`）在 w=1/256 的盒上就给出 `err ≈ 1.60e4`（真余量仅 0.33），
符号导数表达式 344,189 节点、区间过估常数 K≈1.6e3 —— 两者都比朴素区间细分更贵。

| 件 | 判词 |
|---|---|
| **全窗口 `hcurv`（样本）** | **闭**（`curv6_nonpos_window`，`Ioo 2 2.4635`） |
| centered / TM（引擎默认入口 `checkPosTMHull`） | **不可用（结构）**：err ≈ 1.6e4 ≫ 余量 0.33（§2） |
| centered / 符号导数（`IExpr.derivExpr`） | **不可用（成本）**：344,189 节点、K≈1.6e3 ⇒ ~12 盒但要 30–60 min 内核（§3） |
| 5D 盒 / 12 片批量 / Assembly | 未动（不在本车道） |

---

## 1. 数学 recon（精确，Python/mpmath 60 位；`scratch/recon.py` → `logs/Recon.log`）

`f(t) = g4cpCurv6 (5/2) (9/4) (5/2) (11/4) 2 t (−50/13)`，按 Lean 闭式逐字转写
（`deltaX/upsX/g4dDihX*/ztgDihX2_x*/ztgDihY2_y*/g4cpV2_6/S2/D2/lmfun/sol0/mm1/mm2`）。

| `t` | `f(t)` | `f′(t)` | `f″(t)` |
|---|---|---|---|
| 2 | **−0.32679151156** | −0.411175198339 | +0.5998084494 |
| 2.05 | −0.34666913443 | −0.38522359091 | +0.4443607656 |
| 2.1 | −0.365429273839 | −0.366211764297 | +0.3206547488 |
| 2.2 | −0.400781164318 | −0.343852409882 | +0.1383956741 |
| 2.3 | −0.434704421739 | −0.336736111933 | +0.0106032566 |
| 2.4 | −0.468496856345 | −0.340735266272 | −0.0869999806 |
| 2.4635 | −0.490345597452 | −0.347978412659 | −0.1403698673 |

三条独立于前车道的**新事实**（都影响路线选择）：

1. `f(2) = −0.32679`（与前车道 `w→0` 极限 +0.3268 吻合，互为核对）；
2. **`f` 在整个窗口严格递减**（`f′ ∈ [−0.411, −0.336]`，恒负）；
3. **`f″` 在 `t ≈ 2.30` 变号**（+0.60 → −0.14）⇒ `f` 在窗口内既非凸也非凹，
   "凸性 ⇒ 端点取极值" 一类的无导数论证**不可用**（这条排除了一个候选路线）。

腿分解（`coefficients: 2mm1/π = 0.644310692072`，`8mm2/π = 0.064717511331`）：

| `t` | `V2` | `S2` | `D2` |
|---|---|---|---|
| 2 | −0.5447505198 | −0.501196071 | −1.621925457 |
| 2.3 | −0.583344628 | −0.3689680422 | −1.376595709 |
| 2.4635 | −0.633877938 | −0.3666356393 | −1.432300471 |

`f = V2 − (2mm1/π)·S2 + (8mm2/π)·D2`，三腿**同号（全负）**但系数符号不同 ⇒
逐腿符号装配不可能（前车道 `curv6_le_of_legs` 只到 −0.22 的同一死因）。

---

## 2. centered / mean-form：Taylor-model 入口（**结构性不可用**）

本库的 centered/mean form 现成入口是 `CertTM` 的 Taylor model（语义就是
`f(t) ∈ f(c) + Σ dfBᵢ·(t−c) ± err`，中心 = 盒中点，`checkPosTMHull` 的 `decide` 可内核复核）。
用 **compiled 镜像** `tmHullLeafProbe`（= `evalTMHullFill2` + `M.loBound`，内核 `checkPosTMHull`
逐节点同构，见 `CertTM.lean` 注释）直接探。

表达式规模（`scratch/probe/CurvProbe.lean`，`logs/Probe1.log`）：
`nodes=32588 sqrt=100 div=86 trans=0 ite=6`（样本 `curv6SGoal`，joint shadow，非分腿）。

| 盒宽 | 区间（`checkPos`/`fillSqrt`，对照） | TM 探针 |
|---|---|---|
| 全窗口 `[2, 631/256]` | `[−1261.7, 858.1]` | **NONE**（评估失败） |
| 1/8 | `[−7.94, 7.98]` | **PASS=false** |
| 1/64 | `[−0.395, 1.011]`（前车道同值） | **PASS=false** |
| 1/256 | `[+0.146737, +0.504428]`（前车道同值） | **PASS=false** |
| 1/256（第二盒） | — | **PASS=false** |

w=1/256 盒的 TM 顶层模型（`scratch/probe/Diag3.lean`，`logs/Diag3.log`）：

```
fB.lo = 0.327533   fB.hi = 0.327533      -- 值包络准确（真值 0.3275）
err   = 15977.327175                     -- 余项爆炸
dfB0  = [3.1…, 3.1…]                     -- 斜率包络 ~10× 真斜率 0.34
W0    = mantissa 326 digits @ 2^-1089    -- ≈ O(10^-2)
loBound = mantissa 334 digits @ 2^-1089  -- ≈ −10^5
```

**机理（已定位，非"参数没调好"）**：joint shadow 的子项量级到 `(A·u)² ≈ 2.5e11`、
分子 ≈ `1e8`（真实值 0.33 靠 ≈9 个数量级的相消得到）。TM 的 `mul` 余项
`err_f·(|gB| + W̃g + err_g) + err_g·(|fB| + W̃f)` 在每一层把 `err` 乘以 `|gB| ≈ 1e7…1e11`
（`chopCeilTo` 只裁粒度、不裁量级），几十个乘法层之后 `err` 从 `1e-14` 长到 `1.6e4`。
⇒ 任何 `w`、任何盒划分都救不了（`err` 与 `w` 解耦），这是**表示层/相消**问题。

同一机理也解释为什么 `TMParams.empty` 的路线（任务书提到的"无 sqrt/div"入口）不能直接套：
`curv6SGoal` 有 100 个 sqrt、86 个 div，**必须** `sqrtCerts/invCerts`；

（`ps` 用 dummy 模板：`sqrtCerts` 长度 = sqrt 节点数、mantissa 由 compiled 侧重算，
`invCerts` 全部 `⟨−80,−80,−80⟩`；见 `scratch/probe/Diag2.lean` 的 `dummyPs`。）

---

## 3. centered form：符号导数（`IExpr.derivExpr`）（**成本不可用**）

`goalD := IExpr.derivExpr curv6SGoal 0` = `−(d/dt) curv6S`（即 `−f′`，proofs 侧无需再手推闭式：
`MonoCorner.derivExpr` 的 const/var/neg/add/sub/mul/div/sqrt/arctan 规则 + `hasDeriv_sliceEval`
链式法则现成，理论上可直连 `exists_hasDerivAt_eq_slope`）。实测（`scratch/probe/Diag4.lean`，`logs/Diag4.log`）：

| 盒宽 `w` | `−f′` 区间 | 宽度 | 过估常数 K = 宽度/w |
|---|---|---|---|
| 1/8 | `[−230.8, 252.1]` | 483.0 | 3864 |
| 1/16 | `[−42.0, 46.8]` | 88.8 | 1421 |
| 1/32 | `[−13.84, 16.12]` | 30.0 | 959 |
| 1/64 | `[−5.70, 7.14]` | 12.84 | 822 |
| 1/256 | `[−1.083, 1.961]` | 3.04 | 779 |
| 1/256 @ t≈2.4 | `[−0.375, 1.141]` | 1.52 | 389 |

节点数 **344,189**（10.6× 原表达式），K ≈ 1.6e3（小盒极限 ≈ 0.8e3）。
`−f′` 真值 ≈ +0.34 ⇒ centered 证书要求 `K·w/2 ≲ 0.34 + 2·0.327/w`：

* 数学上 **w ≈ 0.028（≈16 盒）** 就够；
* 但每盒一次 `checkPos` 要内核算 344k 节点（≈10× 32.6k 节点的 11 s）⇒ **30–60 min 内核**，
  且元素级内存/`decide` 深度风险更高。

⇒ 与朴素细分（51 盒 ≈ 9–10 min）相比**没有收益**，故不采用。

---

## 4. 实际采用的闭包：51 个自适应 dyadic 盒 + 通用胶水

### 4.1 盒划分（greedy dyadic sweep，compiled `#eval` 全验证）

* 网格：所有端点 = `k/4096`（`k ∈ ℤ`），`t ∈ [8192, 10096]/4096 = [2, 2.46484375] ⊇ (2, 2.4635)`；
* 贪心：从 `a` 起，在梯子 `k/4096, k ∈ {40,37,34,…,3}` 里取**第一个**通过 `checkPos` 的宽（还要求 `lo > 0.0005` 留一点余量），推进；
* 结果（`scratch/probe/Sweep.lean`，`logs/Sweep2.log`）：**51 盒**，宽度 **15…40 /4096**（0.0037…0.0098），
  首尾相接无重叠，`min lo = +0.000901`，全部 PASS。
* 每盒余量（`scratch/probe/Margins.lean` = 盒表逐盒复评，`logs/Margins.log`）：

  | 盒 | `t` 区间 | `w` | `lo`（余量） |
  |---|---|---|---|
  | 0 | `[2.000000, 2.007080]` | 0.007080 | +0.001761 |
  | 3 | `[2.021240, 2.028809]` | 0.007568 | **+0.000901（最小）** |
  | 7 | `[2.051514, 2.059082]` | 0.007568 | +0.029825 |
  | 24 | `[2.29…, 2.30…]` | 0.009277 | ≈+0.13 |
  | 48 | `[2.441650, 2.451416]` | 0.009766 | +0.221530 |
  | 50 | `[2.461182, 2.464844]` | 0.003662 | +0.392015 |

  余量随 `t` 单调增大（与 `f` 递减、`|f(2.4635)| = 0.4903` 一致）；51 盒全部 `lo > 0`。
* **声称口径**：51 是**实测贪心**盒数（不是"证明最优"）；均匀宽度下界 ≈65 盒 @ `w = 1/140`
  （`45.6·w < 0.3268`）。
* 对照：均匀 `w = 1/256` 需 **119 盒**（前车道实测，min lo +0.1467）；
  均匀 `w = 1/128` 首盒失败（`45.8·w = 0.358 > 0.327`）；均匀解析最优 ≈ `w = 1/140`（≈65 盒）。
  常数核对：`w=1/256` 区间宽 0.3577（真变幅 0.0016）⇒ 过估/宽 ≈ 90 ⇒ 半宽常数 ≈ 45.6。

### 4.2 机制（每多一盒 = 一行 `decide`）

新模块结构（`lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignWindow.lean`）：

1. `wBox (m n : ℤ) : Fin 9 → DInterval` — `t ∈ [m/4096, n/4096]`，其余槽位同 `sBox`
   （`mm1 ∈ [1053399,1063257]·2⁻²⁰`、`π ∈ [3294197,3294207]·2⁻²⁰`、`mm2 ∈ [26004,26813]·2⁻²⁰`）；
2. `wBox_mem` — 盒成员（槽 0 用 `push_cast; ring` 到 `m/4096`；槽 6/7/8 复用
   `g4d_mm1_bounds/g4d_pi_bounds/g4d_mm2_bounds`）；
3. `curv6Sample` = 样本切片；
4. **`nonpos_of_check (m n) (h : checkPos (fillSqrt (wBox m n) curv6SGoal) (wBox m n) = true)`** —
   由 `checkPos_sound` + `evalReal_fillSqrt` + `curv6SGoal_eval`/`curv6S_eval_sample` 收成 `curv6Sample t ≤ 0`（闭盒）；
5. **`icc_of_check`** — 同上打包成 `SignCertIcc curv6Sample (m/4096) (n/4096)`；
6. `w_pass_0 … w_pass_50` — 51 条 `decide`（内核，公理 `[propext, Quot.sound]`）；
7. `w_chain` — 50 次 `SignCertIcc.glue`（闭盒、零重叠，无连续性前提）；
8. `curv6_hcurv_sample : SignCert curv6Sample 2 2.4635`（`toSignCert` + `weaken`）；
9. `curv6_nonpos_window : ∀ t ∈ Ioo 2 2.4635, g4cpCurv6 … ≤ 0`（任务书的原始形状）。

⇒ **不再需要前车道"每盒 13 行 nonpos 引理"的写法**：通用 `nonpos_of_check/icc_of_check` 把
每盒成本压到 **1 行 `decide` + 1 行 glue**，整文件 **430 行**（含 ~150 行文档/通用引理，51 条 `decide` + 50 条 `glue`）。

---

## 5. 编译 / 公理 / 验收（实测）

```
nice -n 19 lean 4.32.2 --threads 1 -R /tmp/signcert-curv6-centered-w1/src/lean \
  -o pool/lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignWindow.olean \
  src/lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignWindow.lean
```

| 项 | 值 |
|---|---|
| 墙钟 | **585.85 s（9 min 46 s）**（`/usr/bin/time -l`） |
| 峰值 RSS | **6,460,620,800 B（6.46 GB）** |
| RC / error 计数 | **RC=0** / **0**（`grep -cE 'error(\(\|:)'`；另有 8 条 unusedSimpArgs 警告，不影响 RC） |
| olean | `pool/lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignWindow.olean`，**664,208 B**，文件名 = 模块名 |
| `#print axioms` | 6 条全 = `[propext, Classical.choice, Quot.sound]`（见下） |

```
'Kepler.Text.wBox_mem'            depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.nonpos_of_check'     depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.icc_of_check'        depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w_chain'             depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.curv6_hcurv_sample'  depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.curv6_nonpos_window' depends on axioms: [propext, Classical.choice, Quot.sound]
```

公理口径：`w_pass_0..50` 是 `checkPos … = true` 的**内核 `decide`**（`Bool` 等式，可能公理只有
`propext`/`Quot.sound`；与前车道 `curv6_check_b*` 同口径）。本车道没有单独 `#print` 这 51 条，
但 `#print axioms` 报告的是**传递闭包**：`curv6_nonpos_window` → `curv6_hcurv_sample` → `w_chain`
→ 全部 51 条 `w_pass_*`，其公理集恰为标准三 ⇒ **锥内任何一条都没有 `sorryAx`**（若有一条带
`sorryAx`，上表六条必带）。
零新增 `axiom`/`sorry`/`admit`/`native_decide`（全文仅注释提及）。

---

## 6. 与前车道判词的关系（不推翻，只补充）

1. 前车道"`O(w)`、全窗口 119 盒 @1/256、≈23 min"**复核无误**（本条用同一 `curv6SGoal`
   在同一盒宽上逐字节复现了 `[0.146737, 0.504428]`）。
2. 前车道的建议"centered form 可把 119 压到 ~11 盒 / ~2 min"——**实测否定**：
   centered 的两个现成入口分别被**余项爆炸**（TM，§2）与**节点数/过估**（符号导数，§3）挡住，
   与盒数无关。`O(w²)` 的直觉在这个 shadow 上不成立，因为过估来自**子项相消**
   （`1e8 → 0.33`），而 centered form 只消**同一变量的重复出现**，不消**跨项相消**。
3. 本车道把盒数从 119 压到 **51**（自适应），并把每盒的 Lean 胶水从 13 行压到 2 行
   ⇒ 全窗口闭包的内核成本从 ≈23 min 降到 **9 min 46 s**（51 盒实测）。

---

## 7. 下一步（按性价比）

1. **12 片 V4 / 5D 盒**：本车道的 1D 样本只闭合 `y6` 样本件；5D 盒的盒数按 `Σ|∂f|` 逐维估，
   建议先用同样的 compiled `#eval` 扫描器（`scratch/probe/Sweep.lean` 可参数化）定标，再发车道。
2. **若将来要复活 centered/TM**：必须先做**表示层手术**（把 19 个原子改写为量级 ~1 的
   单分式/因式形式，并给出新 shadow 与 `g4cpCurv6` 的 `ring` 恒等式），否则 TM/`err` 无解。
   这条与 campaign 的 `CertTM2/Jet3` 方向一致，但属于引擎工作。
3. **本模块的复用**：`nonpos_of_check`/`icc_of_check` 是盒划分无关的通用件，
   其它 `hcurv`（12 片的其余 slot）可直接套同形状，只需换 `wBox` 的常量槽位与盒表。
