# DELIVERY — `nli-signcert-smoke-w1` (SignCert 最小接口 + V4 一片 `hcurv` smoke)

车道 `nli-signcert-smoke-w1`，2026-11-28。基线 **`88700aa9`**（`git worktree`
`/tmp/nli-signcert-smoke-w1/tree`，另建 `pristine` 复验 worktree）。
工具链 4.32.2，单 `lean` 进程，复制式池 `/tmp/nli-signcert-smoke-w1/pool`
（`cp -Rc`，删除 4 条既有 `shadow/` 死链后 `find pool -type l | wc -l` = **0**）。
**主仓 tracked 零改动**（`git -C <主仓> status --porcelain` 空）。

快照：`~/c17_backup/lane_snapshots/nli-signcert-smoke-w1/`
（`patch.diff` / `src/` / `logs/` / `scripts/`）。

---

## 0. 判词（一句话）

**PARTIAL / 结构闭合一半**：`SignCert` 接口落地并用 toy + **一条真实的 1D
`√Δ` 腿证书**走通（`g4cpV2_6` 在 V4 `y6` 窗口 `(2, 2.4635)` 上整段 `≤ 0`，
内核 `decide` 证书 + C.2 实值恒等式，全标准三公理）；**完整 `hcurv` 未闭**，
剩余缺口精确定位到 **6 个 `ztgDihY2_y*` 原子影子的 C.2 恒等式**（`ring`/`ring_nf`
在复合分母上卡死，见 §5）＋ **联合区间求值必须细分**（实测自然区间扩张在 `Δ`
上就松 5.7×/380×，见 §4.4）。

| 件 | 判词 |
|---|---|
| `Kepler/Nli/Core/SignCert.lean`（151 行） | **绿** RC=0 / 0 error；公理标准三 |
| `Kepler/Nli/Kernels/Gamma4/Gamma4SignSmoke.lean`（306 行） | **绿** RC=0 / 0 error；6 条抽检公理 = 标准三（`volY6_check` = `[propext, Quot.sound]`） |
| `g4cpV2_6` 腿的 `SignCert`（整窗口） | **闭**（真符号证明，非条件式） |
| `g4cpCurv6` 完整 `hcurv` | **UNRESOLVED**：`S2_6`/`D2_6` 腿的原子恒等式 + 细分（§5） |
| 2D/3D/5D 推进 | 未开始（被 §5 的同一缺口阻断） |
| 12 片批量 | **不建议现在做**（§6） |

---

## 1. 接口（`Kepler/Nli/Core/SignCert.lean`，151 行）

命名空间 `Kepler.Nli.Core`。与任务书给的最小形状一致：

```lean
structure IntervalCert (f : ℝ → ℝ) (lo hi : ℝ) where
  lo' : ℝ
  hi' : ℝ
  mem : ∀ x ∈ Set.Ioo lo hi, f x ∈ Set.Icc lo' hi'
  nonpos : hi' ≤ 0

structure SignCert (f : ℝ → ℝ) (lo hi : ℝ) : Prop where
  nonpos : ∀ x ∈ Set.Ioo lo hi, f x ≤ 0
```

API（全部标准三、有 `#print axioms`）：

| 名字 | 作用 |
|---|---|
| `SignCert.ofInterval` | `IntervalCert → SignCert`（`mem`+`nonpos` 取右端） |
| `SignCert.weaken` | `(lo',hi')` 证书 → 更宽 `(lo,hi)`（`lo' ≤ lo`、`hi ≤ hi'`） |
| `SignCert.mono` | 逐点控制 `g ≤ f` 传递符号 |
| `SignCert.const_nonpos` | 非正常数 |
| `SignCert.add` | 两条 `SignCert` 相加 |
| `SignCert.glue` | **重叠粘合**：`SignCert f a b → SignCert f b' c → b' < b → SignCert f a c` |
| toy：`toy_intervalCert` / `toy_signCert` / `toy_signCert_weaken` / `toy_signCert_glue` / `toy_signCert_add` / `toy_nonpos` | `fun t => -(t-3)^2` 于 `(2,5)`，`norm_num`/`nlinarith` 走通 |

设计要点（两条，写进接口而不是散在车道里）：

1. **`IntervalCert` 是数据（`Type`）不是 `Prop`**（`lo'`/`hi'` 是证据的一部分），
   所以实例必须用 `def`/`abbrev` 引入，`SignCert` 才是 `theorem`。
2. **`glue` 用严格重叠 `b' < b`，不带任何连续性假设**：`x ∈ (a,c)` 时
   `x < b` 走左件，`x ≥ b > b'` 走右件；公共端点不落在任何开区间里，
   这正是细分证书重组时唯一会漏的点，用重叠消掉。这是细分路线（§5.3）的接口前提。

## 2. V4 一片 smoke：`√Δ` 腿（`Gamma4SignSmoke.lean`，306 行）

### 2.1 样本（写在文件头与本节，唯一出处）

```
(y1, y2, y3, y4, y5) = (5/2, 9/4, 5/2, 11/4, 2.0)
```

* 全部 dyadic（`IExpr.const` 只能吃 `Dyadic`，见 §7 ERRATA-1），
* 全部落在 `g4cp_piece_y6_L2` 的假设区间 `[2, 2.8285]` 内，
* 并且落在第一波 `QITNPEA1_1_2` 盒（`y1,y3∈L1=[2.4635,2.6508]`、
  `y2,y5∈L2=[2,2.4635]`、`y4∈HPL=[2.6508,2.8285]`）内，
* `L = -50/13 = -1/(h0-1)`（左支 `lmfun` 斜率）。

### 2.2 已证陈述（真符号证明，无假设泄漏）

```lean
theorem volY2_eval (a b c d e f : IExpr 9) (ρ : Fin 9 → ℝ) :
    (volY2 (P2 a) (P2 b) (P2 c) (P2 d) (P2 e) (P2 f)).evalReal ρ =
      g4cpV2_6 (a.evalReal ρ) (b.evalReal ρ) (c.evalReal ρ)
        (d.evalReal ρ) (e.evalReal ρ) (f.evalReal ρ)          -- C.2 恒等式（√Δ 腿）

theorem volY6_check : checkPos volY6Filled volYBox = true := by decide
                                                              -- 内核区间证书（Int）

theorem volY6_neg {t : ℝ} (ht : t ∈ Set.Ioo (2:ℝ) 2.4635) :
    g4cpV2_6 (5/2) (9/4) (5/2) (11/4) 2 t < 0                -- 整窗口

theorem volY6_signCert : Kepler.Nli.Core.SignCert
    (fun t => g4cpV2_6 (5/2) (9/4) (5/2) (11/4) 2 t) 2 2.4635

theorem curv6_le_of_legs ... : V - A*S + B*D ≤ -0.22         -- 组装（见 §4.5、ERRATA-3）
```

证书链：`fillSqrt`（`isqrt` 算根尾数，`Int` 全可归约）→ `checkPos`（`decide`）
→ 补 `evalReal_fillSqrt`（填尾数不改实值）→ `volY2_eval`（C.2）→ `SignCert`。

`volY6_check` 的公理是 **`[propext, Quot.sound]`**（连 `Classical.choice` 都没有）；
其余六条全部 `[propext, Classical.choice, Quot.sound]`，**零 `sorryAx`**。

### 2.3 为什么这条腿可闭而 `S2`/`D2` 不可（关键结构事实）

`g4cpCurv6 = g4cpV2_6 − (2·mm1/π)·g4cpS2_6 + (8·mm2/π)·g4cpD2_6`，三腿的
C.2 难度完全不同：

* `g4cpV2_6` 的调用树里**只有一处除法、一处 `√`**（`/(12·(√Δ)³)`），
  `ring` 在不做任何分母消去的情况下就能把两侧化成同一正规形 ⇒ **`volY2_eval` 一次过**。
* `g4cpS2_6`（12 个 `ztgDihY2_y*`）与 `g4cpD2_6`（6 个 `ℓmfun·ztgDihY2` +
  `L·g4dDDihY1`）每个原子都有**复合分母**：`(√(4x₁Δ)·u₁₂₆)²`，且分子里还有
  `1/√(4x₁Δ)`；`ring` 的域正规化需要 `(s·u)⁻¹·(s·u) = 1`，**没有非零假设证不了**
  ⇒ 卡在 C.2（§5 精确 residual）。

**重要正面结论**：`g4cpCurv6` 的**全部原子在求导后都是代数的**（只有
`√`／有理运算，没有 `arctan`）。任务书与 campaign 文本里的「`√Δ`/arctan 派生项」
只在**未求导**的 `dihY` 层面成立；二阶导闭式 `g4cpCurv6` 里 arctan 已被消掉。
这意味着**不需要 `Interval.arctanI`**，证书只需 `√` 尾数 —— 这是一条实打实的降本
（`qitnpea-table-probe-w1` 为 atan 准备的那套件在本债上用不到）。

## 3. 编译 / 公理 / patch（实测）

```
nice -n 19 lean 4.32.2 --threads 1 -R <root> -o <pool>/…/X.olean <src>
```

| 文件 | 时间 | 峰值 RSS | RC | error |
|---|---|---|---|---|
| `Kepler/Nli/Core/SignCert.lean` | 1.87 s | 2.88 GB | 0 | 0 |
| `Kepler/Nli/Kernels/Gamma4/Gamma4SignSmoke.lean` | 5.17 s | 6.03 GB | 0 | 0 |

（均在 `pristine+patch` 树上复跑，日志 `logs/Final_SignCert.log` /
`logs/Final_SignSmoke.log`；`pressure` 全程 1，单 lean 进程。）

* `patch.diff`：2 文件 / **+457 行**（151 + 306），sha256
  `af456f7bed6c98b47627e80db15209cebc2115155f8bdc741e66188437b0bf5c`；
  在独立 pristine `88700aa9` worktree 上 `git apply --check` **PASS**，
  apply 后两文件 sha256 与车道文件**逐字节一致**
  （`497ff6a9f15b2e0348f9e133e9c35feb9546decebf37e9ded7e05afa764a7917` /
  `0fb7796fff5cc212ca8203520142d5addd09285e19873941a0ac50b4cba50962`）。
* 主仓 `git status --porcelain` **0 行**；无 commit / 无 push。

## 4. 数字（实测与导航分开）

### 4.1 引擎算出来的证书区间（实测，`#eval`，`logs/EvalCert.log`）

```
0 − g4cpV2_6(样本, ·) ∈ [ 3736201155846025773914564683349520·2^-116 ,
                          22641901764282073005623730123149030670·2^-120 ]
                      = [ 0.0449729 , 17.0339 ]
```

即证明 `g4cpV2_6 ∈ [−17.0339, −0.0449729]`。真值区间（导航，float）
是 `[−0.6339, −0.5448]`：**符号对、但松 ~380×**。

### 4.2 `Δ` 的自然区间扩张（实测）

`Δ(t) = deltaY (5/2) (9/4) (5/2) (11/4) 2 t` 在 `t ∈ [2, 2.4635]`：

| 量 | 值 |
|---|---|
| 引擎在 box 上算出的 radicand 区间 | `[55.9037, 540.1332]` |
| 真值范围（float，201 点） | `[236.2412, 332.6510]` |
| `dΔ/dt` | 238.1（t=2）→ 165.9（t=2.4635） |

单变量四次多项式的自然区间扩张在 0.46 宽窗口上就把 `Δ` 放宽 5.7×（下端），
这是 §5.3 必须细分的直接原因。

### 4.3 三腿的数值范围（导航，`scripts/curv6.py`，float 直译闭式）

| 腿 | 窗口上的范围 |
|---|---|
| `g4cpV2_6` | `[−0.6339, −0.5448]` ← **本车道已证 `< 0`** |
| `g4cpS2_6` | `[−0.5012, −0.3632]` |
| `g4cpD2_6` | `[−1.6219, −1.3778]` |
| `2·mm1/π` | `0.64431…` |
| `8·mm2/π` | `0.064717…` |
| `g4cpCurv6` | `[−0.4903, −0.3268]` |

12 个原子的逐个量级（t=2.2）：`[+0.16, −0.29, +0.05, +0.16, −0.26, +0.03,
+0.12, −0.26, +0.05, +0.12, −0.29, +0.03]`，和 `−0.3912`：**4.4× 抵消**。

### 4.4 第一波盒上的最坏点（导航，4000 随机样本，含 t 端点）

| 盒 | max `g4cpCurv6` | argmax `(y1..y5,t)` |
|---|---|---|
| `1_1_2` | **−0.2079** | (2.6409, 2.0065, 2.5235, 2.8065, 2.0277, 2.0) |
| `1_2_0` | −0.3824 | (2.6151, 2.3609, 2.6714, 2.4626, 2.3171, 2.0) |
| `1_1_1` | −0.2789 | (2.6478, 2.0314, 2.4701, 2.6058, 2.0742, 2.0) |

本车道的样本 `(5/2,9/4,5/2,11/4,2)` 上方差余量 **0.327**，属于「好点」；
`1_1_2` 的真最坏点只有 **0.208** 余量 —— 全 5D 证书的余量按最坏点算，不是按本样本。

### 4.5 组装（已证，但把一条负面事实钉死）

`curv6_le_of_legs` 证明：**独立**三腿区间（`V ≤ −0.545`、`S ≥ −0.501`、
`0 ≤ A ≤ 0.6444`、`D ≤ 0`、`B ≥ 0`）只能给出

```
g4cpCurv6 ≤ −0.22
```

而真值是 `−0.327`。差的那 `0.1` 来自 `V` 与 `S` 在 `t` 上的**相关性**
（两者都随 t 变，`−A·S` 变大时 `V` 同时变小）。**结论：`hcurv` 不能用
「三腿各自区间 + 组装」证，必须对联合表达式做一次区间求值**（这也解释了
`qitnpea-v4-concave-w1/DELIVERY.md` §4「negative sign is a genuine cancellation,
not a termwise fact」）。本车道把这条写成定理，避免后续车道再走这条死路。

## 5. 完整 `hcurv` 的剩余缺口（精确到子式/包络）

`hcurv : ∀ t ∈ Ioo 2 2.4635, g4cpCurv6 y1 y2 y3 y4 y5 t (-50/13) ≤ 0`，
对本车道的具体样本，**只差**下面两件（按依赖顺序）：

### 5.1 缺口 A：6 个 `ztgDihY2_y*` 原子影子的 C.2 恒等式

需要（与 `volY2_eval` 同型，但每个都要跨复合分母）：

```
dihX6_eval   : (dihX6 (P2 a)…(P2 f)).evalReal ρ = g4dDihX6 (a.evalReal ρ)…
dih2x6_eval  : 同上，接 ztgDihX2_x6
dih2y1..6_eval : 6 条，接 ztgDihY2_y1..y6
```

* **实测卡点**（`Scratch/IdStage12*.lean`，日志在快照 `logs/`）：
  `dihX6_eval` 的 `simp [IExpr.evalReal, g4dDihX6, deltaX, deltaX5, upsX, …]`
  之后剩下的目标是一个 **467 KB 的域恒等式**
  （`set_option pp.maxSteps 10000000` 实测），`ring` 与 `ring_nf` 都**不闭**。
  差异点就是 `(s·u)⁻¹·(s·u)` / `(s·u)²` 的约分：`ring` 把 `(a·b)⁻¹` 正规化成
  `a⁻¹·b⁻¹`（实测 `(a*b)⁻¹ = a⁻¹*b⁻¹` 可被 `ring` 直接闭），随后需要 `s⁻¹·s = 1`，
  **没有 `s ≠ 0` 就证不了**（实测 `(2*x/(s*u))*(s*u) = 2*x` 在 `field_simp` 后
  仍剩 `x*s*u*s⁻¹*u⁻¹ = x`）。
* **解法（两条，都已定位到具体 lemma）**：
  1. `div_eq_div_iff`（`hb : b ≠ 0`、`hd : d ≠ 0`）+ `ring`：
     把每条原子恒等式降成**多项式**恒等式（无逆元），`ring` 必闭。
     每个原子只需 **2–4 条非零假设**：`√(4x₁Δ) ≠ 0`（← `Δ > 0`、`x₁ > 0`）、
     `upsX x₁ x₂ x₆ ≠ 0`、`upsX x₁ x₃ x₅ ≠ 0`；
  2. 或 `field_simp` + 同一批非零假设（`field_simp` 实测能吃 `s*u ≠ 0`，
     但吃不动 `s⁻¹`，所以假设要给到 **单个因子**）。
* **不是数学问题**：这些都是真恒等式（`volY2_eval` 已示范同型可证），
  纯粹是分母消去的 tactic 工程。
* **先例**：`qitnpea-wave1-y6-w1` 的 C.2（`QITNPEAY6Dih1.lean`）正是死在这一步，
  记 `BUDGET_EXHAUSTED(16 GB memcap)`；本车道用 1D 样本把该步骤的**最小复现**
  建出来了（`scratch/IdStage12b/c/d.lean`，快照内），后续车道可直接在
  `~/c17_backup/lane_snapshots/nli-signcert-smoke-w1/scratch/IdStage12*.lean` 上续作
  （`DSLTest.lean` = 单原子 + `D` 定义，`RingProbe.log` = `ring`/`field_simp` 行为实测）。

### 5.2 缺口 B：`g4cpD2_6` 的 `ℓmfun` 因子与 `L·g4dDDihY1`

* `ℓmfun(yᵢ/2)`（i=1..5）是**常数**（样本 dyadic ⇒ 值是有理数），
  `D2` 影子用 `lm` 节点（`ite` + 三角不等式分支）已由 pilot 证明
  `lm_eval : (lm y).evalReal ρ = lmfun (y.evalReal ρ / 2)`（可复用）；
* `L·g4dDDihY1` 的 `L = −50/13` 用 `.div` 节点（`C (-50) / C 13`）即可，
  或按 §7/ERRATA-2 换成 dyadic 区间变量；
* 这一腿**没有新的数学缺口**，只等 §5.1 的原子恒等式。

### 5.3 缺口 C：联合区间求值必须细分

即使 A/B 全闭，把三腿拼成一条 `g4cpCurv6` 影子后，**单盒**求值会松到无意义：

* 单盒 `Δ` 扩张 `[55.9, 540.1]` vs 真值 `[236.2, 332.7]`（§4.2），
  `√Δ` 腿的证书区间相对真值松 **~380×**；
* 拼接后需要绝对精度 ~0.1（余量 0.207–0.327），按自然区间扩张的 `O(w²)` 估计，
  窗口要从 0.4635 缩到 **~0.06 或更小**，即 **8–32 个子盒**；
* 接口侧已备好 `SignCert.glue`（严格重叠，无连续性假设），
  子盒只需给出各自的 `checkPos … = true`（`decide`，每个都是独立 Int 归约，
  实测单盒 5 s 内量级），再用 `glue` 链起来。
* 注意 `fillSqrt` 必须**按子盒**重算根尾数（`fillSqrt box e` 已经是 box 的函数，
  直接换 box 即可），不能沿用全窗口的尾数。

### 5.4 缺口 D（域侧，不在本车道）

`hΔ : ∀ t ∈ Ioo 2 2.4635, 0 < deltaY …` 与 `hcont` 仍是 `g4cp_piece_y6_L2`
的假设（v4 车道已列）。本车道的 `Δ` 数值下界 ≥ 236.24（导航），
所以 `hΔ` 是纯多项式正性，`nlinarith` 可望闭（未做）。

## 6. 建议：12 片批量**现在不做**

1. **先闭 §5.1**（6 条原子恒等式）：用 1D 具体样本当最小测试
   （`div_eq_div_iff` + 非零假设），一条过就 6 条同法；
   代价估计：每条 ~40 行，6 条 ~240 行，风险是 `field_simp` 的内存（pilot 16 GB 前科）。
2. **再闭 §5.3**（子盒细分）：先做本样本的 8–32 子盒全 5 腿证书，量出真实盒数。
3. **最后才是 12 片**：`hcurv` 的 5 个自由坐标意味着每个片要**5 维盒**的
   区间求值（不是 1D），`IExpr` 的变量数 9 已够（6 坐标 + π/mm1/mm2 或 A/B），
   但 `checkPos` 在 5 维盒上的松度会更大，细分是**逐维**的 ——
   这是 `qitnpea-wave1-y6-w1` 12 片 16 GB 的真实来源。
   本车道的 1D 结果只证明「接口形状 + 一条腿的真符号证明成立」，
   **不足以**宣称 12 片可批量。

## 7. ERRATA

1. **「V4 片表角点」不能用**：`IExpr.const` 只能吃 `Dyadic`（`⟨m,e⟩`），
   而第一波角点是有理数 `2.4635 = 4927/2000`（分母含 5²，非 2 幂），
   **没有 dyadic 表示**。本车道因此改用第一波盒内的 dyadic 内点
   `(5/2, 9/4, 5/2, 11/4, 2)`。任何「逐角点表格」路线若要求 const 节点，
   必须改用 `qLo/qHi`（`⌊n·2^80/d⌋`，`qitnpea-table-probe-w1` T1）包一层，
   或把角点坐标也做成变量。
2. **`(2·mm1/π)`、`(8·mm2/π)` 不必走变量**：`Kepler.Text.Gamma4EnvNum`
   已有 `g4d_mm1_bounds : 1.0046 ≤ mm1 ≤ 1.014`、`g4d_mm2_bounds :
   0.0248 ≤ mm2 ≤ 0.02557`，`Gamma4Val` 有更紧的 `g4v_mm1_bounds`/
   `g4v_mm2_bounds`/`g4v_pi_bounds`（注意 `Gamma4Val.olean` 在本 checkout
   记录了一个已不存在的 `Gamma4Val0` 依赖，可能不可加载 —— 本车道未用）。
   π 用 Mathlib `Real.pi_gt_3141592`/`pi_lt_3141593`。三者都用 dyadic 盒
   （如 `[3.140625, 3.15625]`）即可，**不需要**把 π/mm1/mm2 做成 `IExpr` 变量
   再走 `DInterval.div`。
3. **「三腿区间 + 组装」是死路**（已写成定理，§4.5）：独立腿界只到 `−0.22`，
   拿不到符号。`hcurv` 必须联合求值。
4. **任务书/`docs/nli-campaign.md` §8.9 的章节号漂移**：该文件 §8 是「下一步清单」，
   V4 凹性判词在 §8 第 9 条（`nli-campaign.md:999-1006`），无 §8.9。
   `qitnpea-v4-concave-w1/DELIVERY.md` §5b 已记同一条，本车道确认。
5. **`g4cpCurv6` 无 arctan**（§2.3）：campaign 文本的「`√Δ`/arctan 派生项」需要
   在「已求导的闭式」口径下修正为「只有 `√Δ`」。这直接影响所需件：
   `Interval.arctanI` 与本债无关。

## 8. 文件清单

```
lean/Kepler/Nli/Core/SignCert.lean                    151 行（接口 + toy）
lean/Kepler/Nli/Kernels/Gamma4/Gamma4SignSmoke.lean   306 行（DSL + C.2 + 证书 + SignCert）
patch.diff                                             +457 行 / 2 文件
```

快照内另有：`src/`（两个文件的副本）、`logs/`（全部编译/探测日志，含
`IdStage12*` 的 467 KB residual）、`scripts/curv6.py`（float 导航模型，
逐字转写闭式）、`scripts/lean1.sh`/`env.sh`（单进程 wrapper + `LEAN_PATH`）。
