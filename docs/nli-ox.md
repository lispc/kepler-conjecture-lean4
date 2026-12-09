# nli-ox.md — Ox 家族细节文档（LIVE）

> **LIVE**（2026-12-04）：`nli*` 的 **Ox 家族**专题——对象、账本、路线、成本、
> 资产地图与 ERRATA。**族级导航**在 [`nli-campaign.md`](nli-campaign.md)；
> **实时计数唯一出处**在 [`priority-queue.md`](priority-queue.md) 文件头与 §1/§8，
> 本文只写结构与可复算的估计，不抄实时计数。
>
> 范围：107 条 Ox γ4 子债（`nliOx3q1h_n1..n4_i*`）、42 条 rest/Tsk atan2 债、
> RIBCYXU 9 析取 bank、WKGUESB/IYOUOBF 等大债，以及 413/432 DAG、x-space、
> HOL `m_taylor_interval` 路线。829 专题在 [`nli-829-hessian.md`](nli-829-hessian.md)。

## 0. 一句话现状

- **106 γ4 子债**（107 − 1：`n1_i30` 已于 2026-12-05 真证，`4fd7a3876`，SORRIED 367→366）：全部单正性、无析取；值 DAG 路线在 `n1_i30` 撞到 Δ sqrt guard
  与 `dMul` 二阶膨胀；x-space 桥已定理化（`xOxF_sq`）但值通道仍 NO-GO；
  **HOL 生产路线已读实 = 纯 `pass`/`glue` 二分树（最宽轴中心切），
  mono/raw/convex 全部禁用**（`m_verifier_main.hl:655-672`；urban 全日 23,237
  case 实测 mono=0）；**同规则 split + 我方 kit pass 实测叶数 1.30–2.27× HOL
  （≤3× 带）、零失败叶**（`ox-hol-split-parity-w1`，4 条最小债；§2.7）；
  **决定性变量是 atan 表示**（plain 有 ~0.045 常数墙，必须 π/4 range reduction）；
  CPU 在 @10.96 s/叶仍 4.52×，@2.43 s/叶 ≈1.02× ⇒ 剩余缺口全在 per-leaf。
  mono：**数值 TWO-LEAF**（每 prep 叶 4 mono+1 pass、1 证书/债），但
  **sound Hessian 包络缺件**（`∂²/∂³` 自然区间 228–37,396×/10^5–10^6×；
  kit 0/3 盒构造）⇒ 不是现成可落。
- **42 open rest/Tsk**：`nliTskWKGUESBsym` 是最大单债（HOL 636,861 pass 叶）；
  `nliTskRIBCYXUsym` aware 重定价完成 = **2.40–2.60× HOL（value-check-only，
  WITHIN）**，语义终端另计（§2.18/§3）；`nliTskIYOUOBFsharpv2` 已闭，
  `nliTskIYOUOBFsym` 仍 open。
- **RIBCYXU 锥**：精确 N_base 24,211 / N_aware 13,797；aware 减叶 43.0%；
  全量 t 分布 `max|Ic| = 0.7232`（0 节点 ≥1）；退化 B′ pilot NO-GO；
  完整 cover/MTree/接线未做；终端 = rad2 式 shared shape fold（未建）。

## 1. 账本与对象

### 1.1 107 条 γ4 子债（`nliOx3q1h` 的残余）

- 来源：HOL `OXLZLEZ 6346351218` 的 **230 条**（5 case × 46 record，
  `merge_ineq.hl:78-92`）。Lean 侧 `ox3q1hP25` 是 230 条合取
  （`PackingAuto25.lean:94`），`nliOx3q1h` 逐条 `constructor` 接线
  （`Nli.lean:2860`）。
- 已闭：46 条线性（case 0，`6ed400a5`）+ 5 条 n=3 严格包含派生
  （`4e2837be2`）+ 72 条 declaration 级派生（`ecd21a266`，其中 28 条
  alias-only 按 2026-12-02 口径计入）⇒ **107 open**。
- 形状（107/107）：单正性 `> 0`，无 ∨/∧/ite；
  `gamma4fgcy (*1/2 if n=1) + B·dihY + a·y1 + b·Σ(y2,y3,y5,y6) + c > 0`
  （n=1 另有 `bump(y1/2) - bump(y4/2)`）。
- 结构：n1 **41** / n2 **35** / n3 **22** / n4 **9**；**22 个 B 签名**、
  **46 个不同 6D domain tuple**；lmfun 阈值**不分叉**（642 个 y_i 区间无一跨
  `2*h0 = 2.52`）⇒ 只需 `lmfun_eq_lin`/`lmfun_eq_zero`。
- HOL pass 叶：**995,048**（urban r3658）；中位 **6,553**，min **506**
  （`n1_i30`），max **45,116**（`n1_i10`）。

### 1.2 42 条 rest/Tsk atan2 债

- 42 行 = 38 `nliRest*` + 4 `nliTsk*`；已闭声明 2 条
  （`nliRestRQWUDDU`、`nliRestFHBVYXZa` alias-only）+ `nliTskIYOUOBFsharpv2`
  （2026-12-03 `f4b39ce9c`，SORRIED 369→368）⇒ **39 open（36 rest + 3 tsk）**。
- open Tsk：`nliTskIYOUOBFsym`、`nliTskRIBCYXUsym`、`nliTskWKGUESBsym`。
- atn2 节点分布：1×1 / 5×1 / 9×4 / 14×34 / 23×2，合计 564。
- HOL pass 叶：39 条已知合计 **2,481,197**（urban）；中位 37,821；
  最大 **`nliTskWKGUESBsym` 636,861**。`nliTskIYOUOBFsharpv2` 的 HOL 叶数
  从未跑过（UNRESOLVED），不拿 `IYOUOBFsym` 24,468 或 Phase A 144 凑。

### 1.3 RIBCYXU 9 析取 bank

- 债：`nliTskRIBCYXUsym`（`Nli.lean:763`），陈述 `bank_TSKAJXYRIBCYXUsym`
  （`PackingAuto21/Part01.lean:279`，HOL `ineq.hl:183`）。
- 盒 `[2.001, 2hmin] × [2, 2hmin]⁵`；9 析取 =
  `0 < gamma4 ∨ y1<y2 ∨ y1<y3 ∨ y1<y4 ∨ y1<y5 ∨ y1<y6 ∨ y2<y3 ∨ y2<y5 ∨ y2<y6`。
- 否定 = 有序锥 C（8 条 GE），体积 **1/24**；锥外点由析取直接为真，**证书只需覆盖 C**。
- HOL：96 片 interval 证书、**21,133 pass 箱 / 15.6 CPU·h**；wlog/ordered-cone
  是 `merge_ineq.hl:1524 REAL_WLOG_SIMPLEX`（下游，不参与 bank 证明）。
- Lean：`OxRibcyxuData`（413 节点 C0 单 cell）、`OxRibcyxuAlign`（`sRoot` MATCH）、
  `PackedRuleXTight`（`pCheckXT` 10.96 s/叶）；完整 cover/MTree 未建。

### 1.4 WKGUESB / 其它大债

- `nliTskWKGUESBsym`（`Nli.lean:775`）：盒
  `[2hplus,√8]×[2.01,2hmin]×[2,2hmin]×[2hplus,√8]×[2,2hmin]²`；
  14 atn2、648 节点；`|t|=10.000063`（tag-10 不可能，tag-11 必须）；
  HOL 636,861 pass 叶。
- 语句是 **5 析取**：`0 < gamma4 ∨ y2<y3 ∨ y2<y5 ∨ y2<y6 ∨ y1<y4`；否定 =
  4 关系锥 `{y2≥y3, y2≥y5, y2≥y6, y1≥y4}`，体积 **1/8**。
  ⇒ 与 RIBCYXU 同型的 cone 优化**尚未审计**（零 Lean aware 审计待批）。
- 其它 top：`GLFVCVK4` 297,446、`QITNPEA5400790175b` 151,359、`IXPOTPA`
  131,816、`QITNPEA9939613598` 120,029、`TEWNSCJ` 116,314 叶。

## 2. 路线与状态

### 2.1 值 DAG（413 家族）

- 模板：`gamma4fgcy` 值 DAG，按 atn2 数分 5 类
  （104 / 371 / 569–585 / 641–693 / 1065–1069 节点）。
- 已落库：`OxGamma4Cell0`（413 节点 C0 单 cell）、RIBCYXU 413 对齐
  （`1a8b8d70b`）、`NliUnifiedX`（`b1ae49303`）、`OxAtanBridge`（`e2098ddce`）。
- `n1_i30` pilot（`ox-valuedag-pilot-w1`）：451 节点、13 个 tag-11 atan、
  9 个 π/4 移位；4 个角点点证书真证。两堵墙：
  1. **Δ 的 sqrt guard**：盒上 `dVB(Δ) = [-12.75, 597.5]`，全盒值 DAG 不能构造；
     k=4/8/16 的 value slack −4.30/−0.083/−0.0183 ⇒ 正 slack 需 k≳50（~1e7 叶）。
  2. **二阶通道**：10-slot 归约 value 通道 k=4 256/256 过（worst +7.14），
     但 `max H11.hi=+89.52`、`min H44.lo=−96.76`、`∂F/∂y4=-23.43`；
     放大器 = `dMul` 的 `PB_a·PB_b`（中间 e≈−1.6e4/−1.8e4，~75×）。
- Variant A 探针（`ox-variantA-probe-w1`）：仿射部分把 H11 包络 181.58→0.282
  （643×；H44 966×），k=4 最坏盒 H11 slack +0.897 / H44 +0.095；但
  `ValidA.h_mem` 的全箱 ∂⁴F 包络未解决（自然区间/TM-2/4/kit e 均差 6×）。

### 2.2 S2a 432 `-f''/S`

- 对象：`∂²(c2_mfuna)/∂y4² = S·g(y)`，`S=√Δ`；Gram 恒等式归约后纯有理
  （0 sqrt/0 atn/0 acs，2 个 tag-7 字面）。
- 节点：AST 736 → CSE 460 → **432**（10 rat + 6 coord + 185 add + 57 sub +
  169 mul + 3 inv + 2 lit）。
- 实测：`OxCse432*` 8 叶（`n2_i0` 的 y4 family、box1、B=0.129913），
  **2.43 s/叶**；`OxSlice` 93 节点 1.20 s/叶。
- 结构缺口：只有 **y4 轴**有 AST/Gram；y1/y2/y3/y5/y6 五轴没有；377/378
  family 没有叶表；只覆盖 107、不覆盖 42；总量 2,196.3 h @2.43 也不比值 DAG
  的 2,346.5 h 便宜 ⇒ **可选第二路线，不是主路线**。

### 2.3 x-space prep 重放

- HOL 对 107 的每条是 **x-space `ineqm`**（`x_i = y_i²`），用
  `frac_left/right`、`bisect_left/right` 手工树 + 区间 Taylor；不是 y-space
  值 DAG。4 条最小债的 prep 树：`n1_i7` 2 叶（x2 @439/1250），
  `n1_i30`/`n2_i44`/`n3_i30` 各 1 叶；pass 叶 661/506/583/595。
- 侦察（`ox-xspace-prep-recon-w1`）：107/107 解析（230/230 prep id；
  7,318/7,318 `ineqm`）；107/107 顶层 x 盒 == Lean y 盒逐坐标平方；
  230/230 split trie 体积和 = 1；表达式
  `HOL_expr(x=y²) = −LeanLHS(y)` 403 点/债 max abs ≤3.22e-15；
  `Σ4 solY = 2Σ6 dihY − 4π` 残差 3.11e-15。
- **ERRATA**：prep 树叶 ≠ HOL pass 叶——107 合计 **4,426 prep 叶 vs
  995,048 pass 叶**（后者是 Taylor 证书叶）；正确 1:1 是 prep 叶 ↔ 语句数
  （230/230 0 差）。
- 桥 pilot（`ox-xspace-bridge-pilot-w1`）：`OxXSpaceBridge.lean` 306 行，
  **`xOxF_sq : HOL_expr(y²) = −LeanLHS(y)` 定理化**（标准三、零 sorry）；
  但值通道 NO-GO：`sqrt(4·x₂·Δ)` dVB `[-1841.6,+14001.3]`、`dSqrtOK` 假；
  `sqrt(Δ)` dVB `[-39.45,+74.20]`，`Σw|g|=5.29` 而 `err/2=51.54`
  （`dMul` Hessian 放大）；≤16 盒 slack 全负；k=5 625 盒 median +0.048 /
  min −4.47；min 每步 ÷4 ⇒ k≈8–10（~1e4 叶）才全覆盖，超预算 3 个量级。
  **结论：x-space 没绕开 `dMul`；瓶颈是证书语言，不是坐标系。**

### 2.4 HOL `m_taylor_interval` + `M_verifier` 树（当前主攻）

- **证书语言**：`formal_ineqs/taylor/m_taylor.hl` 的 **`m_taylor_interval`（仿射多项式
  + Hessian 界）** + `verifier/certificate.hl` 的
  `Result_pass` / `Result_pass_mono` / `Result_mono` / `Result_glue` /
  `Result_ref`（`mono_status` 四字段：variable/decr_flag/df0_flag/ti_flag）。
- **但生产路径不用 mono/glue-convex**（2026-12-04 编排者读实 + urban 日志实证）：
  - `verifier/m_verifier_main.hl:630-700` 的 `verify_disj_ineq0` 对全部
    Flyspeck prep 生成物（`ineqm`/disj 路径）**强制**
    `mono_pass_flag=false`、`convex_flag=false`、`allow_derivatives=false`、
    `mono_depth=0`、`max_depth=200`（`:655-672`）。
  - 搜索规则 `informal/informal_search.hl:181-205`：**纯 `pass`/`glue` 树**——
    每步取**最宽轴**、在**盒中心**二分；先试 raw 区间（`eval0`），
    再用 `m_taylor` **二阶上界**判 pass；不 pass 继续 split。
    pass 公式 = `f_hi + Σ w_i|df_i| + ½Σ_{ij} w_i w_j|dd_ij| < 0`
    （`taylor/m_taylor.hl:1123,1179-1255`）。
  - **urban 生产日志实测**（`azure/results/urban/out`，脚本聚合）：
    全日 23,237 case 全为 `prep-*`，**mono=0 / pass_mono=0 / pass_raw=0 /
    glue_convex=0**；Ox 记录 `prep-OXLZLEZ 6346351218` =
    **7,318 cases、1,601,434 pass 叶、Time 合计 1,603.91 CPU·h**
    （max case 3,772.6 s；例 `(3 4,7)` 284 叶 / 1,151.3 s）。
- **结论（重定向）**：HOL 的 Ox 生产路线是 **split-until-Taylor-2-pass**，
  不是 mono 树。我们 `ox-mtaylor-mono-glue-pilot-w1` 的 mono 是**超出 HOL** 的尝试，
  其卡点（通道宽度 ~170×）不影响 parity；`glue`/`ref`/`pass` 节点实现仍是
  parity 复刻的正确资产。**未决 parity 问题** = 同一「最宽轴中心二分」规则下
  我方 `tmCheckA` pass 的叶数 vs HOL 的逐 case 叶数（`ox-hol-split-parity-w1` 在飞：
  `n1_i30` HOL 506 叶、`n1_i7` 661、`n2_i44` 583、`n3_i30` 595）。
- **Lean 资产（pilot 已完成）**：`MTree.lean` 339 行实现四类节点 +
  **`checkTree_sound`（标准三）**；实例 `n1i30TinyBox_pos`（宽 `2^-13` 角点邻域）
  = 10 节点/1 叶盒，标准三。mono 在陈述宽盒被通道宽度挡住（完美余量 `+0.0616`
  vs kit `≈−22`，≈170×；`Δ`/`sqrt` 守卫全盒构造失败），属 beyond-HOL 尝试；
  `glue`/`ref`/`pass` 节点与 `tmCheckA` 正是 parity 复刻所需的资产，
  mono 保留但不再作为 Ox 主路线。

### 2.5 顶层 merge / combinator

- HOL `merge_ineq.hl`：230 条定义为合取 `ox3q1h`；
  `combinator_lemma` 用 **四个 `dih_y` 之和 = 2π** + 线性组合 `<0` 推出
  目标 `gamma4/2 + bump + Σgamma4 > 0`；`ox3q1h_merge`（13 变量）在
  `hminus_h0_hplus`（2.52）切分后用 `ASM_MESON_TAC`；
  `OXLZLEZ3.hl:6195` 的 `real_model_ox3q1h_merge` 直接使用它。
- 注意：merge 是**顶层几何组装**，不能替代 230 条数值 prep；prep 仍是每条
  自己的 x-space 证书。

### 2.6 prep 覆盖层（M-01，已 GO，`ad596d62a`）

- `OxPrepCover.lean`（254 行）：HOL prep 的 4 个 op（`bisect_left/right`、
  `frac_left/right`）语义 + 精确 `QR` 切点（**切点由 op 计算，无数据通道**）
  + `PrepCover`/`coverB`/`cover_point`（任意 `P` 通用）。
- `OxPrepCoverInstances.lean`（543 行）：`n1_i7`（2 叶，主）与 `n1_i30`
  （1 叶）全链内核闭合；`i7_coverB := rfl`，落地 `Cover6.PosTree6.coversB`
  接受同一棵树；e2e 在**显式 x-space 叶证书假设**下证 `0 < Fn y`；
  `xOxI7_sq` 自证桥。27 条 axioms 全标准三、零 sorryAx。
- **关键结论**：
  1. 根盒端点含 `4·hminus²`（无理）⇒ **x-space 重放 + `y²` 桥是唯一路线**；
     叶盒建在有理外壳上，是 HOL 叶的外包（`i7Cut = 5908260709/1250000000
     ≥ 精确切`）。
  2. `Split[...]` 在 `ineqs0.txt` **0 次**；Oxl 语料只用 bisect/frac
     （`bisect_left 26,804 / bisect_right 9,528 / frac_left 10,781 /
     frac_right 5,108`）⇒ 107 全量不需要 `Split` 语义。
  3. `C0/2 = 4·mm1` 精确成立，闭合 `unit6` 转写假设。
  4. 全量 [EST] ≈ **12k 行发射数据**（4,426 叶 + 4,319 节点 + ~2.7k e2e）；
     **瓶颈不是树层，而是 4,426 条 x-space 叶证书**（G7 值通道未测）。

### 2.7 HOL split parity（实测，`ox-hol-split-parity-w1`）

- **台账**：urban 148 个 stdout 的 `prep-OXLZLEZ 6346351218` 共 **7,318 case**；
  `pass` 合计 **1,602,282**、`Time` 合计 **1,603.91 CPU·h**；`pass_raw/mono/
  glue_convex/pass_mono` **全 0**、`glue = pass − 1` **7,318/7,318** 成立。
  107 open = **4,426 case / 995,048 叶 / 1,009.58 h**（与独立台账逐债 107/107 相等；
  min 506 = `n1_i30`，max 45,116 = `n1_i10`）。
  **ERRATA**：此前编排口径 1,601,434 比逐块求和少 **848**，来源 UNRESOLVED；
  107 合计与 Time 全对得上，故只影响总量口径。
- **同规则切树 + 我方 kit pass**（最宽轴、盒中心、max_depth 200）：
  | 债 | HOL 叶 | 我方叶 | 比值 | 深度 | guard | fail |
  |---|---:|---:|---:|---:|---:|---:|
  | `n1_i30` | 506 | 660 | **1.304×** | 31 | 16 | 0 |
  | `n2_i44` | 583 | 900 | **1.544×** | 25 | 15 | 0 |
  | `n3_i30` | 595 | 945 | **1.588×** | 28 | 15 | 0 |
  | `n1_i7` | 661 | 1,072 | **1.622×** | 24 | 16 | 0 |
  | `n1_i7`（prep 单元镜像） | 661 | 1,497 | **2.265×** | 24 | 31 | 0 |
  ⇒ **义务数全部 ≤3× 带**；零失败叶。
- **决定性发现 = atan 表示，不是 mono**：kit `atnw` 的 17 阶截断在 `|t|→1`
  的点误差 ≈0.087/dih、总墙 ≈0.045，**不随盒宽收敛**（depth 60 仍 −0.045）；
  用 atan2 式 π/4 range reduction `u=(t+1)/(1−t)` 后同一 depth-39 盒
  slack 由 −0.047 变 **+0.0038**。auto-only 表示 `n1_i30` = **3.14×**（刚超带），
  best2（pilot 规则 + auto）回到 **1.30×**。这是 mono pilot「kit 通道 −22」的
  同一根因的一半：atan 值误差 + Hessian 通道叠加。
- **Δ/sqrt 守卫**：只出现在 depth 0–4（15–16 个 inconclusive 盒，max x-width
  2.06932 / depth-4 1.03466），**没有任何 x-width <1.03 的盒再触发**；
  全部继续 split、0 失败叶；真 Δ 在角点 = **117.04 > 0**。不是数学障碍。
- **CPU 两面**：叶数 1.30–2.27×（带内），但 @10.96 s/叶 = **4.52×**
  （单债 3.8–5.2×）；@2.43 s/叶（`taylor-cert-ox736` 的 432 节点 DAG
  checker-only 实测）≈ **1.02×**。**差的 3 倍全在 per-leaf，不在切树**；
  2.43 s 是 DAG432 口径，不等于全值检查器，需另测。
- **限定**：只跑 4 条债（2,345 叶 = 107 的 0.24%），不外推其余 103 条；
  prep 单元镜像切点用我方外向盒重算（~1e-5 x 差）。
### 2.8 prep 叶通道探针：数值上 `TWO-LEAF`，但 sound 包络缺件

- **对象**：`n1_i7` 两 prep 叶 + `n1_i30` 单叶（盒 = Lean 有理 x 盒的 sqrt 像）。
- **数值判词 `TWO-LEAF`**：每个 prep 叶用 **4 `mono` + 1 `pass` 的 5 节点树**
  即可，零 glue；`y2,y3,y5,y6` 全宽单调增（完美通道余量 +0.023…+0.113），
  坍缩后 `y4` 在 `(y1,y4)` 面单调减（+0.105…+0.169，**0 段**），
  `y1` 直接在该 2 维面 `pass`（slack +1.8e-3/+4.0e-2/+3.3e-4）；
  同一棵树在 `i7_root` 也过 ⇒ **1 证书/债**（2 是上界）。
- **所需通道**：首个 mono 节点要求全箱 Hessian 包络 ≤ **1.77–2.14×** 真包络；
  centered 数值通道给 **1.06–2.41×**（采样 sup，非 sound）。
- **当前 kit 不可用**：三个目标盒 **0/3 能构造**（`i30` 在 `sqrt(Δ)`：
  VB `[-12.75,597.51]` 需 1.044×；`i7` 两叶在 `inv(sqrt(4x1Δ))`：
  需 4.01×/6.24×）；能构造的 k=4 子盒 Hessian 膨胀 **30–791×**，
  k=4→8 只降 2.2–3.6× ⇒ mono 走 kit 需 **≥10^5 胞/债**——
  「几百叶」对 kit mono 路线是低估。
- **sound 缺件**：centered 通道需要全箱 `∂²F`/`∂³F` 的 sound 包络；
  plain 自然区间 `∂²` 宽 **228–37,396×**、`∂³` 宽 ~10^5–10^6；
  TM-2/TM-4 在导数节点相对误差 ~600% 也失败；一阶（只用梯度）路线
  同样失败（自然 `∂F` 宽 451–4.8e4×、不定号，2D pass slack −7.3…−404）
  ⇒ **缺口是依赖/抵消，不是阶数**。要 sound 地做 centered 通道，
  需要 TM/affine 机器，或把盒缩小到自然区间够紧（≥10^5 胞/债）。
- **`FULLBOX-GUARD`**：kit FAIL（i30 Δ 需 1.044×；i7 inv(sqrt) 需 4.01×/6.24×）；
  affine 采样 PASS（Δ 下界 31.70–82.72 > 0）；sound 自然 `HΔ`：i7 两叶
  PASS，`i30` 差 6.4（`HΔ` 自然区间需再紧 **5.6%**：503→≤475，真值 419）
  ——这是最接近闭合的一件。
- **限定**：3 盒 + 1 aux，不外推 107；所有 H/Δ 包络是有限采样 sup，不是 sound 界。
### 2.9 真实叶 per-leaf 实测：值证书 27.9–56.5 s，分裂路线 10–19.5×

- **对象**：`n1_i30` 的 `c00`（depth 23 典型）与 `c01`（depth 30 最差角点）两个真实叶。
- **三种 atan 表示**（均逐点恒等式）：`half4`（HOL `π/2+16·atan(halfatn⁴ t)`，
  737 节点，`|u|≤0.05`）、`pi4`（kit 补丁 `π/4+atan((t+1)/(1−t))`，449 节点，
  `|u|≤0.5000066`）、`plain`（负控，411 节点）。
- **内核 PASS**：`half4` **54.59 s（c00）/56.45 s（c01）**；`pi4` **27.87 s（c00）**；
  `plain` 23.37 s 但 `slackX=false`。40 条 axioms 全标准三/`[propext]`，0 sorryAx。
- **决定性负结果**：
  1. **`pCheckXT`（tag-11 tight）不是值检查器**：值 7 阶 + **常量导数 caps**
     （`pUnit=[0,1]`/`pPM1=[-1,1]`）⇒ Ox 叶上 `some false`；c00 的 packed 根
     `infl=0.0695` vs exact `0.01267`（**5.5×**），slack −0.0566 vs exact +7.68e-4。
  2. **tag-10 `pAtanJet` 的值/梯度/二阶全是常量**（`PackedJetX.lean:182-186`）
     ⇒ 4 条 `slackX_*_t10 = some false`。
  3. **只有 tag-11 wide（delegated `dAtanWide`）能出值证书**；13 个 delegated
     atan 是单叶成本主体（QR 分母膨胀）。
- **107 投影**（叶数 1.30–2.27×）：`pi4` **10,045 CPU·h = 9.95×**；
  `half4` **19,676 h = 19.5×**；3× 带 per-leaf 预算 **8.40 s（@1.30×）/
  4.84 s（@2.27×）** ⇒ 分裂路线当前**不在带内**。
- **B′ 实测（§2.12，已落库）**：packed 原生 atan + 融合单遍把 c00 从
  wide 两遍 **29.57 s 压到 13.67 s（2.16×）**；相对 `pi4` 27.87 s = **2.04×**，
  107 投影 9.95×→**~4.9×**（1.30× 叶口径；2.27× 叶 ⇒ ~8.5×，仍 >3×；设计中的 root packed slack 后 ~9.7 s ≈3.4×）。
  `c01` check PASS 但 slack **−6.22e-5**（距 exact +8.55e-6 缺口 7.07e-5；常数二阶 cap）；≤7 s 目标 **NO-GO**。
- **降本路线**（若走分裂）：融合 check+slack 单遍（~1.8–1.9×）+ packed 原生
  atan 真括号（≥1.7×）+ `halfatn²`（−78 节点）+ 二阶通道降维（~2×）
  ⇒ 合计 ~5–6×，`pi4` → **~5–6 s/叶**（可回带内）。**已实测**：前两条
  合计只有 **2.16×**（融合 1.38× × 原生 atan 1.67×），且 atan 本体只占
  ~0.1 s ⇒ 二项降维/减通道才是剩余主杠杆（§2.12）。
- **ERRATA/OPEN（已结）**：`ox-ribcyxu` 的「`pCheckXT` 10.96 s/叶」是**包含性检查**
  口径，不是值证书成本；`ox-ribcyxu-value-reprice-w1` 已按真实值证书全量重定价：
  值 check **2.40–2.60× HOL = WITHIN**；终端另计（packed 199.9 / exact 1,012.9
  CPU·h = 12.8× / 65×），唯一可行终端 = rad2 式 shared shape fold（未建）。
- **限定**：2 叶、1 条债；不外推 107；`half4`/`pi4` 为 sound 恒等式表示。
### 2.10 sound AA Hessian 探针：`AA-NO-GO`（当前 DAG）

- **对象/判词**：三张当前 F DAG × **整箱 order-3 Taylor-tower AA**（不切盒）⇒
  `AA-NO-GO`。**不是数学 NO-GO**；钉的是「当前 DAG + 整箱 AA」。
- **实现与核验**：`probe/aajet.py` ~700 行（值 3 次/梯度 2 次/Hessian 1 次，
  精确有理 + `2^-80` 外向舍入，add/sub/mul/inv/sqrt/atan 全套）；
  **4 盒 × 25 点 × 49 项包含 = 4,900 检查 0 违例**；对照 kit 逐位复现 0/3 构造
  与 k4 slack/max|e|；期间修掉一个 `bound_mul` 漏 21 对交叉项的 unsound bug
  （修后根面变化 <1%）。
- **数值**：AA/真 Hessian 包络 = **57×–1.96e5×**（median 634/725/1.67e4/4.56e3），
  目标 2.14×；5 节点树第一个 mono 即 FAIL（used 1.56e3×–9.28e4×），
  pass slack −70.4/−77.1/−5633/−868。
- **guard 反而全 PASS**：i30 的 Δ ∈ `[85.57,508.68]`（下界 +85.6，真值 114.83，
  宽度 1.13× 真宽），**前车道的 5.6% 缺口被 AA 顺手解决**；14 个置换的
  `4·x1·Δ` 下界全 >0（最差 396）。
- **失效机理 = rigor 太贵，不是模型不准**：3 次多项式对真 Hessian 的偏差只有
  **0.031–0.097**（真包络 ~1.0），但 sound 余项是实际偏差的 **8.3e3–1.5e5 倍**；
  每过一层一元函数损失 1.4–3.7×，到 `dih` 已 13.8×；坏组 `4·x1·Δ` 下界
  396–495（真 1837–2954），乘 `(∂u)²≈2e8` 后 `rho_b.h≈2e3`。
  切盒 k=4 仍 16× 超，外推 **1e5–3e8 子盒/债**。
- **Lean 接口**：`TaylorCert/Affine.lean` 的 `AffineData` 是消费端（AA 只做
  生成器，`Hint`=21 项整箱 H）；**零新 Lean** 即可接；把机器搬进内核
  [EST] ~970 行（900–1400）；落库前须补 `f_int` 中心值误差通道
  （atan 级数使 `P(c)` 差 1.2e-6）。
- **DAG 改写已测（§2.11）**：`sqrt(4x1Δ)=2y1√Δ` 分离把根面 sound H 半径
  压 5.6–179×，但最好候选仍 13–1180× 真 H、5 节点树全 FAIL ⇒ 同机 `REWRITE-NO-GO`。

### 2.11 DAG 解析改写探针：`REWRITE-NO-GO`（同机，§2.10 的后续）

- **对象/判词**：4 类 DAG 解析改写（sqrt 分离/`solY` 重构/range-reduction 代数/
  Δ4 因式分解，共 12 变体）× **§2.10 同一台 order-3 Taylor-tower sound AA**
  （`aajet.py` 逐字复用）× `i7_leafL`/`i7_leafR`/`i30_root`(+`i7_root`) 整箱
  ⇒ **`REWRITE-NO-GO`**。**不是数学 NO-GO**；不外推 107。
- **逐点精确**：12 改写 × 4 盒 × 89 点 × (v,g,H) = **48/48 EXACT**，max |Δ|
  **3.8e-50**（门槛 1e-12）；基线四盒与 §2.10 **逐位一致**（rhmax 254.4/268.7/
  2208/14690，pass −70.41/−77.08/−868.35/−5632.66）。
- **最好改写 `sqrtsep`**（`t = −(Δ4/(2y1))·inv(√Δ)`）：rhmax
  **21.8/19.8/48.4/82.1**（改善 5.6–179×；i30 1.47e4→82.1）；H 包络比
  min **13.1/13.3/26.2/32.7**、max **505/362/919/1180**；5 节点树 mono used
  **137/127/337/554**（base 1.56e3–9.28e4）、pass slack **−6.22/−6.57/−20.5/−33.9**
  （base −70.4…−5633）——**仍全 FAIL**：mono 半径还需压 **65–260×**，
  pass 的 `err/2` 还需压 **146–2842×** 才到 margin `v−infl`（0.0072–0.0452）。
- **失效定位更新**：base 的爆炸载体是 `q=4·x1·Δ`（真 |v|=1.19e4 = F 的 4.4e4 倍，
  rh 2069）→ `t` rh 1835 → `dih` 1.26e4。`sqrtsep` 消掉 q 后链条 =
  `sqrtΔ` 19.8（0.81× 真 H）→ `inv√Δ` 0.55 → `Δ4/(2y1)` 3.9 → `t` 11.2 →
  **`atan` 29.3（25× 真 H）** → 根面 82。⇒ 剩余瓶颈收敛到 **atan 的三阶 sound
  包络**（不是代数相消）。
- **类 b/d 半径中性**：`solY` 重构（`Σ4 solY = 2Σ6 dih − 4π`）与 Δ4 因式分解
  在 AA 下是多项式规范形，逐 entry 与 base 相同或差 <1e-4 相对。
- **类 c 被机器原语卡死**：`half` 的 `√(1+t²)` 值域跨 0（四盒全断言）；
  `pi4` 的 atan 10 项级数在 |u|≈1 宽度 ~2.6e-2 ⇒ `rv=38`、`rhmax=7.2e4`
  （证明原语侧 range-reduction 表示不可用，不是数学否证）。
- **判词边界**：只否定「这 4 类改写 × 当前 AA × 整箱」；不否定其它包络机器、
  更深切盒（前车道 k=4 仍 16×）、或 atan2 联合余项/几何改写（未测）。
  Ox 主路线仍是 **B′ packed 原生 atan + 融合**（§2.9），AA/5 节点树降为研究备选。

### 2.12 B′ 实测：packed 原生 atan + 融合单遍 ⇒ 2.16×，≤7 s 目标 NO-GO

- **对象/判词**：`pAtanNativeJet`（packed 原生 atan，支配 `NLI6.dAtanWide`）+
  `pCheckFuse`（融合单遍 walk + 末端一次 root slack）× `n1_i30` `c00/c01`
  （pi4 449 节点）× 当前内核 ⇒ **NO-GO（≤7 s）**；`c00` 全链 **PASS**、
  `c01` check PASS / slack **−6.22e-5**（距 exact +8.55e-6 缺口 7.07e-5）。**不判数学**。
- **实测**（同条件，base 6.00 s 已扣）：`pCheckXN`（单遍 walk）c00 **9.66** /
  c01 **10.64**；`pSlackXN` c00 **9.19**；**`pCheckFuse` c00 13.67 PASS**
  （`[propext]`，`pCheckFuse_validA` 标准三）。对照：wide delegated 两遍
  **29.57**（16.11+13.46）、tag-10 常量地板 **7.40**。
- **杠杆拆解**：packed 原生 atan 使 check 遍 16.11→9.66 = **1.67×**；融合去第二遍
  再 **×1.38**；合计 **2.16×**（29.57→13.67）。相对 `pi4` 27.87 s = **2.04×**。
- **≤7 s 不达的实测原因**：walk 9.66 s = 28 通道 packed Hessian × 449 节点
  ≈ **21 ms/节点**（前缀 100→449 线性）；native atan 本体仅 ~0.1 s
  （micro **7–10 ms/节点**）；root exact `dSlackOk` ≈ **4.0 s**。
- **成本归因 ERRATA**：精确 QR atan 在本 449 节点 DAG 上占 wide 两遍的 **~40%**
  （check 8.7 + slack 3.2），**不是** `ox-ribcyxu` 93 节点口径的 96%；
  融合与 packed atan 两条杠杆各占一半。
- **c01 两个失败面**：① 旧守卫 `0≤lo` 在跨 0 节点被拒 → 放宽 `-1<lo ∧ hi<1`
  + 三分支值括号后 check 由 BLOCKED 转 PASS；② slack **−6.22e-5**（距 exact 缺口 7.07e-5）全部来自
  二阶通道常数 cap `13/20`（c01 小自变量节点 tight/cap 比最大 ~6×）。
- **已落地**（`ox-packed-atan-fusion-w1`，标准三、零 sorryAx）：`PackedAtanNative.lean`
  （760 行：Horner 多项式、三分支值括号、`covers_pAtanValueP`、`pAtanNativeJet` +
  `coversJet_pAtanNativeJet`）+ `PackedRuleXFuse.lean`（371 行：`pRuleXN`、
  `pFuseNodes`/`pCheckFuse`、`pCheckXN`/`pSlackXN` 两遍对照）。
- **剩余杠杆（设计已给，未实施）**：root slack 改 packed `pInfl`（`pInfl_dom`
  桥 ~20 行）⇒ c00 **~9.7 s**；c01 二阶 cap 换 packed `atanWideBQR` 镜像
  （~60 行 + ~10 ms/节点）⇒ c01 PASS。之后仍 >8.40 s 3× 预算，再压需
  减通道或粗化网格（动余量/信任，须单独立项）。
### 2.13 B′ residual：`GO`——c00/c01 都 PASS，c00 9.77 s（再 1.40×）

- **对象/判词**：在已落库 `PackedAtanNative`/`PackedRuleXFuse` 上实现两个设计增量
  （packed root slack + c01 二阶 cap 镜像），并补了达标必需的第三个机制
  （静态 tag-11 `wfP`）⇒ **GO**。真实叶 `n1_i30` c00/c01、pi4 449 节点；
  base 5.91 s 同条件扣除（base 6.00 口径 c00 9.68）。
- **实测**：`pCheckFuseTPS` c00 **9.77 PASS**（≤10.0 目标）、c01 **9.87 PASS**；
  两遍 `pSlackXNTS` c00 9.70 / c01 **9.78 `some true`**（原 slack −6.22e-5 转正）；
  `pCheckXNTS` 两遍 check c00 4.72 / c01 4.91。
- **三个增量与增量成本**：① packed 终端（`pSlackOk`）单独只省 **0.45 s**
  （13.98→13.53）；② tight 二阶 cap（`pCapTight`）省 ~0.05 s（13.53→13.48）；
  ③ **去掉 13 个 tag-11 的 runtime `pjWfB`**（用 tight jet 的符号有效性
  `wfP_pAtanNativeJetT` + `pWfNeedT 11 = false`）⇒ 13.48→**9.77**。c01 转正由 ② 完成
  （A/B：旧 cap + packed 终端仍 `some false`）。
- **成本归因 ERRATA（修 §2.12）**：exact root `dSlackOk` 的 3.73 s 中 **3.17 s**
  是 21 个 Hessian 通道的**惰性重展开**，QR 算术只占 ~0.45 s；所以「root exact
  slack ≈4.0 s」的正确拆法 = 通道展开 3.17 + QR 0.45 + 其它。**walk 的主项也不是
  节点数本身**：去掉 tag-11 `pjWfB` 后两遍 check 10.35→4.72，证明每次 `pjWfB`
  强制 28 通道才是主体。
- **重定价**：13.67→9.77 = **再 1.40×**；相对 `pi4` 27.87 = **2.85×**。
  **per-leaf 口径见 §2.15**：9.77 是同模块追加叶的边际；独立叶模块 real
  14.1–14.4（Mathlib import 地板 4.1 s），分块模块 ~10.2 s/叶 ⇒ 107
  投影 **3,670–6,390 CPU·h（3.6–6.3×）**，仍 OVER（3× 线需 ≤8.42 s）。
- **落库**（4 个纯新增文件 1,510 行）：`PackedFusePack`（164，packed root slack +
  `pCheckFuseP`）、`PackedAtanTightNative`（552，tight cap 镜像 +
  `pAtanNativeJetT`/`coversJet_pAtanNativeJetT`/`wfP_pAtanNativeJetT`）、
  `PackedFuseTight`（682，`pRuleXNT`/`pFuseNodesTS`/`pCheckFuseTPS` + 两遍对照）、
  `PackedAtanTightNeg`（112，4 条内核负控）。标准三/零 sorryAx；`#print axioms`
  亲跑 15 条全标准三或 `[propext]`。
- **限制**：只测 `half4` 之外的两叶；tight 通道算术成本在噪声内（<0.1 s）；
  不外推 107。

### 2.14 GLFVCVK / WKGUESB 路线图（设计登记，2026-12-05）

> **状态：路线设计已记录，两个 case 均未发车。** 实时优先级以 pq 为准；
> 叶量与 HOL 考古以 [`nli-hol-arch-gaps.md`](nli-hol-arch-gaps.md) §1.1/§1.4
> 为准。共同原则 = 不按 HOL pass 叶直接重放，先廉价析取支与精确覆盖，
> 再以剩余 γ4 核的实测总成本决定量产。

#### A. GLFVCVK：一族五盒，不做五个独立战役

五条是同一 `gamma_qx` 论证的 `Split[...]` case 生成物；`GLFVCVK4` 与
`GLFVCVK4a` 还是 `gamma_qx_hypl` 的两条假设，具有下游复用价值。

1. **G0：解码 Split 并建立五盒精确覆盖（零 Lean）**。把
   `Split[0..5]`、`[0;3]`、`[0;1;3]`、`[0]`、`[0;1]` 的 index 逐项
   解码成坐标约束，生成根盒/终端盒与机器可读映射表；用精确有理数验证
   覆盖、无遗漏，并对齐 `ineq.hl` 标签与 `break_case_log`。映射未完成前
   不发射证书。
2. **G1：建立共享 `Glvfcvk4Kit`**。复用 `Gamma4ValueDag`、
   `OxPrepCover`、`Gamma23` 的 rad2 终端、坐标比较与 `norm2hh` 的廉价
   算术桥；case 特有数据只保留盒、分支和 root 语句对齐。先证 coord/rad2
   支，再隔离真正需要 γ4 值证书的子盒。
3. **G2：小 case 定标后扩族**。顺序 = `y4crit` → `y4subcrit` /
   `y4supercrit` → `GLFVCVK4a` → 主 `GLFVCVK4`。每一步都检查声明级
   标准三、精确 cover 和实际成本；主 case 不因其体量大而跳过前序校准。
4. **G3：量产闸**。统计廉价分支剪掉的盒数、剩余 γ4 叶数及 B′ 分层
   单价；只有总 CPU 处于用户接受范围才跑全量。可附加测试小有理性数
   非负锥组合，但只作辅助终端，不预设其能替代五盒覆盖。

交付形态 = 一个共享 kit + 五个 case 数据/root 装配，而不是五套独立
数学与 checker。

#### B. WKGUESB：5 析取剪枝 + 有序锥压缩

语句为 `γ4>0 ∨ y2<y3 ∨ y2<y5 ∨ y2<y6 ∨ y1<y4`。HOL 的坐标支
只是剪枝；下游 wlog 不是关闭 bank 的必要步骤。

1. **W0：建立点级 case split**。四个坐标比较成立的区域直接通过；
   其否定合取留下 `{y2≥y3, y2≥y5, y2≥y6, y1≥y4}` 的有序锥，
   只在该锥上证明 γ4 正性。覆盖与锥外交集都必须用精确有理数据核对。
2. **W1：迁移 RIBCYXU 的 aware 传播（零 Lean census）**。由
   `y_i≥y_j` 迭代收紧各坐标上下界至不动点，得到 `B′⊇C∩B`；比较
   base/aware 的剩余叶数、边界退化比例和引擎成本。RIBCYXU 的既有
   降幅只作方法证据，不能预先当成本 case 的收益。
3. **W2：测真实值证书与可选组合终端**。在分层样本上测 B′ packed
   原生 atan + 融合全链单价；另可测试 γ4 与四个线性比较支的小有理
   非负组合，若整盒定号则直接推出至少一支成立。锥组合只作补充，
   失败不影响 ordered-cone 主路线。
4. **W3：先生成结构件，后决定 fleet**。候选模块 =
   `WkguesbCover`、`WkguesbOrdCone`、aware 盒包络引理与最终语句桥。
   只有在 cover 已证、aware 后叶数受控、分层全链单价和总 CPU 均可
   接受时才启动全量 fleet；否则只保留小样本证明，不重放全部 HOL pass 叶。

829 的 M4 是针对其 `taum/f2` 的结构化 Hessian 推导，**不是** WKGUESB
的直接通用件；此 case 的主线仍是坐标锥 + aware + γ4 packed 值证书。

### 2.15 叶量产 per-leaf 口径：共享 data 只省 1.68 s；分块模块 ~10.2 s/叶

- **对象/判词**：把 monolithic bench 拆成「每债一个共享 data/facts 模块 + 每叶一个
  独立薄模块」⇒ **SHARE-NO-GO**（按 ≤11 s 闸）；但失效机制与预设相反——**不是 data
  被重检**，而是 **Mathlib import 地板 4.07–4.17 s/进程** + 每叶 `decide` 9.63–10.17 s。
- **逐文件实测**（单 lean、同批、`/usr/bin/time -l`）：共享 data 模块编译一次 **6.22 s**；
  `import Mathlib` 空模块 **4.07/4.17**；同 import 无 data **4.23**；`import` 共享模块
  无 decide **4.20**（data import 增量 ≈0，kernel 重展开 data 脊仅 +0.14）；**独立叶
  模块 c00 14.37/14.19、c01 14.24、slack 面 13.83、生产形 full leaf 14.08**；
  mono 控制 **15.69**（对 15.68 +0.06%）；**同模块两叶 25.84 = 15.69 + 10.15**。
- **分解闭合**：15.69 = 4.23（import 地板）+ 1.68（data/facts 精化，只有 mono 付）
  + 9.78（decide）；14.37 = 4.20 + 10.17；25.84 = 15.69 + 10.15。
  ⇒ **9.77 从来不含 4.2 s import 地板**，只作为「同进程/同模块内追加一叶」的边际成立；
  **独立叶模块 real = 14.1–14.4 s**；共享 data 只把 15.69 压到 14.1（−10%），
  不是 15.7→9.8（−38%）。`opaque` 会阻断 kernel 归约（不可行）、`abbrev` 更慢。
- **实用布局**：一模块装多叶（每债一模块或每 50–100 叶一 chunk）：
  每叶 ≈ `(4.2 + n·10.15)/n` ⇒ n=10 **10.57**、n=50 **10.23**、n=100 **10.19**；
  data 用共享模块 import（增量 ≈0）。这是唯一能按 ~10 s 定价的布局。
- **107 重定价**：分块 **~10.2 s/叶** × 1.30–2.27× 叶 ⇒ **3,670–6,390 CPU·h
  = 3.6–6.3× HOL**（@3 lean 51–89 天）；独立叶模块 14.2 s ⇒ 5,100–8,890 CPU·h
  （5.1–8.8×，@3 71–123 天）。**3× 带需 ≤8.42 s/叶**，即还要再砍 ~1.8 s 或去掉
  Mathlib 地板（结构性重构，改 import/模块布局，需单独立项）。
- **限制**：>2 叶/chunk 未直接实测（线性假设；n=100 的 RSS 未测）；最大债
  45,116 HOL 叶不建议单模块；Mathlib-free 岛可去掉 4.07 s 地板（独立叶模块
  降到 ~10.1 s），但属结构性改动、未做。**不外推 107 到实测。**
  **ERRATA（§2.18）：本节 10.2 s/叶是 value-check-only，语义终端 fold 另计。**
### 2.16 Mathlib-free 岛：`ISLAND-OK`（贴线）——类型层零 Mathlib，独立叶 9.96–10.57 s

- **对象/判词**：把可执行 checker 路径复制成零 Mathlib 的 `PackedFastDefs` + 449 节点
  c00 数据 + 薄叶 `decide` ⇒ **ISLAND-OK（贴线；钉「当前 copy-based 岛 + c00 实例」）**。
  不判数学、不改任何 landed 声明。
- **Phase 0 关键结论**：`QR/QI/Jet/NNode/NLICert` 字段只有 `Int/Nat/Fin/List`，
  **类型层零 Mathlib**；`ℝ` 只在 `SJet`/`NLCtx`（soundness），`ℚ` 只在
  `atanCoefQ/atanPolyQ`（证明专用，执行路径不经过）。checker 链的**直接** Mathlib
  import 只有 11 个、全是证明层（tactic + `BigOperators.Fin` + `ArctanDeriv`）。
  ⇒ **最小 Mathlib 集 = ∅**。
- **Phase 1 import 曲线**：`import Mathlib` 空模块 **4.10 s**；只 import `NLI6.Jet6`
  仍 **4.33 s**（所有切点都在同一 Mathlib 地板之上，项目模块间增量 ≈0.1–0.2 s）；
  零-import 类型副本 **0.78 s**。**4.1 s 地板全部来自 Mathlib 证明依赖**。
- **Phase 2 原型**：`PackedFastDefs.lean` **1,116 行 / 194 个 def/structure 逐字复制 /
  零 import**，编译 **0.69 s**（olean 1.29 MB）；`FastData` 0.42 s；
  `FastLeafC00` **direct 9.96 s / 2.38 GB**（`lake env` 6 次 10.49–10.65，中位
  **10.57**，贴 10.5 线 +0.07）；同会话 landed c00 对照 **14.26 s / 7.55 GB**。
  ⇒ **−3.6~−4.3 s（−25~−30%）**，**RSS −69%**。
- **Bridge 已真证**：`bridge_fast_true_imp_landed_true`（岛 true ⇒ landed
  `pCheckFuseTPS true`）+ `bridge_fast_true` + `data_same_c00`（449 节点逐字段
  跨类型相等），`#print axioms` = **`[propext]`**，零 sorry/axiom/native_decide。
- **诚实边界**：岛叶是 **checker-only**；生产形 `ValidA` 终端（含 `ℝ`/`SJet`）仍要
  import landed 链（4.1 s）。生产化两条：**(a) 通用模拟桥**（`岛checker∘翻译 =
  landed checker`，估 **400–700 行**，未写）⇒ 岛叶直接供终端；**(b) 双模块**：
  岛叶 10 s + 薄终端 ~4.4 s（wall 并行 ~10 s、CPU 持平；终端按 chunk 批处理则
  ~4.4/n）。⇒ **107 总 CPU 不变**（~3,670–6,390 CPU·h），岛的价值是
  **细粒度独立叶 + 低 RSS（2.37 GB） + 无 Mathlib 地板**，不是总量。
- **ERRATA（闭包计数）**：派单的「161 项目模块 / 1,054 Mathlib 文件」是简化解析口径；
  车道全解析（含 `public/meta import` 传递闭包）= **156 项目模块 / 3,024 Mathlib
  文件**（`import Mathlib` 全库 8,713）。定性结论不变（地板由证明层贡献）。
- **限制**：只测 c00；岛叶是 checker-only；通用桥未写；`FastData` 复制 101 行/叶
  （生产发射器需生成器）；不外推 107。
  **ERRATA（§2.18）：岛叶 9.96–10.57 s 是 checker-only；语义 fold 另计。**
### 2.17 通用岛桥：`BRIDGE-OK`——任意 cert 的岛 true ⇒ landed ValidA

- **对象/判词**：把 c00 专用桥推广到任意 `cert/nodes/pre/wp/lit`，证明
  「岛 checker ∘ 翻译 = landed checker」并接 landed `ValidA` ⇒ **BRIDGE-OK**。
  纯新增 `Kepler/OxIsland/`（9 文件，2,241 行；`BatchTerm` 模板因依赖外部
  `OxShareData` 未落库，留快照）。
- **实现**：岛 defs（194 def、零 import，namespace 拍平 `OxI`，body 未改；
  逐字比对 189/194，5 条差异全是记法噪声）；翻译层 `tQR/tQI/tJet/tNNode/
  tNLICert/tPInt/tPQI/tPJet/tWP` + ~175 条逐 def 交换引理；递归模拟
  `c_idxGetG/c_evalStep/c_pRuleWith/c_pRuleXWith/c_pRuleXNT/c_pFuseNodesTS/
  c_pCheckFuseTPS`；终端 `island_validA` 经 landed `pCheckFuseTPS_validA`。
- **机器证据（编排者独立复编）**：9 模块 RC=0、零 error、零 sorry；
  `c_pCheckFuseTPS`/`island_true_imp_landed_true` = **`[propext, Quot.sound]`**；
  `island_validA` = **标准三**；`leaf_c00`/`leaf_c01` = **`[propext]`**。
  岛叶 direct **10.53/10.74 s、2.38/2.40 GB**（车道 10.38–11.40）；landed
  对照 15.59 s / 7.70 GB；批量终端 2 叶 **5.19 s → 2.60 s/叶**（目标 ≤4.4）。
- **生产含义**：岛叶 10.5 s + 批量终端（N 叶摊薄）⇒ **~10.6 s/叶**、RSS 2.4 GB；
  总 CPU 与分块 layout 基本相同（~3,670–6,390 CPU·h），但获得**独立叶粒度 +
  低 RSS**（3 并发 ~7.2 GB 而非 22 GB）。`BatchTerm` 模板需按债生成 data/facts
  模块后再启用。**ERRATA（§2.18）：10.6 s/叶是 value-check-only；语义终端
  `hfold` 另计，`island_validA` 仍以它为前提下。**
- **限制**：只实测 c00/c01；107 叶未量产；桥证明行数 1,011（超 900 预算 +111，
  为模板/接口行）；`OxI` 是 landed defs 的逐字副本，未来 landed 定义变更会
  使桥断裂（作为漂移检测，需同步）。

### 2.18 语义终端墙（ERRATA）：10.2–10.6 s/叶只是 value check（2026-12-05，`ox-n1_i30-close-w1` 收线）

- **对象/判词**：`n1_i30` 660 叶 split tree 的真实叶 1261（449 节点 pi4 DAG、
  30-digit y 盒），单 lean；判词 **PAUSE_COST / BLOCKED**（已收线；支持资产
  落库 `9650c42fd`；pinned：当前 DAG + landed exact semantic terminal + 1 lean；
  §7.2，不判数学 NO-GO）。
- **实测**（叶 1261，449 节点 pi4，30-digit y 盒）：**packed 全链
  `52.15 s / 8.98 GB`**（`pCheckFuseTPS` + `sStepX` fold +
  `pCheckFuseTPS_validA` + 新终端 `nli_pos_of_validA_dSlack`，标准三）；
  exact `checkNLI6 + leaf_pos_of` = **264.25 s / 12.33 GB**（`checkNLI6`
  253.60 + 终端 10.6；分解 = `evalStep` 44.0 + 精确 slack/box 199.6 +
  soundness 10.6）；`sStepX` fold **54.83 s / 8.83 GB**（本 DAG；
  **ERRATA：134 s 属另一 DAG**）；Hl23 同型 359 节点 full check =
  55–66 s / 11.2 GB。
- **机理**：`island_validA`（`Terminal.lean:52`）与 `pCheckFuseTPS_validA` 都以
  `hfold : Fold (sStepX L cert ctx) … = some (r :: rs)` 为前提；
  `nliCheckTraceWithX_sound` 的语义包络归纳必须物化语义 jet。packed/岛只替换
  syntactic rule check（§2.12–§2.17），**不替换语义 fold**。
- **ERRATA**：§2.15 的 10.2 s/叶、§2.16 的 9.96–10.57 s、§2.17 的 10.6 s/叶
  全是 **value-check-only**，不是端到端叶成本。107 的 3,670–6,390 CPU·h 需加
  语义终端，不是可达口径（按 n1_i30 叶型粗算：packed 52 s/叶 ⇒
  +18.7k–32.7k CPU·h；exact 264 s/叶 ⇒ +94k–166k CPU·h，叶数 1.29–2.26M；
  仅作量级警示，待专门重定价）。
- **n1_i30 自身投影**：660 叶 = **9.6 CPU·h** packed @1 lean（岛叶替换
  8.6 h）/ **48.4 h** exact（计划 1.8 h）；vs HOL n1_i30 0.53 h =
  **18× / 91×**（OVER 3× 带，fleet 需用户明批）。
- **表示非均匀**：642/660 叶在 pilot(pi4) 表示下 PASS，18/660 需 auto
  （min-width per node）；uniform `SHIFT_NEG` fail 19/660、全 14-shift_lo
  fail 574/660 ⇒ **单一静态 DAG 桥不存在**，需 per-pattern ≥3–16 变体或再切
  18 叶；正 perm shifted atoms 还需 `t<1` 证明。
- **qQ sliver（非阻塞）**：`i30RootBox ⊆ split root R` 成立（x2/x3/x5/x6 hi
  slack 3.94e-4）；`qQ = 6.068931`，`sqrt(qQ) = 2.46352004 > 2.46352` ⇒
  `xOxF_sq` 的 `y2 ≤ 2*hminus` 在 sliver 上失败；需 `xOxF_sqB`
  （y ≤ 2.4636；y/2 ≤ 1.2318 ≤ h0，`gchi_eq_lin` 仍成立），可证。
- **后续**（待用户）：(a) **shared-shape 语义终端**（rad2 型；先例：
  `QitnpeaTermSound.pCheckTerm_sound` + `semTrace` + `hfoldPS := rfl` 一次，
  RIBCYXU 的 `ribFold`/`FoldPS_widen` 已落库；`pCheckFuseTPS` 的 fused 类比
  §4.2-5b 估 **150–300 行**，未建——建成即可去 per-leaf exact fold，
  n1_i30 回到 ~2 h、107 投影回 ~3,670–6,390 band）；(b) 明批 **9.6 CPU·h**
  单债 fleet；(c) 暂缓 n1_i30。
- **已落库支持资产（`9650c42fd`，编排者闸）**：`OxN1I30BridgeB.lean`（122 行；
  `xOxF_sqB`/`xOxF_sqB_FnI30`，qQ sliver 修复）+ `OxN1I30CoverProto.lean`
  （1,375 行；`tree_coversB` = 660 叶 `PosTree6` cover、`i30RootBox_le_b0`）；
  两模块 RC=0、亲跑 `#print axioms` 标准三、零 sorry；**无 `Nli.lean` 改动、
  SORRIED 不变、债仍 sorry**。
- **fused 类比的静态缺口（2026-12-05 编排者核）**：`sStepOf`
  （`NLI6/T11Pilot/Common.lean:274`）**已覆盖 tags 0–6 / 10 / 11（含 atan）
  与 tag-7 三常量**，dim 6；`hstepOf` 给 `S.X = evalStep …`；`S1Sem.s1encl_atan`、
  `nliRuleWithX`/`s1TagOKX` 均已在。缺的只是 `semTrace` 的 **WithX 版**
  （`nliCheckTraceWithX` + 声明 hints 的语义链）+ `pCheckFuseTPS` 的
  margin/slack 分解 + 共享 `hfoldPS` 接线——**但 PARITY CARD 实测
  `pCheckTerm_sound` 的 `hvocab` 不接受 tag 11（§2.19），tag-11 语义链另需
  +100–300 行；对象级另需表达式桥 3–5k 生成行等**。
- **证据**：`~/c17_backup/lane_snapshots/ox-n1_i30-close-w1/`
  （DELIVERY/Evidence/ERRATA 待入）。

### 2.19 shared-shape 终端 PARITY CARD：`CARD-CONDITIONAL`（2026-12-05）

- **六维**：D1 义务数 **1.304× WITHIN**（HOL 506 pass + 505 glue = 1,011 vs
  我方 660 PASS + 659 split = 1,319）；D5 **OVER-BAND 4.0–5.8×**（最好实测
  checker 9.77 s/叶 vs 含生成 3× 预算 6.83 s、不含 8.70 s；需用户明批）；
  D6 **PARITY**（两侧 kernel 检查；我方装配级更严，无 `deserialization` 公理）；
  D2–D4 **STRUCTURAL-DIFF**（LCF 0 proof object vs DTT 必存；下界与消除路径见卡）。
- **三处勘正**：HOL 是 **506 pass + 505 glue**（非 660；660 是我方 kit 树），
  per-leaf **3.782 s**（非 ~2.9）；HOL pp=**6**（每叶自适应 1–6，非 8）；
  `pCheckTerm_sound` 的 `hvocab` **不接受 tag 11**（`s1TagOK = op≤6 ∨ op=10`，
  `QitnpeaTermSound.lean:196`），本 DAG 有 **13 个 tag-11**。
- **S-1 showstopper**：`sStepOf`/`hstepOf`/`S1Ox.s1encl_atanWide`/
  `pRuleXNT_soundS` 有 tag-11 checker 侧支持，但 `semTrace` 走非 X 的
  `nliCheckTraceWith`/`s1TagOK`，全树无 `semTraceX` ⇒ 需 +100–300 行 tag-11
  语义链。对象级总 scope ≈**4–7k 行**（150–300 只覆盖终端胶水；另有表达式桥
  3–5k 生成行、shape 数据 450–900 行、每叶发射 ~2.4 MB）。
- **shape 数**：`hfoldPS` 每 shape 一次、per-leaf 0，但对象有 **≥16–17 个
  shape**（642 pilot + 16 种 auto 签名）；per-leaf 仍有 449 节点 Shape decide
  + checker decide。
- **建议**：不按 150–300 行原范围直接开全对象车道；先发 pilot（tag-11
  `semTraceX` + 1 pilot 叶 + 1 auto 叶，实测墙钟/olean），D5 与全对象车道需
  用户明批（§7.3）。证据：`~/c17_backup/lane_snapshots/ox-shared-terminal-parity-w1/`
  （PARITY-CARD/WHY-GAP/Evidence，SHA 4/4）。

### 2.20 岛叶批量终端：`BATCH-OK`（100 叶，2026-12-05）

- **落库**：`0065499ce`，208 纯新增文件 18,283 行（Support + 100×DataX/LeafX
  + Facts10/50/100 + Term10/50/100 + 生成器）；100/100 叶 PASS，`batch_*`
  全标准三、零 sorry。
- **三栏实测**（N=100，单 lean）：(a) 岛 check 均值 **10.68 s / 2.41 GB**
  （Data 0.88 s）；(b) `hfold` 单独 **50.25 s / 8.79 GB**（交叉 n1_i30
  54.83 s）；(c) 终端 **0.054 s/叶**（Term100 5.41 s）、Facts100
  0.264 s/叶。
- **per-leaf value path** = 10.68 + 0.88 + 0.054 = **11.61 s** vs landed
  15.59（−26%），RSS 2.41 vs 7.70 GB；但**全部是 `ValidA given hfold`**，
  hfold 未计入。
- **数据**：n1_i30 best2 树 660 PASS 叶、0 mismatch；**609/660** 可套统一
  449 节点 pilot 表（depth≥12 全可），51 个 depth 7–11 宽盒需 auto；
  负控在 kernel 内 FAIL。
- **含义**：岛布局省 wall/RSS，不省 hfold；n1_i30 的语义终端仍需 §2.19 的
  shared-shape pilot。纪律偏差：215 个新 olean 写入主仓 `.lake`（新 namespace、
  无覆盖、untracked），已记档。

### 2.21 shared-shape pilot：`PILOT-OK`（2026-12-05，落库 `37feb63ce`）

- **S-1 解决**：`QitnpeaTermSoundX.lean` 257 行（`sStepOf_exists_of_evalStepX`、
  `semTraceX`、`pCheckFuseTPS_pos`）。`semTraceX` 走
  `nliCheckTraceWithX`/`nliRuleWithX` + `sStepOf`/`stdStep`（tags 0–6/10/11），
  tag-11 不需要 `hvocab`；`pCheckFuseTPS_pos` 从 `pCheckFuseTPS` +
  `nliCheckWithX` + root `dSlackOk` + `FoldPS fStepPS` 直接得 `0 < ff x`，
  **无 `hfold : Fold sStepX`**、无 `wfP`/packed margin 链。
- **两叶实测**（均 13 tag-11）：1261（pilot，449n）leaf+term **14.15+4.05 s**、
  olean 2.23 MB/10.9 KB；189（auto，429n）**13.84+4.12 s**、2.32 MB/10.9 KB；
  marginal **10.32/10.08 s/叶**（`pCheckFuseTPS` 9.14/8.63、`semTraceX`+终端
  0.08/0.15、Shape decide ≤0.5）；shape fold 一次性 13.81/11.85 s。
- **投影**：660 叶 ×10.32 = **3.56× HOL**（不含生成）/ **4.21×**（含生成）——
  D5 仍 OVER-BAND（需用户明批），但语义终端不再是瓶颈（旧 packed 52.15 s/叶 =
  18×）；剩余差距全在 `pCheckFuseTPS` 算术/节点数。
- **ERRATA**：`ox-n1_i30-close-w1/out/leaves_table.tsv` 的 `slack_auto` 列是旧
  区间启发式（叶 189 真实 auto = +0.01993/PASS）；`hfoldPS` 11.85–13.81 s（卡片
  5–10 s 偏乐观）；每叶 449 节点 Shape decide ≤0.5 s（非显著）。
- **含义**：终端从 52.15 → ~10.3 s/叶；下一闸 = 全 n1_i30 lane（`sRoot.f = FnI30`
  表达式桥 + 660 叶 + 51 auto + per-shape `hfoldPS`），D5 需用户明批；若要回 3×
  带内，还需算术后端 −30%。未证债务、未改 `Nli.lean`/SORRIED。

### 2.22 算术后端 −30%：`BACKEND-NO-GO`（2026-12-05，无 patch）

- **对象（钉死）**：`PackedFuseTight.pCheckFuseTPS` + 449/429 节点 emitted
  `pi4` DAG + 2⁻⁹⁶ packed `Int` + `decide +kernel` + 标准三；**不是数学 NO-GO**，
  不判命题真假。
- **基线复测**：叶 1261 **8.99 s**（base 4.53 / raw 13.52）、叶 189 **9.08 s**
  （base 4.07 / raw 13.15）；walk-only 4.13/3.61；`nodes.length` 检查 ≈0。
- **四类候选全实测 NO-GO**：
  - **(a) CSE / 更小 DAG**：修正 key 后真 CSE 只合并 1 个零字面量
    （`mkc ⟨0,0⟩`，449→448 / 429→428）；AC CSE 437/417；全 AC 展平-排序
    434/414 个 term 但重建 binary **600/580**（更差）。1261 all-plain
    411 节点 slack **−0.0374**（fail）；189 all-plain 411 通过但实测
    **9.90 s** > 429 节点 9.08 ⇒ **节点数不是成本代理**。1261 passing
    近最小 445 节点（−0.9%，slack +0.000221）。
  - **(b) 21 Hessian → 一阶+界**：行和三角界 R 比真值 **5.72×**
    （0.027545 vs 0.004816），1261 root slack **+0.000757 → −0.010608**
    （允许仅 1.314×）。混合精确子集最多 **3/21** 对（slack +0.000333，
    ~0.3–0.45 s），5 对即 fail；soundness 证明 >450 行（且 189 需
    wide-atan 复核）⇒ 只登记，不实现。
  - **(c) packed 算术微优化**：显式前缀 k **9.13**（基线 8.99）、
    `forceJet` 9.46、局部 `forcePQI` 9.10、共享 `pPSum`/`pInflA` 19.50、
    memoized `vb/pb` 30.48（3.4× 慢）、去 `pVB` 守卫 9.23。列表模型
    `length` 2.48 vs `k` 0.67，但真实 kernel 无收益——`pre.length` 已摊销；
    kernel 无条件/跨通道 memoization。
  - **(d) 其它后端**（定点/浮点/更窄 scale/位宽）：新信任类别，需新
    parity card 与 soundness 全套重证；不在本轮。
- **负控**：叶 1261 第 1 个 tag-11（node 80）降 tag-10，
  `pCheckFuseTPS = false`、`[propext]`（13.71 s / 7.55 GB）⇒ pass 依赖
  13 个 wide-atan 节点。
- **结论**：不改陈述/landed 定义、不加公理、`decide +kernel`、≤450 行下，
  8.99/9.08 s 是当前 checker 的**局部最优**；D5 的 3× 线（8.70/6.83 s）
  未达。全 n1_i30 lane 仍为 **3.56×/4.21×**（§2.21，D5 OVER）——只能用户
  明批，或换证书语义/信任（新 parity card）；**已明批并收线**（§2.23，`4fd7a3876`）。
- **ERRATA**：首轮 CSE「449→162（−64%）」是工具伪影（op-1/7 key 漏 `a`
  载荷），作废；base 4.07–4.53 s 漂移使同 raw 可差 ±0.4 s 边际（口径必须
  同 base）；189 的 row-bound/hybrid 探针用 tight atan，需 wide 分支
  （`R>1`）才能判 189 混合上限（1261 的结论不受影响）。

### 2.23 `n1_i30` 全量收线：`FULL-OK`（2026-12-05，落库 `4fd7a3876`）

- **对象**：`Kepler.Assembly.nliOx3q1h_n1_i30`（`Nli.lean:2458`），660 叶
  x-space cover；陈述逐字未改。用户 2026-12-05「批」明批 D5 OVER-BAND
  （3.56×/4.21× 卡片；实测 3.82× 不含生成 / 4.51× 含生成，ERRATA 差 ~7%
  = 每模块 import base ≈0.45 s/叶）。
- **证明**：660/660 叶 `pCheckFuseTPS = true`（axioms `[propext]`）、
  660/660 y-正性与 x-正性标准三、1,980 声明普查 0 `sorryAx`；
  `tree.coversB` 结构 `rfl` + `covers_i30RootBox`；最终定理
  `#print axioms` = 标准三。
- **成本**：70/70 模块 RC=0、**7,316 s 墙钟、11.08 s/叶、峰值 RSS 8,511 MB**、
  0 FAIL、全程 1 lean。负控：tag-11→10 tamper `pCheckFuseTPS=false`、
  切点错 1e-8 `coversB=false`、篡改证书 shape `¬eq`。
- **编排者闸**：patch 10,026,846 B / 86 文件 apply-check PASS；
  85 个 olean 经 `diff -r` 源等同后入主池；`Nli.lean` 重编 rc=0；
  亲跑 `#print axioms Kepler.Assembly.nliOx3q1h_n1_i30` = 标准三；
  `Assembly.lean`/`Final.lean` 重编 rc=0，根面 589 行 sha256
  `b2b6ebffac…`（585 native + 标准三 + `sorryAx`）逐字节不变。
- **记账**：SORRIED 367→366；Ox 未闭子债 107→106；DQ 口径不变。
  其余 106 条 Ox γ4 的 per-leaf 成本未变，仍需逐条明批或新 parity card。

## 3. 成本与 parity（估计，非实测 Lean 承诺）

| 对象 | HOL pass 叶 | @2.43 s/叶 | @10.96 s/叶 | 备注 |
|---|---:|---:|---:|---|
| 107 γ4 | 995,048 | 671.7 CPU·h | 3,029.4 CPU·h | HOL 原版 per pass leaf 1.402–3.606 s |
| 42 open rest/Tsk | 2,481,197 | 1,674.8 CPU·h | 7,554 CPU·h | 最大 WKGUESB 636,861 |
| RIBCYXU aware | 13,797（我方） | — | — | 值 check 2.40–2.60×（WITHIN）；终端另计（§2.18） |
| RIBCYXU base | 24,211（我方） | — | — | 值 check 4.40×（OVER）；终端另计 |
| 4 条最小 x-space | 2,345（HOL pass） | 1.583 CPU·h | 7.139 CPU·h | 1.402 s/叶档 0.913 h |
| 107 S2a | 3,253,824（378×8,608） | 2,196.3 CPU·h | — | 3.27× HOL，3× 线过不了 |

- `pCheckXT` 10.96 s/叶的 4.12× 是旧包含性口径（ERRATA，§2.18 已按真实值证书
  全量重定价：aware 值 check 2.40–2.60× WITHIN）；终端另计；aware 叶数因子 0.65
  （已低于 HOL）。
- 107/42 的上表是 **HOL 叶数 × 单价** 的规划值，不是我方 Lean 覆盖叶；
  我方 cover 可能像 FHB 那样压缩（HOL 41,304 → 我方 411），须以实际 cover 为准。
- **107 实测修正（4 条最小债，§2.7）**：我方叶数 = HOL × **1.30–2.27**
  （不是 1.0），所以 @2.43 s/叶的真实投影应乘该因子 ⇒ ≈ 880–1,080 CPU·h
  （表内 671.7 偏低）；@10.96 s/叶 ≈ 3,900–4,900 CPU·h（表内 3,029 偏低）。
  4 条实测 CPU 比：@10.96 = 4.52×、@2.43 ≈ 1.02×（DAG432 口径）。
- **但 §2.9 实测把 10.96/2.43 两个单价都作废（值证书口径）**：真实值证书走
  tag-11 wide delegated，`pi4` **27.87 s/叶**、`half4` **54.6–56.5 s/叶**；
  107 投影 **10,045 h（9.95×）/ 19,676 h（19.5×）**。表内 107 γ4 行只作
  「叶数 × 旧包含性单价」的历史规划值，**不是可达值**。3× 带 per-leaf 预算
  8.40 s（@1.30×）/ 4.84 s（@2.27×）；需 packed 原生 atan + 融合单遍等
  5–6× 降本才回带内（§2.9）。

## 4. 代码/资产地图

### Lean

- `lean/Kepler/Text/TaylorCert/`：`OxGamma4Cell0Data`、`OxCse432*`、
  `OxRibcyxuData`、`OxRibcyxuAlign`、`PackedRuleXTight`、`NliUnifiedX`、
  `ValidA`/`tmCheckA`、`MVTCollapse`；`MTree`/`MTreeN1i30`
  （`8326bf953` 落库：`pass`/`mono`/`glue`/`ref` + `checkTree_sound`
  标准三 + 10 节点/1 叶盒实例）；`PackedAtanNative`/`PackedRuleXFuse`
  （`ox-packed-atan-fusion-w1` 落库：packed 原生 atan 值证书 +
  融合单遍 `pCheckFuse`，标准三）；`PackedFusePack`/`PackedAtanTightNative`/
  `PackedFuseTight`/`PackedAtanTightNeg`（`ox-bprime-residual-w1` 落库：
  packed root slack、tight 二阶 cap、`pCheckFuseTPS`、4 条内核负控，标准三）。
- `lean/Kepler/Nli/Assembly/Nli.lean`：`nliOx3q1h` + 230 条
  `nliOx3q1h_n*_i*`（约 1695–2850 行）；`nliTskIYOUOBFsym`/`nliTskRIBCYXUsym`/
  `nliTskWKGUESBsym`；`nliTskIYOUOBFsharpv2 := Hl23Root.hl23_bank`。
- `lean/Kepler/Text/OxXSpaceBridge.lean`（`39f7de4e1` 落库）：`xOxF_sq`、
  `solYSum_eq`、`vol4f_eq`、`gchi_eq_lin`（标准三、零 sorry）。
- `lean/Kepler/Text/OxXSpaceCert.lean`（`39f7de4e1` 落库）：
  `xbox_fold_none`、`prefix_fold_some`（`[propext]`，值通道 NO-GO 证据）。
- `lean/Kepler/Text/OxPrepCover.lean` + `OxPrepCoverInstances.lean`
  （`ad596d62a` 落库）：prep 4 op 语义/切点计算/`cover_point`；`n1_i7`+`n1_i30`
  两实例 e2e、`xOxI7_sq`、3 条内核负控。

### 快照（`~/c17_backup/lane_snapshots/`）

- `ox-debt-map-w1/OX_DEBT_MAP.md`：107/42 对账、HOL 叶、路线、Wave 0–4。
- `ox-ribcyxu-9disj-scout-w1/`：9 析取装配、单位 ERRATA。
- `ox-cone-aware-w1/OX-CONE-AWARE.md`：N 收敛、aware、验证、ERRATA。
- `ox-valuedag-pilot-w1/`：451 节点、4 角点、两堵墙、`emit_*` 生成器。
- `ox-variantA-probe-w1/`：H11/H44 包络 643–966×、∂⁴F 未决。
- `ox-xspace-prep-recon-w1/`：107/107 prep 树、盒/表达式对账、G1–G6。
- `ox-xspace-bridge-pilot-w1/`：`xOxF_sq` 标准三、值通道 NO-GO。
- `tag11-halfatn-packed-w1` / `tag11-packed-soundness-w1`：`pCheckXT` 10.96 s。
- `iyouobf-hl23-assembly-w1` / `iyouobf-hl23-tightatan-w1`：IYOUOBF 闭合。
- `ox-mtaylor-mono-glue-pilot-w1/`：`MTree.lean` 339 行 + `MTreeN1i30.lean` 342 行；
  `checkTree_sound`/`n1i30TinyBox_pos` 标准三；7 条内核负控、通道宽度 170×、
  缺口清单（MTREE-CARD.md）。

### HOL

- `reference/flyspeck/azure/results/urban/out/**/stdout`（正式全量验证日志：
  逐 case `pass`/`mono`/`glue`/`pass_mono` 统计 + `Time`；Ox = 7,318 cases）。
- `reference/flyspeck/formal_ineqs/verifier/m_verifier_main.hl:630-700`
  （`verify_disj_ineq0` 强制禁 mono/derivatives/convex；`:561` 的
  `mono_depth=200` 只走非 disj 路径）。
- `reference/flyspeck/formal_ineqs/informal/informal_search.hl:101-205`
  （`check_cell`：raw → Taylor upper → split；`construct_certificate0`：
  最宽轴中心二分；`try_mono` 存在但生产不启用）。
- `reference/flyspeck/text_formalization/nonlinear/merge_ineq.hl`（`ox3q1h`、
  `combinator_lemma`、`ox3q1h_merge`）。
- `reference/flyspeck/text_formalization/packing/OXLZLEZ3.hl:6195`
  （`real_model_ox3q1h_merge`）。
- `reference/flyspeck/formal_ineqs/taylor/m_taylor.hl`（`m_taylor_interval`、
  `second_bounded`）。
- `reference/flyspeck/formal_ineqs/verifier/certificate.hl` / `m_verifier.hl`
  （pass/mono/glue/ref 树）。
- `reference/flyspeck/azure/results/ineqs/ineqs0.txt` / `ineqs_all.txt`
  （`prep-OXLZLEZ 6346351218 n i` 的 x-space 树）。

## 5. ERRATA / 负结果

- **「mono/glue 是 HOL 绕开 `dMul` 的结构原因」作废**（2026-12-04 编排者读实）：
  `m_verifier_main.hl:655-672` 的 `verify_disj_ineq0` 对 prep/`ineqm` 路径
  **强制** `allow_derivatives=false` / `mono_depth=0` / `convex_flag=false`；
  urban 全日 23,237 case 实测 **mono=0 / pass_mono=0 / pass_raw=0 /
  glue_convex=0**，Ox 记录 7,318 cases = **1,601,434 pass 叶（逐块求和
  1,602,282，差 +848，来源 UNRESOLVED；见 §2.7）**、1,603.91 CPU·h。
  HOL 的真实 Ox 路线 = **纯 `pass`/`glue` 二分树**（`informal_search.hl:181-205`），
  pass = `f_hi + Σw|df| + ½Σww|dd| < 0`（`m_taylor.hl:1123,1179-1255`）。
- **plain atan 有 ~0.045 常数墙**（`ox-hol-split-parity-w1`）：kit `atnw` 的
  17 阶截断在 `|t|→1` 的点误差 ≈0.087/dih、总墙 ≈0.045，**不随盒宽收敛**
  （depth 60 仍 −0.045）；必须用 π/4 range reduction `u=(t+1)/(1−t)`
  （同一盒 −0.047 → +0.0038）。auto-only 表示 `n1_i30` = 3.14×（超 3× 带）；
  best2 回到 1.30×。这是 mono pilot「kit 通道 −22」根因的另一半。
- **21,133 是 HOL pass 箱，不是 Lean 叶**；`21,133×10.96 s`、`21,133×172.85 s`
  是单位混乘。
- **`cov` 不是 C 覆盖率**：体积和 0.962 vs 200k 点树走查 **0.1271**
  （7.6× 高估）。
- **BUDGET 外推 4.6–5.6×10⁴ 作废**：收敛精确 N_base = **24,211**（高约 2×）；
  scout 4,073–5,002 偏低约 **5×**（不是 10×）；level-3 meets-C 43,345 是
  枚举格、非叶数（level-3 叶 20,118）。
- **「50.1% 退化」是 `vr<1`，不是 `lo=hi`**：真退化 d≥1 只 **10.84%**；
  退化 B′ pilot NO-GO（d≥1 0.934–0.960×，p=0.098）。
- **prep 树叶 ≠ HOL pass 叶**：107 合计 4,426 prep 叶 vs 995,048 pass 叶；
  正确 1:1 是 prep 叶 ↔ 语句数（230/230 0 差）。
- **IYOUOBFsharpv2 已闭**（`f4b39ce9c`，SORRIED 369→368）；`ox-debt-map-w1`
  把它列为 open/Phase B BLOCKED 是 stale；42 open 数应为 **39（36 rest + 3 tsk）**。
- **S2a 只测过 1 个 family**（`n2_i0` y4、8 叶、2.43 s/叶）；5 条轴无 AST、
  377/378 family 无叶表；不是“已经能跑”的全族路线。
- **S2a/432 的结构负结果**：`-f''/S` DAG 无 sqrt/atan，不能直接对齐
  `dihY`/`gamma4fgcy`（`ox-cover-builder-w1` 0/12 STOP）；k^4 细分对 H11/H44
  有硬地板（+0.889/−2.22，`ox-hessian-law-e1e2-w1`）；signed atan'' 只救点盒；
  atan2 窄化（tag-10 整盒 cover）42 条全灭（`Δ4` 盒内变号）；rcyd V6
  「19k 叶/127 h」是 3,600 s 截断快照（18,570 叶仅覆盖 3.666% 体积，全盒
  ≥5.06e5 叶 ≈3,370 h）。
- **x-space 没绕开 `dMul`**：`sqrt(Δ)` `err/2=51.54` vs `Σw|g|=5.29`；
  值通道 ≤16 盒全负，k≈8–10（~1e4 叶）才全覆盖。
- **值 DAG 10-slot 二阶通道 NO-GO**：H11 +89.52、H44 −96.76、∂F/∂y4 −23.43；
  放大器是 `dMul` 的 `PB·PB`；不是 atan/sqrt。
- **Variant A 的 ∂⁴F 全箱包络未决**：三种方法都差 6×；`h_mem` 是 slot 函数
  的坎，不是直接 F 的坎。
- **`pCheckXT` 10.96 s/叶是包含性检查，不是值证书**（§2.9）：tag-11 tight 的值
  7 阶 + 常量导数 caps（`pUnit=[0,1]`/`pPM1=[-1,1]`），Ox 叶上 `some false`
  （packed 根 `infl=0.0695` vs exact `0.01267`，5.5×）；tag-10 `pAtanJet` 值/
  梯度/二阶全是常量（`PackedJetX.lean:182-186`）；唯一值证书路径 = tag-11 wide
  delegated，`pi4` **27.87 s/叶**、`half4` **54.6–56.5 s/叶**。
  107 分裂路线投影 **10,045–19,676 CPU·h = 9.95–19.5× HOL**（3× 预算 8.40/4.84 s）。
  `ox-ribcyxu` aware 2.69× 是否成立需按真实值证书路径复核（OPEN）。
- **B′ 实测：2.16×，仍 NO-GO（≤7 s）**（§2.12）：packed 原生 atan + 融合单遍把
  c00 从 wide 两遍 29.57 s 压到 **13.67 s PASS**（相对 pi4 27.87 = **2.04×**）；
  107 投影重估 **~4.9×**（1.30× 叶口径；2.27× 叶 ⇒ ~8.5×，仍 OVER-BAND）。`c01` check PASS 但 slack 差
  slack **−6.22e-5**（距 exact 缺口 7.07e-5；常数二阶 cap）；`pCheckXN` c00 9.66 / c01 10.64；tag-10 地板 7.40。
  **成本归因 ERRATA**：精确 QR atan 在本 449 节点 DAG 只占 ~40%（不是 96%），
  native atan 本体 ~0.1 s；walk 9.66 s = 28 通道 × 449 节点 ≈21 ms/节点是主项，
  root exact slack ≈4.0 s。剩余设计杠杆：root packed `pInfl`（~20 行）⇒ ~9.7 s；
  c01 cap 镜像（~60 行）⇒ c01 PASS。再往下需减通道/粗化网格（须单独立项）。
- **B′ residual `GO`（§2.13）**：c00/c01 都 PASS（9.77/9.87 s，1.40× 于 13.67）；
  c01 slack 由 −6.22e-5 转正。**成本归因 ERRATA**：exact root slack 3.73 s 中
  3.17 s 是 21 个 Hessian 通道惰性重展开（QR 只 ~0.45 s）；真正杠杆是去掉
  13 个 tag-11 `pjWfB`（28 通道），13.48→9.77。107 投影 ~3.5×（1.30× 叶）/
  ~6.1×（2.27× 叶），仍 OVER（3× 线 ≤8.42 s）。
- **共享 data 不是 15.7→9.8 的杠杆**（§2.15）：import 共享 data olean 增量 ≈0，
  但 `import Mathlib` 地板 **4.07–4.17 s/进程** 无法省；独立叶模块 real
  **14.1–14.4 s**，共享只省 data/facts 精化 1.68 s（15.69→14.1，−10%）。
  9.77 只在同模块追加叶时成立（两叶 25.84 = 15.69 + 10.15）；实用布局 = 每债
  一个模块或 50–100 叶/chunk（~10.2 s/叶），107 投影 3,670–6,390 CPU·h。
  去掉 Mathlib 地板需 Mathlib-free 岛（结构性重构，未做）。
- **Mathlib-free 岛 `ISLAND-OK`（贴线）**（§2.16）：类型层零 Mathlib；零 import
  `PackedFastDefs`（1,116 行/194 defs）0.69 s + 岛叶 **9.96 direct / 10.57
  lake-env median**（landed 对照 14.26），RSS 2.38 GB（−69%）。Bridge
  `bridge_fast_true_imp_landed_true`/`data_same_c00` 已真证（`[propext]`）。
  **但岛叶是 checker-only**：`ValidA` 终端仍需 landed 链 4.1 s ⇒ 总 CPU 不变
  （~3,670–6,390 CPU·h），价值在独立叶粒度 + 低 RSS。通用模拟桥 400–700 行未写。
- **通用岛桥 `BRIDGE-OK`**（§2.17）：任意 cert/nodes 的「岛 true ⇒ landed
  true」+ `island_validA` 真证；岛叶 10.53/10.74 s、RSS 2.38 GB，批量终端
  2.60 s/叶。落库 9 文件（2,241 行，标准三/零 sorry）；`BatchTerm` 模板
  需 data/facts 模块后再启用。总 CPU 不变，价值在独立叶粒度 + 低 RSS。
- **AA 路线在当前 DAG 上 NO-GO**（§2.10）：整箱 order-3 Taylor-tower AA 的
  H 包络 57×–1.96e5×（目标 2.14×），5 节点树第一个 mono 即 FAIL；
  **失效是 rigor 太贵**（sound 余项是实际偏差的 8.3e3–1.5e5 倍），不是模型不准；
  guard 反而全 PASS（i30 Δ `[85.57,508.68]`）。
- **DAG 改写也 NO-GO**（§2.11）：`sqrt(4x1Δ)=2y1√Δ` 分离把根面 sound H 半径
  压 5.6–179×（i30 1.47e4→82.1），逐点精确 48/48（max 3.8e-50）；但最好候选
  H 包络仍 13–1180× 真值、5 节点树 mono used 137–554、pass slack −6.2…−33.9
  ⇒ 全 FAIL（mono 还差 65–260×、pass 还差 146–2842×）。剩余瓶颈 = **atan 的
  三阶 sound 包络**（单点 25× 真 H）；`solY` 重构/Δ4 因式分解半径中性；
  half/π4 代数形式被机器原语卡死（`√(1+t²)` 跨 0、atan 级数在 |u|≈1 太窄）。
- **当前 kit 在 prep 叶上 mono 不可用**（§2.8）：`n1_i7`/`n1_i30` 三盒
  **0/3 构造**（sqrt(Δ)/inv(sqrt(4x1Δ)) guard）；能构造的 k=4 子盒 Hessian
  膨胀 **30–791×**，k=4→8 只降 2.2–3.6× ⇒ ≥10^5 胞/债。
- **一阶（梯度-only）路线也失败**：自然 `∂F` 区间宽 451–4.8e4×、全不定号，
  2D 一阶 pass slack −7.3…−404 ⇒ 缺口是依赖/抵消，不是阶数；
  换阶数不解决，只有换包络机器（TM/affine）或缩盒。
- **sound centered 通道缺件**：centered 数值 1.06–2.41× 真 H（可过），
  但 `∂²/∂³` 的 sound 自然区间 228–37,396×/10^5–10^6，TM-2/4 ~600% 误差
  也失败 ⇒ 5 节点树目前只是数值目标，不是 Lean 可落。

## 6. 下一步 / 开放问题

1. **分裂/值证书路线**（§2.7/§2.9/§2.12/§2.15）：叶数 1.30–2.27×（带内），
   值证书 decide 已从 27.9 s 降到 **~10.2 s/叶**（B′ + residual；同模块边际
   9.77–9.87），107 投影 **3,670–6,390 CPU·h = 3.6–6.3×**，仍 OVER
   （3× 线需 ≤8.42 s/叶）。布局必须用**每债一模块或 50–100 叶/chunk**
   （独立叶模块 14.1–14.4 s）；再压需减通道/粗化网格或 Mathlib-free 岛
   （结构性，单独立项）。
   DAG 改写已测 NO-GO（§2.11），AA/5 节点树降为研究备选。
2. **mono/AA：当前 DAG 下 NO-GO**（§2.10）：整箱 AA 的 sound H 包络
   57×–1.96e5×（目标 2.14×），5 节点树 mono 全 FAIL；失效是 rigor 成本
   （余项 = 实际偏差的 8.3e3–1.5e5 倍），不是模型精度；guard 反而全 PASS。
   **DAG 改写后续也 NO-GO**（§2.11）：最好 `sqrtsep` 压 5.6–179×，仍
   13–1180× 真 H；瓶颈收敛到 atan 三阶 sound 包络（29.3 = 25× 真 H）。
3. **B′ + residual 已实测并落库**（§2.12/§2.13）：c00 **9.77 s PASS**、
   c01 **9.87 s PASS**（slack 转正），相对 wide 两遍 29.57 = **3.03×**、
   相对 pi4 27.87 = **2.85×**。关键增量 = 静态 tag-11 `wfP`（去 `pjWfB`）；
   packed 终端单独只省 0.45 s。**共享 pilot（§2.15）**：独立叶模块
   14.1–14.4 s，分块 ~10.2 s/叶 ⇒ 107 3,670–6,390 CPU·h。**Mathlib-free 岛
   （§2.16）ISLAND-OK 贴线**：岛叶 9.96–10.57 s、RSS 2.38 GB。**通用岛桥
   （§2.17）BRIDGE-OK 已落库**：任意 cert 的岛 true ⇒ landed ValidA（标准三），
   岛叶 10.53/10.74 s、批量终端 2.60 s/叶；生产布局 = 岛叶 + 批量终端
   （~10.6 s/叶），总 CPU 不变、粒度/RSS 更优；`BatchTerm` 需 data/facts 后再启用。
4. **DAG 改写已收线**（`REWRITE-NO-GO`，§2.11）：不可再作为 AA 的救兵；
   若未来重开，只能换对象（atan2 联合余项/几何改写）或换机器（degree-4+
   Taylor，估算 2–4×），须先附 parity card。
5. **WKGUESB 4 关系锥 aware 审计**（零 Lean，未批）：5 析取、锥体积 1/8；
   目标把名义 430 h 重估到 120–200 h 量级。
6. **M-01 树/覆盖层已打通**（`ox-prep-cover-pilot-w1` GO，`ad596d62a`）：
   prep 4 op → `PrepCover` + `cover_point`；`n1_i7`/`n1_i30` e2e 标准三。
   下一步 = ① 端点有理化通用库（[EST] 150–250 行）；② 107 条发射数据
   （≈12k 行）；③ **4,426 条 x-space 叶证书**（G7 值通道；split parity 已给
   叶数 1.3–2.3×，per-leaf 单价见 §2.9）；④ 4 个 simplex 型表达式层
   （[EST] 480–600 行）。
7. **M-02 剩余 = 107 条陈述级装配**：桥身份引理已落库（`39f7de4e1`，
   `xOxF_sq`/`solYSum_eq`/`vol4f_eq`/`gchi_eq_lin` 标准三）；缺的是每条
   record 分支 + 盒对应的装配。
8. **atan = halfatn4（HOL 对齐）**：HOL `atn x = 16·atn(halfatn⁴ x)`
   （`trig/atn.hl:9-11,57`）；我们已有 `AtanHalf.atan_halfatn4_eq` +
   `Hl23Fun` 359 节点 DAG + `PackedRuleXTight`。π/4 shift 只是 Python kit /
   桥的等价表示，不是 Lean 主路线。
9. **42 rest/Tsk 的 cover**：`nliTskIYOUOBFsym`（24,468 HOL 叶）、
   `nliTskWKGUESBsym`（636,861）仍未起 cover；RIBCYXU 的 cover/MTree/接线未做。
10. **`n1_i30` Δ min 10.0 vs recon 114.8** 差异：标 OPEN；AA 已把 sound
    Δ 包络做到 `[85.57,508.68]`（下界 +85.6，真值 114.83），但点值 10.0
    的差异仍待对账。
11. **TM-1-slim + PBHR 重债混合 DP 与后续解锁杠杆（2026-12-08 记录；用户令：思路入档，现在不做）**：
    - `ox-pbhr-pilot-w1`（`F0PBHR-CONDITIONAL`）已标准三打通 16 叶 PBHR 机制（实测因子 `0.2483–0.2724× ≤ 0.30`，解除外部 `R` 信任边界），但全树扫出 `max_w ≈ 0.032` 相变。
    - `ox-pbhr-heavy-dp-w1`（`HEAVYDP-NO-GO`，8 债 154,994 叶实测）确认重债 82–90% 停在 `0.016–0.032` 薄壳层，6D 父盒饱和在 `avg K ≈ 3.7–5.3`；单独 `PBHR (W064)` 虽把全族 D5 压低 32–44% 至 **`2,608–2,699 h = 2.58–2.67× HOL`**（`M2`）/ **`2,957–3,061 h = 2.93–3.03× HOL`**（`M3`），仍略破 `≤ 2.5× HOL` 暂停红线，故 Wave F1–F4 暂不盲发。
    - **后续解锁思路（存档备选，当前不做）**：
      1. **PBHR (W064) + `litelab` / 二进制 `PInt`**（~0.45× 正交提速）：可将 Ox 106 全族压至 **`1.16–1.36× HOL`（1,170–1,375 CPU·h）**；
      2. **紧化父盒 `pi4` `1/(1-t)` / `pVB` 二阶通道**：使 `K=16` 在 `sum_w=0.16` 生效，预计 **`1.24–1.65× HOL`**。
12. **Ox 106 整族脱红：M4b 惰性 $V_4$-Orbit 商树（2026-12-09，`OXV4-GO`，已取代上条的 PBHR 主路线地位）**：
    - 车道 `ox-v4-sym-pilot-w1`（零 Lean，快照 `~/c17_backup/lane_snapshots/ox-v4-sym-pilot-w1/`，SHA 19/19）。
    - **前提**：`ox107.tsv` 全部 **107/107** Ox 债的 `(y2,y3,y5,y6)` 盒恒等为 `[2, 2·hminus]^4` 且满足精确 Klein $V_4$ 不变性（零 Lean 静态核验）。
    - **关键避坑**（实测对比四方案）：闭盒 `hi[k] < lo[1]`（M1）与半开右支 `≤`（M2）都因 $O(1/M)$ 边界壁损失不达标（`n1_i30` 仅 1.51×/1.95×，全族 D5 仍 1.56–2.52× HOL）；在非对称 HOL 树上直接去重（M3）被对抗核验抓出 **8,483–13,032 / 100,000 漏点，严禁使用**。
    - **唯一成立 = M4b 惰性 $V_4$-Orbit 商树**：$H=V_4$ 时两阶段先裂 `(1,2)` 得 3 规范盒并早停复用子盒、未过者再裂 `(4,5)` 归 7 条精确 $V_4$ 轨道；$H=\mathbb{Z}_2$ 时裂配对轴得 3 规范盒。全部 9 组**精确有理体积和 `Σ mult·vol = vol(root)` 100% 相等、0 失败叶、0 漏点**。
    - **实测降叶**：`n1_i30` `660 → 218`（3.028×）、`n1_i10` `64,288 → 16,810`（3.824×）、`n3_i27` 3.903×、`n2_i26` 3.841×、`n1_i13` 3.828×、`n3_i5` 3.700×、`n2_i37` 3.742×、`n3_i30` 3.266×。
    - **叠加 L1a/L1b**（零外推全量实测）：11/11 条 0-`atan` `y4` 单调债（204,353 HOL 叶 / 1,105.4 h）实测 **9/11** 去掉 `y4 ≥ 2h0` 上恒非负的 `-bump'` 后为纯有理（0 `atan`/`sqrt`，289–296 节点）且全局余量 `+1.99..+2.16` —— V4 之上再压 **4.42×**；9/27 代表共享 `y2` 导数债借 V4 一次压 4 维至 2D 面（仅 2–17 叶）。
    - **终局 D5（vs HOL azure 1,009.05 CPU·h / 994,542 叶）**：
      - **Direct 档（仅 M4b）**：403,664 叶（0.406× HOL），**1,095–1,309 h = 1.09–1.30× HOL（WITHIN-BAND）**；
      - **Full 档（M4b + S1 零外推）**：**333,881 叶（0.336× HOL），906–1,056 h = 0.90–1.05× HOL（PARITY，Wave F4 降至 0.79×）**；
      - **正交叠加档（M4b + 已证 PBHR W064 ×0.647）**：**709–847 h = 0.70–0.84× HOL（PARITY）**。
    - **最简通用桥 `OxV4Bridge`**（~155 行 ≤200，标准三）：复用已落库 `StmtBridge573.v4_lift`/`perm1..3` + `OxXSpaceBridge.{vol4f_eq, dihY_sym23, dihY_sym26}` + `Cover6.PosTree6`（零改动）+ `Gamma4Deriv3..8`，单模块给出全 106 债统一 $V_4$ 不变性 + `boxPermSubB`/`ox_perm{1,2,3}_subbox` 子盒复用叶。
    - **状态**：Ox 106 战役已从「RED 4.95×、fleet 维持 NO」翻转为「`PARITY`，待发 fleet」。PBHR（上条）降级为正交加速备选。


## 7. 证据索引

- 实时账本：[`priority-queue.md`](priority-queue.md) 文件头、Ox 行与 §8。
- 族级导航：[`nli-campaign.md`](nli-campaign.md)。
- 829 专题：[`nli-829-hessian.md`](nli-829-hessian.md)。
- 机读台账：[`nli-debt-atlas.tsv`](nli-debt-atlas.tsv)、
  [`nli-obligation-nodes.tsv`](nli-obligation-nodes.tsv)。
- 快照：见 §4；所有数字以后附快照的 `SHA256SUMS` 与 `DELIVERY` 为准。
