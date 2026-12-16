# DELIVERY.md — tsk-s1-close-w1（Design P 前置②：S1 点对偶 soundness 闭包）

日期：2026-11-30。派单：Design P 前置②（用户 2026-11-30 批「同时发」），
工单分解 = m2b WORKORDER `~/c17_backup/lane_snapshots/tsk-opt-m2b-w1/WORKORDER.md`
的 T0 / T1a / T1b。工具链 lean 4.36.0 + Mathlib `fc4f59e577fe`（island 协议，
单文件直编，未跑 `lake build`）。**不落库、不推送**（按派单）。

## 1. 产物

| 文件 | 说明 |
|---|---|
| `patch.diff` | 纯新增 `lean/Kepler/Interval/PointTMFGSound.lean`（1605 行；双侧头 `a/lean/... b/lean/...`；对主仓 HEAD `3181aeb4` `git apply --check` PASS）。**依赖**：`lean/Kepler/Interval/PointTMFG.lean` 须在位（= tsk-opt-b-realize-w1 交付；本车道持副本经 `cmp` 字节一致核实，主仓尚无此文件，两件须按 b-realize → 本件的顺序进树） |
| `GATE.md` | 逐条 `#print axioms`（26 条，0 `sorryAx`）+ gate 陈述 + 编排者复验命令 |
| `logs/` | `errs.txt`（终版编译 RC=0, 0 error）、`axioms.txt`（gate 探针全文）、`probe1/2/3.txt`（中途探针）、`gate_probe_rc.txt` |
| `SHA256SUMS` | 上述各件 |

源文件（车道内绝对路径，供编排者复核）：
`/tmp/tsk-s1-close-w1/lean/Kepler/Interval/PointTMFGSound.lean`。

**行数**：1605 行（工单预估 680–960；超出部分主要是 `gd_spec` 的
HasDerivAt 链式法则层（PtDom + 11 个构造子臂）与逐条诚实条件/ERRATA
文档注释；单件行数未触 §7 的 450 行止损线——本件为一个模块的 26 条声明，
按件划分的每条声明平均 ≈ 60 行）。

## 2. 声明清单（26 条，全部新声明，零改动既有陈述/定义）

**T0 网格圆整（16 条，`FG` 命名空间）**

1. `FG.mem_bounds` — `mem S a x` 拆成网格端点不等式
2. `FG.two_pow_two_S` — `2^(2*S)` 的实值恒等式（cast 桥）
3. `FG.nat_pow_S` — `((2^S : ℕ) : ℤ : ℝ) = (2:ℝ)^(S:ℤ)`
4. `FG.mem_recip` — 倒数证书 soundness：`recip S a q rc = some V → a.mem S x → V.mem S x⁻¹`（无符号前提）
5. `FG.mem_recip_nonzero` — 证书成功 ⇒ x ≠ 0
6. `FG.mem_sqrtC` — sqrt 证书 soundness：`V.mem S √x ∧ D.mem S (1/(2√x))`（仅 `0 < S`，见诚实条件）
7. `FG.fgCeilD_e` / 8. `FG.le_fgCeilD` / 9. `FG.fgCeilD_u_le` — 网格 ceiling 三件套
10. `FG.fgFloorD_e` / 11. `FG.fgFloorD_le` / 12. `FG.fgFloorD_ge` — 网格 floor 三件套
13. `FG.mem_ofInterval` — DInterval 的网格外向圆整 soundness
14. `FG.hwFG_spec` — 半宽界：`r.toReal ≤ hwFG · u S`（带网格粗粒度前提，见 ERRATA）
15. `FG.linTerm_spec` — 一阶项（ulp 单位）支配实一阶形 × 1 网格单位（无条件）
16. `FG.curvTerm_spec` — 曲率项（ulp 单位）支配实二阶形（无条件）

**T1a 守卫层 + 网格超越函数（2 条）**

17. `evalGuard_sound` — 守卫子树逐点 soundness：`evalGuard box e cs = some (I, cs') → ∀ ρ ∈ box, I.mem (e.evalReal ρ)`（对应 CertTM `evalIParams_mem` 的模式）
18. `transFG_sound` — `transFG S k a N out = some V → a.mem S x → V.mem S (transReal k x)`（atan1K 快路径在网格级重检）

**T1b 链式法则 + 对偶归纳（6 条）**

19. `PtDom`（def）— 可微域谓词（m2b T1b「守卫可判」回落的显式化）
20. `gd_spec` — `gd` 的 HasDerivAt 链式法则：`PtDom e ρ → HasDerivAt (fun t => e.evalReal (update ρ j t)) (gd e ρ j) (ρ j)`（11 个构造子臂全证）
21. `mem_oneFG` / 22. `mem_zeroFG` — 网格点球 ⟨2^S,0⟩ ⊒ 1、⟨0,0⟩ ⊒ 0
23. `recipCert_mem` — `recipCert`（arctan/ln 因子消费器）soundness
24. `evalPtDual_sound` — **S1 核心**：对偶 pass 成功 ⇒ `PtDual.Sound S e box M`（值与 `gd` 梯度在 box 中点的网格闭包；对 11 个构造子归纳；前提 `0 < S`、box 中点在盒内、`PtDom e (ptOf box)`）

**终局 gate（2 条）**

25. `mem_ptOf` — 良构盒的中点成员（`wf → lo ≤ mid ≤ hi`）
26. `checkPosTMFG_sound` — **终局 gate**：`checkPosPt_sound`（b-realize 交付）的三圆整假设 `hDual`/`hHW`/`hLin` 全部消掉；陈述见 GATE.md；公理面 = 标准三

## 3. 诚实侧条件（全部写入源文件头，gate 陈述逐一可见）

- **`0 < P.scale`**：`sqrtC` 证书把 `1/(2√x)·2^S` 对 `ℕ` 的 `2^(2*S−1)` 记账，
  S=0 时截断指数使证书语义错（反例 `x=1, slo=shi=qD=1, rD=0` 过 Int 检查但
  `1/2 ∉ [1,1]`）。生成叶 `S = -min_e + 128 ≥ 128`，生产面 vacuous。
- **`PtDom e (ptOf box)`**：`.abs` 网格分支 `c + r ≤ 0` 容许 `x = 0`，此刻实侧
  `if 0 ≤ x` 选另一支（`gd (abs) 0 = gd e 0` vs 返回 `-gd e` 的闭包），闭包
  声明需要 `x ≠ 0`；`.ite` 两分支取号与实侧严格号一致（`isNeg` 给严格 <0，
  `isNN` 给 ≥0 与实侧 else 一致），无边界缝。这就是 m2b WORKORDER T1b
  的「守卫可判」回落：可判定叶的守卫区间严格定号 ⇒ `PtDom`；逐叶核内
  discharge 留给产线（守卫分支决策是 `Bool` 比较，可核内判定）。
- **盒良构 `∀ i, (box i).wf = true`**：`mem_ptOf` 需要 `lo ≤ hi` 才能把精确
  二分中点放进盒（坏盒时 gate 结论本就 vacuous；生成叶按构造良构）。
- **网格粗粒度（ERRATA，对 m2b/b-realize 设计的勘误）**：`hwFG` 用裸
  `chopCeilTo (-(S:ℤ))`；当半宽指数 `e ≥ -S` 时 chop 分支不触发，`hwFG·u S`
  会**低估**真实半宽，界为假。生成叶 `S = -min_e(box)+128` 使半宽指数
  `min(lo.e,hi.e) − 1 > −S`，chop 分支必触发；`FG.hwFG_spec` 携带的就是这个
  前提（`hgrid`）。**产线消解路径**：生成器侧保证 `e < -S`（已保证）或在
  checker 侧改用 `fgCeilD`（本文件已证其逐条 soundness，可作后续 DEF-FIX/
  SF 通道的替换件）；本车道不改既有陈述，只在 gate 上带前提。

## 4. HOL 对照（reference/flyspeck/formal_ineqs；file:line）

| 本车道对象 | HOL 原版对应 | 出处 |
|---|---|---|
| `PtDual.Sound`（值 + 逐坐标梯度闭包） | `m_lin_approx`（`interval_arith (f x) f_bounds` ∧ `interval_arith (partial i f x) int` 逐 i） | `taylor/theory/multivariate_taylor.vhl:33` |
| `PtDom`（可微域前提） | `m_lin_approx` 合取支 `(lift o f) differentiable at x` | `taylor/theory/multivariate_taylor.vhl:33` |
| `gd` / `gd_spec` | `partial i f x = derivative (f o (x + t·basis i)) 0`（逐坐标导数）+ 逐臂求导规则 | `taylor/theory/multivariate_taylor.vhl:29`；`partial_neg` :536、`partial_add` :549、`partial_mul` :561、`diff2_sqrt_compose` :1556 |
| `evalPtDual_sound`（中心值/梯度的区间闭包生产线） | `eval_lin_approx`（证书驱动的 lin 近似求值）+ `gen_lin_approx_poly_thm` / `gen_partial_poly`（符号偏导） | `taylor/m_taylor.hl:558` / :541 / :444 |
| `CurvTab.Valid`（S2，named Prop） | `second_bounded`（∂²∫ 闭包） | `taylor/theory/multivariate_taylor.vhl:2407` |
| `checkPosTMFG_sound`（m_lin + second + cell domain 合成出下界） | `m_taylor_interval`（`m_cell_domain ∧ diff2c_domain ∧ m_lin_approx ∧ second_bounded`）及其求值驱动 `eval_m_taylor` | `taylor/theory/multivariate_taylor.vhl:2411`；`taylor/m_taylor.hl:741`（`m_taylor_interval` 展开 :748） |
| 一元 Taylor 底座（`checkPosPt_sound` 的实侧链，b-realize 已交付） | `taylor_interval` 定义 + `REAL_TAYLOR` 应用 | `taylor/theory/taylor_interval.vhl:962`、:1111 |

口径差异（按 §8 记录，不改判词）：
1. **信任类别同层**：HOL 的闭包声明是 `interval_arith` 谓词（定义展开即实数
   不等式），我们的 `FG.mem` 同为定义级实数不等式——两侧都是「定义 + 定理」
   信任类别，无 LCF/DTT 结构性差异需申报。
2. **网格 vs 实区间**：Design P 把 HOL 的 `interval_arith`（任意 dyadic 端点）
   特化为固定指数网格 `Int×Int`（FG），圆整误差显式进入 `linTerm/curvTerm`
   的 ulp 记账；HOL 原版无网格层（其精度由区间端点 dyadic 精度隐式承载）。
   这是设计差异不是信任差异，`linTerm_spec`/`curvTerm_spec` 即两侧的桥。
3. **守卫决策**：HOL 无独立守卫 pass（分支不可判时整体失败）；我们的
   `evalGuard` 是 Dyadic 层可判前件，`PtDom` 是其与实侧分支一致的显式桥
   （对应差异 2 的同一模式）。

## 5. 验收与复验

- 编译 RC=0、0 error（`logs/errs.txt`）；`rg sorry|admit|native_decide|^axiom`
  仅命中文档注释字面，无禁造构造。
- `#print axioms` 26/26 见 GATE.md；`checkPosTMFG_sound` = 标准三。
- `git apply --check` 对主仓 HEAD `3181aeb4` PASS（纯新增 1605 行）。
- 主仓 tracked 文件零改动（`git status` 干净）；车道池复制式、0 symlink；
  GUARD_LEAN_MAX=1，全程单 lean 进程。

## 6. 未尽事项（不影响本次验收）

- `PtDom` 的产线逐叶 discharge（守卫严格定号 ⇒ PtDom 的 `Bool` 判定器）与
  `hwFG` 粗粒度的 checker 侧修复（`fgCeilD` 替换）属后续 lane；
  本车道按陈述冻结纪律未动任何既有定义/陈述。
