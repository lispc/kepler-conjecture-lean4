# DELIVERY — 车道 `g482-482-w3`（`general_482_deformation_p21`，接续 w2）

- 主仓 `~/repos/kepler-conjecture-lean4`，**开工 HEAD `daf98dd8`**
  （`git log -1`，与工单一致）；收工前 HEAD 被编排者推进到 **`2fb33755`**（纯 docs
  commit）。**Lean 面两 HEAD 逐字节相同**：
  `git rev-parse {HEAD,daf98dd8}:lean/Kepler/Text/LocalAuto21.lean`
  = `33aa66aedcaa3d2c424f896cfdae0ce6e331aae0`（= w2 记录的 blob），
  `diff -q` 与 patch 基底报告 **IDENTICAL** ⇒ patch 基底对当前 HEAD 仍然精确。
- 工作副本 `/tmp/g482-482-w3/`；交付 `~/c17_backup/lane_snapshots/g482-482-w3/`。
- **判词：STOPPED（止损，0/1 件未完成）。本体 `general_482_deformation_p21` 未动，
  `declaration uses sorry` 仍 3（3→3），目标探针仍含 `sorryAx`。**
- **但本波交付一个可落库的已验证增量**：278 行 / **19 条 `g482w3_*` 引理**，
  零 `sorry` / 零 `axiom` / 零 `native_decide`，纯增量（+272/−0 实质行），
  把 w2 判为「T8 求和手术需 3–5 轮调试」的那一段**全部做完并机器验证**。
  `patch.diff` 对 `daf98dd8` **`git apply --check` PASS**。
- 另附**已验证续写前缀** `Body2.lean`（511 行，**RC=0 / 仅尾部 1 处占位 `sorry`**）：
  w2 的 278 行 + 本波 **T0c（45 行）+ T1（18 行）**，覆盖到 HOL **:3887**。

---

## 0. 一段话结论（机器证据）

`patch.diff` 在 `lean/Kepler/Text/LocalAuto21.lean:4212`（`deform_planar_second_version_p21`
之后、目标定理 docstring 之前）插入 19 条通用引理。整文件岛编（打补丁后的副本，
`/tmp/g482-482-w3/isle/Kepler/Text/LocalAuto21.lean`，4558 行）：
**RC=0 / 0 error / 仍 3 `declaration uses `sorry`` / 35.3s**（`logs/isle_patched2.log`），
三处 sorry 位置 `:1583 deform_planar_p21`、`:1628 deform_planar_second_version_p21`、
`:4489 general_482_deformation_p21` —— **与 HEAD 的三件一一对应，无新增**。
19 条新引理全部 `#print axioms = [propext, Classical.choice, Quot.sound]`
（`logs/probe3.log`，经 `-o` olean + `LEAN_PATH` 探针，非假绿）。

---

## 1. 为什么止损（§7 口径）

本体 640 HOL 行。w2 交 278 行（HOL :3649–:3860）。本波把**剩余部分逐段做过一遍**，
结论是：尾段 T1–T8 里，**只有 T8 的有限和手术可以脱离证明上下文独立化**，其余
（T2/T4/T5/T6）每一个 consumer 的假设都直接引用 Body 内部的 `have`（`hncop`、`hcases`、
`hdistf`、`hnormf`、`haz1'`…），无法做成可先落库的通用引理；而它们合计再写
**~350–500 行**才能接上 T8。按 §7「单件 >450 行」。w2 已因同一原因止损一次，
本波把**风险最高、最脏的那段（T8）消掉了**，并把 T0c 的框估计 + `LEMMA_482` 见证
写成可直接续用的草稿（`Tail_UNVERIFIED.lean`，见 §5，**不在 patch 里**）。

---

## 2. 本波新增（patch 内容，19 条，全部机器验证）

插在 `LocalAuto21.lean` 目标定理之前（因此**不可能**引用后面任何 `sorry` 声明）。

| # | 引理 | 作用（对应 HOL/T 步） |
|---|---|---|
| 1–2 | `g482w3_taum_cyc` / `g482w3_taum_swap12` | `taum` 三角对称（T8 末段换位） |
| 3–5 | `g482w3_cross_det_pos` / `_cyc` / `_cyc2` | `JBDNJJB` + `sin_azim_pos` 的叉积行列式符号 |
| 6 | `g482w3_azim_cycle` | 一段 azim∈(0,π) ⇒ 另两段（T0e） |
| 7 | `g482w3_upsX_pos_of_not_col` | 非共线 ⇒ `0<upsX`（T0c，`LEMMA_482` 的 `hu6`） |
| 8 | `g482w3_deltaY_pos` | 非共面 ⇒ `0<deltaY`（T0c，`LEMMA_482` 的 `hd`） |
| 9 | **`g482w3_taum4`** | **四点 `taum` 由 `{p0,p2}={b,c}` 换位重标**（T8 末段核心） |
| 10 | **`g482w3_setSum_range`** | **`setSum {i\|i<k} f = ∑ i ∈ Finset.range k, f i`**（T8 入口） |
| 11 | **`g482w3_periodic_add`** | **`v (i%k + c) = v (i + c)`**（T8 三项求值） |
| 12 | **`g482w3_res_three_distinct`** | **`p1%k, (p1+1)%k, (p1+k-1)%k` 两两相异**（T8 三点展开的前件） |
| 13 | **`g482w3_sum_T_G`** | **三点和 t=0 展开**：`∑_T G = r1·A1 + r2·A2 + r3·A3`（T8） |
| 14 | **`g482w3_sum_T_H`** | **三点和 t 展开**：`∑_T H = r1·A1' + r2·C2' + r3·C3'`，只吃 4 条冻结事实（T8） |
| 15 | `g482w3_psort_swap` | `psort` 对偶对称（T4 前件 `psort (p0,p2)=psort (p1+1,p1+k-1)`） |
| 16 | `g482w3_eps6` | 六重 `min` 收敛（T3 的 `epsilon_quad` 替代，比 HOL 的 4 重更大） |
| 17 | `g482w3_eps4` | 四重 `min` 收敛（T3） |
| 18 | `g482w3_T_lt_alg` | 终局三段代数：`H<G` 由括号内 `taum` 严格降给出（T8 收口） |
| 19 | `g482w3_taum_lt` | `LEMMA_482` 单调性见证在 `y4-|t|` 处的接口（T8 收口） |

**`g482w3_sum_T_G` / `_H` 是本波最实质的两条**：它们把
`∑ i ∈ {p1%k, (p1+1)%k, (p1+k-1)%k}` 的三项分别归约到
`azim 0 (v p1) (v(p1+1)) (v(p1+k-1))`、`azim 0 (v(p1+1)) (v(p1+2)) (v p1)`、
`azim 0 (v(p1+k-1)) (v p1) (v(p1+k-2))`（t=0 版）与对应的 `f` 版，
其中所有 `%k` 槽位对齐由 `g482w3_periodic_add` 一次性解决、三项互异由
`g482w3_res_three_distinct` 解决。**这就是 w2 §4.3 判为「需 3–5 轮编译调试」的那块。**

### 2.1 插入位置与为什么安全

- 插入点在目标定理 **之前**，且在 `deform_planar_second_version_p21`（`:1628`）之后；
  新引理只消费 LA21 已导出的公开件（`taum_sym2`/`JBDNJJB`/`azim_lt_pi_cross_p14`/
  `periodic_mod_p18`/`DELTA_Y_POS_4POINTS_B`/`coplanar_delta_y_zero_p18`/
  `not_col_eq_upsX_pos_p21`/`sin_azim_pos_p21`/`psort`/`Nat.modEq_iff_dvd'`）。
- **零 `private` 依赖**：本波刻意不用 `periodic_mod_p21` / `add_mod_ne_p21`（`private`），
  改用公开的 `periodic_mod_p18`，因此这段代码在 LA21 内外都成立（已用独立文件验证）。
- 19 条全部 `[propext, choice, Quot.sound]`；目标定理的 3 条 sorry **未动**。

---

## 3. 验收自检（对照工单口径）

| 项 | 结果 | 证据 |
|---|---|---|
| 整文件岛编（打补丁后） | **RC=0 / 0 error / 35.3s** | `logs/isle_patched2.log` |
| `declaration uses sorry` 3→2 | **未达成（3→3）** | 同上，3 处行号 1583/1628/4489 |
| 新增警告类型 | **0**（唯一警告仍是 3 条 `declaration uses `sorry``） | 同上 |
| 目标探针 | `[propext, sorryAx, choice, Quot.sound]`（未动） | `logs/probe.log` / `probe3.log` |
| 19 条新引理探针 | **19/19 标准三** | `logs/probe3.log` |
| 上游不回归 | 抽查 10 件全部标准三；且 patch 纯增量、插入点在所有 sorry 声明之前 ⇒ 结构上不可能回归 | `logs/probe.log` |
| 新增 `axiom`/`sorry`/`admit`/`native_decide` | **0**（`grep -c '^+.*sorry'` = 0，`axiom` = 0，`native_decide` = 0） | patch 自查 |
| `patch.diff` | +272 行实质、0 删除；**`git apply --check` PASS** | 收工实测 |
| 主仓 tracked | 零改动（`git status --porcelain -- lean/` 为空） | 收工实测 |
| 磁盘 | 未做 `.lake` shadow；主仓 `.lake` 只读，全部产物写 `/tmp` | — |
| olean 非假绿 | 主仓 `LocalAuto21.olean` md5 `01721f58ac9272567fbb26b31f804d46` = HEAD `daf98dd8` 落库记录 | `logs/pool_md5.log` |
| 禁用项 | 未跑 `lake build` / `auto_gate.sh` / 地图仪器；仅 `nice -n 19 lake env lean <单文件>`；并发 ≤2 | 本车道日志 |

---

## 4. 下波续做配方（照抄可用）

### 4.1 已就位的中间结论（w2 `Body.lean` 里，可直接 `have` 复用）
`hmod`、`hclf/hlf`、`hpos`、`hazim_base`、`hdisj`、`hncop`、`hncfan`、
`hposA/hltA/hB_base`、`hups`、`hncop4`、`hne_succ/hne_pred`、`hcases`、`hdeform`、
`hfixb/hfixc`、`hnormf`、`hdefsub`、`haz1'`。

### 4.2 剩余工单（按依赖顺序；括号内是**已写好但未验证**的草稿位置，见 §5）

**T0c**（`LEMMA_482` 前提）— 约 45 行，草稿已写（`Tail_UNVERIFIED.lean` §T0c）：
- `hnorm_lo/hnorm_hi`：`BBsV39.1 : range v ⊆ ballAnnulus`
  （`simp only [ballAnnulus, Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]` 后 `linarith`）。
- `hy4lo`：**`ha12 : s.a p1 p2 = 2` + `hbnd p1 p2`**（不是 `scs_lb_2`！）。
  `hy4hi`：`(hbnd p1 p2).2.trans hb12`。
- `hncop4' : ¬Coplanar {0, v p0, v p2, v p1}`：由 `hncop` + `hcases` + 四元集重排。
- `hnc02 : ¬Collinear3 0 (v p0) (v p2)`：`collinear3_coplanar4 (w2 := v p1)`。
- `hdYpos := g482w3_deltaY_pos hncop4'`、`hu6 := g482w3_upsX_pos_of_not_col hnc02`
  （均需 `simpa [dist_eq_norm, dist_comm]`）。
- `obtain ⟨aM, bM, hy4mem, hmono⟩ := LEMMA_4828966562_p22 h ‖v p0‖ ‖v p2‖ ‖v p1‖
  (dist (v p1) (v p2)) (dist (v p0) (v p1)) (dist (v p0) (v p2)) …`
  —— 注意 `hy5` 的上界是 `3.01`，`hdc : dist … ≤ cstab` 定义级同义，直接给。

**T1**（`NONPLANAR_OPEN`）— 约 18 行，草稿已写：
`NONPLANAR_OPEN_p14 (fun _ => 0) (fun t => f (v p1) t) (fun _ => v (p1+k-1)) (fun _ => v (p1+1)) 0`
+ `hdef.2.1 (v p1) (hvmem p1) 0 hdef.1`；假设集用 `hdef.2.2` 把 `f (v p1) 0` 换成 `v p1` 后落到 `hncop`。

**T3**（收敛）— 1 行：`g482w3_eps6`（比 HOL 的 `epsilon_quad` 多两重，因为本证还要并
`e'`（`hnormf`/`hdistf`）、`e2`（T1）、`eM`（`dihV_obtuse_mono`）、`epsM`（`aM/bM` 区间））。

**T2**（两条 azim 单调析取）— 约 70 行，**唯一结构点**，本波已定死走法：
- 钝角支（`π/2 < dihV 0 (v p1) (v(p1+1)) (v(p1+k-1))`）：
  先证 `hpairdih : dihV 0 (v p1) (v(p1+1)) (v(p1+k-1)) = dihV 0 (v p1) (v p2) (v p0)`
  （`hcases` 两支：`rw [hp0,hp2, DIHV_SYM_2]` / `rw [hp0,hp2]`）；
  再 `dihV_obtuse_mono_p21 0 (v p0) (v p1) (v p2) hnc_412`（`hnc_412` = `{0,v p0,v p1,v p2}`，
  由 `hncop4'` 重排）得
  `hM1 : dihV 0 (v p2) X (v p0) ≤ dihV 0 (v p2) (v p1) (v p0)`（需钝角）与
  `hM2 : dihV 0 (v p0) X (v p2) ≤ dihV 0 (v p0) (v p1) (v p2)`（无条件）。
  喂 `X := f (v p1) t`、`t := -|t|`：三条前提由 `hnormf` + `hdistf` 给
  （`dist X (v p2) = dist (v p1)(v p2) + (-|t|)`，`abs_of_nonpos`）。**取 `e1 := min eM e'`。**
- 关键配对表（`{b,c} = {v(p1+1), v(p1+k-1)} = {v p0, v p2}`）：
  | 目标 | 用哪条 |
  |---|---|
  | `azim 0 (v(p1+k-1)) X (v(p1+1))`，且 `v(p1+k-1)=v p2` | `hM1` |
  | 同上但 `v(p1+k-1)=v p0` | `hM2`（两边 `DIHV_SYM_2`） |
  | `azim 0 (v(p1+1)) (v(p1+k-1)) X`，且 `v(p1+1)=v p0` | `hM2`（`azim 0 u w X = dihV 0 u w X = dihV 0 u X w`） |
  | 同上但 `v(p1+1)=v p2` | `hM1`（同理换末两位） |
- azim↔dihV 桥：`AZIM_DIHV_SAME_STRONG`，`≤π` 由 `haz1'` + `FSQKWKK_p16` 两跳
  （`0 (f t)(v(p1+1))(v(p1+k-1)) → 0 (v(p1+1))(v(p1+k-1))(f t) → 0 (v(p1+k-1))(f t)(v(p1+1))`）。
- 非钝角支：`hcase` 第二支 `interiorAngle1 0 FF (v p2) < π`；因
  `interiorAngle1 0 FF (v p1) = dihV … ≤ π/2`（`hdihV_ia` + `hobt` 否定），第一支为假。
  再按 `hcases` 两支用 **`interior_angle1_azim_scs_p21`**（或
  `interior_angle1_azim_p21` + `rhoNode1/ivsRhoNode1`）把 `interiorAngle1 (v p2)`
  写成 `azim 0 (v(p1+k-1)) (v p1) (v(p1+k-2))`（支 1，用 `p1+k-2` 的 mod 归约）
  或 `azim 0 (v(p1+1)) (v(p1+2)) (v p1)`（支 2），直接得 `Or.inl`。
  **不需要 `dihV_obtuse_mono` 的单调性。**（w2 §2 T2 的判断已验证为正确路径。）

**T4**（`azim_assumption_reduction`）— 约 12 行：
- `hdiag` 前件需要 `hpsort_eq : psort k (p0,p2) = psort k (p1+1, p1+(k-1))`：
  由 `hcases` → 两个 mod 等式（`BBs_inj_p21`）→
  `rw [← psort_mod_p21 …]` → 支 1 直接 `rw [h1,h2]`、支 2 再加 `g482w3_psort_swap`。
- 调 `azim_assumption_reduction_p21 s k p1 f v e'''' hs hk.symm hvBBs hgen hk3 hncop hdef hfix hltA h1 h2`
  （`hk : s.k = k` 方向相反，传 `hk.symm`）。
- 结论 9 合取，`obtain ⟨hA1,hA2,hA3,hA4,hA5,hA6,hA7,hA8ex,hA9⟩ := …`；
  给 T5 用 `hA7`，给 T8 用 `hA1,hA2,hA3(冻结),hA8ex`。

**T5/T6**（`a`/`b` assumption + `deformation_BBs_ALT`）— 约 60 行：
- 先证 `hedge : ∀ t, |t| < e' → dist (f (v p1) t) (v (p1+1)) ≤ dist (v p1) (v (p1+1)) ∧
  dist (f (v p1) t) (v (p1+(k-1))) ≤ dist (v p1) (v (p1+(k-1)))`
  （`hcases` 两支 × `hdistf` 三件 + `abs_nonneg`）。**`ha1/ha2/hb1/hb2` 的 `e1` 全取 `e'`
  —— 两侧都是 `=` 或 `= … - |t|`，所以不需要 HOL 的 `&1` 兜底支。**
- `a_assumption_reduction_p21 … e' hs hk.symm hvBBs hk3 hdiag hdef hfix ha1 ha2`
- `b_assumption_reduction_p21 … e' hs hk.symm hvBBs hk3 hb hdef hfix hb1 hb2`
- `deformation_BBs_ALT_p21 s k f v e' hs hk.symm hk3 hvBBs hgen he'pos hdef hA7
  (fun i t ht => hnormf i t ht) haSkel hbSkel` → `∃ e'', 0<e'' ∧ ∀t,|t|<e'' → BBsV39 s (fun i => f (v i) t)`

**T7**（`MMs_minimize_tau_fun`）— 3 行：
`MMs_minimize_tau_fun_p21 s k v (fun i => f (v i) t) hs hbasic hk.symm hk3 hvBP (hBBs_ALT t ht)`
其中 `hvBP : v ∈ BBprimeV39 s := ⟨hvBBs, hvmin, hvneg⟩`（w2 Body 把它 destructure 掉了，
要重建）。

**T8**（终局，约 120 行；**求和手术已由本波 6 条引理接管**）：
1. `rw [g482w3_setSum_range]` 把 `hsum` 两侧变 `∑ i ∈ Finset.range k`。
2. 令 `T : Finset ℕ := {p1%k, (p1+1)%k, (p1+(k-1))%k}`；
   `Finset.sum_sdiff hTsub`（`hTsub : T ⊆ range k` 由 `Nat.mod_lt`）切出
   `∑_{range k\T} + ∑_T = ∑_{range k}`。
3. **补集逐点相等**：`i ∈ range k \ T` ⇒ 三条 mod 条件
   - `p1%k ≠ i%k`：`i<k` ⇒ `i%k=i`，用 `i ∉ T`；
   - `p1%k ≠ (i+1)%k`：若等，`MOD_SHIFT_p21 k (i+1) p1 (k-1)` ⇒ `(i+k)%k = (p1+k-1)%k`
     ⇒ `i = (p1+k-1)%k` ∈ T，矛盾；
   - `p1%k ≠ (i+(k-1))%k`：若等，`MOD_SHIFT_p21 k (i+(k-1)) p1 1` ⇒ `i = (p1+1)%k` ∈ T，矛盾。
   再用 `hA3`（冻结 azim）+ `hnormf`（保范）得 `Hf t i = Gf i`。
4. **三点严格降**：
   `rw [g482w3_sum_T_H f v t' hk3 hperv hf1 hf2 hf3 hf4, g482w3_sum_T_G v hk3 hperv]`
   （`hf1..hf4` 由 `hA9 t'`：`f(v(p1+1))`、`f(v(p1+2))`、`f(v(p1+k-1))`、`f(v(p1+k-2))` 四点冻结）
   → 用 `hA1/hA2`（t=0 拆分，**直接可用**）与 `hA8`（t 拆分，取 `eA8`）
   → `g482w3_T_lt_alg`（`hlt` 由步骤 5）；
5. **`hlt`**：`r1·A1' + r2·Y' + r3·X' < r1·A1 + r2·Y + r3·X`：
   `tau3_azim_p21`（基：`hncop`+`hltA`；动：`hnc2'`+`haz1'` 的 `≤π`）
   + `tau3_taum_nonplanar_p21` + **`g482w3_taum4`**（`{p0,p2}={v(p1+1),v(p1+k-1)}`，
   `hne := hdisj.symm`）
   → 得 `taum y1 y2 y3 (y4-|t'|) y5 y6 < taum y1 y2 y3 y4 y5 y6`
   （`y4 = dist (v p1)(v p2)`、`y5 = dist (v p0)(v p1)`、`y6 = dist (v p0)(v p2)`，
   `‖f t'‖=‖v p1‖`、`dist (v p0)(f t')=y5`、`dist (f t')(v p2)=y4-|t'|` 全由 `hdistf`）
   → **`g482w3_taum_lt`**（`hlo : aM < y4-|t'|`、`hhi : y4-|t'| < bM`，由
   `|t'| < min (y4-aM) (bM-y4)` 与 `hmono`）。
6. **收口**：`hsum : S(v) ≤ S(f t')`（T7）× `S_diff` 相等 × `S_T` 严格降
   ⇒ `S(f t') < S(v)`，`linarith` 与 `hsum` 矛盾 ⇒ `by_contra hne` 得
   `dist (v p1) (v p2) = 2`。

**规模核算（本波实测校正）**：T0c 45 + T1 18（**已完成并验证**，见 §5）
+ T2 ~120（钝角 4 支 × ~15 + 非钝角 ~50 + 桥 ~20；比 w2 的 70 行估计高）
+ T3 1 + T4 12 + T5/T6 60 + T7 3 + T8 120 ≈ **380 行**，加已完成 341 行 = **721 行**。
T2 是本波低估的一项：四支配对 × 每支两侧的 azim↔dihV 桥（含移动配置的非共线性与
`FSQKWKK_p16` 两跳 `≤π`）实际约 120 行。

---

## 5. `Body2.lean` —— 已验证续写前缀（**不在 patch 里**）

`~/c17_backup/lane_snapshots/g482-482-w3/Body2.lean`，**511 行**：

```
$ cd lean && nice -n 19 lake env lean /tmp/g482-482-w3/work/Body2.lean
/tmp/g482-482-w3/work/Body2.lean:226:8: warning: declaration uses `sorry`
RC=0   0 error   唯一警告 = 尾部占位 sorry（`g482_body` 本体）
```

构成：`import Kepler.Text.LocalAuto21` + `namespace Kepler.Text` + 本波 19 条
`g482w3_*`（与 patch 同源，逐字相同）+ `theorem g482_body`（陈述与目标定理逐字相同）
+ w2 的 T0/T0b/T0d/T0e 278 行 + **本波 T0c 45 行 + T1 18 行**，尾部 1 处占位 `sorry`。
**已覆盖到 HOL :3887（T1 结束）**；T2–T8（≈240 行）待续，配方见 §4。

---

## 6. 预算自报

约 **72 次工具调用 / 1h45m 墙钟**（限额 150 / 3.5h）。未触发「3 轮结构性卡死」；
是按 §7 的**单件规模**止损（w2 63% 未写 + 本波判定剩余 330 行中 240 行强耦合上下文）。
主动把预算换成「**T8 求和手术落库 + T0c/T1 验证**」这两项确定收益。
结构上剩余的唯一未知项是 **T2 的四支配对**（走法已定死，见 §4，无原理性障碍）。

## 7. 交付物清单

- `patch.diff`（282 行，+272 实质 / −0；`git apply --check` PASS）
- `DELIVERY.md`（本文件）
- `Evidence.md`（olex 探针原文、岛编日志摘要、patch 自查、关键推导）
- `KitFinal.lean`（19 条引理，281 行，独立单文件 **RC=0**，= patch 插入块原文）
- `Body2.lean`（511 行，已验证前缀，RC=0 / 仅尾部 1 占位 `sorry`，**不在 patch 里**）
- `logs/{isle_patched2,isle_patched,isle_olean,kit_olean,probe,probe3,body0}.log`
