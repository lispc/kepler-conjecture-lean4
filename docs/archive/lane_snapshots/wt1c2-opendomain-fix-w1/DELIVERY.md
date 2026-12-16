# DELIVERY — 车道 `wt1c2-opendomain-fix-w1`

日期：2026-11-24。基线：主仓 HEAD `126e5e4561d68cc2493214af68a7c0329690cc10`
（两目标文件的既有内容均来自 base `13dee7c80e1a99163ed82ffc0788e1b64c4b8e68`）。
工作目录：`/tmp/wt1c2-opendomain-fix-w1/`（岛，cp/rsync 复制式建池，symlink 计数 0）。
主仓 tracked 文件零改动。

**交付边界（按工单 §2(c) / 章程 §4 范围勘定）**：交付到「`Wt1C2Data U` inhabited +
`selectedBox ⊆ U` 成立」＝不可居住性的构造性反证；`jet : WholeBoxJet` 与
payload 对表（完整 `SelectedLeafEvidence`）不在本车道，属 `wt1-taylor-leaf-w1` 既有任务。

## 1. 验收结论（先写结果）

- `Wt1C2.lean`：RC=0，error 计数 0（`logs/wt1c2_r1.log`）。
- `LeafContract.lean`：RC=0，error 计数 0（`logs/leafcontract_r9.log`）。
- `#print axioms` 输出原文（恰 propext / Classical.choice / Quot.sound，**零 sorryAx**）：

  Wt1C2.lean（r1）：
  ```
  'Kepler.Text.TaylorSecond.contDiffAt_w1FexOpen3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.w1aF_eq_w1FexOpen3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.contDiffAt_w1F3_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.partial2_w1F3_eq_w1F2_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  LeafContract.lean（r9）：
  ```
  'Kepler.Text.TaylorSecond.w1F2_le_of_selectedLeafEvidence' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.w1F2_mem_of_selectedLeafEvidence' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.leafU_open' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.leafU_delta_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.leafU_c2data' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.selectedBox_subset_leafU' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Kepler.Text.TaylorSecond.leafU_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- 冻结不变式核查：
  - `LeafContract.lean`：diff **零删除行**；常量 + 两个 gated 定理 + 原 `#print axioms`
    （原文件第 1–89 行）与主仓**逐字节一致**；新增块全部在原 `#print axioms` 之后、`end` 之前。
  - `Wt1TowerDeriv.lean` / `Wt1TowerDomain.lean`：与主仓**逐字节一致**（零改动；
    additive 变体不加在这两个文件——加在 Wt1C2.lean 内，因为章程 §4 只禁这两个文件被改）。
  - `patch.diff`：`git apply --check` PASS（scratch git repo 实测），apply 后与岛内已编译源
    **逐字节一致**（roundtrip），`git status` 仅 2 个 M 文件、无删除/未跟踪垃圾。
  - 岛池 `find .lake -type l | wc -l` = 0（主仓 .lake 自带的 8 个 symlink 已逐个换为
    dereference 复制副本）。
- 根面复验 589 同集：未执行——本车道只改 2 个 Text 叶文件且零删除，按 §5 落库流程
  由编排者三件套（模块 RC=0 + 岛协议 + 亲跑 `#print axioms`）替代全树构建，根面
  `#print axioms Kepler.the_kepler_conjecture_e2e` 由编排者亲跑复核。

## 2. 改动清单（对应 patch.diff）

### 2.1 `TaylorSecond/Wt1C2.lean`（+42/−8 行）

1. **additive**：新增 `w1aF_eq_w1FexOpen3_of_pos (x) (hpos : (0:ℝ) ≤ x 0 ∧ 0 < x 1 ∧ 0 ≤ x 2)
   (hcut : x 0 ≤ 2 * h0)`——正性版变体，证明体与原六界版逐行相同（原证明只用了
   h4/h5/h6 三条下界），原 `w1aF_eq_w1FexOpen3` 六界版**零改动、零消费者破坏**。
2. **DEF-FIX**：`Wt1C2Data.box` 字段改为 `∀ x ∈ U, (0 : ℝ) ≤ x 0 ∧ 0 < x 1 ∧ 0 ≤ x 2`。
3. `contDiffAt_w1F3_of_data`：末行改调 `w1aF_eq_w1FexOpen3_of_pos y (data.box y hy)
   (data.cut y hy)`（其余零改动）。
4. `partial2_w1F3_eq_w1F2_of_data`：绕开 `w1aF_hasDerivAt_y5_box` /
   `w1aF_hasDerivAt2_y5_box`（六界签名 = 被删字段形状，无法再喂），直接调
   Wt1TowerDeriv 的裸版 `w1aF_hasDerivAt_y5` / `w1aF_hasDerivAt2_y5`，15 条假设全部
   从 data 字段取：三条正性取 `box`（updated-point 的 `Function.update x 1 t (0/1/2)`
   经 `rfl` 归约到 `x 0`/`t`/`x 2`），≠0 取 `area_ne`/`d4_ne`，`0 < t/g ⇒ -1 < t/g`
   用 `by linarith`（filter_upwards 的 `hpre` 机制原样保留）。

### 2.2 `TaylorSecond/LeafContract.lean`（+319/−0 行，纯新增）

新增块（原 1–89 行零改动）：
- `leafU`：显式有理开盒（`Set.inter` 显式形式，见 §4.3 的实例坑）。
- `leafU_mem_iff`：成员关系 ↔ 六条不等式（defeq 逐层 rcases / 匿名构造子）。
- `leafU_open`：三坐标 `isOpen_Ioo.preimage (continuous_apply i)` 之交。
- `leafU_coord_pos` / `leafU_sq_bounds`：坐标正性与平方界（滑差小数）。
- `leafU_delta_pos`：`w1Dlt > 0`（唯一重非线性件，见 §4.2）。
- 12 条件小引理 ×12（见 §5 逐条表）。
- `leafU_c2data : Wt1C2Data leafU`：全字段记录（isOpen / box / cut / area_ne /
  d4_ne / t_pos / g_pos）。
- `selectedBox_subset_leafU`：冻结闭盒 ⊆ leafU。
- `leafU_nonempty`：非空性（`selectedLo` 自身 ∈ leafU ⇒ 记录非空洞）。
- 5 条新 `#print axioms`。

## 3. U 的显式有理数与自查

U = `leafU`：
- x0 ∈ ( **4927/2000 − 1/1000000** = 2.463499 , **62/25** = 2.48 )
- x1 ∈ ( **1999999999/1000000000** = 1.999999999 , **21/10** = 2.1 )
- x2 ∈ ( **221/100** = 2.21 , **56/25** = 2.24 )

自查（全用精确有理数核算过，Python Fraction 复核）：
- 严格包住 selectedBox 全部 Icc 点：2.463499 < 2.4635 = selectedLo0 ≤ selectedHi0
  = 2.47762500000156 < 2.48 ✓；1.999999999 < 2 = selectedLo1 ≤ selectedHi1
  = 2.01448500000156 < 2.1 ✓；2.21 < 2.217275000003125 = selectedLo2 ≤ selectedHi2
  = 2.231760000003125 < 2.24 ✓。
- 触面方向外扩：x0 下沿 −1/10⁶、x1 下沿 −1/10⁹；x2 两沿与全部上沿留在旧数字界内
  不外扩（x2 上沿 2.24 ≤ 2.46352 ✓）。
- `cut`：62/25 = 2.48 < 2*h0 = 2.52 ✓（`norm_num [h0]`）。
- 数学稳健性：`w1Dlt`（=Δ）在滑差盒上 ≥ 2.84（精确核算 19.36–21.90 区间），
  第三项括号 x1²+x0²−x2² ≥ 5.04、x2²+x1²−x0² ≥ 2.72、x0²+x2²−x1² ≥ 6.53 全严格正；
  d4 三槽括号同源严格正——12 条件无一在窄条上濒临失手，**不存在章程 §5 风险条目**
  （没有任何条件需要在任意 ε 下失败，未触发 SF 回退条款）。

## 4. 编译轮次记录（全部 `nice -n 19` + memlim 12GB 护栏 + 岛协议单文件直编）

| 轮 | 文件 | RC | 耗时 | 峰值RSS | 结果 |
|---|---|---|---|---|---|
| r1 | Wt1C2.lean | 0 | 30.78 s | 5.76 GB | PASS（4 定理 axioms 干净） |
| r2 | LeafContract.lean | 1 | 20.55 s | 5.71 GB | 失败：8 类错（mem_iff simp 未闭/open defeq/b2l 桥不等式写反/mul_le_mul 第4参/positivity 不认 `x 0` 应用/subset 忘拆 Icc/linarith 缺 X²上界） |
| r3 | LeafContract.lean | 1 | 15.49 s | 5.72 GB | 失败：剩 open(show 模式 defeq)/mul_le_mul/linarith |
| r4 | LeafContract.lean | 1 | 10.43 s | 5.75 GB | 失败：仅 mem_iff（Set.inter 显式 def 使 simp 参数全部未匹配，级联 sorryAx） |
| r5 | LeafContract.lean | 1 | 15.51 s | 5.74 GB | 失败：`Set.mem_inter_iff.mp` unknown constant（点号被解析成长标识符） |
| r6 | LeafContract.lean | 1 | 15.51 s | 5.74 GB | 失败：`(Set.mem_inter_iff).mp` 归结到 `Function.mp`（显式 binder 未实例化） |
| r7 | LeafContract.lean | 1 | 15.51 s | 5.74 GB | 失败：同因（`Iff.mp` 直接应用，metavariable 未先实例化） |
| r8 | LeafContract.lean | 1 | 10.41 s | 5.75 GB | 失败：forward 已通，`h0.1` 投影错位 + backward 匿名构造子类型不可判 |
| r9 | LeafContract.lean | 0 | 10.41 s | 5.90 GB | **PASS**（7 定理 axioms 全干净） |
| probe1–3 | probe 文件 | — | ~10–20 s | ~5.7 GB | 三个探针文件用于定位上述失败（不进交付 patch） |

每轮成功即同步快照目录；`/tmp` 易失所以全部日志已落 `~/c17_backup/lane_snapshots/
wt1c2-opendomain-fix-w1/logs/`。

### 4.1 值得入雷区登记册的工程坑（给编排者裁量；本车道已绕过）

1. **`∩` 记号在 `Set (Fin 3 → ℝ)` 上实例歧义**：`Set α = α → Prop` 本身是 Pi 类型，
   `∩` 可能解析成 `Pi.instInter`（逐点交）而非 `Set.inter`——表现是 `unfold` 卡死在
   `(i : Fin 3) → TopologicalSpace (?m i)`、show/rfl 判不等。用**显式 `Set.inter`** 消歧。
   但注意反向坑：显式 `Set.inter` def 又会让 `simp only [Set.mem_inter_iff]` 失配
   （引理项里是 `Set.instInter.inter` 实例路径，simp 的 instances-透明度不跨这道 delta）
   ——成员关系拆装改用**纯 defeq**（rcases / 匿名构造子，default 透明度下
   `Set.inter`/`preimage`/`Ioo` 成员全归约到 `And`）。
2. **`Set.mem_inter_iff` 在本 Mathlib 是显式 binder**：`theorem mem_inter_iff (x : α)
   (a b : Set α) : ...`（Mathlib/Data/Set/Basic.lean:701），须 `Set.mem_inter_iff x _ _`
   全参应用后才能 `.mpr`；点记号 `(Set.mem_inter_iff).mp` 会归到 `Function.mp` 报错。
3. **`mul_le_mul` 第 4 参是 `0 ≤ b`**（上界的左元，非下界的左元）：
   `a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d`（本版 Mathlib Algebra.Order.Ring）。
4. **`positivity` 不把 `x 0` 这类投影应用当 ≥0 原子**（只对裸变量放行）——
   凡 Wt1TowerDeriv 原证明用 `positivity` 的地方，换成 `mul_pos`/`div_nonneg` 显式链。
5. **诊断教训（非雷区，属工单质量）**：r2–r4 的 linarith 失败根因是我最初漏了
   `X² ≤ 37.9` 上界（Δ 分解式中 X² 系数为负，缺上界则系统无界）——数字界必须
   与各单项系数方向配对齐全，先手算线性组合余量再交给 linarith。

### 4.2 `leafU_delta_pos` 的证明结构（12 条件的引擎）

精确环恒等式（`unfold w1Dlt; ring` 闭合）：
`w1Dlt = 4·(X·Y) + 4·(X·Z) − 2·(X·X) − (X·Y)·Z − 2·(Z−Y)²`，其中 `X = x0², Y = x1², Z = x2²`。
配 6 条单项式界（全部 `nlinarith` 自 leafU 滑差盒推得）：
`XY ∈ [24.2, 27.18]`、`XZ ≥ 29.6`、`X² ∈ [36.82, 37.9]`、`XYZ ≤ 136.6`、
`(Z−Y)² ≤ 1.061`（由 `0 ≤ Z−Y ≤ 1.027`）；
`linarith` 合成下界 `4·24.2 + 4·29.6 − 2·37.9 − 136.6 − 2·1.061 = 0.678 > 0`。
注意 XYZ 项的单项式形状必须与 hring 内 `(X·Y)·Z` 结合序逐字一致（linarith 按
语法原子配对，不认 `mul_assoc`）。

## 5. 12 条件逐条证明状态（全部 TRUE，全部收进 `leafU_c2data`）

| # | 条件 | 引理 | 证法 | 状态 |
|---|---|---|---|---|
| 1 | `area_ne.1` (w1aA ≠ 0) | `leafU_aA_pos` | 四项正性分解（√2 项 mul_pos、/2 项 div_nonneg、第三项括号 ≥5.04），`unfold w1aA; linarith` | ✓ |
| 2 | `area_ne.2` (w1aB ≠ 0) | `leafU_aB_pos` | 同构（括号 ≥2.72） | ✓ |
| 3 | `area_ne.3` (w1aC ≠ 0) | `leafU_aC_pos` | 同构（括号 ≥6.53） | ✓ |
| 4 | `d4_ne.1` (w1d4A ≠ 0) | `leafU_d4A_pos` | `x1²·(x0²+x2²−x1²)`，mul_pos + 括号 ≥6.53 | ✓ |
| 5 | `d4_ne.2` (w1d4B ≠ 0) | `leafU_d4B_pos` | `x2²·(x1²+x0²−x2²)`，括号 ≥5.04 | ✓ |
| 6 | `d4_ne.3` (w1d4C ≠ 0) | `leafU_d4C_pos` | `x0²·(x2²+x1²−x0²)`，括号 ≥2.72 | ✓ |
| 7 | `t_pos.1` (0 < w1tA) | `leafU_tA_pos` | `Δ/(4a_A²)`，div_pos（Δ>0 引擎 + a_A>0） | ✓ |
| 8 | `t_pos.2` (0 < w1tB) | `leafU_tB_pos` | 同构（a_B>0） | ✓ |
| 9 | `t_pos.3` (0 < w1tC) | `leafU_tC_pos` | 同构（a_C>0） | ✓ |
| 10 | `g_pos.1` (0 < w1gA) | `leafU_gA_pos` | `4x1²·Δ/d4_A²`，div_pos × mul_pos | ✓ |
| 11 | `g_pos.2` (0 < w1gB) | `leafU_gB_pos` | 同构 | ✓ |
| 12 | `g_pos.3` (0 < w1gC) | `leafU_gC_pos` | 同构 | ✓ |

另：`isOpen`（leafU_open ✓）、`box`（三正性，平凡 ✓）、`cut`（62/25 < 2*h0=2.52 ✓）、
`subset`（selectedBox ⊆ leafU，六条 norm_num+linarith ✓）、非空（leafU_nonempty ✓）。

## 6. 与章程 §3 逐条对表

| 章程 §3 条目 | 工单范围 | 状态 |
|---|---|---|
| ① additive：`w1aF_eq_w1FexOpen3` 正性版变体，六界版零改动 | §2(a) | ✓ `w1aF_eq_w1FexOpen3_of_pos`，六界版原样 |
| ② DEF-FIX：`Wt1C2Data.box` → 三正性 | §2(a) | ✓ |
| ③ 消费证明改线：`contDiffAt_w1F3_of_data` 用变体 | §2(a) | ✓ |
| ③ 消费证明改线：`partial2_w1F3_eq_w1F2_of_data` 绕开 `_box` 包装直调裸版，15 假设取自字段 | §2(a) | ✓（两处：y5 一阶与二阶都改直调裸版，含 `w1aF_hasDerivAt2_y5`） |
| ④ LeafContract 常量与 gated 定理零改动 + 显式有理开盒 U + 12 条件 + subset | §2(b) | ✓（零删除行；1–89 行逐字节一致；U 见 §3；12 条件见 §5） |
| §4 验收「构造出第一个 inhabited `SelectedLeafEvidence`」 | §4 范围勘定 | 范围外：本车道交 `Wt1C2Data U` inhabited（`leafU_c2data`）+ subset（`selectedBox_subset_leafU`）+ 非空（`leafU_nonempty`）；jet/payload 归 `wt1-taylor-leaf-w1` |

## 7. 交付物清单（本目录）

- `patch.diff`（486 行；双侧 `a/lean/...` `b/lean/...`；`git apply --check` PASS；
  apply 后与岛内已编译源逐字节一致）
- `Wt1C2.lean.new` / `LeafContract.lean.new`（b 侧全文备份）
- `logs/`：wt1c2_r1.log、leafcontract_r2..r9.log、probe_r1..r3.log（全部 stdout/stderr 原样）
- `SHA256SUMS`
- `DELIVERY.md`（本文件）

## 8. 移交编排者

1. `git apply --check` → 应用（一个落库一笔 commit）。
2. 三件套亲验：模块 RC=0（或岛协议 RC=0）+ 编排者亲跑
   `#print axioms Kepler.Text.TaylorSecond.leafU_c2data`、
   `#print axioms Kepler.Text.TaylorSecond.selectedBox_subset_leafU`、
   `#print axioms Kepler.Text.TaylorSecond.partial2_w1F3_eq_w1F2_of_data`（须恰
   propext/Classical.choice/Quot.sound）+ 根面 589 同集复验。
3. 对表更新：`docs/priority-queue.md` §1/§8 一条日志。
