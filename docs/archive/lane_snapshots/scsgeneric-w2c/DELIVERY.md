# DELIVERY — lane scsgeneric-w2c（JKQEWGV2_CASE_4_p23 收口 → CASE_5/6 → JKQEWGV2_p23）

基线 HEAD **c08c0bae**（LA23 = w2b 基线 + w2b 块 2428–2937，24 件 `w2sg_*` 已落库）；
工作副本 /tmp/sgw2c/；主仓 tracked 零改动（kit `git apply --check` PASS @c08c0bae 实测，
`git status --porcelain` 全程干净）；无 lake 调用；cwd 全程固定 /tmp/sgw2c/。

## 0. 状态：**A 闭合（JKQEWGV2_CASE_4_p23 真证）；B/C 未闭合（精确缺口见 §4）**

- **(A) `JKQEWGV2_CASE_4_p23`：真证。** 冻结陈述逐字未动，`sorry` 换为完整证明体。
  整文件 Work.lean（3810 行）standalone **RC=0、0 error**；own-sorry **32 → 31**
  （唯一消失的就是本目标；其余 31 处与基线一一对应）。`#print axioms` =
  `[propext, Classical.choice, Quot.sound]`，**无 sorryAx**。
- **(B) `JKQEWGV2_CASE_5_p23` / `_CASE_6_p23`：未闭合（保持 sorry）。** w2 §4 的
  "wheel 复制"方案存在数学缺口（§4.2），本波改以精确失败路线交付。
- **(C) `JKQEWGV2_p23`：未闭合（保持 sorry）。** k ∈ {4,5,6} case split 需三件全证；
  k=4 腿已真，5/6 腿未闭。

## 1. 交付物

| 文件 | 内容 |
|---|---|
| `kit-sgw2c.diff` | 单文件 `lean/Kepler/Text/LocalAuto23.lean` +656/−1（−1 = CASE_4 的 `sorry` 行）；`git apply --check` PASS（@c08c0bae 实测，且在本波中途落库的新 HEAD 566b8117 上复测 PASS——期间 LA23 零改动）；应用往返 = Work.lean 逐字节一致；含 14 件新 private `w2sg_*` + CASE_4 证明体；冻结陈述零改动（四件 goal 陈述逐字节比对 IDENTICAL） |
| `Work.lean` | 应用后整文件（3810 行）；standalone RC=0、0 error；sorry 31 处 |
| `check.lean` / `ax.log` | Work.lean + 16 条 `#print axioms`，RC=0，全文见 Evidence §2 |
| `newblock-w2c.txt` | 新件源块（插入位置：`w2sg_wheel_core` 结束后、CASE_4 docstring 前） |
| `wl.log` | Work.lean 整文件编译日志（RC=0） |
| `p3*.log` | 探针 7 轮迭代日志（LA23 + 新块，先于主证明体的独立调试） |
| `Evidence.md` | axioms 原文、编译记录、API 陷阱档（接 w2b 编号 29–41） |

## 2. 新件清单（14 件，全部 private、零 sorry / admit / native_decide、标准三）

| 件 | 内容 | w2b §4 对应 |
|---|---|---|
| `w2sg_coll3_self` | Collinear3 0 z z 自共线辅助 | 装配桥 |
| `w2sg_ee_eq` | ee (vv k) E = {vv ((k+1)%4), vv ((k+3)%4)}（w2b 卡点 hwk 反例块重构为 `hset` 元素匹配两支 + `hpair` 泛化） | §4.1-① |
| `w2sg_ee_ncard` | (ee (vv k) E).ncard = 2（Set.ncard_eq_toFinset_card + toFinset 插入链 `ext t; simp` + card_empty） | §4.1-① |
| `w2sg_sigmaFan_eq` | σ dart k = slot (k+3)、σ dart k 的 σ = slot (k+1)（ε-槽 `Or.inr/inl trivial` + min-支 `rw [hw₁]`） | §4.1-① |
| `w2sg_azimInFan_eq` | azimInFan dart k = azim 0 slotk slotk+1 slotk+3（ee_ncard 供 1<ncard） | §4.1-① |
| `w2sg_fan6_ncol` | fan6 边投影 → ¬Collinear3 0 slotk slotk+1（insert 0 e 与 Collinear3 的 defeq 直通） | §4.2 |
| `w2sg_wedge_le` | ConvexLocalFan 楔形投影：z ∈ V ⇒ azim slotk slotk+1 z ≤ azim … slotk+3（wedgeInFanGe 展开 + if_pos + σ 代换） | §4.2 |
| `w2sg_norm_ge_two` | ‖vv m‖ ≥ 2（ballAnnulus = closedBall \ ball 的 sdiff 分解 + dist_zero_right） | §4.3 |
| `w2sg_rhoFun_ge_one` | 2 ≤ y ⇒ 1 ≤ rhoFun y（sol0 ≥ 0 + 2·h0−2 > 0） | §4.3 |
| `w2sg_dsv_le` | dsvV39 s vv ≤ s.d（¬isEarV39 经 s.k = 4 ≠ 3 + J-边 dist ≤ b ≤ cstab 求和非负） | §4.4 |
| `w2sg_F_insert` | dart 像 = 四 dart 显式插入形（periodic + `i%4` 四支；slot-3 用 `hper 0 : vv (0+4) = vv 0` 桥） | §4.3 |
| `w2sg_F_ncard` | dart 像 ncard = 4（ncard_insert_of_notMem 链，剥序 = 外层先） | §4.3 |
| `w2sg_setSum_F` | setSum dart像 g = g d0 + g d1 + g d2 + g d3（toFinset 插入链 + sum_insert 链 + slot-3 hper 桥） | §4.3 |
| `w2sg_tau_ge` | **tauFun ≥ π − 2·sol0**：三 dart azim = π（wheel 三元组）+ 第四 dart ≥ 0 + ρ ≥ 1 ⇒ Σ ≥ 3π；`i` 按 4 slot 分支 + 12 条 `%4` 数值重写统一语法后 linarith | §4.3 |

**装配桥与终算**（在 CASE_4 证明体内，未单列成件）：BBsV39 第 4 合取（k=4 →
`4 ≤ 3` 假支）直接给 `ConvexLocalFan`（`Set.range` 形经 ext-桥转为像形）→ LocalFan
解出 `FAN 0 V E`（fan6/fan2）→ witness 三元组（memE_iff slot 化 + affGt/affLt 系数
提取 + coll3_of_smul_sum）→ `w2sg_wheel_core` 三 π → `w2sg_tau_ge` ⇒ tauFun ≥
π − 2sol0 ≥ 2（sol0 ≤ π/2 − 1）＞ 0.9 ≥ s.d ≥ dsv，与 taustar = tauFun − dsv < 0
linarith 矛盾。

## 3. 搬债审计（以 `docs/e2e-reachability-map.tsv` 地图行为准）

| 项 | 结果 |
|---|---|
| `grep JKQEWGV2 docs/e2e-reachability-map.tsv` | **0 行**（JKQEWGV2 族不在直源锥） |
| e2e 直源数 | **125 不变** |
| 本波证明项消费的 sorried 件 | **零**（`#print axioms` 全部标准三、无 sorryAx，即闭包内无任何 sorried 依赖） |
| 搬债 | 无（新件全部 private，仅消费已落库的 24 件 `w2sg_*`、LA23 底座与 Mathlib） |

## 4. 残差：CASE_5 / CASE_6（W2″ 或 KCHMAMG 波闭合）

### 4.1 可移植部分（已核验）

- **ConvexLocalFan 来源**：BBsV39 第 4 合取 = `s.k ≤ 3 ∨ ConvexLocalFan …`，k=5/6
  时左支假，**直接给**（与 k=4 同理，已核 LocalAuto1.lean:416 定义）。
- 全机械件（memE_iff / ee_eq / ee_ncard / sigmaFan_eq / azimInFan_eq / F 计数
  `= k` / dsv_le / rho 链 / 终算 linarith `2π − (k−2)sol0 ≥ 4 > 0.9`）证明与
  k=4 逐字同构，仅 `% 4 → % k`（omega 支持字面模数 5/6）。
- wheel_core 本身 k 无关（纯四点引理）。

### 4.2 精确缺口（本波失败路线，防复踩）

`w2sg_wheel_core` 的三条非 Collinear 假设 `hncBW₂ / hncW₂W₃ / hncW₃A` 与三条楔
假设的 σ-顶点，都经 **fan6 作用在边 {vv m, vv (m+1)} 上**再生。k=4 时轮盘三弦
{(i+1,i+2), (i+2,i+3), (i+3,i)} 恰为边（i+4 ≡ i mod 4）；**k=5/6 时弦
{vv (i+3), vv i} 不是边**（需 k ∣ 4），fan6 不给 ¬Collinear3，wheel 的平面化/
二歧链条（case A 的 T3-平面化、case B 的 dich-1）断链。反向基边（{vv (i+1), vv i}
= slot i+1 的边）同理只覆盖远端 slot {i+3..i+k}，与正向覆盖 {i+2..i+k−1} 的并集
在 k=6 仍漏 slot i+5。纯三明治（TRI-ANGLE 六 π + wedge）在 k=5 t=3 时只锁 1 个
dart（Σ ≥ π），远低于终算所需的 Σ ≥ (k−2)π + (k−2)sol0 + 0.9。

**HOL 真实路线**（JKQEWGV.hl:2974/3027/3082 三案模板逐字相同）：GBYCPXS →
NOT_CIRCULAR_SY → **CIRCULAR_SOL_EQ_2PI**（circular + convex_local_fan ⇒
sol_local E FF = 2π，即**每一** dart 的 azimInFan = π）⇒ tau_star = 0 与
TAU_STAR_POS > 0 矛盾。其 Lean 对应 `CIRCULAR_SOL_EQ_2PI_p26`（LocalAuto26）自身
仍为 sorry，注明需 `LOCAL_FAN_RHO_NODE_PROS` / `CONVEX_LOFA_IMP_INANGLE_EQ_AZIM` /
`KCHMAMG`（local_lemmas.hl:3197，circular ⇒ V 共面 + cyclic + azim_cycle =
rho_node，HOL 证明为大链）。**闭合路径：先闭 `CIRCULAR_SOL_EQ_2PI_p26`（或
LA26 的 NOT_CIRCULAR_SY_p26 的 convex-fan 桥），则 CASE_5/6 的剩余工作仅为
k-泛化机械件（≈1 波内）+ JKQEWGV2_p23 三行 case split。**

### 4.3 (C) JKQEWGV2_p23

保持 sorry。case split 代码骨架已核（k=4/5/6 由 `3 < s.k ∧ s.k ≤ 6` 与
`rcases`/`Nat.lt_or_ge` 分解调三件），待 B 后机械装配。

## 5. 预算自报

- 工具调用 **~64/120**；wall **~2.4h/3h**。
- 编译轮：探针 7 轮（p3→p3g，LA23+新块整文件 ~2–3 min/轮）+ Work.lean 10 轮。
- 主仓 tracked 零改动；`git status --porcelain` 干净；无 lake 子命令；未触
  `lean/.lake/` 写路径、/tmp/lfainteg、/tmp/pm12_oleans、/tmp/orch_*、/tmp/lane_*、
  他车道目录；探针单进程串行、nice -n 19、script pty 日志（读时 tr -d '\r'）。
