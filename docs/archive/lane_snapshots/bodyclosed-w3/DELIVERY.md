# DELIVERY — bodyclosed-w3（W3：HOL CLOSED_SY 的 S-A–S-F 段）

- 日期：2026-10-28。基线 HEAD = **3461f153**（bodyclosed-w2b 落库根）。主仓 tracked 零改动（`git status --porcelain` 全程空，末次复核在交付前）。
- 工作副本 `/tmp/bcw3/`（自建）；探针单进程串行 + `nice -n 19` + `script` pty 日志（`full.log` / `ax.log` / `p0*.log` / `p1.log` / `p2.log`，读时 `tr -d '\r'`）。
- **文件边界**：只动 `lean/Kepler/Text/ClosedSyKit.lean`（新 Section W3 插在 Section A′ G-B1 之后、`end Kepler.Text` 之前）。`CLOSED_SY_cs` 陈述与 `sorry` 体逐字未动；`_cs` 八件 def/thm、`POWER_MOD_FUN_cs`、G-B1（`bcw2b_*`）逐字未动 —— diff 为 **465 行纯新增、0 删除**（`git apply --stat` 实证）。
- **import 零追加**：W3 全部所需件经复核都在既有闭包（LA4 `NONPARALLEL_BALL_ANNULUS`/`VEC0_BALL_ANNULUS`/`CLOSED_MATVEC`/`CLOSED_BALL_ANNULUS`/`ballAnnulus_norm_bounds`/`EDGE_IN_E_SY`、`Fan.lean`（LA4 已 import）、Mathlib `Tendsto` 系）。LA5/LA9/LA11/Planarity 四个许可追加经评估**一个都不需要**（LA9 的 `continuous_vecmatsV3_p4`/`continuous_rowV3_p9` 为 3 行克隆，见 `w3cs_continuous_*`；LA11 的同位件全是 sorry 巨人，不可消费）——BFS 复核因此免做，零新环风险。

## 1. 各段状态（全部真证、零 sorry 新件）

| 段 | HOL | 交付件（全部 `Kepler.Text` 内公开） | 状态 |
|---|---|---|---|
| S-A 序列极限骨架 | :63-169 | `closedSy_cs_of_limitTransfer`（顶层骨架；SKOLEM/sequential-lims 由 Mathlib `mem_closure_iff_seq_limit`〔Fréchet-Urysohn，`FinVec k 3 = Fin (k*3) → ℝ` Pi 型有 instance〕+ `isClosed_of_closure_subset` 吸收；`BSY1body` 腿由 `w3cs_BSY1body_closed` 在骨架内部 discharged） | ✅ RC=0 |
| S-A 行极限子目标 | :85/:133 | `w3cs_tendsto_row_diff`（`Filter.Tendsto.sub` 复合，绕开 ∘-whnf 爆墙） | ✅ |
| S-B/S-D 因子闭性 | :170-255/:317-330 | `w3cs_BSY1body_closed`（LA9 `CLOSED_TRI_SY_p9` 路线 verbatim-adapt：CLOSED_MATVEC preimage + `isClosed_iInter` + `isClosed_Icc.preimage ∘ norm-sub`；**无稳定前提**，同 LA9 零消费 `_h`） | ✅ |
| S-B sequential LIM_NORM 形 | :180/:187 | `w3cs_seq_row_sandwich`（`ge_of_tendsto` + `le_of_tendsto` 经 `.norm`）、`w3cs_seq_row_annulus`（`CLOSED_BALL_ANNULUS.mem_of_tendsto`） | ✅ |
| S-B 条款① sandwich（极限点，含 wrap 站） | :186-255（:218） | `w3cs_two_le_row_of_BSY1body`（ℕ 级，四分支；`(p,0)` 代 `(p,k)`、`(1,0)` 代 `(k,1)`，wrap 由条款③周期性 + `POWER_MOD_FUN_cs`（`f^[k] x = x % k`）换根——即 HOL `POWER_MOD_FUN`/`MOD_MULT` 站）；`w3cs_two_le_next_fin`（Fin 级，fan6/VEC0 直用） | ✅ |
| S-C 邻接上界 | :256-315（:290 wrap） | `w3cs_row_adj_cstab`（`‖rowV3_cs L p − rowV3_cs L (p % k + 1)‖ ≤ cstab_p4`，p=k 站走 `b k 1 = b 1 k = b 1 0 = b 0 1`，与 HOL 同链） | ✅ |
| S-E 行互异 | :331-348 | `w3cs_row_ne_next_nat`（ℕ 级）、`w3cs_row_ne_next_fin`（Fin 级；Graph 输入） | ✅ |
| S-F FAN 条款 | :349-460 | `w3cs_sUnion_E_SY_sub_V`（无条件）、`w3cs_fan1_E_SY`（无条件，k≥1）、`w3cs_fan2_E_SY`（吃 hL）、`w3cs_Graph_E_SY`（吃 S-E）、`w3cs_fan6_of_sandwich`（抽象核，吃双边 sandwich）、`w3cs_fan6_E_SY`（钉形装配 = S-B sandwich + S-C 邻接喂 `NONPARALLEL_BALL_ANNULUS`，即 HOL :418）、`w3cs_FAN_of_clauses`（装配器，fan7 由 W4 供给） | ✅ |

- **新增 19 件公开件**（`w3cs_*` 18 + 骨架 1），零私有件（全部为后波契约面，故全公开）。2 件服务件（`w3cs_continuous_vecmatsV3`/`w3cs_continuous_rowV3`）为 LA9 同名件 verbatim 孪生（LA9 本体不可 import 而克隆，NEEDS-merge 注记在 docstring）。
- **每件 `#print axioms` = 标准三 `[propext, Classical.choice, Quot.sound]`**（19/19 实测原文见 §4）；`CLOSED_SY_cs` 仍为 `[propext, sorryAx, Classical.choice, Quot.sound]`（唯一债根未动）；G-B1 `bcw2b_bodyClosed_of_SYset_cs` 复核仍标准三。

## 2. W4–W7 接口契约（本波最重要交付：目标陈述写死）

### 2.0 CONDITION2_SY_cs 的子目标分解（W4–W7 的总目标形状）

`CONDITION2_SY_cs k L`（:73）定义性展开 =
`convexLocalFan_p4 (V_SY_p4 VN) (E_SY_p4 VN) (F_SY_p4 VN)`，其中 `VN = vecmatsV3_p4 L`；
`convexLocalFan_p4 V E FF = localFan_p4 V E FF ∧ ∀ x ∈ FF, azimInFan_p4 x E ≤ π ∧ V ⊆ wedgeInFanGe_p4 x E`；
`localFan_p4 V E FF = FAN 0 V E ∧ (∃ p ∈ (hyp_p4 0 V E).darts, FF = face_p4 (hyp_p4 0 V E) p) ∧ dih2k_p4 (hyp_p4 0 V E) FF.ncard`。
故 W4–W7 须在极限点 L 供给：**(i) FAN 0 V E**（＝本波五条款 + W4 的 fan7）、**(ii) ∃-dart FF=F_SY 条款**（S-I）、**(iii) dih2k 条款**（S-I）、**(iv) azimInFan ≤ π**（S-K）、**(v) V ⊆ wedge**（S-G/S-L）。

### 2.1 W7 的总义务（hC2 实例化）

W7 证如下形状的引理（陈述已被骨架**写死**，一个字不能改），然后
`exact closedSy_cs_of_limitTransfer hC2_W7` 即出清 `CLOSED_SY_cs`：

```lean
theorem hC2_W7 {k : ℕ} {d : ℝ} {s : Finset ℕ} {a b : ℕ → ℕ → ℝ}
    {J : Finset (Finset ℕ)} {f : ℕ → ℕ} (hsys : stableSystem_cs k d s a b J f)
    (_hk1 : 1 < k) (_hk2 : 2 < k) :
    ∀ (u : ℕ → FinVec k 3) (L : FinVec k 3), (∀ n, u n ∈ SYset_cs k a b) →
      Filter.Tendsto u Filter.atTop (nhds L) → L ∈ BSY1body_cs k a b →
      CONDITION2_SY_cs k L
```

（骨架本体如何消费：`closure SYset ⊆ SYset`，取 `mem_closure_iff_seq_limit` 的序列，`BSY1body` 腿由 `w3cs_BSY1body_closed.mem_of_tendsto` 收，CONDITION2 腿逐点喂 `hC2`。）

### 2.2 SF-89c 判定：hC2 在**冻结前提（任意 s f）下不可 discharge——需编排者裁定**

HOL S-B 的 2 ≤ sandwich（WJSCPRO:186-255）与 S-C 的 wrap（:290）的消费链是
**「条款①（s 上）→ 条款③周期性（全量）→ `POWER_MOD_FUN`（后继特用）→ 1-based 行对」**，
它要求 `0 ∈ s`、`{1,…,k−1} ⊆ s`（即 `s = 0..k−1`）且 `f` 为后继。冻结的
`CLOSED_SY_cs` 取任意 `s f`：当 `s ∩ [1,k] = ∅` 时行对 (p,q)∈[1,k]² 的 `a p q`
无下界供给，FIDELITY §A.2 的 C3 坍缩族即落入 `SYset_cs` 而极限不在——
此时 hC2 可被反驳，冻结陈述在这些实例下**大概率为假**（数值级；气密核
两行 Lean 同 la23prereq-w1 leg-3）。**处置二选一（编排者决策，W3 无权改陈述）**：

- **方案 A（推荐，SF-89c）**：W7 开波时由编排者把 `CLOSED_SY_cs` 前提钉为
  `(hs : s = Finset.Iic (k - 1)) (hf : f = fun j => (1 + j) % k)`（恰为 G-B2
  `stableSystem` 平移供给的形状，平移零增量；陈述改动 = 逐字替换前提两行，
  sorry 体不动）。此后 W7 的 hC2 逐字可用本波钉形件（见 2.3）装配，
  每步消费链 = 本波已证链。
- **方案 B**：保持冻结陈述，则把上述两方程作为**骨架的额外前提**
  （`closedSy_cs_of_limitTransfer` 加 `(hs) (hf)` 两参——改动 = W7 开波时
  对骨架签名加两显式参，体内逐字复用；`CLOSED_SY_cs` 本体仍带任意 s f
  无法 discharge，等价于方案 A 只是债务位置不同）。**不推荐**：多付一次骨架改版。

钉形下 W7 装配 hC2 的喂法（全部已证，逐字可用）：
- `L ∈ BSY1body_cs k a b`（hC2 前提，直接用）→ `hL.1`：行 ∈ ballAnnulus；`hL.2 p q hp hpk hq hqk`：CONDITION1 双边；
- 全对互异 sandwich：`w3cs_two_le_row_of_BSY1body hsys hs hf hk1 L hL hp hpk hq hqk hpq`；
- fan6/VEC0 输入：`w3cs_two_le_next_fin hsys hs hf hk2 L hL i` + `hL.1`；
- S-C：`w3cs_row_adj_cstab hsys hs hf hk1 L hL hp hpk`；
- Graph：`w3cs_Graph_E_SY L (w3cs_row_ne_next_fin hsys hs hf hk2 L hL)`。

### 2.3 W4（S-G）须产出的引理（精确陈述）

```lean
theorem fan7_E_SY_W4 {k : ℕ} (L : FinVec k 3)
    (hsand : ∀ p q : ℕ, 1 ≤ p → p ≤ k → 1 ≤ q → q ≤ k → p ≠ q →
      (2:ℝ) ≤ ‖rowV3_cs L p - rowV3_cs L q‖)          -- ← w3cs_two_le_row_of_BSY1body 实例
    (hann : ∀ j : Fin k, vecmatsV3_p4 L j ∈ ballAnnulus) -- ← hL.1
    :
    Fan.fan7 0 (V_SY_p4 (vecmatsV3_p4 L)) (E_SY_p4 (vecmatsV3_p4 L))
```
（陈述钉死为 fan7 全称形状；HOL :452-1290 三层：单点锥 `VEC0_BALL_ANNULUS`（LA4:497，吃 `hsand p q` + `hann`）、边-顶点层 `aff_ge_eq_aff_gt_union_aff_ge`（Planarity:4419）、边-边层。）
fan7 到手后 FAN 装配逐字为：

```lean
w3cs_FAN_of_clauses L (w3cs_sUnion_E_SY_sub_V L)
  (w3cs_Graph_E_SY L (w3cs_row_ne_next_fin hsys hs hf hk2 L hL))
  (w3cs_fan1_E_SY L (by omega)) (w3cs_fan2_E_SY L hL)
  (w3cs_fan6_E_SY hsys hs hf hk2 L hL) hfan7
```

### 2.4 W5（S-H）/ W6（S-I–S-K）/ W7（S-L）的接口

- W5 边×边 aff_ge + `{y',z'} ∈ E_SY (v N1)` 的 sequential 转移：行极限件
  `w3cs_tendsto_row_diff hu p q`（序列→极限的行差收敛，S-A 子目标 Lean 形）
  + `w3cs_seq_row_sandwich hu humem hp hpk hq hqk`（LIM_NORM 双边转移）为
  E_SY 边端点极限转移的承重面；wrap 站复用 `w3cs_two_le_row_of_BSY1body` 的
  分支结构（`(p,0)`/`(1,0)` 代换已内建）。
- W6 `localFan` 装配（S-I）：FAN 条款用 2.3 装配式；`FF = F_SY_p4 VN` 的
  ∃-dart 与 `dih2k` 条款为 W6 新增面；azim 转移消费 LA5 三件（WORKORDER §3）。
- W7 wedge 条款（S-L）+ hC2 装配（2.1）+ `closedSy_cs_of_limitTransfer`
  实例化收口。BOUNDED/WJSCPRO 随之全绿（LA18 侧同理）。

## 3. `#print axioms` 原文（WorkAx.lean，RC=0）

```
'Kepler.Text.w3cs_continuous_vecmatsV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_continuous_rowV3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_BSY1body_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_tendsto_row_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_seq_row_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_seq_row_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.closedSy_cs_of_limitTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_two_le_row_of_BSY1body' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_row_adj_cstab' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_two_le_next_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_row_ne_next_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_row_ne_next_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_sUnion_E_SY_sub_V' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_fan1_E_SY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_fan2_E_SY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_Graph_E_SY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_fan6_of_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_fan6_E_SY' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.w3cs_FAN_of_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.CLOSED_SY_cs' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.bcw2b_bodyClosed_of_SYset_cs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. EV32 编译实录

- 整文件（交付内容 = `/tmp/bcw3/Work.lean`，692 行 = 原 228 + 新 464）：
  `LEAN_PATH=$(cat /tmp/lfainteg/asm_check/leanpath.txt) nice -n 19 script -q full.log lean Work.lean`
  → **RC=0**；警告仅两条：`:48 d 未引用`（**原文件既有**，w2b 落库时已在）、
  `:126 declaration uses 'sorry'`（= CLOSED_SY_cs 本体，唯一债根）。
- **sorry 计数 = 恰 1**（`grep -n sorry` 仅 :130 体一处；:23/:230 为注释/docstring）。
- `git apply --check` PASS；`git apply --stat`：
  `lean/Kepler/Text/ClosedSyKit.lean | 465 +++++… 1 file changed, 465 insertions(+)` —— 只许文件 ✓、纯新增 ✓。

## 5. 缺口清单

1. **SF-89c 裁定缺口（阻塞 W7，不阻塞 W4–W6）**：冻结前提任意 s f 下 hC2 不可
   discharge（§2.2 论证）。请编排者在 W7 发车前裁定方案 A/B；若取 A，陈述
   两行前提替换由编排者执行（W3 无权）。
2. `w3cs_two_le_row_of_BSY1body`/`w3cs_row_adj_cstab`/`w3cs_row_ne_next_nat`
   /`w3cs_two_le_next_fin`/`w3cs_row_ne_next_fin`/`w3cs_fan6_E_SY` 六件的
   `hs`/`hf` 钉形前提即 §2.2 的两方程 —— 方案 A 下它们是 G-B2 供给的
   `rfl`-级事实，方案 B 下进骨架签名。
3. W4–W7 内容缺口照旧（fan7 / 边×边 / azim / wedge）＝ WORKORDER §3 波表，
   非本波新增。
4. LA9 孪生件 `w3cs_continuous_vecmatsV3`/`w3cs_continuous_rowV3` 与 LA9
   `continuous_vecmatsV3_p4`/`continuous_rowV3_p9` 重复（merge 期二取一）。
5. （备忘）`bsy1body` 闭性未加 `IsClosed (SYset_cs)` 之外的 BOUNDED 形；
   LA18 `BOUNDED_SY_p18` 已证不受影响。

## 6. 预算

探针 6 发（p0/p0b/p0c/p0d/p1/p2）+ 整文件编译 5 发 + axioms 1 发 ≈ 12 次编译调用，
wall ≈ 70 min。预算 120 调用 / 2.5h 内大量余量。
