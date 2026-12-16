# DELIVERY — lane scsgeneric-w2d（W1+W2：CircularSolKit 装箱 + LA26 `CIRCULAR_SOL_EQ_2PI_p26` 重定向）

**一句话结论**：W1 装箱完成——`lean/Kepler/Text/CircularSolKit.lean`（149 行，import 面 = {AzimBridge, LocalAuto5, LocalAuto9}）公开两件 `circularSolEq2Pi_cs` / `circularAzimInFanPi_cs`，全文件 standalone RC=0、零 sorry、两公开件公理面 = 标准三 `[propext, Classical.choice, Quot.sound]`；W2 完成——LA26 `CIRCULAR_SOL_EQ_2PI_p26` 陈述逐字不动、体由 `by sorry` 换 `circularSolEq2Pi_cs hclf hc`（+ 显式 import 一行），改后 standalone RC=0、公理面由 `[propext, sorryAx, choice, Quot.sound]` → 标准三，全文件 sorry 警告 9→8（移除的恰是本件，其余逐行 +6 = 新增 import 行，零行为漂移）；主仓 tracked 零改动零 untracked（HEAD 漂移 64d040e0→105e1f8c 为 recon3 交付提交，无 lean 源变更，LA26 blob `fb82069` 未变，`git apply --check` 于两处均 PASS）。

## 1. 件清单

### W1 `CircularSolKit.lean`（新文件，149 行）

| 件 | 行 | 可见性 | 陈述（逐字） |
|---|---|---|---|
| `kcs_hedge` | :50 | private | `{V : Set V3} {E : Set (Set V3)} (h2reg : ∀ u ∈ V, (ee u E).ncard = 2) : ∀ v ∈ V, ∃ w, {v, w} ∈ E` |
| `kcs_ffSubDart` | :63 | private | `{V} {E} {FF : Set (V3 × V3)} (hlf : localFan_p2 V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : FF ⊆ dart1OfFan V E` |
| `kcs_ffFinite` | :76 | private | `{V} {E} {FF} (hlf : localFan_p2 V E FF) : FF.Finite` |
| `kcs_clf2` | :90 | private | `{V} {E} {FF} (h : ConvexLocalFan V E FF) : convexLocalFan_p2 V E FF`（本案唯一新装箱证明，probe2 `clf2` 原样） |
| `circularAzimInFanPi_cs` | :115 | **public** | `{V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (hclf : ConvexLocalFan V E FF) (hc : Circular V E) : ∀ d ∈ FF, azimInFan d E = Real.pi` |
| `circularSolEq2Pi_cs` | :137 | **public** | `{V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (hclf : ConvexLocalFan V E FF) (hc : Circular V E) : solLocal E FF = 2 * Real.pi`（与 LA26:1281 陈述逐字同形） |

- import 面（逐字，= probe2.lean 已实测可编译的头三行）：`Kepler.Text.AzimBridge` / `Kepler.Text.LocalAuto5` / `Kepler.Text.LocalAuto9`。无 LA1 显式行（词汇经传递闭包可达），无任何禁入模块。
- 体与 probe2 的差异（诚实记录）：`circularSolEq2Pi_cs` 不再内联 26 行终算，而是消费提为公开面的 `circularAzimInFanPi_cs`（sum 逐步 `rw` 归零）；`circularAzimInFanPi_cs` = probe2 `hb/←hbd/←hθ/hhang` 内层步原样提公开。probe2 的 4 条 defeq 自检 example 未装箱（其内容已由 `kcs_clf2`/`circularAzimInFanPi_cs` 内 `rfl`/`.trans rfl` 步承载；原文存 recon3 Evidence §4）。
- 助件全部 private + `kcs_` 前缀；零 `open Classical`（仅文件级 `open ... Classical` 与 probe2/仓规一致）；零 sorry/admit/native_decide。

### W2 `LocalAuto26.lean`（两处改动，净 +6/−5）

| 位置 | 改动 |
|---|---|
| :100 | 新增 `import Kepler.Text.CircularSolKit`（放在 LocalAuto23 之前；**必要**——本波 LA23 尚未 import kit（W3 项），LA26 不加此行则 `circularSolEq2Pi_cs` 不在环境，standalone 必败。与工单「单 hunk」口径的偏差在此，诚实注明） |
| :1279-1284 | docstring「Proof pending」删除（改为指向 kit 的完成描述）；`CIRCULAR_SOL_EQ_2PI_p26` 陈述逐字不动，`:= by` + `sorry` 两行 → `:=` 换行接 `circularSolEq2Pi_cs hclf hc`（体行 2 空格缩进，遵守本文件 ≤107 列惯例，未写 134 列单行） |

`NOT_CIRCULAR_SY_p26`（改后 :1289，其内嵌 `sorry -- NEEDS` hclf 桥 :1296-1298）**一字未动**，实编译确认仍 `[propext, sorryAx, choice, Quot.sound]`（其自持 sorry，符合预期）。

## 2. W2 重定向前后对照

| | 前（HEAD 64d040e0，LA26:1281） | 后（LA26-work :1282） |
|---|---|---|
| 陈述 | `theorem CIRCULAR_SOL_EQ_2PI_p26 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (hclf : ConvexLocalFan V E FF) (hc : Circular V E) : solLocal E FF = 2 * Real.pi` | 逐字相同 |
| 体 | `by sorry` | `circularSolEq2Pi_cs hclf hc` |
| axioms | `[propext, sorryAx, choice, Quot.sound]`（实测 `la26_head_axioms.log`） | `[propext, choice, Quot.sound]`（实测 `la26_axioms.log`） |
| 全文件 sorry 位 | 9 处（413/636/815/825/835/852/1257/**1281**/1288） | 8 处（+6 移位：414/637/816/826/836/853/1258/1289） |

## 3. 消费点清单（`grep -rn 'CIRCULAR_SOL_EQ_2PI' --include='*.lean' lean/Kepler/`）

全部命中仅 6 处、全在 LA26 内部，无任何下游 .lean 文件消费：

- LA26:25 / :51 / :94 — 文件头 docstring 提及（prose，本波未动；:51 的 Section D 清单仍把本件列在 sorried 组里，**遗留一行 stale prose**，落库闸如需可由编排者顺手清，非代码）。
- LA26:1281（改后 :1282）— 定义本体（本波重定向件）。
- LA26:1298（改后 :1299，`NOT_CIRCULAR_SY_p26` 内 `have h2pi := CIRCULAR_SOL_EQ_2PI_p26 _ _ _ hclf hc`）— **唯一代码消费点**，未改动、自动继承标准三。
- HOL 源：`lean/scripts/local/GBYCPXS.hl:592`（体 592-620）、:659（NOT_CIRCULAR_SY 消费）。

**下游零漂移核**：LA27/LA35/LA36/LocalConcl 等 LA26 下游对此常量零直接引用 → 重定向后自动标准三化，无需下游改动（与编排者闸口径一致；本波按工单只编译 LA26 单文件）。

## 4. W3 交接（LA23 `JKQEWGV2_CASE_5/6_p23` + `JKQEWGV2_p23` case split 的喂法）

1. **引擎前提**：`BBsV39` 第 4 合取（LA1:416-421）`s.k ≤ 3 ∨ ConvexLocalFan (Set.range vv) (Set.range fun i => {vv i, vv (i+1)}) (Set.range fun i => (vv i, vv (i+1)))`——k=5/6 时左支由 `hk : s.k = 5/6` + omega 假 `resolve_left` 直接给 LA1 `ConvexLocalFan`，零桥（k=4 案同型已核）。
2. **引擎结论对接**：CASE_5/6 目标 `¬ Circular (Set.range vv) ((fun i => {vv i, vv (i+1)}) '' Set.univ)`（LA23:3625/:3675）；`intro hc` 后一步 `have hdart := circularAzimInFanPi_cs hclf hc` 得 `∀ d ∈ FF, azimInFan d E = Real.pi`（LA1 `azimInFan` 渲染，FF = range dart 形；注意与 `'' Set.univ` 边像之间按 k=4 模板 LA23:3559-3578 的 image-rerange 对齐，`% 4 → % k`）。
3. **终算链（k-泛化，唯一真泛化件是 `w2sg_dsv_le`）**：
   `taustarV39 s vv = tauFun V E FF − dsvV39 s vv`（`if_neg` + 两个 rerange，照抄 :3559-3578）→
   `tauFun = Σ rhoFun‖e.1‖·π − (π+sol0)(FF.ncard − 2)`，`FF.ncard = k`（F 计数件）、`rhoFun ≥ 1`（`w2sg_rhoFun_ge_one` + `w2sg_norm_ge_two`，k 无关已在库）→
   `tauFun ≥ kπ − (π+sol0)(k−2) ≥ 2π − (k−2)sol0 ≥ 2π − 4(π/2−1) = 4`（`w2sg_sol0_le_pi_half` LA23:2526，k 无关）→
   `dsvV39 ≤ 0.9`（`w2sg_dsv_le` LA23:3168 目前 k=4 形，**待 k-泛化**）→ linarith 与 `hta : taustarV39 s vv < 0` 矛盾。
4. **汇流**：`JKQEWGV2_p23`（LA23:3796）case split：`3 < s.k ∧ s.k ≤ 6` → `rcases` k=4/5/6 调三件，≤5 行。
5. **LA23 接 kit**：W3 需在 LA23 import 区（LA23:107-112，`import Kepler.Text.ClosedSyKit` 旁）补 `import Kepler.Text.CircularSolKit` 一行——BFS 复核已证 kit 闭包 ∩ LA23-importers = ∅、LA23 ∉ kit 闭包，无环（本波 bfs.txt）。
6. **正交残务（不改文件，供后续波）**：`NOT_CIRCULAR_SY_p26` 的 hclf 桥（`CONDITION2_SY_p4 → ConvexLocalFan`，LA26 改后 :1296 内嵌 sorry）与本案 kit 无内容交集（kit 供的是 convex+circular → 结论方向，该桥是 SY-侧 B_SY1 → ConvexLocalFan 输入方向），维持另案建议。

## 5. 预算自报

- 工具调用 **47 / 60**（本条写作时口径；含 4 次 olean 锚定问题的定位试错，见 Evidence §4）。
- wall **~0.9h / 1.5h**。
- 编译账：kit standalone RC=0 ×2（清洁版+公理版）；LA26 改后 RC=0 ×2；HEAD 基线 RC=0 ×2（对照）；kit olean 构建 RC=0 ×1。错误 1 次（`hRNP.2 hd` 漏 dart 参数，即改）；警告零新增。
