# SF-99 侦察交付 · DELIVERY.md

仓：`~/repos/kepler-conjecture-lean4`，开工 @ `0da6672b472a8689a2fccd551b15fc16293e7187`（干净树）
车道：`sf99-scout-w1`，只读。零 `.lean` 改动。产物：本件 + `survey.md` + `sites.tsv` + `logs/`。
**行号锚点**：测绘中途 HEAD 前移到 `9700cf51bfcdcb5f966527b71b0b27f3b2c5b935`（并行车道 `d5cb6d96` 落 LA14 W10，`git diff --stat` 仅 `docs/priority-queue.md` + `LocalAuto14.lean` +182/−8）。**LA14 行号已整体 +170 并在新 HEAD 复核**，其余 13 文件不变。

---

## ① 一句话结论

**根因修复可行且比预想便宜一个数量级：全库 79 个声明级站点中只有 5 个需要改字（约 9 行），`c` 类（端点连续性）站点为 0；修复后 LA14 `zlz_azim_p14` 顺手闭 1 个 sorry，LA37 两件假陈述与其 6 份 Prop 孪生全部零改动自动恢复为 HOL 陈述。建议走 (a)，预计 2 波（1 个 DEF-FIX 波 + 1 个全量重编闸）。**

预算对照：任务书预估「22 消费站 + 构造站补 `a<0<b`」；实测 `docs/statement-fix-proposals.md §99(c)` 的清单有两处偏差——站点数少算（22 → 79 个声明，其中 58 个零改动）、且 `deforId_p28` 被误列为构造点（实为点态恒等引理，`LocalAuto28:655`，与 `Deformation` 无关）。

---

## ② 分类统计

| 类 | 含义 | 站点 | 需改声明 | 需改行 |
|---|---|---|---|---|
| ROOT | 定义本体 `LocalAuto1:129` | 1 | 1 | 2 |
| TWIN-ROOT | 独立复制定义 `deformation_p2` `LocalAuto2:300` | 1 | 1 | 2 |
| a | 纯黑箱（只传递 `_hd` / 只用 `f v 0 = v` / 只用 `0 ∈ …` 喂 `r=0`） | 36 | 0 | 0 |
| a+stmt | 仅陈述/Prop 嵌入，随定义自动更新 | 22 | 0 | 0 |
| b | 需 Icc→Ioo 适配 | 2 | 2 | 4 |
| **c** | **需端点(`t=a`/`t=b`)连续性** | **0** | 0 | 0 |
| d | 已带 `ha : a<0` / `hb : 0<b`（修复后冗余，保留） | 1 | 0 | 0 |
| k0 | 构造点，证明体零改动 | 13 | 0 | 0 |
| k1 | 构造点，需 2 行 | 2 | 2 | 4 |
| FALSE-FIX | 今日为假，修复后零改动恢复 | 2 | 0 | 0 |
| PROOF-FIX | 今日为假，修复后 1 行证明接线 | 1 | 1 | 1 |
| 合计 | | **79** | **5** | **≈9（+doc 3-6）** |

`b` 与 `k1` 指向同一批两件（`deformation_restrict_p21`、`DEFORMATION_SMALL_INTERVAL_p34`，既构造又适配），上表分列以免重复计数失真。

文件级明细（站点 / 需改行）：LA1 3/2、LA2 2/2、LA6 1/0、LA14 17/1、LA17 4/0、LA18 5/0、LA21 16/2、LA23 4/0、LA28 3/0、LA31 3/0、LA34 6/2、LA37 5/0、LocalBridge 1/0、LocalConcl 9/0。

### 五个待改声明（可直接执行）

```lean
-- 1) LocalAuto1.lean:129  ROOT
def Deformation (f : V3 → ℝ → V3) (V : Set V3) (a b : ℝ) : Prop :=
  (0 : ℝ) ∈ Ioo a b ∧ (∀ v ∈ V, ∀ r ∈ Ioo a b, ContinuousAt (f v) r) ∧
    ∀ v ∈ V, f v 0 = v

-- 2) LocalAuto2.lean:300  TWIN-ROOT（同 patch，否则语义分裂）
def deformation_p2 (ff : V3 → ℝ → V3) (V : Set V3) (a b : ℝ) : Prop :=
  (0 : ℝ) ∈ Set.Ioo a b ∧
    (∀ v : V3, v ∈ V → ∀ r : ℝ, r ∈ Set.Ioo a b → ContinuousAt (ff v) r) ∧
    ∀ v ∈ V, ff v 0 = v

-- 3) LocalAuto14.lean:3370  zlz_azim_p14（删 `sorry`，此件即闭）
theorem zlz_azim_p14 … : … :=
  w9_zlz_azim_strict a b V E FF f h1 h2 h3 h3.1.1 h3.1.2 h4
--  h3.1.1 : a < 0，h3.1.2 : 0 < b（新定义首合取 Ioo 的两投影）
--  h4 在两处逐字相同（3271-3272 vs 3373-3374），无需改陈述

-- 4) LocalAuto21.lean:517  deformation_restrict_p21（2 行）
  have he0 : 0 ≤ e := le_of_lt h0.2          -- 旧: := h0.2（Icc 的 0≤e）
  …
  refine ⟨⟨by linarith, he⟩, ?_, hfix⟩        -- 旧: ⟨⟨by linarith, by linarith⟩, …⟩
  -- 其余 `hc v hv r ⟨by linarith [hr.1, hee], by linarith [hr.2, hee]⟩` 原样可过

-- 5) LocalAuto34.lean:2534  DEFORMATION_SMALL_INTERVAL_p34（2 行）
  refine ⟨⟨hc, hd⟩, ?_, hfix⟩                -- 旧: ⟨⟨le_of_lt hc, le_of_lt hd⟩, …⟩
  exact hcont v hv r ⟨lt_of_le_of_lt hac hr.1, lt_of_lt_of_le hr.2 hdb⟩
  -- 旧: ⟨le_trans hac hr.1, le_trans hr.2 hdb⟩
```

`deformationP17`（LA17:2342）是一行别名，自动跟随，无需改（且无消费者，可留作死件）。
`LocalAuto14:3261-3266` 的 docstring 说「若 SF 把冻结陈述（或 `Deformation`）升到开区间，则 `w9` 成为一行消费者」——修复后应顺手改成「SF-99 已落地」，3-6 行文字，无编译影响。

### 为什么 58 个站点零改动（机制）

* `Deformation` 仍是**三合取**，所有 `obtain ⟨h0,hcont,hfix⟩`（6 处）、`h.1`/`h.2.1`/`h.2.2`（LA37:3327/3329 等）、`rw [Deformation]`（LA28:3894）形态不变。
* 所有连续性字段的应用点都是 `r = 0`（把 `h0mem : 0 ∈ Ioo a b` 直接交给期望 `0 ∈ Ioo a b` 的字段，类型逐字一致）或「`r` 带区间成员证明、证明从新目标内部产生」（LA34:2537-2540、LA21:520-532）。**没有一处把 `0 ∈ Icc` 当 Icc 事实往外传**，所以 `Set.Ioo_subset_Icc_self` 一次都用不上（probe 已验证该桥存在，留作应急）。
* 22 个 Prop/陈述站点一律以 `Deformation f V a b` 字面书写（已核 `LocalConcl` 的 21 处 `Icc a b`，无一为 `Deformation` 的展开体），故随定义同步；两个 `_discharged` 线（`:= @ZLZTHIC_p14`、`:= MHAEYJN_p37`）因 **arity 未变**而不断。
* 13 个 k0 构造点全部是 `(-e) e` 对称窗口且已有 `0 < e` 前提；其中 3 个有真证明的（`V3_DEFOR_DEFORMATION_p34:1099`、`WW_DEFOR_DEFORMATION_p31:122`、`V3_DEFOR_DEFORMATION_V5_p28`）字面恰好已覆盖 `-e<0 ∧ 0<e`（`by constructor <;> linarith`、`⟨by linarith, by linarith⟩`、经 p34 同窗口传递）。

---

## ③ 红点清单

### ③.1 `c` 类（端点连续性）：**0 条**

穷举依据（`survey.md §5`）：6 处解构 + 2 处 `.2.1` 直取，连续性应用点全为 `r=0` 或通用 `r`。因此**没有**任何证明依赖 `t=a`/`t=b` 处连续性，改动不会造成「端点处失去可用事实」的缺口。

唯一形似的 `CONS_IMP_CONTINUOUS_ATREAL_p37`（`LocalAuto37:163`，渲染成 `ContinuousWithinAt f (Icc a b)`）不消费 `Deformation`，自带 `∀ t ∈ Icc a b, f t = u` 前提，**与 SF-99 无关**。

### ③.2 构造点红点（2 条，必须改）

| 站点 | 现状 | 失败机理 | 修法 |
|---|---|---|---|
| `LocalAuto21:517` `deformation_restrict_p21` | 有真证明；`he0 : 0 ≤ e := h0.2` 用的是 Icc 的弱结论；首合取证 `0∈Icc` | 新首合取要 `-e'<0 ∧ 0<e'`；`0 ≤ e` 不再够（`hc` 需要 `-e<r` 的严格性来自 `hs`） | 2 行（见上）；`hs` 已足够重新导出 `0<e` |
| `LocalAuto34:2534` `DEFORMATION_SMALL_INTERVAL_p34` | 有真证明；首合取 `le_of_lt`、成员用 `le_trans` | 新首合取要 `c<0 ∧ 0<d`（`hc`/`hd` 直接给）；成员要严格 `a<r ∧ r<b` | 2 行（见上） |

`DEFORMATION_SMALL_INTERVAL_p34` 是**全库唯一的窗口收缩入口**（14 个引用：`LocalConcl:9826/10493` 的 capstone 内联 + `DEFORMATION_*` 链），修它必须与 ROOT 同波。

### ③.3 假陈述红点（修复后自动恢复 / 1 行恢复）

| 站点 | 今日 | 修复后改动 |
|---|---|---|
| `LocalAuto37:4139` `MHAEYJN_CONVEX_LOCAL_FAN_p37` | 假（`(a,b)=(0,1)`，`azimInFan=3.2414>π`） | **0 行**（body sorry） |
| `LocalAuto37:4177` `MHAEYJN_p37` | 假 | **0 行** |
| `LocalAuto14:3370` `zlz_azim_p14` | 假 | **1 行**（转调 `w9`，顺手闭 sorry） |
| `MHAEYJN_prop_p37`(LA37:4156) / `MHAEYJN_prop_p34`(LA34:170) / `MHAEYJN_prop_p28`(LA28:6124) / `MHAEYJN_concl_p31`(LA31:1879) / `MHAEYJN_prop_bridge`(LocalBridge:73) / `MHAEYJN_concl`(LA1:2232) | 各自为假（同一语句的 6 份拷贝） | **各 0 行** |
| `LocalAuto14:4537` `ZLZTHIC_p14`（及 4 份拷贝） | 未见显式反例，但证明路线被 `zlz_azim` 的负侧 `h4` 阻断 | **0 行**（路线解除，真值另证） |
| `MHAEYJNv1_concl_p34`(LA34:133) / `ZLZTHICv1_concl_p34`(LA34:152) | **真**（单侧 `0<t<b` 变体，天然绕开端点） | 0 行 |

### ③.4 唯一的「漏改即语义分裂」红点

`LocalAuto2:300` `deformation_p2` 是**独立复制**的同一 HOL 定义（自己三处 `Icc`），根修**不传播**。若只改 `LocalAuto1:129`，`LocalAuto2:1423` / `LocalAuto6:1432` 会继续携带闭区间语义（两处均 sorry ⇒ 不报错、静默失保真）。**必须同 patch 改。**

---

## ④ 推荐执行序

前置：需要 **DEF-FIX charter**（定义层修复通道）。改动面虽小，但 `LocalAuto1:129` 是 30 个直接 importer / 53 个 Kepler 模块（传递）的 rebuild 触发器。

**W0 · DEF-FIX（单 patch，5 个声明 / ≈9 行）**
1. `LocalAuto1:129`（ROOT） + `LocalAuto2:300`（TWIN-ROOT）—— 一口气改，避免任何中间态。
2. `LocalAuto21:517`、`LocalAuto34:2534`（两个 k1 构造点，2 行各）—— 定义一改它们立刻红，必须先修好才能编译到有意义的 gate。
3. `LocalAuto14:3370`（`zlz_azim_p14` 证明接线，1 行）—— 与 ROOT 同 patch，顺手 `sorry` −1。
4. （可选）`LocalAuto14:3261-3266` docstring 订正；`docs/statement-fix-proposals.md §99` 补记实测站点数 79 / `deforId_p28` 误列订正。

**W0 闸（按依赖序，逐个 `lake build`）**
```
Kepler.Text.LocalAuto1 → Kepler.Text.LocalAuto2 → Kepler.Text.LocalAuto17
→ Kepler.Text.LocalAuto14 → Kepler.Text.LocalAuto18 → Kepler.Text.LocalAuto21
→ Kepler.Text.LocalAuto23 → Kepler.Text.LocalAuto28 → Kepler.Text.LocalAuto31
→ Kepler.Text.LocalAuto34 → Kepler.Text.LocalAuto37 → Kepler.Text.LocalBridge
→ Kepler.Text.LocalConcl
```
`LocalAuto6`（`deformation_p2` 消费者）与 `LocalAuto17` 同层，一并过闸。预判：13 个文件的 a/a+stmt/k0 站点全绿；若某站报错，最可能是「把 `0 ∈ Icc a b` 当 Icc 事实外传」的漏网站点——补 `Set.Ioo_subset_Icc_self h0`（1 token），实测无此类。

**W1 · 全量重编闸**
`lake build`（或至少 `Kepler.Text` + `Kepler.T11Glue` 及其下游）。预期零新 sorry、零新 error；`zlz_azim_p14` 的 own-sorry 计数 **−1**（基线随仓前移，以执行时 `docs/priority-queue.md` 的对表为准；开工时 LA14 = 11，HEAD `9700cf51` 已降至 8）。`#print axioms ZLZTHIC_discharged` / `MHAEYJN_discharged`（`LocalConcl:5317/5347`）应仍只列 `sorryAx`（证明仍是 sorry，但**陈述为真**）。

**W2 · 陈述恢复确认（不写代码，只核）**
- `#check MHAEYJN_CONVEX_LOCAL_FAN_p37` / `#print MHAEYJN_prop_p37`：确认三处 `Set.Icc` → `Set.Ioo`。
- 用 `(a,b)=(0,1)` 的数值反例对 `MHAEYJN_prop_p37` 做一次「不可实例化」抽检：新定义下 `0 ∈ Ioo 0 1` 不可证 ⇒ 反例不再合法。
- 把 LA37 两件剩余的 ~800 行证明缺口（G1-G4，含 `DIJ_AFF_GE_PARTITION` LA6:584 仍 sorry）单独立项；SF-99 只是**必要条件**。

**不要**在本波做的事：把 `_hpin`/`_haff`/`h4` 的 `Icc a b` 改成 `Ioo`（见 ⑤ 末尾的保真差）。

---

## ⑤ 与 SF-99(b)（局部加 `ha/hb`）的对照与建议

### ⑤.1 最小改动集（(b) 若获批）

1. `LocalAuto14:3370` `zlz_azim_p14`：加 `(ha : a < 0) (hb : 0 < b)`，证明 `exact w9_zlz_azim_strict … h3 ha hb h4` —— **与本方案等价地闭掉这 1 个 sorry**。
2. `LocalAuto14:4537` `ZLZTHIC_p14`：加 `ha/hb`（为后续把 `ha/hb` 喂给 `zlz_azim`；本件 body 仍 sorry）。
3. `LocalAuto37:4139` `MHAEYJN_CONVEX_LOCAL_FAN_p37`：加 `_ha/_hb`，转喂 `SUB_LUNAR_DEFORM_LEMMA_p37`（该件**已带** `_ha : a<0` `_hb : 0<b`，`LocalAuto37:2254`）。
4. `LocalAuto37:4177` `MHAEYJN_p37`：加 `_ha/_hb`（保持 `: MHAEYJN_prop_p37` 不变，最省）。
5. **强制连带**：`LocalConcl:5050` `MHAEYJN_discharged`（`:= MHAEYJN_p37` 会因 arity 失配而红）→ 重述 + 补参；若动 `ZLZTHIC_p14` 则 `LocalConcl:2198`（`:= @ZLZTHIC_p14`）同样红；两者又被 `LocalConcl:5719-5720` 的 capstone 元组消费 → 再上一层。
6. `LocalAuto1:2232` `MHAEYJN_concl` 若要保持与 `MHAEYJN_p37` 的逐字对应，也需加 `ha/hb`（否则 `MHAEYJN_discharged` 两侧形状不一致，线得改成显式 `@`+补参）。

⇒ (b) 实际是 **4 条目标 + 2-3 条强制连带 + 1 个元组层**，比宣传的「四处」大。

### ⑤.2 (b) 的遗漏风险（按严重度）

1. **6 份假 Prop 原样留存**：`MHAEYJN_prop_p28`(LA28:6124)、`MHAEYJN_prop_p34`(LA34:170)、`MHAEYJN_concl_p31`(LA31:1879)、`MHAEYJN_prop_bridge`(LocalBridge:73)、`MHAEYJN_concl`(LA1:2232)、`MHAEYJN_prop_p37`(LA37:4156，若按 ⑤.1-4 保留 prop 不动则仍为假语句)。这些是**被当假设消费**的：`NUXCOEA_p28:6162`、`V3_DEFOR_DEFORMATION_CONVEX_LOCAL_FAN_V1_p34:4233/5140`、`IMJXPHR_p34:5215`、`local_annulus_inequality_bridge (hlunar : MHAEYJN_prop_bridge)`。假 Prop 当假设 ⇒ 下游定理**空洞为真**，塔看起来闭合但语义是空的。
2. **既有不变量被破坏**：`LocalAuto37:28-33`、`LocalBridge:68-70/161/199` 明写「p34 / p37 / bridge 三份逐字同 ⇒ defeq 可互换」。只给 p37 加 `ha/hb` 会让 `MHAEYJN_prop_p37` 与 `MHAEYJN_prop_p34`/`bridge` **不再 defeq**，`local_annulus_inequality_bridge` 的 `hlunar` 类型契约失配（当前因 body sorry 不报错，一旦补证即爆）。
3. **孪生同步面是 5 份不是 2 份**：任务书点出 LA34/LA28，实际还有 LA31（`_concl_p31` 两份）、LA1（`_concl` 两份）、LocalBridge。任一漏改即为「同一语句两种真值」。
4. **未来消费者永远拿不到修复**：所有 `(hm : MHAEYJN_prop_*)` 站点继续供应闭区间版本；且 `HAEYJN` 家族的 `_hpin/_haff` 仍是 `Icc`，将来补 LA37 证明时还得再排一次「负侧窗口」的手工 `ha/hb` 穿线。
5. **定义层继续失保真**：往后任何新消费者（例如尚未移植的 `Localization.deformation` 用例）都会**默认**继承 `a ≤ 0 ≤ b` 的弱语义，同族 bug 会复发（SF-98 之外还有 4 个 `ZLZTHIC*` 家族拷贝在用）。

### ⑤.3 建议

**走 (a)。** 理由按权重：
- **成本反直觉地低**：(a) = 5 个声明 / ≈9 行；(b) = 4 个目标 + 2-3 个强制连带 + 元组层 ≈ 8-10 个声明，且两者**闭掉的 sorry 数完全相同**（`zlz_azim_p14` 各 1 个）。
- **唯一性**：只有 (a) 能让 6 份假 Prop 零改动同时转真；(b) 每条都要手改且必然漏。
- **(a) 不动任何 arity** ⇒ 两个 `_discharged` 线、7 个 capstone 内联、38 元组装配全部免改；(b) 至少要动 3 处 arity。
- **可回退**：(a) 是单点定义改动 + 两处 2 行适配，回退即 `git revert` 一个 patch；(b) 是散点陈述改动，回退要逐件对账。
- (a) 的唯一代价是需要 DEF-FIX charter 与一次 53 模块重编；若用户要求「先不动定义层」，再退 (b)，并按 ⑤.1 的 6 条 + 明确记录「5 份假 Prop 为已知债务」。

---

## ⑥ 第三类（需端点连续性）站点：**不存在**；替代编码预案

实测 `c = 0`（③.1）。原因结构性：HOL 的 `continuous atreal` 在 `real_interval (a,b)` 内部逐点给出，而 Lean port 的所有使用点都只取 `t=0` 邻域的连续性来喂 `Metric.continuousAt_iff`/`w5cA3_continuousAt_azim` 一类窗口引理——`0` 永远是内点（新定义保证 `a<0<b`），所以端点从来用不上。

若**将来**出现真需要端点连续性的消费者（例如要把结论推到闭区间 `[a,b]` 上、或在 `t=a` 处算 azim），建议的替代编码（按推荐序）：

1. **加一条独立的端点连续性字段会立刻毁掉「零改动」性质**（三合取变四合取，6 处 `obtain` 全红）。不要这样做。
2. 首选：在需要的文件里把端点需求写成**局部假设**（`ContinuousWithinAt (f v) (Icc a b) r` 或 `∀ v∈V, ContinuousAt (f v) a`），不进 `Deformation`。这与 LA37 既有的 `CONS_IMP_CONTINUOUS_ATREAL_p37`（`ContinuousWithinAt f (Icc a b)`）编码风格一致，已有先例。
3. 次选：新增**派生谓词** `DeformationOn f V s := ∀ v∈V, ∀ r ∈ s, ContinuousAt (f v) r` 并证 `Deformation → DeformationOn f V (Ioo a b)`、`DeformationOn f V (Icc a b) → Deformation`，按需组合；`Deformation` 本体不动。
4. 若真要「闭包化」，正确形状是 `Deformation f V a b ∧ (∀ v ∈ V, ContinuousAt (f v) a) ∧ (∀ v ∈ V, ContinuousAt (f v) b)`——但请作为**独立谓词**（`DeformationClosed`）而不是改 `Deformation`，以免把本次 79 站测绘作废。

同理，⑤ 末尾那三项「与 HOL 不逐字的剩余差」（`_hpin/_haff` 的 `Icc`、`h4` 的 `Icc`、`CONS_IMP_CONTINUOUS_ATREAL` 的 `ContinuousWithinAt (Icc)`）**建议单独立项**：它们都是「Lean 假设更强 ⇒ 定理更弱但为真」，不阻塞 SF-99，改动会把 5 个声明扩到 15+。

---

## 附：本车道的验证边界

- 已做：全库 grep + 逐声明读证 + 逐站「字段期望类型 vs 传入项类型」比对；两条 standalone Lean 探针（`logs/probe.lean`、`logs/probe2.lean`）验证新体形状（`0 ∈ Ioo (-(e0/2)) (e0/2)` 由 `constructor <;> linarith`、`⟨hc,hd⟩`、`⟨lt_of_le_of_lt …⟩`、`Ioo⊆Icc`）与 `Deformation` 三投影，均 EXIT 0；`#print Deformation` 实测确认旧体三处 `Set.Icc`。
- 未做（不可做）：改动后的整库编译。**本车道交付的是测绘与工单，不是补丁**；k0/k1 的判定是类型级推理 + 形状探针，不是编译器结论。
