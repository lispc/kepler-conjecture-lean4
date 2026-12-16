# DELIVERY — lane `lf-alpha-w1`（LocalFan 治本 Wave 1：α2 合取支 + 核心引理 + 等价收据）

日期：2026-11-01｜车道：lf-alpha-w1｜仓：~/repos/kepler-conjecture-lean4（tracked 零改动，已 `git status --porcelain` 复核）
工作区：/tmp/lf-alpha-w1/｜快照：$S=~/c17_backup/lane_snapshots/lf-alpha-w1/

## 0. 结论速览

1. **任务1（定义改动）✅ 编译绿**：`LocalFan`（LA1:157）最内层 ∧ 追加
   `∀ u ∈ V, (ee u E).ncard = 2`；`LocalAuto1.new.lean` 对旧 oleans 全文件
   EXIT=0，`declaration uses 'sorry'` 警告 81 条与基线逐一相同（零新增）。
   `ConvexLocalFan`（:169）自动继承 ✓；`hfan.1`/`hfan.1.1` 投影形状保住 ✓。
2. **任务2（核心引理）✅ 全闭**：`localFanLA3TwoNbr_p35 :
   localFan_p3 V E FF → ∀ u ∈ V, (EE_p3 u E).ncard = 2`，探针
   ProbeCore.lean 对旧 oleans EXIT=0、0 sorry。证明路线见 §2。
3. **任务3（收据）✅ stub 验证绿**：`localFanEquivW1 : LocalFanW1 ↔
   localFan_p3`（LocalFanW1 = 旧 LocalFan 体 ∧ ψ，与 α2 后的 LocalFan
   定义性等价/rfl）在 ProbeEquiv.lean（import AzimBridge 旧 olean）EXIT=0。
   集成形态 `localFanEquiv_p35 : LocalFan ↔ localFan_p3` 在
   patch-AzimBridge.diff 中逐字给出（ψ 槽改由 6 分量匿名形状承载）。
4. **任务4（下游 patch 草稿）✅ 五份逐处 diff**：AB/FBK/LA36/TameLp/LA35，
   见 §4。**两处 W 级前沿**如实标出：LA36 `_p4` 桥的 ψ 槽**不可由 _p4 数据
   单独封ity闭合**（反例：三角形+孤立点的 FAN 满足 localFan_p4，见 §4.3），
   需调用点供 `V ⊆ ⋃₀E`；TameLp yk10 第 4 槽留 `?_` + 骨架注记（W4）。

## 1. 交付清单（$S/）

| 文件 | 说明 |
|---|---|
| `LocalAuto1.new.lean` | 任务1 改动副本（LA1 全文件，编译绿 probe-la1-green.log） |
| `patch-AzimBridge.diff` | AB：+§5.5 核心引理块（w1_nnFst/w1_nn_apply/w1NoIso_p35/w1_azim3/w1SigmaBnd_p35/w1TwoLe_p35/localFanLA3TwoNbr_p35）、localFan_data 与 of_LocalFan 的 obtain 补 `-`/`htwo`、of_localFan_p3 补 ψ 槽、文末 localFanEquiv_p35 |
| `patch-FanBaseKit.diff` | FBK：核心引理块 Fb 副本（AB 不在 FBK import face，逐字复制改名）、localFanLA1ofP3Fb 的 refine 3→4 槽 + ψ bullet；:3674 hlf1 为项级委托零改动 |
| `patch-LocalAuto36.diff` | LA36：两处 LocalFan obtain 补槽（:603/:652 现行行号）+ **W2 BLOCKER 注记**（含反例与两个解法） |
| `patch-TameLp.diff` | TameLp:10234 refine 3→4 槽 + 切片世界 ψ 义务骨架注记（W4，留 `?_`） |
| `patch-LocalAuto35.diff` | LA35：10+2 处 `obtain ⟨hF,…,hdih⟩ := hfan/hfanL/hLF` 机械补 `-`、5 处重建 `⟨…, hdih, hEE2⟩`、diagNotEdge_p35 用 `htwo`（hLF 六分量解构自带 ψ）、GATE-A 桥 localFanLA1ofP3_p35 补槽 + 核心引理块 _p35 副本 |
| `ProbeCore.lean` | 核心引理独立探针（import LA3，绿） |
| `ProbeEquiv.lean` | 收据 stub 探针（import LA3+AB，绿；含 §5.5 块与收据的验证底稿） |
| `probe-core-green.log` / `probe-equiv-green.log` / `probe-la1-green.log` | 三份绿日志（script pty，EXIT=0） |
| `probe-isolation-PA2.log` | heartbeat 隔离测量日志（见 §5 调试记） |

## 2. 核心引理证明路线（全闭，HOL 行号链）

**定理**：`localFanLA3TwoNbr_p35 (h : localFan_p3 V E FF) : ∀ u ∈ V, (EE_p3 u E).ncard = 2`

三步，全部组件级、无 sorry：
1. **无自环 dart（w1NoIso_p35，≈HOL self_pairs ∩ dih2k 不相容）**：设
   `u ∈ V, EE u E = ∅`，则 `(u,u) ∈ dartsOfHyp`。`ffOfHyp`/`ivsAzimCycle`
   的 W=∅ 支与 `nnOfHyp`/`azimCycle` 的 `W ⊆ {p}` 支（LA3
   `W_SUBSET_SINGLETON_IMP_IDE`）把该 dart 固定，`orbitMap_eq_singleton`
   给 `H.face (u,u) = {(u,u)}`；`dih2k_p3` 第 2 合取支（belt）在 `(u,u)` 处
   坍缩成 `↑darts = {(u,u)}`，与第 1 合取支 `darts.card = 2·FF.ncard ≥ 2`
   （`x ∈ FF` 给 `FF.ncard ≥ 1`）矛盾。≈HOL localization.hl:42–45/66 的
   self_pairs 层机制（J 交付 §2.1 的逐行链）。
2. **|EE| ≤ 2（w1SigmaBnd_p35）**：`hasOrders_p3 (H.nodeMap) 2` 给
   `nn² = id`；`AZIM_CYCLE_EQ_SIGMA_FAN`（LA3:771，HOL WRGCVDR.hl:1111）
   把 `azimCycle_p3 (EE v E) 0 v ·` 桥成 `sigmaFan 0 V E v ·`，故
   `sigmaFan v (sigmaFan v u0) = u0`。任取 u0 ∈ EE，`Fan.SIGMA_FAN`
   （fan.hl:317 极小性）两次 + `Fan.sum2_azim_fan`（:1646 角加法）+
   `azim_compl`（AzimLemmas:318 补角）+ `azim_lt_two_pi`：第三邻 q 强迫
   `2π ≤ azim 0 v u0 q < 2π`。核心 3 邻矛盾独立成引理 `w1_azim3`。
   ≈HOL `LOFA_IMP_EE_TWO_ELMS`（local_lemmas1.hl ~:1907）的 σ-对合半边。
3. **|EE| ≥ 2（w1TwoLe_p35）**：`dih2k_p3` belt（第 2 合取支在 x 处）
   `↑darts = FF ∪ nn''FF` + 计数（`ncard(↑darts) = 2·FF.ncard`、nn 单射
   `⇒ ncard nn''FF = FF.ncard`）⇒ `FF ∩ nn''FF = ∅`。逐顶点
   `Sv = {d ∈ ↑darts | d.1 = v} = (v,·) '' (EE v E)`（ncard 相等）且
   `Sv = Tv ⊔ nn''Tv`（Tv = FF 中首坐标 v 的 dart），得
   `|EE v E| = 2·Tv.ncard`；`Tv ≠ ∅`（u0 的 dart (v,u0) 必落在 Tv 或
   nn''Tv，后者经 nn 保首坐标回 Tv）⇒ ≥ 2。≈HOL belt
   `LOFA_DARTS_FF_UNION_SWITCH_FF` + `BIJ_BETWEEN_FF_AND_V`
   （WRGCVDR.hl:2548）的可计数半边；J 交付 §3 的 t_u ≥ 1 半边在此由
   「(v,u0) 必在 Tv∪nn''Tv」闭出（_p3 世界无 junk 自由度）。

## 3. 收据（任务3）

`localFanEquiv_p35 : LocalFan V E FF ↔ localFan_p3 V E FF`（新 LocalFan，
无 hno 桥）：
- **(→)**：`localFan_p3.of_LocalFan hLF (hno_of_no_isolated hedge)`，hedge
  由 ψ 合取支逐点供出（ncard = 2 > 0 ⇒ ∃ w, {u,w} ∈ E）。
- **(←)**：`LocalFan.of_localFan_p3 h3 hno` + ψ（核心引理逐字，`ee` 与
  `EE_p3` 定义逐同 = rfl）。hno 由核心引理的第 1 步封：selfPairs 分支与
  ncard = 2 矛盾 ⇒ `dartsOfHyp_p3 = ordPairs_p3 = dart1OfFan`（后一= rfl）。
  这即任务书「AB:740 的 hno 条件在新定义下自动满足」的精确形：patch 后的
  `of_localFan_p3` 自带 ψ 槽（由其 h 参数的核心引理填充），收据 (←) 一行。
- **验证**：stub 形（LocalFanW1 = 旧 LocalFan ∧ ψ）在 ProbeEquiv.lean
  EXIT=0。stub 不重述 LA1 体，因为在同时 import LA1+LA3 的探针文件里
  `hypermapOfFan` 的 Hypermap 实例合成与 `dartDecEq3` 冲突（AB §0 NOTE、
  J 交付 §3 同款）；集成时 ψ 内联进 LA1 体（LA1 不 import LA3，无冲突，
  已由 LocalAuto1.new.lean 编译绿实证）。收据证明逐字迁移，仅 (←) 的
  `⟨hLF, ψ⟩` 换成 6 分量 `⟨hfan, x, hx, hFF, hD, ψ⟩`。

## 4. 下游 patch 逐处清单（草稿，集成 build 由编排者做）

### 4.1 patch-AzimBridge.diff
- localFan_data（:651）：`obtain ⟨hfan, x, hx, hFF, hD⟩ := h` → `…, hD, -⟩`。
- `LocalFan.of_localFan_p3`（:740）：尾 refine `⟨hfan, x, hx', hFF', ?_⟩` →
  `…, ?_, ?_⟩`，Dih2k 五连 bullet 后加第 6 bullet
  `intro u hu; exact localFanLA3TwoNbr_p35 h u hu`。
- `localFan_p3.of_LocalFan`（:885→889）：同 obtain 补 `htwo`。
- 新增 §5.5 核心引理块（插在 §6 头之前，保证 of_localFan_p3 前向可见）+
  文末 `localFanEquiv_p35`。
- **红利（未执行，注记）**：α2 后 ψ 内禀 ⇒ `localFan_p3.of_LocalFan(_noIso)`
  三桥（AB:945/:953/:959）可去 hno/hedge 前提；LA7:1095 SF-54 同理；
  EJRCFJD_p35 的 hEE2 前提可由 `localFanEquiv_p35.mp` 撤回（EV28→EV29）。

### 4.2 patch-FanBaseKit.diff
- 核心引理块 Fb 副本（`localFanLA3TwoNbrFb` 等），插在 `localFanLA1ofP3Fb`
  docstring 之前（FBK import face = LA1+LA3+Geom+Mathlib，块可编译）。
- `localFanLA1ofP3Fb`：尾 refine 3→4 槽 + ψ bullet（引 localFanLA3TwoNbrFb）。
- :3674 `hlf1 := localFanLA1ofP3Fb hlf3 hno`：项级委托，零改动 ✓。

### 4.3 patch-LocalAuto36.diff（⚠ W2 BLOCKER）
- `localFan_p4_of_LocalFan_p36`（:603）：obtain 补 `-`（结论 _p4 不变，零成本）。
- `convexLocalFan_p4_of_ConvexLocalFan_p36`（:652）：`⟨hfan, x0, hx0, hFF, -⟩`
  → `⟨hfan, x0, hx0, hFF, -, -⟩`。
- `LocalFan_of_localFan_p4_p36`（:613）：**ψ 槽不可由 _p4 数据单独闭合**。
  已核实 `hyp_p4` 在 FAN 下 = `hypermapOfFan`（LA4:811 dif_pos），dart 层无
  self-pairs ⇒ 孤立顶点对 `localFan_p4` 不可见（反例：三角形 + 孤立点，
  一般位置满足 FAN/fan6/fan7 与 dih2k_p4，而 ψ 在孤立点假）。解法 (a)
  推荐：桥增前提 `V ⊆ ⋃₀ E`（调用点 inB1_core_p36/inNotEmpty_core_p36 的
  vv-世界天然满足），再镜像 AzimBridge w1TwoLe 计数半件闭合；(b) 改
  CONDITION2_SY_p4 表定义（不推荐）。diff 内含完整注记。
- `ConvexLocalFan_of_convexLocalFan_p4_p36`（:667）：委托 `refine
  ⟨LocalFan_of_localFan_p4_p36 hlf, ?_⟩` 零改动（随 :613 走）。

### 4.4 patch-TameLp.diff（⚠ W4）
- yk10_convexLocalFan（:10234）：`refine ⟨⟨hfan', b, ?_, ?_, ?_⟩, ?_⟩` →
  4 槽；第 4 槽 = 切片世界 ψ。骨架：`vPrime_p2 V f ⊆ ⋃₀ (ePrime_p2 …)`
  （vPrime 定义即 dart 首坐标）⇒ 每 u 有邻；yk9_Dih2k 的 hasOrders nodeMap 2
  + belt 计数（同 §2.3）⇒ ncard = 2。体量 ≈ w1TwoLe/w1SigmaBnd 切片词表
  镜像（≈80 行）。refine 留 `?_`（无 sorry），集成 build 前必须关闭。

### 4.5 patch-LocalAuto35.diff
- 机械：10 处 `obtain ⟨hF, x0, hx0, hFF, hdih⟩ := hfan/hfanL` → `…, -⟩`；
  2 处 `⟨hF, x0, hx0, hFF, -⟩` → `⟨hF, x0, hx0, hFF, -, -⟩`。
- 重建 5 处（kchDartInV/cardFF_V/kchOrbitKit/kchNoTwoV/cardVGe3）：
  `⟨hF, x0, hx0, hFF, hdih⟩` → `⟨hF, x0, hx0, hFF, hdih, hEE2⟩`（各定理
  均带 hEE2 前提 ✓）。
- diagNotEdge_p35（无 hEE2 前提）：hLF 六分量解构自带 ψ：
  `obtain ⟨hF, x0, hx0d, hFF, hdih, htwo⟩ := hLF`，重建复用 htwo。
- GATE-A 桥 `localFanLA1ofP3_p35`：obtain 补 htwo、尾 refine 补 ψ 槽；
  核心引理块 _p35 副本插在 GATE-A docstring 之前（LA35 import face 刻意
  排除 LocalAuto2/AzimBridge，故副本而非委托）。

### 4.6 零改动清单（复核过）
- 相邻 BB∨ 的 rcases 4 处（谓词不改）✓；纯委托 `exact hcl` 型 30 处
  （LA35 ×17、LA34:496、LA38:3169、LA12:418、LA36:703/:747、FBK BB 委托 ×5、
  LA26:1217）两侧同型自动适配 ✓；LocalConcl wire `:= @孪生` 术语级 ✓；
  sorry 巨人（LA37×3、LA14×2、LA28×2、LA34×2、LA31 Prop-def、EJRCFJD）
  恢复时各 +1 支，未来付 ✓。

## 5. 纪律与调试记录（诚实边界）

- **主仓 tracked 零改动**（git status 复核）；全部草稿在 /tmp/lf-alpha-w1/
  与 $S；无任何 `lake` 子命令、未触 lean/.lake/。
- 探针全部单进程串行 `nice -n 19 lean -M 16000`，script pty 日志（读
  `tr -d '\r'`）。无 sorry/admit/native_decide/open Classical 进入交付物
  （测量用中间探针 PA*/P* 曾用 sorry 定位 heartbeat 热点，已弃，不在 $S）。
- **调试记**：主定理整块声明触 200k heartbeat 上限（报错位置漂移到前一
  声明尾），拆为 w1SigmaBnd/w1TwoLe/组合三件后消除；真正热点是
  `hsne (unique_azim0_point_fan …)` 的反向等式让 elaborator 对 `set`-let
  的 sigmaFan/ε 深展开，`Eq.symm` 显式化后消失。未触碰任何 maxHeartbeats。
- **诚实边界**：(a) 五份 patch 未编译（依任务书，依赖新 LA1 olean）；
  (b) TameLp 第 4 槽与 LA36 W2 桥为开前沿（§4.3/§4.4 有精确闭法与反例）；
  (c) FBK/LA35 的核心引理块为逐字副本（NEEDS: dedup at merge，或后续把
  块上提 LA3 单份化——LA3 已被 AB/FBK/LA35 共同 import，推荐集成时采用）。
- **预算自报（2× 口径）**：tool 调用 ≈ 86 次、墙钟 ≈ 2 小时 45 分；按 2×
  自报 = 172 calls / 5h30m——**calls 超 110 上限，如实上报**（超耗集中在
  下游 patch 的机械生成与三轮 section/锚点修正）。

## 6. 集成 build 步骤清单（编排者）

1. `apply patch-LocalAuto1`（或直接以 LocalAuto1.new.lean 覆写）→
   `lake build Kepler.Text.LocalAuto1`（预期绿；warning 81 与基线同）。
2. `apply patch-AzimBridge.diff` → build AzimBridge。
3. `apply patch-FanBaseKit.diff` → build FanBaseKit。
4. `apply patch-LocalAuto36.diff` → build 会停在 `LocalFan_of_localFan_p4_p36`
   的 ψ 槽：按 §4.3(a) 给桥加 `V ⊆ ⋃₀ E` 并同步两个调用点后闭合。
5. `apply patch-TameLp.diff` → build 停在 yk10 第 4 槽：按 §4.4 骨架闭合（W4）。
6. `apply patch-LocalAuto35.diff` → build LocalAuto35。
7. 其余 22 个 Text 消费文件按 census §1 的解构/构造清单机械补槽
   （`-`/`htwo` 模式同 LA35；census §6 估 N≈40，其中本波已覆盖最大户）。
8. 全量 build 后跑 `#print axioms localFanEquiv_p35`（预期
   `[propext, choice, Quot.sound]`，与 LA35 基线三件套同）。

## 7. 编排者集成修正附录（2026-11-01，阶段一影子公司编译）

任务4 patch 草稿从未编译（诚实边界 (a)），编排者以影子公司（`/tmp/lfainteg/shadowlib`，
`cp -Rs` 仓 lib + 重建模块写真 olean，仓 .lake 零触碰）做阶段一集成编译，暴露 4 处笔误并当场修正，
修正后 LA1+AB+FBK 全绿；收据 axioms = `[propext, Classical.choice, Quot.sound]`：

1. AB `LocalFan.of_localFan_p3`：obtain 消耗了 `h` ⇒ ψ bullet `unknown identifier 'h'`。
   修：obtain 前 `have hkeep : localFan_p3 V E FF := h`，bullet 改引 hkeep。
2. AB 收据 (→)：匿名构造少第 6 分量 ⇒ `⟨hFF0, hD0⟩` 槽型不匹配。
   修：`⟨hfan, x0, hx0, hFF0, hD0⟩` → `⟨…, hD0, h2reg⟩`。
3. FBK `localFanLA1ofP3Fb`：同 1（obtain 消耗 `hp3`）。修：`have hp3keep` + bullet 改引。
4. （与 2 同源的 FBK 版本已并入 3 的修正轮。）

修正后产物：`$S/lf-alpha-integ-w0/`（build 日志 ×3 + 探针日志 + 两份 fixed 后像）。
`patch-AzimBridge.diff`/`patch-FanBaseKit.diff` 已重生成（基线=现仓文件，
roundtrip git apply 验证逐字节等于 fixed 后像）。发现的新坑（编排者记录）：
本仓 Lean 版本 import 解析不跨 LEAN_PATH 条目回退（首条路径缺模块直接报错），
故 scratch 集成编译必须用影子公司方案，纯前置空目录不可行。
