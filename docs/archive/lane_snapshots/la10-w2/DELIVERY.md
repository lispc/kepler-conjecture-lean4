# la10-w2 DELIVERY

## 一句话结论

LA10 章（`lean/Kepler/Text/LocalAuto10.lean`）的裸 `sorry` 由 **12 → 3**：本波真证 **9 件**，全部 `#print axioms` 恰为 `[propext, Classical.choice, Quot.sound]`；其中包含两个指定优先件（`LOCALIZE_PRESERVE_FACE`、以及整条 fan-quantity 链 `IN_FF_FACE_MAP_IDE → INVERSE_FACE_EQ_INV_FACE_LOCALLIZED → IN_FF_IMP_AZIM_CYCLE_EQ → CARD_E_GT1_EQ_CARD_E_PRIME → AZIM_IN_FAN_EQ_IZIM_E_PRIME / EE_FST_Y_EQ_SET_SET_SNDY → WEDGE_IN_FAN_EQ_WITH_E_PRIME`）与无上游依赖的纯 hypermap 大件 `DIH2K_FACE_SIMPLIZED`。**`LVDUCXU` 未闭**：其依赖已按实测由 9 件收窄到 **2 件**（`FF_DISJOINT_ITS_IMAGE_CARD_EQ` + `DIH_K_HYP_E_PRIME`），剩余为 face/node 不交的几何核心。LA10 仍**不在 lake import 图**（无 importer、`LocalConcl` 不 import），本波产物仍是休眠 kit。

## 开工/收工基准

- 开工 HEAD：`f86aaac7`（`git rev-parse HEAD` 实测；工作树仅 `lean/Kepler/Text/LocalAuto3.lean` 有车外未提交改动）。
- 收工 HEAD：`8234114a`（复核链：`f86aaac7` → `1de7a0ba`（la3-identify-w1 落库: LA3 三件闭）→ `8234114a`（LA34 W10 落库）；三次复核 LA10 均无 diff）。
- `git diff f86aaac7..8234114a -- lean/Kepler/Text/LocalAuto10.lean` **为空**：LA10 未被飞行车道触碰。
- kit base = 开工 HEAD `f86aaac7`；收工 `git apply --check` 于 `1de7a0ba` 通过，并在最终 HEAD `8234114a` 复核通过（`logs/apply_check.log`：`APPLY_CHECK_OK at HEAD=8234114a…`）。
- LA3 侧：本波消费 LA3 三件新闭件（`IDENTIFY_AZIM_CYCLE` / `IMP_FAN_V_PRIME_E_PRIME` / `ELMS_OF_HYPERMAP_HYP`）。开工时 `.lake` 中的 `LocalAuto3.olean`（03:04:48，新于源文件 03:04:01）已含闭件；实测三条 `#print axioms` 均恰三条（`logs/` 见 `CheckLA3` 输出，见 Evidence.md §1）。`1de7a0ba` 落库后 LA3 源与 olean 一致。

## 闭件表（9 件，statement 逐字冻结）

| # | 件 | 原 decl 行 | HOL 锚 | `#print axioms` | 证明要点 |
|---|---|---|---|---|---|
| 1 | `IN_FF_FACE_MAP_IDE` | :478 | LVDUCXU.hl:191 | `[propext, Classical.choice, Quot.sound]` | 两侧 faceMap 展开为 `ff_of_hyp`（`(c, ivs…)`）；`ivs` 经 `IVS_AZIM_EQ_INVERSE_SIGMA_FAN` 化为 `inverse1SigmaFan`；`t := σ_full⁻¹ a` 的 `(c,t)` 由面轨道闭包落回 FF，`t`/`a` 同入受限邻集，嵌套邻集 σ 一致（`SIGMA_FAN` 极小性互夹 + `unique_azim_point_fan`），再用受限侧 `mono_sigma_fan` 唯一前驱收口。self-pair 分支两侧邻集空，`IVS_AZIM_EMPTY_IDE`。 |
| 2 | `LOCALIZE_PRESERVE_FACE` | :486 | LVDUCXU.hl:460 | 同上 | 抽象轨道延拓（新 private `lvd_orbit_ext_of_agree`）：`ff`-轨道 FF 上 faceMap 逐点一致（#1）+ FF 对 H2.faceMap 封闭 ⟹ 两 faceMap 轨道相等。 |
| 3 | `INVERSE_FACE_EQ_INV_FACE_LOCALLIZED` | :495 | LVDUCXU.hl:585 | 同上 | `z := H1.faceMap.symm y ∈ FF`（`faceMap_symm_mem_face`）；#1 给 `H2.faceMap z = H1.faceMap z = y`，故 `H2.faceMap.symm y = z`。 |
| 4 | `IN_FF_IMP_AZIM_CYCLE_EQ` | :504 | LVDUCXU.hl:672 | 同上 | `edge ∘ node = faceMap⁻¹`（`ED_MA_O_NO_MA_EQ_INV_FA`）+ #3 给出 `(edge∘node) y` 两侧相等；`ee_of_hyp` 展开后比较第一分量即得 `azimCycle` 相等。 |
| 5 | `CARD_E_GT1_EQ_CARD_E_PRIME` | :570 | LVDUCXU.hl:743 | 同上 | (→) `¬(EE ⊆ {b})` 时 `σ := azimCycle(EE a E)… ≠ b` 且 #4 给出 `σ = azimCycle(EE a E')…`，配 `b ∈ EE a E'` 得二元子集 `{b,σ}`，`ncard_pair` + 单调性；(←) `E' ⊆ E` 的 ncard 单调。 |
| 6 | `AZIM_IN_FAN_EQ_IZIM_E_PRIME` | :579 | LVDUCXU.hl:897 | 同上 | 定义展开 + #5 的 `1 < ncard` 传递 + #4 的第一分量等式。 |
| 7 | `EE_FST_Y_EQ_SET_SET_SNDY` | :588 | LVDUCXU.hl:956/1041 | 同上 | (→) 单点 + 受限 ⊆ 全；(←) 反证 `¬(EE ⊆ {b})`，`AZIM_CYCLE_PROPERTIES` 给 `σ ≠ b`，与 `W_SUBSET_SINGLETON_IMP_IDE`（受限单点）+ #4 矛盾；self-pair 分支两侧皆空。 |
| 8 | `WEDGE_IN_FAN_EQ_WITH_E_PRIME` | :597 | LVDUCXU.hl:1121 | 同上 | `wedge_in_fan_ge/gt` 逐分支展开：`1 < ncard` 用 #5、单点分支用 #7、azimCycle 用 #4。 |
| 9 | `DIH2K_FACE_SIMPLIZED` | :833 | LVDUCXU.hl:1838 | 同上 | (→) `darts.card = 2·k`（`ncard_union_eq` + 单射像）；全 dart 的 cover 用 `f = n∘e`、`f⁻¹ = e∘n`（由 `e²=n²=1`）得 `f(n z) = n(f⁻¹ z)` 的迭代恒等式，从而 `face(n z) = n '' face x`；`hasOrders faceMap k` = 全局 `faceMap^[k] = id`（`FACE_CYCLE_CARD` + 上述轨道等式）与极小性（`ITER_CYCLIC_ORBIT` + ncard 上界）；`hasOrders nodeMap 2` 由 `SIMPLE_FACE_DISJOINT_NODE_MAP_2`。(←) 不交性由 `ncard_union_add_ncard_inter` 与 `card = 2k` 夹出。 |

新增 **7 个 private helper**（无外部消费者，不改变公开面）：
`lvd_orbit_subset_of_closed` / `lvd_pow_agree` / `lvd_orbit_ext_of_agree` / `lvd_sigma_agree` /
`lvd_hypCarrier`（`ELMS_OF_HYPERMAP_HYP` 的分量投影）/ `lvd_fan_vPrime_ePrime`（局部化 FAN 的规范载体）/
`lvd_azimCycle_fst`（#4 的第一分量形式）。

## LA10 逐条状态表（12 件裸 sorry 全量；12 → 9 CLOSED / 3 OPEN）

状态说明：**CLOSED** = 本波真证且 axioms 恰三条；**OPEN** = 仍 `sorry`。

| # | 件 | 原行 | 状态 | 依赖/说明 |
|---|---|---|---|---|
| 1 | `IN_FF_FACE_MAP_IDE` | :478 | **CLOSED** | 本波 #1。 |
| 2 | `LOCALIZE_PRESERVE_FACE` | :486 | **CLOSED** | 本波 #2（指定优先件）。 |
| 3 | `INVERSE_FACE_EQ_INV_FACE_LOCALLIZED` | :495 | **CLOSED** | 本波 #3。 |
| 4 | `IN_FF_IMP_AZIM_CYCLE_EQ` | :504 | **CLOSED** | 本波 #4。 |
| 5 | `CARD_E_GT1_EQ_CARD_E_PRIME` | :570 | **CLOSED** | 本波 #5。 |
| 6 | `AZIM_IN_FAN_EQ_IZIM_E_PRIME` | :579 | **CLOSED** | 本波 #6。 |
| 7 | `EE_FST_Y_EQ_SET_SET_SNDY` | :588 | **CLOSED** | 本波 #7。 |
| 8 | `WEDGE_IN_FAN_EQ_WITH_E_PRIME` | :597 | **CLOSED** | 本波 #8。 |
| 9 | `CARD_FF_GT1_FF_SUBSET` | :643 | CLOSED（la10-sweep-w1） | 落库于 `3403d723`。 |
| 10 | `DARTS_E_PRIME_GT1_SWITCH` | :651 | CLOSED（la10-sweep-w1） | 同上。 |
| 11 | `FAN_FACE_GT1_IMAGE_EE_OF_HYP` | :661 | CLOSED（la10-sweep-w1） | 同上。 |
| 12 | `CARD_GT1_EE_OF_HYP_E_PRIME_EQ` | :671 | CLOSED（la10-sweep-w1） | 同上。 |
| 13 | `FF_DISJOINT_ITS_IMAGE_CARD_EQ` | :750 | **OPEN** | 唯一剩余几何核心：`FF ∩ nodeMap '' FF = ∅` + 像的 ncard 等式。已实测：`ncard` 等式由 `nodeMap` 单射直接可得；不交性需证 `nodeMap` 在 FF 上无不动点（见 §风险 4 的路线与卡点）。 |
| 14 | `SIMPLE_FACE_DISJOINT_NODE_MAP_2` | :693 | CLOSED（la10-sweep-w1） | 同上。 |
| 15 | `DIH2K_FACE_SIMPLIZED` | :833 | **CLOSED** | 本波 #9（无上游 sorry 依赖）。 |
| 16 | `DIH_K_HYP_E_PRIME` | :841 | **OPEN** | 纯装配：`DIH2K_FACE_SIMPLIZED`（✓ 本波）+ `FF_DISJOINT_ITS_IMAGE_CARD_EQ`（OPEN）+ `LOCALIZE_PRESERVE_FACE`（✓）+ `FAN_FACE_GT1_IMAGE_EE_OF_HYP`（✓）+ `IMP_FAN_V_PRIME_E_PRIME`（LA3 ✓）。 |
| 17 | `LVDUCXU` | :854 | **OPEN** | 见下「LVDUCXU 依赖实测」。 |

## LVDUCXU 依赖实测（本波收窄：9 → 2 件上游）

`LVDUCXU` 三合取逐项：

1. `FF = H2.face x` ← **`LOCALIZE_PRESERVE_FACE`（✓ 本波）**。
2. `∀ y ∈ FF, azimInFan/wedgeGe/wedgeGt 一致` ← **`AZIM_IN_FAN_EQ_IZIM_E_PRIME`（✓）+ `WEDGE_IN_FAN_EQ_WITH_E_PRIME`（✓）**。
3. `2 < ncard FF ∧ H2.Simple → localFan_p3 V' E' FF`：
   - `darts/edge/node/face` 四分量 = `H2` 的 `IsHypOn_p10`（✓ 直接）；
   - `FAN v V' E'` ← `IMP_FAN_V_PRIME_E_PRIME`（LA3 ✓，witness 用 `lvd_hypCarrier`）；
   - `∃ x ∈ H2.darts, FF = H2.face x` ← 合取 1 + `IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME`（✓）；
   - `dih2k_p3 H2 (ncard FF)` ← **`DIH_K_HYP_E_PRIME`（OPEN）**。

`DIH_K_HYP_E_PRIME` ← `DIH2K_FACE_SIMPLIZED`（✓ 本波）+ **`FF_DISJOINT_ITS_IMAGE_CARD_EQ`（OPEN）**。

**结论**：`LVDUCXU` 的剩余上游 = `FF_DISJOINT_ITS_IMAGE_CARD_EQ` → `DIH_K_HYP_E_PRIME` → `LVDUCXU`（2 件上游 + 本体，共 3 件）。其余 8 件（含本波 9 件中的 8 件与 la10-sweep 的 4 件）均已就位。

## LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN` 缺口更新

HAFL 本体仍在 `lean/Kepler/Text/LocalAuto6.lean:2795`（sorry :2803）。w7/w8 记档的 5 件上游封锁现况：

| 上游件 | 状态 |
|---|---|
| LA10 `LVDUCXU`（:854） | **OPEN**（唯一剩余） |
| LA10 `LOCALIZE_PRESERVE_FACE`（:486） | **CLOSED（本波）** |
| LA10 `DARTS_E_PRIME_GT1_SWITCH`（:651） | CLOSED（la10-sweep-w1） |
| LA3 `IMP_FAN_V_PRIME_E_PRIME`（:1763） | CLOSED（la3-identify-w1，已落库 `1de7a0ba`） |
| LA3 `ELMS_OF_HYPERMAP_HYP`（:1306） | CLOSED（la3-identify-w1，已落库） |

**5 件中已闭 4 件，余 1 件（`LVDUCXU`）**。

### `_p2` ↔ `_p3` 桥（记录，不擅自造）

1. LA6 的 HAFL 陈述在 **`_p2` kit** 上（`localFan_p2`、`IsHyp_p2`、`vPrime_p2`/`ePrime_p2`、`rhoNode1_p2`）；本波与 la3-identify 的闭件均为 **`_p3`**（LA10 侧是 `_p10` over `_p3`）。
2. `grep` 实测：LocalAuto2 **没有** `IMP_FAN_V_PRIME_E_PRIME_p2` / `ELMS_OF_HYPERMAP_HYP_p2` 的对应闭件；LocalAuto2 自身仍有 31 处 sorry。`AzimBridge` 只桥 `_p3`/`_p4`。
3. 已证的好消息：LocalAuto2 有**已证**的 `IDENTIFY_AZIM_CYCLE_p2`（与本波消费的 LA3 `_p3` 版同骨架）。
4. 因此 LA6 要消费本波 LA10 闭件，仍需 **p2↔p3 桥**（或在 LA2 车道补 `_p2` 双子）；本波按纪律**只记录、不施工**。
5. 另：LA6 不 import LA10，即使 `LVDUCXU` 闭了也需接线（见下）。

## 接线/合并决策清单（LA10 休眠 kit）

1. **导入图现状**：`grep -rn "import Kepler.Text.LocalAuto10" lean/` **零命中**；`LocalConcl.lean` 无 `LocalAuto10`；`.lake/build/lib/lean/Kepler/Text/LocalAuto10.olean` 存在（02:45 由合并构建产生）但无 importer。→ 本波 9 件对 `Kepler` 构建零影响。
2. **接入选项**：(a) 在 `LocalConcl`/root 加 `import Kepler.Text.LocalAuto10`；(b) 保持休眠 kit、仅在需要时点用。若选 (a)，须评估剩余 3 件 `sorryAx` 的传播（`FF_DISJOINT`、`DIH_K_HYP_E_PRIME`、`LVDUCXU`）。
3. **建议接入顺序**：先闭 `FF_DISJOINT_ITS_IMAGE_CARD_EQ`（唯一几何核心），再闭 `DIH_K_HYP_E_PRIME` + `LVDUCXU`（纯装配），然后才接线；否则 `LVDUCXU` 的 `sorryAx` 会经 `HAFL` 路径外溢。
4. **需 dedup 的定义**（merge 时）：`IsHypOn_p10` vs LocalAuto2 `IsHyp_p2`；`BIJ_p10`；本波 `lvd_hypCarrier` 与 LA3 `ELMS_OF_HYPERMAP_HYP` 的载体构造重复（后者是公开件，建议保留 LA3 侧、把 LA10 侧 helper 降为 private 引用）。
5. **LA6 消费路径**：LA6 → 需 (i) p2↔p3 桥，(ii) import LA10，(iii) `LVDUCXU` 闭合。三者缺一不可。
6. **LA3 依赖**：LA10 import LA3（:55）；LA3 已在 `1de7a0ba` 落库三件闭件，本波消费的 olean 已实测为闭件版（axioms 三条）。

## kit 删除面核对

- kit：`Work.lean` = `LA10/LocalAuto10.lean`（与 `/tmp/la10-w2/LA10/LocalAuto10.lean` 逐字节一致）。
- patch：`kit.diff`（`diff -u --label a/lean/Kepler/Text/LocalAuto10.lean --label b/…` 生成，`git apply --check` 于 `8234114a` 通过）。
- **删除面：9 个 hunk，删除行恰 18 行** = 9 条被闭件的 `sorry` 行 + 9 条 statement 末行（`:=` 改 `:= by`，纯语法）。**无注释删除、无 statement 文本改动、无新 sorry**。
- statement 冻结校验：`verify.py`（decl 到首个 `:=` 的词法规范化比较）→ 9 件 `statement_identical=True`，`ALL_STATEMENTS_FROZEN`，`NO_SORRY_IN_CLOSED_DECLS`。
- sorry 计账：原文件 `:= sorry` = 12 / 裸 `sorry` 行 = 12 / `\bsorry\b` token = 14（含头注释 2 处）；kit = 3 / 3 / 5。**12 → 3，无 sorry 搬移**。
- 编译：`cd lean && nice -n 19 lake env lean /tmp/la10-w2/LA10/LocalAuto10.lean` → **exit 0**（7.1s）；仅 3 条 `declaration uses 'sorry'` warning（余 3 件）+ 既存 linter warning（`CARD_GT1_EE_OF_HYP_E_PRIME_EQ` 的 `h2`/`hcard` 未用，statement 冻结保留）。日志 `logs/build_final.log`。
- axioms：`logs/axioms_final.log` 九行均 `depends on axioms: [propext, Classical.choice, Quot.sound]`（由 `logs/AxiomsCheck.lean` = kit + 9 条 `#print axioms` 编译得到，0 error）。
- apply-check：`git apply --check kit.diff` 于 HEAD `8234114a` 通过（`logs/apply_check.log`）。

## 预算自报

- 工具调用约 **88** 次；墙钟约 **35 分钟**（03:05 开工 → 03:40 收工）；自有 lean 并发 **1**（峰值 ≤2，≤3）。
- 未使用 `lake build`、未使用 `auto_gate.sh`、未使用官方地图仪器；全程 standalone `nice -n 19 lake env lean`。
- 2-strike 纪律：无单件连续两次失败后硬攻。`IN_FF_FACE_MAP_IDE` / `DIH2K_FACE_SIMPLIZED` 各经历 3–4 轮**同一轮内**的类型/命名/投影形式修正（非独立失败）；`FF_DISJOINT_ITS_IMAGE_CARD_EQ` 在确认几何核心（`nodeMap` 在 FF 上无不动点）需更细的 HOL 级论证后按预算止损，未开写。

## 风险

1. **LA10 不在 lake 图**：本波 9 件闭件是 dormant kit；不接 `LocalConcl`/root 则对 `Kepler` 构建零影响。接入前须处理剩余 3 件 `sorryAx`。
2. **HEAD 飞行**：开工 `f86aaac7` → `1de7a0ba`（la3-identify 落库）→ 收工 `8234114a`（LA34 W10 落库）；`LocalAuto10` 三次复核均无 diff，`kit.diff` apply-check 在最终 HEAD 通过。合并前建议再跑一次 apply-check。
3. **LA3 olean 一致性**：本波消费的 LA3 闭件来自 `.lake` olean（03:04:48，源文件 03:04:01）。`1de7a0ba` 落库后源与 olean 应一致；若 LA3 再被改动（LA6/LA14/LA37/AzimBridge 广泛 import），需重验 9 件。
4. **`FF_DISJOINT_ITS_IMAGE_CARD_EQ` 的几何核心（已勘察，供下一车道）**：
   - `ncard FF = ncard (nodeMap '' FF)`：由 `Set.ncard_image_of_injective` + `H2.nodeMap.injective` 直接可得（1 行）。
   - 不交性：取 `y ∈ FF ∩ nodeMap '' FF`，`Simple` 给 `nodeMap y ∈ FF = face y ⟹ nodeMap y = y`。故只需 `nodeMap` 在 FF 上无不动点。
   - 已推导：`nodeMap(a,b) = (a, azimCycle(EE a E') v a b)`；不动点 ⟺ `EE a E' = {b}`（用 `AZIM_CYCLE_PROPERTIES` 的逆否）。此时 `f⁻¹(a,b) = (b,a) ∈ FF`，`f(a,b) = (b,c)`，`c ≠ a`（否则 2-cycle 与 `2 < ncard FF` 矛盾）。**卡点**：要继续需把 `nodeMap(b,·)` 的值压回 FF 才能用 `Simple`（HOL 原文走 `inverse2_hypermap_maps` + `f x' = e x'` 分支 + `orbit_map f x' = {x', e x'}` 得 `ncard = 2` 矛盾）；HOL 该段约 200 行，本波按预算未开写。
   - 另一条可行路线（未验证）：用 `FAN_FACE_GT1_IMAGE_EE_OF_HYP` 的 `darts' = FF ∪ swap '' FF` 与 `H2` 的 `nodeMap` 保持第一分量，对 `nodeMap` 的轨道做计数。
5. **`DIH_K_HYP_E_PRIME` / `LVDUCXU` 是纯装配**：一旦 `FF_DISJOINT` 闭合，两件各自约 20–40 行（`DIH2K_FACE_SIMPLIZED` 的 ← 方向 + `lvd_hypCarrier`/`lvd_fan_vPrime_ePrime` 已在位）。
6. **Mathlib 名称依赖**（`DIH2K_FACE_SIMPLIZED`）：`Set.ncard_union_eq`、`Set.ncard_union_add_ncard_inter`、`Set.ncard_image_of_injective`、`Set.ncard_le_ncard`、`Set.ncard_pos`、`Set.finite_lt_nat`、`Set.ncard_coe_finset`、`Equiv.Perm.coe_pow`、`Function.iterate_fixed`；Mathlib 升级需重验。
7. **linter warning 保留**：`CARD_GT1_EE_OF_HYP_E_PRIME_EQ` 的 `h2`/`hcard` 未用（statement 冻结，不改）；不影响 exit 0。

## 产物清单

```
~/c17_backup/lane_snapshots/la10-w2/
├── DELIVERY.md
├── Evidence.md
├── kit.diff                      # a/lean/Kepler/Text/LocalAuto10.lean → b/…
├── Work.lean                     # 完整 patched LocalAuto10
├── LocalAuto10.orig.lean         # kit base（开工 HEAD f86aaac7 版本）
├── verify.py                     # statement 冻结 + sorry 计账校验
├── head_at_close.txt             # HEAD_at_close=8234114a…
├── LA10/LocalAuto10.lean         # per-file kit
└── logs/
    ├── build_0_baseline.log      # 开工基线（12 sorry）
    ├── build_1*.log              # 中间轮（留档，含失败轮）
    ├── build_final.log           # 收工编译（exit 0，3 sorry warning）
    ├── axioms_1.log / axioms_2.log / axioms_final.log
    ├── AxiomsCheck.lean          # kit + 9 条 #print axioms 的完整源
    └── apply_check.log           # git apply --check @ 1de7a0ba
```
