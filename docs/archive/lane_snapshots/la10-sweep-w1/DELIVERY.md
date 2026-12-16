# la10-sweep-w1 DELIVERY

## 一句话结论

LA10 章（`lean/Kepler/Text/LocalAuto10.lean`）共 **17 件裸 `sorry`**（任务记 ~19；另 2 处 "sorry" 仅出现在文件头注释 :47/:51），本次按 5 件上限真证 **5 件**，全部 `#print axioms` 恰为 `[propext, Classical.choice, Quot.sound]`；LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN` 的 5 件上游封锁中只解除 **1 件**（`DARTS_E_PRIME_GT1_SWITCH`），其余 4 件仍封锁，且 `LOCALIZE_PRESERVE_FACE` 链的真正阻塞是 LA3 `IDENTIFY_AZIM_CYCLE`（:751，:758 `sorry`）——在"不得消费仍 sorry 的件"纪律下，LA10 章无法靠自身闭合该链。另确认 **LA10 不在 lake 导入图内**（无 importer、无 olean），本次闭件是 dormant kit，需 merge/import 后才能被下游消费。

## 开工/收工基准

- 开工 HEAD：`f507e34e`（`git rev-parse HEAD` 实测）。
- 收工 HEAD：`59701272`；收尾复核时 HEAD 再推进至 `8e0b4597`，apply-check 于 `8e0b4597` 复核通过（两目标文件仍无 diff）。
- `git diff f507e34e..HEAD -- lean/Kepler/Text/LocalAuto10.lean lean/Kepler/Text/LocalAuto3.lean` 为空（在 `59701272` 与 `8e0b4597` 两次复核）：两目标文件未被飞行中的其他车道改动。
- kit base = 开工 HEAD；收工 `git apply --check` 于 `59701272` 通过，并在 `8e0b4597` 复核通过（`APPLY_CHECK_OK`，见 `apply_check.log`）。

## 闭件表（5 件，statement 逐字冻结）

| # | 件 | 原文件行 | `#print axioms` | 证明要点 |
|---|---|---|---|---|
| 1 | `CARD_FF_GT1_FF_SUBSET` | :643 | `[propext, Classical.choice, Quot.sound]` | 反证：若 `x ∉ darts` 则 `face x = {x}` 与 `1 < ncard FF` 矛盾；`y ∈ FF ⊆ darts` 分 `ord_pairs`（直取 `{y.1,y.2} ∈ E`）与 `self_pairs`（`ffOfHyp` 固定 `y`，`face y = {y}`，与 `face x = face y` 及 `ncard > 1` 矛盾）。 |
| 2 | `DARTS_E_PRIME_GT1_SWITCH` | :651 | `[propext, Classical.choice, Quot.sound]` | 直接套已证 `DARTS_E_PRIME_EQ_FF_UNION_SWITCH`，前提由闭件 1 提供。 |
| 3 | `FAN_FACE_GT1_IMAGE_EE_OF_HYP` | :661 | `[propext, Classical.choice, Quot.sound]` | 用闭件 2 把 `darts'` 化为 `FF ∪ swap '' FF`；再证 `{p | (p.2,p.1) ∈ FF} = eeOfHyp_p3 v V E '' FF`（`eeOfHyp` 在 `FF ⊆ darts` 上就是 swap）。 |
| 4 | `CARD_GT1_EE_OF_HYP_E_PRIME_EQ` | :671 | `[propext, Classical.choice, Quot.sound]` | 对 `y ∈ FF`，由 `H1.face_subset_darts` 得 `y ∈ darts E V`，由已证 `IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME` 得 `y ∈ darts ePrime vPrime`；两侧 `eeOfHyp` 均展开为 `(y.2,y.1)`。`h1/h2/hcard` 保留在 statement 中但证明未用（仅 linter warning）。 |
| 5 | `SIMPLE_FACE_DISJOINT_NODE_MAP_2` | :693 | `[propext, Classical.choice, Quot.sound]` | 纯 hypermap 论证：先在 `face x` 上证 `n (n z) = z`（`n z ∉ face x`，`n² z` 由 cover 不能落在 `n '' face x`，故在 `face x`；再用 `Simple` 在 `z` 处的 `node z ∩ face z = {z}`）；再对任意 `y ∈ darts` 分 `face x` / `n '' face x` 两案收 `n y ≠ y` 与 `n² y = y`。 |

## LA10 逐条状态表（17 件裸 sorry 全量）

状态说明：**CLOSED** = 本次真证且 axioms 恰三条；**OPEN** = 仍 `sorry`。

| # | 件 | 原行 | 状态 | 依赖/说明 |
|---|---|---|---|---|
| 1 | `IN_FF_FACE_MAP_IDE` | :478 | OPEN | HOL 证明用 `IMP_FAN_V_PRIME_E_PRIME`（LA3:1763 sorry）、`ELMS_OF_HYPERMAP_HYP`（LA3:1306 sorry）；核心 `ivsAzimCycle` 等式需 `IDENTIFY_AZIM_CYCLE`（LA3:751，:758 sorry）。 |
| 2 | `LOCALIZE_PRESERVE_FACE` | :486 | OPEN | HOL:466 调 `IN_FF_FACE_MAP_IDE`，故随 #1 阻塞。 |
| 3 | `INVERSE_FACE_EQ_INV_FACE_LOCALLIZED` | :495 | OPEN | HOL:608 调 `LOCALIZE_PRESERVE_FACE` + `IMP_FAN_V_PRIME_E_PRIME`。 |
| 4 | `IN_FF_IMP_AZIM_CYCLE_EQ` | :504 | OPEN | HOL:626/688 调 `IN_FF_FACE_MAP_IDE`/`INVERSE_FACE_EQ_INV_FACE_LOCALLIZED` + `IMP_FAN`。 |
| 5 | `CARD_E_GT1_EQ_CARD_E_PRIME` | :570 | OPEN | HOL:750 调 `INVERSE_FACE_EQ_INV_FACE_LOCALLIZED` + `IMP_FAN` + `CARD_2_FAN`。 |
| 6 | `AZIM_IN_FAN_EQ_IZIM_E_PRIME` | :579 | OPEN | HOL:902 调 `IN_FF_IMP_AZIM_CYCLE_EQ` + `CARD_E_GT1_EQ_CARD_E_PRIME`。 |
| 7 | `EE_FST_Y_EQ_SET_SET_SNDY` | :588 | OPEN | HOL:963 调 `IN_FF_IMP_AZIM_CYCLE_EQ` + `IMP_FAN`。 |
| 8 | `WEDGE_IN_FAN_EQ_WITH_E_PRIME` | :597 | OPEN | HOL:1129/1132 调 #4/#6/#7。 |
| 9 | `CARD_FF_GT1_FF_SUBSET` | :643 | **CLOSED** | 见闭件表。 |
| 10 | `DARTS_E_PRIME_GT1_SWITCH` | :651 | **CLOSED** | 见闭件表。 |
| 11 | `FAN_FACE_GT1_IMAGE_EE_OF_HYP` | :661 | **CLOSED** | 见闭件表。 |
| 12 | `CARD_GT1_EE_OF_HYP_E_PRIME_EQ` | :671 | **CLOSED** | 见闭件表。 |
| 13 | `FF_DISJOINT_ITS_IMAGE_CARD_EQ` | :680 | OPEN | HOL:1509 调 `LOCALIZE_PRESERVE_FACE`（#2），另用 `IMP_FAN`；随 #2 阻塞。 |
| 14 | `SIMPLE_FACE_DISJOINT_NODE_MAP_2` | :693 | **CLOSED** | 见闭件表。 |
| 15 | `DIH2K_FACE_SIMPLIZED` | :709 | OPEN | 纯 hypermap 大件；**无上游 sorry 依赖**，可攻（HOL 证体 ~160 行，`TameList35` 已有"批 35 处方、非止损件"记档）。本次按 5 件上限未取。 |
| 16 | `DIH_K_HYP_E_PRIME` | :717 | OPEN | HOL:2194/2106 调 `FF_DISJOINT_ITS_IMAGE_CARD_EQ` + `DIH2K_FACE_SIMPLIZED`。 |
| 17 | `LVDUCXU` | :730 | OPEN | HOL:2262/2297 调 `LOCALIZE_PRESERVE_FACE`；:2268 `AZIM_IN_FAN_EQ_IZIM_E_PRIME`；:2272 `WEDGE_IN_FAN_EQ_WITH_E_PRIME`；:2300 `DIH_K_HYP_E_PRIME`。整链下游。 |

## LA6 `HAFL_CIRCLE_FORM_LOCAL_FAN` 缺口更新

HAFL 本体仍在 `lean/Kepler/Text/LocalAuto6.lean:2803` 为 `sorry`。w7/w8 的 5 件上游封锁现况：

| 上游件 | 状态 |
|---|---|
| LA10 `LVDUCXU`（:730） | OPEN |
| LA10 `LOCALIZE_PRESERVE_FACE`（:486） | OPEN（真阻塞：LA3 `IDENTIFY_AZIM_CYCLE` sorry） |
| LA10 `DARTS_E_PRIME_GT1_SWITCH`（:651） | **CLOSED（本次）** |
| LA3 `IMP_FAN_V_PRIME_E_PRIME`（:1763） | OPEN |
| LA3 `ELMS_OF_HYPERMAP_HYP`（:1306） | OPEN |

结论：**5 件中已闭 1 件，余 4 件仍封锁**。两个必须记录的限定：

1. **导入图限定**：`grep -rn "import Kepler.Text.LocalAuto10" lean` 零命中；`LocalConcl` 只 import LA1/4/8/11–38（无 10）；`.lake/build/lib/lean/Kepler/Text/LocalAuto10.olean` 不存在。LA10 章当前不在 lake 图内，本次 5 件闭件不会自动流入 LA6 或 `Assembly`，需先决定 `LocalConcl`/root 是否接入 LA10。
2. **LA35 旁路**：`LocalAuto35.lean:26766` 有 `HAFL_CIRCLE_FORM_LOCAL_FAN_p35`，但它是**条件闭件**（额外假设 `IsHypE_p35` + `faceCycleParam_p35`），不是 LA6 HAFL 的无条件 discharge；其 `LOCALIZE_PRESERVE_FACE_p35` 也以 `faceCycleParam_p35` 为前提。不能据此把 LA6 缺口记为已闭。

## LA3 侦察工单（两件未动，按纪律只交侦察）

LA3（`lean/Kepler/Text/LocalAuto3.lean`）共 8 处 `sorry`：

| 行 | 件 | 对 LA10 的作用 |
|---|---|---|
| :751（sorry :758） | `IDENTIFY_AZIM_CYCLE` | **LA10 链的真正阻塞**：`ivsAzimCycle` 的 ε-选择唯一性；`IN_FF_FACE_MAP_IDE` 必需。 |
| :1287（sorry :1293） | `FIRST_AAUHTVE` | HYP 载体存在性三件套之一。 |
| :1297（sorry :1302） | `HYP_LEMMA` | 同上。 |
| :1306（sorry :1310） | `ELMS_OF_HYPERMAP_HYP` | HOL 证明路径常用；但 LA10 Lean statement 已把 `IsHypOn_p10` 作为显式假设，故 Lean 侧多数件不直接消费它。 |
| :1576（sorry :1586） | `FAN_IMP_BIJ_V_NODE_OF_HYP` | 非本次两件。 |
| :1615（sorry :1623） | `LOCAL_FAN_IMP_BIJ_FF_NODES` | 非本次两件。 |
| :1755（sorry :1760） | `WRGCVDR` | 非本次两件。 |
| :1763（sorry :1771） | `IMP_FAN_V_PRIME_E_PRIME` | 局部化 `FAN v (vPrime V FF) (ePrime E FF)`；`INVERSE_FACE_EQ_INV_FACE_LOCALLIZED` / `FF_DISJOINT_ITS_IMAGE_CARD_EQ` 需要。 |

建议攻击顺序（下一车道）：

1. **`IDENTIFY_AZIM_CYCLE`（LA3:751）**：收益最大，直接解开 LA10 #1→#2→#3→#4→#5→#6/#7→#8→#17 整链；技术核心是 `cyclicSet_p3` 下最小 azim 点的唯一性（`AZIM_CYCLE_PROPERTIES` 已证，`EXIS_SMALLEST_WITH_AZIM_ORD` 已证；缺的是 ε-唯一性/`IDENTIFY_AZIM_CYCLE` 本体）。
2. **`IMP_FAN_V_PRIME_E_PRIME`（LA3:1763）**：独立几何件，解 `INVERSE...`/`FF_DISJOINT` 的局部化 FAN 前提。
3. **`HYP_LEMMA`/`ELMS_OF_HYPERMAP_HYP` 簇（LA3:1297/:1306，连同 `FIRST_AAUHTVE` :1287）**：三者本质同一 HYP 载体构造；对 LA10 Lean 证明不是硬前提（statement 已显式带 `IsHypOn_p10`），优先级低于 1/2。

## kit 删除面核对

- kit：`~/c17_backup/lane_snapshots/la10-sweep-w1/LA10/LocalAuto10.lean`（与 `/tmp/la10-sweep-w1/LA10/LocalAuto10.lean` 一致）。
- patch：`~/c17_backup/lane_snapshots/la10-sweep-w1/la10-sweep-w1.patch`。
- 删除面：`diff -u` 仅有 **5 行** `-  sorry` 被替换为证明体；**无注释删除、无 statement 改动、无新 sorry**。闭件后裸 `sorry` 12 行（17−5），`grep -c sorry` = 14（含文件头 :47/:51 两处注释）。
- 编译：`cd lean && nice -n 19 lake env lean /tmp/la10-sweep-w1/LA10/LocalAuto10.lean` → exit 0，仅 12 条 `declaration uses 'sorry'` warning + 2 条未用变量 linter warning（`CARD_GT1...` 的 `h2`/`hcard`，statement 冻结保留）。日志：`build.log`。
- axioms：`axioms.txt` 五条全部 `[propext, Classical.choice, Quot.sound]`。
- apply-check：`git apply --check la10-sweep-w1.patch` 于 HEAD `59701272` 通过，并于 `8e0b4597` 复核通过（`APPLY_CHECK_OK`，见 `apply_check.log`）。

## 预算自报

- 工具调用约 35 次；墙钟约 45 分钟；自有 lean 并发 1（≤3）。
- 未使用 `lake build`、未使用 `auto_gate.sh`、未使用官方地图仪器；仅 standalone `nice -n 19 lake env lean`。
- 2-strike：无单件连续两次失败后仍硬攻；`LOCALIZE_PRESERVE_FACE` 在确认需消费 LA3 `IDENTIFY_AZIM_CYCLE` sorry 后按纪律止损。

## 风险

1. **LA10 不在 lake 图**：本次 5 件闭件是 dormant kit；不接 `LocalConcl`/root 则对 `Kepler` 构建零影响。接入时需评估 LA10 章其余 12 件 sorry 的 `sorryAx` 传播。
2. **HEAD 飞行**：开工 `f507e34e` → 收工 `59701272` → 收尾复核 `8e0b4597`；两目标文件未变，patch apply-check 在最后 HEAD 通过；合并前建议再跑一次 apply-check（其他车道可能触碰 `LocalAuto3`）。
3. **LA3 olean 一致性**：本次使用 `.lake/build/lib/lean/Kepler/Text/LocalAuto3.olean`（时间戳 2026-11-05 01:05，新于源文件 2026-10-26；源文件自 base 未变）。若其他车道重建 LA3 并改动声明，需重验 5 件。
4. **`CARD_GT1_EE_OF_HYP_E_PRIME_EQ` 的未用假设**：证明未消费 `h1/h2/hcard`；这不是 statement 改动，但 linter warning 会留在日志中。若上游未来收紧 linter 为 error，需加 `_` 前缀或 `set_option`（当前不影响 exit 0）。
5. **剩余可攻件**：`DIH2K_FACE_SIMPLIZED`（LA10:709）无上游 sorry 依赖，是 LA10 章内下一件最值得取的；本次按 5 件上限未取，`TameList35` 已记其 ~160 行 HOL 证体规模。
6. **HAFL 不会因本次单件闭合而自动可证**：即使 `DARTS_E_PRIME_GT1_SWITCH` 已闭，LA6 HAFL 仍缺 `LOCALIZE_PRESERVE_FACE` / `LVDUCXU` / LA3 两件；且 LA6 未 import LA10，需额外桥接。

## 产物清单

```
~/c17_backup/lane_snapshots/la10-sweep-w1/
├── DELIVERY.md
├── la10-sweep-w1.patch
├── build.log
├── axioms.txt
├── head_at_close.txt
├── LA10/LocalAuto10.lean
└── LA3/LocalAuto3.lean   (未改动副本，per-file kit)
```
