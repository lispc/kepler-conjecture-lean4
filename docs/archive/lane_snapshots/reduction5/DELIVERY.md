# DELIVERY — reduction5 W2-a（patch1 解锁件 + patch2 本体三件槽形）

- 日期：2026-11-10；基线：`fde99ddd`（工单口径）；主仓 tracked 改动：**零**（`git status` 仅编排者自有 `docs/priority-queue.md`）。
- 工单：U3 裁决后的 W2-a 派单（180–300 行，两 patch）。
- 产物：`patch1.diff`（164 行）/ `patch2.diff`（287 行）；`logs/` 四文件编译输出；`probes/` 环自检与消费形探针。两 patch 已对 HEAD `git apply --check` 双过（编排者可径行验收）。

## 1. 交付清单

| patch | 文件（新） | 件 | 岛编 | `#print axioms` |
|---|---|---|---|---|
| 1 | `lean/Kepler/Text/Reduction5Tav2.lean`（63 行） | `transformAssumptionV2` def（tame_defs2:568-572 链侧载体形） | RC=0 零 warning | 纯 def 零公理 |
| 1 | `lean/Kepler/Text/TameSpine/JcajyduRed2Tav2.lean`（105 行） | `transformAssumptionV2_of_goodList`（桥）+ `aqiunpp`（reduction3:4047 无条件形）+ 2 私/公开步进引理（`tav2ProdEta`/`tav2NtransSucc`/`tav2RtransSucc`） | RC=0 | 两主件 = 标准三 `[propext, Classical.choice, Quot.sound]` 零 sorryAx |
| 2 | `lean/Kepler/Text/Reduction5K5.lean`（162 行） | `reductionK4Asm`/`reductionK4Concl`/`reductionK5Concl`（陈述性 def，HOL 逐字）+ `reductionK5`（reduction5:54-138）+ `assumptionSetK10Thm`（:141-148） | RC=0 | 两定理 = 标准三零 sorryAx（槽形件吃 Prop 参数） |
| 2 | `lean/Kepler/Text/TameSpine/JcajyduRed5Top.lean`（122 行） | `restrictedHypermapsArePlaneGraphsThm`（reduction5:150-157 槽形；`hF`（reduction_F/T15）唯一显式槽，其余七槽由 patch2 链侧件真证供给；载体实例化 = D3b 三 Slot，即 `assumptionSetK10Full`） | RC=0 | 标准三零 sorryAx |

## 2. 勘误（对工单；机器证据为准）

- **E1（TAV2 def 落点）**：工单裁「def 落 `Reduction5Base`」——**不可行，成环**：`markedList`（9 合取载体）在 `ChainListsL2`，而 `ChainListsL1.lean:44 import Kepler.Text.Reduction5Base` ⇒ Base→L2→L1→Base。def 改落**新链侧文件** `Reduction5Tav2.lean`（import = Reduction5Base + ChainListsL2，无环；零 TameSpine）。环自检探针（`probes/probe_ring_tav2.lean`）：import 本模块后 `#check @Kepler.Assembly.jcajydu` = unknown identifier ✓（`Reduction5K5` 同款探针亦过）。
- **E2（transformCount_non0 槽形）**：工单「☆Thm2 槽形可直接 import」——`Reduction3Thm2.transformCountNon0` 是 **hfinal 条件槽形**（Thm2:92-99 多一个非 HOL 前提），直接 import 会把 hfinal 注入 reductionK5 签名、破坏 HOL 逐字形。改以**逐字槽 `hnon0`** 进入（前提 = good_list ∧ good_list_nodes ∧ marked_list ∧ ¬final_list，即 reduction3:796 活段逐字）；Thm2 无条件形落库（批 E）后一行代入消槽，与 h4 槽同款纪律。已记入文件头勘误段。
- **E3（雷区 2 条入账）**：① `ntrans/rtrans` 的迭代步分解 `ntrans L N r x (i+1) = ntrans L (ntrans…i) (rtrans…i) x 1` **不是 rfl**——`i + 1` 的 `Nat.add` 不折（须 `Nat.succ i`），且 Prod eta 过不了 matcher（须显式 `tav2ProdEta` 重写件）；两条公开步进引理已落 `JcajyduRed2Tav2`（`tav2NtransSucc`/`tav2RtransSucc`，K 链/betwn_core 塔后续都要吃）。② `lake env` **覆写**（非追加）`LEAN_PATH`，岛间 olean 依赖须按本仓惯例 `lean -o .lake/build/lib/lean/...` 装池（本波已装 4 个：Reduction5Tav2/Reduction5K5/JcajyduRed2Tav2/JcajyduRed5Top，均 untracked 到 .lake，gitignore 内）。

## 3. 消槽点（无条件形剩余门槛，全部一行级）

| 槽 | 谁填 | 何时 |
|---|---|---|
| `hF`（restrictedHypermapsArePlaneGraphsThm 唯一真槽） | j3def T15 `reduction_F`（246 行 main_induction 下游） | T14/T15 |
| `hK4`（reduction_K4 陈述） | j1/j2 后续批（K1→K2→K3→K4 链） | W2-b/d |
| `hbcK`/`hbc0`（betwn_corek_z_x/betwn_core0_z_y） | W2-c/d（betwn_core 两塔，吃 patch1 的 aqiunpp/TAV2 解锁件 + Pbflhet 等外部章） | W2-c/d |
| `hmuc`（marked_list_uniq_core） | W2-b（reduction4:1747，吃 quotient_all_uniq✅+MEMf_MAP） | W2-b |
| `hnnzy`/`hnn0i`（not_next 族） | W2-d（各吃 AQIUNPP✅已解锁+`next_core_ne_FST`） | W2-d |
| `hnon0` | Thm2 无条件形（批 E）或 W2-b 逐字重证 | 批 E |

## 4. 验收证据

- 四文件岛编 RC=0 零 warning（`logs/*.out` 即完整输出，含全部 `#print axioms`）。
- 全部公开件 `#print axioms` ⊆ 标准三，**零 sorryAx**（含四个槽形定理——槽是纯 Prop 参数，不引入 sorryAx）。
- 环自检：`probe_ring_tav2.lean`/`probe_ring_k5.lean` 双过（Assembly 伞 unknown identifier）。
- 消费形：`probe_consumer.lean` 打印主定理/aqiunpp/桥/`restrictedHypermapsArePlaneGraphsV4` 签名，J5 接线形状（`hF` 结论槽 = JcajyduShell `hp` 槽同一 def）零折算。
- `git apply --check` 对 `fde99ddd` 双过（patch1/patch2 独立可 apply，互不依赖）。
- 名字冲突普查：`transformAssumptionV2`/`reductionK4Asm`/`reductionK4Concl`/`reductionK5Concl`/`reductionK5`/`assumptionSetK10Thm`/`restrictedHypermapsArePlaneGraphsThm` 全树零撞（唯一同名为 ChainTav2Interface 头注里的「未新增」记档，本波即其解禁件的 def 半）。

## 5. 与在飞车道的交界

- `ChainTav2Interface`（j3-t6d TAV2 Wave 0，`414ae90b`）：本波桥件直接消费其 `transformAssumptionOfAqChain`，零改动零重落。
- j3def T14/T15（main_induction/reduction_F）：本车道只留 `hF` 槽，未碰 reduction3 尾。
- j1-b5a2 F 组：未碰 reduction4 已落件；W2-b 认领 final_assumption_* 浅段前需与其对表（REDUCTION5_SCOUT.md §4）。
