# DELIVERY — lane `la6-slice-w6` (UNIQUE_SIGMA_FAN 公版化 → FACE_MAP_AT_TURNING_DART)

## 1. 一句话结论

**`UNIQUE_SIGMA_FAN` 已作为公版定理落 `Fan.lean`（复刻 `ConformingAuto10` 的 private
证明，20 行、零新 import），`FACE_MAP_AT_TURNING_DART` 随之收口（LA6 own-sorry
23 → 22）；预算有余，顺手以 HOL 同款的一行 `insert_comm` 归约关掉
`FACE_MAP_AT_TURNING_DART1`（22 → 21）。三件全部标准三、无新 sorry、无 sorry 搬移。**
`DETERMINE_FV` 的 FACE_MAP 三闸至此全部绿灯，剩余缺口只剩 `ITER_CYCLIC_ORBIT`
（可内联 4 行）与两个不存在的“命名包装”（投影一行）。

基线：开工 HEAD `0c1d5a6093c5ceef78134ac71b1685f1ac0645b1`；收工 HEAD
`27fb643c4db993549b6e839ea50c9ad489c8a2e6`（飞行推进）。两个目标文件在
两个 HEAD 的 blob **逐字节相同**：

- `Fan.lean` sha256 `91620386a07f018c6162bfd210533efe5e91e65276ee40321db00dc93179dc79`
- `LocalAuto6.lean` sha256 `5ca5a770e468841905efc3efe5361fd14661151d1cd157de0a45ee6177dfed4b`

## 2. 闭件表

| 件名（statement 逐字冻结） | 文件·行 | 证明一句 | axioms |
|---|---|---|---|
| `UNIQUE_SIGMA_FAN`（**新增公版**，HOL fan.hl:742 / 另引 2107） | `Fan.lean:473` | `SIGMA_FAN` 给 σ 的三条件；`hmin` 与 σ 的最小性夹出 `azim x v u σ = azim x v u w`，再由 `unique_azim_point_fan` 在三条边 `{v,u},{v,σ},{v,w}` 上得 `σ = w`。 | `[propext, Classical.choice, Quot.sound]` |
| `FACE_MAP_AT_TURNING_DART`（local_lemmas1.hl:2233，189 行） | `LocalAuto6.lean:2258` | `faceMap = ffOfHyp_p2`；dart `(x,v)` 经 `IN_DARTS_EXTENSION` 展开后目标化为 `ivsAzimCycle … 0 v x = w`；`IVS_AZIM_EQ_INVERSE_SIGMA_FAN` → `inverse1SigmaFan v x = w`；`SIG_AND_INVERSE1_SIG` 归约为 `sigmaFan v w = x`；后者由 `UNIQUE_SIGMA_FAN` 给出，最小性来自 slice 楔 `wedge 0 v (ρv) x`（`hsub` 作用在 dart `(v,ρv)`）+ 中点 `½v+½w` 的 `AZIM_EQ_ALT` + `sum4_azim_fan` + `AZIM_POS_IMP_SUM_2PI` + `AZIM_RANGE`。 | `[propext, Classical.choice, Quot.sound]` |
| `FACE_MAP_AT_TURNING_DART1`（local_lemmas1.hl:2641，**bonus**） | `LocalAuto6.lean:2581` | HOL 原证仅 `INSERT_COMM` 一行：以 `(v,w) := (w,v)` 实例化 `FACE_MAP_AT_TURNING_DART`，`hcol/hsub` 用 `Set.pair_comm` 换向、`hHS` 用 `E ∪ {{v,w}} = E ∪ {{w,v}}` 运输。 | `[propext, Classical.choice, Quot.sound]` |

基线/收工 sorry 计数（standalone 编译 `declaration uses sorry` warning）：
LA6 **23 → 21**（两件闭），Fan **0 → 0**（纯新增）。所有新增行 `grep sorry` = 0。

## 3. `UNIQUE_SIGMA_FAN` 的 port 方式与无环论证

**方式：复刻（replicate）为 `Fan.lean` 公版，不走 import。**

- 源证明是 `ConformingAuto10.lean:334–361` 的 `private theorem unique_sigma_fan`，
  **private 使其不可消费**，即使 import 可行也不能直接引用。
- 无环事实（本轮实测，脚本递归求 import 闭包）：
  - `ConformingAuto10` 的传递闭包 31 个模块，**不含 `Kepler.Text.LocalAuto6`**
    （w5 交班“很可能含”的担心不成立；若它不是 private，import 本是无环的）。
  - 我们的做法不依赖这一点：**Fan.lean 只增加一条定理、不改任何 import**，
    证明只用 Fan.lean 自己的 `SIGMA_FAN`、`properties_of_setOfEdge_fan`、
    `unique_azim_point_fan`（以及 `azim` 词汇），Fan 在依赖序上位于 LA6 上游，
    结构上不可能成环。
- 公版 statement 采用 **HOL 原形**（`hne` + `hu`/`hw` 成员式 + `hmin`），
  比 private 版的 `{v,u} ∈ E` 包装更通用；两者等价
  （`properties_of_setOfEdge_fan` 双向桥）。proof 由 private 版逐行改写，
  无新数学、无新私助件。

## 4. `FACE_MAP_AT_TURNING_DART` 剩余缺口：**无**

w5 预告的两件“缺口”实际不需要：

1. **`LOFA_IMP_V_DIFF`**：全树无此 Lean 名；本轮用 `FAN_IMP_V_DIFF`
   （LA5:1124，`v ≠ 0`）的 `.symm` 即得 `(0:V3) ≠ v/w`，直接内联，未新增命名件。
2. **`LOCAL_FAN_IMP_FAN`**：全树无此 Lean 名；`localFan_p2` 的第 5 个分量
   **就是** `FAN 0 V E`，`obtain` 投影一行（本证明内联 `hFAN0`）。

有意绕开的仍-sorry 件：**未消费** `ELMS_OF_HYPERMAP_HYP`（LA3 仍 sorry），
`hHS.2.2.2` 直接给出 `faceMap = ffOfHyp_p2`。

本证明消费的外部件（全部已证、axioms 探针确认无 `sorryAx`）：
`PROVE_SLICING_FAN`、`WEDGE_IN_FAN_LOFA_DETER`、`LOCAL_FAN_RHO_NODE_PROS2`、
`LOFA_CARD_EE_V_1`、`LOFA_IMP_EE_TWO_ELMS`、`EE_SING_SING`、`EE_UNION`、
`IN_DARTS_EXTENSION`、`LOCAL_FAN_IN_FF_IN_ORD_PAIRS`、`LOCAL_FAN_IMP_IN_V`、
`DETER_RHO_NODE`、`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`、`azim_eq_azim_iff_alt`、
`COLL_AFF_GT_2_1`、`sum4_azim_fan`（TopologyFan）、`AZIM_POS_IMP_SUM_2PI`、
`AZIM_RANGE`、`AZIM_CYCLE_TWO_POINT_SET`、`CROSS_PAIR_NOT_IN_FF`、
`SIG_AND_INVERSE1_SIG`、`IVS_AZIM_EQ_INVERSE_SIGMA_FAN`、
`FAN_IMP_EE_EQ_SET_OF_EDGE`，以及本轮新公版 `UNIQUE_SIGMA_FAN`。

## 5. `DETERMINE_FV` 侦察工单（本轮只侦察，未起步）

- HOL 锚 `local_lemmas1.hl:2672–3055`（**384 行**）；Lean statement 已在
  `LocalAuto6.lean:2602` 逐字冻结（`hHS : IsHyp_p2 …` 即 HOL 的
  `HS = hypermap (HYP …)` 编码，无需改语句）。
- **上游闸门本轮全部转绿**：`PROVE_SLICING_FAN`（w4）、
  `FACE_MAP_SLICING_HYP_TRANS_POINT`（w5）、`FACE_MAP_AT_TURNING_DART`（w6）、
  `FACE_MAP_AT_TURNING_DART1`（w6 bonus）。
- **剩余非闭包依赖只有 `ITER_CYCLIC_ORBIT`**（`LocalAuto10.lean:355`）。
  两条无环路径：
  - (a) `import Kepler.Text.LocalAuto10`：实测 LA10 传递闭包 37 个模块，
    **不含 LA6/LA5**，故 LA6 → LA10 无环；
  - (b) 推荐：就地内联 4 行（proof 本体即
    `rw [orbit_cyclic f (Nat.ne_of_gt hi) h, hset]`；`orbit_cyclic` 在
    `Hypermap.lean:1102`，已在 LA6 闭包内），零 import 边。
- **两个“命名包装”不存在，需内联**：`LOCAL_FAN_IMP_FAN` = `localFan_p2` 第 5
  分量投影（1 行）；`LOFA_IMP_V_DIFF` = `FAN_IMP_V_DIFF`（LA5:1124，1 行）；
  `Hypermap.lemma_in_subset` 为集合论平凡项。
- 其余依赖全部已证：`LOCAL_FAN_ORBIT_MAP_V`(LA5:1038)、
  `LOOP_SET_DETER_FIRTS_ELMS`(LA5:5687)、`LOCAL_FAN_ITER_RHO_NODE_IN_V`(LA5:1238)、
  `lemma_in_orbit_iter`(LA5:5697)、`LOCAL_RHO_NODE_PAIR_E`(LA6)、
  `LOFA_IMP_DIS_ELMS23`(LA5:7256)、`LOCAL_FAN_ORBIT_MAP_VITERFF`(LA6)、
  `CARD_IS_LEAST_CYCLE`(LA6)、`LOCAL_FAN_IN_FF_IN_ORD_PAIRS2`(LA5:6429)、
  `IN_DARTS_EXTENSION`(LA6:1031)、`LOCAL_FAN_RHO_NODE_PROS2`(LA5:1044)、
  `FACE_MAP_ADD_SET2_EQ`(LA6:1989)、`LOCAL_FACE_MAP_RHO_NODE1`(LA6:2030)、
  `IN_ORBIT_MAP_IMP_F_Y`(LA3:354)、`POWER_TO_ITER`(LA3:335)。
- **判定**：纯移植，无缺失数学；预计 400–600 Lean 行，中高风险集中在
  `face_map` 迭代 + 周期计数的分支交织。下一波可接，statement 已冻结，
  预算建议 ≥1.5×w5。

## 6. kit 删除面核对

两个 patch 分开交付（`kit_fan.diff` / `kit_la6.diff`），**必须一起应用**
（LA6 消费 Fan 的 `UNIQUE_SIGMA_FAN`；单独应用 LA6 会在 `LocalAuto6.lean:2396`
报 unknown identifier，日志 `logs/la6_without_fan.log`）。

- `kit_fan.diff`：1 hunk `@@ -468,6 +468,26 @@`，**+20 / −0**。纯新增：
  一条 docstring + 公版定理。无语句改动、无 import、无 sorry。
- `kit_la6.diff`：2 hunk，**+150 / −4**。
  - hunk 1 `@@ -2262,8 +2262,143 @@`（`FACE_MAP_AT_TURNING_DART`）：
    删除面恰两行
    `-    HS.faceMap (x, v) = (v, w) :=`（改为 `:= by`）与 `-  sorry`。
  - hunk 2 `@@ -2450,8 +2585,19 @@`（`FACE_MAP_AT_TURNING_DART1`）：
    删除面恰两行 `-    HS.faceMap (x, w) = (w, v) :=` 与 `-  sorry`。
  - 两件 statement 的假设与结论逐字未动；**未触碰任何其它声明**；
    `grep "^+" kit_la6.diff | grep -c sorry` = **0**。
- 新增行无 `import`（两 patch 均为 0 条 import 改动）。

## 7. 预算自报

- 工具调用 ≈ 75 / 120；墙钟 ≈ 25 min / 3 h（00:47 → 01:02）。
- standalone 编译 14 次（含 2 次探针/集成失败实验），全部
  `nice -n 19 lake env lean`，**并发 1**；未用 `lake build`、未用
  `auto_gate.sh`、未用官方地图仪器。
- 收敛：Fan 2 次（首轮 `.mp/.mpr` 方向反了）；LA6 目标件 2 次（首轮
  `IN_DARTS_EXTENSION` 参数侧 + 一个多余 `exact le_rfl`）；DART1 首轮即过。
  终版编译 RC=0 / **7.80 s** / 21 sorry（基线 23）。
- 2-strike：未触发（每个失败点均一次修正后收敛）。

## 8. 风险

1. **Fan.lean 是共享文件**：本 kit 只做纯新增（第 470 行区、`unique_azim_point_fan`
   之后）。收工 HEAD `27fb643c` 时 Fan.lean blob 仍是基线 sha、全树无
   `UNIQUE_SIGMA_FAN` 重名；若他车道并行在同一区域加同名件，需 rebase。
2. **Fan blob 变化会使其全部下游 olean 失效**：本车道按纪律不能 `lake build`，
   所以集成证据采用“把 Fan 的**逐字节同文**声明块内联进 LA6 副本
   （`Work.lean`，namespace `Kepler.Text.Fan`，同 FQN）+ 单独编译 patched
   Fan.lean”的方式；两文件各自 RC=0，LA6 证明对 `UNIQUE_SIGMA_FAN` 的
   解析与最终 import 完全一致。合入后需由 gate 触发 Fan 下游重建。
3. **kit 应用顺序**：先 Fan 后 LA6（或同时）；单独 LA6 不可编译（已记录日志）。
4. **定义式相等依赖**：证明中 3 处依赖 `EE_p3 = EE_p2`、
   `ivsAzimCycle_p2 = ivsAzimCycle_p3` 的 defeq（`change` ×2、`rfl` ×1）。
   若 AzimBridge 去重把这些别名改成非 rfl，这 3 处需重跑（与 w5 同风险）。
5. 未新增 `LOFA_IMP_V_DIFF` / `LOCAL_FAN_IMP_FAN` 命名件；后续 DETERMINE_FV
   车道请按 §5 内联，不要假设它们存在。
6. HEAD 飞行 `0c1d5a60 → 27fb643c`；两目标 blob 逐字节未变（§1），收工
   `git apply --check` 对工作树 PASS（Evidence §2）。
