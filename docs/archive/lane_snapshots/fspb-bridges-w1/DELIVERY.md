# DELIVERY — lane `fspb-bridges-w1`（纯侦察交付，零 repo 改动）

- 日期：2026-11-09
- 靶子：`lean/Kepler/Text/TameLp.lean:920-933` `fully_surrounded_perimeter_bound`（路线图 `docs/hf-proof-map.md` §5 第二根 sorry，§11 #4）
- 工单预期：侦察三桥 `WSEWPCH`/`FAN_PERIMETER`/`BGMIFTE` + 三引理，支持才动手；优先"绕开"路线。
- **结论（一句话）**：绕开路线**已经存在且已在树内落地**——`yk11_perimeterBound_of_core`（TameLp §9m，Lane AW 2026-10-23）把靶子收敛为单锚 `yk11_WSEWPCH_core`；该残余锚是极扇/局部扇整章深水区，且**已有在飞/排队的 WSEWPCH 多波程序认领**（`wsewpch-w4` lunar 在飞、W6a 排队、W6b KCHMAMG 已落 2-槽形、W6c 待装）。本车道按工单止损条款交付纯侦察报告；**零 repo 改动，无 patch.diff**。
- HEAD 注记：工单写 `dbf5f8a1`，实际 HEAD = `849bc0c1`（两者均为 docs-only 提交，对 lean 无影响）。工作树 clean。

---

## 1. 侦察一：靶子与消费点现状

- 靶子 `fully_surrounded_perimeter_bound`（TameLp:925-933）：`FAN 0 V E + FullySurrounded V E ⟹ PerimeterBound V E hfan`。
  `PerimeterBound`（TameLp:357-359）= HOL `perimeterbound`（tame/tame_defs.hl:295-297）逐字镜像：∀ face ∈ faceSet，face 和 `setSum f (arcV 0 · ·) ≤ 2π`。
- 唯一消费点 `MQMSMAB`（TameLp:10895-10907）：tame_9a 分量 `CRTTXAT` 与 tame_13a 以
  `(fully_surrounded_perimeter_bound V (ESTD V) hlpfan.1 hlpfan.2.1)` 为实参。陈述侧无可松动处（faithful）。
- **TameLp 全文件仅此一条 sorry**（grep 实测：唯一命中 line 933）。周边 kit 全部真证：
  `perimFaceEqImageRhoNode1` / `perimSumFaceArc`（§4b，:835-917，HOL `face_eq_image_rho_node1`/`sum_face_rho_node1` 的移植）等。
- **旁路已建成**：`yk11_perimeterBound_of_core`（TameLp:10951-10970，private，真证，体内零 sorry）。
  它把 `PerimeterBound` 归约到单锚：
  ```lean
  hcore : ∀ (U : Set V3) (E' : Set (Set V3)) (g : Set (V3 × V3)),
    ConvexLocalFan U E' g → setSum g (fun d => arcV (0 : V3) d.1 d.2) ≤ 2 * Real.pi
  ```
  （= HOL `WSEWPCH` 极扇周长核的 face-和形渲染；yk11 注记明说 `fanPerimeter` 轨道重表达可整体绕过。）
  闭合装配 = 一行：`exact yk11_perimeterBound_of_core V hlpfan yk11_WSEWPCH_core`（yk11 注记原文建议，核心件陈述逐字同 hcore）。
- **与 `sum_tauVEF_upper_bound` 先例的同构性**：该先例（TameLp:1003 起 §3b kit，:1467 定理）是"注记说 A 有未证假设所以走 B"的旁路；本靶的 yk11 是同一形态——绕开 HOL 五步里的 face-重表达（lemma_face_representation / sum_face_rho_node1 / FAN_PERIMETER），把债收敛到 WSEWPCH 核单点。**工单"优先旁路"指令已由既有车道兑现，无再实施的余地。**

## 2. 侦察二：三桥 + 三引理 HOL 原文与判定

### 2.1 三桥（LocalAuto7 周长 lane，LA7 现状 sorry census 见 §4）

| 桥 | Lean（file:line） | HOL 原文（file:line） | HOL 证明行数 | 依赖面 | 判定 |
|---|---|---|---|---|---|
| `WSEWPCH` | LA7:2214-2216 | `text_formalization/local/polar_fan.hl:2213`（至文件尾 3362） | **~1,150** | CIZMRRH 三分 + circular 支（KCHMAMG）+ lunar 支（HKIRPEP/RHO_NODE1_MONO_WITH_AZIM/CARD_IS_LEAST_CYCLE）+ generic 支（BGMIFTE + polar_fan 构造）；求和引擎 ORDER_AZIM_SUM2Pi0 树内已有（PA25:8921） | **需要新数学 + 整章移植**。工单口径下"最深一桥"；已被 WSEWPCH 多波程序认领（wsewpch-w4 在飞 + W6a/b/c），本车道不动手 |
| `FAN_PERIMETER` | LA7:2207-2210 | `polar_fan.hl:2184-2212` | ~29 | `FAN_PERIMETER_INVARIANT_CARD_V` + SUM_EQ_GENERAL + `LOCAL_FAN_ITER_RHO_NODE_IN_V`（local_lemmas.hl:652）+ `LT_CARD_MONO_LOFA`（local_lemmas1.hl:4746）+ `POINT_PRESENTED_IN_RHOND1`（:3877） | **机械可移植（Lean 估 150-300 行）但零消费者收益**——yk11 face-和形使它**不在靶子的依赖图上**。归 W6a（队列里"FAN_PERIMETER 族"）。本车道不动手 |
| `BGMIFTE` | LA7:2142-2178 | `polar_fan.hl:1065`（本体 1065-1216 ~150 行；支撑构造 1217-2050 ~830 行） | ~150（本体）+ ~830（构造） | 结论 4 已有 p7w2 引擎（LA7 W5b）；结论 1/3 走 FAN_AFF_GT_CONDITION 路线（LA7:1904/:1914 桩，~600 行）；结论 2 需 CIZMRRH + KCHMAMG 排 circular/lunar 支 + Generic 词表 SF 议题（LA1 `Generic`=affGt vs HOL generic=aff_ge，文件内注记） | **需要新数学 + SF 对齐**。归 W6a/W6c。本车道不动手 |

陈述忠实性核对：三桥 Lean 陈述均忠实（`LocalFan` 弱编码世界补显式 `hedge : ∀ v ∈ V, ∃ w, {v,w} ∈ E` 前提，与 LA7 头注 DISCHARGES 约定一致）；证明体全部 `sorry`。**"陈述真、证明 sorry" 的 faithful 桩，确认。**

### 2.2 三引理（工单说"HOL Local_lemmas 章"——实际落点见下，工单口径小偏差）

| 引理 | HOL 原文 | 树内现状 | 判定 |
|---|---|---|---|
| `lemma_face_representation` | `text_formalization/hypermap/hypermap.hl:2737`（~5 行，泛 hypermap face-set 表示） | **已真证**：`Hypermap.face_representation`（`lean/Kepler/Text/Hypermap.lean:2794`），全树 10+ 消费点（CA8/CA13/CA19…） | **无需移植** |
| `sum_face_rho_node1` | `formal_lp/hypermap/ineqs/lp_main_estimate-compiled.hl:1514-1520`（OneFace 节，~7 行） | **已移植**：`perimSumFaceArc`（TameLp:902-917）；且 yk11 路线整体绕开它 | **无需移植** |
| `f_surr_localization_convex_local` | `text_formalization/local/RNSYJXM-compiled.hl:328-388`（~61 行；同文件 :292 起 `f_surr_localization` ~36 行为其前提件） | **已被覆盖**：`yk10_convexLocalFan`（TameLp:10642，真证）对每个 face 直接给 `ConvexLocalFan (vPrime_p2, ePrime_p2, f)`，正是 f_surr_localization_convex_local 的结论内容 | **无需移植** |

⇒ **工单 NEEDS 注记（TameLp:928-932）的三引理与"三桥齐备后按 HOL 五步机械装配"全部过时**（该注记是 Lane G 2026-10-23 写的，yk11 波同日落了旁路但按纪律未动原注记）。勘误文本见 §5。

## 3. 侦察三：残余锚 `yk11_WSEWPCH_core` 的依赖树现状（2026-11-09 刷新）

工单与 yk11 注记写于 2026-10-23；此后 W3b / kchmam W1-W6 各波已改版地图。逐锚点现状：

| 锚 | HOL | HOL 行数 | 树内现状 |
|---|---|---|---|
| CIZMRRH（三分前提） | `WRGCVDR.hl:3056` | ~276 | **已真证**：`LocalAuto3.lean:2734-2790`（`localFan_p3`/`generic_p3`/`circular_p3`/`lunar_p3` 世界，LA3 全文件零 sorry）。yk11 注记"LA3:1881 未证"**过时** |
| KCHMAMG（circular 支主体） | `local_lemmas.hl:3197` | **4,267** | **已降为 2-槽形真证**：`KCHMAMG_thm_p35`（LA35:24738-24833，零 sorry）= `LocalFan + hEE2 + hplane + hint ⟹ KCHMAMG 结论体`。**未闭两槽** = `hplane`（V 落过 0 平面）与 `hint`（内角全平角），即 OZQVSFF 链（kchmam5 交接注记 LA35:24058："OZQVSFF（ll:2056）独立小波未动"） |
| OZQVSFF（两槽供给） | `local_lemmas.hl:2056` | ~174 | 未移植。**当前唯一"无主且单波尺寸"的口子**（Lean 估 300-600 行），但属 WSEWPCH 程序 W6b 续波序列，且要跨 `_p35`/LA7 世界词表对齐（SF 邻接风险），本车道不自行开工 |
| HKIRPEP（lunar 支） | `local_lemmas.hl:6027` | **1,437** | 未移植。**wsewpch-w4 在飞认领**（priority-queue §1 项 2） |
| RHO_NODE1_MONO_WITH_AZIM（lunar 支） | `local_lemmas.hl:4557` | **2,907** | 未移植 |
| CARD_IS_LEAST_CYCLE（lunar 支收口） | `local_lemmas1.hl:3056` | ~20 | 未移植（小件，消费 LOFA_IMP_DIS_ELMS23） |
| 求和引擎 ORDER_AZIM_SUM2Pi0 / 2Pi | — | — | **已真证**（PackingAuto25:8921 / PackingAuto22:7562） |
| ITER 轨道 kit（lunar/generic 支） | — | — | yk11 注记指 LA7:424-476 桩组**过时**：该位置现为 `p7w_*` 真证件（W1 kit）；LA7 其余桩见 §4 census |
| polar_fan 构造（generic 支） | `polar_fan.hl:1217-2050` | ~830 | 未移植（树内 `polarFan` 定义 LA7:2131 已有，但 BGMIFTE 结论 1/3 未闭） |
| BGMIFTE（generic 支引擎） | `polar_fan.hl:1065` | ~150（本体） | LA7:2142 sorry（三缺口见文件内注记） |

**总量级**：闭合靶子 = 证 `yk11_WSEWPCH_core` = 跨 circular/lunar/generic 三支，HOL 底材 ≈ 9,000-10,000 行 tactic。**单波（≤450 行 / 3 轮止损线）不可能，明摆着是多波程序。**

## 4. LA7 现状 sorry census（grep 实测 2026-11-09）

LA7 共 13 条 sorry 定理（含工单三桥在内）：
`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`(:959)、`UNION_AFF_GE_1_2`(:976)、`GENERIC_LOCAL_FAN_AZIM_POS`(:1576)、
`GMLWKPK`(:1868)、`GMLWKPK_ALT`(:1879)、`FAN7_AFF_GT_CONDITION`(:1904)、`FAN_AFF_GT_CONDITION`(:1914)、
`GMLWKPK_SIMPLE`(:1924)、`BGMIFTE`(:2178)、`FAN_PERIMETER_INVARIANT`(:2196)、`FAN_PERIMETER_INVARIANT_CARD_V`(:2204)、
`FAN_PERIMETER`(:2210)、`WSEWPCH`(:2216)。
（:62/:81 两处 "sorry" 是头注文字。）

## 5. 交付物与勘误

- **patch.diff：无**（纯侦察，主仓 tracked 零改动，工作树 clean）。
- **`#print axioms`：不适用**（本车道未改任何定理；验收上限条款"改到的模块独立编译 RC=0"空集满足）。
- **勘误 1（TameLp:928-933 NEEDS 注记）**——建议由下一个动 TameLp 的波（即闭合波）顺带改写，零边际成本。替换文本建议：
  > -- NEEDS（勘误 fspb-bridges-w1 2026-11-09）：本靶的旁路已建成——
  > `yk11_perimeterBound_of_core`（本文件 §9m）把闭合归约到单锚 `yk11_WSEWPCH_core`
  > （WSEWPCH 核 face-和形，陈述见 yk11 注记）。原注记所列三引理已全部覆盖
  > （`Hypermap.face_representation` 真证 / `perimSumFaceArc` 本文件 §4b /
  > `yk10_convexLocalFan` 本文件 §9l.4）；FAN_PERIMETER 不在 yk11 依赖图上。
  > 残余工作 = WSEWPCH 多波程序（wsewpch-w4 lunar 在飞；W6a foundation 排队；
  > W6b KCHMAMG 已落 2-槽形 LA35:24738，OZQVSFF 链未动；W6c 装配）。
- **勘误 2（yk11 §9m 注记，TameLp:10905 附近）**："CIZMRRH（LA3:1881 未证，W3b）"过时 → LA3:2734 已真证（`_p3` 世界）；"KCHMAMG（LA5:5018 未证）"过时 → LA35:24738 `KCHMAMG_thm_p35` 真证（带 hplane/hint 两显式槽）；"ITER kit（LA7:424-476 桩组）"过时 → 该区现为 p7w_* 真证件，LA7 现存桩组见 §4 census。同样建议闭合波顺带更新。
- **交接（给编排者）**：
  1. 本靶的正确推进路径 = 继续既有 WSEWPCH 程序的波序列；**不要**按工单原口径单独派"FAN_PERIMETER 移植"车道（零消费者收益，且已在 W6a 队列里）。
  2. W6b 续波的下一口是 OZQVSFF（HOL ~174 行，local_lemmas.hl:2056；供 KCHMAMG_thm_p35 的 hplane/hint 两槽）——这是当前**唯一无主且单波尺寸**的口子，建议按 WSEWPCH 程序派专波，注意 `_p35` ↔ LA7 词表对齐先侦察。
  3. 勘误 1/2 建议挂在"闭合波"或下一次 TameLp 触碰上，不必单开 docs 波。

## 6. 机器证据（摘）

见同目录 `Evidence.md`（全部 grep/awk 命令与输出）。要点：
- `grep -n sorry lean/Kepler/Text/TameLp.lean` → 仅 :933（靶子本体）。
- `grep -n sorry lean/Kepler/Text/LocalAuto3.lean` → 0 命中（CIZMRRH 真证）。
- LA35 `KCHMAMG_thm_p35` 体内（:24738-24833）grep sorry → 0 命中。
- WSEWPCH HOL 证明跨度：`polar_fan.hl` 3,362 行，WSEWPCH 于 :2213 起、其后无别的 `let … = prove`（至文件尾）⇒ 1,150 行。
