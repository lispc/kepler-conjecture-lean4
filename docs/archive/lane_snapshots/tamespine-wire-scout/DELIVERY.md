# DELIVERY — lane `tamespine-wire-scout`（TameSpine 岛接入·波 3 侦察）

- 仓库：~/repos/kepler-conjecture-lean4，基线 HEAD `d0c5f34b`（开工/收工均复核）
- 日期：2026-11-04；主仓 tracked 零改动（纯侦察，收工 porcelain 净）
- 交付：本文件 + Evidence.md + logs/（5 份扫描日志）

---

## 0. 结论速览（5 条）

1. **HOL AQ 前置事实：走的是路径 (i)——原书在 reduction2 消费前已把 AQ assumption 无条件闭合。** `transform_assumption_v2_lemma : !L. transform_assumption_v2 L` 在 `reduction2.hl:806-848` 由 AQ1–AQ13 章（AQ1/AQ23/AQ4/AQ56/AQ7–AQ13.hl）装配证毕，早于 `reduction2.hl:1070` 对 `Tame_list.AQIUNPP1` 的消费；concl 层（more_tame_concl.hl:286）直接换绑 `Hypermap.lemma_normal_family_transform`。**已批"条件式接入"的形状与原书兼容且可升级**：岛内暂无该闭环引理的移植（grep 零命中），波 1 保持 `_hta` 走是正确形状；波 2 可沿 AQ1–13 链做 `transformAssumptionSpine` 的 discharge 升级（仅记录，另发）。
2. **环路发现（改形发现，最重）：已批通路 (a)「LocalConcl 侧消费边」对 74/75 岛文件不可实现。** 编排者底账「岛内 0 处 import LocalConcl → LocalConcl 侧 import 岛无环」漏了传递边：**`Kepler.Assembly.lean:41` 直接 import `Kepler.Text.LocalConcl`，而岛 5 文件 import Assembly** → 实测传递路径 `TameList1 →(TameList1.lean:37) Assembly →(Assembly.lean:41) LocalConcl`。故 LocalConcl 反向 import TameList17/72/GoodGraph/Keystone 等一律成环。**唯一合法例外：TameOpposite1**（只 import TameLp，TameLp 闭包实测不含 LocalConcl/Assembly）。
3. **波 1 诚实形状 = 宇宙入岛（Kepler.lean 3 行 import）+ LocalConcl 零改动。** 且实测 LocalConcl 侧（含 90 件 `*_discharged` 注册表 + 8 个 capstone）对岛内全部出口层（TameList72 DANGEYJ 系、TameList17 spine 系、GoodGraph/Keystone 骨架件、TameOpposite1 opposite 系）**零对应锚**（grep opposite 于 LocalConcl 仅 1 处注释命中、LocalAuto3 为 0）——按「禁造边」铁律全部记「无锚，波 1 仅入宇宙不接线」。TameList17/72 出口的消费若立项，唯一合法形状 = AzimBridge 式独立桥文件（两侧共同下游，不成环）= 已批决策中的备选，波 2 另发。
4. **撞名全绿：** 岛 75 文件全部在 `namespace Kepler.Text.TameSpine`（与 LocalConcl 的 `Kepler.Text` 不同层全名）；岛 899 公开声明 vs LocalConcl 闭包 97 模块公开声明——简单名交集 **0**、namespace 前泄漏 **0**、岛内跨文件重复 **0**；全仓 import 图 0 环（Hypermap/LocalAuto3/TameLp 共享依赖无环确认）。LocalConcl:430 区先例（`scsBasicV39` 同全名硬撞）与 :451 区（LA7 同全名硬撞）风险形状在本次接入面**不存在**。
5. **TameList16 七 sorry：全部为移植/组装债，无一件是数学 NO-GO；无 self-copy 孪生（陈述唯一）。** 依赖序 #1(:605)→#2(:692)、#4(:776)/#5(:786)→#6(:808)→#7(:831 收口步)、#3(:723) 独立。合计估 **85–175 行**。三处已有 2-strike 史，工单按「每站点再 2-strike 止损」执行。

账实核对：全岛裸 sorry 恰 7 个、行号逐一吻合底账（:605/:692/:723/:776/:786/:808/:831）；**文件数修正：岛 = 75 文件 = TameList1-72 + GoodGraph + Keystone + TameOpposite1**（底账写「TameList1-72 + GoodGraph + Keystone」漏计 TameOpposite1，实测 75，logs/dag_cycles_closure.log）。

---

## 1. 任务 1：HOL AQ assumption 满足路径（file:line 证据链摘要，全链见 Evidence.md §1）

**裁决：路径 (i)。** 原书在 reduction2 消费前已闭合，非条件式带到终局。

- 定义：`tame_defs2.hl:568-571` `transform_assumption = new_definition'`：`transform_assumption_v2 L <=> !N r x. good_list /\ good_list_nodes /\ marked_list L N r x ==> marked_list L (ntrans L N r x 1) (rtrans L N r x 1) x`（注释自承 "This needs to be proved as a theorem"）。
- **闭环：`reduction2.hl:806-848`** `transform_assumption_v2_lemma : (!L. transform_assumption_v2 L)`。证体结构：final_list 分支（ntrans_id/rtrans_id）→ 展开 marked_list → 依序 INTRO_TAC `Aq1.AQ1`(:821)、`Aq23.AQ2/AQ3`(:822-823)、`Aq4.AQ4`(:824)、`Aq56.AQ5`(:825)、`Aq56.AQ6`(:830)、`Aq7.AQ7`(:831)、`Aq8.AQ8`、`Aq9.AQ9`、`Aq10-13`(:838-840)。AQ 章文件在 `reference/flyspeck/text_formalization/tame/`（AQ1.hl、AQ23.hl、AQ4.hl、AQ56.hl、AQ7.hl…AQ13.hl 实存）。
- 消费点：`reduction2.hl:1042-1070` `elements_of_list_ntrans`——假设槽 `transform_assumption_v2 L` 已被注释（:1045 `//` 前缀），改在 :1057-1058 以 `REWRITE_TAC[transform_assumption_v2_lemma]` 现场重导；:1070 `MATCH_MP_TAC Tame_list.AQIUNPP1`（ tame_list.hl:9990-10002，其自身 `transform_assumption_v2 L` 前提由 ASM_MESON 经该闭环引理消去）。同型现导先例 reduction2.hl:866-867。
- 终局层：`more_tame_concl.hl:286` `let AQIUNPP1 = Hypermap.lemma_normal_family_transform`（hypermap.hl:13496 同名绑定）——concl 层直接消费 hypermap 级引理，不再见 AQ 假设；:288/:294/:303 的 "done modulo AQ assumption" 标注指其陈述面，闭合走上述 lemma。
- **Lean 侧现状**：岛内 `transformAssumptionSpine`（TameList17.lean:135）为条件式 def；下游 TameList72.lean:551/563/615 带 `_hta`。岛内 grep AQ1–13 / 闭环引理名：**零命中**（无 `transform_assumption_v2_lemma` 的移植件）。
- **波 1 判定**：已批「条件式接入（保持 def、消费带 `_hta` 走、不声称 discharge）」与原书事实相容——原书闭合路径（AQ1-13）存在且形式化自包含，故条件式是**可升级的诚实形状**而非永久前提。波 1 不需要也不应该试图闭合 `_hta`（闭合件 = AQ1-13 链移植，属波 2 LV 流水线批量，仅记录）。

## 2. 任务 2：岛内 DAG、出口清单、最小根集、消费边候选

### 2.1 DAG（实测，logs/dag_cycles_closure.log）

- 岛 75 文件：TameList1→2→…→72 近线性链；分叉边仅 4 组：T24→GoodGraph、T29/T30→LocalAuto3、T58→T56（跳过 57）、TameOpposite1→TameLp。
- 岛对外 import 集（实测修正底账）：`Kepler.Assembly`×5（T1:37/T2:63/T3:72/GoodGraph:43/Keystone:36）、`Hypermap`×2（T1/T2）、`TameLp`×5（T1/T2/GoodGraph/Keystone/TameOpposite1:52）、`LocalAuto3`×2（T29/T30）。岛内互引 73 边、零外部 importer（唯一外部引用 Assembly.lean 为 docstring 引用，非 import）。
- 顶层文件（岛内无人 import）＝最小根集：**{TameList72, TameList57, TameOpposite1}**。Kepler.lean 追加此 3 行即传递带入全部 75 文件（T72 链含 1-56、58-72 + GoodGraph + Keystone；57 与 TO1 为独立支）。
- 全仓 import 图 DFS：**0 环**（共享依赖 Hypermap/LocalAuto3/TameLp 无环确认）。

### 2.2 环路发现（改形，详见 §0.2 与 Evidence.md §3）

Assembly.lean:41 `import Kepler.Text.LocalConcl`（:42 PackingConcl）×岛 5 文件 import Assembly ⇒ 岛闭包 ⊇ LocalConcl 模块（T72/T57 闭包实测含之，TameOpposite1 闭包不含）。LocalConcl→岛 的任何直接边，除 TameOpposite1 外全部成环。**备选形状（独立桥文件 M：import 岛根 + import LocalConcl，M 为共同下游）经实测是唯一非环消费形状。**

### 2.3 出口清单（波 1 盘点对象）

| 文件 | 出口（file:line） | 性质 |
|---|---|---|
| TameList72 | `SPLIT_NORMAL_LIST_CASES`(:485)、`DANGEYJ_concl` def(:551，带 `_hta/_hgn`)、`DANGEYJ_step`(:562 私)、`DANGEYJ`(:614) | 章结论出口层 |
| TameList17 | `transformAssumptionSpine`(:135)、`markedListMarked`、`aqiunpp1`(:197)/`aqiunpp2`(:208)/`aqiunpp3`(:256)、`transformListPair` | spine 层（条件式） |
| TameList57（悬空支） | `injOnListOfFaces`(:114)、`injOnListOfDarts`(:132)、`tl_eqNil`(:145)、`finalListPowerFn`(:175)、`size2Cons`(:191) | 地基件 |
| GoodGraph | `FinalGraphSpine`(:71)、`AllUniqSpine`(:74)、`GoodFacesV3Spine`(:83)、`VerticesSet2EqSpine`(:89)、`GoodListNodesSpine`(:105)、`GoodGraphV4Spine`(:118)、`goodGraphV4Spine_implies`(:128)、`goodListNodesSpine_iff_tameLp`(:135)、`goodGraphV4Spine_witness`(:145) | 骨架件（已被 Assembly §2b twin 消费：Assembly:2163/:2173/:2200/:2214/:2226——既有边，波 1 不动） |
| Keystone | `hypermapIso_iff`(:53) 等 HypermapIso 六件、`isHypermapOfList_*`(:99/:106/:117/:122) | 骨架件 |
| TameOpposite1 | `oppositeHypermap` 泛型孪生 + 14 件公开定理（plain/simple/connected/nondegenerate/path 系） | 泛型 `Hypermap α`，零 sorry，无 Assembly 污染；与 Assembly 同名件同体孪生（归一登记待 W0，波 1 不动） |

### 2.4 消费边候选（禁造边口径）

- LocalConcl 侧锚普查：`*_discharged` 90 件 + capstone 8 件全部为 ScsV39/V3/SCS-dart 侧陈述；`opposite` 于 LocalConcl 仅 :336 一处注释、于 LocalAuto3 为 0；无任何锚消费 `MarkedListSpineFull`/`ntransSpine`/`DANGEYJ`/`GoodGraphV4*`/`HypermapIso`/`opposite*`。
- **判定：岛内出口 ↔ LocalConcl 侧锚候选边 = 0 条。全部记「无锚，波 1 仅入宇宙不接线」。** 两条记录性说明：
  - TameOpposite1→LocalConcl 是唯一合法 import 方向（不成环），但无锚 ⇒ 波 1 不加（保持 LocalConcl 零 diff），留作波 2 观察件。
  - TameList17/72 出口消费唯一合法形状 = 独立桥文件（备选，波 2 另发），因 LocalConcl 直连成环。

### 2.5 增量口径（浅接）

- **UNIVERSE 增量（浅接口径）= 岛内公开声明 899**（另私有 347 不出 namespace 可见面）。logs/collision_scan.log。
- 模块面（供施工估 build surface）：Kepler.lean 现闭包 705 模块；3 根闭包 4,294；**净新增 3,597 模块**，其中 Interval* 3,416（Assembly 的 Interval.Cases 生成树）、TameSpine 75、LocalAuto* 36、Assembly* 28、Packing* 25、other 17（含 LocalConcl/TameLp/A2QITNPEAGlue/Euler* 等）。**若闸口 cone 从 Kepler.lean 计，模块面跳 3,597；若从已含 Assembly 的根（如 Final）计，则 cone 增量≈岛声明数**——工单步 0 先只读核实 cone 根再落 import 行。
- 底账口径（引述不重测，lake 禁令）：cone 2,081,706 / SORRIED 134 / AXIOM 624。岛 7 sorry 闭后，浅接 SORRIED 增量预期 **0**（岛无其他裸 sorry，普査见 logs/sorry_census.log）；AXIOM 增量预期 0–小（岛各件自述「标准三内」，闸口实测确认）。

## 3. 任务 3：撞名/环路全量验证（logs/collision_scan.log、dag_cycles_closure.log）

- 先例形状复核：LocalConcl.lean:428-:435（caveat 1：LocalAnchors×LocalAuto1 同全名 `Kepler.Text.scsBasicV39` ⇒ "environment already contains" 硬撞）；:451-:455（caveat 4：LocalAuto7 `Kepler.Text.LOCAL_FAN_ORBIT_MAP_EXPLICIT` 与 LocalAuto2 同全名 ⇒ 弃用）。**硬撞类 = 同 namespace 同全名双声明。**
- 全量扫描（岛 75 ∪ LocalConcl 闭包 97）：岛 namespace 前顶层声明（会成为 `Kepler.Text.X` 全名者）= **0**；岛内公开简单名跨文件重复 = **0**；岛公开简单名 ∩ LC 闭包公开简单名 = **0**。⇒ 同型风险不存在；波 1 后全量重扫判据 = 重跑 collide.py 得 0。
- 环路：全仓 0 环；唯一需防的环 = LocalConcl→岛(74 文件)（§2.2，非既有环，是禁造边）。

## 4. 任务 4：TameList16 七 sorry 闭法预勘（陈述、依赖、闭法、估行）

依存：#1→#2；#4/#5→#6→#7（#7 的 ql 支与 #6 独立、但定理收口依赖 #6 的 iso）；#3 独立（被本文件 `goodListNodesQuotient`(:739) 消费，其 sorryAx 现已流入下游 markedListMarked 等）。

| # | 行 | 件（公开/私） | HOL 锚 | 闭法判定 | 估行 | 关键在册原料 |
|---|---|---|---|---|---|---|
| 1 | :605 | `nodeMapQuotient`（公开） | tame_list.hl:9606-9683 | 组装闭（中）：partsNodePower 首步 + getLast 桥 + normal_list 收缩 + inverseNodeMapQuotient(:555 已证) | 10–20 | partsNodePower（:652 已用）、inverseNodeMapQuotient |
| 2 | :692 | `quotientNodeLemma` 大支（公开定理体） | :9685-9790（tame_list.hl:9760 用 Hypermap.lemma_inverse_in_node） | 组装闭（中）：幂分裂 + #1 + 归纳假设 + nodeMap_symm_mem_node | 15–30 | Hypermap.lean:8587 `nodeMap_symm_mem_node`(←hypermap.hl:10254)、:2482 `node_eq_of_mem`(←:2141)、:8592/:8597 power_inverse_in_node×2 |
| 3 | :723 | `goodListNodesCondition2`（公开） | :9792-9845 | 中难组装：node=FST 类双向 + nodeSet/nodesOfList antisymm（免计数同构）；setOf/Finset 换形曾多次止损 | 20–40 | memHypermapOfListNode（批 7）、nodeSet 件 |
| 4 | :776 | P1 `quotientDartAtomChoice`（私） | find_atom_part/atom_choice_part | 组装闭：批 11 件 rw 实例化链 | 15–25 | findAtomSpine/atomChoice（TameList11 在册） |
| 5 | :786 | P2 `quotientDartHeadOfAtom`（私） | head_of_atom_parts | 组装闭 | 10–20 | headOfAtom（Hypermap 块 12） |
| 6 | :808 | `quotientListIsoQuotient`（公开 capstone） | :8223-8363 | NO-GO→组装闭：待 #4/#5；BijOn=atom_list_bij 已就位、node 分量 isoNodeCommOfEdgeFace（批 15）已就位 | 20–35（#4/#5 闭后） | 上两行 |
| 7 | :831 | `markedListIsNodeNondegenerate` ql 支（公开定理体） | :9362-9411 | 中难：ql 侧两相异面（filter>1 第 5 合取）+ good_list-ql Nodup 排重；HOL 原路 dart_of_card_node 章(:8043-8221)未移植——可短路线或移植 1 件 | 15–30 | isoIsNodeNondegenerate（批 14）、goodListNodesQuotient(:739) |

合计 **85–175 行**；全部为 Lean 侧组装/移植债（HOL 全部已证，无需新数学），无 self-copy 孪生件。三处（#1/#3/#6 区）已烧 2-strike——按工单止损纪律执行。

## 5. 任务 5：波 1 施工工单（浅接，步骤×判据×风险）

**步 0（只读预检，不改仓）**
- 核实闸口 cone 根模块（决定步 2 落点口径：Kepler.lean 直加 = 3,597 模块 build 面 vs Final/Assembly 根 = 0 新模块）。判据：根模块记录在案；基线 cone/SORRIED/AXIOM（2,081,706/134/624）登记。
- porcelain 确认净。

**步 1（TameList16 闭 sorry，先于接线——已批决策）**
- 动作：只触 `TameList16.lean`，按依赖序三线并行：A 线 #3；B 线 #1→#2；C 线 #4→#5→#6→#7。每站点 ≤2-strike，烧完即停（保留 sorry + NEEDS 记账）并上报编排者，**不得带未闭债进入步 2**。
- 判据：`grep -cE "^\s*sorry\s*$" TameList16.lean` = 0；全岛裸 sorry 普查 = 0；单发串行零旗标构建绿；7 个定理名 `#print axioms` ⊆ {propext, Classical.choice, Quot.sound}（下游被污染件同步复probe）。
- 增量：SORRIED −7（岛内口径）；cone 不变（闭债不增声明）。预估 85–175 行。

**步 2（宇宙入岛：Kepler.lean 追加 3 行 import）**
- 动作：`lean/Kepler.lean` 尾部按 DAG 序追加 `import Kepler.Text.TameSpine.TameList72` / `…TameList57` / `…TameOpposite1`（T72 链最深，放最前）。**不触 Assembly/Final/LocalConcl。**
- 判据：构建绿（增量构建次数与步 0 口径一致）；岛 75 文件全数入宇宙（899 公开声明）；`#print axioms` 抽probe岛顶层出口（DANGEYJ、goodGraphV4Spine_implies、oppositeHypermap_connected 等）⊆ 标准三；撞名重扫 = 0。
- 增量（浅接口径）：UNIVERSE +899 岛公开声明；SORRIED +0；AXIOM 预期 +0（若闸口报告新增，逐件归因岛内非三内公理用法）。

**步 3（LocalConcl 消费节 = 零 diff，诚实记账）**
- 动作：**不改 LocalConcl.lean**。原因双实锤：(a) 直连 74/75 文件成环（Assembly:41）；(b) 锚普查 0 条。TameOpposite1 直连合法但无锚，波 1 不加。全部记录于本文件与 Evidence.md；消费立项（桥文件形状）归波 2。
- 判据：LocalConcl.lean diff = 0；本 DELIVERY §2.4 结论被波 2 工单引用。

**步 4（闸序列）**
- 顺：porcelain 净 → 构建绿（单发串行零旗标）→ sorry 普查岛 = 0 → axioms 抽probe → 撞名重扫 0 → cone/SORRIED/AXIOM 闸口复测 → 交付快照更新。
- 回滚预案：步 2 单 commit（或 stash 点），异常即 `git checkout -- lean/Kepler.lean`；步 1 独立成点，互不牵连。

**风险清单**
- R1 步 1 三处 2-strike 史站点（#1/#3/#6）：最大进度风险。止损纪律铁定；若 #6 不闭，#7 收口同步不闭（C 线整体冻结上报）。
- R2 cone 根歧义（步 0 未核清即动步 2）：Kepler.lean 根口径下模块面 +3,597（Interval 生成树为主体），可能触构建时长/农场地界。步 0 前置硬性。
- R3 通路 (a) 与实测冲突（LocalConcl 直连成环）：本侦察不改裁决，只交实测；波 1 按「入宇宙不接线」执行在已批框架内（备选形状本就被记录）。编排者如需翻转通路，属波 2 裁决。
- R4 岛对外边 LocalAuto3（T29/T30）：与 LocalConcl 共享依赖，实测共享无环；无动作。
- R5 TameOpposite1.oppositeHypermap 与 Assembly 同名同体孪生：异 namespace 无撞名；归一登记待 W0，波 1 不动。
- R6 底账微修正：岛文件数 74→75（TameOpposite1）；岛对外 import 集 TameLp 计 5 文件（底账未列 TameOpposite1）。

## 6. 铁律遵守声明

主仓 tracked 零改动（本波未编辑仓库任何文件；scripts 全部置于 /tmp/tws_scout/，输出落本快照 logs/）；未运行 lake/农场/G4/auto_gate/官方地图；未改 docs/queue/TSV/viz；未触其他车道快照（lane_snapshots/ 下仅新建本车道目录）。收工 porcelain 复核见 Evidence.md §7。
