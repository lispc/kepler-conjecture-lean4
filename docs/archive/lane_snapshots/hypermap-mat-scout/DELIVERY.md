# hypermap-mat-scout 交付（2026-11-03）

测量车道：Hypermap 1,299 孤儿岛物化侦察（根 capstone 形状 + 接线边锚表 + 分波工单）。
纯测量，主仓 tracked 零改动（共享 .lake 亦零改动——本轮共享树缺 12 枚 G4 shard
olean，本车道以**私有符号链接农场** `/tmp/hmscout_env/` 绕开，见 Evidence §E）。

## 0. 口径

- 冻结源码 ref：起测 HEAD = `fd3c5651`（2026-11-03 16:54）；**最终读数 HEAD =
  `43b98758`（18:45 落库，viz DB 自报 K_REACH 2,079,707 / 债源 135）**，工作树
  净（localconcl-wiring-w1 等并行波在测量窗口内落库，见 Evidence §E 时间线）。
- **olean 口径 = 测量时刻共享 .lake（脏）**：
  - `Kepler.Text.Hypermap.olean` Oct 10 18:15，源文件最后提交 `43bf4829`（Oct 10
    18:46）→ **模块本体零漂移，岛内读数（1,476 / 闭包覆盖 / 入度）完全可信**。
  - `Kepler.Assembly.olean` Nov 3 12:17（c1 重编版，续 253 后态）；工作树上另有
    并行车道的 Assembly.lean 脏改与本车道无关（未读未动）。
  - 测量窗口内共享树经历半途态→修齐（Evidence §E）：最终口径读数（C1 =
    `logs/hypermap_scout_probe_final.out`）已在修齐后的**纯共享环境**取得，
    仪器双重验证：CALIB K_REACH 2,079,707 / K_SORRIED 135 与 `43b98758` viz
    自报逐位一致；ROOTS157 枚举满 157；HM_ORPHANS_VS_UNION157 = **1,299** 与
    orphan-scout 直方图逐位一致。
  - 岛内读数（模块 1,476/入度/96 出口，Evidence §B）不受窗口漂移影响
    （Hypermap.lean 本体 Oct-10 后未动）。
- 工具纪律：地图/BFS 进程单进程串行、`nice -n 19`；未做 2M DUMP_TREE。
  探针脚本草稿在 `logs/hypermap_island_probe.lean`（岛内，import 仅
  `Kepler.Text.Hypermap`）与 `logs/hypermap_scout_probe.lean`（对锥/union 增量，
  import Kepler + Kepler.Assembly + PackingConcl，口径同 orphan_histogram）。

## 1. 岛内结构（Q1）

**文件**：`lean/Kepler/Text/Hypermap.lean` 12,339 行，HOL `hypermap.hl` 全书
13,575 行 100% 移植（module-map.md:36；文件头注 block 1–18 逐块标注），纯
Mathlib 依赖（6 个 import，无任何 Kepler.* 依赖）。**零 sorry、零 axiom、零
native_decide**（grep 实证）——整岛是已闭合的真证明，无机械证书层。

**env 内模块声明 1,476**：def 178 / theorem 1,292 / inductive 2（`Hypermap`
入度 884、`Loop` 入度 373）/ ctor 2 / rec 2。直方图口径 1,299 孤儿 = 1,157 thm
+ 138 def + 4 struct 边角 → **~177 声明已在 157 根 union**（= TameLp /
Assembly §2c' 消费的定义层）。

### 结构 = 三层（入度 Top 实测）

| 层 | 内容（module 内入度） |
|---|---|
| **定义层 hub**（已入 union） | `structure Hypermap`(884)、`Loop`(373)、`faceMap`(318)、`nodeMap`(300)、`darts`(275)、`orbitMap`(185)、`Loop.darts`(183)、`edgeMap`(175)、`node`(169)、`IsNormalFamily`(136)、`Loop.map`(117)、`face`(113)、`complementIndex`(101)、`hypP`(93)、`atom`(90)、`hypY`(86)、`edgeWalkup`(82)、`hypZ`(80)、`PermutesOn`(69)、`headOfAtom`(69)、`hypM`(68)、`finalLoops`(50)、`IsRestricted`(41)、`IsMarked`(30)… |
| **定理层**（孤儿主体） | 轨道/成分/计数 → walkup → Euler 型计数链（FOAGLPA/SGCOSXK）→ Jordan 曲线（LIPYTUI）→ 商超映射/Iso（XWCNBMA/STKBEPH）→ 受限超映射/transform 机器 → 章主定理 **AQIUNPP1** |
| **出口级定理**（入度 0，全 96 枚） | 见下表 Top |

### 出口级定理（入度 0 闭包 Top 12，岛内探针实测）

| 闭包 | 定理 | HOL 原名（hypermap.hl） | 章外 HOL 消费者 |
|---:|---|---|---|
| **1,205** | `Hypermap.normal_family_transform` | `lemma_normal_family_transform`(13152) **章主定理** | **`more_tame_concl.hl:286  let AQIUNPP1 = Hypermap.lemma_normal_family_transform`** |
| 1,035 | `Hypermap.parameters` | `lemmaParameters`(12217) | `more_tame_concl.hl:276  QRDYXYJ` |
| 283 | `Hypermap.faceCollection_eq_and_iso_of_card_le` | `lemmaSTKBEPH`(10498) | `more_tame_concl.hl:428  STKBEPH_hypermap` |
| 215 | `Hypermap.node_outside_dartsOfFamily` | (12659) | 章内 |
| 200 | `Hypermap.mem_node_of_atomChoice_mem_node_quotient` | `lemma_in_node3`(9944+) | 章内 |
| 174×2 | `tailOfAtom_eq_iff_of_mem_atom` / `eQuotientPerm_via_atomChoice` | (11507/9489) | 章内 |
| 147 | `Hypermap.mem_finalLoops_iff_darts_eq_face` | `lemma_true_loop`(11266) | 章内 |
| 137 | `Hypermap.nodeMap_free_loop` | (8983 区) | 章内 |
| 89 | `Hypermap.isNormalFamily_finite_and_card_le` | `lemma_finite_normal_loops`(8287 区) | `more_tame_concl.hl:423  ZBHENEI_hypermap` |
| 60 | `Hypermap.darts_card_le` | `lemmaTGJISOK`(1228) Euler 型界 | 章内 |

- **章收口形态**：不是单一定理而是「transform 机器」末端束——`parameters`、
  `exists_hyp_q`（hypQ）、`hqymrtx`（lemmaHQYMRTX，270 行平面性主论证，闭包 954）、
  `normal_family_transform`（AQIUNPP1，闭包 1,205）四者共享 95% 机器闭包；
  Jordan（LIPYTUI 闭包 642）与 Euler（FOAGLPA 337 / SGCOSXK 345 / TGJISOK 60）
  是**章内中间件**（全部 ⊆ AQIUNPP1 闭包；HOL grep 证实章外无直接消费者）。
- **六出口 union 岛内覆盖 1,257 / 1,476（85.2%）；全部 96 出口 union 1,447
  （98.0%）；余 29 声明是任何定理闭包都够不着的纯定义/结构件**（含被移植方
  有意跳过的区域对应物）。
- **保真备注**：HOL `tame_general.hl` 消费 `Hypermap.lemmaZHQCZLX`，而 Lean
  移植**有意跳过**该件（头注 block 2 skipped 段："standalone side fact"）——
  若未来 tame_general 章接入，此处需补移植（SF 提案素材，非本波）。

### HOL 角色与 Assembly 占位对应

HOL 侧：`hypermap.hl` = DSP 第 4 章超映射核心层；其定理层的**唯一章外消费者**
是 tame 章结论层 `more_tame_concl.hl`（6 个直接别名，见上表 + :257 注释掉的
HQYMRTX）与 `tame_list.hl`（list-hypermap 版 AQIUNPP1/DANGEYJ，经
`transform_assumption_v2` 承接）→ `reduction2.hl:1070` 消费 `Tame_list.AQIUNPP1`。

Lean 侧对应：

| HOL | Lean | 状态 |
|---|---|---|
| `more_tame_concl.hl` 6 别名 | **无对应（= 本波要造的 capstone）** | Hypermap 定理层孤儿根因 |
| `tame_list.hl` list 版（transform_assumption_v2） | `TameSpine/TameList17.lean:135 transformAssumptionSpine`（def，假设占位）+ `TameList72.lean:551 DANGEYJ_concl（_hta 未用假设）` | **TameSpine 岛 75 文件在 import 宇宙外**（orphan-scout A′ 段） |
| fan→hypermap（COMPONENTS_HYPERMAP_OF_FAN） | `TameLp.hypermapOfFan` + Assembly §2c' MQMSMAB 桥（B3/B4） | 已接（只到十二合取层，未下探定理层） |
| tame 文字章 capstone | Assembly §2b（消费 TameSpine **定义 twin**「体逐字同体」重声明） | 断桥：§2b ≠ TameSpine 本体 |

## 2. 为什么被孤儿化（Q2）

1. **直接 importer 仅 6 个**（grep `import Kepler.Text.Hypermap`）：
   `Kepler.lean` / `Kepler.Assembly` / `Kepler.Text.TameLp` /
   `Kepler.Text.TameSpine.TameList1` / `TameList2` / `Kepler.Text.Fan`。
   全部只消费**定义层**（structure 字段、`orbitMap`、`nodeSet` 等）与一枚
   非退化引理（`Hypermap.lemma_node_nondegenerate`，Assembly §2c' 桥层 :2408）。
2. **定理层 in-repo 消费者 = 0**：`Assembly`/`LocalConcl`/`LocalBridge` 里
   `Hypermap` 名字 grep 零命中（LocalConcl/LocalBridge 完全无 Hypermap 引用）。
3. **不是「漏接」而是「下游本体未接入」**：HOL 定理层的下游（more_tame_concl
   别名层）在 Lean 的对应物是 TameSpine 岛的 `transformAssumptionSpine`
   假设占位——而 TameSpine 岛本身 75 文件在 import 宇宙外，Assembly §2b 只
   消费它的**体逐字 twin**。所以 Hypermap 定理层与脊柱之间隔着**两层断桥**：
   `Hypermap(定理层) ←✗ TameSpine 岛 ←✗ Assembly §2b twin`。
4. 由此，物化策略 = 两段：**先给章结论出口层开根**（本车道工单，把 Hypermap
   这一层 1.2K+ 真证明显形入树），**下游接线留给 §2-16**（TameSpine 岛接入
   时 `transformAssumptionSpine` discharge 即自动消费本波根）。

## 3. 根 capstone 设计（Q3，核心交付）

### 候选 1（推荐）：`HypermapConcl` 五出口章结论根

**文件**：新建 `lean/Kepler/Text/HypermapConcl.lean`（范式 = PackingConcl 的
ASSEMBLY file 约定，namespace `Kepler.Text`，仅 `import Kepler.Text.Hypermap`
——纯 Mathlib 面，零环风险）。内容 = HOL `more_tame_concl.hl:276-428` 五个
tame 章别名的 **Lean 正名移植**，每条 verbatim `:= Hypermap.<原名>`（零 sorry、
零新数学、零陈述重铸——HOL 别名层本身零内容，Lean 直译）：

```lean
import Kepler.Text.Hypermap
namespace Kepler.Text

/-- HOL `more_tame_concl.hl:276  let QRDYXYJ = Hypermap.lemmaParameters`。 -/
theorem QRDYXYJ {α : Type*} [DecidableEq α] (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :=
  H.parameters hmark hLnot   -- （陈述逐字取 Hypermap.parameters，别名体）

/-- HOL `more_tame_concl.hl:286  let AQIUNPP1 = Hypermap.lemma_normal_family_transform`
（章主定理；HOL reduction2.hl:1070 经 Tame_list.AQIUNPP1 消费）。 -/
theorem AQIUNPP1 {α : Type*} [DecidableEq α] (H : Hypermap α) {NF : Set (Loop α)}
    {hnf : H.IsNormalFamily NF} {L : Loop α} {x : α}
    (hmark : H.IsMarked NF hnf L x) (hLnot : L ∉ H.finalLoops NF) :
    H.IsNormalFamily (H.familyTransform hmark hLnot) :=
  H.normal_family_transform hmark hLnot

/-- HOL `more_tame_concl.hl:423  let ZBHENEI_hypermap = Hypermap.lemma_finite_normal_loops`。 -/
theorem ZBHENEI_hypermap … := H.isNormalFamily_finite_and_card_le …

/-- HOL `more_tame_concl.hl:425  let XWCNBMA_hypermap = Hypermap.face_quotient_lemma`。 -/
theorem XWCNBMA_hypermap … := H.iso_quotientHypermap_faceCollection …

/-- HOL `more_tame_concl.hl:428  let STKBEPH_hypermap = Hypermap.lemmaSTKBEPH`。 -/
theorem STKBEPH_hypermap … := H.faceCollection_eq_and_iso_of_card_le …

end Kepler.Text
```

**根注册**（波内随同改，2 行级）：
- `lean/scripts/global_reach_map.lean:179-181` manual capstone 清单 +
  `lean/scripts/orphan_histogram.lean:182-184` 同清单 → 各加 5 名
  （`Kepler.Text.AQIUNPP1` 等；或最小化：只加 `AQIUNPP1` 单根，见候选 2）。
- `lean/Kepler.lean` +1 行 `import Kepler.Text.HypermapConcl`（进宇宙）。
- 文档：`docs/module-map.md` 行 36 补一句、`docs/e2e-reachability-map.md`
  章根清单 +1 行、TSV 重生成。

**预期 K_REACH 增量（官方口径实测，logs/hypermap_scout_probe_final.out）**：
`FIVE_HOL_VS_UNION157 increment = 1,143`（vs e2e 锥 1,146；全部 1,143 落在
Hypermap 模块内 `hmCover=1143`，岛外 `nonHmInc=0`）。对照孤儿账本：
1,299 → 落地后余 156（其中 29 为任何定理闭包都够不着的纯定义/结构件）。

**下游 rewire**：**本波无 Assembly 改动**（§2 无诚实占位可接——c1 的「一行
rewire」此处不适用，禁止造边）。真消费点 = §2-16 TameSpine 岛接入时
`TameList17.transformAssumptionSpine` 的 discharge（HOL `AQIUNPP1_list`
"done modulo AQ assumption" 的填实位）；本波根即该日的消费对象。

### 候选 2（最小单根）：`AQIUNPP1` 单出口

同文件只放 `AQIUNPP1`（HOL 锚 ：286；Lean 移植的章主定理）。实测增量 =
`AQIUNPP1_ONLY_VS_UNION157 = 1,045`。比候选 1 少 98 节点（差 = STKBEPH/XWCNBMA
商-同构族 + parameters/hqymrtx 分支不在其闭包内）。适合「先单根探闸、五别名
随后补」的保守落地。

### 候选 3（可选波 2）：全出口扫尾（96 别名）

`HypermapConcl` 附 96 个入度 0 定理的逐一 verbatim 别名（每条 docstring 带
hypermap.hl 行号锚）。上限 = 全候选并集 1,144 + 剩余叶子增量 ≈ **+1,270**
（全出口 union 岛内 1,447 − 已在 union 的 177；27 枚叶子不在五出口闭包内）。
锚密度足够（每个定理都有 HOL 原名），但 96 条别名的工作面 ≈ 机械批量；建议按
c1「搬债显形」模式作为波 2，与 LA35（§2-14）合并评估优先级。

### 禁造边自检

三候选的每条边都是「新文件 → Hypermap.lean 既证定理」的 verbatim 别名 +
HOL `more_tame_concl.hl` 逐字锚；无一条边声称脊柱当前消费它。下游
（TameSpine/Assembly）侧只引用既有断桥事实，不新增假设。

## 4. 公理面预判（Q4）

- **K_SORRIED 增量 = 0（结构性保证 + 实测双证）**：Hypermap.lean 零 sorry 行
  （grep=0）且 import 面纯 Mathlib → 任何候选闭包的 Kepler 部分全在本模块内
  （岛内探针 nonHmMods 空，逐候选实证）；主探针逐候选 `sorriedInc=0`、
  `FIVE_HOL sorriedInc=0`、`UNION_CAND sorriedFresh=0`、
  `AXIOMFACE incrementSorriedNames 0`。
- **K_AXIOM 624 护栏：零影响**：`AXIOMFACE incrementAxioms 0`、
  `incrementNativeDecide 0`；模块无 axiom 声明、无 native_decide（grep=0）。
- CALIB 对表：`CALIB K_REACH 2,079,707 / K_SORRIED 135`，与 HEAD `43b98758`
  viz 自报逐位一致（仪器验证 PASS）。参考线：UNION157 K_SORRIED_TOTAL 171
  （= 锥 135 + 既有 LocalConcl/LA shim 债 36，非本波产生）。

## 5. 落库工单（Q5）

**波 1（HypermapConcl 章结论根，单车道）**

| 项 | 内容 |
|---|---|
| LANE_FILES | `lean/Kepler/Text/HypermapConcl.lean`（新，~120 行）/ `lean/Kepler.lean`（+1 import）/ `lean/scripts/global_reach_map.lean`（manual 清单 +5）/ `lean/scripts/orphan_histogram.lean`（同）/ `docs/e2e-reachability-map.md` + TSV（重生成）/ `docs/module-map.md`（1 句） |
| 闸 | 标准：新文件 standalone（RC=0 / 0 error / **0 sorry**）+ `#print axioms Kepler.Text.AQIUNPP1` 标准三无 sorryAx + 地图重生成对账（UNION K_REACH 增量 = §3 测值 ±漂移带）。c1 REWIRE 闸（`THM=` 单根 Built 核查）模式可复用于单根冒烟 |
| 预估 agent 时 | ~0.5–1h（全别名 verbatim，无证明内容；TSV 重生成占大头）。验收数 = K_REACH +1,143 / K_SORRIED +0 / 孤儿 1,299→156 |
| 风险 | 近零（零 sorry 面如被破坏立即可见）；唯一注意 = 别名定理的 implicit/instance 绑定逐字对齐（`[DecidableEq α]` 显式带出） |

**波 2（可选，全出口扫尾 ~+270 净增量）**：96 别名批量波 + ZHQCZLX 缺口
SF 提案（tame_general.hl 消费、Lean 跳过）。预估 ~1 车道（机械批量）。

**波 3（架构，另裁，不在本单）**：§2-16 TameSpine 岛接入 →
`transformAssumptionSpine` discharge（消费本波根）→ Assembly §2b twin ↔
本体接通 → e2e 直源 −N。这是「把 tame 文字章接进脊柱」的另一半。

## 6. 推荐（一句话）

**落候选 1（五出口 HypermapConcl 根）**：K_REACH **+1,143**（实测 vs 157 根
union，全数落在 Hypermap 模块），K_SORRIED **+0**、K_AXIOM 624 不变；孤儿账本
1,299 → 156；单车道 ~0.5–1h，波 2 可选全出口扫尾再 +~127（上限 1,270）。

---
测量日志：`logs/hypermap_scout_probe.out`（对锥/union 增量）、
`logs/hypermap_island_probe.out`（岛内 1,476/入度/96 出口）、
`logs/*.lean`（探针草稿，未入仓）。
