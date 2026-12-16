# DELIVERY — lane `jcajydu-rxbridge`（jcajydu 战役跨型桥波：rxNumTransport 填证）

日期：2026-11-09。基线：编译时 HEAD `9916a1a7`，patch 相对落盘时 HEAD `44640927`
（编排者并行落库致 HEAD 两次漂移；patch 只含新增文件，`git apply --check` PASS）。
主仓 tracked **零改动**（`git status` 除本 lane 未跟踪新文件与并行 lane 文件外为空）。

## 0. 一句话

把 `JcajyduShell.rxNumTransport`（c1 车道立的跨型桥槽，JCAJYDU.hl:55-73 跨型段）
从"槽"变"真证"：新模块 `Kepler.Text.TameSpine.JcajyduRxBridge`（532 行，单批），
主定理 `rxNumTransportBridge {α} [DecidableEq α] : rxNumTransport α` **全闭合**（零额外
前提），独立编译 RC=0，公理验收 = 标准三 `[propext, Classical.choice, Quot.sound]`，
零 sorryAx。**不依赖 reduction 链**（c1 外推"~300-600 行、可与 J0 并行"成立；
实际 532 行，见 §4）。

## 1. 交付物

| 件 | 位置 | 状态 |
|---|---|---|
| 新模块 | `lean/Kepler/Text/TameSpine/JcajyduRxBridge.lean`（532 行） | patch.diff（相对 `44640927`），`git apply --check` PASS |
| 桥本体 | `rxNumTransportBridge : rxNumTransport α`（HOL JCAJYDU.hl:57-73 打包） | 真证，标准三 |
| 编码件 | `rxElementsOfListFinite` / `memRxElementsOfList_of_mem_flatten` / `mem_flatten_of_memRxElementsOfList` / `rxEncodeExists`（HOL JXBJOAB :3733 前件） | 真证 |
| MAP MAP φ 运输族（泛型 α） | `rxListOfDartsMap`（map_list_of_darts :3435）、`memRxListOfDarts_iff`、`rxInjOnListOfDarts`（inj_on_dart_of_list :3746）、`rxMapGoodList`（map_good_list :3403）、`rxFindFaceMap`（find_face_map :3450）、`rxHypermapListOfListMap`（hypermap_of_list_map :3493 列表层）、`rxHypermapOfListGIsoMap`（:3486 Iso 形） | 真证，ℕ 先例逐字泛化 |
| nodeSet 轨道像运输 | `isoNodePowComm` / `isoNodeOrbitImage` / `isoNodeSetImageGen`（HOL iso_node_set hypermap_iso.vhl:487；TameList69:455-505 RxOkData 件泛型形） | 真证 |
| 纤维集运输 + num 折算 | `rxFiberMap`（私）、`rxNodesOfListSetMap`（iso_list_good_list_nodes :3570 集合形）、`rxNodesOfListSetEq`（dedup/eraseDups 折算）、`hypermapOfListNodeSetCongr`（hypermapOfList 见证无关性，`rfl` 实证） | 真证 |

验收（AGENTS §1 语言）：编译即执行 `#print axioms Kepler.Text.TameSpine.rxNumTransportBridge`
→ `[propext, Classical.choice, Quot.sound]`，零 sorryAx（compile7.log 全文）。
`rxNumTransportBridge` 的类型即壳模块 `rxNumTransport` def 原样（语句逐字消费
JcajyduShell 槽，无重定义；名字捕获自查 ✓，grep 文内 `rxNumTransport` 仅出现于
类型位置与注释）。

## 2. 深侦节（逐条事实清单——桥需要哪些事实 / HOL 出处 / 树内状态 / 判定）

**槽的解剖**（`JcajyduShell.lean:125-128`，不可改）：给 `L : List (List (Set α))`、
`hL : rxGoodList L`、`hgn : rxGoodListNodes L hL`，产出
`∃ Ln : fgraph ℕ, GoodList Ln ∧ GoodListNodes Ln ∧ (hypermapOfListG L hL).Iso (hypermapOfList Ln hg)`。
即 HOL 壳证明 JCAJYDU.hl:57-73 四件（JXBJOAB + iso_list_good_list +
iso_list_good_list_nodes + GNBEVVU）的打包。逐条事实：

| # | 桥需要的事实 | HOL 出处 | 树内状态 | 判定 |
|---|---|---|---|---|
| F1 | 顶点集 `rxElementsOfList L` 有限 + 单射编码 φ : Set α → ℕ | tame_list.hl:3719 INJ_NUM_EXISTS + :3733 JXBJOAB 前件 | `injNumExists`（TameList5:213）**已泛型移植**；有限性/装配件零在册 | 机械装配（本波落） |
| F2 | dart 表运输：`rxListOfDarts (MAP MAP φ L) = (rxListOfDarts L).map φlift` | :3435 map_list_of_darts（经 :3520 map_list_pairs） | ℕ 单态 `la7_listOfDarts_map`（TameLp:5724）；泛型 `la7_listPairs_map`（:5717）**已泛型**；rx 层零在册 | 机械泛化（TameLp 体逐字，8 行） |
| F3 | φlift 在 dart 表上单射 | :3746 inj_on_dart_of_list | ℕ 私件 `la7_injOn_listOfDarts`（TameLp:5738，本体泛型内容：zip/drop/take/mem_flatten 全泛型） | 机械泛化（~35 行） |
| F4 | good_list 运输 | :3403 map_good_list | ℕ `la7_mapGoodList`（TameLp:5770，本体逐字泛型：`la7_nodup_map_on`（:5329）已泛型 {α β}） | 机械泛化（~25 行） |
| F5 | find_face 运输（node/face 交换义务的核心） | :3450 find_face_map | ℕ `la7_findFace_map`（TameLp:5867，本体逐字泛型：find?_map + Bool.decide_congr + la7_listPairs_map 全泛型）；rx 词表 API（rxDartInFindFace/rxMemDarts_of_mem_rxFindFace/rxFindFace_some 群，TameList67:82-131）已泛型在册 | 机械泛化（~55 行；本波唯一坑：decide 的 Decidable 实例路径须与 rx def 同源 → binder 只留 [DecidableEq α][DecidableEq β]，见 §5-雷区） |
| F6 | 列表层 BijOn + nList/fList 交换 | :3493 hypermap_of_list_map 列表层 | ℕ `la7_hypermapOfList_map`（TameLp:6065，本体逐字泛型：`la7_prevEl_map`（:5542）/`la7_nextEl_map`（:5571）**已泛型 α→β**，deep-侦关键利好）；e-交换支由 pair-swap 自逆 rfl 内联 | 机械泛化（~50 行） |
| F7 | Hypermap.Iso 包装 | :3486 hypermap_of_list_map | ℕ `hypermapOfList_iso_map`（TameLp:6218）；rx 侧四槽 `darts/edgeMap/nodeMap/faceMap_hypermapOfListG`（TameList67:326-355）已泛型在册 | 机械泛化（~55 行） |
| F8 | nodeSet 轨道像运输（iso_list_good_list_nodes 的 Lean 形内容） | hypermap_iso.vhl:487 iso_node_set + :3570 iso_list_good_list_nodes | **同类已两落在册但不可用**：TameList69:455-505（RxOkData 专形，公有）、TameList15:462（isoNodeSetImage，**私**）；泛型非私有形零在册 | 泛型重落（~60 行；TameList69 体逐字泛化，方案已验证） |
| F9 | 纤维集运输 `rxNodesOfListSet (MAP MAP φ L) = (φlift-img) '' rxNodesOfListSet L` | :3570 的 list_of_elements/size 段集合形 | 零在册 | 新写（~55 行；纯集合代数，单射由 F3 供） |
| F10 | num 侧折算：`rxNodesOfListSet Ln = nodesOfListSet Ln`（dedup vs eraseDups 索引集） | :3570 消费 `set_of_list (nodes_of_list L)` | **雷区清障**：Lean 核 4.32 无 `mem_eraseDups`，但 `List.mem_eraseDups` 在 Mathlib Dedup.lean:49 旁路可用；树内先例 TameList2:816 同款 simp 集在册 | 机械（~15 行） |
| F11 | GoodListNodes 的见证无关性（槽结论 ∀hLn' 形） | tame_defs2.hl:33 good_list_nodes（node_set 等式形，与见证无关） | 零在册；但 `hypermapOfList` 构造的四映射字段经 extendPerm 只依赖 dart 表+序列函数，见证差全在证明字段 | `rfl` 实证（proof irrelevance 吸收；本波 `hypermapOfListNodeSetCongr := rfl` 编译即证） |
| F12 | rxG ↔ TameLp 构造在 α=ℕ 的同体折算（Iso 结论槽的右端） | —（同一 def 双拷贝） | rxListOfDarts=listOfDarts、rxFindFace=findFaceDarts、rxESwap=eList、rxNList/rxFList=nList/fList 逐体相同（GoodListDefs:34-66 vs TameList65-66 逐对核对）；结构 proof 字段差由 irrelevance 吸收 | 零成本（`exact`/`rfl` 级 defeq，编译实证） |

**结论**：12 条事实中 9 条机械泛化/装配、1 条泛型重落（F8，方案已验证）、
1 条新写集合代数（F9，~55 行）、1 条零成本折算（F12）。**无一条需要 reduction 链
或新数学**——不触发"桥远大于 600 行"重估触发器；c1 外推量级正确。

## 3. 证明装配对照（HOL 壳段 → 本模块）

JCAJYDU.hl:57-73（`INTRO_TAC JXBJOAB [L]` 起的跨型段）→ `rxNumTransportBridge`：

| HOL 步 | Lean 步 |
|---|---|
| :57 JXBJOAB 取 Ln（INJ_NUM_EXISTS 编码） | `rxEncodeExists L` → φ，`Ln := L.map (List.map φ)` |
| :60-63 iso_list_good_list（good_list 运输） | `rxMapGoodList hinj' hL` |
| :65-67 iso_list_good_list_nodes | `hgnEq`（=hgn 消费点）+ `isoNodeSetImageGen hcommN hbijN` + `rxNodesOfListSetMap` + `rxNodesOfListSetEq` 四步链（注意：HOL 走 iso_number_of_nodes **计数**路线，Lean 树 GoodListNodes 是 nodeSet 集合等式 def，本波改走 iso_node_set **轨道像**路线——语义同源、公理面相同，见 §4-出入2） |
| :69-73 GNBEVVU + iso_trans | `rxHypermapOfListGIsoMap hinj' hL`（Iso 一次给全；RxOKSKC/DAKEFCC/iso_trans 段在壳内已由 c1 处理，不在本桥） |

`hgn`（槽前提）真实消费点 = nodeSet 侧替换（calc 第二步），与槽注释
"`hgn` 供 iso_list_good_list_nodes 内容的 nodeSet 侧义务"一致；`hL` 消费点 =
F4/F6/F7 ✓。

## 4. 与 c1 外推的出入（勘误，机器证据为准）

**出入 1（量级，轻微超）**：c1 外推 300-600 行，实际 532 行（含 55 行头注 +
12 行审计锚）。超 c1 上限不超 AGENS §7 的"~450"软线 18%；对照 SCOUT §6 记档的
TameSpine 现行节奏"300-650 行/批"，在制式区间内。532 行全部一次成形编译
（7 轮编译的失败均为机械语法/实例匹配问题，无一轮结构性卡死——§7 止损条件未触发）。
如实记档，编排者可裁量。

**出入 2（路线，利好）**：c1 §5 设想的桥内容 = "MAP MAP φ 保持性 + iso + num 侧组装"
，并暗示 iso_list_good_list_nodes 沿 HOL 原路（number_of_nodes 计数）。实测
Lean 树 `GoodListNodes`（TameCorrList:88）是 **nodeSet 集合等式 def**（非计数），
计数路线需要 `Set.InjOn.ncard_image` + iso 计数件（TameList15 有私有形）——
本波改走 iso_node_set 轨道像形（TameList69:455-505 已验证的泛型化），**更短且
公理面相同**。HOL 语义等价（good_list_nodes 的两条刻画在 RxOKSKC.hl:723-783 同章）。

**出入 3（坑，记档）**：`decide (d ∈ listPairs l)` 的 Decidable 实例路径对上下文
敏感：rx def（T66，上下文仅 [DecidableEq α]）走 DecidableEq 派生路径；本波初版
给了 [BEq β][LawfulBEq β] binder，`show`/`rw` 与 def 烘焙实例不匹配 → 编译失败。
修复 = 泛型运输族 binder 只留 [DecidableEq α][DecidableEq β]（BEq/LawfulBEq 由
DecidableEq 派生，与 def 同源）。**后续任何 rx 层泛型化批次的同名雷区**。

**补充发现（利好）**：(a) `la7_prevEl_map`/`la7_nextEl_map`/`la7_listPairs_map`/
`la7_nodup_map_on` 在 TameLp §10 **已泛型 α→β**，直接消费，无需泛型化重落；
(b) `List.mem_eraseDups` 在本 Mathlib 在册（核 4.32 只有 nil/cons/append 形）；
(c) TameList15:462 的 isoNodeSetImage 私件证明模式与本波 isoNodeSetImageGen
逐段同构（交叉验证）。

## 5. 编译与验收记录

纪律：`cd lean && nice -n 19 lake env lean <单文件>`，严格串行，前置
`vm_stat | head`；**无 `-o`**（c1 同款偏差：输入文件在仓根外时本机 lake 拒绝
`-o`，产物证据 = RC + log）。**7 轮编译**（compile1-7.log 全文在 logs/）：
compile1-6 为机械修复（Iff-形 ofFinset、hpred 的 hcd' 补步、cases-点名形、
hE 的 mem/eq 形、[BEq β] binder 撤除、show 图形 β-指标修正），compile7
**RC=0**，输出仅公理锚一行：

```
'Kepler.Text.TameSpine.rxNumTransportBridge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

探针辅助（probe1-3.lean）：核 4.32 `eraseDups_cons` 形状确认；`List.mem_eraseDups`
存在性确认（经 TameList2:816 用例）；comp-vs-beta / folded-vs-unfolded
rxFindFace defeq 确认（隔离 :187 雷区用）。纪律 grep：
`grep -rn '^axiom [A-Za-z_]' lean/Kepler/` 现有命中 3 条均为**既有注释散文**
（LocalConcl.lean:543/:1166、PackingConcl.lean:151，"axiom face on the axprobe
sample"句首），非声明；`grep -rn 'def .*: *Prop *:= *sorry'` 命中 1 条为
PackingAuto21.lean:412 注释散文。本波文件内 axiom/sorry/admit/native_decide
出现处仅注释两行（:34/:530）。环安全：imports = TameList5 + JcajyduShell +
TameLp；import 链 grep 零 `^import Kepler.Assembly$`（GoodListDefs 非环底座，
P6-C 同款）。

## 6. UNRESOLVED

1. **行数 532 > 450 软线**：如 §4-出入1，全部为机械修复轮，无结构风险；
   编排者若要求硬裁，可把 §2 运输族拆 `JcajyduRxBridgeBase.lean` +
   桥本体 `JcajyduRxBridge.lean` 两文件（~300 + ~230），代价 = 多一个 olean
   依赖节点。本波不单方面拆。
2. **HEAD 漂移**：编译基线 `9916a1a7`、patch 基线 `44640927`（并行 c2 车道
   `JcajyduBetwnBase.lean` 同时在树）。本模块 imports 的三件 API 面在两 HEAD
   间未变（patch apply 实证）；**落库后建议编排者重跑一次单文件编译**作终验。
3. `rxNumTransportBridge` 落库后，J5 Assembly 收口波（`Assembly.jcajydu := 
   jcajyduShell restrictedHypermapsArePlaneGraphsV4-reduction5-孪生 rxNumTransportBridge 
   H hres` + 三桥折算 + 删 sorry）的前置即剩 num 层 reduction 链（J0-J4）；
   本波不触碰 Assembly（边界纪律 ✓）。

## 7. 对表建议（编排者）

- `docs/priority-queue.md` §1：jcajydu-rxbridge 桥波 → 已交付（本 DELIVERY）；
  §8 日志一条：rxNumTransport 槽已真证闭合，J 战役攻击面收缩为
  **num 层 reduction 链 + J5 收口**（Set 层槽已由壳胶水自动跟随）。
- 出入 3 的实例路径雷区建议入 TameSpine 批注雷区清单（供后续泛型化批次复用）。
- J 战役规模重估无需触发：深侦结论与 c1 外推同量级，桥不依赖 reduction 链。
