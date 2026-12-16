# DELIVERY — lane `tamespine-wire-w1`（TameSpine 接入波 1 施工）

- 仓库：~/repos/kepler-conjecture-lean4；工单基线 HEAD `b9850894`；开工检得 `9a197e0d`（发车 commit），**收工 HEAD `47e1ddf2`**（在飞期间落库两 commit，本 kit 两目标文件在该区间零变动，`git apply --check` 对 `9a197e0d` 与 `47e1ddf2` 双验 PASS）
- 日期：2026-11-04；主仓 tracked 零改动（全部编辑在 /tmp/tws_w1，kit.diff 对 HEAD `git apply --check` PASS；收工 porcelain 两处 `M`——`lean/scripts/e2e_reach_map.lean`（口径 II 编辑）与 `lean/Kepler/Text/LocalAuto37.lean`——均属并行车道/编排者在飞，本车道未触）
- 交付：本文件 + kit.diff（TameList16 六处闭证 + Kepler.lean +3 import）+ Evidence.md + logs/

---

## 0. 结论速览（5 条）

1. **步 0（R2 cone 根歧义）消解完毕**：cone 仪器 = `lean/scripts/e2e_reach_map.lean`，import 面 = **`Kepler.Assembly` 单根**（root = `Kepler.Assembly.the_kepler_conjecture_from_interfaces`），cone 三指标（K_REACH/K_SORRIED/K_AXIOM）是 **proof-term 闭包**，与 import 面无关。静态实证岛不在其宇宙：Assembly import 闭包 4,247 模块中 **TameSpine 模块 = 0**（logs/step0_asm_closure.txt），且全仓无岛的外部 importer。**⇒ +3 import 后 cone 2,081,706 / SORRIED 134 / AXIOM 624 全部 ±0**。
2. **各入哪个宇宙（+3 import 落点口径）**：(a) **Kepler.lean 根宇宙**：净新增 3,597 模块（3 根闭包 4,294 − 现根闭包 705，logs/step0_module_delta.txt），其中 **Interval\* 3,416（3,412 Cases 生成树 + 4）真被牵入**——岛 5 文件 import Assembly，Assembly import `Interval.Cases.CFWGKMBZ/CQITNPEAx3725403817`；(b) **histogram 宇宙**：`orphan_histogram.lean:39` **import 根模块 `Kepler`**（+ Assembly + PackingConcl）→ +3 import 后岛入其 K_UNIVERSE（ORPHANS 相应机械增长，非债）；(c) e2e cone 宇宙：不变。**附带发现**：仓内未提交的 `e2e_reach_map.lean` 编辑（非本车道，标注"口径 II 2026-11-04 用户裁"）将头部指标剔除 `Kepler.Interval.Cases.*`——若编排者落库，Kepler.lean 面的 Interval.Cases 3,412 从汇报头部消失，步 2 build 面顾虑进一步降级。
3. **步 1 = 6/7 闭**：#1(:605) #2(:692) #4(:776) #5(:786) #6(:808) #3(:723) 全部真实闭证，六件 `#print axioms` **恰 = [propext, Classical.choice, Quot.sound]**（新鲜重检模块内 probe，logs/axioms_fresh.out）；**#7(:831) 2-strike 止损**（见 §2），陈述冻结，sorry 留位 + NEEDS 记账。岛裸 sorry 7 → 1，cone SORRIED 面 134 ±0 不受影响（止损件此前已是 sorryAx，闭 6 件只减不增）。
4. **步 2 完成**：Kepler.lean import 区尾部追加独立块（标记 `-- TameSpine island (wave 1)`）+ `TameList72/TameList57/TameOpposite1` 三行。standalone 构建绿（RC=0 / 0 error，logs/kepler_w1_build.out）。与在飞 w6align（其 hunk `@@ -4,6 +4,7` 头部 LP 区，本 hunk `@@ -112,3 +112,10` 尾部）**零 hunk 冲突**，可顺序合并。
5. **闸序列**：`git apply --check` PASS（两文件）；standalone 双绿（T16 RC=0 余 1 sorry 警告；Kepler_w1 RC=0 零旗标）；六件 axioms ⊆ 标准三；宇宙增量双口径见 §3；SORRIED/AXIOM 静态实证 ±0（全景仪器复测归编排者落库跑）。

## 1. 步 1：六件闭法与 axioms（陈述逐字冻结，只填体）

| # | 行(原) | 件 | 闭法（实际路线） | axioms |
|---|---|---|---|---|
| 1 | :605 | `nodeMapQuotient`（公开） | parts_node_power 首步（`idxOf getLast = len-1` → `p[0] = head!`）+ 幂加法拼 `NM (HD p) = NM^len (LAST p)`；`pow_apply_mem_orbitMap` + NormalListSpine 末合取（node d ⊆ flatten）得 RHS ∈ flatten；flatten 分解 → `partsFlatten` 转 part 载体 → `partsNodeMapHd` + `inverseNodeMapQuotient` mpr（`fList∘eList = NM.symm` 经 `inverseNodeMapList`）收口 | 标准三 |
| 2 | :692 | `quotientNodeLemma` 大支（公开定理体） | 大支幂分裂 `k+1 = len p₂ + (k+1-len)`（rw at hcanc）+ #1（nodeMapQuotient）把 `hcanc` 变形为 `NM^m (nodeMap_ql (LAST p₂)) = LAST p₁`；`powSymmCancel(nodeMap.symm)` + `Equiv.symm_symm` 得 `nodeMap_ql (LAST p₂) = (ivs^m)(LAST p₁)`；dart 封闭经 `node_subset_darts`+`darts_hypermapOfList` 供 ih（m ≤ k）；收口 `nodeMap_symm_mem_node`（对 `node_ql (LAST p₁)`） | 标准三 |
| 3 | :723 | `goodListNodesCondition2`（公开） | **node 轨道 = FST 类**：一步保 FST（`nodeMap_hypermapOfList` + `prevElListPairsSnd` + `la7_findFace_nodup`）归纳到幂；⊆ 用幂保 FST、⊇ 用假设 hcond；轨道集合 = FST 类集（Set.ext）；`nodeSet`（setOfOrbits 像）与 `nodesOfListSet`（FST 类像）两层像相等：FST d ∈ listOfElements（flatten→map listPairs→行元素）与 x ∈ elements→`listPairsMemExists` 出证 dart 双向 | 标准三 |
| 4 | :776 | `quotientDartAtomChoice`（私 P1） | **part = atom 词典**：`memListOfDartsQuotient` 分解 z = LAST p → `findAtomPart` 给 LHS = setOfListSpine p；RHS `atomChoice_eq_atom` 落 `atom (loopOfListSpine r)` → `atomLastP` | 标准三（经 #6 的 `quotientListIsoQuotient` 间接 probe） |
| 5 | :786 | `quotientDartHeadOfAtom`（私 P2） | `memListOfDartsQuotient` 分解 z = LAST p → `headOfAtomParts` 直取（d := LAST p） | 标准三（同上） |
| 6 | :808 | `quotientListIsoQuotient`（公开 capstone） | f := `fun d => setOfListSpine (findAtomSpine L N d)`。BijOn = `atomListBij`（批 11）+ 两侧 darts 集换形（`darts_hypermapOfList` / `Set.Finite.coe_toFinset`）；**edge 分量** = G.edgeMap 展开（`fQuotientPerm⁻¹ * nQuotientPerm⁻¹`，rfl）+ `eQuotientPerm_via_atomChoice` + P1（f x = atomChoice x）+ P2（headOfAtom 不动点）+ **eList 全局性**（`edgeMap_hypermapOfList` 两侧同为 `eList d`）+ GoodList QL 的 eList 封闭（第 3 合取）；**face 分量** = `fQuotient_via_atomChoice` + P1/P2 + `fListQuotient`（f_list QL (LAST p) = LAST p'，p' = nextEl parts p）+ `findAtomPart` + `fListQuotientAlt` + atom 词典（`atomChoice_eq_atom`/`atomEqLast`/`atomLastP`）；**node 分量** = `isoNodeCommOfEdgeFace`（批 15 私件，本文件 :309）共轭 | 标准三 |
| 7 | :831 | `markedListIsNodeNondegenerate` ql 支（公开定理体） | **止损**（见 §2） | 含 sorryAx（诚实，见 probe） |

依赖序执行：A 线 #3、B 线 #1→#2、C 线 #4→#5→#6→#7 —— B/C 线全闭；#3 独立闭。#7 收口依赖 #6（已闭），止损仅 ql 侧支。`#7` 的 `isoIsNodeNondegenerate` 消费步本身已闭（#6.symm 就位）。

## 2. #7 止损记录（2-strike，诚实部分交付）

- **陈述**：`GoodListNodesTl QL → MarkedListSpine → quotientHypermap NodeNondegenerate`（iso 运输步已闭）；止损的是 `hql : (hypermapOfList QL hgood).NodeNondegenerate`（= ∀ d ∈ darts ql, nodeMap_ql d ≠ d）。
- **Strike 1（建模）**：nodeMap_ql d = `eList (prevEl F d)`，F = findFaceDarts QL d。QL 行是**核（core）表**（`quotientListSpine = coreListSpine (N.map partsSpine)`，行元素 = FST (HD part)）；nodeMap d = d ⟺ 前驱 = eList d ⟺ 核行局部周期 2（c_{i-1} = c_{i+1}）。marked 第 5 合取给「每核 ∈ ≥2 行（filter>1）」+ 行 Nodup，但**核的 raw 行成员 ≠ pairs 成员**，双行条件与 z 的轨道（留在 findFace 首行）之间的桥需要计数论证。
- **Strike 2（文献对齐）**：HOL 原路 = `dart_of_card_node` 章（tame_list.hl:8043-:8221，**未移植**）：经 canonical dart 选择 + node 基数 ≥2 闭合。该章移植体量 ~100+ 行，超出波 1 工单预估（15-30 行）与本车道预算；无更短组装路线（hgnq/nodesOfListSet 词典不直接给不动点自由性）。
- **处置**：sorry 留位 + 原 docstring NEEDS 记账保留；`#print axioms markedListIsNodeNondegenerate` = [propext, **sorryAx**, Classical.choice, Quot.sound] 如实入档（logs/axioms_fresh.out）。下游消费（GLQ 链）照常，不新增债面（该件此前即 sorry）。

## 3. 预期增量（双口径）

- **UNIVERSE（工单口径 = 岛公开声明）**：+899（侦察底账）；本车道独立源码 grep（`^(theorem|def|lemma|abbrev|noncomputable def|instance|structure|inductive)`，未含 protected 等修饰形）= **895** 公开 / 347 私有 —— 双口径并陈，差 4 为正则修饰形覆盖差。
- **UNIVERSE（env 常量口径）**：import 三根后 `Kepler.Text.TameSpine` 前缀公开常量 **1,394**（含 .rec/.noConfusion/.sizeOf 等自动伴生）、`_private.…TameSpine` **772**（含方程引理）—— probe 输出 `7721394 = 1394 + 10000×772`（logs/universe_count.out）。HEAD 根闭包口径前值 = 0（75 岛模块全为 Kepler.lean 闭包 net-new，logs/step0_module_delta.txt）。
- **模块面（Kepler.lean 根闭包）**：+3,597 = Interval\* 3,416（Cases 3,412 + 4）+ Graphs.CertShards 580 + TameSpine 75+1 + Assembly 28 + other（logs/step0_module_delta.txt）；口径 II 落库则头部剔除 Cases。
- **SORRIED**：cone 仪器静态实证 134 ±0（岛 0 件在 Assembly 闭包）；岛内口径 7 → 1（−6）。全景复测归编排者落库跑（本车道按工单未跑 auto_gate/官方地图；且 e2e_reach_map.lean 正被并行编辑中，此刻跑=测移动靶）。
- **AXIOM**：+0（六件 probe 全标准三；止损件此前已计 sorryAx）。
- **撞名**：构建绿即实证（Kepler_w1.lean 全根环境编译 0 error；岛全程 `namespace Kepler.Text.TameSpine`）；侦察 collide.py=0 引述沿用。

## 4. 铁律遵守声明

主仓 tracked 零改动（编辑全在 /tmp/tws_w1；kit.diff 对 HEAD `git apply --check` PASS）；未运行 lake build 全量/农场/G4/auto_gate/官方地图（standalone lean + 既有缓存 olean，nice -n 19 串行，ps<6，-o 全 /tmp）；未改 docs/queue/TSV/viz；未触其他车道快照；对在飞 w6align（Kepler.lean 头部 LP 区 +1 import）零 hunk 冲突设计，对 leftover-2（只读）零接触。收工 porcelain 唯一 `M lean/scripts/e2e_reach_map.lean` 为并行车道/编排者口径 II 编辑（本车道开工时已存在，未触、未还原）。
