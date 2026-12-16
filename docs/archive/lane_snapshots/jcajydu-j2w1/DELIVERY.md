# DELIVERY — lane `jcajydu-j2w1`（J 战役 J2 批 1：reduction2.hl 第一口）

日期：2026-11-09 ｜ HEAD 基线：`5aa29408` ｜ 工作目录：`/tmp/jcajydu-j2w1/`
主仓 tracked 文件改动：**零**（新文件经 patch.diff 交付；主仓树未写任何文件）

## 0. 交付物清单

| 件 | 路径 | 说明 |
|---|---|---|
| 模块 | `lean/Kepler/Text/TameSpine/JcajyduRed2Trans.lean`（经 patch） | 218 行，9 公开件 + 1 私件 |
| patch | `patch.diff`（相对 HEAD `5aa29408`，纯新增零删除） | `git apply --check` **PASS**（本机实测） |
| 审计 | `logs/t1_axiom_audit.log` | 编译 RC=0 全文 + 9 条 `#print axioms` |
| 探针 | `probe_imports.lean` | import 闭包自检（TameList17 + TameLp） |

**验收口径（编排者可复跑）**：`cd lean && nice -n 19 lake env lean /tmp/jcajydu-j2w1/JcajyduRed2Trans.lean` → RC=0、零 error、零 warning，9 条 `#print axioms` 全为 `[propext, Classical.choice, Quot.sound]`、零 sorryAx（见 §3 全文）。

---

## 1. 考古节（AGENTS §8；reduction2.hl 1,671 行/53 定理全文 + reduction5.hl + 树内盘点）

### 1.1 reduction2 定理依赖图与自底向上批次划分

reduction2.hl 分四段：`NEW DEFS` 引用段（:32-:73，指向 Tame_defs2）→ Small lemmas（:79-:360）→ list hypermap results（:364-:997）→ MAJOR RESULTS（:1001-:1667）。依赖分层（自底向上）：

| 批 | 内容（HOL 锚） | 上游 | 状态 |
|---|---|---|---|
| 定义层 | `split_normal_list`/`transform_list`/`ntrans`/`rtrans`/`ytrans`/`ztrans`/`ftrans`/`mtrans`/`transform_count`/`r_rtrans_eq`/`core_split_normal_list`/`final_list`/`l'm`/`l'y`/`l'p`/`l'z`/`indexf`/`ifbetwn`（tame_defs2.hl:108-:489、:762-:789） | 无 | **已全落**（TameList7/12/13/17 Spine 载体 + Text.Reduction5Base W0 平行载体，双套） |
| **批 A（本批交付）** | `transform_list_final_list_id` :364 / `transform_list_pow_final_list_id` :372 / `rtrans_final_prop` :381 / `ntrans_id` :391 / `rtrans_id` :399 / `rtrans_cat` :407 / `trans0` :778 / `ntrans1` :1487 | 仅定义层 + next_prev_id | **本批 8 件真证落库** |
| 批 B（小引理层） | `LET_PAIR` :79 / `cat_eq` :91 / `rotate1_rcons` :99 / `betwn_rot` :107 / `rotate_to2` :158 / `mem_rotate_to` :185 / `rotate_to_uniq` :195 / `rotate_to_size` :203 / `rotate_to_nil` :211 / `indexf_rotn_alt` :220 / `indexf_rotate_to` :233 / `indexf_rotate_to_indexl` :241 / `mem_take_index2` :254 / `sizel_undup_card` :269 / `set_of_list_numseg` :281 / `take_iota` :297 / `undup_eq_nil` :310 / `undup_undup` :320 / `iota_m_cat` :330 / `map_replace` :341 | TameList54 `rotateTo`（在册）；Pwssrat.rotate_rot_indexl（**零命中**）；Ohcgkfu.uniq_betwn（**J0 波在飞**）；Mathlib List.rotate 折算 | 未落 |
| 批 C（marked 几何） | `find_face_x_eq_y` :443 / `mem_y_r` :461 / `mem_z_r` :475 / `marked_x_find_face` :657 / `l_m_lt_size_face` :670 | Hojodcm.ytrans_mem_rtrans_v0 / mem_ztrans_rtrans_v0 / PPLHULJ3_v0（**零命中，缺口**）；TameList18 markedLemmaYzInFace（在册，但带批 16 债链）；Pplhulj.marked_list_of_dart（Hypermap 层 markedListMarked 已有，带债） | 未落 |
| 批 D（face/rtrans 分解） | `rtrans_diff_r` :489 / `betwn_rotate_to_face` :527 / `indexl_y_lt_z` :556 / `le_y_in_r` :690 / `face_diff_r` :843 | 批 B + Aq1.betwn_not_in_rtrans（**AQ 章零命中**）+ Ncvibwu.NCVIBWU/l_y_rep_power_le（**零命中**）+ Aq8.MEM_POWER_NEXT_EL（J0 波在飞） | 未落 |
| 批 E（transform_assumption） | `transform_assumption_v2_lemma` :806 | **AQ1-AQ13 章 13 文件全量**（Aq1.AQ1、Aq23.AQ2/AQ3、Aq4.AQ4、Aq56.AQ5/AQ6、Aq7.AQ7、Aq8.AQ8、Aq9、Aq10-Aq13）——树内**零命中，reduction2 最大缺口** | 未落 |
| 批 F（newvertex） | `newvertex_alt` :620 / `elements_of_list_ntrans` :1042 / `newvertex_prepped_transform_lemma` :1139 / `newvertex_prepped_transform` :1273 | `newvertex`/`newvertex_prepped` **定义**（tame_defs2.hl:702-:740，树内**零命中**）+ 批 B/D/E + Lebhirj.LEBHIRJ（**零命中**） | 未落 |
| 批 G（vertices_set2 桥） | `elements_of_list_vertices_set2` :1336 / `…_converse` :1360 | quotient_list_elements（**零命中**）+ Aq4.nil_flatten + 批 E | 未落 |
| 批 H（splitFace 桥层） | `split_normal_list_split_list` :1003 / `splitFace_countVertices` :1405 / `fgraph_splitFace` :1417 / `splitFace_good_vertices_set2` :1432 / `fgraph_quotient_list_transform_lemma` :1508 / `facesAt_v2_uniq` :1611 / `sizel_faceListAt_splitFace` :1634 | `split_face` 定义 + Graph 层 `splitFace`/`facesAt_v2`/`vertices_set2`（Graphs/FaceDivision*、TameCorrList/GoodGraph **抽象层已有**，list↔Graph 桥形态未侦察）+ 批 F | 未落 |

### 1.2 reduction2 结果的消费点（谁吃它）

- **`trans0`：170 处**（reduction3.hl / reduction4.hl / betwn_corek_z_x.hl / betwn_core0_z_y.hl / more_lemma1/2.hl——J 战役 J0/J1/J3 的直接口粮）；
- **`transform_assumption_v2_lemma`：77 处**（同上四域）；
- 其余各 1-8 处（`find_face_x_eq_y` 8、`indexf_rotn_alt` 5、`cat_eq` 4、`betwn_rot` 4、`rtrans_diff_r` 3、`elements_of_list_vertices_set2_converse` 3 等）。
- reduction5.hl 顶：`restricted_hypermaps_are_planegraphs_thm` :150 ← `Reduction3.reduction_F` + `assumption_setK10` ← `reduction_K5` :54 ← `Reduction4.reduction_K4` + `Betwn_corek_z_x.betwn_corek_z_x` + `Reduction4.marked_list_uniq_core` / `final_assumptions_not_next_core0_z_y` / `…_0_i` + `betwn_core_reduction_lemma`（**W0 已落**：`Kepler.Text.Reduction5.betwnCoreReductionLemma`，Reduction5.lean:129）+ `Betwn_core0_z_y.betwn_core0_z_y`。**本批 trans0 正是 betwn_corek_z_x/betwn_core0_z_y（J0 收官两件）天天用的幂等件**。

### 1.3 树内对应物逐条核实（对工单「零命中」侦察的勘误）

工单原话：「reduction2 主体此前侦察为零命中，但逐条核实」。逐名 grep 机器核实结论：

1. **定理层：53 条全部零命中**——工单说法对**定理层**成立（本批 8 件落库前的 grep：`trans0`/`rtransCat`/`ntrans1`/`transformListFinalListId`/`rtransFinalProp`/`ntransId`/`rtransId`/`transformListPowFinalListId`/`betwnRot`/`takeIota`/`mapReplace`/`faceDiffR`/`leYInR`/`transformAssumptionV2Lemma`… 全 0）。
2. **定义层早已全落（勘误）**：`Text/Reduction5Base.lean`（256 行，W0）落了 core/parts/quotientList/finalList/lm/ly/lp/lz/splitNormalList/transformList/ntrans/rtrans/ytrans/ztrans/ftrans/mtrans/transformCount/ifbetwn/indexf/coreSplitNormalList/rRtransEq；`Text/TameSpine/TameList17.lean`（Spine 载体）落了 replaceSpine/splitNormalListSpine/transformListSpine/ntransSpine/rtransSpine/transformAssumptionSpine（+ TameList7 finalListSpine、TameList12 lMSpine/lYSpine/lPSpine/lZSpine/lQSpine、TameList13 MarkedListSpineFull）。两套**平行载体**并存。
3. **支撑件已有**：`TameLp.nextEl_prevEl/prevEl_nextEl`（:4921/:4954）、`TameList54.rotateTo/hdRotateTo/memRotateTo`（rotate_to 定义层，HOL tame_defs.hl:346）、`TameList18.markedLemmaYzInFace`（tame_list.hl:10214，批 18 已落——工单批次表"留给批 18"已兑现）、`TameList17.aqiunpp1/2/3`（reduction2 内消费的 Tame_list.AQIUNPP1/AQIUNPP3 已在册）。
4. **债务图（照抄风险）**：TameList16:1109 `markedListIsNodeNondegenerate` 为全库该域唯一在案 sorry（2-strike 止损记账债）；下游 TameList17 `markedListMarked`/`markedTranslate`/`hqymrtx1-3List` 与 TameList18 `markedLemmaYzInFace` 携带 sorryAx。**本批证明零消费该链**（rtransFinalProp 的 MarkedListSpineFull 仅为未消费前提槽），探针全净。
5. **J0 波在飞件（主仓树未跟踪 `JcajyduBetwnBase.lean`，c2/J0 批 1）**：OHCGKFU.uniq_betwn、AQ8.MEM_POWER_NEXT_EL/uniq_imp_inj、AQ23.LAST_FLATTEN_2/next_last_betwn、AQ4.next_el_last_hd/prev_el_last_hd —— 恰是批 B/D 的上游；其头注明言「transform 塔 = J2 领土」，与本批零重叠、零冲突。本批 patch 不依赖该未跟踪件（apply-check 对 HEAD PASS 为证）。

### 1.4 前置件清单（J3/J4 接口缺口；reduction2 不整体自含）

- **自含**：批 A（本批）✓。
- **缺口 A（最大）**：AQ1-AQ13 章 13 个文件（`AQ1.hl`/`AQ23.hl`/`AQ4.hl`/`AQ56.hl`/`AQ7.hl`-`AQ13.hl`，约 2k HOL 行）→ 批 E `transform_assumption_v2_lemma` 的证词，**决定 reduction3/4 的 77 处消费能否落地**（TameList17 的 aqiunpp1/2/3 均以 `transformAssumptionSpine L hL` 为**假设**——无条件形 `∀ L hL, transformAssumptionSpine L hL` 未落）。
- **缺口 B**：Hojodcm 章（`ytrans_mem_rtrans_v0`/`mem_ztrans_rtrans_v0`/`PPLHULJ3_v0`，批 C 前置）。
- **缺口 C**：`newvertex`/`newvertex_prepped` 两个定义（tame_defs2.hl:702-:740，两套载体均未落）→ 批 F。
- **缺口 D**：Pwssrat rotate 族（`rotate_rot_indexl`/`next_el_power_rotate`/`f_list_power_next_el`）、Lebhirj.LEBHIRJ、Ncvibwu 章、quotient_list_elements、`split_face` 定义（tame_defs2.hl:146 区段）。
- **接口建议**：J3（reduction3.hl）开工前至少需要批 E（AQ 章）；J0 的 betwn_corek_z_x/betwn_core0_z_y 只消费批 A + D 的结论子集（betwn_core_reduction_lemma 已 W0 落库）。

### 1.5 版本差异记录（HOL vs 树内载体，逐项对照）

| # | 对象 | 差异 | 判定 |
|---|---|---|---|
| 1 | **`splitNormalListSpine.nd`（TameList17:93）** | Lean `List.range' 1 (sz x.1)` = [1..sz]；HOL `upt 1 (sz (FST x))`（tame_defs2.hl:171）= `iota 1 (sz-1)` = **[1..sz-1]**。机器证据三重互证：tame_defs.hl:383-387（`iota m (SUC n) = m :: iota (SUC m) n`、`upt i j = iota i (j-i)`）+ tame_list.hl:501 `upt_rec`（`upt i (SUC j) = if i ≤ j then upt i j ++ [j]` ⇒ 上界互斥）+ reduction3.hl:206 `upt_iota_simple`；Lean 侧 `List.range' s n` 长 n；**同件在 Text/Reduction5Base.splitNormalList 就是正确形 `range' 1 (sz x.1 - 1)`** | **DIFFERS（off-by-one，DEF-FIX 候选，交编排者）**。影响面：splitNormalListSpine → transformListSpine/ntransSpine/rtransSpine/transformAssumptionSpine + TameList72 DANGEYJ/SPLIT_NORMAL_LIST_CASES 的 dart 内容级镜像。**本批 8 件陈述只涉 `split.2`/`new2`（nd/new1 支不进任何结论），对该偏差不敏感**，DANGEYJ 的单调性陈述同样不敏感（定理仍真），但内容级 verbatim 已破 |
| 2 | 双平行 transform 载体 | `Text.Reduction5`（W0，import 禁入 TameSpine）vs `TameSpine` Spine 族；W0 已有 ntrans_zero/rtrans_zero/ytrans_def/ztrans_def（Reduction5.lean:81-98，内容=本批 trans0 前两槽的 W0 版） | 战役既定取 **Spine**（JcajyduShell/TameList70-72 同域）；**UNRESOLVED-1：W0 侧是否冻结**，交编排者 |
| 3 | ytrans/ztrans | Spine 载体无独立 def；HOL 定义本身即复合形（tame_defs2.hl:475-479 `ytrans = l'y ∘ rtrans`、`ztrans = l'z ∘ ntrans ∘ rtrans`） | 折算语义零差；trans0 后两合取按复合形落 |
| 4 | rtrans_final_prop 前提 | HOL 的 `marked_list L N r x` 前提在 HOL 证明中未消费（:385-388 只用 final_list）；Lean 逐字保留为 MarkedListSpineFull 槽 | verbatim 镜像，零收窄零强化 |
| 5 | next_prev_id 前提形状 | HOL 只需 `uniq s`（junk-value：x ∉ s 时 prev_el/next_el 均退化 x）；树内 TameLp.nextEl_prevEl 带强化前提 `x ∈ s` | 本批补公开件 `nextElPrevElUniq`（免 MEM 形，junk 支自证）；**雷区实测记档**：nextEl 族泛型定理须沿 TameLp 三例 `[BEq α][LawfulBEq α][DecidableEq α]` 随形——只绑 `[DecidableEq α]` 会把 BEq 钉死 `instBEqOfDecidableEq`，消费点 ℕ×ℕ 处（`instBEqProd`）失配（本轮编译 round-1 实测；与 rx 桥 minefield 同源反向：rx 是 def 烘焙 DecidableEq 不可加，nextEl 是 [BEq α] 多态 def 必须留参） |
| 6 | cat/POWER/indexl/sizel | `cat` ↦ `List.append`（HOL 左结合嵌套 → Lean 括号显式）、`POWER` ↦ `Function.iterate`、`uniq` ↦ `List.Nodup`、`find_face` ↦ `findFaceDarts`、`replace` ↦ `replaceSpine` | 沿批 17/70-72 既档折算，零新增 |

### 1.6 UNRESOLVED

1. **TameList17 splitNormalListSpine.nd off-by-one**（§1.5-1）：DEF-FIX 候选，本车道无权改既有文件，交编排者裁决（含 TameList72 是否同步重镜像的下游评估）。
2. **W0/Spine 双载体并存**（§1.5-2）：trans0 的 W0 版（Reduction5.lean 前四件）与 Spine 版（本批）内容重叠，冻结建议交编排者。
3. **批 H Graph 桥形态**：HOL list 层 `splitFace g u v f ws`（tame_defs2.hl:930 区段）与树内 `Graphs/FaceDivision` 抽象层 splitFace 是否同构——需专门侦察后再立批，本批不下结论。

---

## 2. 首批移植清单（本批交付：批 A，8 定理 + 1 支撑件 + 1 私件）

文件：`lean/Kepler/Text/TameSpine/JcajyduRed2Trans.lean`（218 行；import = `TameList17` + `TameLp`；`set_option autoImplicit false`；零 sorry/admit/native_decide/axiom 声明——grep 实测仅头注散文命中）。

| Lean 件 | HOL 锚 | 陈述 | 证词 |
|---|---|---|---|
| `nextElOfNotMem`（私） | seq2-compiled.hl junk-value（la7_nextEl_of_notMem 孪生） | `x ∉ s → nextEl s x = x` | length=0 走 headD 支 / 越界 getD 支 |
| `nextElPrevElUniq` | Seq2.next_prev_id :1784 | `Nodup s → nextEl s (prevEl s x) = x`（**免 MEM**） | x ∈ s 走 TameLp.nextEl_prevEl；∉ 走 junk 双退化 |
| `transformListFinalListId` | reduction2.hl:364 | `finalListSpine L r → transformListSpine L x (N,r) = (N,r)` | 定义性（final 支 if_pos） |
| `transformListPowFinalListId` | :372 | `finalListSpine L r → (transformListSpine L x)^[i] (N,r) = (N,r)` | i 归纳 + 单步恒等件 |
| `rtransFinalProp` | :381 | `MarkedListSpineFull hL N r x → finalListSpine L r → finalListSpine L (rtransSpine L N r x i)` | POW 恒等件直投（marked 槽未消费，HOL 同形） |
| `ntransId` | :391 | `finalListSpine L r → ntransSpine L N r x 1 = N` | iterate_one + final 支 |
| `rtransId` | :399 | `finalListSpine L r → rtransSpine L N r x 1 = r` | 同上 |
| `trans0` | :778 | `rtransSpine … 0 = r ∧ ntransSpine … 0 = N ∧ lYSpine L (rtransSpine … 0) x = lYSpine L r x ∧ lZSpine L (ntransSpine … 0) (rtransSpine … 0) x = lZSpine L N r x` | 四件全 rfl（POWER 0 定义性归约）——**170 处消费工作马** |
| `rtransCat` | :407 | `¬finalListSpine L r → r.Nodup → rtransSpine L N r x 1 = (([z] ++ between r z y) ++ [y]) ++ between f y z`（y = lYSpine L r x、z = lZSpine L N r x、f = findFaceDarts L y） | 单步展开（¬final 支）→ splitNormalListSpine 展开 → nextElPrevElUniq 换 ram2'=z → append_assoc（rw 链收口） |
| `ntrans1` | :1487 | `¬finalListSpine L r → ntransSpine L N r x 1 = replaceSpine r [split.2] N ++ [split.1]` | 同上单步展开，Proj.1 iota 收口 |

编译轮次账：3 轮（round-1 两处机械错：`iterate_succ_apply'` 方向 + nextEl BEq 实例失配〔雷区 §1.5-5 实测〕；round-2 一处多余 tactic；round-3 RC=0 全净）。每轮编译前 `vm_stat` 查内存（free 页最低 165,998×16KB ≈ 2.6GB，全程充裕）、`nice -n 19` 单文件严格串行。

## 3. `#print axioms` 探针（round-3 原文，logs/t1_axiom_audit.log）

```
'Kepler.Text.TameSpine.nextElPrevElUniq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.transformListFinalListId' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.transformListPowFinalListId' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.rtransFinalProp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.ntransId' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.rtransId' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.trans0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.rtransCat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.ntrans1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

全标准三、零 sorryAx（TameList16:1109 在案债链零消费，见 §1.3-4）。

## 4. 交班（下一口建议）

- **批 B**（rotate/betwn 小引理层，20 件）：等 J0 波 `JcajyduBetwnBase`（uniq_betwn/MEM_POWER_NEXT_EL）落库后即自含；`rotate_rot_indexl`（Pwssrat）需同批补。
- **批 E**（AQ1-AQ13 章 → `transform_assumption_v2_lemma` 无条件形）：**77 处消费的最大杠杆**，独立于批 B/D，可先派侦察。注意：TameList17 aqiunpp1/2/3 的签名（hta 作假设）与该章落成后的无条件形是两步走，落成时建议同时给出 `transformAssumptionSpine L hL` 的无条件形定理（消费面零改动）。
- J0 收官两件（betwn_corek_z_x/betwn_core0_z_y）消费面 = 批 A trans0/rtrans_id/ntrans_id + 批 D 子集 + W0 betwnCoreReductionLemma，接口已通。

## 5. 纪律自查

- 主仓 tracked 文件改动：零（patch 纯新增）；主仓树未写任何文件（连未追踪也不写）✓
- 编译：仅 `nice -n 19 lake env lean <单文件>`，每轮前 vm_stat，严格串行，无 lake build/auto_gate.sh/地图仪器 ✓
- 零 sorry/admit/native_decide/axiom 声明；9 探针全标准三零 sorryAx ✓
- 泛型 binder：nextEl 族沿 TameLp 三例随形（雷区 §1.5-5，与 rx 桥 minefield 的适用域差异已记档）✓
- 侦察与工单冲突处（定义层非零命中、nd off-by-one）以机器证据为准并写勘误（§1.3、§1.5-1）✓
- 产物同步 `~/c17_backup/lane_snapshots/jcajydu-j2w1/`（patch.diff + DELIVERY.md + logs + 模块源 + 探针）✓
