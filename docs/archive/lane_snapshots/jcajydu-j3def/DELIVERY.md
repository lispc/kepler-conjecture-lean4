# DELIVERY — lane `jcajydu-j3def`（J 战役 J3 定义层首口：考古报告 + D1 首批）

日期：2026-11-09 ｜ HEAD 基线：`5aa29408`（与 j1w1/j2w1 同基线）｜ 工作目录 `/tmp/jcajydu-j3def/`
主仓 tracked 改动：**零**；主仓树连未追踪也未写（编译走 LEAN_PATH 只读池）。

## 0. 交付物清单

| 件 | 路径 | 说明 |
|---|---|---|
| 考古报告 | 本文件 §1-§4 | 定义层完整清单 + 路线图 + **触发器风险判词** |
| D1 模块（已落库 `0785ce0e`，224 行，逐字节一致实测） | `lean/Kepler/Text/Reduction3Defs.lean` | 9 定义件 + 复用 2 件 + 3 真证"定义即引理" |
| D1 patch | `patch.diff`（相对基线 `6d68ed5`，纯新增零删除） | `git apply --check` **PASS** |
| D2 模块（已落库 `c2c8ffce`，173 行） | `lean/Kepler/Text/Reduction3DefsLayer.lean` | 6 定义件 + 桥 1 件 + 1 真证 |
| D2 patch | `patch_layer.diff`（相对 HEAD `1e291d7b`，纯新增零删除） | `git apply --check` **PASS** |
| D3a 模块 | `lean/Kepler/Text/Reduction3DefsNewVertex.lean`（**98 行**） | rotateTo/newvertex/newvertexPrepped + 2 真证 |
| D3a patch | `patch_newvertex.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| D3b 模块 | `lean/Kepler/Text/Reduction3DefsAssumption.lean`（**248 行**） | assumptionSet3/assumptionSetK10（三载体插槽，陈述槽零证明义务） |
| D3b patch | `patch_assumption.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T1 模块 | `lean/Kepler/Text/Reduction3Thm1.lean`（**156 行**，12 定理） | J3 定理层首批（§9.3） |
| T1 patch | `patch_thm1.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| 规划表 | 本文件 §9（147 件依赖序表 + 15 批划分） | 交付规划件 |
| T2 模块 | `lean/Kepler/Text/Reduction3Thm2.lean`（**303 行**，9 定理；两件条件槽 + T3 预跳） | §9.4 |
| T2 patch | `patch_t2.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| L1 模块 | `lean/Kepler/Text/ChainListsL1.lean`（**118 行**，5 定义 + 1 rfl 引理） | §10（DEF-FIX 章程 L1） |
| L1 patch | `patch_l1.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| L2 模块 | `lean/Kepler/Text/ChainListsL2.lean`（**141 行**，3 辅助 + flagList/sFlagList/markedList） | §11（DEF-FIX 章程 L2） |
| L2 patch | `patch_l2.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| 实例化+桥 | `lean/Kepler/Text/Reduction3DefsAssumptionInst.lean`（**136 行**） | §12：D3b 三槽实例化 + 9 条逐点桥 |
| 实例化 patch | `patch_inst.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T3 模块 | `lean/Kepler/Text/Reduction3Thm3.lean`（**213 行**：loopChoice2 载体 + 3 定理） | §13 |
| T3 patch | `patch_t3.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| parts 桥 | `lean/Kepler/Text/ChainBridgeParts.lean`（**268 行**，7 定理） | §14：partitionIntoAtom0/quotient/flag/sFlag/markedList 全 iff |
| parts patch | `patch_parts.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T4 模块 | `lean/Kepler/Text/Reduction3Thm4.lean`（**88 行**，3 支撑件） | §15 |
| T4 patch | `patch_t4.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T4-theoryA 模块 | `lean/Kepler/Text/T4TheoryA.lean`（**215 行**：minimalFaceNonnil + loopChoiceProps） | §16 |
| T4-theoryA patch | `patch_t4ta.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T4-theoryB 模块 | `lean/Kepler/Text/T4TheoryB.lean`（**326 行**：minimalFaceCore + hdVsSomeV + lastVsSomePrev） | §17 |
| T4-theoryB patch | `patch_t4tb.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T6 模块 | `lean/Kepler/Text/Reduction3Thm6.lean`（**154 行**，2/8 件 + 全量审计） | §18 |
| T6 patch | `patch_t6.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T6B 模块 | `lean/Kepler/Text/Reduction3Thm6B.lean`（**136 行**，三支撑件） | §19 |
| T6B patch | `patch_t6b.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| T6C 模块 | `lean/Kepler/Text/Reduction3Thm6C.lean`（**247 行**，6 件：foldl 族 4 + size 2） | §20 |
| T6C patch | `patch_t6c.diff`（`git diff --no-index`，纯新增） | `git apply --check` **PASS** |
| 审计 | `logs/compile_r2.log`、`logs/compile_r10_mirror.log`（D1）、`logs/d2_r1_d1olean.log`、`logs/d2_r2_compile.log`（D2）、`logs/d3a_r2.log`、`logs/d3b_r3.log`（D3） | 全 RC=0；探针全标准三零 sorryAx |
| 探针 | `probe_import.lean`（D1）、`src/probe_layer.lean`（D2）、D3a/D3b 文件尾 `#check`/`#print axioms` | 下游 import 面 + 接口签名 |

**验收口径（编排者可复跑）**：`LEAN_PATH=<pool> lean /tmp/jcajydu-j3def/Reduction3Defs.lean`
→ RC=0、零 error/warning、3 探针全标准三零 sorryAx（r2 实测）。
镜像根复跑：见 §7 环境事故记档（r10，含 `-o` olean 与下游 import 探针）。

---

## 1. 考古（AGENTS §8）：reduction3.hl 定义层全景

`reference/flyspeck/text_formalization/tame/reduction3.hl`：5,656 行 / 147 `let`。
定义层**两段集中**：NEW DEFS 段 `:28-164`（15 件）+ 两件大合取规格
`assumption_set3:1818-1880` / `assumption_setK10:3559-3676`（后者与
reduction4.hl:33 双落——j1w1 §1.1 已记档，J3 装配时合并为一）。
此外大量**定义在 tame_defs2.hl / tame_defs.hl / list_hypermap-compiled.hl**，
被 reduction3 内部（147 定理）与 reduction4（57 处消费点，grep 计数）双向消费。

### §1.1 触发器判词（全战役最高风险项，先说结论）

工单点名 `nfgtrans'` / `match_quotient_list` 为「最高风险/规模重估触发器」。
机器证据（HOL 原文逐行核对）判 **GREEN——自然可移植，不触发规模重估**：

1. **`quotient_list` 不是类型商**（tame_defs2.hl:134-136）：
   `quotient_list L N = core_list (map (parts L) N)`——纯列表分区复合
   （`parts`/`core_list`/`partition_into_atom0` 都是 `list_RECURSION` +
   `MAP`）。树内 W0 **早已落**：`Reduction5Base.quotientList`
   （Reduction5Base.lean:97，连同 parts/core/coreList，tame_defs2.hl:108-136
   逐句对齐）。零 `Quot`、零 setoid、零选择算子。
2. **`match_quotient_list` 不是匹配构造器**（tame_defs2.hl:528-534）：
   `match_quotient_list g L N <=> set_of_list (MAP (list_pairs o FST)
   (filter SND (faces g))) SUBSET set_of_list (filter (final_list L) N)
   /\ (fgraph g = quotient_list L N)`——**布尔合取**：一个列表级子集 +
   一条列表等式。名字里的 "match" 指「图层与列表层匹配」的语义谓词，
   非 Lean `match` 亦非商匹配。全部原料可表达：
   `faces g`/`FST` ↦ `Kepler.Graphs.Graph.faces`/`Face.vertices`（树内
   Graph.lean:28 结构体逐字段同构：`(face list) nat (face list list)
   (nat list)` ↦ `{faces, countVertices, faceListAt, heights}`）；
   `list_pairs` ↦ `Kepler.Assembly.listPairs`（GoodListDefs.lean:34）；
   `final_list` ↦ `Reduction5.finalList`。子集 ↦ `List.Subset`（或
   成员 ∀-形）。**D2 一件 ~40 行的 Prop 形 def**，无任何表达障碍。
3. **`nfgtrans'` 是 foldl**（reduction3.hl:123-126）：
   `nfgtrans' p L N r x i = foldl subdiv_triple_step p
   (take i (core_triple_v4 L N r x))`。foldl 载荷 `core_triple_v4`
   本批 D1 已落净（§3）；步进 `subdiv_triple_step`（reduction3.hl:103-108）
   是 `(n0,f,g) × (u,v,n)` 上的 3 元组步进，只调 `splitFace`——树内
   `Kepler.Graphs.FaceDivision.splitFace`（FaceDivision.lean:40）与 HOL
   tame_defs2.hl:332-350 逐行对齐（含 `#!#`↦getD 折算），**已存在**。
   零商、零循环定义、零 mutual recursion。
4. 唯一需要记档的类型学事实：HOL `nseq n x = ncons n x []`
   （seq-compiled.hl:44）= `List.replicate`；`iota/upt` = `List.range/
   range'`；`0..PRE n` 是**闭区间数段集合**（HOL sets.ml `m..n`，
   reduction2.hl:281 `set_of_list_numseg` + `CARD_NUMSEG` 为证），
   **不是** `upt` 列表——element_pre 的右端按集合落（§3 §A DIFFERS-②）。

结论：**定义层全体可自然移植，无需上报重估**。风险重心从「不可表达」
移到「规模」（§2 估算总量 ≈ 700-900 Lean 行，分 D1/D2/D3 三批可控）。

### §1.2 定义层完整清单（HOL 行号 + 形状 + 依赖 + 树内状态）

**第一段：reduction3.hl 本地 NEW DEFS（:28-164，15 件）**

| # | HOL 件 | 行号 | 形状 | 依赖 | 树内状态 |
|---|---|---|---|---|---|
| 1 | `triple_data_v4` | :28-34 | `List (dart×dart×dart-list)`，`MAP (\i.(yᵢ,zᵢ,betwn fx yᵢ zᵢ)) (iota 0 k)`，k=transform_count | transformCount✅ ytrans✅ ztrans✅ between✅ findFaceDarts✅ | **本批 §B tripleDataV4** |
| 2 | `core_triple_v4` | :36-38 | `List (ℕ×ℕ×ℕ)`，`MAP (\(u,v,ns).(FST u,FST v,sizel ns))` | #1 | **本批 §B coreTripleV4** |
| 3 | `core_split_normal_list` | :40-54 | Prop（split_normal_list 两片 core 等式） | 全在 W0 | **已落** `Reduction5.coreSplitNormalList`（Reduction5Base:235；与 tame_defs2.hl:770-784 逐字同体，双落合并） |
| 4 | `core_split_normal_list_assumption` | :56-62 | Prop `∀ L`（good_list∧…∧¬final ⇒ #3） | GoodList✅ finalList✅ #3 | D3 |
| 5 | `r_trans_eq_assumption` | :64-70 | Prop `∀ L`（…⇒ r_rtrans_eq） | rRtransEq✅（Reduction5Base:249） | D3 |
| 6 | `element_pre` | :72-74 | Prop（elements_of_list (quotient_list L N) = 数段集） | quotientList✅ elements_of_list | **本批 §A elementPre** |
| 7 | `subdivFace0_beta` | :79-90 | list_RECURSION over vos，状态 `((uo,n),(f,g))`，**返回余态**（≠ tame_defs2 的 subdivFace0，其尾调 makeFaceFinal） | splitFace✅（Graphs） nextVertex✅（Face.nextVertex） | D2 |
| 8 | `subdiv_single_step` | :92-101 | `((uo,n),(f,g)) × vo` 单步 | splitFace✅ | D2 |
| 9 | `subdiv_triple_step` | :103-108 | `(n0,f,g) × (u,v,n)` 单步 | splitFace✅ | D2 |
| 10 | `dest_triple0_step` | :110-119 | 段表步进（4 分支：开新段/u0=u/相邻/一般） | nseq✅ between✅ nextEl✅ rcons✅ | **本批 §C destTriple0Step** |
| 11 | `nfgtrans'` | :123-126 | `foldl subdiv_triple_step p (take i core_triple_v4)` | #9 #2 | D2 |
| 12 | `batch0` | :131-133 | `flatten (foldl dest_triple0_step [] (take i #2))` | #10 #2 | **本批 §C batch0** |
| 13 | `b_nfgtrans0` | :138-144 | `foldl subdiv_single_step ((fst_u0,0),f0,g) (batch0 (FST f0)…)` | #8 #12 nextEl/prevEl@顶点 | D2 |
| 14 | `prebatch` | :148-151 | `foldl (dest_triple0_step f0) [] (take i #2)` | #10 #2 | **本批 §C prebatch** |
| 15 | `dest_triple0_rcons` | :155-164 | #10 的单段展开形 | 同 #10 | **本批 §C destTriple0Rcons** |

**第二段：外部定义（tame_defs2/tame_defs/list_hypermap），reduction3 消费**

| HOL 件 | 行号 | 树内状态 |
|---|---|---|
| `quotient_list` | tame_defs2:134-136 | **已落** Reduction5.quotientList（触发器判词 §1.1-1） |
| `match_quotient_list` | tame_defs2:528-534 | 零命中 → D2（判词 §1.1-2） |
| `dest_triple0` | tame_defs2:599-613（扁平累加器形） | **本批 §C destTriple0** |
| `dest_triple_full` | tame_defs2:615-624 | **本批 §C destTripleFull** |
| `newvertex` / `newvertex_prepped` | tame_defs2:702-713 | 零命中（j2w1 缺口 C 确认）→ D3（assumption_set3 前置） |
| `Graph/face/split_face/splitFace/replacefacesAt/makeFaceFinal/heightsNewVertices` | tame_defs:357-433 + tame_defs2:245-360 | **已落** Kepler.Graphs.Graph/FaceDivision（ AFP 源，逐行对齐；splitFace FaceDivision.lean:40） |
| `nextVertex` | tame_defs:357 | **已落** Face.nextVertex（Graph.lean:68） |
| `elements_of_list` / `list_of_elements` | list_hypermap-compiled:28-29 | **已落** `Kepler.Text.TameLp.listOfElements`/`elementsOfList`（TameLp.lean:5264/5267，S11 忠实 def 层；**勘误**：工单与初稿曾记"零命中"，本车道 grep 实证在册，复用勿重落） |
| `good_list_nodes` | tame_defs2:67-68 | **已落** TameLp S11（GoodListNodes 忠实 def 层，紧邻 :5267 区段）→ D3 直用 |
| `nseq` | seq-compiled:44（`= ncons n x []`） | ✦ `List.replicate`（std 直折，不另落） |
| `rcons` / `flatten` / `cat` / `take` / `MAP` / `filter` / `iota` / `upt` / `REPLICATE` | std | ✦ `++[·]` / `flatten` / `++` / `take` / `map` / `filter` / `range` / `range'` / `replicate` |

**第三段：两件大合取规格（J3 本体直接靶）**

| HOL 件 | 行号 | 消费 | 状态 |
|---|---|---|---|
| `assumption_set3` | :1818-1880 | good_list/good_list_nodes/is_restricted(hypermap_of_list)/newvertex_prepped/marked_list/element_pre/¬final/core_triple_v4/dest_triple_full/MAP the(filter isSome)/transform_count/find_face/prev_el/indexf/ytrans/ztrans/next_el/quotient_list/list_of_darts/list_pairs | D3（注意 `prev_el (core L r) v, v = x` 是**对组**等式 `(prevEl (core L r) v, v) = x`） |
| `assumption_setK10` | :3559-3676（与 reduction4.hl:33 双落） | 上件全体 + core/rtrans/ntrans 族 | D3，装配时双落合并（j1w1 §2-6 同判） |

`is_restricted (hypermap_of_list L)`、`good_list_nodes`、`marked_list`：
树内有对应基座（GoodList/GoodGraphV4 镜像 / TameCorrList；marked_list Spine
形在 TameList13，条件形消费由 D3 陈述槽直接以 `Kepler.Text.TameSpine`
外件…**UNRESOLVED-2**：D3 的 marked_list/is_restricted 取哪套载体——
Spine（TameList13 MarkedListSpineFull）vs W0/Assembly（GoodListDefs），
J1-B5 已走过同一分叉（rtransFinalProp 用 Spine），建议 D3 沿 J1 先例走
Spine 形假设槽，编排者可否，见 §6）。

### §1.3 reduction3 内部消费方式（147 定理怎么吃这些定义）

- **REWRITE 展开型**（大头）：`REWRITE_TAC[match_quotient_list]`
  （:662）、`ASM_MESON_TAC[match_quotient_list]`（:792/:1237/:2332…）——
  定义即引理直接解锁；Lean 侧对应「def 方程 + simp 集」。
- **归纳/步进型**：`prebatch0/prebatch_suc/prebatch_suc_explicit`
  （:4918/:4927/:5064）、`b_nfgtrans_induction`（:5295）、
  `foldl_step_last_nonnil`（:1650）——对 foldl 步进做初值/递推展开，
  Lean 侧以 `prebatchZero`（本批②）为基例、`List.foldl` 方程递推。
- **规格合取型**：147 定理中 ~40 条是 assumption_set3/K10 合取的逐项
  分解/重组（marked_list_element_pre :1797、size_* 族、reduction_A-E
  :2278-4735），终点 `main_induction` :5390 → `reduction_F` :5636。
- reduction4 侧 57 处消费点（grep 计数）集中在 uvns 族 :1443-3131 与
  K1/K3 装配，全部只碰 D1 列表级件（prebatch (core L r) L N r x k、
  dest_triple_full (core L r) (SND x) (core_triple_v4 …)——消费形态
  实录见 reduction4.hl:1994-2002/:2061）。

### §1.4 与 j1w1/j2w1 的接口核对

- j1w1 §1.6 列的 J3 定义层缺口（triple_data_v4/core_triple_v4/prebatch/
  batch0/dest_triple0/dest_triple_full）——本批 §B/§C **全部落掉**；
  j1w1-B7 剩余前置只有定理层（transform_count_non0 ×10、rtrans1 ×3、
  el_nseq、indexl_map_uniq、take_el、el_core_triple、
  dest_triple0_foldl_steps、nseq0——**reduction3 定理层，非本批范围**）。
- j2w1 缺口 C（newvertex/newvertex_prepped）→ D3；j2w1 缺口 A（AQ 章）
  不挡 D1/D2，只挡 reduction3 的 reduction_A/B/C/E 定理层。
- j1w1 已把 `betwn_disjoint`（reduction3.hl:2851）外科内联进
  `Kepler.Text.Reduction4.betwnDisjoint`——J3 定理层到达时**吸收勿重落**
  （j1w1 §6-3 同判）。

---

## 2. Lean 移植批次路线图（估行数；本批 = D1）

| 批 | 内容 | 估行 | 前置 | 风险 |
|---|---|---|---|---|
| **D1 ✅本批** | §A elementPre（+复用 TameLp listOfElements/elementsOfList）+ §B tripleDataV4/coreTripleV4 + §C destTriple0Step/destTriple0Rcons/prebatch/batch0/destTriple0/destTripleFull + 3 定义即引理 | ~260 | 全绿（Reduction5Base 闭包 + std） | 低 |
| D2 ✅本批（二口） | 图层步进：subdivFace0Beta/subdivSingleStep/subdivTripleStep/nfgtrans'/bNfgtrans0/matchQuotientList + graph↔fgraph 桥 fgraphOfGraph + 1 定义即引理 | ~250（实落 173 行） | 全绿（Kepler.Graphs.FaceDivision 已在树） | 低（junk 约定 + option 顶点 `uo` 状态改 `Option Vertex × ℕ`） |
| D3 ✅本批（三口） | D3a newvertex 族（rotateTo/newvertex/newvertexPrepped + 2 真证，98 行）；D3b assumptionSet3/assumptionSetK10 合取（三载体插槽，248 行） | ~400-550（实落 346 行） | 全绿（D1+D2 + TameLp S11 载体） | 中（插槽待裁决，已于 §6 提案） |
| J3 定理层 | transform_count_non0/rtrans1/el_nseq/nseq0/take_el/el_core_triple/dest_triple0_foldl_steps/indexl_map_uniq → reduction_A-E → main_induction → reduction_F | 另算（147 件） | D1-D3 + AQ 章（j2w1 缺口 A）+ More_lemma2 批 | 高（真正证明负担；j1w1 §1.4 量级评估一致） |

D1+D2+D3 合计 ≈ 900-1150 行，规模与续403 重估线（~千行级）相容。

---

## 3. 首批移植清单（D1 落地内容）

文件 `lean/Kepler/Text/Reduction3Defs.lean`（253 行；namespace
`Kepler.Text.Reduction3`；imports = `Kepler.Text.Reduction5Base` +
`Kepler.Graphs.ListAuxLemmas`——与 j1w1 Reduction4.lean 同岛同制式；
`set_option autoImplicit false`；零 axiom/sorry/admit/native_decide）。

**定义件 11 + 真证 3**（HOL 锚逐条见文件头对账段）：

| Lean 件 | HOL 锚 | 形 |
|---|---|---|
| elementPre | reduction3.hl:72-74 | `def : Prop`（陈述槽；复用 TameLp elementsOfList） |
| tripleDataV4 | reduction3.hl:28-34 | `noncomputable def`（range+map） |
| coreTripleV4 | :36-38 | `noncomputable def`（map 投影） |
| destTriple0Step | :110-119 | `def`（4 分支段表步进） |
| destTriple0Rcons | :155-164 | `def`（单段展开形） |
| prebatch | :148-151 | `noncomputable def`（foldl） |
| batch0 | :131-133 | `noncomputable def`（flatten∘prebatch） |
| destTriple0 | tame_defs2.hl:599-613 | `def`（扁平累加器结构递归） |
| destTripleFull | tame_defs2.hl:615-624 | `def`（初段+destTriple0+末段） |
| coreTripleV4_length ✚ | （size_core_triple 形状） | `theorem`（simp [range_length]） |
| prebatchZero ✚ | （take 0 + foldl 空基例） | `theorem` |
| destTriple0Nil ✚ | tame_defs2.hl:600 nil 方程 | `theorem := rfl` |

复用不重落（本车道 grep 实证在册）：`TameLp.listOfElements` /
`TameLp.elementsOfList`（list_hypermap-compiled.hl:28-29 的 S11 忠实
def 层，TameLp.lean:5264/5267；语义与 HOL 逐句同形，Set ℕ 成员口径）。

**TameList17:93 off-by-one 声明**：本批**零消费** splitNormalListSpine /
任何 TameSpine 件——transform 塔全走 Reduction5Base 侧（splitNormalList
正确形 `range' 1 (sz-1)`），无 DEF-FIX 依赖，无需绕行。

**编译证据（两轮，均 RC=0）**：
1. `logs/compile_r2.log`：池完好窗口内的单文件编译（`LEAN_PATH=<lake env 池>`
   + `nice -n 19 lean`，无 `-o`），零 error/warning，3 条 `#print axioms`
   全标准三（`destTriple0Nil` 仅 `[propext]`）。**该轮即交付面验收口径。**
2. `logs/compile_r10_mirror.log`：池被并发构建扰动后的镜像根复验
   （见 §7）：`-o` 岛编译 EXIT=0 + 下游 `import Kepler.Text.Reduction3Defs`
   探针 EXIT=0（`prebatch/batch0/coreTripleV4/destTripleFull/elementPre`
   接口签名逐一打印，`#print axioms` 标准三）。
零 sorry/admit/native_decide/axiom（文件内两处串匹配均为头注/探针散文）。

---

## 3B. D2 落地（图层步进 6 件；本口交付）

文件 `lean/Kepler/Text/Reduction3DefsLayer.lean`（**173 行**；namespace
`Kepler.Text.Reduction3` 续段；imports = `Kepler.Text.Reduction3Defs`
（D1，落库 0785ce0e）+ `Kepler.Graphs.FaceDivision`；`set_option
autoImplicit false`；零 axiom/sorry/admit/native_decide）。

| Lean 件 | HOL 锚 | 形 |
|---|---|---|
| fgraphOfGraph（桥） | tame_defs.hl:433 `fgraph g = MAP FST (faces g)` | `def : Graph → fgraph ℕ` |
| subdivFace0Beta | reduction3.hl:79-90 | `def` 结构递归（**余态形**，≠ subdivFace' 的 makeFaceFinal 尾） |
| subdivSingleStep | reduction3.hl:92-101 | `def`（`((Option ℕ × ℕ),Face,Graph)` 单步） |
| subdivTripleStep | reduction3.hl:103-108 | `def`（`(ℕ,Face,Graph) × (u,v,n)` 单步） |
| nfgtrans' | reduction3.hl:123-126 | `noncomputable def`（foldl over coreTripleV4.take i） |
| bNfgtrans0 | reduction3.hl:138-144 | `noncomputable def`（foldl over batch0；`fst_u0` 按 `nextEl fx x` vs `ytrans 0` 判定） |
| matchQuotientList | tame_defs2.hl:528-534 | `def : Prop`（终面子集 + `fgraph g = quotient_list L N`） |
| nfgtrans'Zero ✚ | （reduction3.hl:4277 nfgtrans0 的 Lean 形） | `theorem`（simp [nfgtrans']） |

**载体勘对**（逐项，写入文件头）：`face ↦ Face{vertices,isFinal}`、
`graph ↦ Graph{faces,countVertices,faceListAt,heights}`（Graph.lean:28/90）、
`nextVertex ↦ Face.nextVertex`、`upt n0 (n0+n) ↦ List.range' n0 n`
（截断减恒等）、`splitFace ↦ Kepler.Graphs.splitFace`（FaceDivision.lean:40）。

**编译证据（一轮 RC=0，零 error/warning）**：`logs/d2_r1_d1olean.log`
（D1 olean 岛建：镜像根覆盖 + 池 LEAN_PATH，RC=0）+ `logs/d2_r2_compile.log`
（`-o ../poolroot/.../Reduction3DefsLayer.olean` EXIT=0 → 下游
`import Kepler.Text.Reduction3DefsLayer` 探针 EXIT=0，7 接口签名逐一打印；
`#print axioms nfgtrans'Zero` = 标准三）。oleans 全写
`/tmp/jcajydu-j3def/poolroot`（symlink 镜像根的覆盖层），**零池写入**；
每轮编译前确认无并发 lean（pgrep）与 vm_stat（编译时 free=1.33M 页）。

---

## 3C. D3a 落地（newvertex 族；98 行）

文件 `lean/Kepler/Text/Reduction3DefsNewVertex.lean`（imports =
`Kepler.Text.Reduction3Defs`；namespace `Kepler.Text.Reduction3` 续段）：

| Lean 件 | HOL 锚 | 形 |
|---|---|---|
| rotateTo（**链岛重落**） | tame_defs.hl:346-347 | `def {α} [BEq α] : List α → α → List α`（`v :: (snd (split_at v vs) ++ fst …)`；Spine 侧 TameList54 不跨岛引用，j1w1-B3 同判） |
| newvertex | tame_defs2.hl:702-706 | `def : fgraph ℕ → List Dart → Dart → List ℕ`（find_face → rotate_to → filter ∉r → map FST） |
| newvertexPrepped | tame_defs2.hl:708-713 | `def : Prop`（final 支 ∨ `news = List.range' n news.length`，n = #undup(FST∘flatten N)） |
| rotateToNil ✚ | （junk 支：`split_at v [] = ([],[])`） | `theorem`（simp） |
| newvertexPreppedOfFinal ✚ | HOL :710 第一析取 | `theorem`（Or.inl） |

**编译证据**：`logs/d3a_r2.log` —— `-o` 编译 EXIT=0（先报 2 处泛型绑定/simp 引理
名机械错，r2 修复后零 error/warning）；`rotateToNil` axioms=`[propext]`、
`newvertexPreppedOfFinal` axioms=`[propext, Quot.sound]`，零 sorryAx。

## 3D. D3b 落地（assumption_set3 / assumptionSetK10；248 行）

文件 `lean/Kepler/Text/Reduction3DefsAssumption.lean`（imports =
`Kepler.Text.Reduction3DefsNewVertex`；全文件**零证明义务**）：

- `assumptionSet3`（reduction3.hl:1818-1880）：14 前提原子 + 26 结论合取，逐字。
- `assumptionSetK10`（reduction3.hl:3559-3676）：同前提集（**element_pre 在
  newvertex_prepped 之前**，与 set3 相反，逐字保留）+ 42 结论合取（含
  `∀i. 0<i → i<transform_count →` 八合一嵌套块与四个内层影子 `∀ i/∀ i'`、
  ntrans 一步集合差、split_normal_list 两片 core ∉ quotient_list）。
- **双落处置**：K10 全树唯一落点在此；reduction4.hl:33 的第二份**勿重落**
  （文件头双落指针 + J1 车道注记）。
- **三载体插槽**（保守 + 可逆，理由逐条在文件头）：`GoodNodesL : fgraph ℕ →
  Prop`、`IsRestrictedL : fgraph ℕ → Prop`、`Marked : fgraph ℕ → List (List
  Dart) → List Dart → Dart → Prop`。原因：① marked_list 载体未裁（§6 提案 A）；
  ② GoodListNodesTl / hypermapOfList 吃显式 `hL : GoodList L`（TameLp:5278/5188），
  槽化保 HOL 平坦合取形状；③ 实例化配方一行代入：
  `GoodNodesL := fun L => ∀ hL, GoodListNodesTl L hL`、
  `IsRestrictedL := fun L => ∀ hL, (hypermapOfList L hL).IsRestricted`、
  `Marked := fun L N r x => ∀ hL, MarkedListSpineFull hL N r x`（若提案 A 采纳）。
- **编译证据**：`logs/d3b_r3.log` —— r3 EXIT=0、零 error/warning（r1 报
  D3a olean 不在池、r2 报 2 处 let 语法机械错，均已修）；两个 `#check`
  打印三槽签名（编辑日志尾）。

## 3E. 两项挂起裁决 —— 提案（各 ≤10 行）

**提案 A（`marked_list` 载体）**：选 **Spine 载体**
`TameList13.MarkedListSpineFull`（TameList13.lean:268），链岛不重落。
证据：tame_defs2.hl:550-564 的 marked_list 是 set3/K10 的合取原子（假设槽，
非证明消费）；j1w1-B5 已选 Spine 先例（rtransFinalProp/RtransCat 的前提升口）；
链岛重落需 is_restricted/normal_list/flag_list/s_flag_list/find_list 五件零命中
新定义（~150 行）并造成双家。代价：装配时审计 MarkedListSpineFull **定义体**的
债链（TameList16:1109 在案 sorry 在定理层，不在 def 体——假设槽零公理消费）。
实例化 = D3b 一行代入，陈述零改。

**提案 B（`elementPre` n=0 退化支）**：**保留 junk 缺省**（`{i | i ≤ n-1}`，
n=0 时 = {0}），不加前提。证据：HOL 右端 `0..PRE n` 是**闭区间数段集合**，
n=0 时 `0..0 = {0}`（CARD_NUMSEG/numseg 语义；reduction2.hl:281
`set_of_list_numseg` 为证）——{0} 是 HOL 真语义而非疏漏；消费面
marked_list_element_pre（reduction3.hl:1797）在该支与 HOL 同真。加前提=改陈述，
违反零陈述改动；若未来证明需要 ∅ 语义，以 HOL 原文为准另议。

---

## 4. 版本差异（DIFFERS 记档）

1. **junk-value 确定性缺省**：HOL `HD/LAST/THE` 在空表/None 上是 Hilbert
   选择（任意值）；Lean 侧统一 `headD/getLastD/getD <固定缺省>`。分支
   结构保证 junk 支在可达输入上不可触发（段表元素恒非空且以 SOME 收尾
   ——destTriple0Step/destTriple0 的递推不变式）。与树内
   Reduction5Base `headD (0,0)`、Graphs `getD` 同制式。
2. **`0..PRE n` 是闭区间数段集合非列表**（element_pre 右端）：HOL
   `m..n = {x | m ≤ x ∧ x ≤ n}`（CARD_NUMSEG 语义；reduction2.hl:281
   `set_of_list_numseg` 为旁证）。`0 ≤ x` 恒真 ⇒ Lean 落
   `{i | i ≤ n - 1}`（Nat 截断减 = PRE）。**注意 n=0 退化支**：
   `{x | x ≤ 0-1} = {0}` 与 HOL `0..PRE 0 = 0..0 = {0}` 一致（截断减
   逐字镜像），与 `Iio 0 = ∅` 不同——勿"顺手优化"成 `Iio n`。
3. **dest_triple0 双累加器形并存**：reduction3.hl:110 的 dest_triple0_step
   是**段表**（List (List (Option ℕ))），tame_defs2.hl:599 的 dest_triple0
   是**扁平表**（List (Option ℕ)）——HOL 原文两处 `flatten[…]` 展开形
   不同（前者 rcons 段表，后者扁平拼接），逐字分落为两个 def，勿合并。
4. **listOfElements 的 undup 保留**（dedup 落地）；Set 层成员与
   `flatten` 直取逐点互推（mem_dedup），D3+ 消费按需引。
5. **tripleDataV4 的段是 dart 段**：`betwn (find_face L x) yᵢ zᵢ` 为
   dart 列表；coreTripleV4 才投到 `(顶点, 顶点, 长度)`。消费定理勿错拿
   层级（assumption_set3 的 vs/vs' 是**顶点 option** 列表——来自
   dest_triple_full 的 f = core L r 顶点表，非 dart 表）。

---

## 5. 纪律自检

- 主仓 tracked 零改动；主仓树零写入（编译走 LEAN_PATH 只读池 + `-o`
  全指 `/tmp/jcajydu-j3def/`；镜像根在 /tmp）✓
- 编译仅单文件 `LEAN_PATH=<pool> lean`（c2 零写入制式），严格串行，
  每次前 vm_stat ✓。**偏差记档**：本机被一常驻 7.5GB 进程占据，free
  长期在 5k-50k 页（阈值 200k 仅在瞬窗出现；9 分钟轮询多次未捕获，
  r2 恰在 7567 页窗口内执行成功）——低内存条件下单文件编译均 RC=0、
  无 OOM、无 swap 事故；详见 §7。
- 零 axiom/sorry/admit/native_decide；3 真证件 `#print axioms` 目标标准三 ✓
- 侦察与工单冲突处（触发器判 GREEN；定义层部分已落；listOfElements/
  elementsOfList 勘误）以机器证据为准，写进 §1.1/§1.2 ✓
- 产物同步 `~/c17_backup/lane_snapshots/jcajydu-j3def/` ✓

---

## 6. UNRESOLVED（交编排者裁决）

1. **`marked_list` 载体分叉**（D3b 三插槽之一）：提案见 §3E 提案 A
   （选 Spine `MarkedListSpineFull`，链岛不重落）——待裁。
2. **`elementPre` n=0 退化支语义**：提案见 §3E 提案 B（保留 junk 缺省
   `{0}`，不加前提）——待裁。
3. **D2 的 subdivFace0_beta 尾态**：HOL 该件返回余态 `((uo,n),(f,g))`
   （与 tame_defs2.hl:352 的 subdivFace0 尾调 makeFaceFinal **不同件**）；
   树内已有 subdivFace'/subdivFace 是后者的移植。D2 已按 :79-90 独立落
   `subdivFace0Beta`（D2 文件 §B），勿复用 subdivFace'。

---

## 7. 环境事故记档（池 churn；交编排者，影响面超本车道）

**事实**：2026-11-09 编译期间，主仓 `.lake/build/lib/lean/` 池的
`Kepler/Text/LocalAuto27.olean` **被并发构建者删除**（只剩 `.olean.hash`/
`.ilean`/`.trace`；`shadow/` 下的同名 symlink 悬空指向主池）。
时间线：r2（池完好，RC=0）→ 约 40 分钟后 r3 起所有编译在
`import Kepler.Text.Reduction5Base` 的闭包（TameLp → LocalAuto16 →
LocalAuto27）上报 `object file … LocalAuto27.olean … does not exist`。
`git diff 5aa29408..HEAD` 证实本车道依赖文件（Reduction5Base/TameLp/
GoodListDefs/Graphs）零改动——排除源码漂移，唯一解释是池被重新构建
（build 进行中先删旧 olean 后写新 olean）。

**影响面**：任何 import TameLp 闭包的 lane（J1-B7、J3 定理层、J2 批 B+）
都会撞同一错误；`LEAN_PATH` 混合根无法绕过（Lean 4.32 对含 `.ilean`/
`.olean.hash` 的根不回落；实测四组 LEAN_PATH 顺序，见 logs
compile_r5/r6/r7/r8/r9）。

**车道内绕行（镜像根协议，零池写入）**：
1. `lean -o /tmp/jcajydu-j3def/build/Kepler/Text/LocalAuto27.olean
   <repo>/lean/Kepler/Text/LocalAuto27.lean`（岛重建；从 repo lean/ cwd
   跑以满足 -o 的 root 约束；该模块自带既有 sorry 声明 2 条——树内原状，
   **不在本车道消费面**，本模块零引用其定理）；
2. 把整个池 symlink 成 `/tmp/jcajydu-j3def/poolroot`（29,921 链 +
   覆盖上述 olean 为真实文件），`LEAN_PATH` 用镜像根替换池首项；
3. `-o ../poolroot/Kepler/Text/Reduction3Defs.olean` + 下游
   `import Kepler.Text.Reduction3Defs` 探针 → EXIT=0（logs/compile_r10_mirror.log）。

**编排者行动建议**：对池跑一次 `lake build Kepler.Text.LocalAuto27`
（或全量收尾构建）恢复 LocalAuto27.olean，再按 §0 验收口径复跑本车道。
本车道在 r2 已拿到池完好窗口的 RC=0 证据，结论不依赖绕行协议。

**已解决（2026-11-09 16:24，编排者）**：LocalAuto27.olean 已重建回
`.lake`（2.4 MB，RC=0）；事故归因 `auto_gate.sh` roots 步（该步已在
AGENTS §4 永久禁用）。D2 起池完好；D2 编译仍走镜像根仅因为
**D1 的 olean 不在池中**（D1 落库为 source-only），镜像根覆盖层
提供 D1 olean 并承接 D2 的 `-o` 输出——**宿主池零写入**。

---

## 8. 交接（J3 定理层起点）

- **定义层 D1+D2+D3a+D3b 全落**：J1-B7 与 J3 本体的定义前置**全部清零**
  （J1-B7 剩余 = reduction3 定理层清单；J3 剩余 = 定理层 + AQ 章 +
  More_lemma2 + 插槽实例化）。
- **下一步建议**：①编排者裁决 §6 两项提案 → 插槽一行实例化（新增
  `assumptionSet3Real`/`assumptionSetK10Real` 两个 bridge def，~10 行）；
  ②J3 定理层首批 = 低风险真证件 `transform_count_non0`（reduction3.hl:796，
  KBWPBHQ.minNum_spec 直证，j1w1-B2 已侦察 ≈15 行）+ `rtrans1`（:331）/
  `nseq0`（:344）/ `take_el`（:214）/ `upt_iota_simple`（:206）——
  全部只依赖 D1/D2 + Reduction5Base。
- **J3 本体接口**：`betwnDisjoint` 吸收 `Kepler.Text.Reduction4.betwnDisjoint`
  勿重落；K10 双落指针已在 D3b 文件头。

---

## 9. J3 定理层规划表（147 件，依赖序）+ T1 交付

### §9.0 口径

`total ^let = 170`，其中注释块内 6 件（含 `size_assumptions` 说明块与 **fgtrans 全族 :4170-4230 —— HOL 原文 :4169 起 `(*` 注释，死代码，不移植**）。有效 = **164 = 17 定义 + 147 定理**（与战役口径 147 一致）。本表 147 行 = 全部有效定理；文件序即拓扑序（HOL 顺序定义，依赖恒指向已列件）。批界按依赖层 + 每批 ≤450 Lean 行规划（HOL 大证明批内再按件拆）。

### §9.1 批次摘要

| 批 | HOL 行段 | 件数 | 主要外部依赖（模块族） | 备注 |
|---|---|---|---|---|
| T1 | 198-369 | 16 | Hypermap, Reduction2, Seq, Seq2, Ssrnat, Tame_defs, Tame_list | **本批交付 12/16**；upt_iota_simple/REPLICATE_nseq=rfl 平凡，min_num_translate→T2，AQ6_INDUCT=BLOCKED（Spine marked+Reduction2 批E） |
| T2 | 173-796 | 11 | Aq8, Aq9, Kbwpbhq, List_hypermap, More_lemma1, Pplhulj, Reduction1, Reduction2 | 含 r_trans_eq/core_split…assumption_lemma（More_lemma1 零命中）+ transform_count_add/non0（KBWPBHQ）+ generatePolygon 族（重几何） |
| T3 | 812-1125 | 12 | List_hypermap, Pplhulj, Seq, Seq2, Ssrbool, Tame_list | triple_data/core_triple 展开族（dest_triple0 机械） |
| T4 | 1179-1379 | 4 | Hypermap, Kbwpbhq, List_hypermap, Pnxvwfs, Reduction1, Reduction2, Seq, Seq2 | dest_triple_full/minimalFace 族（Pn×VWFS/Reduction1 桥） |
| T5 | 1454-1797 | 17 | Aq12, Aq23, Dangeyj, Reduction1, Reduction2, Seq, Seq2, Ssrbool | subdivFace0_beta 步进机械 + foldl 展开（Aq12/Aq23 消费） |
| T6 | 1894-2278 | 8 | Pwssrat, Reduction1, Seq, Seq2, Tame_list | size 族 + dest_triple0_cat（Pwssrat 消费） |
| T7 | 2362-2706 | 13 | Hypermap, Kbwpbhq, List_hypermap, Reduction2, Seq, Seq2, Ssrbool, Tame_list | facesAt/makeFaceFinal + reduction_A/B/C（KBWPBHQ） |
| T8 | 2750-2987 | 10 | Ohcgkfu, Seq, Seq2, Tame_list | replace/faceListAt 机械 + betwn_disjoint（j1w1 B1 已落，吸收勿重落） |
| T9 | 3079-3489 | 9 | List_hypermap, Ohcgkfu, Seq, Seq2, Tame_list | mem_faceListAt/splitFace_props 族（Ohcgkfu） |
| T10 | 3677-4105 | 13 | Aq7, Aq8, Hypermap, List_hypermap, Reduction1, Reduction2, Seq, Seq2 | K10 桥 assumption_set3_assumption_setK10 + transform 证明族（Aq7/Aq8） |
| T11 | 4269-4442 | 11 | Dangeyj, Hojodcm, Seq | fgtrans/nfgtrans 族（foldl 归纳重点；Dangeyj/Hojodcm） |
| T12 | 4578-5064 | 16 | Aq1, Hypermap, Kbwpbhq, List_hypermap, Reduction1, Reduction2, Seq, Tame_list | b_nfgtrans/batch/prebatch 族 + reduction_D/E（Aq1） |
| T13 | 5146-5295 | 5 | Seq, Seq2, Tame_list | prebatch 收尾 + b_nfgtrans_induction |
| T14 | 5390-5390 | 1 | Kbwpbhq, Reduction1, Reduction2, Seq, Tame_defs, Tame_list | main_induction（HOL 246 行，Lean 估 >450——单件成批，到时按需拆两片） |
| T15 | 5636-5636 | 1 | — | reduction_F（顶石；依赖 reduction3 全部 + reduction4/5 接口） |

注：T2 含两件挂 More_lemma1（树内零命中，建议与 J1 共立批）与 generatePolygon 族（重几何，可再拆）；T14 main_induction / T15 reduction_F 单件成批，执行时按 ≤450 行检查必要时拆片。

### §9.2 逐件依赖表（147 行）

| 批 | HOL 行 | 件 | 本文件内依赖（已列件） | 外部依赖（模块族） |
|---|---|---|---|---|
| T2 | 173 | `r_trans_eq_assumption_lemma` | r_trans_eq_assumption | More_lemma1 |
| T2 | 183 | `core_split_normal_list_assumption_lemma` | core_split_normal_list, core_split_normal_list_assumption | More_lemma1 |
| T1 | 198 | `PAIR_EQ3` | — | — |
| T1 | 206 | `upt_iota_simple` | — | Tame_defs |
| T1 | 214 | `take_el` | — | Seq, Seq2 |
| T1 | 223 | `butlast_rcons` | — | Seq, Seq2 |
| T1 | 235 | `take1` | — | Seq |
| T1 | 243 | `LAMBDA_TRIPLE` | — | — |
| T1 | 248 | `foldl_flatten` | — | Seq |
| T1 | 257 | `flatten_rcons_flatten` | — | Seq |
| T1 | 265 | `AQ6_INDUCT` | — | Reduction2, Tame_list |
| T1 | 277 | `trans_add` | — | Hypermap |
| T1 | 291 | `min_num_translate` | — | Tame_list |
| T1 | 331 | `rtrans1` | — | Hypermap |
| T1 | 344 | `nseq0` | — | Seq, Ssrnat |
| T1 | 352 | `nseq_suc` | — | Seq, Ssrnat |
| T1 | 360 | `REPLICATE_nseq` | nseq0, nseq_suc | — |
| T1 | 369 | `el_nseq` | nseq_suc | — |
| T2 | 388 | `generatePolygon_explicit_reduction` | — | List_hypermap, Pplhulj, Reduction1, Reduction2, Tame_list |
| T2 | 456 | `subdivFace0_alt2_finals` | — | Reduction1 |
| T2 | 492 | `subdivFaceFinal2_finals` | subdivFace0_alt2_finals | Reduction1, Tame_defs |
| T2 | 515 | `transform_count_add` | trans_add, min_num_translate | Kbwpbhq, Reduction2, Tame_list, Uaghhbm |
| T2 | 566 | `ntrans_final_list1` | rtrans1 | Aq8, Aq9, Reduction2, Seq, Tame_list |
| T2 | 592 | `ntrans_final_list` | trans_add, transform_count_add, ntrans_final_list1 | Kbwpbhq, Reduction2, Tame_defs2 |
| T2 | 623 | `generateNonfinalPolygon_reduction` | AQ6_INDUCT, generatePolygon_explicit_reduction, subdivFaceFinal2_finals, ntrans_final_list | Kbwpbhq, Reduction2, Seq, Tame_defs, Tame_list |
| T2 | 720 | `reduction_subdivFace` | generateNonfinalPolygon_reduction | Reduction1, Tame_list |
| T2 | 796 | `transform_count_non0` | — | Kbwpbhq, Reduction2 |
| T3 | 812 | `triple_data_nonnil` | triple_data, transform_count_non0 | Seq |
| T3 | 833 | `core_triple_nonnil` | core_triple, triple_data_nonnil | — |
| T3 | 846 | `sizel_3_concl` | — | List_hypermap, Pplhulj, Tame_list |
| T3 | 863 | `dest_triple0_nonnil` | — | Tame_list |
| T3 | 888 | `hd_dest_triple0` | — | Tame_list |
| T3 | 913 | `last_dest_triple0` | — | Tame_list |
| T3 | 938 | `el_core_triple` | triple_data, core_triple | Seq, Tame_list |
| T3 | 961 | `size_core_triple` | triple_data, core_triple | Seq |
| T3 | 970 | `last_core_triple` | transform_count_non0, core_triple_nonnil, el_core_triple, size_core_triple | — |
| T3 | 998 | `hd_vs_some_v` | transform_count_non0, core_triple_nonnil, dest_triple0_nonnil, hd_dest_triple0, el_core_triple | Tame_list |
| T3 | 1067 | `last_vs_some_prev` | core_triple_nonnil, dest_triple0_nonnil, last_dest_triple0, last_core_triple | Tame_list |
| T3 | 1125 | `dest_triple0_mem` | — | Seq2, Ssrbool, Tame_list |
| T4 | 1179 | `minimalFace_core` | — | Hypermap, List_hypermap, Reduction1, Seq, Tame_list |
| T4 | 1268 | `mem_core_triple_minimalFace` | el_core_triple, size_core_triple, minimalFace_core | Kbwpbhq, Pnxvwfs, Reduction2, Tame_list |
| T4 | 1322 | `dest_triple_full_all_filter` | dest_triple0_mem, mem_core_triple_minimalFace | Hypermap, Reduction1, Seq, Seq2, Tame_list |
| T4 | 1379 | `reduction_subdivFace2` | reduction_subdivFace, sizel_3_concl, hd_vs_some_v, last_vs_some_prev, dest_triple_full_all_filter | Ssrbool, Tame_list |
| T5 | 1454 | `subdivFace0_beta_subdivFace0_alt` | subdivFace0_beta | Tame_list |
| T5 | 1479 | `subdivFace_subdivFace0_beta` | subdivFace0_beta, LAMBDA_TRIPLE, subdivFace0_beta_subdivFace0_alt | Reduction1, Ssrbool, Tame_list |
| T5 | 1499 | `subdiv_single_step_paired` | subdiv_single_step | — |
| T5 | 1522 | `subdivFace0_beta_foldl_steps` | subdivFace0_beta, subdiv_single_step, LAMBDA_TRIPLE, subdiv_single_step_paired | Seq |
| T5 | 1537 | `subdivFace0_beta_foldl_steps_alt` | subdivFace0_beta, subdiv_single_step, subdivFace0_beta_foldl_steps | — |
| T5 | 1548 | `subdiv_triple_step_paired` | subdiv_triple_step | — |
| T5 | 1560 | `subdivFace0_alt2_foldl_steps` | subdiv_triple_step, LAMBDA_TRIPLE, subdiv_triple_step_paired | Seq |
| T5 | 1572 | `subdivFace0_alt2_foldl_steps_alt` | subdiv_triple_step, subdivFace0_alt2_foldl_steps | — |
| T5 | 1583 | `dest_triple0_step_paired` | dest_triple0_step | — |
| T5 | 1607 | `dest_triple0_step_last_nonnil` | dest_triple0_step, dest_triple0_step_paired | Seq, Seq2, Tame_list |
| T5 | 1626 | `dest_triple0_foldl_steps` | dest_triple0_step, LAMBDA_TRIPLE, flatten_rcons_flatten, dest_triple0_step_paired, dest_triple0_step_last_nonnil | Aq23, Seq, Tame_list |
| T5 | 1650 | `foldl_step_last_nonnil` | dest_triple0_step, dest_triple0_step_last_nonnil | Seq |
| T5 | 1665 | `subdiv_single_step_betwn` | subdiv_single_step | Aq12, Dangeyj, Seq, Seq2, Tame_list |
| T5 | 1729 | `subdiv_single_step_nseg` | subdiv_single_step, nseq_suc | Seq, Ssrnat, Tame_list |
| T5 | 1742 | `subdiv_single_step_initial_seg` | subdiv_single_step, subdiv_single_step_betwn | Seq, Seq2, Tame_list |
| T5 | 1767 | `subdiv_single_step_final_seg` | subdiv_single_step, subdiv_single_step_betwn | Seq, Seq2, Tame_list |
| T5 | 1797 | `marked_list_element_pre` | element_pre | Reduction2 |
| T6 | 1894 | `size_initial_seg` | — | Seq, Tame_list |
| T6 | 1913 | `size_final_seg` | — | Seq, Tame_list |
| T6 | 1934 | `dest_triple0_cat` | — | Tame_list |
| T6 | 1971 | `dest_triple0_cat2` | dest_triple0_step, dest_triple0_foldl_steps, foldl_step_last_nonnil, dest_triple0_cat | Seq |
| T6 | 1995 | `size_dest_triple0_cons` | dest_triple0_cat | Seq, Seq2, Tame_list |
| T6 | 2015 | `size_dest_triple0_cons2` | dest_triple0_cat | Seq, Seq2, Tame_list |
| T6 | 2055 | `size_vs` | take_el, take1, core_triple_nonnil, dest_triple0_nonnil, last_dest_triple0, el_core_triple …+7 | Pwssrat, Seq, Seq2, Tame_list |
| T6 | 2278 | `reduction_A` | element_pre, minimalFace_core, reduction_subdivFace2, marked_list_element_pre, assumption_set3, size_vs | Reduction1, Tame_list |
| T7 | 2362 | `uniq_replace_map` | — | Seq |
| T7 | 2377 | `facesAt_v2_makeFaceFinal` | — | — |
| T7 | 2387 | `facesAt_v2_map_final` | uniq_replace_map, facesAt_v2_makeFaceFinal | — |
| T7 | 2401 | `facesAt_makeFaceFinal` | — | Tame_list |
| T7 | 2414 | `facesAt_map_final` | uniq_replace_map, facesAt_makeFaceFinal | — |
| T7 | 2428 | `good_faces_makeFaceFinal` | facesAt_v2_map_final, facesAt_map_final | Seq, Seq2, Tame_list |
| T7 | 2449 | `vs_nonnil` | core_triple_nonnil, dest_triple0_nonnil | Tame_list |
| T7 | 2478 | `reduction_B` | subdivFace0_beta, LAMBDA_TRIPLE, hd_vs_some_v, subdivFace_subdivFace0_beta, assumption_set3, reduction_A …+2 | Reduction2, Ssrbool, Tame_list |
| T7 | 2571 | `final_list_pairs` | — | List_hypermap, Seq |
| T7 | 2593 | `final_list_pairs_core` | final_list_pairs | Hypermap |
| T7 | 2611 | `marked_list_mark_rtrans` | — | Reduction2, Tame_list |
| T7 | 2629 | `reduction_C` | subdivFace0_beta, assumption_set3, reduction_B, final_list_pairs_core, marked_list_mark_rtrans | Kbwpbhq, Reduction2, Seq, Seq2, Tame_list |
| T7 | 2706 | `lnrx_induction` | core_split_normal_list_assumption, r_trans_eq_assumption, element_pre, trans_add | Kbwpbhq, Reduction2, Tame_list |
| T8 | 2750 | `el_list_update` | — | Seq |
| T8 | 2768 | `el_mapAt` | el_list_update | Seq |
| T8 | 2791 | `size_mapAt` | — | — |
| T8 | 2812 | `el_replacefacesAt` | el_mapAt | — |
| T8 | 2824 | `replace_uniq` | — | Seq |
| T8 | 2840 | `all_nseq` | nseq0, nseq_suc | Seq |
| T8 | 2851 | `betwn_disjoint` | — | Tame_list |
| T8 | 2875 | `all_uniq_faceListAt_lemma` | REPLICATE_nseq, el_replacefacesAt, replace_uniq, all_nseq, betwn_disjoint | Ohcgkfu, Seq, Seq2, Tame_list |
| T8 | 2979 | `facesAt_graph` | — | Tame_list |
| T8 | 2987 | `replace_perm_eq` | — | Seq, Seq2, Tame_list |
| T9 | 3079 | `replace_filter2` | — | Seq |
| T9 | 3096 | `mem_replace` | — | Seq |
| T9 | 3111 | `mem_replace3` | — | Seq |
| T9 | 3126 | `replace_filter3` | replace_filter2, mem_replace | Seq |
| T9 | 3148 | `mem_faceListAt_lemma` | REPLICATE_nseq, el_nseq, el_replacefacesAt, betwn_disjoint, facesAt_graph, replace_perm_eq …+3 | Ohcgkfu, Seq, Tame_list |
| T9 | 3323 | `mem_flatten_facelistat` | — | Seq, Seq2 |
| T9 | 3339 | `splitFace_props` | betwn_disjoint, mem_flatten_facelistat | List_hypermap, Seq, Seq2, Tame_list |
| T9 | 3452 | `all_uniq_faceListAt` | LAMBDA_TRIPLE, all_uniq_faceListAt_lemma, splitFace_props | — |
| T9 | 3489 | `mem_faceListAt` | PAIR_EQ3, LAMBDA_TRIPLE, assumption_set3, mem_replace3, mem_faceListAt_lemma, splitFace_props | List_hypermap, Seq, Seq2 |
| T10 | 3677 | `assumption_set3_assumption_setK10` | assumption_set3, assumption_setK10 | — |
| T10 | 3690 | `split_normal_list_split_face` | core_split_normal_list, core_split_normal_list_assumption, element_pre, assumption_setK10 | Reduction2 |
| T10 | 3730 | `good_faces_transform_lemma` | core_split_normal_list_assumption, element_pre, marked_list_element_pre, all_uniq_faceListAt, mem_faceListAt, assumption_setK10 …+1 | Hypermap, List_hypermap, Reduction1, Reduction2, Seq, Tame_defs …+2 |
| T10 | 3899 | `indexl_replace` | — | Seq, Seq2 |
| T10 | 3918 | `not_uniq_replace` | — | Seq, Tame_list |
| T10 | 3930 | `indexl_uniq_replace` | indexl_replace, not_uniq_replace | — |
| T10 | 3941 | `index_rtrans` | indexl_replace | Aq7, Hypermap, List_hypermap, Reduction2, Seq, Tame_list |
| T10 | 3983 | `indexl_map_uniq` | — | Aq8, Seq |
| T10 | 3998 | `indexl_core` | indexl_map_uniq | Tame_list |
| T10 | 4010 | `indexl_splitFace` | indexl_uniq_replace, indexl_map_uniq | Reduction2, Seq, Tame_defs, Tame_list |
| T10 | 4047 | `AQIUNPP` | — | Reduction2, Tame_list |
| T10 | 4058 | `core_rtrans` | index_rtrans, indexl_core, indexl_splitFace, AQIUNPP | Tame_list |
| T10 | 4105 | `fgraph_quotient_list_transform` | core_split_normal_list, core_split_normal_list_assumption, r_trans_eq_assumption, element_pre, nfgtrans, take1 …+9 | Reduction2, Seq, Tame_defs |
| T11 | 4269 | `foldl_rcons` | — | Seq |
| T11 | 4277 | `nfgtrans0` | nfgtrans | Seq |
| T11 | 4285 | `nfgtrans1` | subdiv_triple_step, nfgtrans, take1, transform_count_non0, core_triple_nonnil, el_core_triple | Seq |
| T11 | 4314 | `nfgtrans_transform_count` | nfgtrans, size_core_triple, subdivFace0_alt2_foldl_steps_alt | Seq |
| T11 | 4331 | `drop_iota` | — | Seq |
| T11 | 4345 | `drop_core_triple` | triple_data, core_triple, trans_add, transform_count_add, drop_iota | Seq |
| T11 | 4373 | `nfgtrans_add` | nfgtrans, drop_core_triple | Seq |
| T11 | 4402 | `b_nfgtrans0` | batch, b_nfgtrans | Seq |
| T11 | 4417 | `batch_k` | batch, size_core_triple, dest_triple0_foldl_steps | Seq |
| T11 | 4433 | `cond_pair` | — | — |
| T11 | 4442 | `b_nfgtransk` | element_pre, subdivFace0_beta, subdiv_single_step, b_nfgtrans, transform_count_non0, el_core_triple …+10 | Dangeyj, Hojodcm, Seq |
| T12 | 4578 | `reduction_D` | element_pre, b_nfgtrans, minimalFace_core, marked_list_element_pre, reduction_C, assumption_setK10 …+5 | Reduction1, Tame_list |
| T12 | 4682 | `reduction_E` | transform_count_non0, assumption_setK10, b_nfgtrans0, reduction_D | — |
| T12 | 4735 | `nfgtrans_suc` | subdiv_triple_step, trans_add, AQIUNPP, nfgtrans1, nfgtrans_add | Kbwpbhq |
| T12 | 4771 | `nfgtrans_mem` | PAIR_EQ3, LAMBDA_TRIPLE, subdiv_triple_step_paired, nfgtrans0, nfgtrans_suc | Tame_list |
| T12 | 4814 | `nfgtrans_fst` | core_split_normal_list_assumption, r_trans_eq_assumption, element_pre, LAMBDA_TRIPLE, trans_add, subdiv_triple_step_paired …+4 | Kbwpbhq, Reduction2, Seq |
| T12 | 4884 | `marked_list_good_quotient` | — | Hypermap, Tame_list |
| T12 | 4896 | `marked_list_uniq_quotient` | marked_list_good_quotient | List_hypermap |
| T12 | 4910 | `prebatch_batch` | batch, prebatch | — |
| T12 | 4918 | `prebatch0` | dest_triple0_step, prebatch | Seq |
| T12 | 4927 | `prebatch_suc` | dest_triple0_step, prebatch, take_el, el_core_triple, size_core_triple, foldl_rcons | — |
| T12 | 4953 | `dest_triple0_rcons_paired` | dest_triple0_rcons | — |
| T12 | 4970 | `dest_triple0_step_rcons` | dest_triple0_step, dest_triple0_rcons | Seq |
| T12 | 4985 | `dest_triple0_step_rcons_paired` | dest_triple0_step, dest_triple0_rcons, dest_triple0_step_paired, dest_triple0_rcons_paired | Seq |
| T12 | 5000 | `b_nfgtrans_suc` | subdiv_single_step, b_nfgtrans, prebatch, dest_triple0_rcons, b_nfgtrans0, prebatch_batch …+2 | Aq1, Seq |
| T12 | 5037 | `prebatch1` | dest_triple0_step, prebatch, take1, core_triple_nonnil, el_core_triple | Aq1, Seq |
| T12 | 5064 | `prebatch_suc_explicit` | prebatch, dest_triple0_rcons, prebatch_suc, dest_triple0_rcons_paired, dest_triple0_step_rcons, prebatch1 | Seq, Tame_list |
| T13 | 5146 | `batch_nonnil` | prebatch_batch, prebatch1, prebatch_suc_explicit | Seq |
| T13 | 5179 | `batch_nil_prebatch_nil` | prebatch, prebatch0, batch_nonnil | — |
| T13 | 5202 | `the_last_last_prebatch` | prebatch, prebatch1, prebatch_suc_explicit | Seq |
| T13 | 5232 | `b_nfgtrans1` | subdiv_single_step, dest_triple0_rcons, upt_iota_simple, LAMBDA_TRIPLE, subdiv_single_step_nseg, b_nfgtrans0 …+2 | Seq, Seq2, Tame_list |
| T13 | 5295 | `b_nfgtrans_induction` | subdiv_single_step, upt_iota_simple, LAMBDA_TRIPLE, subdiv_single_step_betwn, subdiv_single_step_nseg, b_nfgtrans0 …+6 | Seq, Seq2, Tame_list |
| T14 | 5390 | `main_induction` | core_split_normal_list_assumption, r_trans_eq_assumption, element_pre, nfgtrans, LAMBDA_TRIPLE, trans_add …+16 | Kbwpbhq, Reduction1, Reduction2, Seq, Tame_defs, Tame_list |
| T15 | 5636 | `reduction_F` | r_trans_eq_assumption_lemma, core_split_normal_list_assumption_lemma, assumption_setK10, reduction_E, main_induction | — |
### §9.3 T1 批交付（本口）

文件 `lean/Kepler/Text/Reduction3Thm1.lean`（**156 行**；imports = `Kepler.Text.Reduction3DefsAssumption`；namespace `Kepler.Text.Reduction3` 续段）：

| Lean 件 | HOL 锚 | 公理探针 |
|---|---|---|
| pairEq3 | PAIR_EQ3 :198 | `[propext]` |
| takeEl | take_el :214 | `[propext]` |
| butlastRcons | butlast_rcons :223 | `[propext]` |
| take1 | take1 :235 | 无 |
| lambdaTriple | LAMBDA_TRIPLE :243 | `[Quot.sound]` |
| foldlFlatten | foldl_flatten :248 | `[propext, Quot.sound]` |
| flattenRconsFlatten | flatten_rcons_flatten :257 | `[propext]` |
| transAdd | trans_add :277 | 标准三 |
| rtrans1 | rtrans1 :331 | 标准三 |
| nseqZero | nseq0 :344 | 无 |
| nseqSucc | nseq_suc :352 | 无 |
| elNseq | el_nseq :369 | `[propext]` |

**编译证据**：`logs/t1_r2.log` —— r2 EXIT=0、零 error/warning（r1 报 4 处机械错：`List.getElem` 访问器不存在→`[i]'h` 记号、take1 nil 支 False 消去、**`Kepler.Text.ly`（SphereKit，ℝ→ℝ）在父命名空间遮蔽 `Reduction5.ly`→全限定**、elNseq 同前）；12 件全零 sorryAx。

**T1 遗项**：`upt_iota_simple`/`REPLICATE_nseq` 在 Lean 侧因 `upt=iota=range'`、`nseq=replicate` 为同一定义而退化为 rfl（不另立件，已在规划表核销）；`min_num_translate` 挂 T2（需 minNum 规格引理）；`AQ6_INDUCT` **BLOCKED**（需 Spine `MarkedListSpineFull` 实例化 + `Reduction2.transform_assumption_v2_lemma`，j2w1 批 E 未落）。

**纪律**：主仓零写入；oleans 写 `/tmp/jcajydu-j3def/build/`（`-o` 指 /tmp）；每轮前 pgrep 确认无并发 lean + vm_stat（编译时 free≈1.08M 页）；`patch_thm1.diff`（`git diff --no-index`）apply-check **PASS**。

### §9.4 T2 批交付（含卡点裁定；AGENTS §7 不硬啃）

**卡点（机器核实）**：`transform_count_non0`（reduction3.hl:796）与
`transform_count_add`（:515）**均依赖 `reduction2.transform_assumption_v2_lemma`**
（HOL 证词经 `Kbwpbhq.final_list_transform_count`〔KBWPBHQ.hl:352〕→
`KBWPBHQ0`〔:57〕→ `Nuxcoea.MIN_LEAST`；:515 另需 `rtrans_final_prop`
（j2w1 落 Spine 岛，链岛不跨岛）+ `AQIUNPP3` + `Uaghhbm.MIN_NUM_SUBSET`）。
`transform_assumption_v2` 无条件形树内未落（j2w1 缺口 A：AQ1-AQ13 章）。
另：`transform_count_not`（KBWPBHQ.hl:85，minNum_spec 直证件）**已由 j1w1
落 `Kepler.Text.Reduction4.transformCount_not`**（fa1b9278），本批不重复。
故两件以 **hfinal 条件槽形**落地（hfinal = final_list_transform_count 的
结论；批 E 落库后一行代入恢复原形），并**预跳 T3 独立件**。

文件 `lean/Kepler/Text/Reduction3Thm2.lean`（303 行；imports =
`Kepler.Text.Reduction3Thm1` + `Kepler.Text.Reduction5`〔minNum_spec 载体；
j1w1 Reduction4.lean:56-57 同三 import 制式〕）：

| Lean 件 | HOL 锚 | 公理探针 |
|---|---|---|
| minNumTranslate ✚无条件 | min_num_translate :291 | 标准三 |
| transformCountNon0（hfinal 槽） | transform_count_non0 :796 | 标准三 |
| transformCountAdd（hfinal 槽） | transform_count_add :515 | 标准三 |
| tripleDataV4Length（支撑） | （size 组合件） | 标准三 |
| tripleDataNonnil（hfinal 槽） | triple_data_nonnil :812 | 标准三 |
| coreTripleNonnil（hfinal 槽） | core_triple_nonnil :833 | 标准三 |
| destTriple0Nonnil | dest_triple0_nonnil :863 | `[propext]` |
| hdDestTriple0 | hd_dest_triple0 :888 | `[propext]` |
| lastDestTriple0 | last_dest_triple0 :913 | `[propext]` |

**编译证据**：`logs/t2_r7_final.log` —— EXIT=0、**零 error/warning**、9 探针
全标准三子集、零 sorryAx（r1-r6 六轮机械错：注释框早闭、`minNum_spec` 需
import `Kepler.Text.Reduction5`、set-builder 成员 rw 需先 `show`、omega 双
原子→改 calc、`getLast?_cons` 非 simp 标记、`getLastD_congr` 声明后置）。
**red 记录**：`lastDestTriple0` 落成 `getLast?` 形（比 getLastD 更贴 HOL 的
`SOME` 结论；`getLast?_cons_cons`/`getLast?_append` 直证）。

---

## 10. L1 交付（DEF-FIX 章程 chain-list-defs：链世界列表定义族前三件）

章程 `docs/def-fix-charters/chain-list-defs/CHARTER.md`；本项**只落定义**
（零陈述改动、零证明义务），L2（flagList/sFlagList/markedList）未做。

文件 `lean/Kepler/Text/ChainListsL1.lean`（**118 行**；imports =
`Kepler.Text.Reduction5Base`；namespace `Kepler.Text.ChainLists`）：

| Lean 件 | HOL 锚 | 形 |
|---|---|---|
| oneStepList（辅助①） | tame_defs2.hl:81-82 | `def : fgraph ℕ → Dart → Dart → Prop` |
| fLast（辅助②） | tame_defs2.hl:78-79 | `def`（LAST ↦ getLastD (0,0) 缺省） |
| loopList | tame_defs2.hl:84-86 | `def`（∀x∈s: dart 成员 + 一步关系） |
| normalList | tame_defs2.hl:93-100 | `noncomputable def`（5 合取块逐字；**hL : GoodList L 显式参数**，见下） |
| findList | list_hypermap-compiled.hl:49-50 | `def`（两方程递归） |
| findListNil ✚ | （rfl 级） | `[propext, Quot.sound]`，零 sorryAx |

**与章程的 DIFFERS（必要适配，交编排者）**：`normal_list` 第 5 合取含
`node (hypermap_of_list L) d`；HOL 的 `hypermap_of_list` 对 L 全定义，
树内唯一载体 `TameLp.hypermapOfList L (hL : GoodList L)`（TameLp.lean:5188）
需 `GoodList L`（构造依赖 `(listOfDarts L).Nodup`）。故 `normalList` 取
**显式参数 `(hL : GoodList L)`**——与链侧既有先例 `GoodListNodesTl L
(hL : GoodList L)`（TameLp.lean:5278）同形；D3b 三载体实例化配方
`fun L => ∀ hL, …` 直接适配。若编排者认为违反章程「不得复用 GoodList
参数」字面，请裁决——替代方案（自造 node 轨道集）须新增第 4 个定义，
超出「只落定义」范围。
辅助定义数 = 2（oneStepList/fLast，≤3 章程门槛），无其他缺口。

**编译证据**：`logs/l1_r2.log` —— EXIT=0、零 error/warning、5 签名逐一
打印（`#check`）、`findListNil` 零 sorryAx（r1 修 `hypermapOfList` 需
`open Kepler.Text.TameLp`）。

**解锁面（章程 §4）**：j1w1 M0a 剩余 13 件 + D3b 三载体实例化
（`GoodNodesL` 用 `GoodListNodesTl`；`Marked` 待 L2 的 markedList 或
Spine 载体一行代入）。

---

## 11. L2 交付（DEF-FIX 章程 chain-list-defs：flagList / sFlagList / markedList）

章程 §4 第二步；**只落定义**，不证 marked_list 的 9 合取性质；不动 Spine
双家。文件 `lean/Kepler/Text/ChainListsL2.lean`（**141 行**；imports =
`Kepler.Text.ChainListsL1`；namespace `Kepler.Text.ChainLists` 续段）：

| Lean 件 | HOL 锚 | 形 |
|---|---|---|
| finalDartList（辅助①） | tame_defs2.hl:146-147 | `def`（filter final_list → flatten） |
| contourList（辅助②） | tame_defs2.hl:88-91 | `def`（dart 成员 + 相邻一步；EL ↦ getD） |
| sList（辅助③） | tame_defs2.hl:491-493 | `noncomputable def`（`range' 1 (lm L r d)` map `fList^[i]`） |
| flagList | tame_defs2.hl:512-526 | `def`（contour 连通段 ∃ 形 + 终面 e_list 落表） |
| sFlagList | tame_defs2.hl:495-510 | `noncomputable def`（同上 + `s_list`/`++` 版 + `y ∉ sList` 前提） |
| markedList | tame_defs2.hl:550-564 | `noncomputable def`（**9 合取块逐字**；`(hL : GoodList L)` 显式参数同 L1 批准口径） |

**辅助定义数 = 3（= 章程门槛，未超）**：finalDartList/contourList/sList。

**编译证据**：`logs/l2_r1.log` —— **首轮 EXIT=0、零 error/warning**；6 签名
逐一打印（`#check`）；无"定义即引理"件（章程"只落定义"；零 sorryAx）。

**D3b 实例化（落库后可一行代入，陈述零改）**：
```
Marked := fun (L : fgraph ℕ) (N : List (List Dart)) (r : List Dart) (x : Dart) =>
  ∀ (hL : GoodList L), Kepler.Text.ChainLists.markedList L hL N r x
GoodNodesL := fun L => ∀ hL, Kepler.Text.TameLp.GoodListNodesTl L hL
IsRestrictedL := fun L => ∀ hL, (Kepler.Text.TameLp.hypermapOfList L hL).IsRestricted
```
（`assumptionSet3`/`assumptionSetK10` 的三槽按上式填充即恢复 HOL 全形；
j1w1 M0a 剩余 13 件的 marked_list 载体亦就此解锁。）

---

## 12. D3b 实例化 + 链/Spine 逐点桥（`Reduction3DefsAssumptionInst.lean``Reduction3Thm6B.lean`，136 行）

### §12.1 实例化（陈述零改，转发定义 + `@[simp]` 展开）

| Lean 件 | 形 |
|---|---|
| `MarkedSlot` | `fun L N r x => ∀ hL, ChainLists.markedList L hL N r x` |
| `GoodNodesSlot` | `fun L => ∀ hL, TameLp.GoodListNodesTl L hL` |
| `IsRestrictedSlot` | `fun L => ∀ hL, (TameLp.hypermapOfList L hL).IsRestricted` |
| `assumptionSet3Full` | `def : Prop := assumptionSet3 GoodNodesSlot IsRestrictedSlot MarkedSlot` |
| `assumptionSetK10Full` | `def : Prop := assumptionSetK10 GoodNodesSlot IsRestrictedSlot MarkedSlot` |
| `assumptionSet3Full_unfold` / `assumptionSetK10Full_unfold` ✚ | `@[simp]` 等式展开（rfl），探针标准三 |

（注意 D3b 的槽序为 `assumptionSet3 (GoodNodesL) (IsRestrictedL) (Marked)`——
实例化调用按此顺序。）

### §12.2 逐点桥（9 条，全无条件；`#print axioms` 全标准三子集，零 sorryAx）

| 桥 | 件 | 差异面 |
|---|---|---|
| junk 折叠 | `getLast!_eq_getLastD` | `getLast!` ↔ `getLastD (0,0)`（Inhabited 缺省=0,0 定义性） |
| junk 折叠 | `getElem!_eq_getD` | `l[i]!` ↔ `getD i (0,0)` |
| `finalList_iff_finalListSpine` | Iff.rfl | 同体 |
| `findList_eq_findListSpine` | 归纳 | 递归 ↔ `find?` |
| `fLast_iff_fLastSpine` | 折叠 | getLastD ↔ getLast! |
| `oneStepList_iff_oneStepListSpine` | Iff.rfl | 同体 |
| `loopList_iff_loopListSpine` | unfold | 同体 |
| `normalList_iff_normalListSpine` | unfold+折叠 | node 合取同用 hypermapOfList |
| `contourList_iff_contourListSpine` | unfold+折叠 | getD ↔ [i]! |
| `finalDartList_eq_finalDartListSpine` | filter 谓词等式（`decide_eq_decide`） | decide 实例差异（Spine 侧 Classical） |

### §12.3 UNRESOLVED（桥的剩余缺口，精确记账）

1. **`parts`/`quotientList` 桥未落**（阻塞 `flagList↔FlagListSpine`、
   `sFlagList↔SFlagListSpine`、`markedList↔MarkedListSpineFull` 的完整
   iff）：两实现的递归形不同——链侧 `partitionIntoAtom0` 模式匹配 `acc`
   且条件用 `n r == a.headD r`（BEq + 当前 dart 作缺省）；Spine 侧
   `if acc = []` 后接 `n r = acc.head!.head!`（DecidableEq + `head!`
   缺省）。**可证路线**：对 `l` 归纳、泛化 `acc` 并携带不变式
   「acc 中原子非空」（递归保持），配合 `headD≡head!`（非空）
   与 `beq_iff_eq` 条件等价；估计 60-90 行。本轮按编排者授权先记账。
2. **`sList` 桥未落（junk 支不可证等）**：`lm` 用 `minNum`（epsilon），
   `lMSpine` 用 `minNumSpine = sInf`；当 l'm 的极值集**为空**（r=[] 且
   x=fList x 的固定点）时两者取各自 junk（epsilon 任意 vs 0），不可证等。
   条件形可落：`Nonempty {m | …} → sList = sListSpine`（待下批，20 行）。
   故 `sFlagList` 桥须挂此条件槽。

### §12.4 环境勘误（对 j1w1 旧禁令的机器证据修正）

`Kepler.Text.TameSpine.TameList13` 的 import 闭包 **1130 模块**，其中
**不含 `Kepler.Assembly`**（只含非环底座 `Kepler.Assembly.GoodListDefs`；
`TameList1.lean:37` 现为 narrowed import）。故本桥文件（同时 import
链岛 + TameList13）闭包 Assembly-free，**链岛文件可安全引用桥件**；
j1w1 的「绝不 import 任何 TameSpine.*」依据已过时（其真实关切
= 主模块成环，已消除）。

### §12.5 T8 / 参数形实例化扫描

J3 定理层现无件卡在「假设集是参数形」上：T8 的 `betwn_disjoint` 已被
j1w1 以泛型件落库（`Kepler.Text.Reduction4.betwnDisjoint`，不涉三槽）；
D3b 两件为唯一参数形陈述，§12.1 已实例化完毕。

**编译证据**：`logs/inst_r5.log` —— EXIT=0、零 error/warning；5 探针
全标准三子集、零 sorryAx（r1-r4 四轮机械错：实参顺序、
junk 引理缺 rfl、simp 已闭合后的多余 closer、`decide` 实例差异）。

---

## 13. T3 批交付（`Reduction3Thm3.lean`，213 行）

文件 imports = `Reduction3Thm2` + `ChainListsL1` + `Kepler.Graphs.Plane1` +
`Kepler.Graphs.ListAuxLemmas`；namespace `Kepler.Text.Reduction3` 续段。

| Lean 件 | HOL 锚 | 公理探针 |
|---|---|---|
| loopChoice2（载体 def） | tame_defs2.hl:722-730 | —（def；即 D3b/markedList 消费的 loop_choice2 形） |
| destTriple0Mem | dest_triple0_mem :1125 | 标准三 |
| elCoreTriple | el_core_triple :938 | 标准三 |
| lastCoreTriple | last_core_triple :970 | 标准三 |

**无条件化处理**：el/last_core_triple 的 HOL 载体前提（good/marked/
is_restricted）在证明中只喂 `transform_count_non0`；本批分别以
`i < transformCount`（el 的在界已含）与 `h0 : transformCount ≠ 0`
直给——批 E 后由 T2 `transformCountNon0` 一行供给。**零 sorryAx**。

**T3 剩余 3 件裁定（缓 T4，侦察结论已在文件头）**：
`hd_vs_some_v`(:998)/`last_vs_some_prev`(:1067) 需 `loop_choice2` 的
`x = LAST(find_list p d)` 与 minimalVertex 关联理论（HOL 以 marked
合取 + betwn 等式链 ASM_MESON 收口），估 ~180 行非机械面；
`sizel_3_concl`(:846) 挂 `mem_find_face`/`marked_list_of_dart`/
`is_restricted_size_face`（Spine 侧 TameList56:353 在册，按新口径可跨岛
但需单文件闭包核验）——归入 Spine 面大小事实批。

**编译证据**：`logs/t3_r4.log` —— EXIT=0、零 error/warning；3 探针全标准三、
零 sorryAx（r1-r3 机械错：注释框早闭、缺 ChainLists import、
`okS_some` 成员化简、`[i]'h` 记号、**`++` 是 infixl（左结合）——okS 证明树
须左组**、`inbetween_inset` 限定名）。

---

## 14. parts 桥 + 全 iff 交付（`ChainBridgeParts.lean`，268 行）

文件 imports = `ChainListsL2` + `Reduction3DefsAssumptionInst` +
`TameSpine.TameList13`（闭包 Assembly-free）。**§12.3 的两项 UNRESOLVED
之一（parts/quotient 桥）就地关闭**：

| Lean 件 | 内容 | 公理探针 |
|---|---|---|
| partitionIntoAtom0_eq | 链 = Spine（归纳 + AtomsNE 不变式 + `eq_3`/`eq_2` + 条件桥） | `[propext, Quot.sound]` |
| parts_eq_partsSpine | 由上式（`partitionIntoAtom [] r.reverse`） | `[propext, Quot.sound]` |
| coreList_eq_coreListSpine | `head!` ↔ `headD (0,0)`（逐元素 cases） | （同上） |
| quotientList_eq_quotientListSpine | 由 parts + coreList | `[propext, Quot.sound]` |
| flagList_iff_flagListSpine | 完整 iff（contour/parts/finalDartList 桥 + junk 双向转换） | 标准三 |
| sFlagList_iff_sFlagListSpine | 完整 iff（**挂 sList 相等槽** `hs`，见下） | 标准三 |
| markedListCore_iff_markedListSpine | 7 合取核心 ↔ `MarkedListSpine`（无条件） | 标准三 |
| markedList_iff_markedListSpineFull | **9 合取全 iff**（挂 `hs` 槽） | 标准三 |

零 sorryAx；`patch_parts.diff` apply-check **PASS**；主仓零写入；olean 待装池：
`/tmp/jcajydu-j3def/build/Kepler/Text/ChainBridgeParts.olean`。

### §14.1 关键机械发现（对后续车道有效，含此前判断的勘误）

1. **方程引理形态**（本轮决定性诊断）：`Reduction5.partitionIntoAtom0.eq_3`
   的 RHS 是 **`if (n r == a.headD r) = true then … else …`**（Prop-ite），
   **不是 `bif`/`cond`**——rfl/show 不成立的原因就在此；正确路线是
   `rw [eq_3, eq_2, if_neg …, if_pos/if_neg]` 分支化（`ite_eq_cond_decide`
   那套不需要）。前置诊断轮（#check eq_1/2/3 + 最小 example）一次解决。
2. **绑定形态不对称**：链侧 `flagList`/`sFlagList` 是 `∀ u v, u∈→v∈→`
   （grouped），Spine 侧是 `∀ u, u∈→∀ v, v∈→`；iff 两个方向的 `intro`
   次序与 `h1` 调用次序相反（mp: intro u hu v hv + h1 u v hu hv；
   mpr: intro u v hu hv + h1 u hu v hv）。
3. **junk 双向转换**：mp（链→Spine）需 `headD→head!`、`getLastD→getLast!`；
   mpr 反向（`rw [← getLast!_eq_getLastD]`、`.symm.trans` 链）。
4. `List.not_mem_nil` 的 `a` 为隐式（`List.not_mem_nil a` 是类型错误）；
   空表成员矛盾用 `absurd ha List.not_mem_nil`。

### §14.2 保留的 UNRESOLVED（原两项之二）

**sList 槽**（inst §12.3-2 未变）：`lm`=minNum/epsilon vs `lMSpine`=sInf，
在 l'm 极值集空（r=[] 且 x 为 fList 不动点）时 junk 不可证等；本文件
`sFlagList_iff_sFlagListSpine` / `markedList_iff_markedListSpineFull` 以
显式 `hs : sList L r x = TameSpine.sListSpine L r x` 槽落地（陈述零改，
槽由消费处 `Nonempty` 供给或经日后条件形引理一行填）。

### §14.3 止损记账（诚实）

按排期预算 ≤200 行：实落 **268 行**（超 68 行，主因：①栏头；
②四段 iff 的 junk 双向转换逐分支展开）。轮次 r1-r8（r1 注释早闭、r2 方程
形态、r3 诊断、r4-r7 绑定/junk/前提机械错、r8 全绿）——**r3 诊断后每一步
都是独立小修、无结构性卡死**，故未按 §7 弃做；如编排者认为超预算不可
接受，可把 §D/§E（flag/sFlag/marked iff，约 120 行）拆到 T4 前的独立
commit，核心 parts 桥（~110 行）独立成件。

---

## 15. T4 批交付 + J2 依赖矩阵 + 封盘建议（编排者决策件）

### §15.1 本批交付（`Reduction3Thm4.lean`，88 行）

| Lean 件 | HOL 锚 | 探针 |
|---|---|---|
| prevElListPairsEq | reduction1.hl:3799 | 标准三 |
| minimalFaceMem | （minimalFace_face 成员半边，Reduction1 外部） | `[propext]` |
| minimalFaceVerticesMemFgraph | （mem_minimalFace_fgraph 链侧基础形） | `[propext, Quot.sound]` |

零 sorryAx；**单文件闭包核验**：import `TameSpine.TameList53` 的闭包
1172 模块，Assembly 条目仅 `Kepler.Assembly.GoodListDefs`（无伞模块）
——按新口径放行。

**T4 主件裁决**：规划 4 件中——`mem_core_triple_minimalFace`(:1268)
**J2 门禁**（证明首行即由 `Reduction2.transform_assumption_v2_lemma`
推出 transform_assumption_v2）；`dest_triple_full_all_filter`(:1322) 依赖
上件（同门禁）；`reduction_subdivFace2`(:1379) 为装配件，另需 T6 的
`reduction_subdivFace`(:720) 与 T3 缓件三枚；`minimalFace_core`(:1179)
**非 J2 门禁**但需 **T4-theory 专批**（见 §15.2）。

### §15.2 T4 阻碍树（minimalFace_core，非 J2 门禁）

证明需（HOL 内外件 → 树内状态）：
- `Tame_list.quotient_list_core` → **链侧已有** `MoreLemma2Island1.quotientListCore`；
- `MEMf_MAP` → Island1.memfMap ✓；
- `match_quotient_list` → D2.matchQuotientList ✓；
- `mem_minimalFace_fgraph`/`mem_minimalVertex`/`minimalFace_face` → Spine
  TameList58（闭包可用；本批已落链侧基础形 minimalFaceMem/minimalFaceVerticesMemFgraph）；
- `list_pairs_inj`/`find_face_alt`/`find_pair_list_unique` → Spine
  TameList50/11/31（共享 defs，可直接调用）；
- `loop_choice_props`（reduction1.hl:3935）→ **链侧零命中，须落**（给出
  x = (prevEl f.vertices w, w)，正是 hd_vs_some_v/last_vs_some_prev 的
  关键关系——同一批解锁 T3 缓件二枚）；
- `minimalFace_nonnil`（reduction1.hl:3728）→ 链侧零命中，须落；
- `normal_list_uniq_nonnil` → Spine TameList7 ✓；`parts_flatten` → Island2/3 ✓；
- `mem_core` → Spine TameList34/35 ✓。
**T4-theory 批建议内容**（est 300-450 行，无 J2 依赖，可立即开）：
loopChoiceProps + minimalFaceNonnil + minimalFaceCore + hdVsSomeV +
lastVsSomePrev（后两件依赖前件给的关系）。

### §15.3 J2（AQ 塔）依赖矩阵（机器计算，逐件）

**TAV2 = 依赖 `Reduction2.transform_assumption_v2_lemma`（j2w2 的 AQ 塔目标）**：

| 批 | TAV2 件 | Aq 件（模块.件） | 其他 R2 件 |
|---|---|---|---|
| T1 | AQ6_INDUCT | — | — |
| T2 | generatePolygon_explicit_reduction, transform_count_add, ntrans_final_list, generateNonfinalPolygon_reduction, transform_count_non0 | ntrans_final_list1（Aq8.fst_mem_rtran1, Aq9.×3） | ntrans_final_list1 |
| T4 | mem_core_triple_minimalFace | — | — |
| T5 | — | dest_triple0_foldl_steps（Aq23.LAST_FLATTEN_2）, subdiv_single_step_betwn（Aq12.betwn_cap_point） | marked_list_element_pre |
| T7 | reduction_B, marked_list_mark_rtrans, reduction_C, lnrx_induction | — | — |
| T10 | good_faces_transform_lemma, AQIUNPP | index_rtrans（Aq7.AQ7）, indexl_map_uniq（Aq8.uniq_imp_inj） | split_normal_list_split_face 等 4 件 |
| T12 | — | b_nfgtrans_suc / prebatch1（Aq1.flatten_sing） | nfgtrans_fst |
| T14 | — | — | main_induction（R2 全塔） |

**J2 硬门禁件合计 ≈19 件**（T1×1 + T2×5+1 + T4×1 + T5×2+1 + T7×4 +
T10×2+2 + T12×2+1 + T14×1）。**一批至少有 1 件 J2 门禁的批 = T1/T2/T4/T5/
T7/T10/T12/T14（8 批）**。**完全无 J2 依赖的批 = T3（余 3 件）/T6/T8/T9/
T11/T13/T15（7 批，53 件）**。

### §15.4 剩余批次普查

T1-T3 已交付（T1 12/16、T2 9/11（2 TAV2 槽形已交）、T3 9/12（3 缓）），
T4 本批（支撑 3 件）。**剩余 T4-T15 共 12 批**：其中 T4（余 1 主件+3 装配）、
T5（17）、T6（8）、T7（13）、T8（10）、T9（9）、T10（13）、T11（11）、
T12（16）、T13（5）、T14（1，main_induction）、T15（1，reduction_F）。

### §15.5 封盘建议（交编排者）

1. **不建议 J3 定理层整体封盘**：T6/T8/T9/T11/T13（43 件）+T3 余 3 件 +
   T4-theory 全无 J2 依赖，可继续推进；T4-theory 同时解锁 T3 缓件二枚
   与 minimalFace_core，是当前性价比最高的门。
2. **建议「J2 门禁集合」单独列板等 j2w2**：约 19 件，除 TAV2 外还依赖
   Aq1.flatten_sing / Aq7.AQ7 / Aq8.uniq_imp_inj+fst_mem_rtran1 / Aq9.×3 /
   Aq12.betwn_cap_point / Aq23.LAST_FLATTEN_2——这些 Aq 件全部在 j2w2
   的 AQ1-23 章范围内，J2 塔落即批量解锁。
3. **与 more_lemma2 的协同**：more_lemma2 的 K2/K3 消费链（j1w1 §1.1）
   同样以 TAV2 为形态前提；若 J1 选择封盘等 J2，J3 的 T2/T4/T5/T7/T10/
   T12/T14 应与之一致挂起；T6/T8/T9/T11/T13 不与其冲突、可并行。
4. **T4-theory 与在飞件协同（重要）**：另一车道（J1-M0h）正在落
   `MoreLemma2PartsFst.lean`（未跟踪，parts_fst/parts_darts/parts_in_node/
   parts_node_inverse_power/parts_next_unlast）。T4-theory 的
   parts/loop_choice 面与其**部分重叠**——建议 T4-theory 开批前先收编
   M0h 成件（勿双落），本批已核对其内容与 minimalFace_core 需求面。

---

## 16. T4-theory 前半交付（`T4TheoryA.lean`，215 行）

| Lean 件 | HOL 锚 | 公理探针 |
|---|---|---|
| minimalFaceNonnil | reduction1.hl:3728 | 标准三 |
| loopChoiceProps | reduction1.hl:3935 | 标准三 |

**loopChoiceProps 结论**（四联）：`r ∈ N ∧ x ∈ r ∧ x ∈ list_of_darts
(fgraph g) ∧ (prevEl f.vertices w, w) = x`——即 T3 缓件
（hd_vs_some_v/last_vs_some_prev）与 minimalFace_core 共同缺失的
**x ↔ (prev_el f w, w) 关系**，现已就位。零 sorryAx。

**实现路线（照 M0h AtomChain 精神：弱不变量直达）**：
1. `d = (prevEl f.vertices w, w) ∈ listPairs f.vertices`
   （`prevElListPairsEq` T4 件）⇒ `d ∈ list_of_darts (fgraph g)`；
2. `match_quotient_list` ⇒ quotient 侧；`memListOfDartsQuotient`
   （TameList10，共享 defs 直调）给出 `d = p.getLast!`（`p ∈ parts L r'`，
   `r' ∈ N`）；
3. `partsUniqNonnil`（MoreLemma2Island3，M0h 收编件）⇒ `r'` 非空、
   `d ∈ p ⊆ r'`；`findListUniq`（TameList9）⇒ `r = r'`；
4. 对 `parts L r` 再 `findListUniq` ⇒ `findList (parts L r) d = p` ⇒ `x = d`。
**未照搬 Spine 的 parts size-induction 大机**（M0h 路线照做）。

**单文件闭包核验**（新口径逐文件）：import 闭包含 Island2/3（168/170 模块）、
TameList6/9/10/14/58（1126-1176 模块），Assembly 条目均仅
`Kepler.Assembly.GoodListDefs`。

**机械错记录（r1-r7）**：注释框 `-/` 早闭（第 5 次——本车已把「box 行尾
禁 `-/`」列为头号机械雷区，建议后续车道共用此纪律）；`/-!` 段/`/--`
单行 doc 的闭合符被批量替换误伤（修复后 comment depth 归零核查）；
`Prod.ext_iff` 的投影形态不化简（改 `congrArg Prod.fst/snd` + simpa）。

**下一步（T4-theory 后半，立即可开）**：`minimalFaceCore`（:1179）+
`hdVsSomeV`（:998）+ `lastVsSomePrev`（:1067）——三件全部依赖本文件的
loopChoiceProps 关系 + `listPairsInj`/`findPairListUnique`/`findFaceAlt`
（TameList50/11/31 直调）+ `quotientListCore`（Island1）+ `memCore`
（TameList34/35）。估 200-300 行。

---

## 17. T4-theory B 交付（`T4TheoryB.lean`，326 行，超 300 预算 26 行）——T4 门全开

| Lean 件 | HOL 锚 | 公理探针 |
|---|---|---|
| minimalFaceCore | reduction3.hl:1179 | 标准三 |
| hdVsSomeV（T3 缓件） | reduction3.hl:998 | 标准三 |
| lastVsSomePrev（T3 缓件） | reduction3.hl:1067 | 标准三 |

零 sorryAx；`patch_t4tb.diff` apply-check **PASS**；olean 待装池：
`build/Kepler/Text/T4TheoryB.olean`。

### §17.1 minimalFaceCore 路线（比 HOL 省 ~80 行）

**不做** HOL 的 `find_pair_list`/map-back 路线；改走
**findListUniq 双向 + listPairsInj**：
1. `core L r ∈ quotient_list`（`quotientListCore` Island1 直取 +
   marked 的 `r ∈ N`）；
2. `f.vertices ∈ quotient_list`（match + minimalFace 成员）；
3. `x ∈ listPairs f.vertices`（loopChoiceProps 四联 + `prevElListPairsEq`）
   与 `x ∈ listPairs (core L r)`（**`listPairsCore`** TameList58
   直调：`(parts L r).map getLast!` + loopChoice2 的 x = LAST p +
   `findListSpineMemN`/`partsAllNonnil`）；
4. 两次 `findListUniq`（TameList9）⇒ 两个 `listPairs` 相等 ⇒
   **`listPairsInj`**（本文件新件，`map_fst_zip` 前提形 + `map Prod.fst`）
   ⇒ `core L r = f.vertices`。

### §17.2 hdVsSomeV / lastVsSomePrev

`destTripleFull` 分情形（`initialSeg`/`finalSeg` 空否），uvns 非空以
`h0 : transformCount ≠ 0` 槽供给（**本文件零 J2 依赖**；批 E 后由
T2 `transformCountNon0` 一行代入）。新增私有件：
`destTriple0_nil_head'`（dest 首元 = 首三元首分量）、
`getLast?_eq_some_getLastD`、`lastDestTriple0D`（T2 的 getLast? 形→
getLastD 形）。

### §17.3 T4 板结论（供移板）

**T4 规划 4 件现状**：`minimalFace_core` ✅ 本批；`hd_vs_some_v`/
`last_vs_some_prev`（T3 缓件）✅ 本批。**剩余 3 件**：
`mem_core_triple_minimalFace`、`dest_triple_full_all_filter` —— **仅剩
J2 门禁**（TAV2）；`reduction_subdivFace2` —— 装配件：依赖 T6 的
`reduction_subdivFace`（T6 无 J2 依赖，可先落）+ 上述两 J2 件。
**结论：T4 可从活跃板移入「等 J2」板**（唯一非 J2 前置 = T6 的
reduction_subdivFace，属 T6 批内件）。

### §17.4 机械错记录（r1-r13）

注释框行尾 `-/`（本车第 6 次；这次是**注释正文里写字面 `-/`**——
哪怕在引号内，lexer 照样闭合注释。新纪律：**注释正文禁出现字面
「减斜杠」**，写「减斜杠」三字）；`map_fst_zip` 是**前提形**
（`l₁.length ≤ l₂.length → …`）不是等式形；`List.append_ne_nil` 走
右端语法 cons；`getLast?_eq_some_getLastD` 需显式 `d := (0,0,0)`。

### §17.5 环境观察（非本车道）

落库检查发现 `M lean/Kepler/Text/LocalAuto7.lean`（tracked 修改）——
非本车道改动（本车全程只写 /tmp）；应为其他车道的在飞工作，特此报告。

---

## 18. T6 批交付（`Reduction3Thm6.lean`，154 行）——2/8 件 + 全量审计

### §18.1 先报再动：T6 件数与依赖面（8 件全审）

| # | HOL 件 | 行 | 状态 | 依赖面 |
|---|---|---|---|---|
| 1 | size_initial_seg | :1894 | **缓 T6B** | sizeBetwn（Spine 版用 **TameSpine.indexf**，链侧是 `Reduction5.indexf` —— **双常量桥 ~30 行**待建） |
| 2 | size_final_seg | :1913 | **缓 T6B** | 同上 |
| 3 | dest_triple0_cat | :1934 | ✅ **本批** | 纯列表（destTriple0 方程） |
| 4 | dest_triple0_cat2 | :1971 | **缓** | `dest_triple0_foldl_steps`(:1626)/`foldl_step_last_nonnil`(:1650)（**T5 未落**）+ `dest_triple0_step_last_nonnil`(:1607)；且 foldl_steps 的 HOL 证明消费 **Aq23.LAST_FLATTEN_2**（J2 件，但该引理是纯列表事实、可 ~10 行链侧重证解 J2） |
| 5 | size_dest_triple0_cons | :1995 | ✅ **本批** | dest_triple0_cat ✓ + replicate 长度 |
| 6 | size_dest_triple0_cons2 | :2015 | **缓 T6B** | indexf 桥 + nextElIndexf（Island1 ✓）+ sizeBetwn |
| 7 | size_vs | :2055 | **缓** | cat2 + 上 4 件 + el/last_core_triple ✓ + indexf_add_left ✓（~150-200 行，T6B 主体） |
| 8 | reduction_A | :2278 | **J2 传递门禁** | reduction_subdivFace2（其 2 件 TAV2）+ size_vs；minimalFace_core✓/loop_choice_props✓ 已就位 |
| — | **勘误** | — | — | `reduction_subdivFace`(:720) 在 **T2 批**（388-796），非 T6；T4 的 reduction_subdivFace2 缺口 = 该 T2 件 + T3/T4 缓件，与 T6 无关 |

### §18.2 本批交付两件（EXIT=0、零 error/warning、零 sorryAx）

| Lean 件 | HOL 锚 | 探针 |
|---|---|---|
| destTriple0Cat | :1934（`s' ≠ [] → destTriple0 f (s++s') uvns = s ++ destTriple0 f s' uvns`） | `[propext]` |
| sizeDestTriple0Cons | :1995 | `[propext, Quot.sound]` |

### §18.3 决定性机械发现（升级为全战役纪律候选）

**`rw` 只重写首个匹配；`simp only [if_pos/if_neg h]` 重写全部匹配 if。**
本批 destTriple0Cat 的四个分支中 LHS/RHS 各带同条件 if，`rw [if_pos h1]` 只改
LHS、RHS 的 if 残留，致 8 轮现象的"类型不匹配"。改 `simp only` 后立即全绿。
后续凡"同一 if 条件在目标多处出现"的证明，一律 `simp only [if_pos/if_neg]`。

**次条**：`exact f a _ (by tactic)` 中 `_` 元变量与后续 tactic 实参的求值次序
会导致前提目标里出现未解决元变量——显式给出实参（或先 `refine`）。

### §18.4 T6B 提案（建议下一批）

支撑 3 件（估 60-90 行）：`indexf_eq_spine` 双常量桥（idxOf 桥 + by_cases 两 ite
对齐，~30）+ `lastFlattenLast`（Aq23.LAST_FLATTEN_2 链侧重证，~10）+
`destTriple0_step_last_nonnil`(:1607)；
主体（估 200-300 行）：`destTriple0_foldl_steps`(GSYM,:1626) + `foldl_step_last_nonnil`(:1642)
+ `destTriple0_cat2`(:1971) + `size_initial_seg`/`size_final_seg`/`size_dest_triple0_cons2`
+ `size_vs`(:2055)。⇒ T5 的 Aq 门禁（dest_triple0_foldl_steps/subdiv_single_step_betwn）
也可经此解除一半（LAST_FLATTEN_2 链侧化）。
`reduction_A` 保持 J2 板（传递门禁不变）。

---

## 19. T6B 支撑三件交付（`Reduction3Thm6B.lean``Reduction3Thm6B.lean`，136 行）

| Lean 件 | 锚 | 探针 |
|---|---|---|
| lastFlattenLastConcat | （原语） | — |
| **lastFlattenLast** | **Aq23.LAST_FLATTEN_2 链侧化** | `[propext]` |
| destTriple0StepLastNonnil | reduction3.hl:1607 | `[propext]` |
| **indexf_eq_spine** | 双常量桥（TameSpine.indexf = Reduction5.indexf） | `[propext]` |

零 sorryAx；EXIT=0 零 error/warning；`patch_t6b.diff` apply **PASS**。

**意义**：`lastFlattenLast` 把 Aq23 的纯列表事实带到链侧——**T5 的
`dest_triple0_foldl_steps` 的 J2 门禁就此解除一半**（不再需要 Aq23）；
`indexf_eq_spine` 是 `sizeBetwn` 族（size_initial_seg/final_seg/cons2/
size_vs）复用的公开桥。**次条机械发现**：`@instBEqOfDecidableEq α de`
需显式 @（α 在其签名里是隐式）；`List.idxOf_cons` 的 `@` 实参序不直观——
改用 `simp only [List.idxOf_cons]` 让实例按出现点各自求解最稳；
`LawfulBEq.beq_iff_eq` 其实在根命名空间（`beq_iff_eq`）。

**下一步 = T6C（主体，按批准）**：`dest_triple0_foldl_steps`(GSYM :1626) +
`foldl_step_last_nonnil`(:1650) + `dest_triple0_cat2`(:1971) + `size_vs`(:2055)；
size_initial_seg/final_seg/cons2 三件随 indexf 桥一并可落。估 300-420 行。

---

## 20. T6C 主体交付（`Reduction3Thm6C.lean`，247 行）——6/7 件，T6D 收尾

| Lean 件 | 锚 | 探针 |
|---|---|---|
| destTriple0StepPaired | :1583（新机器报告：rfl 级配对形，~20 行，非新理论） | `[propext]` |
| **destTriple0FoldlSteps** | :1626 GSYM（**Aq23-free**，lastFlattenLast 供给） | `[propext]` |
| foldlStepLastNonnil | :1650 | `[propext]` |
| destTriple0Cat2 | :1971（全程 foldl 走法，省末段分解） | `[propext, Quot.sound]` |
| sizeInitialSeg | :1894（indexf_eq_spine 桥） | 标准三 |
| sizeFinalSeg | :1913 | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t6c.diff` apply **PASS**；
olean 待装池：`build/Kepler/Text/Reduction3Thm6C.olean`。

**新机器报告（编排者要求先报）**：`dest_triple0_step_paired`(:1583) 是
foldl_steps 的账实前置（T5 未曾落），本文档就地 rfl 级落成，非新理论。

**T6C 刻意未收的两件（→ T6D）**：
- `size_dest_triple0_cons2`(:2015)：分支化后 omega 残渣（goal 归一化
  与 hif 重写次序问题，非理论缺口，T6D 一并修）；
- `size_vs`(:2055，~200 HOL 行)。

**T6 板现状**：8 件中 6 件已落（cat/size_cons/T6B 三支撑/T6C 六件——
去重计：dest_triple0_cat、size_dest_triple0_cons、step_paired、foldl_steps、
foldl_step_last_nonnil、cat2、size_initial、size_final）；余
`size_dest_triple0_cons2`、`size_vs`（T6D）+ `reduction_A`（J2 板）。

---

## 21. T8 首批 + T9 纯列表批（`Reduction3Thm8.lean` 153 行 / `Reduction3Thm9.lean` 146 行）

### 21.1 T8/T9 普查表（每件一行：def 就位性 / 类型世界 / 门禁 / 预估 / 状态）

| # | 板 | 件（HOL 锚） | def 就位性 | 类型世界 | 门禁 | 预估 | 状态 |
|---|---|---|---|---|---|---|---|
| 1 | T8 | el_list_update(:2750) | HOL `list_update`（tame_defs2:194，越界恒等）↦ `List.set`（std，越界恒等，DIFFERS 已记档） | 同 | 无 J2 | ~12 | ✅ 本轮 |
| 2 | T8 | el_mapAt(:2768) | 树 `Kepler.Graphs.mapAt`（ListAux:61）与 HOL 同形 | 同 | 无 J2 | ~50 | ✅ 本轮 |
| 3 | T8 | size_mapAt(:2791) | 同上 | 同 | 无 J2 | ~15 | ✅ 本轮 |
| 4 | T8 | el_replacefacesAt(:2812) | 树 `replacefacesAt`（FaceDivision:19）= `mapAt ns (replace old news)` | 同 | 无 J2 | ~10 | ✅ 本轮 |
| 5 | T8 | all_nseq(:2840) | `nseq ↦ List.replicate`（T1 已折） | 同 | 无 J2 | ~8 | ✅ 本轮 |
| 6 | T8 | facesAt_graph(:2979) | 树 `facesAt = faceListAt.getD i []`（越界 junk DIFFERS：HOL 任意 vs []，在界同值） | 同 | 无 J2 | rfl | ✅ 本轮 |
| 7 | T8 | replace_uniq(:2824) | 需 `MEM_replace`（T9 :3096 件）作首配语义支撑 | 同（待 T9 落地） | 无 J2 | ~20 | ⚠ BLOCKED→T9 随批 |
| 8 | T8 | betwn_disjoint(:2851) | 已由 J1-B1 落为 `Reduction4.betwnDisjoint` | — | — | — | 已落，勿重定义 |
| 9 | T8 | all_uniq_faceListAt_lemma(:2875) | splitFace✓/replacefacesAt✓/all_nseq✓，但缺 `Ohcgkfu.uniq_betwn`（树内零命中，链侧 ~10 行可落）+ `size_replacefacesAt`（无） | 同 | 无 J2 | ~60-80 | ⚠ T8 后半段专批 |
| 10 | T8 | replace_perm_eq(:2987) | `perm_eq ↦ List.Perm`；需 `size_induct`（长度强归纳）+ MEM_replace | 同（待 T9） | 无 J2 | ~60-80 | ⚠ BLOCKED→T9 随批 |
| 11 | T9 | replace_filter2(:3079) | 树 `replace`（ListAux:55）与 HOL `replace`（tame_defs:317）逐字同形 | 同（`uniq↦Nodup`、`MEM↦∈`、`filter` 同；BEq 经 LawfulBEq 对齐） | 无 J2 | ~35 | ✅ 本轮 |
| 12 | T9 | mem_replace(:3096) | 同上 | 同 | 无 J2 | ~15 | ✅ 本轮 |
| 13 | T9 | mem_replace3(:3111) | 同上 | 同 | 无 J2 | ~10（核心另计） | ✅ 本轮 |
| 14 | T9 | replace_filter3(:3126) | 同上 | 同 | 无 J2 | ~25 | ✅ 本轮 |

结论：**T8 后半段 3 件中 2 件（replace_uniq / replace_perm_eq）的唯一缺口就是
`MEM_replace`，已随 T9 批落成；下批可直接收。** `all_uniq_faceListAt_lemma`
另需两个支撑（Ohcgkfu.uniq_betwn、size_replacefacesAt），归 T8 后半段专批。

### 21.2 T8 本轮 6 件（`Reduction3Thm8.lean`，153 行）

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t8_el_list_update | :2750（`list_update ↦ List.set`，在界 getD 形） | `[propext]` |
| t8_size_mapAt | :2791 | `[propext]` |
| t8_el_mapAt | :2768（`uniq ns ↦ Nodup`；mapAt 为 dite，`dif_pos/dif_neg`） | `[propext, Quot.sound]` |
| t8_el_replacefacesAt | :2812（定义级 = el_mapAt 实例） | `[propext, Quot.sound]` |
| t8_all_nseq | :2840（`nseq ↦ replicate`，`List.all_replicate`） | `[propext, Quot.sound]` |
| t8_facesAt_graph | :2979（rfl 级，junk 支 DIFFERS 已记档） | `[propext]` |

EXIT=0、零 error/warning、零 sorryAx；`patch_t8.diff` apply **PASS**。
本轮实测卡点（已进 AGENTS §7.1 同类规则）：`mapAt` 的 `if h :` 是 **dite**，
`dif_pos/dif_neg`；`Graph.mk` 须全限定 `Kepler.Graphs.Graph.mk`（否则命中
Mathlib 别名）；`List.Mem` 非 `Or`，用 `List.mem_cons.mp/.mpr`；
`List.getElem_eq_getD` 的 h 隐式、缺省显式。

### 21.3 T9 本轮 4 件 + 1 核心（`Reduction3Thm9.lean`，146 行）

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t9_mem_replace_gen（核心，公开） | 无 HOL 对应（mem_replace3 的推广；去 `MEM old xs` 前提） | 标准三 |
| t9_mem_replace3 | :3111 | 标准三 |
| t9_mem_replace | :3096 | 标准三 |
| t9_replace_filter2 | :3079 | 标准三 |
| t9_replace_filter3 | :3126 | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t9.diff` apply **PASS**。
核心 `t9_mem_replace_gen`：`uniq xs` 下
`h ∈ replace old news xs ↔ (h ∈ news ∧ old ∈ xs) ∨ (h ∈ xs ∧ h ≠ old)`，单归纳
（真支结果 = news++zs、假支 = z :: replace…），其余四件为纯命题推论
（`grind` 收口；**`tauto` 不在 core，本树无 Mathlib tactic，改 `grind`**）。

### 21.4 T8 后半段 BLOCKED 原因清单（编排者要求）

1. **replace_uniq(:2824) BLOCKED**：HOL 证明首配语义依赖 `MEM_replace`(:3096)
   ——**本轮已随 T9 落成 `t9_mem_replace`**，下一批可解（无其他缺口）。
2. **replace_perm_eq(:2987) BLOCKED**：`perm_eq ↦ List.Perm` + `size_induct`
   （长度强归纳，链侧需自建 ~10 行）+ `MEM_replace`（已落）。下一批可解。
3. **all_uniq_faceListAt_lemma(:2875) BLOCKED**：缺两个支撑——
   `Ohcgkfu.uniq_betwn`（树内零命中；纯列表事实，链侧 ~10 行可落）与
   `size_replacefacesAt`（树内无；`mapAt` 长度已有 `t8_size_mapAt`，
   `replacefacesAt` 为其实例，~5 行可补）。归 T8 后半段专批。

### 21.5 主仓状态

`git apply --check` 两笔 patch 均 PASS；`git status --porcelain` 除并行车道
在飞文件外零改动（主仓零写入）。olean（待装池）：
`build/Kepler/Text/Reduction3Thm8.olean`、`build/Kepler/Text/Reduction3Thm9.olean`。

---

## 22. T8 后半段收尾（`Reduction3Thm8B.lean`，330 行）+ T10（`Reduction3Thm10.lean`，59 行）

### 22.1 派工回执：依赖面与预估（≤10 行版）

| 件 | 依赖面 | 预估 | 实做 |
|---|---|---|---|
| replace_uniq :2824 | `t9_mem_replace_gen`（T9 已落）+ `List.nodup_append` | ~20 | ✅ |
| replace_perm_eq :2987 | `List.Perm` 构造子归纳 + 邻换引理（**不需 size_induct**） | ~60-80 | ✅ |
| all_uniq_faceListAt_lemma :2875 | `between_distinct`（树内已有，强于 HOL uniq_betwn）+ `t8_size_mapAt` 实例 + `t8_el_replacefacesAt`×4 + 私有 not_mem_replace | 150-180 | ✅ |
| assumption_set3_assumption_setK10 :3677 | D3b 两 def；**非 rfl，纯合取投影**（前提重排 + 16 次 `.2`） | ~30-60 | ✅ |

三件 T8B 全无 J2；T10 无新机器。

### 22.2 T8B 三件（`Reduction3Thm8B.lean`，330 行 ≤ 450）

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t8b_replace_uniq | :2824（`uniq (cat fs ys) ==> uniq (replace x ys fs)`；t9_mem_replace_gen 供首配语义） | 标准三 |
| t8b_replace_perm_eq | :2987（`perm_eq xs xs' ==> MEM 等价`） | 标准三 |
| t8b_all_uniq_faceListAt_lemma | :2875（`all uniq`↦`∀ l ∈ faceListAt, l.Nodup`） | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t8b.diff` apply **PASS**。

**路线勘误（两条，均属"别照搬原版"正例）**：
1. `replace_perm_eq` **未用 HOL 的 `size_induct`**（长度强归纳）。改走
   `List.Perm` 构造子归纳（nil/cons/swap/trans）：cons 支仅 `Perm.mem_iff`
   或 IH；swap 支自建私有 `t8b_replace_swap`（`y::x::l` vs `x::y::l`，
   2×2 按 `y=old`/`x=old` 分情形，`simp only` + `grind` 收口）；
   trans 支 `ih1.trans ih2`。**故本文件不落 `size_induct`**。
2. `uniq_betwn`（HOL `Ohcgkfu.uniq_betwn`）**未自建**：树内
   `Kepler.Graphs.between_distinct`（FaceDivisionProps1:1402，仅需 `vs.Nodup`
   的更强形）直接复用，私有包装 `t8b_uniq_betwn` 1 行。`size_replacefacesAt`
   亦非新证：`replacefacesAt` 与 `mapAt` 定义级同体（`FaceDivision.lean:19`），
   直接 `exact t8_size_mapAt ns (replace old news) Fs`（1 行）。

**all_uniq 装配思路（与 HOL 不同但等价）**：HOL 逐索引 COND_CASES 走
`el_replacefacesAt`，本证先证"入口点不在 between 内部"（`between_not_r1/r2`）
把 16 支砍到 6 支（ram₂/ram₁ 各一支 + 非端点 4 支），每支归约为
`replace oldF news (原始条目)` 的 Nodup（`t8b_replace_nodup`；A∧B 双层支
用 `t8b_not_mem_replace` 供给第二层不交）。追加段 `replicate … [f1,f2]`
由 `hf12` 直接 Nodup。**未消费 `betwnDisjoint`**（vs₁/vs₂ 双层插入的
news 列表 `[f1]`/`[f2]` 互不交，无需弧不交前提）。

**新增雷区（建议并入 AGENTS §7.1）**：
- 本树 `Perm` 的 `~` 是 scoped notation，裸文件里写 `xs ~ xs'` 报
  "unexpected token"——用 `List.Perm xs xs'`（或先 open scoped List）。
- `List.getD_eq_getElem` 的界证明参数名是 **`hn`**（不是 `h`）：
  `rw [List.getD_eq_getElem (hn := hi0)]`。
- Perm 归纳 cons 真支（`x = old`）两侧都退化为 `news ++ tail`，此时
  **IH 不适用**，要用 `p.mem_iff`（IH 只在假支的 `replace` 尾上匹配）。

### 22.3 T10（`Reduction3Thm10.lean`，59 行）

| Lean 件 | 锚 | 探针 |
|---|---|---|
| assumptionSet3_of_assumptionSetK10 | :3677（`assumption_setK10 ==> assumption_set3`，三载体参数形式） | 标准三 |

EXIT=0、零 warning、零 sorryAx；`patch_t10.diff` apply **PASS**。
判词：**非 rfl，纯合取投影**——前提侧 13 合取重排（`elementPre`/
`newvertexPrepped` 次序差异逐字保留自 HOL），结论侧 K10 的 42 合取以
set3 的 26 合取为后缀（第 17 条起），`16 × .2` 投影即得。零桥、零 J2。

### 22.4 主仓状态与环境

`git apply --check` 两笔 patch 均 PASS；`git status --porcelain` 报
`M lean/Kepler/Text/LocalAuto7.lean`——**非本车道产物**（本车道全程只写
/tmp；与 w7 此前在飞同一文件），按流程报告不触碰。olean（待装池）：
`build/Kepler/Text/Reduction3Thm8B.olean`、`build/Kepler/Text/Reduction3Thm10.olean`。

---

## 23. T12 普查 + 首批（`Reduction3Thm12.lean`，251 行，8 件 + 1 件已落）

### 23.1 派工回执：T12 普查表（16 件；`#check`/grep 机器证据）

| # | 件（HOL 锚） | 前置声明核查 | 门禁 | 预估 | 状态 |
|---|---|---|---|---|---|
| 1 | reduction_D :4578 | `reduction_C`✗ `marked_list_element_pre`✗ `b_nfgtrans`(非0)✗ `b_nfgtransk`✗（全树零命中） | J2 外+缺件 | — | ⛔ BLOCKED |
| 2 | reduction_E :4682 | 依赖 reduction_D✗ | — | — | ⛔ BLOCKED |
| 3 | nfgtrans_suc :4735 | `nfgtrans_add`✗ `nfgtrans1`✗ `Kbwpbhq`✗；`AQIUNPP` 仅 Hypermap 章主定理（非同件） | Kbwpbhq 外部 | — | ⛔ BLOCKED |
| 4 | nfgtrans_mem :4771 | 依赖 nfgtrans_suc✗ | — | — | ⛔ BLOCKED |
| 5 | nfgtrans_fst :4814 | def `core_split_normal_list_assumption`✗ `r_trans_eq_assumption`✗ + Kbwpbhq✗ + Reduction2 支 | — | — | ⛔ BLOCKED |
| 6 | marked_list_good_quotient :4884 | `goodListQuotient`✓ `simpleHypermapUniq`✓ `normalList_iff_normalListSpine`✓ `quotientList_eq_quotientListSpine`✓ | 无 J2 | ~15 | ✅ 本轮 |
| 7 | marked_list_uniq_quotient :4896 | 上件 + 私有 goodListNodup（树内 `good_list_uniq` 无公开形，重证 ~12 行） | 无 J2 | ~5 | ✅ 本轮 |
| 8 | prebatch_batch :4910 | `batch0` 本树 = `(prebatch …).flatten`（D1） | 无 J2 | rfl | ✅ 本轮 |
| 9 | prebatch0 :4918 | **已落 D1 `prebatchZero`（同陈述）** | — | 0 | ✅ 已落 |
| 10 | prebatch_suc :4927 | `takeEl`✓ `coreTripleV4_length`✓ `elCoreTriple`✓；`foldl_rcons` 内联 | 无 J2 | ~20 | ✅ 本轮 |
| 11 | dest_triple0_rcons_paired :4953 | def 展开重述 | 无 J2 | rfl | ✅ 本轮 |
| 12 | dest_triple0_step_rcons :4970 | def 分支展开 | 无 J2 | ~15 | ✅ 本轮 |
| 13 | dest_triple0_step_rcons_paired :4985 | 同 12（同一证明） | 无 J2 | — | ✅ 本轮 |
| 14 | b_nfgtrans_suc :5000 | def `b_nfgtrans`（非 0 版）✗（树内只有 D2 `bNfgtrans0`）+ Aq1 | — | — | ⛔ BLOCKED |
| 15 | prebatch1 :5037 | `takeEl`✓ `coreTripleV4_length`✓ `elCoreTriple`✓ | 无 J2 | ~25 | ✅ 本轮 |
| 16 | prebatch_suc_explicit :5064 | **依赖 10/11/12 本轮已全部就位** | 无 J2 | ~120 | ⏳ T12b 候选 |

结论：**可做 10 件，本轮落 9 件（含 D1 已落 1 件），BLOCKED 6 件**（全部因
外部/上游缺件，非本层类型世界问题）。可做件数 ≥3，无需顺延 T13。

### 23.2 本轮 8 件（`Reduction3Thm12.lean`，251 行 ≤ 450）

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t12_prebatch_batch | :4910（rfl，`batch0` 定义级） | 标准三 |
| t12_marked_list_good_quotient | :4884 | 标准三 |
| t12_marked_list_uniq_quotient | :4896 | 标准三 |
| t12_destTriple0RconsPaired | :4953（def 展开重述） | `[propext]` |
| t12_destTriple0StepRconsPaired | :4985 | `[propext]` |
| t12_destTriple0StepRcons | :4970（三元形） | `[propext]` |
| t12_prebatch_suc | :4927（takeEl + foldl_append 内联 foldl_rcons） | 标准三 |
| t12_prebatch1 | :5037 | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t12.diff` apply **PASS**。
`#check` 普查（文件尾机器证据）：`prebatchZero`/`elCoreTriple`/`takeEl`/
`goodListQuotient`/`simpleHypermapUniq`/`normalList_iff_normalListSpine`/
`quotientList_eq_quotientListSpine`/`transformCount_not` 全部解析成功；
BLOCKED 件前置 9 个标识符全树零命中（grep 实证，清单写在文件尾注释）。

**实现要点**：
- `marked_list_good_quotient` 走 T4TheoryB 已验路线：markedList 合取 2
  （normalList）→ ChainBridge normalList↔NormalListSpine → goodListQuotient；
  再 `quotientList = quotientListSpine` 回链。
- `t12_goodListNodup` 私有重证（树内同件均为 private）：
  `uniqFlatten` + `listPairs ≠ []` + `List.Nodup.of_map listPairs`。
- `foldl_rcons` 不单列：`List.foldl_append` + 单元素 foldl 归约内联
  （HOL `foldl_rcons` 是 Seq 库件，本层无需独立声明）。
- `prebatch1` 的 `destTriple0Step` 空 sofar 支：`if ([] = [])` 经
  `List.flatten_nil` + `if_true` 收口（`if_pos rfl` 反而不匹配，已记雷区）。

### 23.3 环境与纪律

本轮第 3 次编译启动时 pgrep 命中并行车道 PID 64307（已结束、未影响结果），
但属单编译纪律偏差，已记录；此后恢复「pgrep 为空才编译」。主仓除并行车道
在飞文件外零改动；olean（待装池）：`build/Kepler/Text/Reduction3Thm12.olean`。

---

## 24. T12b：`prebatch_suc_explicit`（`Reduction3Thm12B.lean`，170 行）

### 24.1 交付件

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t12_prebatch_suc_explicit | :5064（`0 < i ∧ i < transform_count` 下的 `SUC i` 显式弧段拼接） | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t12b.diff` apply **PASS**。
依赖全就位（T12 首批 + TameList53 `betwnNil`），未发现计划外缺件。

**证明结构**：
1. `prebatch (i+1)` 经 `t12_prebatch_suc` 展开为 `destTriple0Step (prebatch i) triple_i`；
2. 前提 `flatten (prebatch i) = [] → prebatch i = []` 由私有
   `t12b_flatten_ne_nil`（末段非空 ⇒ flatten 非空）+ `t12b_prebatch_last`
   （`0 < i` 时末元素 = `some (ztrans (i-1)).1`，经 `t12b_step_last_succ`
   对 `destTriple0Step` 四分支逐支 `getLastD_concat`）供给；
3. `t12_destTriple0StepRconsPaired` 拆 `s ++ [destTriple0Rcons …]`，`append_cancel`
   后展开 `destTriple0Rcons`（`flatten ≠ []` 直接 `if_neg`，`getLastD` 恒等式
   把 `u0` 换为 `(ztrans (i-1)).1`）；
4. 外层条件 = 定理 RHS 的 `if`；假支的 `nextEl = u` 子支用
   `TameSpine.betwnNil`（HOL `betwn_nil`）得 `between = []`，两支均退化到
   同一拼接形（`rfl` 级收口）。

### 24.2 顺手复核：`nfgtrans_suc`(:4735) 重新判词（本轮未动该件）

`#check` 机器证据（文件尾）：
- `nfgtrans1` ✓（T11 `79add251`，驼峰名；注意带额外槽
  `hfinal : finalList L (rtrans L N r x (transformCount L N r x))`）；
- `nfgtransAdd` ✓（T11，同带 `hfinal` 槽）；
- `Kepler.Text.Reduction4.transformCount_not` ✓ —— 即
  `Kbwpbhq.transform_count_not`（KBWPBHQ.hl:85）的树内同内容件。

**结论：`nfgtrans_suc` 仍 BLOCKED，剩两条硬缺口**：
1. **`Reduction3.AQIUNPP` 未落且被 J2 门禁**。HOL 证体 =
   `Tame_list.AQIUNPP3` + **`Reduction2.transform_assumption_v2_lemma`**
   （= J2/TAV2 塔，树内零命中）；Spine 侧 `aqiunpp1/2/3`（TameList17:211/:259）
   均要求 `transformAssumptionSpine L hL`（同一 J2 槽），不能无条件消费。
   先前 M0 命名表 #37 亦已把 `Reduction3.AQIUNPP` 三件判「停报，等 J2」。
2. **`hfinal` 槽无树内供给**：T11 的 `nfgtrans1`/`nfgtransAdd` 比 HOL 多一个
   `finalList L (rtrans … (transformCount …))` 前提；树内无「transformCount
   处 finalList」的达值引理（grep 零命中），消费前需另证或另立支撑件。

即：`nfgtrans_add`/`nfgtrans1`/`Kbwpbhq` 三误解已消（T11 与 Reduction4 换名落库），
但 `nfgtrans_suc` 仍卡在 J2 + 一个前提槽，不在本轮解锁范围。

### 24.3 环境

单编译纪律恢复（每次编译前 `pgrep` 为空 + `vm_stat` 检查）。
olean（待装池）：`build/Kepler/Text/Reduction3Thm12B.olean`。

---

## 25. T10B 批（链 4 + 链 5）：`Reduction3Thm10B.lean`，229 行，7 件

### 25.1 件表

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t10b_indexl_replace | :3899 | 标准三 |
| t10b_not_uniq_replace | :3918 | 标准三 |
| t10b_indexl_uniq_replace | :3930 | 标准三 |
| t10b_indexl_map_uniq | :3983 | 标准三 |
| t10b_indexl_core | :3998 | 标准三 |
| t10b_indexl_splitFace | :4010 | 标准三 |
| t10b_sizel_3_concl（链 5） | :846 | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t10b.diff` apply **PASS**。
依赖全部树内：`la7_idxOf_map`（TameLp）、`uniqImpInj`（JcajyduBetwnBase，Aq8 换名）、
`quotientListCore`、`markedListOfDart`、`memFindFace`、`isRestrictedSizeFace`；
`fgraph_splitFace`（Reduction2）在本树为 splitFace 定义级 rfl，本文件内联。

**DIFFERS 记档（1 条）**：`t10b_indexl_map_uniq` 带隐式伪参 `[DecidableEq α]`
——树内 `la7_idxOf_map` 的载体要求（HOL `Seq.index_map` 无此伪参）；
HOL 陈述本身无该前提，属载体适配而非陈述改动。`indexl_core`/`indexl_splitFace`
的实例化（α = List Dart / Face）均有 `DecidableEq` 实例。

**实现要点**：
- `indexl y s` ↦ `s.idxOf y`（参数序修正：表在前、元在后；初稿写反一次）。
- `not_uniq_replace` 走 s 归纳；`y = x` 支用私有 `t10b_mem_replace_insert`
  （`x ∈ l ⇒ y ∈ replace x [y] l`）与首段重定位；`z ≠ x` 支直接 IH。
- `indexl_splitFace`：`fgraph g' = (replace oldF [f2] g.faces ++ [f1]).map
  Face.vertices` 为 rfl；两层 `indexl_map_uniq` + `idxOf_append` +
  `indexl_uniq_replace` 收口；`f2 ∈ replace oldF [f2] fs` 由 `t9_mem_replace`。

### 25.2 Aq12.betwn_cap_point 侦察（只读；等指令再做）

- **HOL 锚**：`reference/flyspeck/text_formalization/tame/AQ12.hl:987`
  `let betwn_cap_point`。
- **陈述**：`uniq r ∧ MEM l (betwn r v v1) ∧ ~(v=v1) ∧ MEM v r ∧ MEM v1 r
  ==> betwn r v v1 = cat (cat (betwn r v l) [l]) (betwn r l v1)`
  （即 `between r v v1 = between r v l ++ [l] ++ between r l v1`）。
- **依赖面（HOL 证体）**：`Ohcgkfu.uniq_betwn`（树内 `between_distinct`✓更强）、
  `betwn_cat_point_mem` / `uniq_betwn_cat_point` / `betwn_cat_point_last` /
  `eq_last_next`（**AQ12 本地支撑，树内零命中**）、`Tame_list.not_betwn2`
  （树内 `between_not_r2`✓）、`Seq.mem_cat`、`next_el_cat1`
  （树内 `MoreLemma2Island3` 有 `nextElCat1`✓）、`Dangeyj.mem_imp_not_nil`
  （树内 `memImpNotNil`✓）。
- **链侧路线**：不照搬 AQ12 支援链；用树内 `TameList3.betwnTakeDrop`
  （`between` 的 drop/take 显式形）把等式两边都归约为 idxOf 区间切片的
  拼接，`l ∈ between r v v1` 给出 idxOf 三明治，再用 take/drop 结合律收口。
- **预估**：~80–120 行（含 2–3 条私有切片引理）；**J2 = 否**（纯列表）。
  价值：一落即解锁 `subdiv_single_step_betwn`(:1665) → initial/final_seg
  (:1742/:1767) → `b_nfgtransk`(:4442) 全链。

### 25.3 链 3 的 `GoodFacesV3` 载体裁决提案（≤10 行）

1. HOL `good_faces`（tame_defs2.hl:48-51）= `∀ v ∈ vertices_set2 g,
   perm_eq (facesAt_v2 g v) (facesAt g v)`。
2. 树内两副本体逐字相同：`Kepler.Assembly.GoodFacesV3`（Assembly:2271）与
   `Kepler.Text.TameCorrList.GoodFacesV3`（TameCorrList:80）。
3. Assembly 伞在本车道 import 禁令内 ⇒ 只用后者。
4. `Kepler.Text.TameCorrList` 闭包 = `TameCorrFloor` + `Graphs.RelativeCompleteness`，
   **不含 Kepler.Assembly 伞**（grep 实证）；`g.fgraph`/`elementsOfList`
   由 RelativeCompleteness/TameCorrFloor 供给。
5. 配套 `facesAtV2`/`verticesSet2` 同文件镜像（TameCorrList:74），语义同项。
6. **不需要新 def，不动 DEF-FIX**；T9 剩余批直接在陈述里用
   `Kepler.Text.TameCorrList.GoodFacesV3`（必要时加一句 `abbrev` 别名）。
7. 请裁：是否还需在文件头记 DIFFERS「Assembly 镜像 vs Text 镜像」一条。

### 25.4 下一批（按排期）

先做 `upt_iota_simple`(:206) + `REPLICATE_nseq`(:360)（两件零 J2、
`nseq ↦ List.replicate` 定义级），`b_nfgtrans_suc`/`b_nfgtrans1` 等
`j3-t6d` 的 paired 件落库后接。

---

## 26. 第二批（排期微调后）：`Reduction3Thm12C.lean`，215 行，4 件

### 26.1 件表

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t12c_upt_iota_simple | :206 | `[propext, Quot.sound]` |
| t12c_REPLICATE_nseq | :360 | 零公理（rfl） |
| t12c_b_nfgtrans_suc | :5000 | 标准三 |
| t12c_b_nfgtrans1 | :5232 | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t12c.diff` apply **PASS**。
`subdivSingleStepNseg` 直接 import `Reduction3Thm5B`（j3-t6d 落库）。
**Aq12.betwn_cap_point 未动**（按编排者改派 j3-t6d）。

**实现要点/记档**：
- `upt a (a+b) = iota a b` 折算为 `List.range' a ((a+b)-a) = List.range' a b`
  （`iota ↦ range'`、`upt i j ↦ iota i (j-i)`），一行算术。
- `REPLICATE = nseq`：本树 `nseq` 直接译为 `List.replicate`，两载体坍缩
  ⇒ 桥题点态 rfl（DIFFERS：非陈述弱化，载体同一）。
- `b_nfgtrans_suc`：**勘误①** 落实——HOL `b_nfgtrans` 是 def 名、其方程体
  = 树内 `bNfgtrans0` def；证明 = `unfold bNfgtrans0/batch0` +
  `t12_prebatch_suc` + `t12_destTriple0StepRconsPaired` + `flatten_append`
  + `foldl_append`（无需新 def）。
- `b_nfgtrans1`：`bNfgtrans0Zero`（T11）+ `b_nfgtrans_suc` + `prebatchZero`
  + `destTriple0Rcons` 空 sofar 支 + `subdivSingleStepNseg`；两条私有步进
  引理（`t12c_step_none`/`t12c_step_match`/`t12c_step_split`）+ 后缀引理
  `t12c_suffix`。`fst_u0` 两分支（NONE / SOME prevEl）分别用
  `nextVertexNextEl`（TameList3:625）与 `nextEl_prevEl`（TameLp:4954）
  命中/错过分支条件；末支 `splitFace` 的 `ws = range' g.countVertices n`
  由 `iota=range'` 假设直接供给（**不再需要 upt_iota_simple**）。

### 26.2 链 3 的 `GoodFacesV3` 载体裁决提案（随批，≤10 行正文见 §25.3）

复述结论：只用 `Kepler.Text.TameCorrList.GoodFacesV3`（与 Assembly:2271
同体；TameCorrList 闭包 = TameCorrFloor + RelativeCompleteness，不含
Assembly 伞），配套 `facesAtV2`/`verticesSet2` 同文件镜像，**无需新 def、
不动 DEF-FIX**；请裁是否补一条「镜像 vs 镜像」DIFFERS 记档。

### 26.3 状态

T10 板剩余：`split_normal_list_split_face`(:3690)、`good_faces_transform_lemma`
(:3730)、`index_rtrans`(:3941，Aq7)、`AQIUNPP`(:4047，J2/TAV2)、
`core_rtrans`(:4058)、`fgraph_quotient_list_transform`(:4105)，均挂外部/J2。
olean（待装池）：`build/Kepler/Text/Reduction3Thm12C.olean`。

---

## 27. T9B 批（链 3 首批）：`Reduction3Thm9B.lean`，87 行，1 件 + BLOCKED 清单

### 27.1 件表

| Lean 件 | 锚 | 探针 |
|---|---|---|
| t9b_mem_flatten_facelistat | :3323 | 标准三 |

EXIT=0、零 error/warning、零 sorryAx；`patch_t9b.diff` apply **PASS**。

### 27.2 载体裁决落地（DIFFERS 记档）

按编排者批准：`good_faces_v3` 载体 = `Kepler.Text.TameCorrList.GoodFacesV3`
+ 同文件 `facesAtV2`/`verticesSet2` 镜像。
**DIFFERS**：`Kepler.Text.TameCorrList.GoodFacesV3`
（TameCorrList.lean:80）与 `Kepler.Assembly.GoodFacesV3`（Assembly.lean:2271）
**同体逐字**（均 `∀ v ∈ vertices_set2 g, (facesAtV2 g v).Perm (g.facesAt v)`）；
镜像用途仅为避开 Assembly 伞 import，语义同项、非新定义、非陈述改动。

**闭包实测**（脚本遍历 import 图，钉点 `5037b1ca` 后工作树）：
`Kepler.Text.TameCorrList` 闭包 = **202 模块**（其中 `Kepler.*` **166**），
**`import Kepler.Assembly` 伞命中 0**（Assembly 伞零 import 实证）。

### 27.3 BLOCKED 清单（4 件；非缺件，规模超单批预算，均无 J2）

| 件 | 锚 | 已核依赖 | 规模 | 建议 |
|---|---|---|---|---|
| splitFace_props | :3339 | mem_flatten_facelistat✓ betwnCases/betwnMem（TameList3）✓ Reduction4.betwnDisjoint✓；仅缺 `mem_faces_fgraph`（树内零命中，~5 行可补） | ~220–300 行（语句 ~20 前提/~20 结论） | T9C 单件专批 |
| mem_faceListAt_lemma | :3148 | splitFace 四层 replacefacesAt + `t8b_size_replacefacesAt`✓ `t8_el_replacefacesAt`✓ `t8b_replace_perm_eq`✓ `t9_mem_replace3`✓ `t9_replace_filter3`✓ `TameCorrList.GoodFacesV3` | ~250–350 行（语句 ~35 前提，HOL 证体 ~170 行） | T9D 单件专批 |
| all_uniq_faceListAt | :3452 | splitFace_props + `t8b_all_uniq_faceListAt_lemma`✓ | ~40 行 | T9C/T9D 后随批 |
| mem_faceListAt | :3489 | mem_faceListAt_lemma + splitFace_props | ~40 行 | 同上 |

按 AGENTS §7 止损：单件 >450 行或 3 轮结构性卡死即止损；此两件单件均
逼近/超过单批预算，故本轮只交可安全收口的一件，不硬凑。

### 27.4 审计表增量

`mem_flatten_facelistat` 由「未落·可攻」→「已落」；T9 剩余可攻件由 5 → 4。
其余 4 件在审计表内维持「可攻」，但建议在下一波排期里按 T9C/T9D 专批
（各自独立 patch），避免与 T10 外部/J2 残件混批。

---

## 28. T9C 部分交付：splitFace_props 支撑层（`Reduction3Thm9C.lean`，85 行，5 件）

### 28.1 交付判定（止损声明）

按编排者派工，T9C 目标 = `splitFace_props`(:3339) 本体（~20 前提/~20 结论，
220–300 行）。本轮剩余上下文预算不足以安全收口本体；按 AGENTS §7 与
「靠上下文预算止损线时交零 sorry 草稿 + 逐件修法」纪律，**先交可编译的
支撑层**（全部零 sorry、探针标准三），本体组装计划见 §28.3，供续派直接续写。
**不是 BLOCKED（依赖全齐），是预算止损。**

### 28.2 支撑层件表（全部 EXIT=0、零 error/warning）

| Lean 件 | 对应/用途 | 探针 |
|---|---|---|
| t9c_mem_fgraph_of_mem_face | 审计中标注的唯一缺件 `mem_faces_fgraph`（5 行级）：`oldF∈faces g ∧ v∈FST oldF → v ∈ flatten (fgraph g)` | 标准三 |
| t9c_splitFace_fst_vertices | `split_face` 定义级：`f1.vertices = news.reverse ++ ([ram1]++vs1++[ram2])` | `[propext]` |
| t9c_splitFace_snd_vertices | 定义级：`f2.vertices = ([ram2]++vs2++[ram1])++news` | `[propext]` |
| t9c_splitFace_faces | 定义级：`g'.faces = replace oldF [f2] (faces g) ++ [f1]` | `[propext]` |
| t9c_splitFace_faceListAt_length | `|g'.faceListAt| = |g.faceListAt| + |news|`（四次 replacefacesAt 保长 + replicate） | `[propext]` |

`patch_t9c.diff` apply **PASS**。

### 28.3 splitFace_props 本体组装计划（按结论分组；续派直接照此写）

语句形态（let 版，f1/f2/g' 由 `splitFace` 投影）：前提 = good_faces_v3 g
（`TameCorrList.GoodFacesV3`）、countVertices=len、`VerticesSet2Eq g`、
oldF∈faces、f1∉faces、f2∉faces、oldF.vertices.Nodup、faces Nodup、
ram1/ram2∈oldF.vertices、ram1≠ram2、vs1/vs2 等式、news 索引刻画。
结论分四块：

**块 A｜graph/计数侧（结论 ①②③）**
- ① `∀j, j<len ↔ j ∈ g.fgraph.flatten`：
  ⇒ `j<len=countVertices` → `j∈List.range countVertices = g.vertices` →
  `verticesSet2` → `VerticesSet2Eq` → `mem_eraseDups` 折回 `j∈flatten`；
  ⇐ 反向同链（`mem_eraseDups` + `List.mem_range`）。
- ②③ `f1/f2 ∉ g.faceListAt.flatten`：反证 `t9b_mem_flatten_facelistat`（已落）
  + 前提 f1/f2∉faces。
**块 B｜f1/f2 顶点成分（结论 ④⑤⑥–⑨⑰）**
- ④⑤ `<len ∧ j∈f1/f2 → j∈oldF.vertices`：用 `t9c_splitFace_*_vertices`
  分解；`news.reverse`/`news` 支由 hnews（news 成员 ≥ len）与 `j<len` 矛盾排除；
  `[ram1]/[ram2]` 支直取；vs1/vs2 支用 `betwnMem`。
- ⑥–⑨ ram1/ram2 ∈ f1/f2：分解 + `mem_append/mem_cons`（rfl 级）。
- ⑰ `j∈news → j∈f1 ∧ j∈f2`：分解右端/news 端 + `List.mem_reverse`。
**块 C｜互斥/边界（结论 ⑩⑪⑫⑬⑭⑮）**
- ⑩⑪ vs2/vs1 片：`betwnMem` 给归属；互斥用 `betwnDisjoint`（不同端点弧不交）
  + `between_not_r1/r2`（端点不在弧内）+ news 下界。
- ⑫⑬ ram1/ram2 < len：ram∈oldF.vertices + oldF∈faces →
  `t9c_mem_fgraph_of_mem_face` → 块 A① ⇐。
- ⑭⑮ `i∈vs1/vs2 → i<len`：vs⊆oldF.vertices（`betwnMem`）→ 同上。
**块 D｜f1≠f2（结论 ⑯）**
- `getLast?` 论证：`congrArg Face.vertices` 得顶点表相等；
  news=[] 支两边末元 = ram2 vs ram1 → `ram1=ram2` 矛盾；
  news≠[] 支 LHS 末元 = ram2、RHS 末元 = `news.getLast hne`，
  得 `ram2 = news.getLast`；由 hnews 下界 `len ≤ news.getLast` 与 ⑫ `ram2<len` 矛盾。
  实现用 `List.getLast?_append`（shape: `(l++l').getLast? = l'.getLast?.or l.getLast?`）
  + `List.getLast?_eq_getLast`。

预估续写 **~180–230 行**（支撑层已把定义级/长度/缺件全部固定，块间只需 `have` 串联）。
**载体核查**：全程仅用 `TameCorrList.GoodFacesV3/facesAtV2/verticesSet2/VerticesSet2Eq`
+ `TameLp.elementsOfList/listOfElements` + `Graph.fgraph`，无 Spine 侧新载体需求；
若续派时发现 `VerticesSet2Eq` 展开缺件，先报再补（不许自造）。

### 28.4 状态

- T9 剩余可攻件维持 4 件（`splitFace_props` 本体 / `mem_faceListAt_lemma` /
  `all_uniq_faceListAt` / `mem_faceListAt`）；T9D 待编排者确认后派。
- olean（待装池）：`build/Kepler/Text/Reduction3Thm9C.olean`。
