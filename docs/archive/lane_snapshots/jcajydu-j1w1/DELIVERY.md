# DELIVERY — 车道 jcajydu-j1w1（J 战役 J1 第一批：reduction4.hl 移植第一口）

- HEAD 基点：`5aa2940865b305e6b112f407c8f4477f691df4d6`
- 交付物：`patch.diff`（纯新增 `lean/Kepler/Text/Reduction4.lean`，687 行，apply-check PASS）
- 编译证据：`logs/compile_final.log`（`nice -n 19 lake env lean` 单文件，exit=0，**零 error 零 warning**）
- 公理探针：文件尾 14 条 `#print axioms`（编译即执行，输出见 §4）

---

## §1 考古（AGENTS §8：先看原版）

### §1.1 reduction4.hl 全景

`reference/flyspeck/text_formalization/tame/reduction4.hl`：5,436 行，
**3 定义 + 118 定理**（`let`-绑定全清单 grep 核实）。

- 定义层 3 件：`ftrans`（:26，注意 `tame_defs2.hl:481` 也有同形定义——本链
  已由 `Reduction5Base.ftrans` 覆盖）、`ifbetwn`（:29，同上
  `Reduction5Base.ifbetwn` 已覆盖）、`assumption_setK10`（:33，**大合取规格**，
  是全文件的靶）。`Reduction3.hl:3559` 还有第二份 `assumption_setK10` 定义
  （reduction4 的 `open Reduction3` 之下同名遮蔽——逐字对齐，J3 到达时合并）。
- 定理层 118 件分四族：
  1. **reduction_K1→K2→K3→K4**（:253/:1276/:3132/:5319）：对 `assumption_setK10`
     的逐层装配链。K1 = 展开合取 + k=0 基例；K2 加 indexf 基建
     （消费 More_lemma2.v/indexf1_final_lemmas）；K3 加 indexf2-8 +
     final_assumption_uvns_combined；K4 加 corei_reduction、
     list_of_darts_reduction、final_reduction_mem_z0_ri、n1_diff_n0、
     not_mem_snd_x 三件 → **K4 的结论即 assumption_setK10**。
  2. **final_assumption_\* 族**（~25 件）：K2 消费的合取分片
     （mem_uniq/y_ne_z/size_find_face/mem_fst_core 族/zpre_core_k/fsty_core/
     fstz_core/fst_z/fst_y_neq_fst_z/size_core/yz_in_core/newvertex_prepped/
     split_normal_list）。
  3. **uvns 族**（~17 件，:1443-3131）：triple_data/core_triple_v4/
     dest_triple_full 的展开机器（el_cat 族、filter 族、prebatch 族、
     last_ifbetwn、uvns_mem_core、final_assumption_uvns(+combined)）。
  4. **结构/成员族**（~50 件）：indexf_subseg 族、ifbetwn 族、rot 族、
     core_cat/rot_core、list_of_darts 族、not_mem_snd_x 三件、
     not_next_core 两件等。

### §1.2 reduction5.hl 的消费点（J 战役真靶）

reduction5.hl:150 `restricted_hypermaps_are_planegraphs_thm` =
`MATCH_MP_TAC Reduction3.reduction_F` ← `assumption_setK10`（:141）←
`reduction_K5`（:54）← **reduction4 的恰好 4 件**：

| reduction4 件 | 位置 | 状态 |
|---|---|---|
| `reduction_K4` | :5319 | B10 |
| `marked_list_uniq_core` | :1747 | B6（零外部障碍，marked_list 基座已落 TameList7/13） |
| `final_assumptions_not_next_core0_z_y` | :5217 | B6 |
| `final_assumptions_not_next_core_0_i` | :5139 | B6 |

另需 Reduction3.reduction_F / transform_count_non0（J3）与
Betwn_corek_z_x / Betwn_core0_z_y（J0 在飞）。reduction5.hl 本身的
`betwn_core_reduction_lemma`（:19）与 `mem_list_pairs_explicit` 已落
`Kepler/Text/Reduction5.lean`（betwnCoreReductionLemma / mem_listPairs_nextEl）。

### §1.3 外部模块消费统计（`Module.name` 全量正则，逐条计数）

- **Seq/Seq2/Ssrbool**（HOL std List 库）：~400 次——Lean 侧映射到 std
  `List.*`，无需移植。
- **Tame_list**（tame_list.hl）：indexf0/indexf_refl/indexf_add_left/right/
  next_el_indexf/indexf_betwn/not_betwn1/2/betwn_cases/uniq_find_face/
  uniq_sublist_unique/rot_sym/hd_rotate_to/normal_list_list_of_darts/
  is_restricted_all_uniq 等 ~40 件——**大部分已落 TameSpine 岛
  （TameList3/53/54 等，BEq 实例世界）**，reduction 链岛需按本批模式重落
  （DecidableEq 世界）。
- **Reduction2**（reduction2.hl，**J2 领土，交集清单见 §3**）。
- **Reduction3**（reduction3.hl，**J3 领土**）：transform_count_non0 ×10、
  rtrans1 ×3、transform_count_add ×2、betwn_disjoint ×1（本批已外科内联）、
  el_nseq ×2、indexl_map_uniq ×2、take_el ×1、el_core_triple ×1、
  dest_triple0_foldl_steps ×1、nseq0 ×1；B7 还需其定义层
  triple_data_v4/core_triple_v4/prebatch/batch0/dest_triple0
  （reduction3.hl:28-156，**树内零命中——J3 定义层缺口，与 §7 续403 判定一致**）。
- **More_lemma2**（More_lemma2.hl，2,294 行）：v_final_lemmas、
  indexf1-8_final_lemmas、FST_next_face_eq_SND、next_core_FST_SYM、prev_core_x、
  indexf_ztrans_lt_find_face——**树内零命中**；K2/K3 的直接前置。归属：与 J3
  共用（reduction3 也消费它），建议立为独立小批（≈500-800 Lean 行）。
- **命名章**：KBWPBHQ（transform_count_not ×28 —— **最高频外部件**，
  KBWPBHQ.hl:85，一句话：`j < transformCount → ¬finalList (rtrans … j)`，
  由 `Reduction5.minNum_spec` 直接给出，B2 首件）；PNXVWFS1/2、PPLHULJ3、
  PPLHULJ.marked_list_of_dart、Pbflhet、Pwssrat（take/dropl/rotate 族）、
  Hojodcm、Diowaas、Ncvibwu、Qcdvkea、Ryiuuvk、Ocbicby（mod 算术）、Ohcgkfu——
  多为单句定理，按消费批次随批内联。
- **AQ 章**（AQ1/AQ4/AQ8/AQ9/AQ12/AQ23，tame 目录内）：MEM_PARTS_IMP ×6、
  parts_mem_exists ×10、fst/snd_mem_rtran1、element_in_ntrans_suc、
  CASES_CORE、next_el_last_hd、LAST_FLATTEN_2 等——B3/B4/B6/B8 消费。
- **List_hypermap**（list_hypermap-compiled.hl）：good_list/good_list_uniq/
  uniq_find_face/mem_not_nil/uniq_flatten/uniq_sublist_unique/find_face_alt 等
  14 件——部分已在 TameLp/TameSpine。

### §1.4 自底向上批次路线图（完整；本批 = B1 已交）

| 批 | 内容（reduction4.hl 定理） | 规模 | 前置/备注 |
|---|---|---|---|
| **B1 ✅本批** | ifbetwn 四件（mem_ifbetwn :2746、ifbetwn_disjoint :3803、ifbetwn_cover :3818、ifbetwn_refl :4499）+ 闭包内支撑（tame_list not_betwn1/2 :2574/:2600、betwn_cases :2744、reduction3 betwn_disjoint :2851 外科内联）+ between 索引刻画 6 件 | 14 Lean 定理/687 行 | 自含（Reduction5Base + ListAuxLemmas） |
| B2 | transform_count_not（KBWPBHQ:85，minNum_spec 直证）+ indexf_inj :3931 + indexf_subseg :2138 / indexf_subseg_rot :2183 + post_betwn :2220 + indexf_ifbetwn :2275 + uniq_el :2130 / uniq_tl :2205 + next_el_subseg :2671 / next_el_suc :2691 / next_el_ifbetwn :2709 | ~400 行 | 需 rotate_to/betwn_rot（J2 交集，见 §3）；Ocbicby.MOD_EQ_MOD_SHIFT 内联 |
| B3 | rot 族：flatten_rot1/flatten_rot/rot_parts/mem_ifbetwn_hd_extend/mem_ifbetwn_tl_extend/flatten_indexl/all_rot/flatten_indexf + ifbetwn_rot（J2 betwn_rot 之后）| ~350 行 | Aq8/Pwssrat 随批内联 |
| B4 | core 族：core_nil/core_cat/rot_core/core_lt_indexf/hd_core/core_betwn + mem_list_pairs_core + Aq8 parts 族 | ~300 行 | Tame_list.parts_cat 内联 |
| B5 | final_assumption 基础 13 件（§1.2 表）+ marked_list_uniq_core + n1_diff_n0 + corei_reduction | ~450 行 | KBWPBHQ/PNXVWFS/Pbflhet 内联；marked_list 基座 TameList7/13 已落 |
| B6 | not_next_core 两件（:5139/:5217）+ bet_eq_nil_imp_next_y_z/z_y + next_el_core_last 族 + ne_fst_imp_f_list + mem_y_rtrans1 族 + fst_yi_ne_fst_zi + final_reduction_mem_z0_ri | ~400 行 | Hojodcm/Diowaas/Ncvibwu 内联；**产出即 reduction5.hl 的 B6 消费件** |
| B7 | list_of_darts 族 5 件（:3388-:3656）+ Rxokskc.MEM_LIST_DARTS 消费 | ~250 行 | Aq9/Aq1 内联 |
| B8 | not_mem_snd_x 三件（:4507/:4600/:4675）+ Qcdvkea/Ryiuuvk 消费 | ~400 行 | 需 B3 core_betwn |
| B9 | uvns 族 17 件（el_cat 族、filter 族、prebatch 族、last_ifbetwn、dest_triple_full_ifbetwn、uvns_mem_core、final_assumption_uvns(+combined)、uvns_vs'）| ~700 行（可拆 2 批） | **Reduction3 定义层（J3）硬前置**：triple_data_v4/core_triple_v4/prebatch/batch0/dest_triple0 |
| B10 | reduction_K1→K2→K3→K4 + assumption_setK10 规格 def | ~500 行 | More_lemma2 final_lemmas 批（建议 B9 前并行立批，≈600 行） |

规模合计 ≈ 4,000-4,500 Lean 行 + More_lemma2 批 600 + J3 定义层（另算），
与续403 的量级评估一致。

### §1.5 逐条对应物核查（本批相关；其余批次随批核查）

**已在树内（直接消费，不重落）**：
- `Reduction5Base`（Kepler/Text/Reduction5Base.lean，256 行）：Dart/core/
  quotientList/finalList/lm/ly/lp/lz/splitNormalList/transformList/ntrans/
  rtrans/ytrans/ztrans/ftrans/mtrans/transformCount/**ifbetwn**/**indexf**/
  coreSplitNormalList/rRtransEq——tame_defs2 定义层逐句重落 ✅
- `Reduction5`（Kepler/Text/Reduction5.lean）：mem_list_pairs_explicit（
  mem_listPairs_nextEl）、betwn_core_reduction_lemma（betwnCoreReductionLemma）、
  min_num 规格（minNum_spec）、trans0 四投影（rtrans_zero 等）✅
- `ListAux`/`ListAuxLemmas`（Kepler/Graphs/）：between/splitAt + between_def/
  splitAt_dist_ram/splitAt_no_ram/inbetween_inset/set_between_id/split_between ✅
- `TameLp §10`：getD/idxOf 泛型层（getElem_idxOf 直用）✅
- RXOKSKC/DANGEYJ 章（TameList69/70/71/72）：本批未消费；B4 的 split_at/betwn
  交叠件到时核查 BEq 岛口径（DIFFERS，见 §2）
- marked_list 基座（TameList7 MarkedListSpine / TameList13 MarkedListSpineFull
  + markList* 群定理）✅ B5 消费

**树内零命中（本批之外的缺口）**：reduction4.hl 全部 118 件、More_lemma2 全部、
KBWPBHQ.transform_count_not、Reduction2 十件（§3）、Reduction3 十件（§1.3）、
Reduction3 定义层（J3）、AQ 章消费件——与续403「reduction1-4 主体零移植」一致。

### §1.6 与 J3 的接口（前置件清单）

J1→J3 的硬依赖集中在 B7（uvns 族）与 B10（K3 的 `ASM_MESON_TAC
[Reduction3.transform_count_non0]`）：
1. **定义层**：`triple_data_v4`/`core_triple_v4`/`prebatch`/`batch0`/
   `dest_triple0`/`dest_triple_full`（tame_defs2.hl:615 已有 dest_triple_full
   形）——reduction3.hl:28-156；树内零命中。
2. **定理层**：`transform_count_non0`（×10）、`transform_count_add`（×2）、
   `rtrans1`（×3）、`betwn_disjoint`（✅本批已内联供给）、`el_nseq`、
   `indexl_map_uniq`、`take_el`、`el_core_triple`、`dest_triple0_foldl_steps`、
   `nseq0`。
3. **共享外部**：More_lemma2（J1/J3 各消费一半，建议独立批）。
反向：J1 的 B1-B6、B8 产出对 J3 零依赖回传；`betwnDisjoint` 已按
reduction3.hl:2851 原句落在 `Kepler.Text.Reduction4`（J3 可吸收改名）。

### §2 版本差异（DIFFERS 记档）

1. **类型特化**：HOL `A` 全链 `num#num`；Reduction5Base 特化
   `Dart := ℕ × ℕ`、`L : fgraph ℕ`、`N : List (List Dart)`——定义体逐句对齐，
   本批沿用。
2. **实例世界分裂（关键 DIFFERS）**：树内存在两套 indexf/betwn 机器——
   TameSpine 岛（TameList3:90 `indexf [BEq α][LawfulBEq α]`、TameList72
   between 私件）与 Reduction 链岛（Reduction5Base `[DecidableEq α]` 烘焙 +
   ListAux between `[BEq α]` 烘焙）。**本批全部走链岛**（Reduction5Base
   头注明令禁 import TameSpine——TameList1:37 经 Kepler.Assembly 成环）。
   B3+ 到达 TameList54/70-72 对应件时同样链岛重落，不跨岛引用。
3. **binder 纪律**：本批全文件只用 `[DecidableEq α]`（rx 桥雷区记档）；
   between/splitAt/ListAuxLemmas 的 `[BEq α][LawfulBEq α]` 侧经
   Core.lean:812 派生实例 synth 唯一，全文件零失配（编译实证）。
4. **betwn 位置公式落成 idxOf 区间刻画形**（两条等式 + 四条成员往返），
   非 HOL 的 take/drop 分支原形——D 链 TameList72:205 `mem_between_iff_idx`
   为 BEq 岛私件，本批为链岛独立重落（语义同形）。
5. `ifbetwn` HOL 定义在 reduction4.hl:29 与 tame_defs2.hl:788 双落（同形）；
   链岛取 Reduction5Base:216 版。`ftrans` 同理（reduction4.hl:26 /
   tame_defs2.hl:481）。
6. `Reduction3.hl:3559` 与 reduction4.hl:33 双落 `assumption_setK10`
   （`open Reduction3` 遮蔽）——J3 装配时需合并为一。

### §3 与 j2w1（reduction2.hl）交集清单（供去重排期）

reduction4.hl 消费 Reduction2 恰好 10 件（全量正则计数）：

| Reduction2 件 | reduction4 消费次数 | 建议 |
|---|---|---|
| `trans0` :778 | ×25（K1/K2 装配） | **树内已覆盖**（Reduction5.lean 四投影 rfl）——j2w1 可跳过或仅别名 |
| `transform_assumption_v2_lemma` | ×19 | j2w1 正主（reduction2.hl:568 定义 + 证明）；J1-B5/B10 消费 |
| `betwn_rot` :107 | ×3 | **通用件**（Nodup between 旋转不变）；j2w1 落后 J1-B3 的 ifbetwn_rot/flatten_indexf 直接吸收 |
| `find_face_x_eq_y` | ×6 | j2w1 |
| `indexf_rotn_alt` | ×5 | j2w1（J1-B2 indexf_subseg_rot 消费）|
| `cat_eq` | ×4 | j2w1 |
| `rtrans_diff_r` | ×2 | j2w1 |
| `newvertex_alt` | ×2 | j2w1 |
| `take_iota` | ×1 | j2w1 |
| `indexf_rotate_to_indexl` | ×1 | j2w1（J1-B3 indexf_map_uniq 消费）|
| `face_diff_r` | ×1 | j2w1 |

无互相阻塞：J1-B1（本批）零 Reduction2 依赖；J1-B2 起 6 件挂 j2w1 产出，
若 j2w1 晚到可按 B1 模式外科内联（原生归 reduction2.hl 的标注归 j2w1）。

### §4 首批移植清单 + 公理探针输出（编译实证）

文件 `lean/Kepler/Text/Reduction4.lean`（namespace `Kepler.Text.Reduction4`；
imports = `Kepler.Text.Reduction5Base` + `Kepler.Graphs.ListAuxLemmas`；
闭包零 `Kepler.Assembly` 主模块、零 `Kepler.Text.TameSpine.*`——岛纪律与
Reduction5Base 一致；零 axiom/sorry/admit/native_decide）。

14 条真证定理（HOL 锚见文件头对账段）：

| Lean 定理 | HOL 锚 | #print axioms |
|---|---|---|
| between_eq_take_of_idxOf_lt | betwn_take_drop 首支（tame_list:1181 起）idxOf 形 | `[propext, Classical.choice, Quot.sound]` |
| between_eq_append_of_idxOf_gt | betwn_take_drop 次支 idxOf 形 | `[propext, Classical.choice, Quot.sound]` |
| mem_between_of_idxOf_lt | （§A 刻画件） | `[propext, Classical.choice, Quot.sound]` |
| mem_between_of_idxOf_gt | （§A 刻画件） | `[propext, Classical.choice, Quot.sound]` |
| idxOf_mem_between_of_lt | （§A 刻画件） | `[propext, Classical.choice, Quot.sound]` |
| idxOf_mem_between_of_gt | （§A 刻画件） | `[propext, Classical.choice, Quot.sound]` |
| notBetwn1 | tame_list.hl:2574 | `[propext, Classical.choice, Quot.sound]` |
| notBetwn2 | tame_list.hl:2600 | `[propext, Classical.choice, Quot.sound]` |
| betwnMemCover | tame_list.hl:2744（betwn_cases）| `[propext, Classical.choice, Quot.sound]` |
| betwnDisjoint | reduction3.hl:2851 | `[propext, Classical.choice, Quot.sound]` |
| ifbetwnRefl | reduction4.hl:4499 | `[propext]` |
| memOfMemIfbetwn | reduction4.hl:2746（mem_ifbetwn）| `[propext, Classical.choice, Quot.sound]` |
| ifbetwnDisjoint | reduction4.hl:3803 | `[propext, Classical.choice, Quot.sound]` |
| ifbetwnCover | reduction4.hl:3818 | `[propext, Classical.choice, Quot.sound]` |

**全部零 sorryAx**（完整输出见 `logs/compile_final.log`）。

### §5 纪律自检

- 主仓 tracked 零改动；主仓树零写入（全部工作在 /tmp/jcajydu-j1w1/）✅
- 编译仅 `nice -n 19 lake env lean` 单文件，每次前 vm_stat，严格串行 ✅
- 零 axiom/sorry/admit/native_decide ✅（pit 扫描：文件内 `sorry` 字样仅存于
  本 DELIVERY 引用的 HOL 对账文本，Lean 文件内零命中）
- binder 只 `[DecidableEq α]` ✅
- git apply --check PASS ✅

### §6 UNRESOLVED（交编排者裁决）

1. **687 行 > 450 软线**：rx-bridge 532 行先例（续410 接受单文件落库，
   TameSpine 制式 300-650）——687 略超上沿；本批 14 定理是一个依赖闭环
   （拆开会有半成品互相引用），建议单文件落库；若需拆分，自然切点 =
   §0-§A（between 层，约 350 行）/ §B-§D（约 340 行），拆后 B 两文件，
   编排者裁决。
2. **betwn_rot 归属**：J1-B3（ifbetwn_rot/flatten_indexf）需要
   reduction2.hl:107 betwn_rot——若 j2w1 先落则吸收；若 J1-B3 先到，
   外科内联（原生归 j2w1，同 betwn_disjoint 模式）。
3. **betwn_disjoint 双家**：本批已按 reduction3.hl:2851 原句落在
   `Kepler.Text.Reduction4.betwnDisjoint`（J3 领土外科内联）；J3 到达时
   建议吸收而非重落。
4. **More_lemma2 批归属**：2,294 行，J1（K2/K3）与 J3 共用消费，建议独立
   立批，未排期。

### §7 交接（B2 起点）

B2 首件 `transform_count_not`（KBWPBHQ.hl:85，外部消费 ×28）已侦察完毕：
由 `Reduction5.minNum_spec` 一步给出（transformCount 的 minNum 极小性），
≈15 行；随后 indexf_inj（Ocbicby.MOD_EQ_MOD_SHIFT 内联，纯 mod 算术）。
B2 的 betwn_rot 依赖挂 §3 裁决。
