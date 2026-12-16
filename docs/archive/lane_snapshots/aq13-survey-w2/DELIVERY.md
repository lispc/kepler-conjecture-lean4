# DELIVERY_W2_ITEM1 — `elements_of_list_ntrans` 本体（件1，桥件接口形）

- 车道 `/tmp/aq13-survey-w2/`；基线 `fde99ddd`（当前 HEAD `87d768e8` 仅 docs 增量）。
- 交付：`patch.diff`（新文件 `lean/Kepler/Text/TameSpine/Reduction3ElementsOfListNtrans.lean`，
  349 行，`lean/` 前缀）+ 本文件 + `logs/`（compile3–7 = 迭代轮，compile_final = 终验）。
- **机器结果（终验 = 从 patch 本身 `git apply` 后重编译）**：
  `nice -n 19 lake env lean -o /tmp/aq13-survey-w2/Reduction3ElementsOfListNtrans.olean` **RC=0，
  error 0，warning 0**；探针输出：
  `'Kepler.Text.TameSpine.elementsOfListNtrans' depends on axioms: [propext, Classical.choice, Quot.sound]`
  ——**标准三，零 sorryAx，零禁词**（grep 复核）。
- 主仓 tracked 零改动；编译用 untracked 副本，交付后已删，`git status` 全净。

## §1 陈述对表（HOL reduction2.hl:1042-1136 → Lean）

| HOL（行号） | Lean |
|---|---|
| `r_rtrans_eq L N r x`（前提，tame_defs2.hl:762 def） | `rRtransEq L N r x`（Reduction5Base:249 def，作前提） |
| `transform_assumption_v2 L`（源内已注释；证明内 1054 由 `transform_assumption_v2_lemma` 免费补） | 不出槽；ta 由 `transformAssumptionSpine_top` 在 `aqiunpp1_top` 内联吸收 |
| `is_restricted (hypermap_of_list L)` | `hm.1.1`（MarkedListSpineFull 合取 1，TameList7:501/TameList13:268） |
| `good_list L` / `good_list_nodes L` | `hL : GoodList L` / `hgn : GoodListNodesTl L hL` |
| `marked_list L N r x`（tame_defs2.hl:550） | `MarkedListSpineFull hL N r x`（9 合取全量，TameList13:268；与 W2a 已落 `Reduction3MarkRtrans.lean` 同制式） |
| `newvertex_prepped L N r x`（tame_defs2.hl:708） | `newvertexPrepped L N r x`（Reduction3DefsNewVertex:78） |
| `elements_of_list (quotient_list L N) = 0..PRE(sizel (undup (MAP FST (flatten N))))` | `hold : elementsOfList (quotientList L N) = {i \| i ≤ (N.flatten.map FST).dedup.length - 1}`（Thm13B ⑤ 折算：undup↦dedup、sizel↦length、`0..PRE n ↦ {i \| i ≤ n-1}`） |
| 结论 `elements_of_list (quotient_list L (ntrans … 1)) = 0..PRE(…)` | 同形（`quotient_list` 经 `ChainBridge.quotientList_eq_quotientListSpine` 折算） |
| **[偏离]** 证内切口 `?k. n ≤ k ∧ set_of_list (MAP FST (filter (¬MEM r) r')) = n..k`（**1085-1089 ENOUGH_TO_SHOW**） | 显式前提 `hbridge`（同形同弱；`n..k ↦ {i \| n ≤ i ∧ i ≤ k}`）——见 §3 |

## §2 证明结构四段对照（HOL → Lean）

| HOL 段（行号） | Lean 实现 |
|---|---|
| ① final 支 `ntrans_id`（1069-1070；reduction2.hl:391） | `ntransId`（JcajyduRed2Trans:135）折回 N，`exact hold`（3 行） |
| ② LEBHIRJ `set(fn') = set(fn) ∪ set(v)`（1103-1104；LEBHIRJ.hl:102） | **树内零移植，本件首次组装**（~85 行）：`aq1b_flattenNtrans1`（JcajyduAqLeaf1B:92 flatten 切口形）+ `ndSpineFstEq`（JcajyduAqSplit1D:73 块 FST=首 FST）+ `betwnNotInRtrans`（JcajyduAqSnd:136 窗口 dart ∉ r）+ `rtransCat`（JcajyduRed2Trans:171 窗口 ⊆ r'）+ `aq6`（JcajyduAqTowerBase:353 r' ∈ ntrans 1）+ `betwn_or_betwn_cover`（TameList72:379 r 双弧覆盖） |
| ③ quotient_list_elements + AQIUNPP1（1065-1084；tame_list.hl:9990/11641） | `quotientListElements`（TameList35:121）×2 + `aqiunpp1_top`（JcajyduTowerConsumers，无条件形） |
| ④ EXTENSION/ARITH 收口（1090-1101）+ 区间合并 | 集合点态（hOLDp/hvIff/hpoint）+ `toFinset = Finset.range (k+1)` + `List.card_toFinset` + `Finset.card_range`；HOL 的 `n+l-1` 见证与 l=0 反证（1117-1121/1128-1136）由区间形 `{n..k}` 的空区间语义自动吸收 |

**覆盖即弧（关键实现发现）**：`betwn_or_betwn_cover` 在 `(ram1, ram2) := (prevEl r z, y)` 处实例化，
`hnextz1 : next_el r (prev_el r z) = z`（`nextElPrevElUniq`，JcajyduRed2Trans:94）重写后，两弧
**逐字**就是 S 头段 `([z] ++ betwn r z y) ++ [y]`（⊂ r'，经 `hcat`）与 F 尾段 `([y1] ++ betwn r y1 z1) ++ [z1]`
（= split.1 的右半，`split1Unfold` JcajyduAqSplit1F:38）——r 内每 dart 直接落 S ∪ F，零 shift 件、零 `indexl`。

## §3 hbridge 偏离——机器证据与件1a 接口（下一波闭合入口）

**为什么偏离**：HOL 切口 1085-1089 的闭合链 = `face_diff_r`（reduction2.hl:843-1040，约 200 行）
+ `newvertex_alt`（620-660，约 40 行）+ `newvertex_alt` 前提链（`marked_x_find_face`/`uniq_find_face`）
+ `take_size_cat`/`take_iota`/`set_of_list_iota` 数算（1115-1136）。grep 实测三者（faceDiffR/
betwnRotateToFace/indexlYLtZ/rotateTo 桥件）**树内零命中**；ERRATA_W2_ITEM1A §2 所称
"newvertexPrepped 第二析取 = 件1a 成品形" 只覆盖 `news`（= `List.range' n news.length`）的区间性，
**不覆盖 news → v = MAP FST (filter (¬MEM r) r') 的序精确 prefix 关系**（HOL 1119-1124
`Seq.take_size_cat` 消费 face_diff_r 的 cat 方程）——而计数收口（fn'.dedup.length = k+1）
必须用到该序精确性，无法绕过（审过：仅有 `set(v) ⊆ [n,∞)` 不够，`{n..k}` 的 k 需由 v 的长度封端）。
含桥全量估 350-450 行 > 令额（120-160）3 倍，按 AGENTS §7 交接口形，不硬凑。

**件1a 精确接口**（闭合 `hbridge` 所需，全部入口已在本文件 import 头）：
1. `newvertex_alt`（reduction2.hl:620）：`news = MAP FST (filter (¬MEM r) (rotate_to f w))`，
   `w = next_el f x`、`fw = rotate_to f w`——把 `newvertexPrepped` 的 `news = List.range' n …`
   转到 `fw` 坐标（HOL 1105-1113）。
2. `face_diff_r`（reduction2.hl:843）：`filter (¬MEM r) fw = filter (¬MEM r) r' ++ filter (¬MEM r') fw`
   ——消费 `rRtransEq`（故本件携带 hrre/hnvp 两前提）。
3. 数算：`Seq.take_size_cat`（`l ≤ sizel news` 取 `take l news = v`）→ `List.take`+`range'` →
   `set(v) = {n..n+l-1}`，`k := n+l-1` 见证（HOL 1117-1136，`l=0` 反证 = `Seq.size_eq0`+`set_of_list []`）。
   Lean 侧对应 core/Mathlib 级（`List.take_append_drop` 等，无缺口）。

## §4 工具链实测记档（后续波直接复用，免复踩）

1. **omega 限制（本工具链 v4.32.2 实测）**：`Nat.sub` 出现在**假设**或 **↔/→ 目标连接词内**时
   omega 报 "No usable constraints"（mini 复现：`example (n j : Nat) (h : j ≤ n - 1) : j < n := by
   omega` 失败；纯目标 `n - 1 ≤ n` 正常）。数算统一走本件 `leSubOneIff`（私件，无 omega 依赖）。
2. **`++` 在 Lean 4 是左结合**：`a ++ b ++ c ++ d` = `((a ++ b) ++ c) ++ d`；`aq1b_flattenNtrans1`
   的四段与 `split1Unfold` 的尾段按此拆 case。
3. **`X.Y.mp h` 无括号会被当整名查**（unknown constant `List.dedup_eq_nil.mp`）——写成
   `(List.dedup_eq_nil _).mp hd0`（括号触发投影解析；Thm13B 同形）。
4. **`lake env lean` 要求输入在包根内**（LEAN containment check）；/tmp 文件用裸 `lean` 会因
   核心实例合成错配而假失败——岛协议一律「untracked 入树 → `lake env lean` → 删」。
5. `hypermapOfList` 的 darts 是 Finset，定义体 `darts := (listOfDarts L).toFinset` 可定义直投：
   `List.mem_toFinset.mpr (mem_darts_of_mem_findFace …)`（比 `darts_hypermapOfList`+`Finset.mem_coe`
   链少两层 rw）。

## §5 复用面清单（全部在库、本次消费锚点）

`ntransId`/`rtransCat`/`nextElPrevElUniq`（JcajyduRed2Trans:135/171/94）、`ntrans1`（:194）；
`aqiunpp1_top`（JcajyduTowerConsumers，塔 13/13 无条件形）；`quotientListElements`（TameList35:121）；
`aq1b_flattenNtrans1`（JcajyduAqLeaf1B:92）；`ndSpineFstEq`（JcajyduAqSplit1D:73）；
`betwnNotInRtrans`（JcajyduAqSnd:136）；`aq6`（JcajyduAqTowerBase:353）；
`betwn_or_betwn_cover`（TameList72:379）；`split1Unfold`（JcajyduAqSplit1F:38）；
`ytransMemRtrans`（JcajyduAqTowerBase:195）；`zMemRtransClean`（JcajyduAqZUnlock:397）；
`aq1_nextElYNePrevElZ`（JcajyduAqLeaf1:105，本件实际未消费，import 供链）；
`simpleHypermapUniq`（TameList14:325）；`uniqFlattenUniq`（TameList5:319）；
`quotientList_eq_quotientListSpine`（ChainBridgeParts:139）；`newvertexPrepped`
（Reduction3DefsNewVertex:78）；`rRtransEq`（Reduction5Base:249）；`elementsOfList`
（TameLp:5267）；`memElementsOfListIff`（TameList2:814，未消费，备用）。

## §6 状态

W2-件1 本体 ✅（本件，349 行，标准三）。**W2-件1a（hbridge 闭合）待派**：
入口 = §3 三条，估 120-200 行（face_diff_r 主件 ~150 + newvertex_alt ~40 + 数算 ~20，
全部离树移植）；件1a 落后，件2 `lnrx_induction`（reduction3.hl:2706-2757）的
`elements_of_list_ntrans` 消费点即可解阻。
本件不新增任何 axiom/sorry/native_decide；不触碰树内既有陈述。
