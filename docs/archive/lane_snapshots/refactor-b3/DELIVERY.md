# DELIVERY — lane `refactor-b3`（锥内重复局部引理 → 共享 `ListKit`，只做精确同陈述合并）

- **基线**：主仓 `004237b6`（branch main），worktree `/tmp/refactor-b3`
- **产出**：`patch.diff`（48 文件：1 新增 + 47 修改，+243 / −510）
- **新模块**：`lean/Kepler/Text/ListKit.lean`（195 行，16 条声明）
- **岛协议输出**：`/tmp/refactor-b3-out`（`$OUT`，含 MASTER 的 870 个 Kepler olean 的
  rsync 复制式镜像 + 新增 `Kepler/Text/ListKit.olean`；本车道就地覆盖 47 个被改模块 + `TextCapstone` 的 olean）
- **结论**：**16 个名字 / 69 份重复副本 → 16 份共享副本**；全部 49 个编译目标 PASS；
  `#print axioms Kepler.Assembly.textCapstone` = `[propext, Classical.choice, Quot.sound]`。

---

## 0. 验收三项（本车道实跑）

### 0.1 探针输出（原文）

探针文件 `/tmp/refactor-b3/lean/ProbeB3.lean`（worktree 内临时文件，跑完已删除）：

```lean
import Kepler.TextCapstone
#print axioms Kepler.Assembly.textCapstone
```

输出（`/tmp/refactor-b3-work/probe.out`）：

```
'Kepler.Assembly.textCapstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

→ 标准三，**零 `sorryAx`**，与基线口径一致。

### 0.2 `Kepler.TextCapstone` 编译

`MODULE Kepler.TextCapstone rc=0 error_lines=0`（log：`/tmp/refactor-b3-work/logs/Kepler.TextCapstone.log`，
仅 warning，无 error）。编译 cwd = `/tmp/refactor-b3/lean`，`LEAN_PATH` = `$OUT:$MAIN/.lake/...`。

> **踩坑记录（重要）**：Lean 的 import 解析对每个顶层目录是**独占**的——只要 `LEAN_PATH`
> 里较早的 entry 存在 `Kepler/` 顶层目录，`Kepler.*` 的**所有** import 都只在该 entry 下找，
> 不会回退到 `$MAIN/.lake/build/lib/lean`（首次编译报
> `object file '/tmp/refactor-b3-out/Kepler/Text/Reduction5Base.olean' ... does not exist`）。
> 解法：把 `$MAIN/.lake/build/lib/lean/Kepler` 的 **870 个 `.olean` 用 rsync 复制式**（非符号链接，
> 遵 AGENTS §7.1-19 池纪律）镜像进 `$OUT/Kepler`，之后 `lean -o` 只覆盖被改模块。

### 0.3 全部编译目标（49/49 PASS，严格串行，单 lean 进程，`nice -n 19`）

见 §4 表。合计 49 个 log（含 `ListKit` 与 `TextCapstone`），`error_lines=0` 全绿。

---

## 1. 方法（可复算）

1. **抽取**：按 `/tmp/refactor-b3-candidates.tsv` 的 65 个名字，逐模块用
   `/tmp/refactor-b3-work/extract.py` 切出 `lemma|theorem` 顶层声明块（块边界 = 下一条
   col-0 声明/`namespace`/`section`/`end`/`open`/`set_option`/`#`/注释，或下一条声明的起点）。
   **两个坑**（已修）：① 块边界漏 `/--`、`--` 导致块吃掉后文；② 语句/证明切分用「最后一个
   ` := `」而不是「第一个括号深度 0 的 `:=`」→ 证明内的 `have x : T := …` 会把分析带偏。
2. **聚簇**（`analyze4.py`）：语句做 α-归一化后比较——空白折叠、去 `private/protected`、
   `Nat`→`ℕ`、`List Dart`→`List (ℕ × ℕ)`（`Dart` 是
   `Reduction5Base:47` 的 `abbrev Dart : Type := ℕ × ℕ`）、去 `Kepler.Text.*.` 限定前缀、
   binder 名按出现序替换为 `_bN`。**只有归一化后语句逐字符相同**的副本入同一簇。
3. **依赖分析**（`deps.py`）：取簇内证明体引用的标识符，减去局部 binder 与关键字，交集各模块的
   顶层声明集合 → 模块内私有依赖。**0 个模块内依赖的簇**才能进 `ListKit`（否则要么级联搬私有件，
   要么换副本）；1 个模块内依赖且该依赖本身也在合并名单里的，按依赖序一并处理。
4. **改法**（`edit.py`）：删除「紧贴声明的 doc comment + 声明块」+ 在最后一个 `import` 后插
   `import Kepler.Text.ListKit`。每次写文件前 `cp` 备份到 `/tmp/refactor-b3-backup/<round>/`；
   写后立刻比对**声明名集合**（只允许目标名消失、不允许新增）。
5. **编译**：`/tmp/refactor-b3-work/compile.sh`（单进程串行 + 内存守卫
   `lean RSS ≤12 GB ∧ pressure<2`，否则 `sleep 60` 重试）。

---

## 2. 逐名字决策表 — UNIFIED（16 个名字，69 份副本 → 16 份）

| # | 名字 | 合并副本数 | 落点模块（副本来源） | 备注 |
|---|------|-----------|---------------------|------|
| 1 | `getLastMem` | 12 | MoreLemma2Island3, MoreLemma2PartsFst, MoreLemma2QuotientAlt, MoreLemma2QuotientAlt2, TameSpine.TameList9/10/11/12/13/16/18/33 | 12 份内 4 种证明体（`getLast!EqGetLast` 路径 / `getLast!_cons_eq_getLastD` 路径 / 原式 `getLast?_eq_getElem?` 路径），规范副本取原式那份 |
| 2 | `getElemCon` | 7 | MoreLemma2Island3, MoreLemma2PartsFst, MoreLemma2QuotientAlt, TameSpine.TameList14/16/48/56 | 泛型 `{α : Type*}` 那一簇（7 份，1 种证明体）；同名的**单态** `{l : List (ℕ × ℕ)}` 3 份（TameList8/9/10）陈述更弱，**不并入**，留本地 |
| 3 | `getElemLastGetLast!` | 5 | MoreLemma2Island3, MoreLemma2PartsFst, MoreLemma2QuotientAlt, MoreLemma2QuotientAlt2, TameSpine.TameList9 | 2 种证明体 |
| 4 | `getElemBangH` | 6 | Reduction1W1d/W1f/W1h/W1m/W1n, TameSpine.Reduction3NcvibwuIndexMain | 唯一一处**公开**删除（W1n，`Kepler.Text.Reduction1.getElemBangH`），见 §3 |
| 5 | `getElemBangMap` | 3 | Reduction1W1d/W1m/W1p | W1n 的同族件名为 `getElemBangMap'`（单态 `Nat`，**不同名**，未动）；W1j 的单态 `{l : List ℕ}` 陈述更弱，**不并入** |
| 6 | `getLastBangEqGetLast` | 5 | Reduction5J5K2A2Split, TameSpine.Reduction3CoreSplitNormal, TameSpine.Reduction3J5BetwnPreFace/LastBetwnPreFace/PartOfZkLast | 1 种证明体 |
| 7 | `getLast!_eq_getLast` | 3 | TameSpine.TameList37/38/52 | 与 #6 **陈述相同但名字不同**——按规则「不改名」，两条各自独立合并（不互替） |
| 8 | `getLastD_append_of_ne` | 5 | Reduction3Thm6/6B/6D/6D2, T4TheoryB | 3 种证明体（6D2/T4TheoryB 与原式逐字同） |
| 9 | `getElem!Eq` | 3 | TameSpine.TameList8/13/38 | 单态 `List (ℕ × ℕ)` 版本全域只有这一种陈述 |
| 10 | `getElem_congr_idx` | 3 | TameCorrCard, TameCorrNode, TameCorrNodeCard | 与 #2 同型但**不同名**，独立合并 |
| 11 | `uniqFlatten` | 2 | TameCorrFaceSet, TameCorrFloor | 第三份在 `TameSpine.TameList50:180` 是**公开 API**（`Reduction3CoreSplitNormal`、`JcajyduAqLeaf12*` 等大量消费），保留不动 |
| 12 | `cexp_sin_im` | 3 | Planarity, PlanarityAuto16, PlanarityNotCut | 证明体改为直引 `Complex.exp_ofReal_mul_I_im`（原证依赖源文件 `open Complex` 才能 `simpa` 收口），**陈述逐字不变** |
| 13 | `cexp_cos_re` | 3 | Planarity, PlanarityAuto16, PlanarityNotCut | 同上，`Complex.exp_ofReal_mul_I_re` |
| 14 | `w1cont_sub` | 3 | LocalAuto24, SgtrnafKernel, XwitccnKernel | 依赖 `Kepler.Geom.V3`（`abbrev V3 := EuclideanSpace ℝ (Fin 3)`），娱乐性 import 面仅 `Kepler.Geom.Azim` |
| 15 | `w1cont_smul` | 3 | LocalAuto24, SgtrnafKernel, XwitccnKernel | 同上 |
| 16 | `w1cont_dot` | 3 | LocalAuto24, SgtrnafKernel, XwitccnKernel | 同上，另需 `Kepler.Geom.inner_eq_dot` |

**合计：16 个名字，69 份本地副本删除，16 份共享副本 —— 净删 53 条声明。**
（`git diff --cached --stat`：+243 / −510 行。）

---

## 3. 唯一公开 API 删除与连带修改

| 项 | 说明 |
|----|------|
| 删除 | `Kepler.Text.Reduction1.getElemBangH`（`Reduction1W1n.lean:25`，无 `private`） |
| 消费方 | `Reduction1W1p.lean:168/188/190/204/221/250` 以裸名引用（经 W1n 的公开件） |
| 处置 | W1p 加 `import Kepler.Text.ListKit`，裸名自动落到 `Kepler.Text.getElemBangH`（同陈述） |
| 连带改写 | ① `Reduction1W1n.lean` 的**公理审计锚** `#print axioms Kepler.Text.Reduction1.getElemBangH` → `#print axioms Kepler.Text.getElemBangH`（锚的作用不变）；② 全仓 `rg` 复核 `Reduction1.getElemBangH|Reduction1.getElemBangMap\b` 无其它引用 |
| 复核 | 47 个改动模块里**只有这 1 处**删除的是非 `private` 声明（脚本扫 `/tmp/refactor-b3-backup` 全部 `.bak` 确认） |

---

## 4. 每模块编译 RC（49 个目标，全 PASS）

口径：`cd /tmp/refactor-b3/lean && env LEAN_PATH="$LP" nice -n 19 lean -o "$OUT/<Mod>.olean" <Mod>.lean`，
判据 = log 内无 `error`（warning 忽略）。log 目录 `/tmp/refactor-b3-work/logs/`。

| 目标模块 | RC |
|----------|-----|
| `Kepler.Text.ListKit` | PASS |
| `Kepler.Text.LocalAuto24` | PASS |
| `Kepler.Text.MoreLemma2Island3` | PASS |
| `Kepler.Text.MoreLemma2PartsFst` | PASS |
| `Kepler.Text.MoreLemma2QuotientAlt` | PASS |
| `Kepler.Text.MoreLemma2QuotientAlt2` | PASS |
| `Kepler.Text.Planarity` | PASS |
| `Kepler.Text.PlanarityAuto16` | PASS |
| `Kepler.Text.PlanarityNotCut` | PASS |
| `Kepler.Text.Reduction1W1d` | PASS |
| `Kepler.Text.Reduction1W1f` | PASS |
| `Kepler.Text.Reduction1W1h` | PASS |
| `Kepler.Text.Reduction1W1m` | PASS |
| `Kepler.Text.Reduction1W1n` | PASS |
| `Kepler.Text.Reduction1W1p` | PASS |
| `Kepler.Text.Reduction3Thm6` | PASS |
| `Kepler.Text.Reduction3Thm6B` | PASS |
| `Kepler.Text.Reduction3Thm6D` | PASS |
| `Kepler.Text.Reduction3Thm6D2` | PASS |
| `Kepler.Text.Reduction5J5K2A2Split` | PASS |
| `Kepler.Text.SgtrnafKernel` | PASS |
| `Kepler.Text.T4TheoryB` | PASS |
| `Kepler.Text.TameCorrCard` | PASS |
| `Kepler.Text.TameCorrFaceSet` | PASS |
| `Kepler.Text.TameCorrFloor` | PASS |
| `Kepler.Text.TameCorrNode` | PASS |
| `Kepler.Text.TameCorrNodeCard` | PASS |
| `Kepler.Text.TameSpine.Reduction3CoreSplitNormal` | PASS |
| `Kepler.Text.TameSpine.Reduction3J5BetwnPreFace` | PASS |
| `Kepler.Text.TameSpine.Reduction3J5LastBetwnPreFace` | PASS |
| `Kepler.Text.TameSpine.Reduction3J5PartOfZkLast` | PASS |
| `Kepler.Text.TameSpine.Reduction3NcvibwuIndexMain` | PASS |
| `Kepler.Text.TameSpine.TameList8` | PASS |
| `Kepler.Text.TameSpine.TameList9` | PASS |
| `Kepler.Text.TameSpine.TameList10` | PASS |
| `Kepler.Text.TameSpine.TameList11` | PASS |
| `Kepler.Text.TameSpine.TameList12` | PASS |
| `Kepler.Text.TameSpine.TameList13` | PASS |
| `Kepler.Text.TameSpine.TameList14` | PASS |
| `Kepler.Text.TameSpine.TameList16` | PASS |
| `Kepler.Text.TameSpine.TameList18` | PASS |
| `Kepler.Text.TameSpine.TameList33` | PASS |
| `Kepler.Text.TameSpine.TameList37` | PASS |
| `Kepler.Text.TameSpine.TameList38` | PASS |
| `Kepler.Text.TameSpine.TameList48` | PASS |
| `Kepler.Text.TameSpine.TameList52` | PASS |
| `Kepler.Text.TameSpine.TameList56` | PASS |
| `Kepler.Text.XwitccnKernel` | PASS |
| `Kepler.TextCapstone` | PASS |

**回退记录**：**零**。没有任何簇因编译失败被回退
（中途唯一一次红是 `Reduction1W1n` 的公理审计锚引用旧名，属**引用修正**而非簇回退，
修完即 PASS）。所有 `cp` 备份仍在 `/tmp/refactor-b3-backup/r1..r7/` 可供比对。

---

## 5. 不变量（脚本 `/tmp/refactor-b3-work/invariant.py`，末次输出 `PROBLEMS: 0`）

### 5.1 每模块声明名集合前后对比

47 个改动模块逐一与 `git show HEAD:<file>` 比对，**全部 OK**：只消失被合并的名字，无新增名。
（逐模块 `removed=[...] gained=[]` 明细见 `/tmp/refactor-b3-work/invariant.out`。）

### 5.2 合并名单内是否仍有第二份同名定义（全仓 `rg` 级扫描）

| 名字 | 剩余 | 位置 | 判定 |
|------|------|------|------|
| `getLastMem` | 1 | `TameSpine/TameList37.lean:108` | **陈述不同**（泛型 `{α : Type*} [Inhabited α]`），按规则不合 |
| `getElemCon` | 5 | `MoreLemma2ChainUniqB:39`(公开)、`MoreLemma2ChainUniqA:31`、`TameSpine/TameList8:115`、`TameList9:97`、`TameList10:109` | 后三者是**单态** `List (ℕ × ℕ)` 版（陈述更弱）；前两者不在候选表内、且 A 为私有/B 在自己的命名空间内，无 `Kepler.Text.getElemCon` 冲突 |
| `getElemBangMap` | 1 | `Reduction1W1j.lean:18` | **单态** `{l : List ℕ}`（陈述更弱），不合 |
| `uniqFlatten` | 1 | `TameSpine/TameList50.lean:180` | **公开 API**（多处消费 + 自己的 `#print axioms` 锚），不动 |
| `cexp_sin_im` / `cexp_cos_re` | 各 1 | `Kepler/Geom/LuneVolume.lean:78 / :74` | 不在候选表（Geom 侧独立副本），本次范围外 |
| 其余 11 个名字 | 0 | — | — |

### 5.3 `ListKit` 声明集合 == 合并名单

`merged names == decls: True | missing: [] | extra: []`（16 == 16）。

---

## 6. PENDING 表（未合并，49 个名字 / 65 − 16）

分四类。**共同原则：不合并不改陈述、不为合并搬私有件。**

### 6.1 依赖锥内重量级模块（须 import `TameLp` / `TameSpine` 定义面 / `LocalAuto*` / `PackingAuto*`，违反「最小 import」）—— 38 个

| 名字 | 候选副本 | 阻塞依赖（定义/引理所在） |
|------|---------|------------------------|
| `destTriple0_cons_eq` | 7 | `destTriple0`(Reduction3Defs:181) + `nextEl`(Assembly/GoodListDefs:44) + `between`(Graphs/ListAux:27) |
| `nextElStep` / `nextElIterateMem` / `nextElIterateGetElem` | 5 / 4 / 5 | `nextEl` + `nextEl_mem_of_mem`/`nextEl_eq_getD`/`idxOf_getElem`/`getD_eq_getElem_of_lt`（全在 `Kepler.Text.TameLp:4722–4810`） |
| `nextElOfNotMem` / `nextElOfNotMem'` / `nextElRotateFunc` / `nextElListPairsFst` | 2 / 3 / 2 / 3 | `nextEl` / `listPairs` / `listOfDarts`（Assembly/GoodListDefs，其 import 面拉进 PlaneGraphIso + Tri/Quad/Pent/Hex 归档数据） |
| `indexfTNextEl` / `sizeBetwnChain` | 5 / 2 | `Kepler.Text.TameSpine.indexf`(TameList3:90) / `TameSpine.sizeBetwn` |
| `faceOrbitSubsetFindFace` / `faceTableSubsetFaceOrbit` / `fstMemListOfElements` | 4 / 3 / 3 | `fgraph`/`GoodList`/`listOfDarts`/`hypermapOfList`/`findFaceDarts`/`listOfElements`（TameLp + Assembly） |
| `mem_faceSet_iff` | 2 | `Hypermap`（且 3 份陈述互不相同：binder 类型/等式朝向不同） |
| `edgeMap_apply` | 3 | `Hypermap` + `Hypermap.Plain` + `plain_iff_edgeMap_eq` |
| `aqSlotOf` | 3 | `AqiunppSlot`(Reduction4Idx) + `TameSpine.aqiunpp` |
| `listPairsGetElem` | 3 | `listPairs`(Assembly) + `la7_length_listPairs`(TameLp) + 依赖 `getElemCon` |
| `w1setSum_image_bij` | 3 | `setSum`(PackingAuto2) |
| `w1setClosed` / `w1setBounded` / `w1body3_bounded` / `w1not_collinear3` / `w1rowSy_flattenRow3` / `w1coord` / `w1periodic2_mod_l` / `w1dihV_eq` / `w1proj_ne_zero` / `w1continuousAt_tau3` / `w1continuousAt_dihV_map` / `w1ab3_of_isScs` / `fullStable_of_isScsV39` / `stabAdj_of_isScsV39` / `table_shift_eq_p24` / `periodic2_left_p24` / `periodic2_mod_eq_p24` / `periodic2_right_p24` / `cond1_4_of_BBs` / `cond1_5_of_BBs` / `cond1_6_of_BBs` / `cond2_4_of_BBs` / `cond2_5_of_BBs` / `cond2_6_of_BBs` / `flatten_mem_B_SY1_4/5/6` | 各 3 | `ScsV39`/`FinVec`/`CONDITION1_SY_p4`(LocalAuto4)、`Periodic2`(LocalAuto1)、`ballAnnulus`(PackingAuto2)、`rowSy_p23`(LocalAuto23)、`BBsV39`(LocalAuto*)、`convexLocalFan_p4_of_ConvexLocalFan_p36`(未在候选表，需连带处理) |

> 这一类**全部可用**（陈述真的同），只是 `ListKit` 变成必须 import `TameLp`/`LocalAuto*`。
> 若下一批愿意放开 import 面（或另开 `ListKitSy` / `ListKitW1` 两个分册），它们是最直接的续作。

### 6.2 陈述真的不同（**绝不为合并改陈述**）—— 5 个

| 名字 | 分组情况 | 差异 |
|------|---------|------|
| `ytransMemRtrans` | 3 份 3 组 | ①`(hL) (hm) (hf : ¬ finalList)` ②加 `(haq : AqiunppSlot L hL) (hgn)` + 显式 `i` + `ytrans … i ∈ rt` ③Spine 世界（`MarkedListSpineFull` / `lYSpine` / `list (ℕ × ℕ)`）。**三个不同命题** |
| `w1continuous_dFun3` | 3 份 3 组 | 函数名不同：`dFun3_p24` / `dFun3_krnl` / `dFun3_xw6` |
| `mem_faceSet_iff` | 3 份 3 组 | 等号朝向 / binder 名 / 是否带 `[DecidableEq α]` |
| `getElemCon`（单态组）、`getLastMem`（泛型 `{α} [Inhabited α]`）、`getElemBangMap`（单态 `ℕ`） | 见 §5.2 | 陈述比已被合并的弱/强，不同命题 |
| `getElemBangMap` 的 W1n `getElemBangMap'`、`getLastMem'`/`getLastMem''` | 名字不同 | 按规则不改名 |

### 6.3 公开 API / 命名空间冲突风险，本批不动 —— 1 个

| 名字 | 情况 |
|------|------|
| `lastCat` | 2 份私有（MoreLemma2Island3:327、MoreLemma2QuotientAlt2:126）+ 1 份**公开** `Kepler.Text.TameSpine.lastCat`(TameList9:383)。该公开件被 `Reduction5Ml1W2bTiny:29,30`、`Reduction5Ml1W3a:128,129` 以**具名实参** `(u := …) (v := _)` 消费，改签名/换名即断；且 TameList9 内部另有 2 处具名调用。需与 SF/DEF-FIX 走同款评估，本批跳过 |

### 6.4 候选表误报 —— 1 个

| 名字 | 情况 |
|------|------|
| `that` | 不是声明：候选扫描把英文散文/文档里的 `that`（如 `ConformingAuto14:41` 的
`theorem that mentions it carries…`）当成定义名。本地 `LocalAuto22:70` 亦为注释行。**零声明可合并** |

---

## 7. 风险与已排除项

| 项 | 处置 |
|----|------|
| `autoImplicit` 静默抓自由变量 | `ListKit` 首行 `set_option autoImplicit false`。**实测踩中**：`cexp_sin_im` 初稿写 `(↑r) * I`，`I` 被当作隐式 binder 绑定成 `{I : ℂ}`，陈述实际变了；靠 `Complex.exp_ofReal_mul_I_im` 报类型不匹配才发现。现已写全 `Complex.I` 并用开关兜底 |
| 私有件 `Dart` / `Nat` 记法 | `ListKit` 不 import `Reduction5Base`，`List Dart` 一律写 `List (ℕ × ℕ)`（`abbrev` 展开，同一类型）；`Nat`→`ℕ` |
| `uniqFlatten` 潜在二义性 | `TameCorrFaceSet`/`TameCorrFloor` 加 `import ListKit` 后，若 `open Kepler.Text.TameSpine` 且 `TameList50` 在闭包里，裸名 `uniqFlatten` 会二义。实测两个模块均未触发（编译 PASS） |
| `LEAN_PATH` 独占解析 | 见 §0.2；`$OUT` 必须含完整 `Kepler/` olean 树 |
| 未重编的中间模块 | 本车道只删 `private` 声明（除 W1n 那 1 处），私有名不进其他模块的解析面，因此未重编的 800+ 模块 olean 不受影响；顶层 `TextCapstone` 编译通过作为整体一致性证据 |
| 主仓 | 零改动（`git -C ~/repos/kepler-conjecture-lean4 status` 干净）；全部写入只在 `/tmp/refactor-b3` |
| 禁用项 | 未跑 `lake build`、未跑 `auto_gate.sh`、未 `rm -rf` 任何 `.lake*`、未 `git commit/push/reset`、未碰 `LocalAuto35`/`PackingAuto25`/`PackingAuto22`/`LocalConcl`/`PackingAuto24`/`Hypermap`/`PackingAuto21`/`TameLp`/`TextCapstone`/`Assembly*`/docs/lakefile/Makefile |
| 并发 | 全程 ≤1 个自建 lean 进程（`nice -n 19`），编译前过 `lean RSS ≤12 GB ∧ pressure<2` 守卫（期间因外部进程占用 14.8–15.3 GB 等待 3 次） |

---

## 8. 复算入口

```
/tmp/refactor-b3-work/extract.py         # 抽取声明块 → extracted.json
/tmp/refactor-b3-work/analyze4.py        # α-归一化聚簇 → report4.json  / 打印 MERGEABLE
/tmp/refactor-b3-work/deps.py            # 簇内模块私有依赖扫描 → deps.json
/tmp/refactor-b3-work/decision_table.py  # 65 名字逐条决策表
/tmp/refactor-b3-work/edit.py            # 簇应用（删副本 + 插 import，含名集不变量自检）
/tmp/refactor-b3-work/compile.sh         # 单进程串行编译 + 内存守卫
/tmp/refactor-b3-work/invariant.py       # 三项不变量（名集差 / 全仓剩余同名 / ListKit==名单）
/tmp/refactor-b3-work/logs/*.log         # 49 个编译 log
/tmp/refactor-b3-work/probe.out          # 探针原文输出
/tmp/refactor-b3-backup/r1..r7/          # 每个被改文件的 .bak（改动前）
```

`candidates.tsv`（65 名） → 本批 UNIFIED 16 / PENDING 49。
**下一批最省事的续作**：§6.1 里 `nextEl*` 那一族（`nextElStep` / `nextElIterateMem` /
`nextElIterateGetElem` / `nextElOfNotMem*` / `nextElRotateFunc` 共 21 份副本）——只要允许
`ListKit` import `Kepler.Text.TameLp`（或另立 `ListKitNextEl.lean` 分册），它们签名与证明体
已经完全对齐、依赖也已核清。
