# DELIVERY — ml2-marked：HOL `marked_translate`（tame_list.hl:10100–10144）链层移植

- **车道**：`ml2-marked`（more_lemma2 尾部；`QRDYXYJ_list` 装配前置 1/3）
- **仓库 / 基线**：`~/repos/kepler-conjecture-lean4`，HEAD `4d64d1a2`
- **工作区**：`/tmp/ml2-marked/`；**主仓 tracked 零改动**（`git status --porcelain` 仅有一条与本车道无关的既有未跟踪件 `lean/Kepler/Text/Reduction3Thm9D.lean`，未触碰）
- **落库件**：`lean/Kepler/Text/ChainMarkedTranslate.lean`（新文件，368 行；patch 368 insertions）
- **patch**：`patch_marked_translate.diff`（仓库根相对，带 `lean/` 前缀；`git apply --check` OK）

## §0 结论

HOL 结论**八合取中 6 条真证落地**（① ② ④ ⑤ ⑦ ⑧），**③ `hyp'q = l'q` 与 ⑥ `is_marked` 判 BLOCKED**，
唯一阻塞点 = 上游 `TameSpine.markedListIsNodeNondegenerate`（TameList16:1095，body :1108–1109
**在案 sorry**）。本车道**不写假 `IsMarked`、不改陈述、不删合取**；两合取挂账，待该支真证落库后
接到 `markedTranslateCleanPart` 即得 HOL 原形（零改写）。

验收式（file 尾 `#print axioms`，实交输出见 §4）：

```
hypMLmChain / hypYLChain / hypPLpChain / hypZLzChain /
isSplitConditionOfMarkedList / markedTranslateCleanPart
= [propext, Classical.choice, Quot.sound]   ×6（零 sorryAx）
```

## §1 普查（15 行）

1. HOL `marked_translate` 逐字八合取：`hyp'm/hyp'p/hyp'q/hyp'y/hyp'z = l'm/l'p/l'q/l'y/l'z`、
   `is_marked`、`~(loop_of_list r IN final_loops)`、`is_split_condition`（原文抄在文件头 1–14 行）。
2. `markedList`（`ChainListsL2.lean:118`，9 合取逐字）✓ 就位；核心 7 合取 ↔ `MarkedListSpine` 桥已落（`3a11c2e1`）。
3. `normalList` / `findList` / `sList` / `flagList` / `sFlagList` / `loopList`（ChainListsL1/L2）✓。
4. `loopOfList` / `loopFamilyOfList`（`ChainMarkedQ.lean:73/:77`，`3d015703`）✓——本件载体。
5. `lm` / `ly` / `lp` / `lz`（`Reduction5Base.lean:121–135`，`minNum`=epsilon 口径）✓。
6. `hypM` / `hypP` / `hypY` / `hypZ`（`Hypermap.lean:9953/10343/10045/10394`）✓。
7. `is_split_condition` ↦ `Hypermap.IsSplitCondition`（:9916）✓；链层 `splitConditionList` **无独立载体**，
   以 `splitConditionListSpine`（TameList12:125）+ `markedList` 核心桥直取（结论已折回链层）。
8. `hypQ`（:10842）✓ 定义在，但带 `IsMarked`/`¬finalLoops` 证明参；链层 `l'q` 载体 = `markedQ`
   （ChainMarkedQ 交付 `logs/blocked_markedq_body.lean`）→ 需 `IsMarked`。
9. `IsMarked`（:10359）✓ 定义在；其第 6 合取 = `(quotientHypermap hnf).NodeNondegenerate`。
10. `TameSpine.markedListIsNodeNondegenerate`（TameList16:1095）✗ **`#print axioms` 含 `sorryAx`**（§4）。
11. `TameSpine.hypMLm/hypPLp/hypYL/hypZLz`、`markListSplitConditionList`、`splitConditionListSplit`、
    `ChainBridge.markedListCore_iff_markedListSpine`、`ChainMarkedQ.notFinalList_not_mem_finalLoops`
    —— **全部 `[propext, Classical.choice, Quot.sound]`**（§4 probe）。
12. 对照件 `TameList17.markedTranslate`（:274，public）✓ 可读结构；按路线 A 只读不 import 其谓词。
13. 链层 `lm` 与 Spine `lMSpine` 的 junk 分叉：`minNum`(epsilon) vs `sInf` 在**空集**上不同 ⇒ 桥须带非空前提。
14. `lm` 集非空可由 `~final_list` + `next_el r d = f_list L d` + `d ∈ r` + `r.Nodup` 反证（本文件 §0 `lmSetNonempty`）。
15. ⇒ **判定：① ② ④ ⑤ ⑦ ⑧ 可做（本 patch）；③ ⑥ BLOCKED（同源上游 sorry，不许自造）。**

## §2 件表（6 公开 + 7 私有；零 axiom/sorry/admit/native_decide）

| # | 件 | 类型 | 陈述（精简） | 公理 |
|---|----|------|-------------|------|
| 1 | `hypMLmChain` | public | `hyp'm = l'm`（链层 `Reduction5.lm`） | 标准三 |
| 2 | `hypYLChain` | public | `hyp'y = l'y` | 标准三 |
| 3 | `hypPLpChain` | public | `hyp'p = l'p`（链层 `Reduction5.lp`） | 标准三 |
| 4 | `hypZLzChain` | public | `hyp'z = l'z` | 标准三 |
| 5 | `isSplitConditionOfMarkedList` | public | `is_split_condition (hypermap_of_list L) (loop_family_of_list N) (loop_of_list r) d` | 标准三 |
| 6 | `markedTranslateCleanPart` | public | ① ② ④ ⑤ ⑦ ⑧ 六合取聚合 | 标准三 |
| 7 | `minNumSpec` | private | `minNum` 最小元规格（`Reduction5.lean:65` 同证重推导） | — |
| 8 | `minNumEqMinNumSpine` | private | 非空集上 `minNum = minNumSpine` | — |
| 9 | `lmSetNonempty` | private | `lm` 极小集非空（反证：`indexfN` 轨道定位 + `~final_list`） | — |
| 10 | `lmEqLMSpine` | private | `lm = lMSpine`（带非空前提） | — |
| 11 | `lyEqLYSpine` | private | `ly = lYSpine`（`lm` 换元） | — |
| 12 | `markedListCoreOfMarked` | private | `markedList` 核心 7 合取 → `MarkedListSpine`（零 `sList` 槽） | — |
| 13 | `markedListSplitOfMarked` | private | `markedList + ~final_list → splitConditionListSpine` | — |
| 14 | `lpSetNonempty` | private | `lp` 集非空（`hypP_spec` 取到支 + `dartsOfFamily`/faceMap 幂桥） | — |
| 15 | `lpEqLPSpine` | private | `lp = lPSpine` | — |
| 16 | `lzEqLZSpine` | private | `lz = lZSpine` | — |

## §3 锚表（HOL → Lean）

| HOL（tame_list.hl / tame_defs2.hl） | Lean 件 | 状态 |
|---|---|---|
| `marked_translate` :10100–10144 合取 ① | `hypMLmChain`（← `hyp_m_l_m` :8624 + `l'm` tame_defs2:440） | ✓ |
| 合取 ② | `hypPLpChain`（← `hyp_p_l_p` :8844 + `l'p` :448） | ✓ |
| 合取 ③ | `hyp'q = l'q`（`l'q` tame_defs2:455 = `hyp'q` 回引） | **BLOCKED** |
| 合取 ④ | `hypYLChain`（← `hyp_y_l_y` :8727 + `l'y` :445） | ✓ |
| 合取 ⑤ | `hypZLzChain`（← `hyp_z_l_z` :8884 + `l'z` :452） | ✓ |
| 合取 ⑥ | `is_marked`（`marked_list_marked` :9905） | **BLOCKED** |
| 合取 ⑦ | `ChainMarkedQ.notFinalList_not_mem_finalLoops`（← `final_loops_list_iff` :10050） | ✓（既有） |
| 合取 ⑧ | `isSplitConditionOfMarkedList`（← `split_condition_list_split` :8396） | ✓ |

## §4 验收（岛协议，RC=0，单并发）

```
cd <repo>/lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  && nice -n 19 lake env lean -o .lake/build/lib/lean/Kepler/Text/ChainMarkedTranslate.olean \
     Kepler/Text/ChainMarkedTranslate.lean
```

- 实测 **4.32 s wall / RC=0**，零 error / 零 warning；`vm_stat`：free 699,051 pages（16 KiB/page）、
  active 624,833、inactive 695,673（`logs/compile.log`）。
- olean 已**装池**：`lean/.lake/build/lib/lean/Kepler/Text/ChainMarkedTranslate.olean`（136,704 B，
  2026-11-09 20:12），并留副本 `build/Kepler/Text/ChainMarkedTranslate.olean`。
- **olean 回灌实测**：源码从主仓撤出后，`cd /tmp/ml2-marked && LEAN_PATH=<pkg>:…:build`
  跑 `audit.lean`，import 命中 olean，RC=0（`logs/audit.log`）。

`#print axioms` 实交（file 尾锚，编译即执行）：

```
'…hypMLmChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'…hypYLChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'…hypPLpChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'…hypZLzChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'…isSplitConditionOfMarkedList' depends on axioms: [propext, Classical.choice, Quot.sound]
'…markedTranslateCleanPart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

阻塞点机器证据（`logs/probe_blocker.log`；`probe_blocker.lean`）：

```
'Kepler.Text.TameSpine.markedListIsNodeNondegenerate' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.markedListMarked'              depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.hypMLm / hypYL / hypPLp / hypZLz …' = [propext, Classical.choice, Quot.sound]  （全部干净）
```

## §5 DIFFERS（载体差，交编排者）

1. **`hgn`/`hunL` 显式入参**：`hgn : GoodListNodesTl L hL`（HOL `good_list_nodes L`）与
   `hunL : ∀ l ∈ L, l.Nodup`（HOL `all uniq L`）。HOL 在证明内部由 `marked_list` +
   `simple_hypermap_all_uniq` 取得 `all uniq L`；Lean 侧同一路径会引入 Spine 装配件，故与
   `TameList17.markedTranslate` 同款显式化。**`all uniq L` 不可由 `GoodList L` 推出**
   （后者只给 `(L.map listPairs).flatten` Nodup，GoodListDefs:38/:72）。
2. **`l'm` 族口径**：链层取 `Reduction5.lm/ly/lp/lz`（`minNum` = `Classical.epsilon`），
   **非** Spine `lMSpine/lYSpine/lPSpine/lZSpine`（`Nat.sInf`）。两口径在**空集上 junk 不同**，
   故 §0 的全部 minNum↔minNumSpine 桥带显式非空前提：`lm` 侧由 `~final_list` 供，
   `lp` 侧由 `hypP_spec` 取到支供。**这是本件最容易踩错的地方**：直接 `rfl`/`congr` 化两口径
   在 junk 支是假命题。
3. **证明路线**：链层谓词 → Spine 装配定理（`markedListCore_iff_markedListSpine` →
   `markListSplitConditionList` → `hypMLm/hypPLp/hypYL/hypZLz` → `splitConditionListSplit`）
   → minNum 桥折回链载体。**公开陈述零 Spine 谓词**（结论/前提只用链层名 + `ChainMarkedQ` 载体）；
   Spine 仅出现在证明内部（import 闭包：`ChainMarkedQ → ChainBridgeParts → TameList13 → TameList12`，
   `TameList13` 已在案被 ChainBridgeParts 使用，非新增依赖面）。
4. **链层 `split_condition_list` 无独立载体**（tame_defs2.hl:673）：本件不新造重复定义，
   以 `splitConditionListSpine` + `markedList` 核心桥直取，结论 ⑧ 折回链层 `IsSplitCondition`。
5. **`l'q` 未定义**：链层 `l'q` 载体 `markedQ` 需 `IsMarked`（即 BLOCKED-⑥），本件不落地，
   以免造出「带 sorry 的 def」。消费方 `QRDYXYJ_list` 按 Spine `TameList17.qrdyxyjList` 先例
   （`hmk`/`hl` 显式参数）不依赖它。

## §6 雷区

1. **`ly`/`lp` 名字遮蔽**：`Kepler.Text.ly`（SphereKit:156，`ℝ → ℝ`）在父命名空间
   `Kepler.Text` 自动可见，`ly` 解析到它而非 `Reduction5.ly`；`lp` 与 Mathlib `_root_.lp`
   冲突。本文件全部写作 `Reduction5.ly` / `Reduction5.lp`（`lm`/`lz` 无冲突但也统一）。
2. **`minNum_spec` 不在 import 闭包**：它在 `Kepler.Text.Reduction5` 模块（`Reduction5.lean:65`），
   而闭包只有 `Reduction5Base`。私有重推导 `minNumSpec`（8 行，与原件同证）。
3. **`Function.iterate_succ_apply` 方向**：它给 `f^[n.succ] x = f^[n] (f x)`；要
   `f^[n+1] x = f (f^[n] x)` 须用 `iterate_succ_apply'`（TameList12 两种混用，抄错会 type mismatch）。
4. **`dartsOfFamilyLoopFamilyOfList` 的集合形**：结论是 `dartsOfFamily NF = {x | x ∈ N.flatten}`
   （set-builder），在 goal 里是裸 `∈ N.flatten`，`rw` 找不到模式；须先 `rw [… ] at h` 再 `simpa`。
5. **`markedList` 的 9 合取取位**：`hm.1, hm.2.1, hm.2.2.1, …, hm.2.2.2.2.2.2.1`；
   与 `MarkedListSpineFull` 的 3 段嵌套（`hm.1.2.2…`）**不同**，照抄 Spine 证体会取错。
6. **`Exact` 失败会伪装成 sorryAx**：`lpSetNonempty` 首轮 `exact ⟨_, hpf⟩` 不通过时，
   编译器给该声明填 `sorryAx`，下游 `#print axioms` 立刻显示 `sorryAx`（并非真依赖）。
   判读 axioms 前先确认 RC=0 / 零 error。

## §7 未了清单

| 项 | 判据 | 解锁条件 |
|---|---|---|
| 合取 ③ `hyp'q = l'q` | 链层 `l'q` 载体 `markedQ` 需 `IsMarked` | 同下 |
| 合取 ⑥ `is_marked` | `IsMarked` 第 6 合取 = `quotientHypermap.NodeNondegenerate`；唯一在案实现 `TameList16:1095` 为 `sorryAx`；HOL 原路经 `dart_of_card_node`（:8043–:8221，未移植，2-strike 记档于 TameList16:1091–1094） | `markedListIsNodeNondegenerate` 真证落库 → 在 `markedTranslateCleanPart` 上加两合取（③ 用 `markedQ` + `hypQLq` 式 rfl，⑥ 用 `markedListMarked`），零改写 |

**给编排者的可选项**（本车道**未**落地，避免擅自改陈述）：若 `QRDYXYJ_list` 之外的消费点需要
「八合取一次取齐」，可加一条 `IsMarked`/`¬finalLoops` 显式参数的参数化形
（同 `TameList17.markedTranslate` 的 `hnf` + `qrdyxyjList` 的 `hmk`/`hl` 先例，约 20 行）。
该形**严格弱于** HOL 原陈述（多两个前提），按 AGENTS §2 需 SF 通道或编排者裁决，故只作提议。

## §8 行数 / patch 记账

- `lean/Kepler/Text/ChainMarkedTranslate.lean` = **368 行**：注释 116、空行 27、**代码/证明 226**。
- 预算对账：件估 ~150 行，实交代码 226 行（超 200 止损提示线，**未超 450 硬上限**）。
  超出的主要来源：§0 的 minNum 桥（4 件，~55 行，junk 分叉不可省）+ 四桥各自的核心桥/非空前提取位。
  **若要拆两 patch**，自然切分点：**A** = §0 + `hypMLmChain` + `hypYLChain`（自足，~150 行）；
  **B** = `hypPLpChain` + `hypZLzChain` + §2 + §3（import A，~180 行）。两半共用 §0，拆则 B 需多一行 import。
- patch 与 commit 关系：一个 patch = 一个新文件（单件），`git apply --check` 通过。

## §9 复跑

```
# 编译（岛协议，单并发）
cd ~/repos/kepler-conjecture-lean4/lean \
  && export LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  && nice -n 19 lake env lean -o .lake/build/lib/lean/Kepler/Text/ChainMarkedTranslate.olean \
     Kepler/Text/ChainMarkedTranslate.lean

# 审计（oleans 回灌；源码撤出后仍可跑）
cd /tmp/ml2-marked \
  && export LEAN_PATH="$(cd ~/repos/kepler-conjecture-lean4/lean && lake env printenv LEAN_PATH):/tmp/ml2-marked/build" \
  && nice -n 19 lean audit.lean

# 阻塞点证据
cd ~/repos/kepler-conjecture-lean4/lean \
  && export LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  && nice -n 19 lake env lean /tmp/ml2-marked/probe_blocker.lean
```

## §10 交付物清单

```
~/c17_backup/lane_snapshots/ml2-marked/
├── patch_marked_translate.diff          # 368 insertions，带 lean/ 前缀
├── DELIVERY.md                          # 本文件
├── ChainMarkedTranslate.lean            # 草案全文（与 patch 一致）
├── audit.lean                           # olean 回灌 + 陈述形状 + 公理锚
├── build/Kepler/Text/ChainMarkedTranslate.olean   # 135 KiB
└── logs/
    ├── compile.log                      # 岛编译 RC=0（4.32 s）+ vm_stat
    ├── audit.log                        # olean 回灌 RC=0 + 6/6 标准三
    └── probe_blocker.log                # 阻塞点 sorryAx + 依赖面全干净
```

---

# 续：`card_atoms_of_loop` 链层批次（2026-11-09，follow-up）

## 附-§0 结论

**可做，已落**。`lean/Kepler/Text/ChainCardAtoms.lean`（92 行，1 件），岛编译 **RC=0 / 4.26 s**（首跑 4.43 s，同源同物），
`#print axioms` = `[propext, Classical.choice, Quot.sound]`；oleans 回灌审计 RC=0。
不需要新机器：链层版 = 两桥换元 ∘ Spine `cardAtomsOfLoop`。

## 附-§1 普查（HOL 载体 → 树内件，就位表）

| HOL（tame_list.hl:10243） | Spine 件 | 链层对应 | 桥 / 结论 |
|---|---|---|---|
| `atoms_of_loop` | `Hypermap.atomsOfLoop`（:9?） | **同一** | 零桥（`Dart`=`ℕ×ℕ` abbrev，`Loop` 同型） |
| `CARD (set_of_list (parts L r))` | `setOfListSpine`+`toFinset`/`ncard` | 不需要 | 全在 Spine 证体内部 |
| `parts` | `partsSpine` | `Reduction5.parts` | `ChainBridge.parts_eq_partsSpine`（已落；`[propext, Quot.sound]`） |
| `normal_list` | `NormalListSpine` | `ChainLists.normalList` | `ChainBridge.normalList_iff_normalListSpine`（已落，标准三） |
| `loop_of_list` | `loopOfListSpine` | `ChainMarkedQ.loopOfList` | 定义即同（defeq） |
| `sizel` | `length` | `length` | 链层口径（批 12 记账） |
| `is_edge_nondegenerate` | `EdgeNondegenerate` | **同一** | 零桥 |
| `all uniq L` | `∀ l ∈ L, l.Nodup` | **同一** | 显式入参（同 Spine 先例） |

判据核验（`logs/probe_card.log`）：`TameSpine.cardAtomsOfLoop` 实测
`[propext, Classical.choice, Quot.sound]`（**不吃** TameList16:1109 sorry）；
`Hypermap.atomsOfLoop` `/` `parts_eq_partsSpine` 更弱（`[propext, Quot.sound]`）。
⇒ 不属于「上游锁」也不属于「闭包过脏」，故按令落地而非报 BLOCKED。

## 附-§2 落件

| 件 | 陈述 | 公理 |
|---|---|---|
| `cardAtomsOfLoopChain` | `(atomsOfLoop (loopOfList r)).ncard = (parts L r).length`（前提：`normalList L hL N`、`EdgeNondegenerate`、`hunL`、`r ∈ N`；`hgn` 保留不用） | 标准三 |

DIFFERS：`_hgn` 保留不使用（Spine `_hgn` 同）；`hunL` 显式（HOL `all uniq L`）；
`sizel`↦`length`；证明路线 = 链谓词 → 两桥 → Spine 件（公开陈述零 Spine 谓词）。

## 附-§3 勘误（改缺口表，两条，均有机器证据）

1. **`marked_conclusion` 不吃上游 sorry**。`#print axioms Kepler.Text.TameSpine.markedConclusion`
   = `[propext, Classical.choice, Quot.sound]`（实测，`logs/probe_card.log`）。其**家**是
   TameList16，但 TameList16:1109 的 sorry 在**另一个声明**里，不在它的依赖面。
   ⇒ 台账「`marked_conclusion`（上游锁）」**作废**；链层可做，估 ~40 行 + 链层
   `split_condition_list` 定义/桥 ~25 行。另：**组装不需要它**——Spine `qrdyxyjList`
   自己用 `markListSplitConditionList` 取 `hsc`，不调 `markedConclusion`。
2. **`lemmaParameters` 不是定义层缺件**。HOL `lemmaParameters`
   （`hypermap/hypermap.hl:12217`）是 `prove` 出来的**定理**，不是定义；Lean 正本 =
   `Kepler.Text.Hypermap.parameters`（Hypermap.lean:10858），章别名 =
   `HypermapConcl.QRDYXYJ`（HypermapConcl.lean:21）。`#print axioms` = 标准三（实测）。
   ⇒ 台账「`lemmaParameters` 全树 0（定义层缺件）」**作废**。

## 附-§4 `QRDYXYJ_list` 最终缺口表

**结论：链层组装已无上游锁**；剩余全是「组装批次」内的可做工作（估 ~110–160 行）。

| 前置 | 状态 | 锚 / 说明 |
|---|---|---|
| 链层 Loop 载体 `loopOfList`/`loopFamilyOfList` | ✓ | `3d015703`（ChainMarkedQ:73/:77） |
| `markedList` 9 合取 + 核心/全量桥 | ✓ | ChainListsL2:118 + `3a11c2e1`（ChainBridge） |
| ① `hyp'm=l'm` / ② `hyp'p=l'p` / ④ `hyp'y=l'y` / ⑤ `hyp'z=l'z` | ✓ | `2c0a6429`（本 lane） |
| ⑧ `is_split_condition` | ✓ | `2c0a6429` |
| ⑦ `¬(loop ∈ final_loops)` | ✓ | `3d015703`（ChainMarkedQ） |
| **`card_atoms_of_loop`** | ✓ | **本批** `cardAtomsOfLoopChain` |
| **`lemmaParameters`** | ✓ **既有** | `Hypermap.parameters` + `HypermapConcl.QRDYXYJ`（勘误-2） |
| `marked_conclusion` | ○ 可做未做 | 组装**不需要**；勘误-1 |
| `marked_translate` ③⑥ | ✗ 上游锁（TameList16:1109） | 组装**不需要**（Spine 先例取 `hmk`/`hl` 显式参） |

组装批次的具体待办（下批工单可直接抄）：

1. `hsc : splitConditionListSpine` ← `markListSplitConditionList` 需先做 `markedList` 核心桥。
   **注意**：`ChainMarkedTranslate.markedListCoreOfMarked` / `markedListSplitOfMarked` 目前是
   **private** ⇒ 或下一 patch 升 public（推荐，2 行改动），或在组装件重推导（各 ~4 行）。
2. `hxd : x ∈ listOfDarts L` ← `splitConditionListOfDarts hsc`（Spine 件，公开）。
3. `hyD : lYSpine … ∈ listOfDarts L` ← `memLYDart L hL hsc`（公开）。
4. `hzD : lZSpine … ∈ listOfDarts L` ← `memLZDart`（TameList18:111，要
   `MarkedListSpineFull`）⇒ **必须带 `hs : sList L r x = sListSpine L r x` 槽**
   （既有 DIFFERS，ChainBridgeParts:13 已记档）。
5. 链 `lz` ↔ `lZSpine` 等价：`ChainMarkedTranslate.lzEqLZSpine` 是 **private**
   ⇒ 升 public 或在组装件重推（~10 行）。
6. 两条 FST 反证：`memHypermapOfListNode`（TameList7:243，公开）+ `node_eq_of_mem` ≈ 25 行。
7. 结论改写：`Hypermap.parameters` 五合取 × 四桥改写 + `cardAtomsOfLoopChain`
   换 `(parts L r).length` ≈ 30 行。

## 附-§5 增量交付物

```
patch_cardatoms.diff              # 93 insertions（带 lean/ 前缀，git apply --check OK）
ChainCardAtoms.lean               # 92 行，1 件
audit_card.lean                   # olean 回灌 + 陈述形状 + 公理锚
build/Kepler/Text/ChainCardAtoms.olean
logs/compile_card.log             # RC=0 / 4.26 s + vm_stat
logs/audit_card.log               # RC=0 / 标准三
logs/probe_card.log               # 普查机器证据（含 marked_conclusion / parameters 勘误）
```

主仓 tracked 零改动（`git status --porcelain` 仅既有未跟踪件 `lean/Kepler/Text/Reduction3Thm9D.lean`）；
`ChainCardAtoms.lean` 源码已从主仓撤出，oleans 已装池
`lean/.lake/build/lib/lean/Kepler/Text/ChainCardAtoms.olean`。

---

# 续-2：`QRDYXYJ_list` 链层组装（2026-11-10）

## 续-§0 结论

**已落**：`lean/Kepler/Text/ChainQRDYXYJ.lean`（113 行：代码 59 / 注释 47 / 空 8，1 件
`qRDYXYJListChain`）+ `ChainMarkedTranslate.lean` 可见性上调（**7 insertions / 2 deletions**，
无陈述改动）。

- 岛编译 **RC=0**：`ChainMarkedTranslate` 4.24 s（6/6 探针仍标准三）、`ChainQRDYXYJ` **4.40 s**；
  `#print axioms qRDYXYJListChain` = `[propext, Classical.choice, Quot.sound]`。
- oleans 回灌审计（源码撤出主仓后 import 命中 .lake olean）RC=0。
- 零 axiom/sorry/admit/native_decide；注释深度 0；无字面「连字符紧跟斜杠」。

## 续-§1 与 Spine `qrdyxyjList` 逐槽对照

| HOL `QRDYXYJ_list` 槽（tame_list.hl:10307） | Spine `TameList17.qrdyxyjList`（:274） | 本件 `qRDYXYJListChain` |
|---|---|---|
| `good_list L` | `hL : GoodList L` | 同 |
| `good_list_nodes L` | `hgn : GoodListNodesTl L hL` | 同 |
| `marked_list L N r x` | `hm : MarkedListSpineFull hL N r x` | `hm : markedList L hL N r x`（链层） |
| `~(final_list L r)` | `hf : ¬finalListSpine L r` | `hf : ¬finalList L r`（链层） |
| —（`lemmaParameters` 的证明参） | `{hnf : IsNormalFamily (loopFamilyOfListSpine N)}` | `{hnf : IsNormalFamily (loopFamilyOfList N)}` |
| —（`is_marked` 证明参） | `(hmk : IsMarked … (loopOfListSpine r) x)` | `(hmk : IsMarked … (loopOfList r) x)`（载体 defeq） |
| —（`¬final_loops` 证明参） | `(hl : loopOfListSpine r ∉ finalLoops …)` | `(hl : loopOfList r ∉ finalLoops …)` |
| `l'm L r x` | `lMSpine L r x` | `Reduction5.lm L r x` |
| `l'q L N r x` | `lQSpine L hL hnf hmk hl`（`:= hypQ hmk hl`，rfl） | `hypQ hmk hl`（**直接**；HOL `l'q` 定义即 `hyp'q` 回引，tame_defs2.hl:455） |
| `sizel (parts L r)` | `(partsSpine L r).length` | `(parts L r).length` |
| `SUC (l'm L r x)` | `lMSpine L r x + 1` | `Reduction5.lm L r x + 1` |
| `l'y L r x` | `lYSpine L r x` | `Reduction5.ly L r x` |
| `l'z L N r x` | `lZSpine L N r x` | `Reduction5.lz L N r x` |
| `FST` | `.1` | `.1` |
| `~(a = b)` | `≠` | `≠` |

证明内核对照（同构，三条替换）：

| Spine 步骤 | 本件 |
|---|---|
| `Hypermap.parameters` 五合取 | 同（`Hypermap.parameters (hypermapOfList L hL) hmk hl`） |
| `hypMLm/hypPLp/hypYL/hypZLz` 改写 | `hypMLmChain/hypPLpChain/hypYLChain/hypZLzChain`（链载体） |
| `cardAtomsOfLoop`（`partsSpine`） | `cardAtomsOfLoopChain`（`parts`，`75bc538a`） |
| `hxd := splitConditionListOfDarts hsc` | 同 |
| `hyD := memLYDart hL hsc` | `memFListPower L hL hxd`（`ly` 展开直达） |
| `hzD := memLZDart L hL hgn hunL hm hf`（要 `MarkedListSpineFull`） | `memFListPower L hL hyD`（`lz` 展开直达）⇒ **免 `hs` 槽** |
| 两条 `memHypermapOfListNode` + `node_eq_of_mem` 反证 | 逐字同 |

## 续-§2 完整 DIFFERS（相对 HOL 原陈述）

1. **链层 `l'` 族口径**：`l'm/l'y/l'p/l'z` = `Reduction5.lm/ly/lp/lz`（`minNum` = Classical.epsilon），
   非 Spine `lMSpine` 族（`Nat.sInf`）。空集 junk 支不同，故四个 hyp 桥带非空前提
   （`2c0a6429` 文件头已记档；`lm` 侧由 `~final_list` 反证，`lp` 侧由 `hypP_spec` 取到支）。
2. **`l'q` 载体**：HOL `l'q` 是 `new_specification` 的 Skolem 函数（无证明参）；Lean
   `Hypermap.hypQ` 带 `IsMarked`/`¬finalLoops` 两个证明参 ⇒ 结论写作 `hypQ hmk hl`，
   `hmk`/`hl` 显式入参（**与 Spine `lQSpine` 同款折算**，Spine 多一层 rfl 别名，本件省掉）。
3. **`hnf`/`hmk`/`hl` 三个显式前提**：HOL 由 `marked_list` + `marked_conclusion` +
   `marked_list_marked` 在证明内部产生；链层 `markedList → IsMarked` 受上游
   `TameList16:1109` sorry 阻塞（`2c0a6429` ③⑥），故按 `TameList17.qrdyxyjList` 先例
   显式化。**语义零收窄的说明**：HOL 消费点（`QRDYXYJ_list`）本就持有 `is_marked` +
   `¬final_loops`（前者由 `marked_list_marked` 立即得到），故本件的有效内容与 HOL 同。
4. **`hgn`/`hunL` 显式**：HOL `good_list_nodes L` / `all uniq L`。`all uniq L` 不可由
   `GoodList L` 推出（GoodListDefs:38/:72），与 `TameList17/18` 同款。
5. **无 `hs : sList = sListSpine`**：比预定方案**少一个前提**（见续-§3-2）。
6. `sizel` ↦ `List.length`；`SUC n` ↦ `n + 1`；`FST` ↦ `.1`。

## 续-§3 与批准的三条隐性前提对账

1. **三个 private 升 public：批准 3，实升 2**。
   - `markedListSplitOfMarked`：组装直接调用 ✓ 升。
   - `markedListCoreOfMarked`：前者的证体依赖兼未来链层 `markedConclusion` 之用 ✓ 升。
   - `lzEqLZSpine`：**实测组装不需要**——`lz` 的 dart 成员性由 `memFListPower` 直达
     （`lz = (fList)^[lp+1] (ly)`，`ly ∈ darts` 归纳），故**未**上调（少一份公开 API；
     后续 z 侧若要用，一行即可升）。只改可见性、零陈述改动，文件头已记 FOR-ASSEMBLY ⑤。
2. **`hs : sList = sListSpine` 槽：不需要（实测）**。Spine 侧走 `memLZDart`（要
   `MarkedListSpineFull`，含 sFlagList ⇒ 要 `sList` 槽）；本件绕开该路线，陈述比 Spine
   少一个前提。**这比原计划更强**，与 HOL 原陈述更近。
3. **`split_condition_list` 定义：复用 Spine `markListSplitConditionList` 可行**（类型
   `MarkedListSpine → ¬finalListSpine → splitConditionListSpine`，链层 `hsc` 由
   `markedListSplitOfMarked` 取得）⇒ **未新建链层定义，不触发 DEF-FIX**，符合「优先复用」令。

## 续-§4 验证（实交）

```
# 岛编译（单并发，nice -n 19；logs/compile_q.log）
ChainMarkedTranslate.lean  4.24 s  RC=0  6/6 探针仍 [propext, Classical.choice, Quot.sound]
ChainQRDYXYJ.lean          4.40 s  RC=0
  '…ChainQRDYXYJ.qRDYXYJListChain' depends on axioms: [propext, Classical.choice, Quot.sound]
vm_stat: free 722,745 pages (16 KiB/page), active 598,566, inactive 697,057

# oleans 回灌（源码撤出主仓后；logs/audit_q.log）
cd /tmp/ml2-marked && LEAN_PATH=<pkg>:… && nice -n 19 lean audit_q.lean   RC=0
```

注：`.lake` 中 `ChainMarkedTranslate.olean` / `ChainQRDYXYJ.olean` 是按 **patch 后**源码编的
（含 public 名）；patch 应用后源比 olean 新，Lean 会自动重编，无陈旧风险。

## 续-§5 **more_lemma2 最终封盘表**

| 账目 | 状态 |
|---|---|
| **37 岛件** | **36 已落 / 1 上游锁** |
| `QRDYXYJ_list`（tame_list.hl:10307） | ✓ **本批** `qRDYXYJListChain` |
| `ChainMarkedQ`（`markedQ` + `markedListIsMarked`） | ✗ **真上游锁** `TameList16:1095/1109 markedListIsNodeNondegenerate`（在案 sorry；HOL 原路 `dart_of_card_node` :8043–:8221 未移植，2-strike 记档） |
| `marked_translate` ③⑥ | ✗ **同一上游锁**（不阻塞组装；解锁后 ~40 行接进 `markedTranslateCleanPart`） |
| 定义层缺件 | **0**（`lemmaParameters` = `Hypermap.parameters`，勘误已采信；`split_condition_list` 复用 Spine 件，未自立定义） |
| J2 锁（非本岛，独立记） | M0a 11 件（陈述级 `transform_assumption_v2 L`）、M0f #37 AQIUNPP 3 件、M1（indexf 界链）、M2（`prev_core_x` 族等） |

**上游锁的唯一分支**：`markedListIsNodeNondegenerate` 的 **ql 侧 node 非退化支**
（quotient hypermap 的 `NodeNondegenerate`，需 HOL `dart_of_card_node` 章）。解锁后：
- `ChainMarkedQ.markedQ` + `markedListIsMarked`（零改写稿在 `ChainMarkedQ` 交付
  `logs/blocked_markedq_body.lean`）；
- `marked_translate` ③⑥（接进 `markedTranslateCleanPart` 即得 HOL 八合取原形）；
- `ChainMarkedQ` 桥②③ 恢复完整 ⇒ more_lemma2 **37/37**。

## 续-§6 增量交付物

```
patch_qrdyxyj.diff        # 2 files changed, 120 insertions(+), 2 deletions(-)（带 lean/ 前缀）
ChainQRDYXYJ.lean         # 113 行，1 件
audit_q.lean              # olean 回灌 + 陈述形状 + 公理锚
build/Kepler/Text/ChainQRDYXYJ.olean
build/Kepler/Text/ChainMarkedTranslate.olean   # public 版（patch 后）
logs/compile_q.log        # 两条编译 + timing + vm_stat
logs/audit_q.log          # 回灌 RC=0 + 标准三
```

主仓 tracked 零改动（`git status --porcelain` 仅既有未跟踪件 `lean/Kepler/Text/Reduction3Thm9D.lean`）；
`ChainQRDYXYJ.lean` 源码已撤出，`ChainMarkedTranslate.lean` 已 `git checkout` 回 HEAD。

---

# 续-3：`ChainMarkedQ` 解锁批（2026-11-10）

## 续-3-§0 结论

**解锁判据已满足并落地**：`967ebbb5` 真证替换 `TameList16:1109` 的 sorry 后，
`ChainMarkedQ` 补齐 3 件（桥② + `markedQ` + 八合取 `markedTranslate`），全部标准三。
**more_lemma2 最终封盘 37/37 成立**（详见续-3-§4）。

- 岛编译 RC=0：`ChainMarkedQ` **4.34 s**（4/4 探针标准三）、`ChainMarkedTranslate` **4.54 s**
  （7/7 探针标准三，含新 `markedTranslate`）。
- oleans 回灌审计（`/tmp` 根只留 olean、源码移走）RC=0，三条新件 axioms = 标准三。
- 两文件仅工作区临时放入做岛编译；交付前已 `git checkout` 回 HEAD，
  `git status`（tracked）零改动、`git diff` 空。

## 续-3-§1 件表

| # | 文件 | 件 | 类型 | 公理 |
|---|---|---|---|---|
| 1 | ChainMarkedQ | `markedListIsMarked` | public theorem（桥②） | 标准三 |
| 2 | ChainMarkedQ | `markedQ` | `noncomputable def`（`l'q` 链层载体） | 标准三 |
| 3 | ChainMarkedTranslate | `markedTranslate` | public theorem（HOL 八合取原形） | 标准三 |
| 4 | ChainMarkedTranslate | `hypQProofIrrel` | **private**（hypQ 证明参无关性，为 ③ 供值） | — |

陈述逐字（oleans 回灌实交，`logs/audit_mq.log`）：

```
markedListIsMarked (L) (hL) (hgn) (hunL) {N r x}
  (hM : markedList L hL N r x) (hs : sList L r x = sListSpine L r x) :
  ∀ hnf, (hypermapOfList L hL).IsMarked (loopFamilyOfList N) hnf (loopOfList r) x

markedQ (L) (hL) (hgn) (hunL) {N r x} (hM) (hNF : ¬finalList L r) (hs) : ℕ
  := (hypermapOfList L hL).hypQ (markedListIsMarked … (normalListIsNormalFamily …)) (notFinalList_not_mem_finalLoops …)

markedTranslate (L) (hL) (hgn) (hunL) {N r d} (hm) (hf) (hs) :
  hypM = lm ∧ hypP = lp ∧ (∀ hnf hmk hl, hypQ hmk hl = markedQ …) ∧
  hypY = ly ∧ hypZ = lz ∧ (∀ hnf, IsMarked … hnf …) ∧
  loopOfList r ∉ finalLoops … ∧ IsSplitCondition …
```

## 续-3-§2 章程口径对账（`chain-params-defs` §3.1）

- 章程 §3.1 的目标形 `markedQ (L) (hL) (N) (r) (x) (hM) (hNF)` 用 `⟨…, …⟩` 占位三桥；
  实际三桥各需额外前提：`normalListIsNormalFamily` 需 `hgn`+`hres`（`hres` 由 `hM.1` 取）、
  `markedListIsMarked` 需 `hgn`/`hunL`/`hs`、`notFinalList_not_mem_finalLoops` 需 `hM`。
  ⇒ 落地形比章程多 **`hgn`/`hunL`/`hs`** 三参（与 `logs/blocked_markedq_body.lean` 零改写稿一致）。
  这是**载体前提**的显式化，不是语义收窄：调用方持有 `hgn`/`hunL`（HOL `good_list_nodes`/`all uniq L`）
  且 `hs` 是既有 DIFFERS 槽（`sList` 的 `lm` vs `lMSpine` 口径差，`ChainBridgeParts:13` 记档）。
- 头部状态块由「BLOCKED（上游 sorryAx）」改为「已解锁（`967ebbb5`）」，并写入实测 axioms
  输出；旧 BLOCKED 记档以「历史对照」一行保留（不删证据）。

## 续-3-§3 验证（实交）

```
# 编译（logs/compile_mq.log）
ChainMarkedQ.lean          4.34 s  RC=0
  markedListIsMarked / markedQ            = [propext, Classical.choice, Quot.sound]
ChainMarkedTranslate.lean  4.54 s  RC=0
  hypMLmChain / hypYLChain / hypPLpChain / hypZLzChain /
  isSplitConditionOfMarkedList / markedTranslateCleanPart /
  markedTranslate                          = [propext, Classical.choice, Quot.sound] ×7
vm_stat: free 148,768 pages (16 KiB/page), active 665,080, inactive 1,295,407

# olean 回灌（/tmp 根只留 olean；logs/audit_mq.log）
cd /tmp/ml2-marked && LEAN_PATH=<pkg> && nice -n 19 lean audit_mq.lean   RC=0
  markedListIsMarked / markedQ / markedTranslate = 标准三 ×3
```

注：`.lake` 已回灌至 **HEAD 状态**（避免未打补丁的树里出现含 public 新名的 olean）；
patch 版 olean 在交付 `build/Kepler/Text/`（`ChainMarkedQ` 60,192 B / `ChainMarkedTranslate` 185,632 B），
应用 patch 后由闸门重编即可装池。

## 续-3-§4 **more_lemma2 最终封盘 37/37**

| 账目 | 状态 |
|---|---|
| **37 岛件** | **37 已落 / 0 缺** ✓ |
| `ChainMarkedQ`（`markedQ` + `markedListIsMarked`） | ✓ **本批**（原唯一上游锁，`967ebbb5` 解锁） |
| `QRDYXYJ_list`（:10307） | ✓ `d5d1d41f`（`qRDYXYJListChain`） |
| `marked_translate` 八合取 | ✓ **本批全落**（`markedTranslate`；③ 经 `markedQ` + 证明参无关性，⑥ 经 `markedListIsMarked`） |
| 定义层缺件 | **0** |
| J2 锁（非本岛，独立记） | M0a 11 件（陈述级 `transform_assumption_v2 L`）、M0f #37 AQIUNPP 3 件、M1、M2 |

**封盘口径**：37/37 指 more_lemma2 岛清单（含 `QRDYXYJ_list`/`ChainMarkedQ`）全部落地；
残留的口径差只有已批准的三处 DIFFERS：① 链层 `l'` 族 `minNum` 口径（带非空前提的
`minNum = minNumSpine` 桥）；② `IsMarked`/`¬finalLoops`/`hnf` 显式证明参（HOL Skolem
函数折算）；③ `hs : sList = sListSpine` 槽（`ChainBridgeParts:13`）。均非新债。
J2 锁与 more_lemma2 岛无交集，不计入 37。

## 续-3-§5 增量交付物

```
patch_chainmarkedq.diff   # 2 files changed, 128 insertions(+), 41 deletions(-)（带 lean/ 前缀）
ChainMarkedQ.lean         # patch 后全文（141 行）
ChainMarkedTranslate.lean # patch 后全文（426 行）
audit_mq.lean             # olean 回灌 + 三件陈述形状 + 公理锚
logs/compile_mq.log       # 两文件编译 + timing + vm_stat
logs/audit_mq.log         # 回灌 RC=0 + 标准三 ×3
build/Kepler/Text/{ChainMarkedQ,ChainMarkedTranslate}.olean   # patch 后版本
```

主仓 tracked 零改动；`git status --porcelain` 的未跟踪件属其他车道（`JcajyduAqLeaf10.lean`），未触碰；
`patch_chainmarkedq.diff` `git apply --check` 通过。
