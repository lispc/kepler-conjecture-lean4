# DELIVERY — lane `jcajydu-j2w2`（本卷：E4a 小步 = `lastRange` + E4b 精确交班）

## E4a（本批交付）：`JcajyduAqSplit1.lean`（小步）

- **`lastRange`**（HOL `LAST_UPT` AQ23.hl:242 的 **DEF-FIX 后语义形**）：
  `(List.range' 1 (a - 1)).getLast! = a - 1`（a ≥ 2）——nd 末元指数
  sz-1 的载体；RC=0，`#print axioms = [propext, Quot.sound]` ⊆ 标准三。
- patch `patch_split1.diff` apply-check PASS；主仓零写入。
- **止损说明**：E4 全量（~380-430）在本轮上下文/轮次预算内不可完成；
  count_node_face 的 HOL 类型形存疑（HOJODCM:607 的 L 疑为**顶点表层**
  `(A list) list` 而 AQ3:438 应用在 fgraph 层——需 E4b 前先核类型，
  防止误植）。按 §7 缩小交付并精确交班。

## E4b 交班设计（已钉死，下一轮直接写）

| 件 | 陈述 | 证词骨架 |
|---|---|---|
| `nListMemDarts` | `d ∈ darts → nList L d ∈ darts` | nList = eList∘prevEl；prevEl 成员封闭（~12 行）+ GoodList.eList 对称合取 |
| `nListPowEqNodeMapPow` | `(nList L)^k d = (nodeMap)^k d`（d ∈ darts） | 归纳 + nodeMap_hypermapOfList + nListMemDarts（~25） |
| `nodeMapSymmEqFList` | `nodeMap.symm d = fList L (eList d)` | inverse_hypermap_maps.2.1 + edgeMap_hypermapOfList + faceMap_hypermapOfList（~15） |
| `nodeMapPowPredEqFList` | `nodeMap^(node.ncard-1) d = fList L (eList d)`（ncard ≥ 1） | pow_card_node_apply_self（nodeMap^ncard=id）+ 前驱=对称 + 上件（~20） |
| `countNodeFace` | sz 的 flatten-filter ↔ facesAtList 计数 | **先核类型层**（顶点表层 vs fgraph 层）；若顶点表层 → 经 vertexOfDart 折算另立（~20-30） |
| `fListInjDarts`（F_LIST_INJ, AQ23:210） | fList 在 darts 上单射 | 面等或交（orbits）+ nextEl 在 nodup 面上的单射（~30-40） |
| `prevRNotEqF`/`nextRNotEqF`（AQ1:612/:690） | r-相邻元 ≠ fList 值 | loop_list one_step 二择一 + 排除（各 ~30-40） |
| `uniqFstSplitNorm`（AQ1:1373） | f1（split.1）的 Nodup | uniqAppendBetwn 族 + mem_replace + nd-upt 计数（~110-130） |
| **f_last 核心** | `fLastSpine L split.1` | LAST new1 = nList^{sz-1} d1（lastRange+lastFlatten2+lastMap 新语义）→ d1 = eList z1（fListInj+nextLastBetwn+prev/nextRNotEqF）→ cycle 合流 = fList z1（nodeMapPowPredEqFList+eList 对合）；new1 空支走 ram1'=fList z1（~120-150） |
| `aq3Concl` 全式 | split.2 槽（已齐）+ split.1 支 | splitNormalListSpine 展开 + mem 双源（~30） |

预估 E4b ≈ 350-420 行（≤450 单文件可行）。`betwnCapPoint`（Reduction3Thm5C:66）
备用于 f_last 的窗口切点支（若需 ~10 行特化）。

---

# 前卷：DEF-FIX 消费方审计 = TameList17:93 off-by-one

## 0. 审计结论（编排者裁决输入）

**TameList17:93 的一行 DEF-FIX（`List.range' 1 (sz x.1)` → `List.range' 1 (sz x.1 - 1)`）
对全部 10 个消费者源级透明：零坏、零修。**

- 岛构造：`/tmp/jcajydu-j2w2/audit17/`（补丁副本 + 全量 symlink farm
  lib2，Mathlib/Batteries 等包根以目录级 symlink 并入 → 单根 LEAN_PATH）。
- 编译链：TameList17(修) RC=0 → 消费者逐个 RC=0：
  `TameList72` ✓、`JcajyduRed2Trans` ✓、`JcajyduAqTowerBase` ✓、
  `JcajyduAqSnd` ✓（工单四件）；**补全 grep 全树后追加六件也全 ✓**：
  `JcajyduAqTowerE2`、`JcajyduAqZIndexf`、`JcajyduAqZUnlock`、
  `TameList18`、`ChainMarkedQ`、`Reduction3Defs`。
- **零处坏因**：所有消费者对 `splitNormalListSpine` 只做**外层结构/展开**
  操作（append 形状、cons 头、mem 分解），从不吃 nd/range 的具体值——
  不需要任何 rfl 级调整，更无定理降级。
- **两侧同式核实**：补丁后 TameList17:93 ≡ `Reduction5Base:149`（W0 链侧
  版）的 nd 定义（仅语法括号差异；并排 diff 在
  `audit17/diffs/nd_side_by_side.txt`）。
- 证据：`~/c17_backup/lane_snapshots/jcajydu-j2w2/audit17/`（10 份编译
  log + TameList17_fix.diff + nd 并排）。
- 纪律：主仓零写入（审计全程只读主仓文件 + /tmp 岛编译；
  git status 零新增）；单并发 + nice -n 19。

**给编排者的一行修复**（章程用）：
```
lean/Kepler/Text/TameSpine/TameList17.lean:93
-    fun x => (List.range' 1 (sz x.1)).map fun i => (nList L)^[i] x
+    fun x => (List.range' 1 (sz x.1 - 1)).map fun i => (nList L)^[i] x
```
消费者清单（10 件，全部 OK）如上；无 UNRESOLVED。

---

# 前卷：hsnd 批 1b = **AQ 塔第 3 叶 split.2 支落地**

日期：2026-11-09 ｜ HEAD 基线：`8ea034dc`（批 1a 落库版）｜ 工作目录：`/tmp/jcajydu-j2w2/`
**本批结论：批 1b 七件全真证落定（r4 RC=0，全标准三零 sorryAx）——
`aq3Split2FLastClean`（aq3Split2FLast 的无条件形）正式落地**。

## 0. 批 1b 交付清单（`JcajyduAqSnd.lean`，259 行 + `patch_hsnd1b.diff`）

**AQ 塔第 3 叶结论**：`aq3Split2FLastClean` = `fLastSpine L split.2`
（split.2 成员在新环 r' 上的 normal_list 合取 3 义务），三槽
（hyneSupply / zMemFindFaceDarts / hsndClean）全部干净供给，
`#print axioms = [propext, Classical.choice, Quot.sound]` 零 sorryAx。
**注**：`aq3Concl` 全式仍差 split.1 支（f_last of new1.reverse ++ f1，
n_list 幂循环机，E4/E5 领土）；本叶为 split.2 支的正式落地。

| 件 | HOL 锚 | 说明 |
|---|---|---|
| `indexfBetwnLt` | 基础件（新） | 窗口位置界：`d ∈ betwn f y z → indexf y d f < indexf y z f`（indexlBetwn + sizeBetwn 两行组合） |
| `uniqAppendBetwn` | Ohcgkfu.uniq_append_betwn（Spine 形） | [z]++betwn++[y] Nodup（左结合分解 + 端点排除） |
| `inRtransSucNotRtransNewV0` | HOJODCM:107 | r' 的 r-外元素落面窗（rtransCat 分解 + A⊆r 三件） |
| `indexfInRtransSucNotRtransNew2` | AQ1:194 | 同前提 + MEM d f（窗口⊆面） |
| **`betwnNotInRtrans`** | AQ1:358 | **交错定理**：d ∈ 面窗 → d ∉ r（窗口位置界 + indexfYtransSucLp + fListPowYtransNotMem；HOL 的 PPLHULJ_v0 槽由 pplhuljV0 填齐） |
| **`hsndClean`** | AQ1:413 uniq_snd_split_norm | split.2.Nodup（r 侧 + 面侧 + 不交 + append 收口） |
| **`aq3Split2FLastClean`** | —— | **无条件形**：fLastSpine L split.2 |

**验收**：r4 RC=0；7 条 `#print axioms` 全 `[propext, Classical.choice, Quot.sound]`、零 sorryAx。`git apply --check` **PASS**。

**记账**：编译 4 轮（机械类：α 绑定 ×2、`++` 左结合 parse ×1（§0 重写）、indexfZeroEq 命名参、fListPow 方向、intro 多打一发）；行数 259 ✓ 在 250-300 预算内。面锚点约定已按提示写入头注并在本轮规避（congr 锚点零复现）。

---

# 前卷（批 1a，已落库 8ea034dc）

日期：2026-11-09 ｜ HEAD 基线：`7667d5d1`（b2+b1 落库版）｜ 工作目录：`/tmp/jcajydu-j2w2/`
**批 1a 六件全真证落定（r8 RC=0，全标准三零 sorryAx）**；
hsnd 侦察卷（`RECON_HSND.md`）为更前卷。

## 0. 批 1a 交付清单（`JcajyduAqZIndexf.lean`，399 行 + `patch_zindexf.diff`）

| 件 | HOL 锚 | 说明 |
|---|---|---|
| `fListPowEqNextElPow` | 基础件 | fList 幂 ↔ nextEl(face) 幂面轨道一致 |
| `indexfYtransEqLm` | HOJODCM.hl:224 `indexf_ytrans_eq_l_m_v0` | `indexf w (l'y) f = l'm`（E1 幂表示 + nextElnIndexf + hypM_lt_face 界） |
| `fListPowYtransNotMem` | AQ1:235 `f_list_power_ytrans_not_mem_v0` | `j < l'p → f^{j+1} y ∉ r`（l'p 极小性） |
| `indexfYtransSucLp` | AQ1:284 `indexf_ytrans_suc_lp_v0` | `indexf y z (find_face y) = l'p+1`（三分叉：等号支周回排除、大于支 §2 排除） |
| **`pplhulj3V0`** | HOJODCM:204 `PPLHULJ3_v0` | `indexf w y f < indexf w z f`——**Lean 窄路线**：`i := indexf w z f` 的 fList 幂 + hypZMemDartsOfSplit.2 精确排除区间直消 HOL 的 idxOf 三分叉/分圆除法 |
| **`pplhuljV0`** | HOJODCM:359 `PPLHULJ_v0` | 包装：y,z ∈ f ∧ 不等式 |

**验收**：r8 RC=0；6 条 `#print axioms` 全 `[propext, Classical.choice, Quot.sound]`、零 sorryAx（TameList16:1095 零消费）。`git apply --check` **PASS**。

**轮次/行数记账（诚实超支）**：编译 8 轮（全部为机械类：α 绑定/congr 锚点（本轮第三次踩：hd 是**面锚点 d 侧**成员）/推迟隐参/rw 动机/荒谬方向）——超 2 轮指令线但无"目标形需新几何定义"信号（§7 结构性止损未触发）；行数 399 超 250 目标线 ~1.6×（其中注释/头注 ~70 行）。下一批（1b）预计 ~250-300 行。

## 0b. 前卷：hsnd 前置侦察 → 止损报告

**hsnd 判定「需要新的面几何件」→ 按指令 #3 停手交侦察报告**
（`RECON_HSND.md`；b2+b1 卷见本文件后半）。

## 0. hsnd 侦察报告摘要（全文 `RECON_HSND.md`）

- 谱系 14+ 件拆解：**list 层 ≈140 行可闭（大半已有 ✓）**；**面几何层
  ≈325-400 行**（PPLHULJ3_v0/indexf_ytrans_eq_l_m/indexf_ytrans_suc_lp/
  in_rtrans_suc/indexf_in_rtrans/new2/betwn_not_in_rtrans 七件）；
  总计 **480–650 行 ≫ 250 止损线 → STOP**。
- 关键判定：① **PPLHULJ_v0 的债输入已有全部干净替身**
  （hypZMemDartsOfSplit.2 / zMemRtransClean / hqymrtx3List）——未来 hsnd
  批是债-free 批；② 交错定理 (C) 无法 list-only 绕行（含空窗分支减半法
  也只能省一个分支）；③ 勘误：E2-DELIVERY 原估"60-100 行"低估 5-8 倍。
- 建议（裁决输入）：(甲) 立独立 hsnd 批（拆
  `JcajyduAqZIndexf.lean` ~250 + `JcajyduAqSnd.lean` ~250）；或
  (乙) 先攻 AQ1/AQ5 叶（zMemRtransClean 已免债可消费），hsnd 押后。

---

# 前卷（b2+b1，已落库 7667d5d1）

日期：2026-11-09 ｜ HEAD 基线：`1ec3b2f9`（betwnRot 落库版）｜ 工作目录：`/tmp/jcajydu-j2w2/`
主仓 tracked 零改动；主仓树零写入（含未追踪）。

## 0. 交付物清单

| 件 | 路径 | 说明 |
|---|---|---|
| 模块 | `JcajyduAqZUnlock.lean`（439 行）+ `patch_zunlock.diff` | b2 三件 + b1 复刻一件 + z∈r 一件 + 干净构造一件 + hyne 供给一件 = **7 真证件**；apply-check **PASS** |
| 审计 | `logs/unlock_r1..r6_compile.log` | 6 轮编译；r6 RC=0 + 7 探针 |
| 侦察（上批） | `RECON_HQYMRTX.md` + `recon/` | 裁决依据（本批按其批准执行） |

**验收口径**：`cd lean && nice -n 19 lake env lean /tmp/jcajydu-j2w2/JcajyduAqZUnlock.lean`
→ RC=0；7 条 `#print axioms` 全 = **`[propext, Classical.choice, Quot.sound]`**
（r6 全文见 §3），零 sorryAx。

## 1. b2 节（hzface 干净桥，裁决第 1 项）

| Lean 件 | 内容 | 债 |
|---|---|---|
| `faceMapPowMemFaceDarts` | `d ∈ findFaceDarts L x → (faceMap^k) d ∈ findFaceDarts L x`（归纳：faceMap_hypermapOfList + findFaceDarts_congr_of_mem + nextEl_mem_of_mem） | 零 |
| `memFindFaceDartsOfMemFace` | `z ∈ H.face x → z ∈ findFaceDarts L x`（face = faceMap 轨道集，锚点 x ∈ darts 入参） | 零 |
| **`zMemFindFaceDarts`** | **`lZSpine ∈ findFaceDarts L (lYSpine)`**（= aq3Split2FLast 的 hzface 槽）——hypY_hypZ_mem_face + hypYL/hypZLz + face→findFaceDarts + 同面等表 congr | 零 |

参谋与实施对账：与侦察 §2.2 设计一致；实施中勘误一处——`findFaceDarts_congr_of_mem` 的 `hd` 是**面锚点（d 侧）**的 darts 成员而非 z 侧（E2 已记档的同款推迟隐参坑，此处以 hxd 直供规避）。

## 2. b1 节（hqymrtx 复刻，裁决第 2 项）

| Lean 件 | 内容 | 债 |
|---|---|---|
| **`Kepler.Text.Hypermap.hypZMemDartsOfSplit`** | hqymrtx 证明体逐行复刻（~230 行，含 loopSeparation 尾段与全部 F16/F12 分支）；入口从 `IsMarked` 换 `IsSplitCondition + SFlagged + hedge`。三处 IsMarked 消费点：① split_marked_loop → hsplit 参数；② SFlagged → hsflag 参数（markListSFlagged 标准三供给）；③ marked_dart.2 → `hH5` 由 hedge 重推导（marked_dart 同款 10 行）。**命名空间挂 Kepler.Text.Hypermap**（全部下级件按底本同名解析） | 零 |
| `splitConditionOfMarked` | 干净 IsSplitCondition 构造（MarkedListSpineFull + ¬final → IsSplitCondition；= split_marked_loop 的债-free 替身） | 零 |
| **`zMemRtransClean`** | **`lZSpine ∈ r`**（mem_ztrans_rtrans_v0 的债-free 替身）——hypZMemDartsOfSplit + hypZLz + inDartLoopOfList | 零 |
| `hyneSupply` | `lYSpine ≠ lZSpine`（hqymrtx3List 现成转发，零成本） | 零 |

**复刻忠实度记账**：证明体自 Hypermap.lean:10505-10760 逐段抄录（含
`H.hypS` 展开、`exists_pow_apply`、gluePaths/joinPaths 拼接、
loopSeparation 四个义务槽与 `on_hypZ` 收口）；仅上述三处入口替换。
悬挂命名空间（先 end TameSpine → namespace Kepler.Text.Hypermap →
end → reopen TameSpine）是为让 60+ 个 Hypermap 下级件零限定名解析
（编译实测：r2-r4 三轮命名空间/推迟隐参修正后 r5 全绿）。

## 3. `#print axioms` 探针（r6 原文）

```
'Kepler.Text.TameSpine.faceMapPowMemFaceDarts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.memFindFaceDartsOfMemFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.zMemFindFaceDarts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.Hypermap.hypZMemDartsOfSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.splitConditionOfMarked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.zMemRtransClean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.hyneSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
```

全标准三、零 sorryAx（TameList16:1095 债链零消费；olean 已由本机装
lake 池供编排者取用，路径：`lean/.lake/build/lib/lean/Kepler/Text/TameSpine/JcajyduAqZUnlock.olean`）。

## 4. E3 填槽状态（裁决第 3 项）

**`aq3Split2FLast` 三槽**：
- `hyne` ✅ **已供**（`hyneSupply`，r6 标准三）；
- `hzface` ✅ **已供**（`zMemFindFaceDarts`，r6 标准三）；
- `hsnd : split.2.Nodup` ⛔ **BLOCKED**（AGENTS §7 止损报告，不硬凑）：
  HOL 谱系 = `uniq_snd_split_norm`（AQ1.hl:413）——其证词消费
  `mem_ztrans_rtrans_v0`（✅ 本批 zMemRtransClean 已干净化）+ 
  `z_not_eq_ytrans_v0`（✅ hqymrtx3List 干净）+ `uniq_append_betwn`
  （Ohcgkfu，零命中）+ **`PPLHULJ_v0`（零命中）** + AQ1 内部
  `indexf_in_rtrans_suc_not_rtrans_new_v0`/`betwn_not_in_rtrans`
  （零命中）+ `mem_find_face_imp_faces_eq`/`uniq_betwn`（在册）。
  **核心难点 = 面∩r 交错定理**：`betwn f y z` 的元素若同属 r，则必落在
  `betwn r z y` 内（PPLHULJ 内容）——非纯 list 事实，估 ~200 行新证
  （PPLHULJ_v0 移植 ~60 + AQ1 两内部件 ~80 + 组装 ~60）。建议独立批，
  前置 = PPLHULJ.hl（268 行）侦察。
- ⇒ **aq3Split2FLast 收口推迟**：三缺一，待 hsnd 批。

## 5. 交班

1. **hsnd 批**（唯一剩余）：PPLHULJ.hl 侦察 → uniq_snd_split_norm 谱系
   移植 → aq3Split2FLast 收口（两槽已就位，接线 5 行）。
2. **eq 三件**（eqLastNext/nextElBetwnSame/eqMemNextElLast）：设计+勘误
   已定（前 DELIVERY §3-2，位置公式锚定 `(i+1)%len`）。
3. b1 的 `zMemRtransClean` 可即刻替换下游 AQ 叶对 `mem_ztrans_rtrans_v0`
   的债消费（AQ1/AQ2/AQ5 线）。

## 6. 纪律自查

- 主仓 tracked 零改动；主仓树零写入（git status 仅他车道遗留件）✓
- 编译：vm_stat 闸 + `nice -n 19` 单文件严格串行（本轮多次跨并发窗口
  等待）；无 lake build/auto_gate ✓；日志均 <50MB ✓
- 零 sorry/admit/native_decide/axiom；7 探针全标准三零 sorryAx ✓
- 单文件 439 行 ≤450 ✓（超限时已按指令预留拆 b2/b1 方案，未触发）
