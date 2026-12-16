# DELIVERY — jcajydu-aq7（AQ 塔第 7 叶：AQ7）

> 车道：`jcajydu-aq7`。工作目录 `/tmp/jcajydu-aq7/`，产物本目录。
> 基线：`48b2fcf0`（2026-11-09 21:5x 实测；本车道主仓 tracked 零改动）。
> 唯一验收语言：`#print axioms`（本节全部输出为机器实测，非转述）。

## 0. 一句话

**AQ7 真证落地：1 个新文件 / 158 行 / 2 条声明**（主证 `aq7` + 计数核 helper
`aq7_notMemBetweenYZ`），岛协议 RC=0、error 0、warning 0；两条
`#print axioms` 均 = `[propext, Classical.choice, Quot.sound]`（**零 sorryAx**）。
`patch.diff` 已在基线 `48b2fcf0` 上 `git apply --check` PASS。

## 1. 交付物

| 文件 | 说明 |
|---|---|
| `patch_aq7.diff` | 新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf7.lean`（158 行，1 file changed, +158） |
| `JcajyduAqLeaf7.lean.src` | 源文件快照（sha256 `1ee462d56a6c06c7b7b49ba0deb7fd5ddd48977a17fe9b429d5767296a1e08a5`） |
| `logs/compile_v2.log` | 岛协议编译 + 文件尾探针（RC=0，4.01 s，峰值 RSS 6.05 GB） |
| `logs/probe_aq7.log` | 15 条 `#print axioms` 独立复核（债 + 上游 + 本叶） |
| `ProbeAq7.lean` / `ProbeCheck.lean` | 复核探针源（`#check` 签名证据） |

## 2. 验收证据（全部编排者可复跑）

### 2.1 岛协议单文件编译

```
cd lean && export LEAN_PATH="$(lake env printenv LEAN_PATH)" \
  && nice -n 19 lake env lean -R /tmp/jcajydu-aq7 \
     -o /tmp/jcajydu-aq7/build/Kepler/Text/TameSpine/JcajyduAqLeaf7.olean \
     /tmp/jcajydu-aq7/Kepler/Text/TameSpine/JcajyduAqLeaf7.lean
```

- **RC=0**；`grep -c error` = **0**；warning = **0**（`logs/compile_v2.log`）。
- 4.01 s / 峰值 RSS 6,051,741,696 B（`/usr/bin/time -l`）。
- 编译前 `ps aux | grep 'lake env lean'` 计数 = 0（串行纪律，无并发）。

### 2.2 文件尾 `#print axioms`（每件一条，编译即执行）

```
'Kepler.Text.TameSpine.aq7_notMemBetweenYZ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.TameSpine.aq7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.3 债复核探针（任务 §2 要求，15/15 标准三）

`logs/probe_aq7.log` 逐行实测，全部 `[propext, Classical.choice, Quot.sound]`、
零 `sorryAx`：

- **债根三件（续529 曾记带 sorryAx）**：`hqymrtx1List` /
  `markedListIsNodeNondegenerate` / `markedListMarked`（另加 `markedTranslate`）——**均已干净**，
  与 `967ebbb5` 的结论一致，AQ7 不再被 `TameList16:1109` 阻塞。
- **z 侧干净件**：`zMemRtransClean` / `hyneSupply` / `zMemFindFaceDarts`。
- **上游结构件**：`rtransCat`。
- **AQ7 三 helper（AQ10-a2 批 26314655 落库，本叶零重落）**：
  `aq10_indexfYtransEqLm1`（AQ7.hl:39）/ `aq10_indexfConstLe`（AQ7.hl:128）/
  `aq10_indexfYLeZInR0`（AQ7.hl:181）；另 `aq10_nextMarkMemRTrans`。
- **同塔对照**：`aq6`；**本叶两件**：`aq7_notMemBetweenYZ` / `aq7`。

### 2.4 签名与陈述冻结

`#check @Kepler.Text.TameSpine.aq7`（`ProbeCheck.lean` 实测）：

```
Kepler.Text.TameSpine.aq7 : ∀ (L : Kepler.Graphs.fgraph ℕ) (hL : Kepler.Assembly.GoodList L),
  Kepler.Text.TameSpine.aq7Concl L hL
```

`#print Kepler.Text.TameSpine.aq7Concl` 输出与 `JcajyduAqTowerBase.lean:270` 逐字同形
（`... → x ∈ Kepler.Text.TameSpine.rtransSpine L N r x 1`）——**槽 def 零改动**，
本文件只新增声明、不触碰任何既有文件。

### 2.5 patch

```
cd ~/repos/kepler-conjecture-lean4 && git apply --check /tmp/jcajydu-aq7/patch.diff
=> PASS
git apply --stat => lean/Kepler/Text/TameSpine/JcajyduAqLeaf7.lean | 158 ++++++++++++++++
```

### 2.6 文件卫生

- 禁词（声明级）：`axiom` / `sorry` / `admit` / `native_decide` **零声明**；
  注释中仅纪律句提及（与 TowerBase/TameList17/Leaf10 等已落库文件同例）。
- 块注释深度：max = **1**，final = **0**；无注释体内字面 `-/`（扫描 6 个
  `-/` 全为 6 个注释块的合法收尾）。
- `set_option autoImplicit false` / `maxHeartbeats 2000000`。

## 3. 证明结构（AQ7.hl:206-:275 的 Lean 对应）

1. **final 支**：`rtransId` ⇒ 目标退化为 `x ∈ r`（marked_list 合取 4）；
2. **¬final 支**：`rtransCat`（JcajyduRed2Trans:171，已落库）把一步 rtrans 展开为
   `(([z] ++ betwn r z y) ++ [y]) ++ betwn f y z`，其中 `y = l'y`、`z = l'z`、
   `f = find_face y`；
3. 对三元组 `(z, x, y)` 用 `betwnCases`（TameList3:1167）：`x = z` / `x = y` /
   `x ∈ betwn r z y` / `x ∈ betwn r y z` 四支；**前三支直接落在 f2 段内**；
4. 第四支由 `aq7_notMemBetweenYZ` 排除——即 HOL :259-:275 的 indexf 计数矛盾
   （`indexfBetwn` + `indexfAddBetwn` 得 `0 < i(x,z)`；`aq10_indexfYLeZInR0` +
   `indexfAddLeft` + `indexfAddRight` 得 `i(w,x) < i(w,z)`；`indexfPrev` 给
   `i(w,x) = |r| - 1`，`indexfLtSizel` 给 `i(w,z) < |r|`，`omega` 收口）。

**口径勘误（相对工单估工）**：工单估 200–350 行（按「主证 + 5–10 helper」）。本轮实测
**158 行**，原因是 **AQ7.hl 的三个 helper（:39/:128/:181）已由 AQ10-a2 批
（`26314655`）作为共享上游落库**，本叶按工单 §2「先扫这批，别重复造」直接消费，
**零重复定义**。故本叶净体积 = 主证 + 1 个计数核 helper。这是同一依赖序下的
实际最小交付，不是省略。

## 4. 依赖审计

- **零新增公理 / 零新增定义**（文件内只有 2 条 `theorem`）。
- **零陈述改动**：未触碰 `JcajyduAqTowerBase.lean` / `TameList*` / `Jcajydu*` 任何既有文件。
- **零 `native_decide`**。
- **无假桩**：全部下游件（`rtransCat` / `zMemRtransClean` / `hyneSupply` /
  `aq10_*`）均标准三，探针实测见 §2.3。
- **命中判据**：任务 §2 的「`indexfConstLe` 是 AQ10-a2 的活」已兑现——该件
  **已在库**（`aq10_indexfConstLe`，`26314655`），本叶不重落、无撞车。

## 5. 机器状态

- `JcajyduAqLeaf7.olean` 已按 §4 岛协议装池：
  `lean/.lake/build/lib/lean/Kepler/Text/TameSpine/JcajyduAqLeaf7.olean`。
- 主仓 tracked 零改动（`git status --short` 仅见他车道的 untracked
  `lean/Kepler/Text/LocalFanNkezbfcAlt2.lean`，**非本车道产物**，未触碰）。
- 基线 HEAD 在本轮观察到 `89e7ad47 → 37081b5c → 48b2fcf0` 前进（编排者连续落库
  其它车道）；本车道 patch 在 `48b2fcf0` 上 `git apply --check` PASS，且新增文件
  与其它车道零路径交集。

## 6. 剩余缺口

- **AQ7：0**（陈述冻结、真证、标准三）。
- AQ 塔真证进度：**4/13**（`aq2` / `aq3` / `aq6` / 本叶 `aq7`）。
  与 `docs/priority-queue.md` §0.3 的对表建议（编排者执行）：
  AQ7 行 `待派` → **✅ `aq7`（JcajyduAqLeaf7:121，+`aq7_notMemBetweenYZ`:75，共 158 行）**；真证进度 3/13 → 4/13。
- 未做（明确不做）：不加 `aq7_` 前缀的 helper 别名（会与 `aq10_*` 重复）；
  不动 `aqNConcl` 槽；不重跑 `lake build` / `auto_gate.sh`（编排者职责）。

---

## 附：AQ12 开工清单轮（2026-11-09 晚，只读侦察）

AQ7 落库（`99829eea`，编排者独立复验通过）后，本车道按令对 **AQ12 叶**做了只读侦察，
交付 **`AQ12_MANIFEST.md`**（本目录）：
- 分段结构：67 helper + 主证 444，四段 F1/F2/F3/主证 = 1,470/1,398/736/444 HOL 行；
- 依赖实测：正探针 **138 条 `#check` RC=0**、负探针 **42 条 → 40 条零命中**；
- AQ13 共享面：AQ13 直接引用 10 个 AQ12 helper + `exists_contour_combinatoric`
  （单向依赖，AQ12 先落）；另 4 个 helper 被 more_lemma1/more_lemma2/reduction3/
  betwn_core* 消费 ⇒ 建议中立公开命名；
- 估工 **≈4,730–7,460 Lean 行（MED ≈5,800）/ 13 波**；第一波 = decls 0–8（370 HOL，
  8 新 helper + `mapBetwn` 复用），止损边界 = `eq_last_next` 单列 W1a；
- 硬闸门：**已大幅解除**——侦察末段 HEAD 推进到 `cc6de785`（AQ1 收口，塔 6/13）；
  本轮机器实测（`ProbeAQ12_aq1derived.lean`，RC=0，三件标准三）：`uniq_fst_split_norm`、
  `uniq_snd_split_norm`、`AQ_normal_list` 弱化投影 **均可由 `aq1` 3–5 行导出**；
  仅剩 `FST_EQ_NEXT/PREV_ZTRANS_v0` 两件（~80 行）+ AQ8/AQ9/AQ56 小件。

**本轮零证明、零 patch、主仓零写入**（探针在 `/tmp/jcajydu-aq7/`，快照见本目录）。

---

## W1a 交付（AQ12 叶，`eq_last_next`）

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12A.lean`（**169 行**）：
  1 个公开定理 `aqs_eq_last_next` + 6 个 private helper
  （`aqs_modSuccMod` / `aqs_memNextElIterate` / `aqs_idxOfNextElIterate` /
  `aqs_idxOfGetLast` / `aqs_getElem_congr_idx` / `aqs_getElem_eq_walk`）。
  HOL 锚 AQ12.hl:39-:159（121 HOL 行 → 0.9× 折算内，符合清单 120–180 估）。
- **命名**：按指令用**中立前缀 `aqs_`**（`eq_last_next` 经 `betwn_cap_point` 被
  reduction3.hl / J2 下游消费）。
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.22 s，峰值 RSS 6.05 GB）；
  `#print axioms aqs_eq_last_next` = `[propext, Classical.choice, Quot.sound]`（零 sorryAx）；
  禁词仅头注纪律句；comment-depth max 1 / final 0；patch 在 `c432af6a` 上 `git apply --check` PASS。
- **证明路线（Lean 自定，非 HOL 逐行）**：`List.Subperm.antisymm` 得 `s.Perm r` →
  `getLast` 对齐 → 从 LAST 起的后继迭代两边相同（`aqs_memNextElIterate` + `hnext`）→
  行走引理 `s[i] = (nextEl s)^[i+1] LAST`（`idxOfNextElMod` + `idxOf LAST = n-1`
  + `getElem_idxOf`）→ `List.ext_getElem`（k = i+1，(n-1)+(i+1) ≡ i mod n）收口。
  HOL 的 8 支 `TL r = []` 情形分析在 Lean 侧不需要。
- **说明**：已落库的 `mapBetwn`（JcajyduBetwnMap:72）实际未消费本件（走 betwnTakeDrop
  路线）；本件首个真实消费者是 W3 的 `betwn_cap_point`（decl 26）。
- **依赖最小化**：最终 import 仅 `TameLp` + `JcajyduBetwnBase` + `TameList5`
  （初稿曾 import `JcajyduAqLeaf10` 借 `aq10_memNextElIterate`，已改 universe-多态
  同证重推导 `aqs_memNextElIterate` 并删除该跨叶依赖）。
- 源文件 sha256：`f435ad7924043bf8701b2c407457c942c6a9b7303be8e2cfaebfd8acc52ac962`（169 行，v3 终版）。
- **开工前负探针复跑**：HEAD `0c01b9ee` 时仍 **40/40 零命中**（AQ1/AQ10 收口未减少——
  `uniq_fst/snd_split_norm` 等属派生件而非声明，与清单 §3.2 的 3–5 行导出结论一致）。

---

## W1b 交付（AQ12 叶，decls 1–8）

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12B.lean`（**210 行**）：
  **8 个公开定理**（`aqs_idxOfMap` / `aqs_indexfMap` / `aqs_lastParts` /
  `aqs_memMapBetwn` / `aqs_lastMapBetwn` / `aqs_hdMapBetwn` /
  `aqs_nextElMapBetwn` / `aqs_fstHdMapBetwn`），0 private。
  HOL 锚 AQ12.hl:160-:408（249 HOL 行）。
- **重大口径兑现（路线勘误）**：HOL 里 `map_betwn`（decl 7）是**最后**证的、依赖
  mem/last/hd/next_el 四件 + `eq_last_next` 装配；本树 `mapBetwn`
  （JcajyduBetwnMap:72）已用 `betwnTakeDrop` 路线直接给出**列表相等**，故
  **decls 3–6 均为 `rw [mapBetwn]` 一行推论**，`decl 7` 直接复用不重落。
  W1b 的真实新内容只剩：dec l 1（`LAST_parts`）+ decl 2（`indexf_map`，附
  `indexl_map` 形 `aqs_idxOfMap`）+ decl 8（`FST_HD_MAP_betwn`）。
  清单估 249 HOL → 实测 210 行（含 70 行头注），**省掉约 2/3**。
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.09 s，峰值 RSS 6.05 GB）；
  **8/8 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）；
  禁词仅头注纪律句；comment-depth max 1 / final 0；
  patch 在 `1e548552` 上 `git apply --check` PASS（1 file changed, +210）。
- **命名（编排者纪律）**：全部 `aqs_` 中立前缀。经 HOL 全树扫描确认下游消费者：
  `LAST_parts` → **AQ13.hl**；`FST_HD_MAP_betwn` → **betwn_core0_z_y /
  betwn_corek_z_x / more_lemma1**（`map_betwn` 同三处，但已以公开 `mapBetwn` 在库）。
- **开工前负探针复跑（纪律）**：HEAD `f1f78dd1` 时 40/40 仍 Unknown，但**发现探针
  导入闭包过窄**——AQ8 W0（`f5ef798b`）的 `memPartsImp`/`sndMemRtran1` 等
  已在树（`namespace Kepler.Text.TameSpine`），只因 `ProbeAQ12_neg.lean` 未 import
  `JcajyduAqLeaf8W0` 而误报 Unknown。**清单 §2.2 的「零命中」口径应改为
  「在最小导入闭包下未解析」**；已在本轮记录，后续负探针须按最新叶文件建闭包
  （骑 AGENTS §7.1 #7：`#check` 前先保证 import 闭包完整）。
- **源文件 sha256**：`ddbc6a14b8a934eb46751484900dff308883dc993b69520e215927e3e8c4c66e`。

---

## W2-i 交付（AQ12 叶，decls 9–15 + 桥件）

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12C.lean`（**306 行**），
  **12 个公开定理 + 1 个 private**（`pairwiseDisjointOfMemNodup`）。HOL 锚 AQ12.hl:409-:611。
  - 桥件 5 件：`aqs_headMem` / `aqs_getLastMem` / `aqs_sizel0NotNil` /
    **`aqs_indexfIndexlHd`**（HOL OHCGKFU:28）/ **`aqs_idxOfGetLast`**（HOL tame_list:5605）
  - decls 9–15 七件：`aqs_nextEqPowerBetwn2list` / `aqs_indexfEqPowerBetwn2list` /
    `aqs_uniqFlattenBetwn` / `aqs_nextPowerFlattenEq` / `aqs_sizelLeIndexfNotMem` /
    `aqs_sizelMemLeFlatten` / `aqs_indexfHdLastSizelFlatten`
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.18 s，峰值 RSS 6.07 GB）；
  **12/12 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx；
  其中 `aqs_headMem`/`aqs_sizel0NotNil` 零公理，`aqs_getLastMem` 仅 propext）；
  禁词仅头注；comment-depth max 1 / final 0；
  patch 在 `1edbb59a` 上 `git apply --check` PASS（1 file changed, +306）。
- **路线勘误（省一件）**：decl 11 `uniq_flatten_betwn` 的 HOL 走 `Aq1.all_uniq_flatten`
  （该件仍零命中）；本树 core 的 `List.nodup_flatten ↔ 逐项 Nodup ∧ Pairwise Disjoint`
  更强，直接用它 + `uniqSublistUnique` 收口 ⇒ **`all_uniq_flatten` 不需要移植**
  （清单 §2.2 #4 可从 W2 前置里划掉，估省 ~25 行）。
- **载体说明**：decls 9/10 保持 HOL 泛型 α；decls 11–15 固定在 `List (ℕ × ℕ)`
  （与 `nextElFlattenUnlast`/`uniqFlatten` 既有载体一致），已在头注记账。
- **负探针（完整导入闭包，新纪律首跑）**：`ProbeAQ12_neg2.lean` 导入全部已落叶文件
  （Leaf1/1B–1F/7/8W0/10/10C-D-F-G/Snd/Split1B–G/ZUnlock/ZIndexf/TowerBase/TowerE2 等）
  → 40 条原零命中中 **5 条已解析**（`memPartsImp`/`sndMemRtran1`/`nextCatBetwnSame`/
  `indexfEqInParts`/`flattenRev` 系 AQ8 W0 的落库件）；W2 专项桥件 4 条中
  `nextElFlattenUnlast`/`indexfFlatten`/`uniqFlatten` 已在库，`indexfIndexlHd`/`idxOfLast`/
  `sizel0NotNil` 由本批落地。**完整闭包口径确认为真阴性 35 条。**
- **源文件 sha256**：`95ddc964507deb195d30977308d768599e2dcde88a63d0d5053ff6f3ff320c68`。

### W2 拆分状态
W2-i（decls 9–15，203 HOL → 306 行）已交；**W2-ii（decls 16–21，254 HOL）待放行**：
`indexf_split_flatten`(52) / `indexf_split_LAST_flatten`(51) /
`sizel_le_indexf_not_mem_last`(47) / `indexf_split_flatten_right`(61) /
`mem_mem_flatten`(8) / `indexf_split_HD_flatten`(35)。
依赖已齐（`indexfFlatten`/`nextElFlattenLast`/`nextElFlattenUnlast` 在库 + 本批 12 件）。

---

## W2-ii 交付（AQ12 叶，decls 16–21）——W2 收口

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12D.lean`（**312 行**），
  **7 个公开定理**，0 private。HOL 锚 AQ12.hl:612-:865（254 HOL 行）。
  - `aqs_idxOfHead`（`idxOf head! = 0`，`indexf_flatten` 的界桥）
  - **`aqs_memMemFlatten`（decl 20）**：查重后确认**无既有覆盖**（无 `memMemFlatten`/
    `memFlatten` 类声明，负探针亦无）→ 按 2 行 `List.mem_flatten` 落地
  - `aqs_indexfSplitFlatten`（decl 16）/ `aqs_sizelLeIndexfNotMemLast`（decl 18）/
    `aqs_indexfSplitLastFlatten`（decl 17）/ `aqs_indexfSplitFlattenRight`（decl 19）/
    `aqs_indexfSplitHdFlatten`（decl 21）
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.15 s，峰值 RSS 6.09 GB）；
  **7/7 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx；
  `aqs_memMemFlatten` 仅 `[propext, Quot.sound]`）；禁词仅头注；
  comment-depth max 1 / final 0；patch 在 `068c8486` 上 `git apply --check` PASS（+312）。
- **路线勘误（省一处 HOL 迂回）**：decl 18 的 HOL 反支挂了一串
  `next_power_flatten_eq` + `MEM_POWER_NEXT_EL` + `mem_imp_not_nil`；实测该支
  **直接矛盾**：`indexf_add_right`（H,z,L）把 `I(H,z,F)` 压到 `≤ |v|-1`，
  与 decl 13 的 `|v| ≤ I(H,z,F)` 冲突 ⇒ Lean 版 6 行收口，不需要那串 walk 论证。
  已在文件头注与本节记账。
- **W2 全段收口**：F1-b（decls 9–21）三批合计 **306 + 312 = 618 行 / 19 件**
  （W2-i 12 公开 + 1 private，W2-ii 7 公开）；HOL 457 行 → 618 行（含 140 行头注）。
- **源文件 sha256**：`9d688381957d38d19821407aa6042a133fea424ec3172a4d5bfb32e108ca7e3c`。

### W2 收口后的 AQ12 进度
- F1-a（decls 0–8）：W1a（`aqs_eq_last_next`）+ W1b（8 件）已落库；
- F1-b（decls 9–21）：W2-i + W2-ii 已交；
- **F1 剩余：decls 22–33（W3 275 HOL + W4 368 HOL）**，按 DAG 待 W1/W2 后放行。

---

## W3a 交付（AQ12 叶，decls 22–25）+ **W1a 接驳结论**

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12E.lean`（**271 行**），
  **7 个公开定理**，0 private。HOL 锚 AQ12.hl:866-:986（121 HOL 行）。
  - 三辅件：`aqs_getLastAppend`（`getLast!` 拼接律）/ `aqs_headAppend`（`head!` 拼接律）/
    **`aqs_lastBetwnEqPrev`**（`(betwn r y z).getLast! = prev_el r z`，= `next_last_betwn`+`prev_next_id` 合成）
  - decls 22–25：`aqs_betwnCatPointMem`（成员 iff）/ `aqs_betwnCatPointSizel`（长度）/
    `aqs_uniqBetwnCatPoint`（Nodup）/ `aqs_betwnCatPointLast`（LAST 相等）
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.12 s）；
  **7/7 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx；
  `aqs_getLastAppend`/`aqs_headAppend` 仅 propext）；禁词仅头注；comment-depth max 1 / final 0；
  patch 在 `094febd4` 上 `git apply --check` PASS（+271）。

### ★ W1a 接驳结论（编排者验收点）
- **类型级接驳已验证**：`ProbeAQ12W3Hookup.lean` 把 `betwn_cap_point`（decl 26）的四个前提
  （同成员 / RHS Nodup / LHS Nodup / 逐点后继 / LAST）全作为变量，直接调用
  `aqs_eq_last_next hndR hndL hmem hnext hlast` —— **RC=0**。签名完全接得上。
- **decls 22–25 已经把 decl 26 的四个前提中的三个变成成品**：
  `aqs_eq_last_next` 的 `hmem` ← `aqs_betwnCatPointMem`；`hndR` ← `aqs_uniqBetwnCatPoint`；
  `hlast` ← `aqs_betwnCatPointLast`；`hndL` ← 在库 `uniqBetwn`。
  **W3b 只剩 `hnext`（逐点后继）一处新证明**。
- **路线候选（W3b 二选一，请编排者知悉）**：
  (A) HOL 原路：`nextElCat1/2/Last1/Last2` 的 6–8 支 case split（消费 `aqs_eq_last_next`）；
  (B) `betwnTakeDrop` 纯算术：把三段都写成 take/drop，用「在某个位置切开 Nodup 表」的
      恒等式（`take (a+1+b) X = take a X ++ [X[a]] ++ take b (drop (a+1) X)`）直接得列表相等，
      **不消费 `aqs_eq_last_next`**（会使其成为无生产消费者，类似 `mapBetwn` 的情况）。
  倾向 (B)（更短、无 fence-post 风险）；若编排者要求必须兑现 W1a 的生产消费，则走 (A)。

### W3 进度
- W3a（decls 22–25）已交；
- **W3b = decl 26 `betwn_cap_point`（154 HOL）**：装配入口已就绪（三前提成品 + 接驳探针 RC=0），
  只剩 `hnext`（+ 可能的 `aqs_hdBetwn`/`nextElMemBetwn` 辅件）。**W4 = decls 27–33（368 HOL）** 在后。
- **源文件 sha256**：`dfde53528983eec2a979d2b76805845dd3df9da4a28f1aa101a97cfe674c3693`。

---

## W3b 交付（AQ12 叶，decl 26 `betwn_cap_point`）—— 走路线 (B)

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12F.lean`（**216 行**），
  **3 个公开定理**，0 private（2 条 splice 引理 + capstone）。HOL 锚 AQ12.hl:987-:1140（154 HOL 行）。
  - `aqs_takeSplit3`（区间 splice）：`X.take (a+1+b) = X.take a ++ [X[a]] ++ List.take b (X.drop (a+1))`
  - `aqs_takeSplitCons`（整表 splice）：`X = X.take a ++ [X[a]] ++ X.drop (a+1)`
  - **`aqs_betwnCapPoint`**：`between r v v1 = (between r v l ++ [l]) ++ between r l v1`
    （公开件；消费方 = AQ12 主链 / **reduction3.hl（J2 下游）**）
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.32 s，峰值 RSS 6.10 GB）；
  **3/3 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）；
  禁词仅头注；comment-depth max 1 / final 0；patch 在 `7052c245` 上 `git apply --check` PASS（+216）。

### 路线 (B) 实现（按编排者拍板）
- 用 `betwnTakeDrop` 把三段写成 take/drop；位置关系 `iv < il < iv1` 等由
  `indexfBetwnEq` + `indexfCond` 算术（`omega`）给出；三情形（`iv<iv1` / `iv1<iv≤il` / `iv1<iv, il<iv`）
  各用一条 splice 引理收口。**未做任何 `next_el` case split**（HOL 的 6–8 支情形全部绕开）。
- 副产品：`aqs_idxOfInj`（Nodup 表上 `idxOf` 同位置 ⇒ 同元素，proof-free `getElem?` 实现）
  与 `aqs_getElem_congr`（依赖索引搬运）为 per-file private，未外露。

### ★ W1a 状态（按编排者裁定记档）
- **`aqs_eq_last_next` 仍无生产消费者**——与 `mapBetwn` 同状态（零债务、标准三、保留供后续
  AQ13/J2 需要时消费）。**未为此另造消费点**（编排者明令）。
- 类型级接驳已由 W3a 的 `ProbeAQ12W3Hookup.lean`（RC=0）验证，信号保留在库。

### W3 全段收口 & 进度
- W3a（decls 22–25，271 行）+ W3b（decl 26，216 行）= **487 行 / 10 件**；HOL 275 行。
- **F1 进度：decls 0–26 全部落地**（W1a/W1b/W2-i/W2-ii/W3a/W3b 六批，合计 1,386 行）。
- **下一步 W4 = decls 27–33（368 HOL）**：`indexf_sizel_betwn_flatten`(74) /
  `mem_flatten_betwn_sym`(125) / `mem_flatten_betwn_sym_case`(47) / contour 四件(122)。
- **源文件 sha256**：`d69e0db2488b93d7085c6dfac8d6c000ab84affd84c1301f04f52c950cd53e8d`。

---

## W4a 交付（AQ12 叶，decls 30–33，contour 四件）

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12G.lean`（**390 行**），
  **6 个公开定理**，0 private 外露（内部 6 条 private 辅件）。HOL 锚 AQ12.hl:1387-:1508（122 HOL 行）。
  - decl 31 `aqs_nextElGetElem`（`next_el_EL`）
  - decl 30 `aqs_contourListCat`（`contour_list_cat`）
  - decl 32 `aqs_contourBetwnLoop`（`contour_betwn_loop`）
  - decl 33 `aqs_existsConnectedLoop`（`exists_conected_loop`，构造型：`r = [x] ++ B ++ [y]`）
  - 两辅件：`aqs_nextEl_eq_getElem_succ`（nextEl 的 getElem 形）/
    **`aqs_hdBetwn2`（DANGEYJ.HD_BETWN2）**
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（4.33 s，峰值 RSS 6.09 GB）；
  **6/6 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx；
  四件仅 `[propext, Quot.sound]`）；禁词仅头注；comment-depth max 1 / final 0；
  patch 在 `05dceacf` 上 `git apply --check` PASS（+390，≤450）。

### ★ 跨车道协调结论（AQ4 E1/E2/E3）
- `HD_BETWN2`（DANGEYJ:709）是本波 decl 33 junction 的必需件，**本树零命中**，且 AQ4 车道
  在飞未落任何 `aq4_` 声明。按「先报告、按条件槽落、不许等、不许重造」：
  **本文件以中立公开件 `aqs_hdBetwn2` 落地（DANGEYJ 原陈述）**，未建消费 AQ4 的槽。
  **AQ4 若需要请直接 import 本件；后续禁止双造。**（此件与 AQ4 的 E-系列可能有重叠，
  请在 AQ4 批次开工前确认。）
- 其余 contour 依赖全部已在库：`contourListCons`（TameList13）/ `oneStepListSpine` /
  `loopListSpine` / `aq10_nextElBetwnSame` / `aq10_eqMemNextElLast` / `nextLastBetwn` /
  `aqs_lastBetwnEqPrev`（W3a）/ `aqs_contourBetwnLoop` 自身。

### 路线收益（省掉 3 条零命中）
HOL 的 `contour_betwn_loop` 走 `LAST_EL` / `card_set_of_list_uniq` /
`CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT` 三件（**本树全部零命中**）；Lean 直接用
`next_el_betwn_same` + `next_el_EL` 把 flatten/card 层全部绕开。**清单 §2.2 的这 3 条
零命中从 W4 前置里划掉**（不需移植）。

### W4 进度
- W4a（decls 30–33）已交；
- **W4b = decls 27–29（246 HOL）**：`indexf_sizel_betwn_flatten`(74) /
  `mem_flatten_betwn_sym`(125，**J2 more_lemma1 消费 ⇒ 必须公开**) / `_case`(47)。
  前置已齐：decls 16–21 的 indexf/flatten 切断件 + `aqs_betwnCapPoint`（W3b）+ `aqs_hdBetwn2`（本批）。
- **源文件 sha256**：`5c7f8a4cc5a83f86d6a5f8a753354c49397f0ddd954c704114b2a05042b07f9b`。

---

## W4b-i 交付（AQ12 叶，decl 27）+ 12G 去重（编排者裁定选 1）

- **件数/行数**：2 个文件
  1. **新增** `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12H.lean`（**288 行**）：
     公开件 **`aqs_indexfSizelBetwnFlatten`**（decl 27，`indexf_sizel_betwn_flatten`）
     + 9 条 private 辅件（flatten 的 head/last 两件、三个 indexf block 件
     `aqs_indexf_block` / `_suffix` / `_wrap`、泛型 `aqs_getLastAppendGen` /
     `aqs_lastBetwnEqPrevGen`、`aqs_flatten_ne_nil`、`aqs_headBang_append_eq'`）
  2. **修改** `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12G.lean`（390→**355 行**，净 −35）：
     `aqs_hdBetwn2` **证明体换成一行别名** `exact Kepler.Text.TameSpine.HD_BETWN2 ha hb hab hr hne`
     （**陈述零改动**；+1 import `TameList71`）——去重 commit 随本 patch 落一笔。
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（12H v8、12G dedup 各一次）；
  **12H 探针 standard-three**（`aqs_indexfSizelBetwnFlatten` = `[propext, Classical.choice, Quot.sound]`）；
  **12G 六件探针复核仍全 ⊆ 标准三**（含改成别名的 `aqs_hdBetwn2`）；
  禁词仅头注；comment-depth max 1 / final 0；
  patch 在 `3a6b46b6` 上 `git apply --check` PASS（2 files, +295/−42）。

### 去重说明（AGENTS 去重纪律）
`HD_BETWN2`（`TameList71:614`，泛型 α）与本文件 12G 的 `aqs_hdBetwn2` 结论逐字相同；
按编排者选 1，12G 改为一行别名（陈述零改动、零新增公理），净删 35 行重证体。
**12H 的 decl 27 直接用泛型原件 `HD_BETWN2`（parts 层 α = List (ℕ × ℕ)，
`LawfulBEq (List (ℕ × ℕ))` 实例实测存在）**；W3a 的 `aqs_lastBetwnEqPrev` 是 dart 固定形，
12H 内以泛型私件 `aqs_lastBetwnEqPrevGen` 复刻同证（不新增公开面）。

### 路线（比 HOL 少一整支结构归纳）
HOL 对 r 做 `LIST_INDUCT` + `betwn_cap_point` 链；Lean 用 `betwnTakeDrop` 把 `r.flatten`
重排成两种情况——iv<iv1 时块在中间（`P ++ X ++ T`）、iv1<iv 时块环绕
（`A' ++ M ++ D` 且 `a.flatten = D ++ A'`）——再用三个 block 件直接算 indexf。
三个 block 件全部用 `indexfCond` + `idxOf_append`（无旋转/周回论证）。

### W4 进度
- W4a（decls 30–33）已落库；**W4b-i（decl 27）已交**；
- **W4b-ii = decls 28–29（172 HOL）待放行**：`mem_flatten_betwn_sym`（125，
  **J2 more_lemma1 消费 ⇒ 必须公开**）+ `mem_flatten_betwn_sym_case`（47）。
  前置已齐（本批的 `aqs_indexfSizelBetwnFlatten` 与 block 件思路 + 在库
  `aqs_indexfSplitFlatten/LastFlatten/HdFlatten`）。
- **源文件 sha256**：12H `091e070dd2f9da07316dfd44584796d70e030ac37dc73455d11924cc686c88b1`；
  12G（去重后）`1e08b76ac15043c05196b1903637b79a6c8482125daaaf71a9403caba0349d0f`。

---

## W4b-ii 交付（AQ12 叶，decl 28）—— `mem_flatten_betwn_sym`（公开）

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12I.lean`（**282 行**）：
  **1 个公开定理**（`aqs_memFlattenBetwnSym`，J2 more_lemma1 消费件）+ **9 条 private 辅件**。
- **验收（我亲跑）**：岛协议 RC=0 / error 0 / warning 0（12I v9）；
  **`aqs_memFlattenBetwnSym` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）；
  禁词仅头注；comment-depth max 1 / final 0；
  patch 在 `9e4f9b9c` 上 `git apply --check` PASS（1 file, +282，≤450）。

### 路线（比 HOL 的逐支 indexf 不等式短得多）
把 HOL 的 125 行逐支不等式换成「块定位 + idxOf 序」：
- **parts 层三个泛型辅件**（全部 Nodup + getElem 路线，不造 dart 副本）：
  `aqs_idxOf_ge_of_mem_drop` / `aqs_idxOf_lt_of_mem_take` / `aqs_idxOf_mem_drop_eq`；
- **flat 层两个**：`aqs_flatIdx_lt_of_partIdx_lt`（parts 层位置序 ⇒ flatten 层 idxOf 序，
  用 `r = take ip ++ p :: drop (ip+1)` 的单点分解 + `aqs_idxOf_lt_of_mem_left`）；
- **两条 between 收口件**：`aqs_mem_betwn_of_idx_lt`（线性支）/ `aqs_mem_betwn_of_idx_wrap`
  （环绕支：z 在 y 之前、d 落在 y 之后或 z 之前）——全部走 `indexfCond` + `indexfBetwnEq`；
- 两情形（iv<iv1 / iv1<iv）各自只做三次 parts-level idx 比较，**零周回/零旋转论证**。

### W4 进度
- W4a（decls 30–33）+ W4b-i（decl 27）+ **W4b-ii（decl 28）已交**；
- **W4b-iii = decl 29（47 HOL）唯一剩余**：`mem_flatten_betwn_sym_case`
  （`d ∈ betwn (flatten r) y z → d ∈ v ∨ d ∈ flatten (betwn r v v1) ∨ d ∈ v1`）。
  前置已齐（本批 `aqs_mem_betwn_of_idx_*` 的逆用 + `aqs_flatIdx_lt_of_partIdx_lt`）。
- **源文件 sha256**：`ce16225569092ee52b22c94671cbd7823c9e2eda71501b0f6859ac600d991fe1`。

---

## W4b-iii 交付（AQ12 叶，decl 29）—— **F1 全段封顶**

- **件数/行数**：2 个文件
  1. **新增** `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12J.lean`（**220 行**）：
     公开件 **`aqs_memFlattenBetwnSymCase`**（decl 29，`mem_flatten_betwn_sym_case`，F1 封顶）
     + **6 条 private 辅件**（`aqs_getElem_congr_idx` / `aqs_mem_drop_of_idx_le` /
     `aqs_mem_take_of_idx_lt` / `aqs_mem_between_linear` / `aqs_mem_between_wrap_left` /
     `aqs_mem_between_wrap_right`）。HOL 锚 AQ12.hl:1340-:1386（47 HOL 行）。
  2. **修改** `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12I.lean`（282 行，**净 0 行**）：
     5 条辅件 `private theorem` → `theorem`（`aqs_idxOf_inj` / `aqs_idxOf_ge_of_mem_drop` /
     `aqs_idxOf_lt_of_mem_take` / `aqs_idxOf_mem_drop_eq` / `aqs_flatIdx_lt_of_partIdx_lt`），
     **陈述零改动、证明体零改动**（仅删 `private` 前缀；12J 直接复用，private 名不可跨文件）。
- **验收（我亲跑）**：
  - 岛编译 12J：**RC=0 / error 0 / warning 0**（`logs/compile_12J_v2.log`）；12I 晋升后重编译：
    **RC=0 / error 0 / warning 0**（`logs/compile_12I_pub.log`）；起编前 `ps aux | grep 'lake env lean'`
    计数 = 0（串行纪律）。
  - 逐件探针：`ProbeAQ12W4biiiCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12J`）**RC=0**，
    7 条 `#check`（decl 29 + 12I 五件晋升件）全部解析（`logs/probe_aq12_w4biii.log`）。
  - **`#print axioms aqs_memFlattenBetwnSymCase` = `[propext, Classical.choice, Quot.sound]`**
    （零 sorryAx）；回归 `#print axioms aqs_memFlattenBetwnSym` 同标准三。
  - 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与 `#print axioms` 行）；
    comment-depth max 1 / final 0；220 行 ≤ 450。
  - `patch_12J.diff`（**2 files, +225/−5**）在 **HEAD `9ca62adf`** 上 `git apply --check` **PASS**。
  - 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。
- **路线（与 decl 28 对偶的「位置 ⇒ 归属」）**：
  1. `d ∈ betwn r.flatten y z` 先取 parts 层的所在块 `l`（`hflat` Nodup ⇒ 唯一），
     目标化为 `l = v ∨ l ∈ betwn r v v1 ∨ l = v1`；
  2. `betwnTakeDrop` 给出 flat 层两情形：线性支得 `idx y < idx d < idx z`；
     环绕支得 `idx y < idx d`（drop 段）或 `idx d < idx z`（take 段）；
  3. 用 12I 的 `aqs_flatIdx_lt_of_partIdx_lt` **逆否**把 flat 序翻成 parts 序
     （`partIdx v ≤ partIdx l` / `partIdx l ≤ partIdx v1`），三分后分别落到
     `aqs_idxOf_inj`（端点相等）/ `aqs_mem_between_linear` / `aqs_mem_between_wrap_left|right`。
     零旋转/零周回论证；两条 wrap 件只做 `drop`/`take` 成员搬运。
- **源文件 sha256**：12I `e792cdca313ff4593f1ebe0f1eb9eeb135d34b572aa4878eb10bd977f8bcb014`
  （282 行）；12J `0561fd6817b477cf43fc87e1f0ce722ac66979e87e13295daeaa3d3daf299bf1`（220 行）。

### ★ F1 全段汇总表（decls 0–33，**下一波直接引用本表**）

| # | Lean 文件 | 覆盖 decls | HOL 行 | 公开件 | private | 总声明 | Lean 行 |
|---|---|---|---|---|---|---|---|
| 1 | `JcajyduAqLeaf12A.lean` | 0 | 121 | 1 | 6 | 7 | 169 |
| 2 | `JcajyduAqLeaf12B.lean` | 1–8（decl 7 复用 `mapBetwn`） | 249 | 8 | 0 | 8 | 210 |
| 3 | `JcajyduAqLeaf12C.lean` | 9–15（+5 桥） | 203 | 12 | 1 | 13 | 306 |
| 4 | `JcajyduAqLeaf12D.lean` | 16–21（+1 桥） | 254 | 7 | 0 | 7 | 312 |
| 5 | `JcajyduAqLeaf12E.lean` | 22–25（+3 辅） | 121 | 7 | 0 | 7 | 271 |
| 6 | `JcajyduAqLeaf12F.lean` | 26（+2 splice） | 154 | 3 | 4 | 7 | 216 |
| 7 | `JcajyduAqLeaf12G.lean` | 30–33（+2 辅；含去重后 355 行） | 122 | 6 | 11 | 17 | 355 |
| 8 | `JcajyduAqLeaf12H.lean` | 27 | 74 | 1 | 9 | 10 | 288 |
| 9 | `JcajyduAqLeaf12I.lean` | 28 | 125 | 6 | 5 | 11 | 282 |
| 10 | `JcajyduAqLeaf12J.lean` | 29 | 47 | 1 | 6 | 7 | 220 |
| | **合计** | **0–33（34 件）** | **1,470** | **52** | **42** | **94** | **2,629** |

说明：
- decls 0–33 的 HOL 行合计 **1,470**（与清单 §6.2 一致）；Lean 实测 **2,629 行**（含头注），
  折算比 **1.79× HOL**（F2 估工按此系数，见下）。
- decl 7 `map_betwn` **零新落**（复用 `mapBetwn`，JcajyduBetwnMap:72）；decl 8 依赖它。
- 12I 的 5 条晋升件（`aqs_idxOf_*` ×4 + `aqs_flatIdx_lt_of_partIdx_lt`）现为公开面，
  12J 零重复实现；`aqs_memFlattenBetwnSym`（decl 28）仍为 J2 more_lemma1 消费的公开件。
- F1 全部 10 文件均一文件一岛编译，RC=0 / error 0 / warning 0；逐件 `#print axioms` 均 ⊆
  `[propext, Classical.choice, Quot.sound]`（零 sorryAx）。
- 12C/D/E/F/G/H 的「公开件」含桥/辅件（12C +5 桥、12D +1 桥、12E +3 辅、12F +2 splice、
  12G +2 辅、12H +9 private 辅），故公开+private 总数（94）大于 HOL 的 34 件；HOL 行只按
  decls 0–33 计，不含这些辅件。

### ★ F2 分段建议（decls 34–54，21 件 / 1,398 HOL）

按清单 §6.2 的 W5–W9 原分组，用 F1 实测 **1.79×** 折算复核后，**W5/W6/W8 预计 >450 行**；
建议在依赖自然边界处再切三刀，切成 **8 个子波**（每子波一个岛编译单元，估线全 ≤450）：

| 子波 | decls | 名称（HOL 行） | HOL | 估 Lean | 局部依赖 |
|---|---|---|---|---|---|
| **W5a** | 34–39 | `y_mem_split_snd` 12 / `next_y_mem_split_snd` 13 / `one_step_ytran` 40 / `z_mem_split_snd` 23 / `one_step_ztran` 46 / `prev_z_mem_split_snd` 15 | 149 | ≈267 | 无（外部 split_normal 机器） |
| **W5b** | 40–41 | `exists_contour_snd_fst` 85 / `exists_contour_fst_snd` 86 | 171 | ≈306 | 30,33 + W5a 六件 |
| **W6a** | 42–44 | `one_step_e_list_w` 46 / `one_step_e_list_x` 45 / `w_mem_split_snd` 24 | 115 | ≈206 | 无 |
| **W6b** | 45–46 | `exists_contour_snd_not_fst` 101 / `exists_contour_not_fst_snd` 105 | 206 | ≈368 | 30,33 + W6a |
| **W7** | 47–50 | `last_parts_y_not_s_list` 54 / `last_parts_e_list_y_not_s_list` 96 / `exist_final_list_e_list` 22 / `one_step_e_list_last_y` 20 | 192 | ≈343 | 无局部依赖（node 族 QUAL 见风险） |
| **W8a** | 51 | `exists_contour_not_snd_fst` 146 | 146 | ≈261 | 30,33 + 49,50 |
| **W8b** | 52–53 | `one_step_last_y_e_list` 31 / `exists_contour_fst_not_snd` 174 | 205 | ≈367 | 49 + 52（本波内） |
| **W9** | 54 | `exists_contour_combinatoric` 214（**AQ13 也消费**） | 214 | ≈383 | 33 + W5b + W6b + W8a + W8b |
| | **合计** | **21 件** | **1,398** | **≈2,500** | 8 个子波 |

**切波理由与边界**：
- W5a/W5b 与 W6a/W6b 的边界落在「小件批（34–39 / 42–44）+ 大 contour 存在件（40–41 / 45–46）」：
  大件 85–105 HOL，单件折算 150–190 行，两块合起来必超 450；分开后每块约 267–368 行。
- W7 是 node 族（47/48 + 49/50），192 HOL → 估 343 行，**单波可容**；
  若 48 的 node 几何展开超预期，以 49 为界拆 W7a 47–48 / W7b 49–50。
- W8a（51，146 HOL）先落；53 依赖 49（W7）+ 52（同波），故 52–53 同波；
  51 与 52–53 无相互依赖，可两条子车道并行，但 W9 需二者都落。
- **W9 = `exists_contour_combinatoric`（214 HOL，F2 最大件、AQ13 直接前置）必须最后**；
  其局部依赖 = 33 + 40/41 + 45/46 + 51 + 53（即 W5b + W6b + W8a + W8b 全部落库）。
- F2 **零复用件**（不同于 F1 的 `mapBetwn` 复用），1.79× 系数可能偏低；每波开工按实际 HOL
  再校准，超 450 时优先在 40/41、45/46、51/53 的现有边界处分。

**F2 前置状态（开工前按 W1b 纪律重跑完整闭包负探针）**：
- `FST_EQ_NEXT_YTRANS_v0` / `FST_EQ_PREV_ZTRANS_v0`：**已在树**
  （`JcajyduAqLeaf8W05.lean:146/:170`，`fstEqNextYtransV0` / `fstEqPrevZtransV0`）
  ⇒ W6 原 G2 闸门已解除，不需再付 ~80 行。
- `uniq_fst_split_norm` / `uniq_snd_split_norm`：按侦察结论由 `aq1` 各 5 行导出
  （`uniqSndSplitNorm` 无独立声明，属派生）；W5 自带 ~10 行。
- **唯一新风险 = node 族 QUAL**：decl 47/48/51/52/53 的 HOL QUAL 列出
  `Hypermap.is_restricted` / `fixed_point_lemma` / `is_node_nondegenerate` /
  `lemma_inverse_in_node` / `lemma_node_identity` / `node_map_and_darts` / `node_refl`。
  本树 camelCase 直查 `fixedPointLemma` / `isNodeNondegenerate` / `lemmaInverseInNode` /
  `lemmaNodeIdentity` / `nodeMapAndDarts` / `nodeRefl` 均零命中，但语义对应面已有
  **`markedListIsNodeNondegenerate`（TameList16:1099，AQ7 复核标准三）** 与 `isRestricted*` 族。
  这些多出现在 W7/W8，**不是 W5a 的闸门**；W7 开工前须按完整导入闭包做一次专项负探针，
  确认等价件后再落，真零命中件按条件槽报 BLOCKED 或就地补 ~40–60 行（不预设）。

---

## W5a 交付（AQ12 叶 F2 首波，decls 34–39）

- **件数/行数**：新增 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf12K.lean`（**157 行**）：
  **6 个公开定理，0 private**。HOL 锚 AQ12.hl:1509-:1657（**149 HOL 行**）。
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 34 | `y_mem_split_snd`（12） | `aqs_yMemSplitSnd` |
  | 35 | `next_y_mem_split_snd`（13） | `aqs_nextYMemSplitSnd` |
  | 36 | `one_step_ytran`（40） | `aqs_oneStepYtran` |
  | 37 | `z_mem_split_snd`（23） | `aqs_zMemSplitSnd` |
  | 38 | `one_step_ztran`（46） | `aqs_oneStepZtran` |
  | 39 | `prev_z_mem_split_snd`（15） | `aqs_prevZMemSplitSnd` |
- **验收（我亲跑）**：
  - 岛编译 12K：**RC=0 / error 0 / warning 0**（`logs/compile_12K_v3.log`）；
    起编前 `ps aux | grep 'lake env lean'` 计数 = 5（含他车道 biefjhu-tm 的
    `lean --run` 一条及其 shell/time 包装；实际 Lean 并发 = 2，符合 AGENTS §3 ≤3）。
  - 逐件探针：`ProbeAQ12W5aCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12K`）**RC=0**，
    6 条 `#check` 全解析（`logs/probe_aq12_w5a.log`）。
  - **6/6 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
  - 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与 `#print axioms` 行）；
    comment-depth max 1 / final 0；157 行 ≤ 450。
  - `patch_12K.diff`（**1 file changed, +157**）在 **HEAD `413849f3`** 上 `git apply --check` **PASS**。
  - 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。
- **路线（定义性成员 + loop_list 投影）**：
  - 34/35/37/39 四件是 `splitNormalListSpine` 的**定义性端元事实**：
    `split.1 = new1.reverse ++ f1`，`f1 = [nextEl r y] ++ … ++ [z1]`；
    `split.2 = f2 ++ new2`，`f2 = [nextEl r z1] ++ … ++ [y]`。
    故 `nextEl r y` / `z1` 在 FST 首/尾、`y` 在 SND 尾均 `simp [splitNormalListSpine]` 直落；
    唯一非定义性步骤是 `z` 在 SND 头：`nextEl r (prevEl r z) = z`（`nextElPrevElUniq`，
    需 `r.Nodup`，由 marked_list 的 normal_list 合取 `uniqFlattenUniq` 给出）。
  - 36/38 两件**不走 HOL 的 rtrans/ztran 全展开**：marked_list → normal_list 的
    `loopListSpine L r` 合取逐点给 `oneStepListSpine`，配 `ytransMemRtrans` /
    `zMemRtransClean` 的 r-成员性即得（与 AQ4 W2 的 `oneStepListSpine` 消费同源）；
    38 再用 `nextElPrevElUniq` 把 `nextEl r z1` 折回 `z`。
  - 口径收益：149 HOL → **157 Lean 行（1.05×）**，远低于 F1 的 1.79× 系数——
    因为 4 件是定义性事实、2 件是投影而非 HOL 的 60 行装配。F2 估工按此可能下修，
    但 W5b 的 85/86 行 contour 存在件不一定同率，仍以实测为准。
  - 陈述保真：`hL`/`hgn`/`hm` 等未消费前提按 W4 先例**逐字保留**（decl 37/38 实际用 hm
    取 `r.Nodup`；34/35/39 的 `hm` 仅为 HOL 陈述保真）。
- **消费点对照（编排者要求）**：
  - **W5a 零消费 F1 收口件 27/28/29**（`aqs_indexfSizelBetwnFlatten` /
    `aqs_memFlattenBetwnSym` / `aqs_memFlattenBetwnSymCase`）；本波只依赖
    `MarkedListSpineFull` 投影面 + `ytransMemRtrans` / `zMemRtransClean` /
    `nextElPrevElUniq` / `prevEl_mem_of_mem`。
  - 本波六件是 **W5b（decls 40–41）的直接前置**（40/41 的 one_step 证明义务将消费
    36/38；其 split 成员义务消费 34/35/37/39）。W6/W7 目前不直接引用这六件；
    若后续需要，按本表对照。
- **F2 进度**：W5a（34–39）已交；**W5b = 40–41（171 HOL，`exists_contour_snd_fst` 85 +
  `exists_contour_fst_snd` 86）待放行**，前置 = 30,33 + 本波六件（全部在库）。
- **源文件 sha256**：`084ccf00095f5494fdbbc848a0a3afd31f51f78fb16fcef5af935e30a7104877`（157 行）。

---

## W5b 交付（AQ12 叶 F2，decls 40–41）

### 首节：件目 + 实测行数（开工报价）

- **件目**：2 件 / 1 文件。
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 40 | `exists_contour_snd_fst`（85） | `aqs_existsContourSndFst` |
  | 41 | `exists_contour_fst_snd`（86） | `aqs_existsContourFstSnd` |
- **开工估**：210–330 行（W5a 的 1.05× **不硬套**；本波要装配 2×existsConnectedLoop
  + cat + filter 子集，非定义性）。
- **实测**：`JcajyduAqLeaf12L.lean` = **271 行 / 2 公开 + 2 private**（HOL 171 → Lean 271，
  **1.58×**，介于 W5a 1.05× 与 F1 1.79× 之间）。**≤450 ⇒ 不拆 W5b-i/W5b-ii**（拆分表不适用）。

### ★ 条件槽 / UNRESOLVED（AGENTS §2、§7——必读）

- HOL 两段证体的 `Aq4.AQ4` 槽 = `loop_list (ntrans … 1)`，且 **FST/SND 两半都要**：
  `exists_conected_loop` 的两次调用分别落在 `SND split` 与 `FST split` 上。
- 本树现状：
  - **SND 半**：`aq4_loopS2`（`JcajyduAqLeaf4W2.lean:51`）**已落库**；
  - **FST 半**：`aq4_loopS1` **UNRESOLVED**——AQ4 车道 W3a 止损件
    （`~/c17_backup/lane_snapshots/aq4-fin/w3/DELIVERY_W3.md` §2/§6：
    三重块分解 Cat 管道，估 380–450 行 / 10+ 轮；`aq4` 主证 W3b 被其阻塞）。
- 按编排者此前对 contour 四件的裁定「**先报告、按条件槽落、不许等、不许重造**」：
  - 两件**显式接收 `(h4 : aq4Concl L hL)`**，从 `h4` 的第 4 合取槽投影
    `loopListSpine L r2` / `L r1`（配 `sndMemRtran1` / `aq8w2b_fstMemRtran1`）；
  - **未重建 `aq4_loopS1`、未新增任何公理/占位**；
  - AQ4 落库后，消费点只需 `h4 := aq4 L hL` 一行（与 AQ8 `aqs_aqNormalList`
    的 h1–h5 条件槽先例一致；塔顶 `transformAssumptionOfAq` 同款接口）。
- **W5a 六件不是缺口**：34/35/37/39 供端点成员、36/38 供 junction，全部无条件可用；
  **F1 收口件 27/28/29 仍零消费**（W5b 不需要 indexed 收口）。

### 验收（我亲跑）

- 岛编译 12L：**RC=0 / error 0 / warning 0**（`logs/compile_12L_v3.log`）；
  起编前 `ps aux | grep 'lake env lean'` 计数 = 3（他车道 `lean --run` 包装 + 本车道，
  实际 Lean 并发 = 2，符合 AGENTS §3 ≤3）。
- 逐件探针：`ProbeAQ12W5bCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12L`）**RC=0**，
  2 条 `#check` 全解析（含 `h4 : aq4Concl L hL` 槽可见），`logs/probe_aq12_w5b.log`。
- **2/2 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与 `#print axioms` 行）；
  comment-depth max 1 / final 0；271 行 ≤ 450。
- `patch_12L.diff`（**1 file changed, +271**）在 **HEAD `02800d9e`** 上 `git apply --check` **PASS**
  （编排者给的 base `e4228562` 已被后续落库推进到 `02800d9e`；纯新增文件，任意 HEAD 均可）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 路线（装配骨架，两件同构）

1. **`aq12l_splitRowFacts`（private）**：`pplhuljV0` 给 `lYSpine ∈ findFace x`，
   `aq10_memFindFaceImpFacesEq` 得 `findFace(lYSpine) = findFace x = f`，据此把 canonical split
   改写成 HOL 的 f-split；两行成员性用 `aq8w2b_fstMemRtran1` / `sndMemRtran1`；
   Nodup 用 `aq1`（`(ntrans 1).flatten.Nodup`）+ `uniqFlattenUniq`；
   loopListSpine 用 `h4`（条件槽）。
2. **端点**：W5a 四件直接给（`y ∈ SND`、`nextEl r y ∈ FST`、`z ∈ SND`、`z1 ∈ FST`）。
3. **两条 contour**：`aqs_existsConnectedLoop`（decl 33）。
4. **拼接**：`aqs_contourListCat`（decl 30）；junction = `aqs_oneStepYtran`（40）/
   `aqs_oneStepZtran`（41）。头部/尾部用 `List.head!_append` + `aqs_getLastAppend`。
5. **支撑子集**：contour ⊆ r2/r1；r2/r1 均 final ⇒ 保留在
   `filter (finalListSpine) (replaceSpine r [r2] N ++ [r1])` 的 flatten 中
   （`aq12l_memReplaceSpineOfMem` private + `List.mem_filter` + `List.mem_flatten`）。

### 消费点对照

- **W5b 消费**：W5a 34/35/37/39（端点成员）、36/38（junction）、decl 30（cat）、decl 33
  （existsConnectedLoop）、`aq1`（Nodup）、`aq4Concl`（两行 loopList，**条件槽**）。
- **W5b 被消费**：W9（decl 54 `exists_contour_combinatoric`，DAG: 54 ← 40,41）；AQ13 经 decl 54
  间接消费，不直接引用本波。
- **F1 27/28/29**：本波仍零消费（与 W5a 相同口径）。

### F2 进度

- W5a（34–39）已落库；**W5b（40–41）已交（条件槽 h4）**；
- 下一波 **W6a = decls 42–44（115 HOL）**：`one_step_e_list_w` 46 / `one_step_e_list_x` 45 /
  `w_mem_split_snd` 24；局部依赖为零，前置 = W5a 六件 + AQ4 条件槽（若 one_step 走 loop 投影）。
- **源文件 sha256**：`3cf46df7623a48d0c14c5f698030f7c22b0befe7051754a52f3a38a7eb9860b6`（271 行）。

---

## W6a 交付（AQ12 叶 F2，decls 42–44）

### 首节：件目 + 实测行数 + 依赖（开工报价）

- **件目**：3 件 / 1 文件。
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 42 | `one_step_e_list_w`（46） | `aqs_oneStepEListW` |
  | 43 | `one_step_e_list_x`（45） | `aqs_oneStepEListX` |
  | 44 | `w_mem_split_snd`（24） | `aqs_wMemSplitSnd` |
- **开工估**：100–160 行（3 件均短：42 = 4 行、43 = 1 行、44 = 约 40 行装配）。
- **实测**：`JcajyduAqLeaf12M.lean` = **141 行 / 3 公开 + 1 private**（HOL 115 → Lean 141，
  **1.23×**）。**≤300 ⇒ 不拆 W6a-i/ii**。
- **依赖（重点：本波不吃 `h4` 槽——与 W5b DIFFERS，零条件槽）**：
  - decl 42/43 是**定义性事实**：`fList L d = nextEl (findFaceDarts L d) d`、
    `eList (eList d) = d`、`oneStepListSpine` 的第二析取即 `fList L (eList x)`。
    HOL 的 46/45 行展开在 Lean 分别收为 **4 行 / 1 行**。
  - decl 44 消费**已落库的无条件真定理**：`aq7`（`JcajyduAqLeaf7.lean:121`，
    `x ∈ rtransSpine L N r x 1`）与 `aq10`（`JcajyduAqLeaf10G.lean:26`，
    `nextEl (rtransSpine L N r x 1) x = fList L x`）。HOL 证体的
    `Aq7.AQ7`/`Aq10.AQ10` 槽 = 本树这两个真定理，**无需 AQ4 的 loop_list 槽**。
  - 结论：**W6a 三件全部无条件形**；`h4` 槽只在 W5b（40/41）需要。

### 验收（我亲跑）

- 岛编译 12M：**RC=0 / error 0 / warning 0**（`logs/compile_12M_v2.log`）；
  起编前 `ps aux | grep 'lake env lean'` 计数 = 3（他车道包装 + 本车道，实际 Lean 并发 = 2 ≤3）。
- 逐件探针：`ProbeAQ12W6aCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12M`）**RC=0**，
  3 条 `#check` 全解析（`logs/probe_aq12_w6a.log`）。
- **3/3 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与 `#print axioms` 行）；
  comment-depth max 1 / final 0；141 行 ≤ 300。
- `patch_12M.diff`（**1 file changed, +141**）在 **HEAD `20fc0f69`**（编排者给定 base，
  实测未移动）上 `git apply --check` **PASS**。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 路线

1. **42**：`oneStepListSpine L (eList x) w` 取**第二析取** `w = fList L (eList (eList x))`；
   `aq12m_eListEList` 把 `eList (eList x)` 折回 `x`，再 `rw [fList, hfind, ← hw]` 收口
   （`w = nextEl f x = nextEl (findFaceDarts L x) x = fList L x`）。
2. **43**：`oneStepListSpine L x (fList L (eList x))` 的第二析取是 **rfl**（`Or.inr rfl`）。
3. **44**：`aq7` 给 `x ∈ rtrans 1`；`aq10` 给 `nextEl (rtrans 1) x = fList L x`；
   于是 `fList L x ∈ rtrans 1`（`nextEl_mem_of_mem` + `← h10`）。三段落回 `r2`：
   `rtrans 1 = canonical split.2`（`hr'`，`transformListSpine` 展开）→
   `canonical split = f-split`（`hsplit_eq`，`pplhuljV0` + `aq10_memFindFaceImpFacesEq`）→
   `f-split.2 = r2`（`hr2`）。`w = fList L x` 同 42 款。

### 消费点对照

- **W6a 消费**：`aq7` / `aq10`（两个已落库真定理）+ `fList`/`eList` 定义 + `pplhuljV0` /
  `aq10_memFindFaceImpFacesEq`（面相等）。**零消费 W5a/W5b/h4/F1 收口件 27/28/29**。
- **W6a 被消费**：W6b（decls 45–46）的 DAG 直连——45 ← 30,33,**42,44**；46 ← 30,33,**43,44**。
- **W6b 预警**：45/46 的 HOL 证体再次调用 `exists_conected_loop` 于 split 两行，
  预计**需要 W5b 同款 `h4 : aq4Concl` 条件槽**（AQ4 `aq4_loopS1` 仍未收）；开工前按本波
  报价流程先报。

### F2 进度

- W5a（34–39）+ W5b（40–41）+ **W6a（42–44）已交**；
- 下一波 **W6b = decls 45–46（206 HOL）**：`exists_contour_snd_not_fst` 101 /
  `exists_contour_not_fst_snd` 105；局部依赖 = 30,33 + 本波 42/43/44；预计 h4 条件槽。
- **源文件 sha256**：`f3b5e917f66b1ec165fbca638f08840f40d7d6373a01125743eb3620247f9ff7`（141 行）。

---

## W6b 交付（AQ12 叶 F2，decls 45–46）

### 首节：件目 + 实测行数 + 拆分表（开工报价）

- **件目**：2 件 / 1 文件。
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 45 | `exists_contour_snd_not_fst`（101） | `aqs_existsContourSndNotFst` |
  | 46 | `exists_contour_not_fst_snd`（105） | `aqs_existsContourNotFstSnd` |
- **开工估**：260–320 行（≤300 目标；HOL 206 → 折算 1.3–1.55×）。
- **实测**：`JcajyduAqLeaf12N.lean` = **278 行 / 2 公开 + 8 private**（HOL 206 → **1.35×**）。
  **≤300 ⇒ 未触发拆分**。
- **拆分表（应急边界，未用）**：若 >300，则 W6b-i = decl 45（12N，含 §0 公共辅件）/
  W6b-ii = decl 46（12O，import 12N 复用公开辅件）。实测两件合计 278，故不拆。

### 依赖（`h4` 槽 + 本波 DIFFERS 记账）

- **吃 `h4 : aq4Concl L hL` 槽（W5b 同款）**：两件都要 `loopListSpine L r2`（SND split 行）
  供 `existsConnectedLoop`；AQ4 的 `aq4_loopS1`（FST 半）仍未收，故显式槽 +
  `sndMemRtran1` + `aq4Concl` 第 4 槽投影。**DIFFERS：W6a 不吃 h4，W6b 吃**——
  两波口径已分别记账；AQ4 落库后一行 `h4 := aq4 L hL` 消槽，不重造。
- **W6a 三件全部被本波消费**：44（w ∈ r2）、42（junction one_step e_list w）、
  43（junction one_step e_list x）。
- **本波新件**：
  - `SFlagListSpine` 首合取（`hm.2.2 hf`）给「final dart 之间存在 contour」
    （s 从 u/eList x 或 fList(eList x)/v）；
  - `eList x` / `fList (eList x)` 落 `FinalDartListSpine L N`
    （AQ11 的 `eList_mem_flatten` + `memFindList1` + marked_list 合取 7）；
  - `x ∈ r2`（`aq7` + rtrans→r2 三段落，W6a 同款）；
  - `FinalDartList N ⊆ target`（`memReplaceOfNeMem`：r 非 final ⇒ final 行不经
    replace 换掉）；`r2 ⊆ target`（`memReplaceSpineOfMem` private）。
- **陈述保真**：HOL 目标里的 `SND split` 用 `r2`（`hr2` 代入）；`FST split` 按字面保留。

### 验收（我亲跑）

- 岛编译 12N：**RC=0 / error 0 / warning 0**（`logs/compile_12N_v3.log`）；
  起编前 `ps aux | grep 'lake env lean'` 计数 = 3（实际 Lean 并发 = 2 ≤3）。
- 逐件探针：`ProbeAQ12W6bCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12N`）**RC=0**，
  2 条 `#check` 全解析（含 `h4 : aq4Concl L hL` 槽），`logs/probe_aq12_w6b.log`。
- **2/2 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与 `#print axioms` 行）；
  comment-depth max 1 / final 0；278 行 ≤ 300。
- `patch_12N.diff`（**1 file changed, +278**）在 **HEAD `8b88d7c6`** 上 `git apply --check` **PASS**
  （编排者给的 base `7fb37238` 已被后续落库推进；纯新增文件，任意 HEAD 均可）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 路线

1. **45**：`s` = SFlag contour(`u` → `eList x`)；`s1` = SND contour(`nextEl f x` → `v`)；
   拼 `s ++ s1`，junction = `one_step_e_list_w`（W6a 42）。支撑：`s ⊆ FinalDartList N ⊆ target`，
   `s1 ⊆ r2 ⊆ target`。
2. **46**：`s1` = SND contour(`u` → `x`)（`x ∈ r2` 由 aq7）；`s` = SFlag contour
   (`fList (eList x)` → `v`)；拼 `s1 ++ s`，junction = `one_step_e_list_x`（W6a 43）。
   支撑同款。
3. 公共件：`aq12n_sndRowFacts`（Nodup+loop，h4）、`aq12n_xMemSplitSnd`、
   `aq12n_eListMemFinal` / `aq12n_fListEListMemFinal`、`aq12n_memFinalOfRow`、
   `aq12n_finalDartSubset`、`aq12n_rowMemTarget`。

### 消费点对照

- **W6b 消费**：W6a 42/43/44；decl 30（contourListCat）/ decl 33（existsConnectedLoop）；
  `SFlagListSpine` / `FinalDartListSpine` 族；`aq7`/`aq10`；`h4`（条件槽）。
- **W6b 被消费**：**W9（decl 54 `exists_contour_combinatoric`）**——DAG: 54 ← 33,40,41,45,46,51,53。
  W7/W8 不直接引用本波。
- **F1 27/28/29**：本波仍零消费。

### F2 进度

- W5a（34–39）+ W5b（40–41）+ W6a（42–44）+ **W6b（45–46）已交**；
- 下一波 **W7 = decls 47–50（192 HOL）**：`last_parts_y_not_s_list` 54 /
  `last_parts_e_list_y_not_s_list` 96 / `exist_final_list_e_list` 22 /
  `one_step_e_list_last_y` 20；DAG 局部依赖仅 49 ← 47,48。
  **W7 预计不吃 h4**（node 族，不涉及 split 行 loopList）；但 node 族 QUAL
  （`is_node_nondegenerate` 等）需按前期预警做专项负探针，开工前以 `#check` 为准。
- **源文件 sha256**：`4c0bacfbf3199c6f589ad7e17f88a520900e6f8216d6e19656af0c5972df29d4`（278 行）。

---

## W7 交付（AQ12 叶 F2，decls 47–50）

### 首节：件目 + 专项负探针结论 + 实测行数

- **件目**：4 件 / 1 文件。
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 47 | `last_parts_y_not_s_list`（54） | `aqs_lastPartsYNotSList` |
  | 48 | `last_parts_e_list_y_not_s_list`（96） | `aqs_lastPartsEListYNotSList` |
  | 49 | `exist_final_list_e_list`（22） | `aqs_existFinalListEList` |
  | 50 | `one_step_e_list_last_y`（20） | `aqs_oneStepEListLastY` |
- **专项负探针结论（node 族 QUAL，开工先报）**：
  - 四个目标件 **Lean 全树 0 命中**（无同名/camelCase/sorry 桩）⇒ 全部新落；
  - HOL 6 个「零命中」名均有**语义等价件**（仅换名，无假桩）：
    `node_refl`→`mem_node_self`；`lemma_node_identity`→`node_eq_of_mem`；
    `lemma_inverse_in_node`→`nodeMap_symm_pow_mem_node_self`；
    `node_map_and_darts`→`nodeMap_apply_mem`/`nodeMap_permutes`；
    `fixed_point_lemma`→`inverseNodeMapQuotient` + `markedListIsNodeNondegenerate`
    + `isoIsNodeNondegenerate` + `quotientListIsoQuotient` 组合；
    `dart_list_all`→`List.mem_toFinset` 桥；
  - 支撑件 20+ 全在库（`partsFst`/`partsDarts`/`partsInNode`、`fListPowEqNextElPow`、
    `normalListPartsNextLast(Not)`、`partsNextLast`、`inverseNodeMapList`/`Quotient`、
    `memListOfDartsQuotient`、`goodListNodesQuotient`、`goodListQuotient`、
    `markedListIsNodeNondegenerate`、`simpleHypermapUniq`、`aqs_lastPartsYNotCat`）。
- **`h4` 槽：本波不吃（DIFFERS：W5b/W6b 吃，W7 不吃）**——四件都在
  parts/sList/face/node 层，不涉及 split 行 `loopListSpine`。
- **实测**：`JcajyduAqLeaf12O.lean` = **281 行 / 4 公开 + 2 private**（HOL 192 → **1.46×**）。
  **≤350 ⇒ 不拆 W7-i/ii**。

### 验收（我亲跑）

- 岛编译 12O：**RC=0 / error 0 / warning 0**（`logs/compile_12O_v3.log`）；
  起编前 `ps` 计数 = 0（`logs/ps_before_12O.txt`）。
- 逐件探针：`ProbeAQ12W7Check.lean`（完整导入闭包 = `import JcajyduAqLeaf12O`）**RC=0**，
  4 条 `#check` 全解析（`logs/probe_aq12_w7.log`）。
- **4/4 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与 `#print axioms` 行）；
  comment-depth max 1 / final 0；281 行 ≤ 350。
- `patch_12O.diff`（**1 file changed, +281**）在 **HEAD `3888d146`** 上 `git apply --check` **PASS**
  （编排者给的 base `d42e3b58` 已被后续落库推进；纯新增文件，任意 HEAD 均可）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 路线

1. **47**：`lp ∈ sList ⇒ lp ∈ findFace x`（`fListPowEqNextElPow` + 私件 nextEl 迭代）；
   `lp, y ∈ p` 同 node（`partsInNode` + `node_eq_of_mem`）；`Simple` 的
   `node y ∩ face y = {y}`（`simpleHypermapUniq`）与 `face y = face x` 给 `lp = y`，
   撞 `aqs_lastPartsYNotCat`。
2. **48**：`eList lp ∈ sList ⇒ fList(eList lp) ∈ node y`（`inverseNodeMapList` +
   `nodeMap_symm_pow_mem_node_self`）且 ∈ face y（fList 保面）⇒ `Simple` 给
   `fList(eList lp) = y`；`inverseNodeMapQuotient` 把 `fList(eList lp) ∈ p`
   翻成**商 nodeMap.symm 不动点**，撞商 `NodeNondegenerate`
   （`markedListIsNodeNondegenerate` + `isoIsNodeNondegenerate` 运输）。
   ——HOL 的 `fixed_point_lemma` 深链在 Lean 由「不动点 + 商非退化」直收。
3. **49**：SFlag 次合取（47+48 消去 sList 支）给 `eList lp ∈ sList ++ FinalDartList`；
   排除 sList 后 `findListUniq` 把 `findListSpine N (eList lp)` 钉到该 final 行。
4. **50**：`one_step_list` 第二析取 **rfl**（`Or.inr rfl`）。

### 消费点对照

- **W7 消费**：`partsFst`/`partsDarts`/`partsInNode`、`simpleHypermapUniq`、
  商三件（`inverseNodeMapQuotient`/`quotientListIsoQuotient`/`isoIsNodeNondegenerate`/
  `markedListIsNodeNondegenerate`）、`aqs_lastPartsYNotCat`、SFlag 次合取。
- **W7 被消费**：**W8a（decl 51 `exists_contour_not_snd_fst`，DAG: 51 ← 30,33,49,50）**；
  以及 W9（decl 54，经 51）。47/48 经 49 间接进入。
- F1 27/28/29 仍零消费；W7 也不消费 W5a/W5b/W6a/W6b（独立 node/parts 族）。

### F2 进度

- W5a/W5b/W6a/W6b/W7 已交；**下一波 W8a = decl 51（146 HOL，`exists_contour_not_snd_fst`）**，
  预计**吃 `h4`**（SND split 行 loopListSpine + existsConnectedLoop），开工前按 W5b 式显式槽。
- **源文件 sha256**：`10f0be58447747a67a41057586c2977118ee4d5cc04cc0e58f7560407fe5c419`（281 行）。

---

## W8a 侦察与拆分（decl 51，**本轮不落 Lean / 不交 patch**）

> 按编排者 W8a 规则 3（「>300 或需拆，开工 20 分钟内先报拆分表」）：
> 侦察判 **需拆**，先报拆分表；本轮零文件、零 patch、主仓零改动。

### 件目与依赖

- **件目**：decl 51 `exists_contour_not_snd_fst`（HOL AQ12.hl:2342-:2487，146 行）。
- **DAG 前置 30,33,49,50 全部在库**：`aqs_contourListCat`（12G）/ `aqs_existsConnectedLoop`
  （12G）/ `aqs_existFinalListEList`（12O）/ `aqs_oneStepEListLastY`（12O）。
- **`h4 : aq4Concl L hL` 槽：需要**（与预警一致）——FST split 行 r1 的
  `loopListSpine` 由 `aq8w2b_fstMemRtran1` + `aq4Concl` 第 4 槽投影；
  DIFFERS 记账：W5b/W6b 吃，W7 不吃，**W8a 吃**。

### 为何需拆（机器证据 + 结构）

HOL 146 行中约 50 行用于 `lp ∈ FST split`（`lp = LAST p`，p 为 y 所在 part）：
`betwn_cases` + `last_parts_y_not_cat` 排除后得 `lp ∈ between r y z`，再证它落
`f1 = [nextEl r y] ++ between r (nextEl r y) (prevEl r z) ++ [prevEl r z]`。
HOL 用 `case_hd_betwn_last`（AQ56:46，**本树零命中**，82 HOL 行未移植）+ 展开。
本车道复核出的**更短 Lean 路线**：
1. `lp ∈ between r y z`：可由 `betwnCases` + `aqs_lastPartsYNotCat`
   （12O/8W1a，已验）直接得到 —— 不需新件；
2. `between r y z ⊆ f1`：**缺件**。可走计数路线：
   - `f1 ⊆ between r y z` 已有：`aq1f_f1SubBetwn`（JcajyduAqLeaf1F:197，已验）；
   - `|f1| = |between r y z|`：`sizeBetwn` + `nextElIndexf` + `indexfAddSum`
     + `aq1f_indexfY1Z1`（均在库）算术，估 30–50 行（wrap 支需 `betwnTakeDrop` 两分支）；
   - Nodup + 包含 + 等长的「反向包含」：用 `List.toFinset_card_of_nodup` +
     `List.toFinset_card_le` + `Finset.card_le_card`（core，已 #check）
     + `Nodup` 单点增补反证，估 15–25 行。
3. 得到 `lp ∈ f1 ⊆ new1.reverse ++ f1 = FST split`，再 `List.mem_append` 直接落 r1。

合计：W8a-i（前置件 `betwnSubF1` + `lastPartsMemFstSplit`）估 **150–220 行**；
W8a-ii（decl 51 装配：h4 投影 + SFlag 从 `fList(eList lp)`→v + r1 contour u→lp
+ `contourListCat` + 支撑）估 **110–150 行**。两者均 ≤300，整体 300–370 > 300，
故拆。

### 拆分表

| 子波 | 文件（建议） | 内容 | 估行 | 前置 |
|---|---|---|---|---|
| **W8a-i** | `JcajyduAqLeaf12P` | `aq12p_betwnSubF1`（`between r y z ⊆ f1`）+ `aq12p_lastPartsMemFstSplit`（lp ∈ FST split；`betwnCases` + `aqs_lastPartsYNotCat`） | 150–220 | 30,33,49,50（在库）+ `aq1f_*`/`sizeBetwn`/Finset 计数（在库） |
| **W8a-ii** | `JcajyduAqLeaf12Q` | decl 51 本体（`h4` 槽 + 两条 contour + cat + 支撑） | 110–150 | W8a-i + `h4` |

### 本轮状态

- **零 Lean 文件、零 patch**（未到 `git apply`）；主仓 tracked 零改动。
- 侦察证据：`/tmp/jcajydu-aq7/logs/probe_w5b_deps.log`（W5b 期）+
  本轮 `logs/probe_w8a_deps.log`（`aq1f_f1SubBetwn` / `sizeBetwn` / `nextElIndexf` /
  `indexfAddSum` / `toFinset_card_*` / `betwnCases` 全 #check 通过；`caseHdBetwnLast`
  零命中）。
- 下一步：编排者放行 W8a-i 后，按上表落 `JcajyduAqLeaf12P`；W8a-ii 随后。

### 侦察补记（机器）

`logs/probe_w8a_deps.log`（本轮，RC=0）：30/33/49/50 + `aq8w2b_fstMemRtran1` + `aq4Concl`
+ `aqs_lastPartsYNotCat` + `aq8w1_lastPartsYNotY`/`Z` + `betwnCases` + `aq1f_f1SubBetwn` +
`aq1f_z1MemBetwn` + `aq1f_betwnLenAdd` + `sizeBetwn` + `nextElIndexf` + `indexfAddSum` +
`indexfAddBetwn` + `indexfLtSizel` + `indexfBetwn` + `toFinset_card_of_nodup` +
`toFinset_card_le` + `Finset.card_le_card` + `partsMemExists` 全部 #check 通过。
**注意**：`aq1f_indexfY1Z1` 是 Leaf1F 的 **private**，12P 内需同证重推导（~10 行）。

---

## W8a-i 交付（AQ12 叶 F2，decl 51 前置）

> 编排者 2026-11-10 批准：走更短 Lean 路线（不补零命中 `case_hd_betwn_last`）。
> 本文件**不吃 `h4`**；`h4` 在 W8a-ii（12Q）吃（DIFFERS：W5b/W6b/W8a-ii 吃，
> W7/W8a-i 不吃）。

### 首节：件目 + 实测行数

- **件目**：2 件 / 1 文件（`JcajyduAqLeaf12P.lean`）：
  | 件 | 内容 | 性质 |
  |---|---|---|
  | `aq12p_betwnSubF1` | `between r y z ⊆ f1`（f1 = split.1 的 f1 段） | 公开 |
  | `aq12p_lastPartsMemFstSplit` | `lp = LAST p`（y ∈ p）落在 FST split 行 | 公开 |
- **实测**：**255 行 / 2 公开 + 5 private**（W8a 侦察估 150–220；实测 255，仍 ≤300）。
  private：`aq12p_indexfY1Z1`（Leaf1F private 同证重推）、`aq12p_lengthLeOfSubset`、
  `aq12p_subsetOfNodupSubsetOfLength`、`aq12p_f1Nodup`、`aq12p_betwnF1LengthEq`。
- **拆分**：W8a-i（本件）已交；**W8a-ii（12Q，decl 51 装配，110–150）** 待放行。

### 路线

1. `aq12p_betwnSubF1`：`aq1f_f1SubBetwn` 给 f1 ⊆ between；`aq12p_f1Nodup` +
   `aq12p_betwnF1LengthEq`（`sizeBetwn` + `nextElIndexf` + `indexfAddSum` +
   私件 `aq12p_indexfY1Z1` + `indexfAddBetwn`，omega）给 Nodup + 等长；
   `aq12p_subsetOfNodupSubsetOfLength`（`toFinset_card_of_nodup` /
   `toFinset_card_le` / `card_le_card` + 单点增补反证）给反向包含。
   **Finset 计数链路全部对齐，无未证前提。**
2. `aq12p_lastPartsMemFstSplit`：`betwnCases` 四支 + 三件排除
   （`aq8w1_lastPartsYNotY` / `_NotZ` / `aqs_lastPartsYNotCat`）⇒
   `lp ∈ between r y z` ⇒（1）⇒ `lp ∈ f1`；`split1Unfold` 展开 canonical split.1
   为 `new1.reverse ++ f1`，canonical→f-split（`pplhuljV0` 面相等 + 方程代入）→
   `hr1` 落 `lp ∈ r1`。

### 验收（真实计数）

- 岛编译 12P：**RC=0 / error 0 / warning 0**（`logs/compile_12P_v3.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0
  （`logs/ps_before_12P.txt`）。
- 逐件探针：`ProbeAQ12W8aiCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12P`）
  **RC=0**，2 条 `#check` 全解析（`logs/probe_aq12_w8ai.log`）。
- **2/2 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；255 行 ≤ 300。
- `patch_12P.diff`（**1 file changed, +255**）在 **HEAD `b22fa4fe`** 上
  `git apply --check` **PASS**（编排者给 base `72e9863d` 已前进；纯新增文件）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 依赖清单（全已 #check，`logs/probe_w8a_deps.log` RC=0）

- 计数链：`List.toFinset_card_of_nodup` / `List.toFinset_card_le` /
  `Finset.card_le_card`（core）；`sizeBetwn` / `nextElIndexf` / `indexfAddSum` /
  `indexfAddBetwn` / `indexfZeroEq` / `indexfOne` / `indexfLtSizel` / `indexfAntisym`
  （TameList3 / MoreLemma2Island1）。
- 弧/parts：`aq1f_f1SubBetwn` / `aq1f_z1MemBetwn` / `aq1f_betwnLenAdd`（Leaf1F）；
  `betwnCases` / `notBetwn1` / `notBetwn2` / `uniqBetwn`（TameList3）；
  `memPartsImp`（8W0）；`split1Unfold`（Split1F）。
- 排除件：`aq8w1_lastPartsYNotY` / `_NotZ`（8W1a）、`aqs_lastPartsYNotCat`（8W1a）、
  `aq1_nextElYNeZ` / `aq1_nextElYNePrevElZ`（Leaf1）。
- 面/成员：`pplhuljV0` / `aq10_memFindFaceImpFacesEq` / `ytransMemRtrans` /
  `zMemRtransClean` / `hqymrtx3List` / `nextElPrevElUniq`。

### 消费点

- W8a-i 被 **W8a-ii（12Q）** 直接消费：decl 51 的 r1 contour（u → lp）用本件
  `lp ∈ r1`；W8a-ii 另需 `h4 : aq4Concl`（FST 行 loopListSpine）。
- **源文件 sha256**：`bd9515d7bb5357441e81cc8f54782b6aaeb2157536d43f7ad22e14a39c55da35`（255 行）。

---

## W8a-ii 交付（AQ12 叶 F2，decl 51 装配）

### 首节：件目 + 实测行数

- **件目**：1 件 / 1 文件（`JcajyduAqLeaf12Q.lean`）：
  **`aqs_existsContourNotSndFst`**（HOL decl 51 `exists_contour_not_snd_fst`，
  AQ12.hl:2342-:2487，146 行）。
- **实测**：**209 行 / 1 公开 / 0 private**（W8a 侦察估 110–150；实测 209，仍 ≤250）。
- **`h4 : aq4Concl L hL` 显式槽**（W5b/W6b 同款；DIFFERS：W5b/W6b/W8a-ii 吃，
  W7/W8a-i 不吃）。FST 行 loopListSpine = `aq8w2b_fstMemRtran1` + h4 第 4 槽；
  AQ4 落库后消费点一行 `h4 := aq4 L hL` 消槽。

### 陈述对表（HOL decl 51 → Lean，逐项）

| HOL 前提/结论 | Lean 槽 |
|---|---|
| `good_list L` | `(hL : GoodList L)` |
| `good_list_nodes L` | `(hgn : GoodListNodesTl L hL)` |
| `marked_list L N r x` | `(hm : MarkedListSpineFull hL N r x)` |
| `~final_list L r` | `(hf : ¬finalListSpine L r)` |
| `l'z = z` / `l'y = y` / `prev_el r z = z1` | `hz` / `hy` / `hz1` |
| `final_list L r1` / `final_list L r2` | `hfin1` / `hfin2` |
| `MEM r2 N` | `hr2N : r2 ∈ N` |
| `FST (split_normal_list L r f y z1) = r1` | `hr1 : (splitNormalListSpine L r f y z1).1 = r1` |
| `find_face L x = f` | `hfind : findFaceDarts L x = f` |
| `MEM v r2` / `MEM u r1` | `hv` / `hu` |
| `?s. contour_list L s ∧ ~(s=[]) ∧ HD s = u ∧ LAST s = v ∧ set_of_list s SUBSET set_of_list (flatten (filter (final_list L) (cat (replace r [SND split] N) [FST split])))` | `∃ s, ContourListSpine L s ∧ s ≠ [] ∧ s.head! = u ∧ s.getLast! = v ∧ setOfListSpine s ⊆ setOfListSpine ((replaceSpine r [(splitNormalListSpine L r f y z1).2] N ++ [(splitNormalListSpine L r f y z1).1]).filter (fun l => decide (finalListSpine L l))).flatten` |
| **（HOL 无此前提）** | **`(h4 : aq4Concl L hL)` —— 唯一附加槽（塔接口条件槽，非陈述改动；AQ4 落库后一行消）** |

**逐字对齐说明**：结论的 `replace` 段保留 HOL 的 `SND split`/`FST split` 字面
（不是 r2/r1 —— decl 51 的 HOL 陈述本来就没有 `SND = r2`）；r2 只作为「v 所在的
N-final 行」出现在前提。与 HOL 的唯一差 = 附加 `h4` 槽（DIFFERS，已报备）。

### 路线

1. `partsMemExists L hrnd hyr` 取含 y 的 part p，`lp = p.getLast!`；
2. **W8a-i** `aq12p_lastPartsMemFstSplit` 给 `lp ∈ r1`；
3. r1 的 Nodup（`aq1` + `uniqFlattenUniq` + canonical→f-split→hr1）与
   loopListSpine（`aq8w2b_fstMemRtran1` + `h4`，同上转运）；
4. `aqs_existsConnectedLoop` 造 r1 contour（u → lp）；
5. **`e_list_last` 内联**（HOL MEEIXJO:18 零命中，本文件 ~30 行自证）：
   `eList lp ∈ N.flatten`——`fList lp = nextEl r lp ∈ r`（`normalListPartsNextLast`）⇒
   `nList (fList lp) = eList lp`（`prevEl_nextEl` + 面相等）⇒ node 闭包
   （`nListPowEqNodeMapPow` + `pow_nodeMap_mem_node` + normal_list 合取 5）；
6. `aqs_existFinalListEList`（12O）给 findList 行 final；`memFindList1` +
   f_last 得 `fList (eList lp) ∈ FinalDartList N`；
7. SFlag contour（`hm.2.2 hf` 首合取）从 `fList (eList lp)` 到 v（v ∈ r2，
   r2 ∈ N、final ⇒ v ∈ FinalDartList）；
8. `contourListCat` 拼 `s1 ++ s`，junction = `aqs_oneStepEListLastY`（W7，50）；
9. 支撑：`r1 ⊆ target`（final r1 + 目标右段 `[FST split]`）；
   `FinalDartList N ⊆ target`（final 行 l ≠ r，`memReplaceOfNeMem` 保行）。

### 验收（真实计数）

- 岛编译 12Q：**RC=0 / error 0 / warning 0**（`logs/compile_12Q_v5.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0
  （`logs/ps_before_12Q.txt`）。
- 逐件探针：`ProbeAQ12W8aiiCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12Q`）
  **RC=0**，1 条 `#check` 全解析（含 `h4 : aq4Concl L hL` 槽），
  `logs/probe_aq12_w8aii.log`。
- **1/1 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；209 行 ≤ 250。
- `patch_12Q.diff`（**1 file changed, +209**）在 **HEAD `3ce3541a`** 上
  `git apply --check` **PASS**（编排者给 base `f2a0fcd6` 已前进；纯新增文件）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 消费点

- **W8a-ii 消费**：W8a-i（12P，lp ∈ r1）、12O 的 49/50、12G 的 30/33、
  `h4`（条件槽）、`aq1`/`aq8w2b_fstMemRtran1`、`partsMemExists`/`memPartsImp`、
  `normalListPartsNextLast`、`aq11_eListMemFlatten`/`memFindList1`、
  `memReplaceOfNeMem`。
- **W8a-ii 被消费**：**W9（decl 54 `exists_contour_combinatoric`）**——
  DAG: 54 ← 33,40,41,45,46,51,53。W8b（52–53）不依赖 51。
- **F2 进度**：W8a（i+ii）完成；下一波 **W8b = decls 52–53（205 HOL）**：
  `one_step_last_y_e_list` 31 / `exists_contour_fst_not_snd` 174。
- **源文件 sha256**：`81584a17f6ff2c3dc1767404da5578c6b6bef8e07324bf6502a121895d99bf33`（209 行）。

---

## W8b 交付（AQ12 叶 F2，decls 52–53）

### 首节：件目 + 实测行数 + 依赖

- **件目**：2 件 / 1 文件（`JcajyduAqLeaf12R.lean`）：
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 52 | `one_step_last_y_e_list`（31） | `aqs_oneStepLastYEList` |
  | 53 | `exists_contour_fst_not_snd`（174） | `aqs_existsContourFstNotSnd` |
- **实测**：**320 行 / 2 公开 + 3 private**（开工估 220–280；实测 345，压头注/空行后
  **320 = 上限**，未拆）。private：`aq12r_lpMemBetwn`、`aq12r_nextElLpMemFstSplit`、
  `aq12r_fstRowFacts`。
- **`h4 : aq4Concl` 槽：吃**（FST 行 loopListSpine；`aq8w2b_fstMemRtran1` + 第 4 槽）。
  DIFFERS：W5b/W6b/W8a-ii/W8b 吃，W7/W8a-i 不吃。AQ4 落库后一行消槽。
- **不依赖 decl 51**；只复用 W8a-i 的 `aq12p_betwnSubF1` / `aq12p_lastPartsMemFstSplit`
  与 W5a/W6a/W7 的公共件。

### 路线

1. **decl 52**：`one_step_list (eList lp) (nextEl r lp)` 取第二析取
   `nextEl r lp = fList (eList (eList lp)) = fList lp`；`eList_eList` + `← hlast`
   + `normalListPartsNextLast`（一行级）。
2. **decl 53**（角色与 decl 51 对调：`MEM r1 N`、`FST split = r2`）：
   - `nextEl r lp ∈ FST split`（新私件）：
     - `lp ∈ between r y z`（W8a-i 同款四支排除）；
     - 若 `lp ≠ prevEl z`：`aq10_eqMemNextElLast` + `aqs_lastBetwnEqPrev` 给
       `nextEl lp ∈ betwn y z`，再由 `aq12p_betwnSubF1` 落 f1 ⊆ FST split；
     - 若 `lp = prevEl z`：`partsFst`（lp,y 同 part）+ `fstEqPrevZtransV0` 给
       `FST y = FST z`，撞 **`aqs_fstYNeFstZ`**（8W2a 公开件）——排除。
   - r2 = FST split 的 Nodup（`aq1` + `uniqFlattenUniq`）与 loopListSpine
     （`aq8w2b_fstMemRtran1` + h4，canonical→f-split→hr2）；
   - SFlag contour u → eList lp（u ∈ r1 ∈ N final ⇒ FinalDart；eList lp ∈ FinalDart
     经内联 `e_list_last` + `aqs_existFinalListEList`）；
   - r2 contour `nextEl lp → v`（`existsConnectedLoop`）；
   - `contourListCat` 拼 `s ++ s2`；junction = 本文件 decl 52；
   - 支撑：s ⊆ FinalDartList N ⊆ target（`memReplaceOfNeMem`）；
     s2 ⊆ r2 = FST split ⊆ target（final r2 + 目标右段 `[FST split]`）。
- **陈述对表**：HOL 14 前提逐项对应（`MEM r1 N` / `FST split = r2` 位置与 HOL 一致；
  结论保留 `SND split`/`FST split` 字面）；唯一附加 = `h4` 条件槽（非陈述改动）。

### 验收（真实计数）

- 岛编译 12R：**RC=0 / error 0 / warning 0**（`logs/compile_12R_v4.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 1
  （他车道包装 + 本车道，实际 Lean 并发 = 2 ≤3；`logs/ps_before_12R.txt`）。
- 逐件探针：`ProbeAQ12W8bCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12R`）
  **RC=0**，2 条 `#check` 全解析（含 `h4 : aq4Concl L hL` 槽），
  `logs/probe_aq12_w8b.log`。
- **2/2 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；**320 行 = 上限**。
- `patch_12R.diff`（**1 file changed, +320**）在 **HEAD `26d49983`** 上
  `git apply --check` **PASS**（编排者给 base `319c6db8` 已前进；纯新增文件）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 消费点

- **W8b 消费**：W8a-i（12P）、decl 30/33（12G）、decl 49/52（12O/本文件）、
  `h4`（条件槽）、`aq1`/`aq8w2b_fstMemRtran1`、`aq8w2a_fstYNeFstZ`、
  `fstEqPrevZtransV0`、`aq10_eqMemNextElLast`、`aqs_lastBetwnEqPrev`、
  `partsFst`/`partsDarts`、`memReplaceOfNeMem`。
- **W8b 被消费**：**W9（decl 54 `exists_contour_combinatoric`，F2 最后一波）**——
  DAG: 54 ← 33,40,41,45,46,51,53。
- **F2 进度：W8b 完成；仅剩 W9 = decl 54（214 HOL）**。

- **源文件 sha256**：`9e6cc462fd63c051997885dc3b41921693a1052a459ff1278cd49d811ec6ff50`（320 行）。

---

## W9 交付（AQ12 叶 F2，decl 54）+ **F2 全段收口报告**

### 首节：件目 + 实测行数 + 依赖

- **件目**：1 件 / 1 文件（`JcajyduAqLeaf12S.lean`）：
  **`aqs_existsContourCombinatoric`**（HOL decl 54，AQ12.hl:2693-:2906，214 行）。
- **实测**：**174 行 / 1 公开 / 0 private**（开工估 180–280；实测 174，≤400，未拆）。
- **`h4 : aq4Concl` 槽：吃**（45/46/51/53/40/41 + 两条 loop 支的 FST/SND 行
  `loopListSpine`）。DIFFERS：W5b/W6b/W8a-ii/W8b/W9 吃，W7/W8a-i 不吃。
- **DAG 前置 33,40,41,45,46,51,53 全在库**；行来源分解用 `List.mem_append` +
  `memReplaceCases`（TowerBase:116 公开件）。

### 路线：9 支调度（r1/r2 各自 ∈ N / = SND / = FST）

| r1 \ r2 | ∈ N | = SND | = FST |
|---|---|---|---|
| **∈ N** | SFlag 首合取 | decl 45 | decl 53 |
| **= SND** | decl 46 | SND 行 existsConnectedLoop | decl 40 |
| **= FST** | decl 51 | decl 41 | FST 行 existsConnectedLoop |

- 每条引理按字面行实例化（SND/FST split 字面），结论目标逐字对齐 HOL 的
  `flatten(filter final (cat (replace r [SND split] N) [FST split]))`；
- (N,N) 支支撑走 `FinalDartList N ⊆ target`（`memReplaceOfNeMem`）；
  两条 loop 支支撑走「行 ∈ cat(...) 且 final」；
- 共享 `hmemS`/`hmemF`（canonical→f-split 转运）与 `hsplit_eq`。

### 验收（真实计数）

- 岛编译 12S：**RC=0 / error 0 / warning 0**（`logs/compile_12S_v2.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 1
  （他车道包装 + 本车道，实际并发 = 2 ≤3）。
- 逐件探针：`ProbeAQ12W9Check.lean`（完整导入闭包 = `import JcajyduAqLeaf12S`）
  **RC=0**，1 条 `#check` 全解析（`h4` 槽可见），`logs/probe_aq12_w9.log`。
- **1/1 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；174 行 ≤ 400。
- `patch_12S.diff`（**1 file changed, +174**）在 **HEAD `40f17cce`** 上
  `git apply --check` **PASS**（编排者给 base `87f93a8e` 已前进；纯新增文件）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

---

## ★ F2 全段收口报告（decls 34–54）

### 1. 分段完成度

- **F2 = decls 34–54（21 件 / 1,398 HOL）全部落地**（9 文件，W5a→W9 共 9 批）。
- **AQ13 直接前置 `exists_contour_combinatoric`（decl 54）已落**（`h4` 条件槽）。

### 2. 件数 / 行数 / 总比

| 文件 | 覆盖 decls | 公开件 | private | Lean 行 |
|---|---|---|---|---|
| `JcajyduAqLeaf12K.lean` | 34–39 | 6 | 0 | 157 |
| `JcajyduAqLeaf12L.lean` | 40–41 | 2 | 0 | 271 |
| `JcajyduAqLeaf12M.lean` | 42–44 | 3 | 0 | 141 |
| `JcajyduAqLeaf12N.lean` | 45–46 | 2 | 8 | 278 |
| `JcajyduAqLeaf12O.lean` | 47–50 | 4 | 2 | 281 |
| `JcajyduAqLeaf12P.lean` | 51 前置（+2 辅件） | 2 | 5 | 255 |
| `JcajyduAqLeaf12Q.lean` | 51 | 1 | 0 | 209 |
| `JcajyduAqLeaf12R.lean` | 52–53 | 2 | 3 | 320 |
| `JcajyduAqLeaf12S.lean` | 54 | 1 | 0 | 174 |
| **合计** | **34–54（21 件）+ 2 辅** | **23** | **18** | **2,086** |

- **HOL 1,398 → Lean 2,086 行（1.49×）**；23 公开件 = 21 个 HOL decl +
  2 个 W8a-i 辅助件（`aq12p_betwnSubF1` / `aq12p_lastPartsMemFstSplit`）；
  18 个 private 辅件。
- 全部 9 文件：岛编译 RC=0 / 0 error / 0 warning；逐件 `#print axioms` 均 = 标准三
  （零 sorryAx）。

### 3. 无条件件清单（14 个 HOL decl）

- **decls 34–39（W5a，12K）**：`aqs_yMemSplitSnd` / `aqs_nextYMemSplitSnd` /
  `aqs_oneStepYtran` / `aqs_zMemSplitSnd` / `aqs_oneStepZtran` /
  `aqs_prevZMemSplitSnd`；
- **decls 42–44（W6a，12M）**：`aqs_oneStepEListW` / `aqs_oneStepEListX` /
  `aqs_wMemSplitSnd`；
- **decls 47–50（W7，12O）**：`aqs_lastPartsYNotSList` /
  `aqs_lastPartsEListYNotSList` / `aqs_existFinalListEList` /
  `aqs_oneStepEListLastY`；
- **decl 52（W8b，12R）**：`aqs_oneStepLastYEList`。
- 另：`aq12p_betwnSubF1` / `aq12p_lastPartsMemFstSplit`（12P）无条件。

### 4. `h4 : aq4Concl` 条件槽件清单（7 个 HOL decl）

| decl | 件 | 文件 |
|---|---|---|
| 40 | `aqs_existsContourSndFst` | 12L |
| 41 | `aqs_existsContourFstSnd` | 12L |
| 45 | `aqs_existsContourSndNotFst` | 12N |
| 46 | `aqs_existsContourNotFstSnd` | 12N |
| 51 | `aqs_existsContourNotSndFst` | 12Q |
| 53 | `aqs_existsContourFstNotSnd` | 12R |
| 54 | `aqs_existsContourCombinatoric` | 12S |

- 槽来源统一：`aq8w2b_fstMemRtran1` / `sndMemRtran1` + `aq4Concl` 第 4 槽
  （FST/SND split 行 `loopListSpine`）。
- **AQ4 落库后消槽方式**：各消费点一行 `h4 := aq4 L hL`；**无需重造**。

### 5. 剩余范围（F3+）

- **F3 = decls 55–66（12 件 / 736 HOL）**：
  `next_el_power_trans_eq_f_v0`(44) / `s_list_subset_r` / `condition_s_list` /
  `next_mark_case_mem_v0` / `s_list_in_betwn`(93) / `s_list_in_rtrans` /
  `s_list_not_in_fst` / **`cat_fst_split_normal_parts`(261，最大 helper)** /
  `e_n_list` / `next_s_list_eq_rtrans`(66) / `power_next_s_list_eq_rtrans` /
  `condition_last_parts`。
- **decl 67 `AQ12_concl`**：已作为 `aq12Concl` 槽在 `JcajyduAqTowerBase`（无证明义务）。
- **decl 68 `AQ12` 主证（444 HOL）**：局部依赖 1,54,56,60,61,62,63,66,67
  （54 已落；其余属 F3）。
- **合计剩余证明工作量**：**13 件 / 1,180 HOL**（F3 12 件 + 主证 1 件）。

- **源文件 sha256**：`3c8d09ec25907928017996d55b033c007200eeaffd8b4a98cf046aa65e3868b9`（174 行）。

---

## F3 首波 W-F3a 交付（decls 55, 56, 57, 58, 63, 66）

### F3 拆分表（开工报价）

| 子波 | 文件 | decls | HOL | 估/实测 | 吃 h4? |
|---|---|---|---|---|---|
| **W-F3a** | `JcajyduAqLeaf12T` | 55, 56, 57, 58, 63, 66 | 170 | 估 ≤350 / **实测 204** | **否** |
| W-F3b | `JcajyduAqLeaf12U` | 59 `s_list_in_betwn`(93), 60 `s_list_in_rtrans`(22), 61 `s_list_not_in_fst`(35) | 150 | 估 220–300 | 否 |
| W-F3c | `JcajyduAqLeaf12V` | 62 `cat_fst_split_normal_parts`(261) | 261 | 估 300–400（单列一泼） | 否 |
| W-F3d | `JcajyduAqLeaf12W` | 64 `next_s_list_eq_rtrans`(66), 65 `power_next_s_list_eq_rtrans`(52) | 118 | 估 180–260 | 否 |
| W-F3e | — | decl 68 主证（444） | 444 | 后续 | 待侦察 |

**F3 全段不吃 `h4`**（sList/parts/indexf 层，不涉及 split 行 loopList）；
DIFFERS：F2 的 40/41/45/46/51/53/54 吃 h4，F3 不吃。

### 本波件目与路线（6 件 / 170 HOL → 204 行 / 6 公开 / 0 private）

| decl | Lean 件 | 路线 |
|---|---|---|
| 55 | `aqs_nextElPowerTransEqF` | `minNotEqImpEq`（minNumSpine）+ 标记合取 6（`nextEl r x = fList x`）+ `fListPowEqNextElPow`，逐步 `iterate_succ_apply` |
| 56 | `aqs_sListSubsetR` | `sList` 成员 = `(fList)^(i+1) x`（i < l'm）；`minNotEqImpEq` 给 = `(nextEl r)^(i+1) x`；`memPowerNextEl` |
| 57 | `aqs_conditionSList` | `indexfN` 给 `d = (nextEl r)^n w`（n = indexf w d）；55 换 `nextEl f`；`fListPowEqNextElPow` 给 `(fList)^(n+1) x`；`mem_map`+`mem_range` |
| 58 | `aqs_nextMarkCaseMem` | `aq10_indexfYLeZInR0` 给 `indexf w y < indexf w z`；零支 `indexfZeroEq` 给 `w = y`；非零支靠 antisym/add 挤 `0 < indexf z w < indexf z y`，`indexfBetwnEq` 落 between |
| 63 | `aqs_eListNList` | `nList` 定义 + `eList_eList`（一行级） |
| 66 | `aqs_conditionLastParts` | 双向：`partsNextUnlast` + `nextElPartsUnlast`（正向）；`partsNextLast`（反向） |

**陈述对表（命名代入）**：HOL 自由 `f/w/y/z/z1` 按具体项
`findFaceDarts L x` / `nextEl f x` / `lYSpine L r x` / `lZSpine L N r x` /
`prevEl r (lZSpine L N r x)` 实例化；decl 55/58 保留 `w` + 方程（与 HOL 同形），
56/57 用具体 `w`；`LAST` ↦ `getLast!`（非空时 `getLast!EqGetLast` 折算）。

### 验收（真实计数）

- 岛编译 12T：**RC=0 / error 0 / warning 0**（`logs/compile_12T_v3.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0
  （`logs/ps_before_12T.txt`）。
- 逐件探针：`ProbeAQ12F3aW0Check.lean`（完整导入闭包 = `import JcajyduAqLeaf12T`）
  **RC=0**，6 条 `#check` 全解析（`logs/probe_aq12_f3a_w0.log`）。
- **6/6 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx；
  `aqs_eListNList` 仅 `[propext, Quot.sound]`）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；**204 行 ≤ 350**。
- `patch_12T.diff`（**1 file changed, +204**）在 **HEAD `130079aa`** 上
  `git apply --check` **PASS**（编排者给 base `17147da6` 已前进；纯新增文件）。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 消费点 / F3 进度

- **本波消费**：`minNotEqImpEq`（MoreLemma2Aux）、`aq10_indexfYtransEqLm1` /
  `aq10_indexfYLeZInR0` / `aq10_nextMarkMemRTrans`（AQ7/AQ10 批）、
  `indexfN` / `indexfBetwnEq` / `indexfAddLeft` / `indexfAntisym` / `indexfRefl` /
  `indexfZeroEq`（TameList3）、`fListPowEqNextElPow`（ZIndexf）、
  `memPowerNextEl`（BetwnBase）、`partsNextUnlast` / `nextElPartsUnlast` /
  `partsNextLast`（MoreLemma2PartsFst / TameList9）。
- **本波被消费**：W-F3b 的 59（用 55/58）、60（用 59）、61（用 60）；
  W-F3d 的 64（用 57/59）、65（用 64）。
- **F3 进度：6/12 件落地**（55,56,57,58,63,66）；剩余 59/60/61（W-F3b）、
  62（W-F3c）、64/65（W-F3d）。
- **源文件 sha256**：`2ed42df95a8baf98145467a5e623d7f95d5440826a9b5b972ccbc911671a1fa8`（204 行）。

---

## W-F3b 交付（decls 59–61）

### 首节：件目 + 实测行数 + 依赖

- **件目**：3 件 / 1 文件（`JcajyduAqLeaf12U.lean`）：
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 59 | `s_list_in_betwn`（93） | `aqs_sListInBetwn` |
  | 60 | `s_list_in_rtrans`（22） | `aqs_sListInRtrans` |
  | 61 | `s_list_not_in_fst`（35） | `aqs_sListNotInFst` |
- **实测**：**206 行 / 3 公开 + 1 private**（开工估 220–300；实测 206，**≤350**）。
  private：`aq12u_memReplaceSpineOfMem`（replace 成员正投，12L/12N 同证）。
- **依赖**：55（`aqs_nextElPowerTransEqF`）/ 58 已落（12T）；
  **本波不吃 `h4`**（sList/parts/indexf 层）。DIFFERS：F2 的
  40/41/45/46/51/53/54 吃，F3 全段不吃。

### 路线

1. **59**（HOL 93 行 → Lean 短路线）：`d ∈ sList = (fList)^(i+1) x`（i < l'm）；
   55 换 `(nextEl r)^i w`（w = nextEl f x）→ `indexf w d = i`
   （`nextElnIndexf`）→ `i < indexf w y < indexf w z < |r|`
   （`aq10_indexfYtransEqLm1` + `aq10_indexfYLeZInR0` + `indexfLtSizel`）
   → `indexfAddLeft` 两次 + `indexfAntisym` 两次 → `0 < indexf z d < indexf z y`
   → `indexfBetwnEq` 落 `between r z y`。**未做 HOL 的逐支不等式/ARITH 链**。
2. **60**：59 给 `d ∈ between r z y`；canonical split.2 展开为
   `([z] ++ betwn r z y ++ [y]) ++ between f y z`，左段中间项直投；
   canonical→f-split 用 `pplhuljV0` 面相等。
3. **61**：反设 `d ∈ FST split`；60 给 `d ∈ SND split`；
   `ntrans1` 展开为 `replace r [S] N ++ [F]`，`aq1` 的 flatten Nodup 经
   `nodup_append` 给「replace 段 flatten ⊥ 单点段」；`S ∈ replace`
   （`r ∈ N`）+ `d ∈ F` ⇒ 矛盾。

### 验收（真实计数）

- 岛编译 12U：**RC=0 / error 0 / warning 0**（`logs/compile_12U_v4.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0
  （`logs/ps_before_12U.txt`）。
- 逐件探针：`ProbeAQ12F3bCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12U`）
  **RC=0**，3 条 `#check` 全解析（`logs/probe_aq12_f3b.log`）。
- **3/3 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；**206 行 ≤ 350**。
- `patch_12U.diff`（**1 file changed, +206**）在 **HEAD `4f495837`**（与编排者
  给定 base 一致，实测未移动）上 `git apply --check` **PASS**。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 消费点 / F3 进度

- **本波消费**：12T 的 55/58、`aq10_indexfYtransEqLm1` / `aq10_indexfYLeZInR0` /
  `aq10_nextMarkMemRTrans`、`indexfN`/`nextElnIndexf`/`indexfAddLeft`/
  `indexfAntisym`/`indexfBetwnEq`、`fListPowEqNextElPow`、`memPowerNextEl`、
  `ntrans1`、`aq1`、`List.nodup_append`、`pplhuljV0`。
- **本波被消费**：W-F3d 的 64（`next_s_list_eq_rtrans` 用 57/59）、65（用 64）。
- **F3 进度：9/12 件落地**（55,56,57,58,59,60,61,63,66）；剩余
  62（W-F3c，261 HOL 单列）与 64/65（W-F3d）。
- **源文件 sha256**：`4cbb3d1c1b08ec04afd53f99ac44b0065942c6ee62c2ce14cdc838ed809d8958`（206 行）。

---

## W-F3c 侦察与拆分（decl 62，**本轮不落 Lean / 不交 patch**）

> 按编排者 W-F3c 规则 1/2（「>400 先报拆分表；需要新辅助件先报」）：
> 侦察判 **需拆 + 需补边界 hH 辅助件**；本轮零文件、零 patch、主仓 zero change。

### 件目与依赖

- **件目**：decl 62 `cat_fst_split_normal_parts`（HOL AQ12.hl:3236-:3496，261 行）：
  `parts L (FST split) = rev(map block (betwn f y z)) ++ parts L f1`，
  其中 f1 = `[nextEl r y] ++ betwn r (nextEl r y) z1 ++ [z1]`。
- **直接依赖（全在库）**：`split1Unfold`（Split1F:38，FST = new1.reverse ++ f1）、
  `partsCat`（TameList9:1030）、`partsCharacterize`（8W2bC）、
  `aq8w2bC_partsRevFBetwnPure`（**条件槽版**，8W2bC:60）、
  `aq8w2d_partsRevFBetwnPure`（闭形版，8W2bD:390，见下方「不可直接用」）、
  `partsPure`/`partsImpure`（TameList9:817 / TameList33:109）、
  `ndSpine`（Split1B:231）、`splitNormalListSpine`（TameList17）、
  `aq10_nextMarkMemRTrans` / `pplhuljV0` / `aq1` / `sndMemRtran1` / `fstMemRtran1`。
- **不吃 `h4`**（parts 层，不涉及 split 行 loopList）。

### 关键侦察结论（必须报）

1. **闭形 `aq8w2d_partsRevFBetwnPure` 不能直接用**：它的块用
   `List.range' 1 (sz d)`（**含端点 sz**，sz = filter 计数），而 AQ12 的
   `ndSpine` 用 `range' 1 (filter 计数 - 1)`（HOL `upt 1 sz` 的 exclusive 语义）。
   实测 `#eval range' 1 3 = [1,2,3]`；故闭形块比 `ndSpine` 多一个
   `nList^sz d = d` 元素，二者不是同一列表。
2. **应改用条件槽版 `aq8w2bC_partsRevFBetwnPure`**：以
   `sz := fun d => (L.flatten.filter (t = d.1)).length - 1` 实例化，
   其块恰为 `ndSpine d`，结论恰为
   `(W.map (fun d => (ndSpine d).reverse)).reverse`（= HOL RHS 第一段）。
   它需要 **`hH` 边界判别**（每个块 p、x ∈ p、x ≠ g.getLast!：
   `nextEl g x ≠ fList(eList x) ↔ x = p.getLast!`）作为独立前提。
3. **`hH` 是缺失的新辅助件**：它不能由已落的 decl 66
   `aqs_conditionLastParts` 直接喂（66 需要 `p ∈ partsSpine L g`，而这里
   p 是「待证 part 列表」的块——循环依赖）。HOL 的 261 行主体正是直接算
   `nextEl g x` 的块内/块间/行尾三支（块内 `nList^[i-1]`、块边界
   `prevEl`、行尾撞 `nextEl g = fList`），并用到 `simple_hypermap` /
   `dart_of_card_node` / `count_node_face` / `lemma_node_nondegenerate` 深链。
   另需 `0 < sz`（node 计数 ≥ 2），应由 `GoodListNodesTl` 供。
4. `aqs_partsFBetwnPure`（8W1b:106）是**窗口 parts = 单点**件，
   **不是** `parts_rev_f_betwn_pure`，本件不用（避免第三次「已落别名」误判）。

### 拆分表

| 子波 | 文件（建议） | 内容 | 估行 | 前置 |
|---|---|---|---|---|
| **W-F3c-i** | `JcajyduAqLeaf12V` | 新辅助件 `aq12v_hH`（g = new1.reverse 的块边界判别：块内/块间/行尾三支）+ `g ≠ []` / `g.Nodup` / `0 < sz` 三前置 + `aq12v_partsNew1Rev`（用 `aq8w2bC` 条件槽实例化得 parts(new1.reverse) = 块反序） | 200–300 | 55/57/58/59（已落）+ `partsCharacterize`/`partsPure`/`partsImpure` 族 |
| **W-F3c-ii** | `JcajyduAqLeaf12W` | decl 62 装配：`split1Unfold` + `partsCat`（junction 条件的三支 case：`y1=z1`/`y1≠z1` 等）+ `aq12v_partsNew1Rev` + 块形改写 `(ndSpine d).reverse` 对表 | 100–160 | W-F3c-i |

合计 300–460 行 > 400 ⇒ **拆**。W-F3c-i 的 hH 是唯一新数学缺口；其余全为装配。

### 本轮状态

- **零 Lean 文件、零 patch**；主仓 tracked 零改动；未生成 12V。
- 侦察证据：`#eval List.range' 1 3 = [1,2,3]`；`ndSpine` 定义
  （`range' 1 (filter 计数 - 1)`）；`aq8w2d`/`aq8w2bC` 签名逐行核对；
  `partsCat`/`partsCharacterize`/`partsPure`/`partsImpure` 全 #check 通过。
- 下一步：请编排者放行 **W-F3c-i（12V）**（或指定把 hH 并入 12V 一并做）。

---

## W-F3c-i 交付（12V，decl 62 前置：hH + 三前置 + partsNew1Rev）

### 首节：件目 + 实测行数

| 件 | 内容 |
|---|---|
| `aq12v_hH` | 块边界判别（HOL 261 行主体；块长 `count-1` 的移位重推） |
| `aq12v_szPos` | `0 < count-1`（`two_le_sz_of_restricted` 直取） |
| `aq12v_gNe` | `g ≠ []`（窗口非空 + 块非空） |
| `aq12v_gNodup` | `g.Nodup`（`aq1_split1Nodup` + `split1Unfold` 前缀） |
| `aq12v_partsNew1Rev` | `aq8w2bC_partsRevFBetwnSplit` 的 `sz := count-1` 实例化 |

- **实测 446 行 / 5 公开 / 13 private**。**超出派单估 200–300**（原因：hH 三支本体
  ~230 行 + 块代数私件 ~80；仍 **< 450 止损线**）。未拆（hH 并入 12V 已获批）。

### 1. hH 槽 `#check` 对照（与 `aq8w2bC` 槽逐字同形）

`ProbeAQ12F3ciCheck.lean` 实测（`logs/probe_aq12_f3ci.log`）：

```
aq8w2bC_partsRevFBetwnPure : ∀ (L) (W) (sz) (g),
  g = (List.map (fun d => List.map (fun i => (nList L)^[i] d) (List.range' 1 (sz d))) W).flatten.reverse →
    g ≠ [] → g.Nodup → (∀ d ∈ W, 0 < sz d) →
      (∀ p ∈ (List.map (fun d => List.map (fun i => (nList L)^[i] d)
            (List.range' 1 (sz d)).reverse) W).reverse,
        ∀ d ∈ p, d ≠ g.getLast! →
          (nextEl g d ≠ fList L (eList d) ↔ d = p.getLast!)) →
      partsSpine L g = (List.map ... W).reverse

aq12v_hH : ... (上下文 hm/hf/W 窗口定义/g 定义/hun/hpos) →
      ∀ p ∈ (List.map (fun d => List.map (fun i => (nList L)^[i] d)
            (List.range' 1 ((filter (t = d.1) L.flatten).length - 1)).reverse) W).reverse,
        ∀ d ∈ p, d ≠ g.getLast! →
          (nextEl g d ≠ fList L (eList d) ↔ d = p.getLast!)
```

**逐字同形**：把 `aq8w2bC` 的 `sz` 以 `fun d => (L.flatten.filter (t = d.1)).length - 1`
代入，其 hH 槽（`∀ p ∈ ...reverse, ∀ d ∈ p, d ≠ g.getLast! → ...`）与 `aq12v_hH`
结论**逐 token 一致**（仅 `sz d` 展开为 `count-1`）。`aq12v_hH` 的额外参数
（hm/hf/W 窗口等式/g 等式/hun/hpos）全部是**证明用上下文**，槽本身零增删。

### 2. `0 < sz` 供给链（防下游踩坑）

- `two_le_sz_of_restricted (L) (hL) (hgn) (hrestr : (hypermapOfList L hL).IsRestricted)
  (hx : x ∈ (hypermapOfList L hL).darts) : 2 ≤ (L.flatten.filter (t = x.1)).length`
  （Split1B:339）。
- **`IsRestricted` 取法**：`hm.1.1`（`MarkedListSpineFull` → `MarkedListSpine` 的
  第 1 合取 = `(hypermapOfList L hL).IsRestricted`），**不是** `hL.1`（darts Nodup）
  也**不是** `hL.2.x`；`nodeNondegenerate` 是该结构的字段（`hm.1.1.nodeNondegenerate`）。
- **`d ∈ darts` 取法**：窗口 `W = between (findFaceDarts L x) y z` ⇒
  `d ∈ W → d ∈ findFaceDarts L x`（`betwnMem`）⇒
  `mem_darts_of_mem_findFace L hdf : d ∈ listOfDarts L` ⇒
  `List.mem_toFinset.mpr` 转 darts。
- 故 `aq12v_szPos` 只需 `hrestr = hm.1.1` + `hW : W ⊆ listOfDarts`；无额外 GoodList 合取。

### 3. 移位收益（相对 `aq8w2d_hH` 的 count 块）

- `aq12v_hH` **不复制 `aq8w2d_hH` 的 `hsz`**：`hsz`（`sz = count`）在 count-1 实例化下
  不可满足，本文件直接从 `two_le_sz_of_restricted` 取 `0 < count-1`。
- **端点项消失**：count 块尾支的首元是 `nList^count x' = x'`（`pow_card_node_apply_self`）；
  count-1 块首变为 `nList^(count-1) x' = nodeMap.symm x'`（`nodeMap^count = id` +
  `Equiv.symm_apply_eq`）。因此 B1 的"下一块首 = 窗口元素 x'"不再成立，需补
  **几何支** `d ∉ W`（d = nodeMap w 且 w ∈ W；若 d ∈ W 则 `Simple` 在 w 处塌成
  d = w，撞 `nodeNondegenerate`），再由 `d ∉ W` 得 `x' ≠ d` ⇒
  `w ≠ nodeMap.symm x'`。**该支是移位块长带来的唯一新增数学**，已显式落在
  `aq12v_hH` B1。
- B2（块内非尾）两支不变（`nextEl = nList^(j-1) w`，`2 ≤ j ≤ count-1`），
  证明与 `aq8w2d_hH` 同构。

### 验收（真实计数）

- 岛编译 12V：**RC=0 / error 0 / warning 0**（`logs/compile_12V_v6.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0。
- 逐件探针：`ProbeAQ12F3ciCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12V`）
  **RC=0**，5 条 `#check` 全解析（`logs/probe_aq12_f3ci.log`）。
- **5/5 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`**（零 sorryAx；
  `aq12v_gNe` 仅 `[propext, Quot.sound]`）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**（仅头注纪律句与
  `#print axioms` 行）；comment-depth max 1 / final 0；**446 行**（<450 止损线）。
- `patch_12V.diff`（**1 file changed, +446**）在 **HEAD `73f058d3`**（与编排者
  给定 base 一致）上 `git apply --check` **PASS**。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 消费点 / F3 进度

- **本波消费**：`aq8w2bC_partsRevFBetwnPure`（条件槽版）、`aq8w2b_blockNonnil`、
  `aq8w2bB_flattenEq`、`aq4_prevElMapUpt`、`la7_nextEl_reverse`、
  `nListPowEqNodeMapPow`/`nListMemDarts`/`szEqNodeCard`/`two_le_sz_of_restricted`、
  `pow_card_node_apply_self`、`simpleHypermapList`、`faceOfList`、
  `aq1_split1Nodup`/`split1Unfold`、`nextElCatLast1`/`nextElCat2`。
- **本波被消费**：**W-F3c-ii（12W）decl 62 装配**：`split1Unfold` + `partsCat`
  junction 三支 + `aq12v_partsNew1Rev` + 块形改写。
- **F3 进度：9/12 件落地 + 12V 前置（decl 62 本体仍待 12W）**；
  64/65（W-F3d）与 decl 68 主证在后。
- **源文件 sha256**：`7e4198c91ad9d07f5e8fb8cba53201c072fed543d8d5918b3d69391204706762`（446 行）。

---

## W-F3c-ii 交付（12W，decl 62 `cat_fst_split_normal_parts` 装配）

### 首节：件目 + 实测行数

- **件目**：1 件 / 1 文件（`JcajyduAqLeaf12W.lean`）：
  **`aq12w_catFstSplitNormalParts`**（HOL decl 62，AQ12.hl:3236-:3496，261 行）。
- **实测 217 行 / 1 公开 / 6 private**（估 100–160；实际 217，仍 ≤280）。
- **不吃 h4**（parts 层）。
- **接口与 12V 对齐**：`aq12v_partsNew1Rev` 的块形 `(range' 1 (count-1))` 与 HOL
  `rev(upt 1 sz)`（`upt` exclusive）逐位一致，块形改写只需
  `simp only [ndSpine, List.map_reverse]`；**无不对齐点**。

### 装配路线

1. `split1Unfold`（+ `nextEl (prevEl l'Z) = l'Z`）给
   `FST = g ++ f1`，`g = ((W.map ndSpine).flatten).reverse`，`W = between f y z`，
   `f1 = [nextEl y] ++ between r (nextEl y) (prevEl z) ++ [prevEl z]`。
2. **junction 支**（`partsCat` 的 `hne`）：`g.getLast! = nList (W.head!)`
   （`W.head! = nextEl f y`，`ndSpine` 块首 `nList`）；`eList (g.getLast!) = l'Y`
   （`nList` 定义 + `prevEl_nextEl`）；`nextEl FST (g.getLast!) = nextEl r l'Y`
   （`nextElCatLast1` + f1 头）；故 `hne` 由 **`nextRNotEqF`** 直取。
   **HOL 的 `y1 = z1` 三支 case split 不需要**（`eList(g.getLast!) = l'Y` 无条件成立）。
3. `partsCat`（`hruv/hx/hu/hv/hne/hun`）+ `aq12v_partsNew1Rev`（12V，`W` 非空支）；
   `parts g` 由 12V 给 `(W.map (range' 反序块)).reverse`，最后
   `simp only [ndSpine, List.map_reverse]` 与 HOL 的 `(ndSpine d).reverse` 块形对齐。
4. **窗口空支**：`W = [] ⇒ g = [] ⇒ FST = f1`，两边化简为 `parts f1`（`simp`）。

### 陈述对表（HOL decl 62 → Lean）

| HOL | Lean |
|---|---|
| `good_list L` / `good_list_nodes L` / `marked_list L N r x` / `~final_list L r` | `hL` / `hgn` / `hm` / `hf` |
| `parts L (FST (split_normal_list L r (find_face L x) (l'y L r x) (prev_el r (l'z L N r x))))` | `partsSpine L (splitNormalListSpine L r (findFaceDarts L x) (lYSpine L r x) (prevEl r (lZSpine L N r x))).1` |
| `rev (map (fun x => map (fun i => n_list^i x) (rev(upt 1 (sizel (filter (t = FST x) (flatten L)))))) (betwn (find_face L x) (l'y) (l'z)))` | `((between (findFaceDarts L x) (lYSpine L r x) (lZSpine L N r x)).map (fun d => (ndSpine L d).reverse)).reverse`（`upt` exclusive ⇒ 块 = `(ndSpine d).reverse`） |
| `parts L (APPEND [next_el r (l'y)] (APPEND (betwn r (next_el r (l'y)) (prev_el r (l'z))) [(prev_el r (l'z))]))` | `partsSpine L ([nextEl r (lYSpine L r x)] ++ between r (nextEl r (lYSpine L r x)) (prevEl r (lZSpine L N r x)) ++ [prevEl r (lZSpine L N r x)])` |

### 验收（真实计数）

- 岛编译 12W：**RC=0 / error 0 / warning 0**（`logs/compile_12W_v5.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0
  （`logs/ps_before_12W.txt`）。
- 逐件探针：`ProbeAQ12F3ciiCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12W`）
  **RC=0**，1 条 `#check` 全解析（`logs/probe_aq12_f3cii.log`）。
- **1/1 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**；comment-depth max 1 / final 0；
  **217 行 ≤ 280**。
- `patch_12W.diff`（**1 file changed, +217**）在 **HEAD `11af9e72`**（与编排者给定
  base 一致）上 `git apply --check` **PASS**。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### 消费点 / F3 进度

- **本波消费**：`split1Unfold`、`partsCat`、`aq1_split1Nodup`、`HD_BETWN2`、
  `nextRNotEqF`、`nextElCatLast1`、`prevEl_nextEl`、`ndSpine`、
  12V 的 `aq12v_partsNew1Rev`/`aq12v_gNe`/`aq12v_szPos`。
- **本波被消费**：AQ12 主证（decl 68）经 decl 62；F3 剩余仅 64/65（W-F3d）。
- **F3 进度：10/12 件落地**（55–62 全部 + 63/66）；剩余 64 `next_s_list_eq_rtrans`
  与 65 `power_next_s_list_eq_rtrans`（W-F3d）。
- **源文件 sha256**：`3955984d9e9fe4e7c715846186fe2f3af011447c003ce26b3b81a6bbe9f09661`（217 行）。

---

## W-F3d 交付（12X，decls 64–65）——**F3 全段（55–66）收口**

### 首节：件目 + 实测行数

- **件目**：2 件 / 1 文件（`JcajyduAqLeaf12X.lean`）：
  | decl | HOL 名称（行数） | Lean 件 |
  |---|---|---|
  | 64 | `next_s_list_eq_rtrans`（66） | `aqs_nextSListEqRtrans` |
  | 65 | `power_next_s_list_eq_rtrans`（52） | `aqs_powerNextSListEqRtrans` |
- **实测 200 行 / 2 公开 / 2 private**（估 130–180；实测 200，≤350）。**不吃 h4**。
- 依赖 57/59（12T/12U，已落）；额外 import 12E（`aqs_lastBetwnEqPrev` 语境，实际
  块尾支用 `nextLastBetwn`，未直接消费该件）。

### 1. 64 的严格 `<`（与 HOL 逐字对齐，未放宽）

- 陈述：`d ∈ r → indexf w d r < indexf w (lYSpine) r → nextEl (rtrans 1) d = nextEl r d`，
  `w := nextEl (findFaceDarts L x) x`。
- **保持严格 `<`，未出现 `≤` 放宽**；`d = betwn.getLast!` 的块尾支仍在 64 内处理
  （该支严格不等式仍成立：`indexf w (prevEl y) < indexf w y`），两边都归约到 `y`
  （`nextLastBetwn`）。`indexf w d = indexf w y` 的右端点情形不进 64（`y ∉ betwn`）。
- 路线：`condition_s_list`（57）→ `sListInBetwn`（59）给 `d ∈ betwn r z y`；
  `rtrans 1 = SND = f2 ++ new2`（`f2 = ([z] ++ betwn r z y) ++ [y]`）；
  `nextElCat1` ×2（SND→f2→[z]++B）+ 块尾 `nextElCatLast1` / 非尾 `nextElCat2`
  + `aq10_nextElBetwnSame` + `aq10_eqMemNextElLast`。

### 2. 65 的显式上界与 step 两条前提

- **陈述含显式前提 `∀ n : ℕ, n ≤ lMSpine L r x → ...`**（下游 decl 68 可直接实例化）。
- 归纳形状：base `rfl`；step（`n → n+1`）在 `ih : (nextEl S)^n w = (nextEl r)^n w`
  下用 **64 于 `d := (nextEl r)^n w`**，两条同成立前提：
  - `indexf w d = n`（`nextElnIndexf`，需 `n < |r|`，由 `n < l'm ≤ |r|`）；
  - `indexf w d < l'm`（`aq10_indexfYtransEqLm1` + `n+1 ≤ l'm`）。
  然后 `iterate_succ_apply'` 两次 + `ih` + `hstep` 收口。

### 3. 陈述对表（HOL 自由变量具体化）

| HOL 自由变量/前提 | Lean |
|---|---|
| `find_face L x = f` | `findFaceDarts L x`（直接代入，无方程） |
| `next_el f x = w` | `nextEl (findFaceDarts L x) x`（直接代入） |
| `l'y L r x = y` / `l'z L N r x = z` | `lYSpine L r x` / `lZSpine L N r x` |
| `prev_el r z = z1` | `prevEl r (lZSpine L N r x)` |
| 64 前提 `MEM d r` / `indexf w d r < indexf w y r` | `hd : d ∈ r` / `hlt : indexf w d r < indexf w (lYSpine) r` |
| 65 前提 `!n. n <= l'm` | `∀ n, n ≤ lMSpine L r x`（**显式**） |
| 64 结论 `next_el (rtrans 1) d = next_el r d` | `nextEl (rtransSpine L N r x 1) d = nextEl r d` |
| 65 结论 `((next_el (rtrans 1)) POWER n) w = ((next_el r) POWER n) w` | `(nextEl (rtransSpine L N r x 1))^[n] w = (nextEl r)^[n] w` |

### 验收（真实计数）

- 岛编译 12X：**RC=0 / error 0 / warning 0**（`logs/compile_12X_v3.log`；
  `grep -c error` = 0，`grep -c warning` = 0）；起编前 `ps` 计数 = 0
  （`logs/ps_before_12X.txt`）。
- 逐件探针：`ProbeAQ12F3dCheck.lean`（完整导入闭包 = `import JcajyduAqLeaf12X`）
  **RC=0**，2 条 `#check` 全解析（`logs/probe_aq12_f3d.log`）。
- **2/2 `#print axioms` = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- 禁词：`sorry`/`admit`/`native_decide`/`axiom` **零声明**；comment-depth max 1 / final 0；
  **200 行 ≤ 350**。
- `patch_12X.diff`（**1 file changed, +200**）在 **HEAD `542f3cae`**（与编排者给定
  base 一致）上 `git apply --check` **PASS**。
- 主仓 tracked 零改动（`git status --porcelain -uno` = 0 行）。

### ★ F3 全段（decls 55–66）收口

- **12/12 件全部落地**：55–58/63/66（12T，W-F3a）、59–61（12U，W-F3b）、
  62（12V+12W，W-F3c）、64/65（12X，W-F3d）。
- 各批件数/行数：12T 204 / 12U 206 / 12V 446 / 12W 217 / 12X 200；
  **F3 合计 1,273 行**（HOL 736 → 1.73×；含 12V 的 hH 前置超出派单估的部分）。
- 全部岛编译 RC=0 / 0 error / 0 warning；逐件标准三、零 sorryAx。
- **F3+ 剩余**：decl 67 `AQ12_concl`（已是 TowerBase `aq12Concl` 槽，无证明义务）；
  **decl 68 主证（444 HOL）** = AQ12 叶最后一件。
- **源文件 sha256**：`9cf26c682e11701f1d3b434b8feb62e40ef4e6aca3ed01fe02e2a161735bfb13`（200 行）。

---

## W-F3e 侦察与拆分（decl 68 主证，**本轮不落 Lean / 不交 patch**）

> 按编排者 W-F3e 规则 1/3（「先报件目与骨架；>450 困难先报拆分表，不许硬塞」）：
> 侦察判 **需拆**；本轮零文件、零 patch、主仓 tracked 零改动。

### 件目与目标

- **decl 68 `AQ12`**（HOL AQ12.hl:3649-:4092，444 行）。
- Lean 目标：`aq12Concl`（TowerBase:307）= `∀ N r x, hgn → hm →
  finalListSpine L (rtransSpine L N r x 1) → FlagListSpine L (ntransSpine L N r x 1)`
  （HOL `AQ12_concl` 逐字对应；`FlagListSpine` 已在 TameList13:243）。
- 局部依赖 1,54,56,60,61,62,63,66,67 全在库（67 = `aq12Concl` 槽）。

### 证明骨架（主证 case 结构）

1. **`by_cases hfin : finalListSpine L r`**
   - **final 支**：`ntransId`/`rtransId` ⇒ `ntrans 1 = N`、`rtrans 1 = r`；
     `hfinRtrans` 即 `final r`；目标 `FlagListSpine L N` 由 `hm.2.1 hfin`
     （MarkedListSpineFull 的 final→Flag 合取）直取。~5 行。
   - **¬final 支**：`ntrans1` ⇒ `ntrans 1 = replace r [S] N ++ [F]`；
     `rtransSplit` ⇒ `rtrans 1 = S`；故 **`hfinRtrans : finalListSpine L S`**。
     目标 `FlagListSpine L (replace r [S] N ++ [F])` 分两合取。
2. **合取 1（final dart 间 contour）**：
   `u,v ∈ FinalDartList N'` 展开为 r1/r2（∈N'、final、u∈r1、v∈r2），
   调用 **`aqs_existsContourCombinatoric`（decl 54）**：
   ```
   h4 := aq4 L hL   -- ★ 唯一消槽接线点
   ```
   （main 只直接调 54；40/41/45/46/51/53 的 h4 槽由 54 内部以同一 h4 传递，
   不在 main 再消。）结论支撑 = `flatten(filter final (replace r [S] N ++ [F]))`
   恰为 N' 的 FinalDartList。
3. **合取 2（`eList y` 条款）**：`y = LAST p`、`p ∈ parts r'`、`r' ∈ N'`、
   `¬final r'` ⇒ `eList y ∈ FinalDartList N'`。按 r' 三源：
   - **r' ∈ N（r'≠r）**：marked_list 的 `s_flag_list` 第二合取；先证 `y ∉ sList`：
     反设 → `s_list_subset_r`(56) 给 y∈r；y∈r'（parts⊆行）；两行同属 N 有公共元
     撞 `N.flatten.Nodup` ⇒ r'=r 矛盾。再分 `eList y ∈ sList`（经 `s_list_in_rtrans`
     (60) 落 S，final ⇒ FinalDart N'）/ `∈ FinalDart N`（行 l final、l≠r ⇒ l∈replace）。
   - **r' = S**：`¬final S` 撞 **hfinRtrans : final S**（~5 行）。
   - **r' = F**：`cat_fst_split_normal_parts`(62) 把 parts F 分为「窗口块 ++ parts f1」；
     块支 / f1 支分别用 `condition_last_parts`(66) 两次 + `fstEqNextYtransV0` /
     `fstEqPrevZtransV0` + `aqs_fstYNeFstZ`/`qrdyxyjList` + `nextCatBetwnSame` +
     `fListInjDarts` 收口。**最大支**。

### 拆分表（>450 风险，先报）

| 子波 | 文件（建议） | 内容 | 估行 |
|---|---|---|---|
| **W-F3e-i** | `JcajyduAqLeaf12Y` | 主证骨架 + final 支 + 合取 1（含 `h4 := aq4 L hL` 消槽行，单独标注） | 160–240 |
| **W-F3e-ii** | `JcajyduAqLeaf12Z` | 合取 2 的 N/S 两支（sList 排除 + S-final 收口） | 120–180 |
| **W-F3e-iii** | `JcajyduAqLeaf12AA` | 合取 2 的 F 支（62 分解 + 66 两次 + FST_EQ/QRDYXYJ/F_LIST_INJ） | 220–320 |

合计 500–740 > 450 ⇒ **拆**。三块均不吃新的 h4（只有 W-F3e-i 的 decl 54 调用点消槽）。

### 依赖实测（全在库）

`ntransId`/`rtransId`（Red2Trans）、`aqs_existsContourCombinatoric`（12S）、
`s_list_subset_r`/`s_list_in_rtrans`（12T/12U）、`cat_fst_split_normal_parts`（12W）、
`aqs_conditionLastParts`（12T）、`fstEqNextYtransV0`/`fstEqPrevZtransV0`（8W05）、
`aqs_fstYNeFstZ`（8W2a）/`qrdyxyjList`（TameList18）、`nextCatBetwnSame`（8W0）、
`fListInjDarts`（Split1B）、`partsUniqNonnil`（MoreLemma2Island3）、
`prevRNotEqF`（Split1C）、`normalListDartsOfListMem` 族。

### 本轮状态

- **零 Lean 文件、零 patch**；主仓 tracked 零改动；未生成 12Y。
- 下一步：请编排者放行 **W-F3e-i（12Y）**（或指定合并顺序）。

---

## W-F3e-i（JcajyduAqLeaf12Y）—— decl 68 主证骨架 + final 支 + 合取 1 ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf12Y.lean`（**105 行**，1 theorem，0 private）。
- **patch**：`patch_12Y.diff`（new file，111 行）。`git apply --check` **PASS** @ HEAD `cc76cafe`
  （派单基线 `49c31481` 已被他波推进；纯新增文件，无冲突）。
- **范围**：只做 `AQ12_concl` 首合取（`flag_list` 合取 1）。**12Y 不宣称 aq12 收口**；
  合取 2 的 N/S 支 → 12Z，F 支 → 12AA。
- **本件不吃 `h4` 前提**（定理陈述里无 `aq4Concl`）；它只**消费**已落库的 `aq4`。

### ★ AQ4 落库后此处首次消槽（唯一消槽行，编排者核销用）

源码（12Y 非 final 支，decl 54 调用点，`★` 注释同款）：

```lean
-- ★ AQ4 消槽点（W-F3e-i 唯一消槽）：`h4 : aq4Concl L hL := aq4 L hL`
--   （`aq4` 于 JcajyduAqLeaf4W3b.lean:28 落地；此处为 AQ12 叶首个也是
--   最后一个 h4 消费点，7 个 h4 条件槽件的消费链在此收束。）
obtain ⟨s, hcs, hne, hhd, hlast, hsub⟩ :=
  aqs_existsContourCombinatoric L hL hgn (aq4 L hL) hm hfin
    (findFaceDarts L x) rfl rfl rfl hfin1 hfin2 (hn ▸ hl1N) (hn ▸ hl2N)
    rfl hv2 hu1
```

- 消槽实参 = **`aq4 L hL`**（`aq4 : ∀ L hL, aq4Concl L hL`，`JcajyduAqLeaf4W3b.lean:28`，
  探针 `#check`/`#print axioms aq4` = 标准三，见 `logs/probe_12Y.log`）。
- **链式收束**：12S（decl 54）是 AQ12 内最后一个携带 `h4` 前提的件，其唯一消费者
  即本件 ⇒ 7 个 h4 条件槽件（40/41/45/46/51/53/54）**不再有未消槽的消费点**。
  （54 内部把同一 h4 传给 40/41/45/46/51/53；main 不再逐一消。）

### `aq12Concl` 陈述对表（TowerBase:307 逐字一致）

| 层 | 陈述 |
|---|---|
| `aq12Concl`（TowerBase:307） | `∀ N r x, GoodListNodesTl L hL → MarkedListSpineFull hL N r x → finalListSpine L (rtransSpine L N r x 1) → FlagListSpine L (ntransSpine L N r x 1)` |
| `FlagListSpine`（TameList13:243） | `合取1 ∧ 合取2`；合取1 = `∀ u ∈ FinalDartListSpine L N, ∀ v ∈ …, ∃ s, ContourListSpine L s ∧ s ≠ [] ∧ s.head! = u ∧ s.getLast! = v ∧ ∀ z ∈ s, z ∈ FinalDartListSpine L N` |
| 本件 `aq12y_flagListConjunctOne` | **合取1 逐字**，仅把 `N` 具体化为 `ntransSpine L N r x 1`（`hgn`/`hm` 前提同形） |

**比骨架报告更省的一条（机器证据支撑）**：合取 1 **不需要** `finalListSpine L (rtrans 1)`
前提——final 支用 `hfin : finalListSpine L r`（`ntransId` ⇒ `ntrans 1 = N`），非 final 支
只用行 r1/r2 ∈ `filter final` 的 final。HOL 主证同此：`hfinal` 只喂合取 2 的
r'=rtrans 槽（12Z/12AA）。故 `hfinRtrans : finalListSpine L S` 的推导留给 12Z 的 S 支。

### final 支投影路径（下游复用）

`hm : MarkedListSpineFull hL N r x` 定义（TameList13:268）=
`MarkedListSpine hL N r x ∧ (finalListSpine L r → FlagListSpine L N) ∧ (¬finalListSpine L r → SFlagListSpine L N r x)`
⇒ **`hm.2.1 hfin : FlagListSpine L N`**，其 **`.1`** 即首合取：
`exact (hm.2.1 hfin).1 u hu v hv`（`hfin : finalListSpine L r`，先用
`ntransId L N r x hfin` 在 `hu hv ⊢` 上改写 `ntrans 1 → N`）。

### 非 final 支接线（可复跑）

1. `hfindcanon : findFaceDarts L (lYSpine L r x) = findFaceDarts L x`
   （`aq10_memFindFaceImpFacesEq` + `pplhuljV0`）；
2. `hsplit_eq` 把 `ntrans1` 的 canonical split 改写成 f-split；
3. `hn : ntrans 1 = replace r [S_f] N ++ [F_f]`（`ntrans1` + `hsplit_eq`）；
4. `u/v ∈ FinalDartList (ntrans 1)` 解包为 `l1/l2`（`mem_flatten` + `mem_filter` +
   `decide_eq_true_iff`）；`hn ▸ hl1N` 把行成员转到 `replace … ++ …`；
5. decl 54 实例 `f := findFaceDarts L x`，`z/y/z1` 取 `rfl rfl rfl`；
6. 支撑：`rw [hn]` 后 `exact hsub hz`（`setOfListSpine` 展开即 List 成员，
   `FinalDartListSpine` = `(filter final).flatten`）。

### 验收证据（实测）

- **岛编译** `logs/compile_12Y.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.42 s real / 峰值 RSS **6,051,971,072 B**；编译前 `ps aux | grep 'lake env lean'` = **0**
  （另见他车道 `lean --run` ×2，实际 Lean 并发 = 1）。
- **文件尾 `#print axioms`**（编译即执行）：
  `'Kepler.Text.TameSpine.aq12y_flagListConjunctOne' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **探针** `logs/probe_12Y.log`（`ProbeAQ12F3eiCheck.lean`，RC=0）：本件 + `aq4` 均标准三；
  还原样打印 `aqs_existsContourCombinatoric`（h4 槽形状）、`ntransId`、`ntrans1`。
- **卫生**：禁词（sorry/admit/native_decide/axiom 声明）= **0**；comment 深度 max=1 / 末=0；
  主仓 tracked 改动 = **0**（`git status --porcelain` 空；HEAD `cc76cafe`）。

---

## W-F3e-ii（JcajyduAqLeaf12Z）—— 合取 2 的 N/S 两支 ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf12Z.lean`（**170 行**，1 public theorem + 2 private）。
- **patch**：`patch_12Z.diff`（new file，176 行）。`git apply --check` **PASS** @ HEAD `d39b2063`
  （派单基线 `da5dd55a` 已被他波推进；纯新增文件，无冲突）。
- **范围**：`FlagListSpine` **第二合取**在非 final 支、`r' ∈ replace r [S_f] N`
  （N∪{S} 段）上的片段。F 支（`r' = F_f`）→ 12AA；final 支（`ntransId` + `hm.2.1 hfin`）
  → 总装（一行投影）。

### 陈述对表

`aq12Concl`（TowerBase:307）第二合取 = `∀ r' p y, y = p.getLast! → p ∈ parts r' →
r' ∈ ntrans 1 → ¬final r' → eList y ∈ FinalDart (ntrans 1)`；
本件 = 同形，`r' ∈ ntrans 1` 换成 **`r' ∈ replaceSpine r [S_f] N`**（`S_f` = f-split 的
`.2`，与 12Y/12W 同写形），并显式给出非 final 支前提 `hf` 与
`hfinRtrans : finalListSpine L (rtransSpine L N r x 1)`。

### ⭐ `hfinRtrans` 新接口（本件唯一接口，来源已写清）

```lean
have hrtrans : rtransSpine L N r x 1
    = (splitNormalListSpine L r (findFaceDarts L x) (lYSpine L r x)
        (prevEl r (lZSpine L N r x))).2 := by
  show ((transformListSpine L x)^[1] (N, r)).2 = _
  rw [Function.iterate_one]
  simp only [transformListSpine, if_neg hf, hsplit_eq]   -- if_neg hf：¬final 支；hsplit_eq：canonical↔f
have hfinS : finalListSpine L S_f := by rw [← hrtrans]; exact hfinRtrans
```

消费点两处：① S 支（`¬final S_f` 撞 `final S_f`）；② N 支中
`eList y ∈ sList` 时经 60 `aqs_sListInRtrans` 得 `eList y ∈ S_f`，因 `S_f` final
⇒ `S_f ∈ filter final N'` ⇒ 结论。**总装时直接传主证前提 `final (rtrans 1)` 即可，无需另造。**

### 路线与 DIFFERS（关键发现）

- **`y ∉ sList` 的 Lean 路线**：§0 私件 `aq12z_memReplaceCasesNodup` =
  **`replaceSpine` 的 Nodup 精确分解**
  `g.Nodup → x ∈ replaceSpine f xs g → (x ∈ g ∧ x ≠ f) ∨ (f ∈ g ∧ x ∈ xs)`。
  TowerBase:116 `memReplaceCases` 第一支只有 `x ∈ g`，在 x=f 时是空真
  （`replace` 已把 f 替换掉）——本件补回 `x ≠ f`，N 支直接得 `r' ≠ r`。
  于是：`y ∈ sList` ⇒ 56 给 `y ∈ r`、`partsUniqNonnil` 第五合取给 `y ∈ r'`、
  `uniqSublistUnique`（N.flatten.Nodup）给 `r' = r` —— 撞 `r' ≠ r`。
- **不需要** HOL 的两件深链：`Hojodcm.NOT_MEM_REPLACE` 与
  `Aq9.r_not_eq_snd_split_norm_v0` 在 Lean 库**零移植**（grep 零命中）；
  本路线完全绕开（前者所需 `r ∉ replace`、后者所需 `r ≠ SND` 都不再需要）。
  `N.Nodup` 由 `uniqFlatten`（flatten Nodup + normal_list 行非空）直取。
- 曾试 `59 s_list_in_betwn + notBetwn2` 的「一行」路线——机器反证：`notBetwn2`
  只排除端点 `l'Y`，对任意 part 末元 `y` 不成立，已弃用（保留于本记账，防下游误用）。
- `eList y ∈ sList` 支走 60；`eList y ∈ FinalDart N` 支走行 `l` final（`l ≠ r`，
  否则 `¬final r` 矛盾）`+ memReplaceOfNeMem`；`eList y ∈ sList` 与
  `FinalDart N` 的 `List.mem_append` 二分即 `SFlagListSpine` 第二合取的结论形。

### F 支（12AA）接口清单（探针 `logs/probe_12Z.log` 原始签名）

`F_f := (splitNormalListSpine L r (findFaceDarts L x) (lYSpine L r x)
(prevEl r (lZSpine L N r x))).1`；12AA 要证
`r' = F_f` 时的 `eList y ∈ FinalDartList (ntrans 1)`。

1. **62 分解形** `aq12w_catFstSplitNormalParts`：
   ```
   partsSpine L F_f =
     (List.map (fun d => (ndSpine L d).reverse)
        (between (findFaceDarts L x) (lYSpine L r x) (lZSpine L N r x))).reverse
     ++ partsSpine L ([nextEl r (lYSpine L r x)]
          ++ between r (nextEl r (lYSpine L r x)) (prevEl r (lZSpine L N r x))
          ++ [prevEl r (lZSpine L N r x)])
   ```
   ⇒ `p ∈ parts F_f` 二分：**窗口块**（`p = (ndSpine L d).reverse`，`d ∈ between face-arc`）
   或 **f1 的 part**（`p ∈ parts f1`，`f1` 如上）。
2. **66 两次消费形** `aqs_conditionLastParts`（每次需要的五前提形状）：
   ```
   aqs_conditionLastParts L (hrnd : r.Nodup) (hne : r ≠ []) (hp : p ∈ partsSpine L r)
     (hd : d ∈ p) (hlastr : d ≠ r.getLast!) :
     (¬(nextEl r d = fList L (eList d)) ↔ d = p.getLast!)
   ```
   消费 ①：`r := F_f` 的 `parts`（分解后的每个 p），`d := nextEl r (lYSpine)` /
   `d := prevEl r (lZSpine)` 之类的 FST 端点，取 `→` 方向把「末元」转成
   「`nextEl ≠ fList∘eList`」；消费 ②：`r := F_f`（或 f1 段）反向，把已知
   `d = p.getLast!` 转成边界条件。需要的行非空/ Nodup 由 `partsUniqNonnil`
   （`r := F_f ∈ ntrans 1`）直取。
3. 配套件（探针逐条 #check 在册）：`fstEqNextYtransV0`（`(nextEl r l'Y).1 = l'Y.1`）、
   `fstEqPrevZtransV0`（`(prevEl r l'Z).1 = l'Z.1`）、`aqs_fstYNeFstZ`
   （`l'Y.1 ≠ l'Z.1`）、`qrdyxyjList`（`l'M < l'Q < |parts r|` 四合取）、
   `nextCatBetwnSame`（`s = [z] ++ (between r z y ++ [y])` 上的 nextEl 降级）、
   `fListInjDarts`（`fList` 在 `listOfDarts` 上单射）。
4. **N/S 段引擎可复用**：`uniqSublistUnique`、`partsUniqNonnil`、
   `aq12z_memReplaceCasesNodup`（12AA 若需同型排除，可在 12Z 内提为 public，
   本波保持 private、不扩公共面）。

### 验收证据（实测）

- **岛编译** `logs/compile_12Z.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.45 s real / 峰值 RSS **6,059,720,704 B**；起编前 `ps aux | grep 'lake env lean'` = **0**
  （另见他车道 `lean --run` ×2，实际 Lean 并发 = 1）。
- **文件尾 `#print axioms`**：
  `'Kepler.Text.TameSpine.aq12z_flagConjunctTwoNS' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **探针** `logs/probe_12Z.log`（`ProbeAQ12F3eiiCheck.lean`，RC=0）：12Z + 6 件 F 支配套
  + `uniqSublistUnique`/`partsUniqNonnil` + `aq12w_catFstSplitNormalParts`/`aqs_conditionLastParts`
  原始签名全打印；`#print axioms aq12z` = 标准三。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 tracked 改动 = **0**
  （`git status --porcelain` 空；HEAD `d39b2063`）。

---

## W-F3e-iii（JcajyduAqLeaf12AA）—— F 支 **① 窗口块半** ✅ + ② f1 半拆分报告

### 交付（12AA-i，窗口块半）

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf12AA.lean`（**166 行**，1 public + 1 private）。
- **patch**：`patch_12AA.diff`（new file，172 行）。`git apply --check` **PASS** @ HEAD `0138d3eb`
  （派单基线 `4ba4f11e` 已被他波推进；纯新增文件，无冲突）。
- **定理**：`aq12aa_flagConjunctTwoFBlock` —— `p` 是窗口 `betwn f l'y l'z` 中某块
  `ndSpine d` 的反序 ⇒ `eList (p.getLast!) ∈ FinalDartList (ntrans 1)`。
- **路线**（HOL AQ12.hl:3780-:3869）：
  1. `p = (ndSpine d).reverse`（`mem_reverse` + `mem_map`）；
  2. `LAST p = HEAD (ndSpine d) = nList L d`（`aq12aa_getLast!_reverse` +
     `ndSpineNeNil` + **`aq4_ndSpineHead`**，块非空由 `two_le_sz_of_restricted`
     直给 `2 ≤ count`——不需要 `aq12v_szPos` 的 `count-1` 迂回）；
  3. `eList (nList d) = prevEl (findFace d) d`（decl 63 `aqs_eListNList`），
     `findFace d = findFace x`（`aq10_memFindFaceImpFacesEq`）；
  4. 置 `S := SND f-split`，证 `prevEl (findFace x) d ∈ S`：
     - `S = ([z] ++ betwn r z y ++ [y]) ++ betwn f y z`（`splitNormalListSpine` 展开
       + `nextElPrevElUniq` + `hfaceY`）；
     - `d ∈ S`（窗口 = new2 尾段）、`hsndClean : S.Nodup`（canonical→f 对齐）、
       `sndMemRtran1 : S ∈ ntrans 1`；
     - `rtrans 1 = S`（`if_neg hf` + 对齐）⇒ `final S`（`hfinRtrans`）；
     - `e := prevEl S d ∈ S`（`prevEl_mem_of_mem`），`nextEl S e = d`
       （`nextElPrevElUniq`），`fList e = d`（final S）；
     - `e ∈ listOfDarts`（S 两段：`([z]++B++[y]) ⊆ r` 或 `new2 ⊆ findFace x`）；
     - `d ∈ findFace e`（`≡ fList e = d`）⇒ `findFace e = findFace d`；
     - `prevEl_nextEl` ⇒ `prevEl (findFace d) d = e`；
  5. 结论：`eList y = e ∈ S ∈ filter final (ntrans 1)` ⇒ `FinalDartList`。
- **不吃 `h4`**；无新接口。
- **声明边界**：**12AA-i 不宣称 F 支收口**。F 支完整化 = 12AA-i（块）+ 12AA-ii（f1）
  + 一个两行组合器（62 的 `mem_append` 二分转调两半）。

### ② f1 半 → **12AA-ii**（拆分报告，按派单第 3 条）

**为什么拆**：HOL f1 半 = AQ12.hl:3870-:4084（**215 行**），含 **五路** case split
（`lp = LAST p1` / `p ∈ parts r` / `lp = LAST f1` / `lp = LAST r` / `y1 = z1`），
并两次消费 `condition_last_parts` + FST_EQ/QRDYXYJ/`nextCatBetwnSame`/`F_LIST_INJ`/
`prevRNotEqF`。按 12Z 实测比（HOL 330 → Lean 170，0.52×）该半约 110-150 行，
但需新增 f1 段几何件（`f1.Nodup`/`f1 ⊆ r`/parts-of-f1 与 parts-of-r 的细化），
估 **180-260**。合计 166+180..260 = **346..426**，贴 ≤400 上限且风险高 ⇒
按「超 400 先报拆分表，不许硬塞」拆分。

**12AA-ii 已定骨架（可直接开工）**：
1. `f1 := [nextEl r l'y] ++ betwn r (nextEl r l'y) (prevEl r l'z) ++ [prevEl r l'z]`；
   `f1.Nodup` = `uniqAppendBetwn hrnd hY1r hZ1r (Ne.symm hY1Z1)`；
   `f1 ≠ []`（首元单点）；`f1 ⊆ r`（`nextEl_mem_of_mem` / `betwnMem` / `prevEl_mem_of_mem`）。
2. `p ∈ parts f1 ⇒ y = LAST p ∈ f1`（`partsAllNonnil` + `memPartsImp` 用
   `partsFlatten L f1.Nodup f1ne`）。
3. `y ∉ sList`：反设 `y ∈ sList`，61 `aqs_sListNotInFst` 给 `y ∉ FST`，
   但 `y ∈ p ⊆ f1 ⊆ FST`（FST = new1.reverse ++ f1）——矛盾。
4. `y ∈ r` ⇒ `partsMemExists` 取 `p1 ∈ parts r, y ∈ p1`；五路 split 照 HOL：
   `lp = LAST p1` / `p ∈ parts r`（`uniqSublistUnique` 于 `parts r` ⇒ p = p1）/
   `lp = LAST f1` / `lp = LAST r`（`LAST_parts` + `uniqSublistUnique` ⇒ p1 = LAST parts）/
   `y1 = z1`。
5. 终局两支（HOL 4038-4084）：
   - `eList y ∈ sList` ⇒ 60 `aqs_sListInRtrans` ⇒ SND ⇒ FinalDart；
   - `y = z1` ⇒ `prevEl SND z ∈ SND` 且 `eList z1 = prevEl SND z`
     （`MEM z SND` + final SND + `fListInjDarts`）⇒ FinalDart。
6. 旧 FinalDart 支：`MEM3_replace` 同 12Z 的 `memReplaceOfNeMem` 转移。
- **接口探针在册**（`logs/probe_12AA.log`）：62 / 66 / `fstEqNextYtransV0` /
  `fstEqPrevZtransV0` / `aqs_fstYNeFstZ` / `qrdyxyjList` / `nextCatBetwnSame` /
  `fListInjDarts` / `normalListPartsNextLast(Not)` / `aqs_existFinalListEList`
  原始签名全打印。
- **不吃 `h4`**。

### 验收证据（实测）

- **岛编译** `logs/compile_12AA.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.53 s real / 峰值 RSS **6,062,505,984 B**；起编前 `ps aux | grep 'lake env lean'` = **0**
  （实际 Lean 并发 = 1）。
- **文件尾 `#print axioms`**：
  `'Kepler.Text.TameSpine.aq12aa_flagConjunctTwoFBlock' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **探针** `logs/probe_12AA.log`（`ProbeAQ12F3eiiiCheck.lean`，RC=0）：本件 + 12AA-ii 接口
  逐条 `#check`；`#print axioms aq12aa` = 标准三。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 tracked 改动 = **0**
  （HEAD `0138d3eb`）。

---

## W-F3e-iii ②（JcajyduAqLeaf12AB）—— F 支 f1 半 + F 支组合器 ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf12AB.lean`（**342 行**，3 件：2 public + 1 private）。
- **patch**：`patch_12AB.diff`（new file，348 行）。`git apply --check` **PASS** @ HEAD `04c38fbe`
  （派单基线 `ba39fe44` 已被他波推进；纯新增文件，无冲突）。
- **定理**：
  · `aq12ab_flagConjunctTwoFF1` —— f1 半（`p ∈ parts f1` ⇒ `eList (LAST p) ∈ FinalDartList (ntrans 1)`）；
  · `aq12ab_flagConjunctTwoF` —— **F 支组合器**（62 的 `mem_append` 二分：窗口块半 → 12AA
    `aq12aa_flagConjunctTwoFBlock`，f1 半 → 本件）。
- **不吃 `h4`**。**F 支（decl 68 合取 2 的 r'=F）至此完整**：
  `aq12ab_flagConjunctTwoF : p ∈ partsSpine L F_f ⇒ eList (LAST p) ∈ FinalDartList (ntrans 1)`。

### 路线（比 HOL 五路 case split 更短的两分，实测可行）

**关键：F 的 normal_list 面**。`F ∈ ntrans 1`（`aq8w2b_fstMemRtran1` + canonical↔f 对齐）且
`ntrans 1` 是 `NormalListSpine`（`aqs_aqNormalList` + 已落库的 `aq1`…`aq5` 定理）⇒
`nextEl F (LAST p) = fList (LAST p)`（`normalListPartsNextLast`）。由此：

1. **y ≠ Z1 支**：`nextEl F y = nextEl f1 y`（`nextElCat2`，F = g ++ f1）=
   `nextEl r y`（`nextCatBetwnSame`，f1 是 r 的弧段 `[Y1] ++ betwn r Y1 Z1 ++ [Z1]`）
   ⇒ **`nextEl r y = fList y`**。取 r-part `q ∋ y`（`partsMemExists`）；
   若 `y ≠ LAST q`，则 `nextEl r y = nextEl q y = fList(eList y)`
   （`nextElPartsUnlast` + `partsNextUnlast`）⇒ `fList y = fList(eList y)`
   ⇒ `y = eList y`（`fListInjDarts`）撞 edge 非退化 ⇒ **`y = LAST q`**。
   再 `y ∉ sList`（`y ∈ f1 ⊆ FST` 撞 61 `aqs_sListNotInFst`）⇒
   SFlag 第二合取（**r' = r**，p = q）⇒ `eList y ∈ sList ++ FinalDart N`：
   sList 支（60 `aqs_sListInRtrans` ⇒ SND=final 行）或 FinalDart 支
   （行 l final、l ≠ r ⇒ `memReplaceOfNeMem` 转移）。
2. **y = Z1 支**：r 的 loop 步 `nextEl r Z1 = Z`（`nextElPrevElUniq`）由
   `loopListSpine L r` 给 `Z = fList Z1 ∨ Z = fList(eList Z1)`；
   `prevRNotEqF` 排除前者 ⇒ **`fList(eList Z1) = Z`** ⇒
   `findFace(eList Z1) = findFace x`（Z ∈ 两侧面）⇒
   `eList Z1 = prevEl (findFace x) Z`（`prevEl_nextEl`）；该前驱在
   `betwn f l'y l'z = []` 时为 `l'y`（`betwnNilNextOfNodup`），非空时为其
   `getLast!`（`nextLastBetwn`）——两支都落在 SND 内 ⇒ FinalDart。

### 陈述对表（交付面）

| 定理 | 陈述 |
|---|---|
| `aq12ab_flagConjunctTwoFF1` | `hm → hf → hfinRtrans → p ∈ parts ([nextEl r Y] ++ betwn r (nextEl r Y) (prevEl r Z) ++ [prevEl r Z]) → eList p.getLast! ∈ FinalDartList (ntrans 1)` |
| `aq12ab_flagConjunctTwoF` | 同上，`parts` 换成 **`partsSpine L F_f`**（`F_f` = f-split `.1`） |
| 与 `aq12Concl` 关系 | 合取 2 在 **r' = F** 处的完整片段；r' ∈ N∪{S} 段 = 12Z；final 支 = 总装投影 |

### 验收证据（实测）

- **岛编译** `logs/compile_12AB.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.66 s real / 峰值 RSS **6,083,330,048 B**；起编前 `ps aux | grep 'lake env lean'` = **0**
  （实际 Lean 并发 = 1）。
- **文件尾 `#print axioms`**（两条均标准三）：
  `aq12ab_flagConjunctTwoFF1` / `aq12ab_flagConjunctTwoF`
  = `[propext, Classical.choice, Quot.sound]`。
- **探针**：`logs/probe_12AB.log`（`ProbeAQ12F3eiii2Check.lean`，RC=0）本件两定理
  `#check` + `#print axioms`；`logs/probe_12AB_deps.log`（`ProbeABDeps.lean`）35 条依赖签名
  逐条在册（含 `aqs_aqNormalList`/`nextCatBetwnSame`/`partsNextUnlast`/`nextElPartsUnlast`/
  `split1Unfold`/`betwnNil`/`nextLastBetwn`/`prevRNotEqF`/`isRestrictedEListNondeg`/
  `partsMemExists`/`aq12w_catFstSplitNormalParts`/`normalListPartsNextLast`）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；HEAD `04c38fbe`）。
  注：工作树有他车道未跟踪文件 `lean/Kepler/Text/TameSpine/JcajyduAqLeaf8W3ab.lean`
  （非本车道产物，未触碰）。

### 剩余（总装，另发）

`aq12Concl` 总装 = final 支（`ntransId` + `hm.2.1 hfin` 的 `.2`，合取 2）+ 合取 1（12Y）
+ 合取 2 按 `r' ∈ replace r [S] N ++ [F]` 三分转调（N∪{S} → 12Z；F → 本件组合器）。
**总装落库前不宣称 `aq12` 收口。**

---

## W-F3e-iv / AQ12 总装（JcajyduAqLeaf12AC）—— `aq12 : aq12Concl L hL` ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf12AC.lean`（**92 行**，1 件）。
- **patch**：`patch_12AC.diff`（new file，98 行，仅含本文件）。`git apply --check`
  **PASS** @ HEAD `34a8da28`（派单基线 `f52f9a35` 已被他波推进；纯新增文件，无冲突）。
- **定理**：`aq12 : ∀ (L) (hL), aq12Concl L hL`（探针原样打印）。

### 陈述对表（TowerBase:307 冻结陈述逐字）

| 层 | 陈述 |
|---|---|
| `aq12Concl`（TowerBase:307） | `∀ N r x, GoodListNodesTl L hL → MarkedListSpineFull hL N r x → finalListSpine L (rtransSpine L N r x 1) → FlagListSpine L (ntransSpine L N r x 1)` |
| `aq12`（本件） | `∀ (L : fgraph ℕ) (hL : GoodList L), aq12Concl L hL`（探针 `#check @aq12` = 上式） |

### 装配（HOL AQ12.hl:3643-:4092）

1. **final 支**：`hfin : finalListSpine L r` ⇒ `rw [ntransId L N r x hfin]`（`ntrans 1 = N`）
   ⇒ `hm.2.1 hfin : FlagListSpine L N`（MarkedListSpineFull 的 final→Flag 合取）直取。
2. **¬final 支**：`ntrans1` + `hsplitS`/`hsplitF`（canonical↔f-split 对齐）展开
   `ntrans 1 = replaceSpine r [S] N ++ [F]`；`FlagListSpine` 两合取：
   - **合取 1** = `aq12y_flagListConjunctOne`（12Y；`h4 := aq4 L hL` 消槽在 12Y 内部，
     总装不吃新 h4）；
   - **合取 2**：`r' ∈ replace r [S] N ++ [F]` 的 `List.mem_append` 二分——
     - `r' ∈ replace r [S] N` ⇒ **`aq12z_flagConjunctTwoNS`**（12Z）；
     - `r' ∈ [F]` ⇒ `r' = F` ⇒ **`aq12ab_flagConjunctTwoF`**（12AB；`p` 随 `r'=F`
       改写后喂入，`y` 用 `hy` 回写）。
3. **三分转调的第三支（旧行 s ∈ N）由 12Z 全包**——12Z 的前提就是
   `r' ∈ replaceSpine r [S] N`，其 Nodup 精确分解 + SFlag 内部已覆盖
   「r' ∈ N（含旧行）、r' ≠ r」全部情形。**总装无需另做旧行 quotient 投影**
   （FlagList 合取 2 对旧行的结论是 `eList y ∈ FinalDart N'`，与 quotient 合取
   5 无关）；这是派单第 3 条所指潜在不对齐点的实测结论：**无不对齐**。
4. `hfinRtrans ⇒ final S`（`rtrans 1 = S`，`if_neg` + 对齐）在总装内推导并
   传给 12Z/12AB（S 支反证与 F 支均消费）。

### `#print axioms aq12`（实测，探针 `logs/probe_12AC.log`）

```
'Kepler.Text.TameSpine.aq12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**标准三、零 sorryAx**（无 `native_decide`、无新增公理）。

### 与 `transformAssumptionOfAq`（TowerBase:328-342）的接线

`transformAssumptionOfAq` 第 12 个槽 `(h12 : aq12Concl L hL)`，其体内
`fun hfin => h12 N r x hgn hm hfin`（marked_list 合取 8 = flag_list 槽）。
落库后该槽的实参即 **`aq12 L hL`**（无条件形）；其余 12 槽不变
（第 13 槽 `aq13Concl` 仍是后续叶）。**本件落库是 AQ12 叶收口的机器证据；
"塔 10/13" 由编排者落库后核销，本车道不单方面宣称。**

### 验收证据（实测）

- **岛编译** `logs/compile_12AC.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.73 s real / 峰值 RSS **6,059,655,168 B**；起编前 `ps aux | grep 'lake env lean'` = **0**
  （实际 Lean 并发 = 1）。
- **探针** `logs/probe_12AC.log`（`ProbeAQ12F3eivCheck.lean`，RC=0）：`#check @aq12`、
  `#check @aq12Concl`、三源（12Y/12Z/12AB）签名、`#print axioms aq12` 全打印。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；HEAD `34a8da28`）。
  注：期间曾见他车道对 `lean/Kepler/Text/LocalAuto9.lean` 的临时改动，
  已由该车道自行恢复/提交，本 patch **不含**该文件。

---

## AQ8 W4a（JcajyduAqLeaf8W4a）—— W4 归约器 + 块侧 + 交叉 + f1 头表 ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf8W4a.lean`（**245 行**；6 public + 2 private + 1 `noncomputable def aq8w4aF1`）。
  **超 ≤180 目标 65 行**：多出的是 f1 弧 `aq8w4aF1` 的 Nodup/非空/⊆r 几何（~40 行，`partRefineFst` 必需）
  + 块表 map_congr/parts 重写（~25 行）；仍在 ≤450 硬线内。
- **patch**：`patch_8W4a.diff`（new file，251 行，仅含本文件）。`git apply --check` **PASS** @ HEAD `1252a854`
  （= 派单基线）。
- **件目**：
  · `aq8w4a_blockHeadFst` — `headFst ((ndSpine d).reverse) = d.1`（`lastNdSpine` + **`fstNListPower`**；
    **移位变体放本波**，不走 `aq8w2e` 块长变体）；
  · `aq8w4a_blockUniq` — 块表 `uniq`（`aq8w1_uniqFstBetwnParts` + `aqs_partsFBetwnPure`）；
  · `aq8w4a_partRefineFst` — f1-part 头 FST 落到某 r-part 头 FST（`aq8w3k_partRefineFst` 的 f1 弧变体）；
  · `aq8w4a_f1HeadFstSub` — f1 头表 ⊆ r 的 parts 头表；
  · `aq8w4a_blockF1Disjoint` — 块头表 ∩ f1 头表 = ∅（经 `aq8w3_betwnNotInFstRtrans` + row 表桥）；
  · `aq8w4a_uniqOfF1` — **W4 归约器**：`f1 头表 Nodup ⇒ W4 结论 Nodup`
    （12W `aq12w_catFstSplitNormalParts` + `map_append` + `nodup_append` 三段）。
- **DIFFERS**：① 层序倒置（W4a 依赖 12W/12V 的 FST partsCat，编排者已裁定，无逻辑回环）；
  ② **`betwn f y z = []` × `y1 = z1` 分支树不在本波**——12W 的 parts 分解对窗口空/非空统一，
  归约器分支自由；分支树只进入 W4b/W4c 的 f1 单射证明。
- **剩余债务（W4b/W4c）**：`hF1 : (f1 头表).Nodup`。W4b = f1 的 containment 细化（w3z 模板），
  W4c = f1-part 单射（HOL GSUBGOAL#4）。**W4 未收口**。

### 验收证据（实测）

- **岛编译** `logs/compile_8W4a.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.51 s real / 峰值 RSS **6,063,570,944 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_8W4a.log`（`ProbeAQ8W4aCheck.lean`，RC=0）：6 件 `#check` +
  6 条 `#print axioms`，**全部 = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；patch 不含他车道 `TameLp.lean` 的临时改动）。

---

## AQ8 W4b（JcajyduAqLeaf8W4b）—— f1 containment 细化 ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf8W4b.lean`（**184 行**；1 主定理 + 3 f1 几何公开件）。
  **超 ≤150 目标 34 行**：主要是 3 件几何公开化（W4a 里是内联的，公开化 + 头注 ~95 行）与
  12W 提升链（`parts f1 → parts FST`）；仍在 ≤450 硬线内。
- **patch**：`patch_8W4b.diff`（new file，190 行，仅含本文件）。`git apply --check` **PASS**
  @ HEAD `ac73eb14`（= 派单基线）。
- **件目**：
  · `aq8w4b_f1Nodup` / `aq8w4b_f1Nonnil` / `aq8w4b_f1SubsetR` — f1 段几何（供 W4c 复用）；
  · `aq8w4b_partsSubArcRefineF1` — **containment 细化**：
    `u ∈ parts f1 → u ⊆ r → ∃ p ∈ parts r, u ⊆ p ∧ (HD u).1 = (HD p).1`。
- **DIFFERS（对 w3z）**：w3z 用 `SND ∈ ntrans 1` 直接 `partsFst`；f1 不是 normal list 的行
  ⇒ 本波经 **12W `aq12w_catFstSplitNormalParts`** 把 `u ∈ parts f1` 提升为
  `u ∈ parts FST`，再吃 `FST ∈ ntrans 1` + `aqs_aqNormalList`（aq1..aq5）。
  r-side 单射（`hm.1.2.2.2.2.1` + `uniqParts` + `nodup_map_iff_inj_on`）与 w3z 逐字同。

### `hF1` 还差什么（W4c 精确债务）

`hF1 : ((partsSpine L f1).map (fun p => p.head!.1)).Nodup`。本波之后：
- **已有**：containment（本波）+ r-side 单射（W4a/W4b）⇒ 若 `u v ∈ parts f1` 且头 FST 相等，
  则其父 r-part `pu = pv =: p`（`partsFst` 链 + r-side 单射）。
- **仅剩 f1-part 单射**：同一 r-part `p` 内不能有两个 f1-part。机器可证路线（W4c）：
  反设两个 f1-part `u ≠ v` 同处 `p`；两者间有 f1 分区边界 `(d, next)`，`d ∈ p`、
  `d ≠ p.getLast!` ⇒ `nextEl r d = fList(eList d)`（`partsNextUnlast`/`nextElPartsUnlast`），
  但边界给 `nextEl f1 d ≠ fList(eList d)` 且 `d ≠ Z1` 时 `nextEl f1 d = nextEl r d`
  （`nextCatBetwnSame` / `nextElCat*`）⇒ 矛盾 ⇒ `u = v`。
  需要补的几何：f1 分区边界 ↔ `nextEl f1` 降级（y1/z1 端点处 `nextEl` 回卷的 2 个子案，
  对应 HOL 的 `y1 = z1` / `last_cat` 分支）。估 **80–150 行**（W4c）。
- `hF1` 落成后接 W4a 的 `aq8w4a_uniqOfF1` 即得 W4 主定理（**W4 未收口**）。

### 验收证据（实测）

- **岛编译** `logs/compile_8W4b.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.48 s real / 峰值 RSS **6,057,852,928 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_8W4b.log`（`ProbeAQ8W4bCheck.lean`，RC=0）：4 件 `#check` +
  4 条 `#print axioms`，**全部 = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；HEAD `ac73eb14`）。

---

## AQ8 W4c-i（JcajyduAqLeaf8W4c）—— f1 分区边界降级 ✅（止损交边界；单射 W4c-ii 另发）

按派单第 4 条：f1-part 单射的几何核心含 **f1 与 r 列表绕序（wrap）的端点重合子案**
（HOL `last_cat` 级），本波先落机械可证的**边界降级**三件，单射另发。

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf8W4c.lean`（**159 行**；3 public + 2 private；≤180 ✓）。
- **patch**：`patch_8W4c.diff`（new file，165 行，仅含本文件）。`git apply --check` **PASS**
  @ HEAD `79531bd5`（派单基线 `913886ac` 已被他波推进；纯新增无冲突）。
- **件目**：
  · `aq8w4c_f1PartLastNeF1Last` — 非末 f1-part 的末元 ≠ `f1.getLast!`
    （私有泛型 `aq8w4c_partLastNeFlattenLast`：`mem_iff_append` + `nodup_append` 不交支 +
    `getLast!EqGetLast`）；
  · `aq8w4c_f1Boundary` — 非末 f1-part 的末元是 f1 分区边界
    （66 `aqs_conditionLastParts` 在 `r := f1` 处的 `.mpr rfl`）；
  · `aq8w4c_f1NextElR` — `d ∈ f1`、`d ≠ z1` ⇒ `nextEl f1 d = nextEl r d`
    （`nextCatBetwnSame`，f1 = `[y1] ++ (betwn r y1 z1 ++ [z1])`）。
- **不吃 `h4`**。

### W4c-ii 单射缺口（精确边界，实测分析）

已有：W4b containment ⇒ 同父 r-part `p`；反设 `u ≠ v ∈ parts f1`，取非末 part `w`：
- `w.getLast! ≠ p.getLast!` ⇒ ② + `nextElPartsUnlast`/`partsNextUnlast` 秒矛盾；
- **仅剩**「`w.getLast! = p.getLast!` 且另一 part 是 f1 末 part（末元 `z1`）」子案：
  需证 `z1 = p.getLast!`（否则 p 的列表连通性（`partsFlatten`）与 f1 的绕序矛盾），
  再 `uniqSublistUnique` 得 `u = v`。
缺件 = **f1 绕序 / p-列表连通性排序引理**（HOL `last_cat` 段 + `betwn` 绕序），
估 **80–150 行**。W4 主定理仍未收口（`aq8w4a_uniqOfF1` 在等 `hF1`）。

### 验收证据（实测）

- **岛编译** `logs/compile_8W4c.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.43 s real / 峰值 RSS **6,063,489,024 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_8W4c.log`（`ProbeAQ8W4cCheck.lean`，RC=0）：3 件 `#check` +
  3 条 `#print axioms`，**全部 = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；HEAD `79531bd5`）。

---

## AQ8 W4c-iii（JcajyduAqLeaf8W4d）—— `hF1` 单射 + **W4 主定理收口** ✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf8W4d.lean`（**215 行**；3 public + 3 private；
  在 W4c-iii 的 150–260 内）。
- **patch**：`patch_8W4d.diff`（new file，221 行，仅含本文件）。`git apply --check` **PASS**
  @ HEAD `f0895470`（派单基线 `c4f5e2d8` 已被他波推进；纯新增无冲突）。

### 探针结论（钉死子案的杀手）

W4c-ii 的候选「同一 p 内两个 f1-part 头 FST 相等」由 **`aq8w2a_lastPartsZ1NotCat`**
（8W2aB，已落库）杀死，**不需要 f1 绕序/last_cat**：若某 f1-part `z` 以 `z1` 结尾且 `z ⊆ p`，
则 `z1 ∈ p` ⇒ p 是含 z1 的 r-part ⇒ `p.getLast! ∉ f1`；而另一 f1-part `w` 以
`w.getLast! = p.getLast!` 结尾且 `w ⊆ f1` ⇒ `p.getLast! ∈ f1`，直接矛盾。

### 件目

- `aq8w4d_f1PartsInj` — `u v ∈ parts f1`、头 FST 相等 ⇒ `u = v`：
  W4b containment ⇒ 父 r-part 同 `p`；`u.last = v.last` 支 `uniqSublistUnique`；
  否则取 last ≠ z1 的 `w`：`w.last ≠ p.getLast!` ⇒ W4c-i 边界 +
  `nextElPartsUnlast`/`partsNextUnlast` 矛盾；`w.last = p.getLast!` ⇒ 另一 part
  `z`：`z.last = z1` 时 `lastPartsZ1NotCat` 秒杀，否则对 `z` 走边界矛盾。
- `aq8w4d_hF1` — `nodup_map_iff_inj_on` + `uniqParts` + 单射。
- **`aq8w4d_uniqFstSplitNormalParts`** — **W4 主定理**（`aq8w4a_uniqOfF1` + `hF1`）。

### 陈述对表（HOL AQ8.hl:2382-3340）

| HOL | Lean |
|---|---|
| `good_list L ∧ good_list_nodes L ∧ marked_list L N r x ∧ ~final_list L r` | `hL` / `hgn` / `hm` / `hf` |
| `uniq (core L (FST (split_normal_list L r (find_face L (l'y)) (l'y) (prev_el r (l'z)))))` | `((partsSpine L (splitNormalListSpine L r (findFaceDarts L (lYSpine L r x)) (lYSpine L r x) (prevEl r (lZSpine L N r x))).1).map (fun p => p.head!.1)).Nodup` |
| `core L s = map (FST ∘ HD) (parts L s)` | `(partsSpine L s).map (fun p => p.head!.1)` |

**W4 收口**（A 路 FST 侧 uniq 主件落地；`aq8Concl` 的 A 路件已可用）。

### 验收证据（实测）

- **岛编译** `logs/compile_8W4d.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.46 s real / 峰值 RSS **6,065,405,952 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_8W4d.log`（`ProbeAQ8W4dCheck.lean`，RC=0）：3 件 `#check` +
  3 条 `#print axioms`，**全部 = `[propext, Classical.choice, Quot.sound]`**（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；HEAD `f0895470`）。

---

## AQ8 W5（JcajyduAqLeaf8W5）—— `aq8Concl` 装配骨架（A 路 + C 路 + final 支，B 路槽）✅

- **文件**：`Kepler/Text/TameSpine/JcajyduAqLeaf8W5.lean`（**110 行**，1 件；≤150 ✓）。
- **patch**：`patch_8W5.diff`（new file，116 行，仅含本文件）。`git apply --check` **PASS**
  @ HEAD `864bb27f`（= 派单基线）。
- **定理**：`aq8Concl_of_uniqSnd (hB) : aq8Concl L hL`；**不是叶收口件**——B 路
  （SND core Nodup）落地后一行代入即得 `aq8`。探针原样打印其签名。

### 结构

- **final 支**：`ntransId` ⇒ `ntrans 1 = N` ⇒ `hm.1.2.2.2.2.1.1`
  （marked 合取 5 前件，`∀ q ∈ quotientListSpine L N, q.Nodup`）。
- **¬final 支**：`ntrans1` + `hsplitS`/`hsplitF` ⇒
  `ntrans 1 = replace r [S] N ++ [F]`；逐行 `s ∈ ntrans 1` 三路：
  - `s = S` ⇒ **`hB` 槽**（`rw [hsplitS]` 对齐 canonical→f-split）；
  - `s = F` ⇒ **`aq8w4d_uniqFstSplitNormalParts`**（A 路，`rw [hsplitF]` 对齐）；
  - `s ∈ N`（旧行，**含 `memReplaceCases` 的 spurious `s = r`**）⇒
    `hm.1.2.2.2.2.1.1` 投影（`s ∈ N` ⇒ `core s ∈ quotientListSpine L N`；
    `s = r` 也成立，因 `r ∈ N` 的 core 本就在 quotient 内）。
- `quotientListSpine` 展开 `hqmap`：
  `quotientListSpine L (ntrans 1) = (ntrans 1).map (fun s => (partsSpine L s).map (fun p => p.head!.1))`
  （`coreListSpine`/`List.map_map` + `rfl`）；逐 `q` 取行 `s` 归到 `hrow`。

### 定义形对齐（派单第 3 条的核验结论）

**无不对齐**：A 路陈述 `coreSpine L F` 展开后 = `(partsSpine L F).map (fun p => p.head!.1)`，
与 `quotientListSpine` 的 `coreListSpine` 行项逐字相同（`hqmap` 机器证明）。

### 验收证据（实测）

- **岛编译** `logs/compile_8W5.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.47 s real / 峰值 RSS **6,059,491,328 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_8W5.log`（`ProbeAQ8W5Check.lean`，RC=0）：`#check` + `#print axioms`
  = `[propext, Classical.choice, Quot.sound]`（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （`git status --porcelain --untracked-files=no` 空；HEAD `864bb27f`）。

---

## W22c-ii-b 续（条件形收尾）—— `p22c2_f_surr_localization_cond` ✅

- **文件**：`lean/Kepler/Text/LocalAuto7W22ciib.lean`（44 → **88 行**；新增 1 件，+44 行）。
- **patch**：`patch_w22ciib2.diff`（modify，**+44 / −0**，仅本文件）。`git apply --check` **PASS**
  @ HEAD `45cd4ec2`（派单基线 `b2e733a4` 已推进；该文件自基线起无他人改动）。
- **定理**：`p22c2_f_surr_localization_cond`（HOL `f_surr_localization`，RNSYJXM.vhl:245）：
  5 合取 = `LocalFan` / `face = H2.face x` / azim（`azimDart` 形）/ `wedgeInFanGt_p2` /
  `wedgeInFanGe_p2`；`#check` 原样输出见 `logs/probe_w22ciib2.log`。
- **装配**：`LVDUCXU`（LocalAuto10:1708）+ `p22c2_dartsOfHyp_subset`（边成员性）+
  `p22c2_face_subset_darts`（面⊆darts 两侧）+ `IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME` +
  `IMP_FAN_V_PRIME_E_PRIME`（切片 fan）+ `p22c_azimDart_eq_azimInFan` 双向 +
  `LocalFan.of_localFan_p3`。

### 新槽清单（4 个，均可后续消）

| 槽 | 类型 | 消解波 |
|---|---|---|
| `hfs` | `FullySurrounded V E` | 免费（HOL RNSYJXM 整节假设；给边成员性） |
| `hcard` | `2 < FF.ncard` | W22c-iii a（`CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3`） |
| `hsimple` | `H2.Simple` | W22c-iii b（`fully_surrounded_simple_hypermap`） |
| `hno` | `dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)` | 切片扇无孤立点（另立） |

### 消槽对表（派单 3 处机械 error 的修法，均已过编译）

| 合取 | 修法 |
|---|---|
| azim | `h2.1 y hy` 先取等式，`calc` 三段：`p22c_azimDart_eq_azimInFan hfan hyE` → `.1` → 切片侧 `.symm` |
| wedge | `(hazimWedge y hy).2.2`（Gt）/ `.2.1`（Ge）；`_p3 = _p2` 由 rfl（defeq，`exact` 直过） |
| local_fan | `LocalFan.of_localFan_p3 (hlocal ⟨hcard, hsimple⟩) hno`（`h3` 是 `→` 命题，`exact`） |

### 验收证据（实测）

- **岛编译** `logs/compile_w22biib2.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.30 s real / 峰值 RSS **5,933,760,512 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_w22ciib2.log`（`ProbeW22ciib2Check.lean`，RC=0）：
  `p22c2_f_surr_localization_cond` / `p22c2_dartsOfHyp_subset` / `p22c2_face_subset_darts`
  三条 `#print axioms` = `[propext, choice, Quot.sound]`（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （patch 生成后已 `git checkout` 还原；HEAD `45cd4ec2`）。

---

## W22c-ii-b 消槽 —— `hno`（新文件 `LocalAuto7W22ciino` 57 行，2 件）✅

- **文件**：`lean/Kepler/Text/LocalAuto7W22ciino.lean`（**57 行**，2 public；≤80 ✓）。
- **patch**：`patch_w22ciino.diff`（new file，63 行，仅本文件）。`git apply --check` **PASS**
  @ HEAD `c41ec0c6`（派单基线 `14d06edc` 已推进；纯新增无冲突）。

### 件目

| 件 | 陈述 |
|---|---|
| `p22c2_vPrime_subset_sUnion` | `vPrime_p3 V FF ⊆ ⋃₀ ePrime_p3 E FF` |
| **`p22c2_noSlot_slice`** | **`dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)`** |

**前件 5 个**（均为 `p22c2_f_surr_localization_cond` 调用的同上下文可得）：
`hfan : FAN 0 V E`、`h1 : IsHypOn_p10 0 V E H1`、`hx : x ∈ dartsOfHyp_p3 E V`、
`hFF : FF = H1.face x`、`hfs : FullySurrounded V E`。

### 路线（两层都在库，实测过）

1. **`vPrime ⊆ ⋃₀ ePrime`**：`y ∈ vPrime` ⇒（定义）`(y,w) ∈ FF`；`FF ⊆ H1.darts`
   （`p22c2_face_subset_darts` + `h1.1.symm ▸ hx`）⇒ `(y,w) ∈ dartsOfHyp_p3 E V`
   ⇒（`p22c2_dartsOfHyp_subset hfs`）`{y,w} ∈ E` ⇒
   `{y,w} ∈ ePrime_p3 E FF`（`⟨y,w,rfl,hyE,hyw⟩`）⇒ `y ∈ ⋃₀ ePrime`。
2. 切片 FAN：`IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩`。
3. `noIsolated_of_hsub_p36`（LocalAuto36:633）+ `hno_of_no_isolated`（AzimBridge:1157）。

### 消槽对表（调用方一行）

```
p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard hsimple
  (p22c2_noSlot_slice hfan h1 hx hFF hfs)
```

**hno 槽从此不再是自由前提**；条件形剩余槽 = `hfs`（免费）/`hcard`/`hsimple`（W22c-iii a/b）。

### 验收证据（实测）

- **岛编译** `logs/compile_w22no.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.25 s real / 峰值 RSS **5,932,548,096 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_w22no_check.log`（`ProbeW22noCheck.lean`，RC=0）：
  两件 `#print axioms` = `[propext, choice, Quot.sound]`（零 sorryAx）；定义形探针
  `logs/probe_w22no.log`（`vPrime_p3`/`ePrime_p3` 展开式 `rfl` 通过）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （HEAD `c41ec0c6`）。

---

## W22d wedge 路线第 2 件 —— `wedge_in_fan_gt_eq_w_dart_fan` ✅

- **HOL 锚**：`RNSYJXM.vhl:74`（compiled `RNSYJXM-compiled.hl:92-126`）：
  `Lemma wedge_in_fan_gt_eq_w_dart_fan d: d IN dart1_of_fan (V,E) ==>
   wedge_in_fan_gt d E = w_dart_fan (vec 0) V E (ext_dart (V,E) d)`。
- **文件**：`lean/Kepler/Text/LocalAuto7W22dwedge.lean`（**62 行**，1 件；≤120 ✓）。
- **patch**：`patch_w22dwedge.diff`（new file，68 行，仅本文件）。`git apply --check` **PASS**
  @ HEAD `5f1ef193`（派单基线 `44c36efb` 已推进；纯新增无冲突）。

### Lean 词汇映射（10 行探针结论）

| HOL | Lean |
|---|---|
| `wedge_in_fan_gt` | **`wedgeInFanGt_p2`**（LocalAuto2:231；`_p3` 同体） |
| `dart1_of_fan` | `dart1OfFan V E` |
| `ext_dart (V,E) d` | Lean 无 `extDart` 名；按定义式 `hypermap_iso.vhl:847` 展开为 `(0, d.1, d.2, extensionSigmaFan 0 V E d.1 d.2)`（quad 的 (y,v,w,w1) 布局与 `wDartFan` 一致；`w1` 为忽略分量） |
| `w_dart_fan (vec 0) V E` | `wDartFan 0 V E`（Fan.lean:162） |

**非** `dartsetLeadsInto`（那是 conforming 侧另一件 `DARTSET_LEADS_INTO_SUBSET_WDART_FAN` 的词汇）。

### 陈述（探针原样）

```
wedgeInFanGt_eq_wDartFan : FAN 0 V E → d ∈ dart1OfFan V E →
  wedgeInFanGt_p2 d E = wDartFan 0 V E (0, d.1, d.2, extensionSigmaFan 0 V E d.1 d.2)
```

### 证明（HOL 逐支）

1. `FAN_in_setOfEdge`（Fan.lean:268）⇒ `d.2 ∈ setOfEdge d.1 V E`；
   `remark_finite_fan1`（fan1 槽）⇒ Finiteness。
2. `simp only [wedgeInFanGt_p2, wDartFan, gt_iff_lt]`（`>` ↦ `<` 归一）+
   `EE_elim hfan d.1`（`EE_p2 = setOfEdge`）。
3. `1 < ncard` 支：两边首支 = `wedge 0 d.1 d.2`（azimCycle vs sigmaFan），
   **`AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hdm`** 收口（`rfl` 消 namespace 打印差）。
4. 其余支：`ncard = 1`（`Set.ncard_pos` + omega）⇒ `setOfEdge = {d.2}`
   （`Set.ncard_eq_one`）⇒ 两边次支同为 `affGe` 补集，`ext` + `simp [Set.mem_sdiff]`。
   （`wedgeInFanGt_p2` 的 else 支与 `wDartFan` 的 empty 支在 `d.2 ∈ setOfEdge` 下不可达。）

### 依赖（全部在库，无零命中/无桩）

`wedgeInFanGt_p2` / `wDartFan` / `extensionSigmaFan` / `dart1OfFan` /
`FAN_in_setOfEdge` / `remark_finite_fan1` / `EE_elim` /
`AZIM_CYCLE_EQ_SIGMA_FAN_ALT`（LocalAuto2:1212，std3）/ `Set.ncard_eq_one` / `Set.ncard_pos`。
**无 BLOCKED 项。**

### 验收证据（实测）

- **岛编译** `logs/compile_wedge.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.30 s real / 峰值 RSS **5,932,957,696 B**；起编前 `ps aux | grep 'lake env lean'` = **1**
  （他车道 1 条，实际并发 ≤2）。
- **探针** `logs/probe_wedge_check.log`（`ProbeWedgeCheck.lean`，RC=0）：
  `#check` 原样签名 + `#print axioms` = `[propext, choice, Quot.sound]`（零 sorryAx）；
  `logs/probe_wedge2.log`（10 行词汇探针）全签名在册。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （HEAD `5f1ef193`）。

---

## W22d azim 半 —— `p22d_slice_azimDart_lt_pi` ✅

- **文件**：`lean/Kepler/Text/LocalAuto7W22dE.lean`（**46 行**，1 件；≤90 ✓）。
- **patch**：`patch_w22dE.diff`（new file，52 行，仅本文件）。`git apply --check` **PASS**
  @ HEAD `31f237e7`（派单基线 `d5f19872` 已推进；纯新增无冲突）。

### 陈述（探针原样）

```
p22d_slice_azimDart_lt_pi : FAN 0 V E → IsHypOn_p10 0 V E H1 →
  x ∈ dartsOfHyp_p3 E V → FF = H1.face x →
  IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2 →
  FullySurrounded V E → 2 < FF.ncard → H2.Simple → hno →
  y ∈ FF → azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y < Real.pi
```

### 路线（3 步，均机器核过）

1. `p22c2_f_surr_localization_cond` 第 3 合取（`.2.2.1 y hy`）：
   `azimDart V E y = azimDart 切片 y`；
2. `rw [← haz]` ⇒ 需 `azimDart V E y < π`；`FullySurrounded` 的定义（TameLp:339）
   就是 `∀ x ∈ dartOfFan V E, azimDart V E x < π`；
3. `y ∈ dartOfFan`：`FF ⊆ H1.darts`（`p22c2_face_subset_darts`）⇒
   `y ∈ dartsOfHyp_p3 E V` ⇒（`p22c2_dartsOfHyp_subset hfs`）`{y.1,y.2} ∈ E`
   ⇒ `y ∈ dart1OfFan V E`（右并支）⇒ `hfs y (Or.inr hyE)`。

**前件与条件形完全同槽**（hfan/h1/hx/hFF/h2/hfs/hcard/hsimple/hno + `hy`），
W22d 装配可直接一行消费。

### 验收证据（实测）

- **岛编译** `logs/compile_w22dE.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.41 s real / 峰值 RSS **5,928,992,768 B**；起编前 `ps aux | grep 'lake env lean'` = **0**。
- **探针** `logs/probe_w22dE.log`（`ProbeW22dECheck.lean`，RC=0）：
  `#check` 原样签名 + `#print axioms` = `[propext, choice, Quot.sound]`（零 sorryAx）。
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （HEAD `31f237e7`）。

---

## W22d wedge 半 recon（只读，无 Lean 交付）—— **BLOCKED：`CLOSED_WEDGE` = sorryAx**

HOL 锚：`RNSYJXM.vhl:279-337`（`f_surr_localization_convex_local`，wedge 半 = convex_local_fan 的
`azim_in_fan ≤ π` + `v_prime ⊆ wedge_in_fan_ge`）。目标 Lean 形：
`convexLocalFan_p3 (vPrime_p3 V FF) (ePrime_p3 E FF) FF`（LocalAuto3:216）。

### Q1. 六步表（HOL 行 → Lean 件 → 状态）

| # | HOL 行 | 内容 | Lean 件 | 状态 |
|---|---|---|---|---|
| 1 | 283-288 | 取 f_surr_localization 四输出 + 切片 `fan'`（IMP_FAN） | `p22c2_f_surr_localization_cond` + `IMP_FAN_V_PRIME_E_PRIME` | ✅ 已落 |
| 2 | 289-298 | 三处 dart 成员（原扇/切片，面⊆darts） | `p22c2_face_subset_darts` + `IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME` | ✅ 已落 |
| 3 | 299-300 | `azim_in_fan(slice) ≤ π`：azim_in_fan=azim_dart(slice) → `-azim_eq` → `fully_surrounded` → `<π⇒≤` | `p22c2_f_surr_localization_cond` azim 合取 + **`p22d_slice_azimDart_lt_pi`** + `azimDart_eq_azimInFan` | ✅ 已落 |
| 4 | 301-309 | `x ∈ closure(wedge_gt(a,b) E)`：CLOSURE_MINIMAL_EQ + WEDGE_SUBSET_WEDGE_GE + AZIM_CYCLE_EQ_SIGMA_FAN_ALT + **CLOSED_WEDGE** + DART1_NOT_COLLINEAR_2；再 `wedge_gt = wDartFan` | `p22d_closureMinimalEq` ✅ / `WEDGE_SUBSET_WEDGE_GE` ✅ / `AZIM_CYCLE_EQ_SIGMA_FAN_ALT` ✅ / **`CLOSED_WEDGE` ❌ sorryAx** / `p22d_dart1NotCollinear2` ✅ / `p22d_wedgeInFanGt_eq_wDartFan` ✅ | **BLOCKED（1/6 桩）** |
| 5 | 310-318 | 原扇 conforming + iso 组件 + DARTSET_LEADS_INTO ⊆ wDartFan + closure 单调 | `p22a_fully_surrounded_imp_conforming`（+`p22b_fully_surrounded_imp_fan80`，二者 std3）+ `p22d_isHypOn_maps_eq`（iso 坍缩）+ `DARTSET_LEADS_INTO_SUBSET_WDART_FAN`（std3） | ✅ 已落 |
| 6 | 319-336 | `x ∈ closure(aff_gt{0}{x,y})` + CLOSURE_MINIMAL_EQ + AFF_GT_SUBSET_CLOSURE_DARTSET + fan80 + iso + `fully_surrounded_card_set_of_edge1` | `POINT_IN_CLOSURE_AFF_GT_1_2`/`p22d_closureMinimalEq`/`TameLp.AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`/`p22b_fully_surrounded_imp_fan80`/`p22d_isHypOn_maps_eq`/`p22a_fs_ncard_gt1`（均 std3） | ✅ 已落 |

**唯一机器债**：`CLOSED_WEDGE`（PackingAuto18:7871）证体是 `sorry`，
`#print axioms CLOSED_WEDGE = [propext, sorryAx, choice, Quot.sound]`（`logs/probe_wedge_recon.log`）。
其上游链亦为 sorry 桩：`IN_CONV0_IMP_AZIM_PI_ALT`（leaf_cell.hl:3581）、`AZIM_SPLIT_POINT`（:3612）、
`CLOSED_WEDGE_LT_PI`（:3659）、`CLOSED_WEDGE_EQ_PI`（:3671）。⇒ 按 AGENTS §2：
**上游假桩（sorry）⇒ BLOCKED，不绕**。

### Q2. 切片扇 conforming/Simple 跨 (V,E) 转移 —— **不需要**

HOL 只用 **原扇** 的 conforming（:310 `confV := fully_surrounded_imp_conforming fanV f_surr`）
与 **原扇** 的 iso（:311 `fan_hypermaps_iso_explicit2 fanV`）；切片只出现在 `IMP_FAN`（:287）
与 `azim_in_fan_eq_azim_dart fan'`（:299）。`localization_conforming` /
`localization_simple_hypermap` 均不在 wedge 半内（它们只在 `f_surr_localization` 本体内，
Lean 已由 `hsimple` 槽承担）。**无需第 5 槽 `hconf`**；`fully_surrounded_imp_conforming` 在 Lean
已无条件可得（`p22a_fully_surrounded_imp_conforming` + `p22b_fully_surrounded_imp_fan80`）。

### Q3. 估行与拆件

- wedge 半本体（六步 1/2/3/5/6 + 第 4 步绕开闭包的一支）：**120–180 行**，可单波 ≤220；
  技术点仅 2 个：`FF ∈ hypermapOfFan.faceSet`（由 `p22d_isHypOn_maps_eq` 的 faceMap 等式，
  ~10 行）与 `wDartFan` 第 4 分量 defeq（✓ 已核：`wDartFan` 不用该分量）。
- **但第 4 步硬依赖 `CLOSED_WEDGE`**：需先真证 leaf_cell.hl:3581-3709 链
  （`IN_CONV0_IMP_AZIM_PI_ALT` → `AZIM_SPLIT_POINT` → `CLOSED_WEDGE_LT_PI/EQ_PI` → `CLOSED_WEDGE`），
  HOL ~130 行，Lean 估 **150–250**（azim 框架/conv0 证明是本波真正的数学）。
- 建议战役拆 **2 波**：**W22d-i = CLOSED_WEDGE 链真证**（150–250）→ **W22d-ii = wedge 半装配**
  （120–180）。在 CLOSED_WEDGE 真证前，wedge 半任何交付都会带 `sorryAx`，**不落**。

### 探针证据（只读）

`logs/probe_wedge_recon.log`（`ProbeWedgeRecon.lean`）：`#print axioms CLOSED_WEDGE` 含 `sorryAx`；
`WEDGE_SUBSET_WEDGE_GE`/`POINT_IN_CLOSURE_AFF_GT_1_2`/`DARTSET_LEADS_INTO_SUBSET_WDART_FAN` = 标准三。
`logs/probe_wedge_recon2.log`：`TameLp.AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN` = 标准三；
`wedgeGe_p3 = wedgeGe`、`Kepler.Text.wedge = Kepler.Geom.wedge` 均 `rfl` 通过。
主仓 tracked 零改动；无 Lean 交付。

---

## W22d-i（`CLOSED_WEDGE` 真证）—— **止损：公开 `IsClosed (affGe 2+2)` 缺口**（无 Lean 交付）

基线 `7fa828ce`；只读 recon + 探针，主仓 tracked 零改动。

### 机器实测：除 1 件外全部齐备且 std3

| 支 | HOL（leaf_cell.hl） | Lean 件 | 状态 |
|---|---|---|---|
| `< π` | :3659 `CLOSED_WEDGE_LT_PI` = `WEDGE_GE_EQ_AFF_GE` + `CLOSED_AFF_GE` | `WEDGE_GE_EQ_AFF_GE`（LA5:2024，std3）+ **`IsClosed (affGe {u0,u1} {u2,u3})`：无公开件** | ❌ 缺口 |
| `= π` | :3671 `CLOSED_WEDGE_EQ_PI` = `AZIM_PI_WEDGE_GE_CROSS_DOT` + 闭半空间 | `AZIM_PI_WEDGE_GE_CROSS_DOT`（LA5:6058，std3）+ `isClosed_Ici.preimage` 连续式（模板在 TopologyFan:2624） | ✅ 可落 |
| `> π` | :3686 支 = `AZIM_SPLIT_POINT` + `WEDGE_GE_SPLIT` + `CLOSED_UNION` | `AZIM_SPLIT_POINT` 原为 PA18 sorry 桩，但**现可绕开**：`IN_CONV0_IMP_AZIM_PI`（LA5:7459，std3）+ `IN_CONV0`（LA5:4105，std3）给中点 `u0 ∈ conv0_p2 {u2, 2•u0−u2}`；`WEDGE_GE_SPLIT`（PA18:7661，**std3**）+ `AZIM_BASE_SHIFT_LE`（PA18:7649，**std3**） | ✅ 可落（~100 行） |

### 唯一缺口（精确）

`IsClosed (affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3))` —— **公开件不存在**。树内只有 private 全套：
* TameLp §9l.1「闭扇 kit」：`yk10_isClosed_affGe22`（:9968）+ `yk10_affGe22_eq_union`（:9928）+
  `yk10_mem_affGe22_iff`（:9862）+ `yk10_isClosed_cone3/2/1/F`（:9832/:9826/:9698/:9648）；
* PlanarityAuto12：`isClosed_affGe_triple`（:1179）+ 同款 private cone 族（`cone3` :913 / `isClosed_cone3` :1100）；
* **该缺口已被上游明确记为未解**：`PackingAuto12:840`（`CLOSED_MCELL` k=2）原文
  「NEEDS: IsClosed (affGe …), upstream Geom/Aff gap」并 `sorry`。

### 成本 / 建议（请裁）

- **自含移植** private cone 理论 + affGe22 特征/并分解 ≈ **250–350 行**，加其余两支 ~100 ⇒ **350–450**，超本单 ≤300（且超止损线）。
- **推荐（a）**：把 TameLp 的 **`yk10_isClosed_affGe22` 由 `private theorem` 改 `theorem`**（1 行可见性改动；
  先例：W22a 已把 `yk6_fs_ncard_gt1` 同款公开）。其 6 个 pairwise-≠ 前提由 `h2/h3`（非共线 ⇒ 两两相异）直给。
  有此件后 **W22d-i ≈ 100–130 行**（EQ_PI ~15 + split-point ~35 + 并件/闭并集 ~40 + 装配 ~20），可 ≥ 标准三落库。
- **备选（b）**：允许 import `PackingAuto18` 用 `WEDGE_GE_SPLIT`/`AZIM_BASE_SHIFT_LE`（两者实测 **std3**，
  `#print axioms` 无 sorryAx）；`#print axioms` 按件计量，不会"整章污染"，但与本单「不 import PA18」冲突，需你放行。
- 备选（c）：本单只落 `EQ_PI` + `>π` 两支（~100 行，绕开不会完成的 `<π`）——但单件目标式无法收口，不建议。

### 探针证据

`logs/probe_closedwedge_deps.log`：`IN_CONV0_IMP_AZIM_PI`/`WEDGE_GE_EQ_AFF_GE`/`AZIM_PI_WEDGE_GE_CROSS_DOT`/
`AZIM_RANGE` 全 = `[propext, choice, Quot.sound]`；`wedgeGe = wedgeGe_p2` 由 `rfl`。
`logs/probe_split.log`：`WEDGE_GE_SPLIT`/`AZIM_BASE_SHIFT_LE`/`MIDPOINT_IN_CONV0`/`AFF_GT_0_2` 全 = 标准三。

---

## W22d-i 落体（`LocalAuto7W22dI`）—— ✅ **`CLOSED_WEDGE` 真证（标准三）**

- **文件**：`lean/Kepler/Text/LocalAuto7W22dI.lean`（**221 行**；5 private + 1 public）。
- **patch**：`patch_w22dI.diff`（new file，227 行，仅本文件）。`git apply --check` **PASS**
  @ HEAD `9562a78c`（`462beeb5` 为其祖先；纯新增无冲突）。
- **前置**：`462beeb5`（`TameLp.yk10_isClosed_affGe22` private→theorem，1 行可见性，
  陈述/证体零改；olean 装池）。
- **状态**：**已岛编译并验收**。

### 陈述（与 PA18:7871 逐字；不 import PA18）

```
p22d_closedWedge (u0 u1 u2 u3 : V3) (h2 : ¬Collinear3 u0 u1 u2)
  (h3 : ¬Collinear3 u0 u1 u3) : IsClosed (wedgeGe u0 u1 u2 u3)
```

### 三支结构（实测）

| 支 | 件 | 依赖（全 std3） |
|---|---|---|
| `< π` | `closedWedgeLtPi`（含 `u2 = u3` 退化分支） | `WEDGE_GE_EQ_AFF_GE`（LA5:2024）+ `TameLp.yk10_isClosed_affGe22`（2+2 形）+ `closed_aff_ge_2_1`（TopologyFan:2635，退化 2+1 形） |
| `= π` | `closedWedgeEqPi` | `AZIM_PI_WEDGE_GE_CROSS_DOT`（LA5:6058）+ 显式 `Continuous.inner` 链 + `isClosed_Ici.preimage` |
| `> π` | `azimSplitPoint` + 本地移植 `azimBaseShiftLe`/`wedgeGeSplit` | `IN_CONV0_IMP_AZIM_PI`（LA5:7459）+ `IN_CONV0`（LA5:4105）+ `sum4_azim_fan`（TopologyFan:1105）+ `AZIM_RANGE`（LA5:1549）+ PA18 两件**本地移植**（不 import PA18） |
| 装配 | `p22d_closedWedge` | 三支 + `lt_trichotomy` + `IsClosed.union` |

`> π` 支 = 105 行 ≤ 130（派单报线），未触发拆分。

### 编译中修正的三处（均机械，陈述零改）

1. **`h23 : u2 ≠ u3` 不可由 h2/h3 导出**（`u2 = u3` 与两条非共线前提相容；
   HOL `CLOSED_AFF_GE` 本身无互异前件）⇒ `< π` 支对 `u2 = u3` 单开退化分支：
   `{u2,u3}` 塌缩为 `{u2}`，走 `closed_aff_ge_2_1 h2`；仅 `u2 ≠ u3` 支用
   `yk10_isClosed_affGe22`（6 互异全有）。
2. `= π` 支 `fun_prop` 证不出 `Continuous fun x => N ⬝ᵥ (x − u0)` ⇒ 换
   `continuous_const.inner (continuous_id.sub continuous_const)` +
   `simpa only [inner_eq_dot, WithLp.ofLp_sub]`（TopologyFan:2624 同款）。
3. `▸` 不解 regular def `Collinear3` ⇒ `hcol` 改显式 `Collinear ℝ {…}` 标注后 cast
   （`closed_aff_ge_1_2` 同款：`have hc' : Collinear ℝ {u0,u1,u2} := hset ▸ hc;
   exact h2 hc'`）。

其余预置风险（命名空间、`module` 中点等式、`wedgeGe = wedgeGe_p2` 的 `rfl`、`wedge` 解析）
**一次通过**。

### 验收证据（实测）

- **岛编译** `logs/compile_w22dI.log`：**RC=0**，`error` = **0**，`warning` = **0**；
  4.48 s real / 峰值 RSS **5,964,972,032 B**；起编前 `ps aux | grep 'bin/lean'` = **1**
  （BIEFJHU phase B 尾巴，并发 ≤3 合规；`logs/ps_before_w22dI.txt`）。
- **`#print axioms` 四条**（编译即执行，全零 sorryAx）：
  - `closedWedgeLtPi` / `closedWedgeEqPi` / `azimSplitPoint`（private）→
    `[propext, choice, Quot.sound]`
  - `Kepler.Text.p22d_closedWedge` → `[propext, choice, Quot.sound]`
- **卫生**：禁词 = **0**；comment 深度 max=1 / 末=0；主仓 **tracked** 改动 = **0**
  （HEAD `9562a78c`，`git status --porcelain` 空）。
- **olean 装池**：`lean/.lake/build/lib/lean/Kepler/Text/LocalAuto7W22dI.olean`（305,128 B）。
- **不 import PackingAuto18**：axioms 面无 `sorryAx` 污染。

### 判据接线（机器已核）

W22d-ii（`LocalAuto7W22dJ`，`fd554fb5`）的 `hclosed` 槽原文：
`∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
IsClosed (wedgeGe u0 u1 u2 u3)` —— 与 `p22d_closedWedge` **逐字同型**，
`exact p22d_closedWedge` 一行即填。

### 交接

- 未主张 W22d 收口；装配/接线在编排者。本件只证 HOL `CLOSED_WEDGE`
  （leaf_cell.hl:3686-3709）本体，不证两个兄弟 `CLOSED_WEDGE_LT_PI/EQ_PI` 的独立公开形
  （已内联为 private 支）。

