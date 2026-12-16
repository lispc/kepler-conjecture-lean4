# jcajydu-aqfin — AQ 塔 split.1 支收口（E4d-a-4 `fLastSplit1` + E4d-b `aq3Concl`）

HEAD 基线：`374ee1ec`（E4d-a-3 `JcajyduAqSplit1F.lean` 落库版，2026-11-09）
工作目录：`/tmp/jcajydu-aqfin/`｜快照：`~/c17_backup/lane_snapshots/jcajydu-aqfin/`

**结论：件 A（`fLastSplit1`，249 行）与件 B（`aq3` = `aq3Concl`，66 行）全真证；
两件岛编译 RC=0、`error` 计数 0、`#print axioms` 均 = 标准三、零 `sorryAx`；
两 patch 带 `lean/` 前缀且 `git apply --check` PASS；主仓 tracked 零改动。**

两 patch 分开交付（件 A 落库不以件 B 为条件）：

| patch | 文件 | 行数 | 声明 |
|---|---|---|---|
| `patch_A.diff` | `lean/Kepler/Text/TameSpine/JcajyduAqSplit1G.lean`（新） | 249 | `getLast!_singleton`（private）+ **`fLastSplit1`** |
| `patch_B.diff` | `lean/Kepler/Text/TameSpine/JcajyduAqSplit1H.lean`（新） | 66 | **`aq3`** |

⚠ **件 B 依赖件 A**（`JcajyduAqSplit1H` import `JcajyduAqSplit1G`）：落库顺序 A → B；
但件 A 单独落库/验收完全独立（件 A 不 import 件 B 任何东西）。

---

## 件 A：`fLastSplit1`（`JcajyduAqSplit1G.lean`，249 行）

陈述（工单原文、逐字）：

```lean
theorem fLastSplit1 (L : fgraph ℕ) (hL : GoodList L) (hgn : GoodListNodesTl L hL)
    (hunL : ∀ l ∈ L, l.Nodup)
    {N : List (List (ℕ × ℕ))} {r : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hm : MarkedListSpineFull hL N r x) (hf : ¬finalListSpine L r) :
    fLastSpine L (splitNormalListSpine L r (findFaceDarts L (lYSpine L r x))
      (lYSpine L r x) (prevEl r (lZSpine L N r x))).1
```

四支装配（支序按交接备注 §6：**先否证 `ra = z1`，再按 `new1` 空/非空分流**）：

| 段 | 内容 | 用件 |
|---|---|---|
| 段1 | `split.1 = new1.reverse ++ f1`（`new2` 的 `nextEl r z1` 先 `rw [nextElPrevElUniq hrnd z]` 折成 `z`）；`split.1.getLast! = z1` | `split1Unfold`、`nextElPrevElUniq`、`getLast!AppendRight` |
| 段3 | `ra = z1` **否证**：`z1 = fList (eList y)`（loop + `nextRNotEqF`）、`z = fList (eList z1)`（loop + `prevRNotEqF` + `nextElPrevElUniq`）经 `nodeMapSymmEqFList` 翻成 `nodeMap z = z1`、`nodeMap z1 = y` ⇒ `y ∈ node z`（2 次幂）⇒ `node y = node z` ⇒ `z ∈ node y`；配 `z ∈ face y` 与 `simpleHypermapList` 的 `node ∩ face = {y}` 塌出 `z = y`，撞 `hqymrtx3List` | `nextRNotEqF`/`prevRNotEqF`/`nextElPrevElUniq`/`nodeMapSymmEqFList`/`node_eq_of_mem`/`faceTableSubset`/`simpleHypermapList`/`hqymrtx3List` |
| 段2 | `ra ≠ z1` × `new1 ≠ []`：`z1 ∉ new1.reverse`（`z1NotMemNew1` + `List.mem_reverse`）+ `f1.idxOf z1 = len−1`（`idxOfF1OfNe`）⇒ `split.1.idxOf z1 = len−1` ⇒ `nextEl = head!`（`nextElOfIdxLast`）⇒ `head! = LAST new1`（`List.head!_append` + `head!Reverse`）⇒ `lastNew1EqFList`（`lastWindowEqEListZ1` 供 `d1 = eList z1`） | 同左 |
| 段4 | `new1 = []` 空窗：`new2 = []`（块非空逆否）⇒ `split.1 = f1`、`nextEl f1 z1 = ra`（`nextElF1Z1OfNe`）；`betwnNilNextOfNodup`（**面侧** `f = findFaceDarts L y`）给 `fList y = z`，两面 loop 二择一（`nextRNotEqF`/`prevRNotEqF` 排除）给 `ra = fList (eList y)`、`z = fList (eList z1)` ⇒ `fListInjDarts` 得 `y = eList z1` ⇒ `ra = fList z1` | `betwnNilNextOfNodup`/`fListInjDarts`/`nextElF1Z1OfNe`/`eList_eList` |

### §1 与工单/交接备注的差异（**一条路线勘误**，机器证据）

**段3 不走 FST/`QRDYXYJ_list` 路线**（DELIVERY §E4d-a-1 §1 的路线 (A)、E4d-a-3 §2 第 5 步）。
理由（`#print axioms` 实测，见 `Evidence.md` §4）：`qrdyxyjList` 本身 = 标准三，但它要
`hmk : IsMarked`；`IsMarked` 的唯一供给 `markedListMarked` **带 `sorryAx`**，根源是
`markedListIsNodeNondegenerate`（`TameList16.lean:1095`，证体 `:1109` 显式 `sorry`，
`dart_of_card_node` 未移植的在案债）。⇒ 走 FST 路线会把在案债注进 `aq3`，违 §1「零 sorryAx」。
**改走 node 轨道 + Simple**：`z1 = nodeMap.symm y` 与 `z = nodeMap.symm z1`（`nodeMapSymmEqFList`）
给出 `nodeMap z = z1`、`nodeMap z1 = y`，于是 `y ∈ node z`（二次幂）且 `node y = node z`；
`z ∈ face y` 由 `faceTableSubset`（`Kepler.Text.TameCorrCard`，零 Assembly 本体 import）供给；
`simpleHypermapList`（`TameList14`，标准三）的 `node y ∩ face y = {y}` 直接塌出 `z = y`，
撞 `hqymrtx3List`（`y ≠ z`）。**同结论、零 Skolem 参、零 sorryAx**；HOL 原版亦在
`AQ23.hl` 的 AQ3 证明体里消费 `simple_hypermap_uniq`（`:437`/`:485`/`:558` 三处实测命中），
路线有原版背书。
**新增 import 仅一条**：`Kepler.Text.TameCorrCard`（为 `faceTableSubset`）。

交接备注其余各条**全部按原文执行**：`nextElPrevElUniq`（带 q，前提仅 `s.Nodup`）；
`loopListSpine` 二择一方向；`hne` 同一证明项（`have hneNew := …` 一次绑定，两件共用）；
`new2` 的 `nextEl` 差值先 `rw [nextElPrevElUniq hrnd z]`；`lastNew1EqFList` 的
`hmem`/`h2` 两个逐点前提；段2 **不用** `nextElAppendOfNotMem`（它在段3 用，且段3 的
`f1.idxOf z1 = 0`、`1 < f1.length` 满足其界）。

---

## 件 B：`aq3`（`JcajyduAqSplit1H.lean`，66 行）

```lean
theorem aq3 (L : fgraph ℕ) (hL : GoodList L) : aq3Concl L hL
```

两槽同式（`aq2` 同款骨架）：

| 支 | 内容 | 用件 |
|---|---|---|
| `final` | `ntransId` 折回 `N` ⇒ `NormalListSpine` 合取 3（`hm.1.2.1.2.2.1`） | `ntransId` |
| `¬final` × `s ∈ N` | `memReplaceCases` 第一源 ⇒ 同上 | `memReplaceCases` |
| `¬final` × `s = split.2` | **`aq3Split2FLastClean`**（E2/E3 落库件，陈述逐字对齐：`splitNormalListSpine L r (findFaceDarts L (lYSpine L r x)) (lYSpine L r x) (prevEl r (lZSpine L N r x))` 的 `.2`） | `aq3Split2FLastClean` |
| `¬final` × `s = split.1` | **`fLastSplit1`**（件 A，同一实例化 `.1`） | 件 A |

**载体记账（一处必须现取的前提）**：`aq3Concl` 的既有 def **没有** `∀ l ∈ L, l.Nodup` 槽
（陈述冻结，不改）；而两槽都吃它 ⇒ 由 `hm.1.1.simple : (hypermapOfList L hL).Simple`
经 `simpleHypermapUniq L hL hgn`（`TameList14`，`simple ↔ all uniq L`，标准三）现取：
`(simpleHypermapUniq L hL hgn).mp hm.1.1.simple`。HOL `AQ3` 证明体同样在
`DICH_ASM_TAC (0)[Tame_defs2.marked_list]` 后展开 `good_list`/`simple_hypermap_uniq`，
零新前提、零陈述改动。

---

## 验收（三件套，全机器证据；逐条见 `Evidence.md`）

1. **岛协议单文件编译**（两文件各一次，文件在 `Kepler/Text/TameSpine/` 下的镜像 root 里）：
   - `JcajyduAqSplit1G.lean` → **RC=0、`error` 计数 0**、`fLastSplit1` = `[propext, Classical.choice, Quot.sound]`
   - `JcajyduAqSplit1H.lean` → **RC=0、`error` 计数 0**、`aq3` = `[propext, Classical.choice, Quot.sound]`
2. **探针在文件末尾**（每件一条）：`Split1G:249 #print axioms … fLastSplit1`；`Split1H:66 #print axioms … aq3`。
3. **olean 回灌**：`fLastSplit1` 的 olean 放进 `Kepler/` 硬链农场后由**新进程** `import` 成功并复现标准三。
4. **禁词**：代码面（去块注释/行注释后）`sorry`/`admit`/`native_decide` = **0**；`axiom` 唯一命中 =
   `#print axioms` 命令名本身。注释散文未新增字面 `-/`。块注释深度 **max 1 / final 0**。
5. **patch**：`patch_A.diff`（255 行）/`patch_B.diff`（72 行），均带 `lean/` 前缀，
   `git apply --check` **PASS**（先在工作树 `374ee1ec` 验；收工时 HEAD 已前进到
   `414ae90b`（他人落库 TAV2 Wave 0），**在 `414ae90b` 上复验仍 PASS**）。
6. **主仓 tracked 零改动**（本车道零写入主仓；`git status` 里的
   `M lean/Kepler/Text/LocalAuto7.lean` 与两条未跟踪 `Reduction3Thm9D*.lean` **非本车道产物**，
   开工前/收工后一致，见 §4）。
7. 全程并发编译 = 1（每次起编译前 `ps aux | grep elan/bin/lean` 零命中；`nice -n 19`）；
   无 `lake build`、无 `auto_gate.sh`、无地图仪器。

---

## §2 规模与止损记账

- 件 A：**249 行**（工单估 ~135，DELIVERY 估 90–130 ⇒ 超估 ~1.7–2×，但 **< 450 硬线**，
  未触发 AGENTS §7 止损）。超估来源：段3 换路线后新增 node/Simple 的 6 个中间等式（~35 行）
  + 段2/段4 的大项长句（`splitNormalListSpine` 全展开项在 ~15 条 `have` 里重复书写，无法 `set`
  消歧，见 §3 雷区）。轮次 **r1→r5 共 5 轮 = 4 轮机械 + 1 轮路线改判**：
  r1/r2/r3 = 机械类（`eList` 展开不匹配 / `rw` 改写过度 / `simp` 把 `new1.reverse ≠ []`
  展开成存在量词）；**r4 = 0 error 但探针出 `sorryAx`**（根因 `markedListMarked`，
  见 §1）⇒ 段3 换路线（FST→node+Simple）后 r5 全绿。**未触发**「同一处 3 轮结构性卡死」。
- 件 B：**66 行**（估 20–30 ⇒ 2×，超估来自 §1 的 header 记账 + `aq3Concl` 无 `hunL` 槽的现取
  + 探针；同上，无结构性卡死，r1 一次通过）。

## §3 新雷区（本批实测，建议入 AGENTS §7.1 / 交接）

1. **`markedListMarked` 带 `sorryAx`**（根源 `TameList16:1109` 的 `sorry`）⇒ 任何要
   `IsMarked` 的件（`qrdyxyjList`、`hqymrtx1List`）**不能进 aq3 的依赖面**。
   本批已实测；凡 aq 塔后续用 `Hypermap.parameters` 的件都要先 `#print axioms` 逐个查。
2. **`simpa using h` 会在「项」上展开 `eList` 而不在「目标」上展开**（`eList d` 与 `(d.2,d.1)`
   在 `simp` 下不同步）⇒ 报「After simplification, term has type …」的假不匹配。正解：
   不用 `simpa`，直接 `exact`（`(eList y).2` 与 `y.1` 是 defeq，`exact` 接受）。
3. **`rw [h]` 会改写 RHS 里的同名子项**（`hz1e : z = fList (eList (prevEl r z))` 里的 `z`
   在 RHS 也出现 ⇒ `rw` 把右侧 `prevEl r z` 一起换掉，目标被毁）。正解：
   `conv_lhs => rw [h]`，或先把结论式倒过来用 `Eq.trans`。
4. **`rw [pow_two, Equiv.Perm.mul_apply]`** 是 node 二次幂展开的稳式（`pow_succ`+`pow_one` 两发也可，
   但要小心 `a^1 (a z)` 的中间形）。

## §4 观察（非本车道产物，供编排者裁决）

`git status --short` 在收工时显示：
- ` M lean/Kepler/Text/LocalAuto7.lean`（**tracked 文件被改**；本车道全程只读主仓、
  零 `git add`/`commit`/写操作，开工时该行不在 status 里 ⇒ 属**其他车道**的主仓写入）；
- `?? lean/Kepler/Text/Reduction3Thm9D.lean` / `?? …Thm9D2.lean`（未跟踪，`j3-t9c2` 线产物）。
本车道交付不受影响（两 patch 只新增两条 `TameSpine/JcajyduAqSplit1{G,H}.lean`）。

## §5 复跑命令

```bash
cd <repo>/lean && LP="$(lake env printenv LEAN_PATH)"
# 件 A 岛编译（把文件放在镜像 root 的 Kepler/Text/TameSpine/ 下）
cd /tmp/jcajydu-aqfin/root && LEAN_PATH="$LP" nice -n 19 lean -o /tmp/jcajydu-aqfin/Kepler/Text/TameSpine/JcajyduAqSplit1G.olean Kepler/Text/TameSpine/JcajyduAqSplit1G.lean
# 件 B 岛编译（需 LEAN_PATH 里能解析 JcajyduAqSplit1G：本车道用 Kepler/ 硬链农场 farm/ 前置）
cd /tmp/jcajydu-aqfin/root2 && LEAN_PATH="/tmp/jcajydu-aqfin/farm:$LP" nice -n 19 lean -o /tmp/jcajydu-aqfin/Kepler/Text/TameSpine/JcajyduAqSplit1H.olean Kepler/Text/TameSpine/JcajyduAqSplit1H.lean
# patch
cd <repo> && git apply --check ~/c17_backup/lane_snapshots/jcajydu-aqfin/patch_A.diff
cd <repo> && git apply          ~/c17_backup/lane_snapshots/jcajydu-aqfin/patch_A.diff   # 先 A
cd <repo> && git apply --check ~/c17_backup/lane_snapshots/jcajydu-aqfin/patch_B.diff   # 再 B
```

> 农场 `farm/` 只是验收用（`rsync -a --link-dest` 硬链 `.lake/build/lib/lean/Kepler` + 本车道 olean），
> 不属交付件；件 A 单独验收**不需要**农场（它的依赖全在主仓 `.lake`）。
