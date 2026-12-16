# DELIVERY — lane `aq11-fin`（AQ11 叶收口，AQ1 兄弟叶）

- **结论**：`theorem aq11 (L : fgraph ℕ) (hL : GoodList L) : aq11Concl L hL` **真证落地**
  （HOL `AQ11_concl`，AQ11.hl:229-:277）。塔真证 6/13 → **7/13**（待编排者落库对表）。
- **patch base**：`f1f78dd1`（2026-11-09；patch 只**新增一个文件**，任意 HEAD 可 `git apply --check`）。
- **lane 工作区**：`/tmp/aq11-fin/`；lean `v4.32.2`（`lake env printenv LEAN_PATH` + 镜像 root 岛协议）。
- **交付物**：`patch_aq11.diff`、`JcajyduAqLeaf11.lean`（214 行）、`scratch_baseline.lean`
  （118 行 scratch 底稿）、`logs/`（岛编译 + 四轮侦察探针）、本文件、`Evidence.md`。

## §1 文件构成（214 行 = 头注 65 + import/骨架 21 + 六件代码 86 + 文档注释/空行 33 + 收尾/探针 9）

| § | 公开件 | HOL 锚 | Lean 代码行 / 块行数 | 结论形 |
|---|---|---|---|---|
| 1 | `aq11_elementInNtransSuc` | AQ9.hl:1031–1081（50 行） | 9 / 17 | `f1∈N → f1≠r → f1∈ntrans 1`（**无条件形**） |
| 2 | `aq11_eListMemFlatten` | AQ11.hl:116–188（73 行） | 33 / 40 | `eList x ∈ N.flatten`（**去 ¬final**） |
| 3 | `aq11_eListNotMemFinal` | AQ11.hl:39–115（77 行） | 12 / 16 | `¬final r → eList x ∉ r`（**合取 7 反证**） |
| 4 | `aq11_findListENotR` | AQ11.hl:189–206（18 行） | 11 / 18 | |
| 5 | `aq11_findListEListConst` | AQ11.hl:207–227（22 行） | 14 / 20 | **吃 `aq1`**（flatten Nodup） |
| 6 | **`aq11`** | AQ11.hl:229–277（49 行） | 7 / 8 | `aq11Concl` 全式，槽冻结不动 |

**决定性捷径（本批核心）**：`MarkedListSpine`（TameList7:499）**第 7 合取就是**
`finalListSpine L (findListSpine N (eList x))` = `hm.1.2.2.2.2.2.2`。主证两支
（`ntransId` / ⑤ 改写）都直接落该投影；helper ③ 也用它把 HOL 的 77 行
FST/`list_ext_power_in_darts`/`uniq_sublist_unique` 长链压成 13 行。

## §2 scratch → 正式文件（diff 说明）

- scratch 底稿 `scratch_baseline.lean` = `/tmp/aq11-recon/root/Probe4.lean`（118 行，
  6/6 探针标准三，**已由编排者采信**）。
- 正式文件 = 同一批声明 + **新增**：头注（HOL 锚 / DIFFERS / 边界）、两句 `/-!` 节注、
  审计锚注释。
- **一致性实测**：取两文件的 `namespace … end` 区间、剥掉文档注释后逐行 diff，
  **90 行代码（含 namespace/options/opens）、0 差异**（`diff lines: 0`）⇒ 正式文件的证体与已经 scratch 验证的
  文本逐字相同，没有"转写引入的新风险"。

## §3 机器证据（摘要；原样输出见 `Evidence.md`）

1. 岛协议（镜像 root = `/tmp/aq11-fin/root`）：
   `LEAN_PATH="$(主仓 lake env printenv LEAN_PATH)" nice -n 19 ~/.elan/bin/lean
   -o /tmp/aq11-fin/JcajyduAqLeaf11.olean Kepler/Text/TameSpine/JcajyduAqLeaf11.lean`
   ⇒ **RC=0**，`grep -c error` = **0**，olean 86,816 bytes。
2. 6 条 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`，**零 sorryAx**
   （含 `aq11` 本体；间接说明 `aq1` 与 `aq10_nextMarkMemRTrans` 均干净）。
3. 静态：comment depth max=1 / final=0；禁词 `axiom`/`sorry`/`admit`/`native_decide`
   仅头注声明句 + `#print axioms` 审计锚；零新增定义、零陈述改动。
4. `git apply --check`（真实 HEAD `f1f78dd1`）PASS；主仓 `git status` 无本 lane 相关条目。

## §4 DIFFERS（相对 HOL，已在文件头逐条记账）

1. ② 去 `~final_list L r`（HOL 证体未消费；node 闭包与 `next_mark_mem_r_trans` 无条件）。
2. ① 去 `good_list`/`good_list_nodes`/`marked_list`（HOL 证体只落 `MEM3_replace`）。
3. ③ 走「合取 7 + `findListUniq`」而非 HOL 的 FST 长链（同结论）。
4. `hL`/`hgn` 显式入参（沿 Spine 约定）；`hgn` 仅 ② 直接消费（③ 未消费，HOL 同）。
5. 公理面 6/6 标准三。

## §5 雷区执行（按批准的四条）

1. `open Kepler.Text.TameLp (…)` 的名单**未含** `normalListListOfDarts`（它在
   `Kepler.Text.TameSpine`；本文件在 `namespace Kepler.Text.TameSpine` 内直接可用）。
2. `prevEl_nextEl` 用全名 `Kepler.Text.TameLp.prevEl_nextEl`。
3. `nList` 展开 `rw [nList, hface, hprev]`（`rfl` 级已验）；幂桥用
   `← Function.iterate_one (nList L)` 方向。
4. 零新增定义、零陈述改动（`aq11Concl`，TowerBase:300 冻结）。

## §6 侦查结论对账（旧 19 件负探针 → 本轮实测）

- 真缺并本轮补上：`element_in_ntrans_suc`（①，10 行）+ 4 个叶 helper（②③④⑤）。
- **假阴性纠正**（已入档）：`aq1`（当时未证，现已落 `cc6de785`）、
  `nextMarkMemRTrans` → `aq10_nextMarkMemRTrans`、`memFindList` → `findListSpineMemN`。
- **不需要**：`fstNListPower` / `listExtPowerInDarts` / `nListExtNList`
  （Lean 的 `nList` 即 `nodeMap` 列表形，走 `nListPowEqNodeMapPow` + `pow_nodeMap_mem_node`
  + node 闭包；HOL 的 FST/darts 路线只为在无 nodeMap 桥处凑 `MEM_hypermap_of_list_node`）。
  ⇒ **与 AQ8 无撞车**（AQ8 独占，已转告 j3-t6d）。

## §7 UNRESOLVED

- 无。6 条目标题全真证、零新增公理、零 sorry；单波完成，未触发止损（214 < 450）。
