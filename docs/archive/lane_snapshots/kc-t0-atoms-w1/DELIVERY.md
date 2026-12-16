# DELIVERY — `kc-t0-atoms-w1`（Kc T0 三原子 `R0_0_3`/`R0_1_3`/`R0_2_2` 真证接线）

日期：2026-12-01。车道 `/tmp/kc-t0-atoms-w1/`；交付快照
`~/c17_backup/lane_snapshots/kc-t0-atoms-w1/`。
基线 = 主仓 `HEAD f2b63870`（车道开工时为 `dd012b19`；期间编排者落库 wave-a
`b418312e` / T11 slice B `86446ef9` / import-slim `9bb3694f` / hygiene `9c7e7050`，
shadow 已 rebase 到 `f2b63870` 并在新态重编复验，见 Evidence §4）。工具链 = Lean 4.32.2（`.lake-432` 池口径）。
**验收语言：`#print axioms`（本车道 4.32 岛实测；池 = APFS CoW 克隆主仓
`.lake-432` Kepler olean 树，10,153 olean；4 条 pre-existing `pool/shadow/`
symlink 按 2026-11-30 用户裁决原样保留，Kepler/ 顶层树内 0 symlink）。**

## 0. 判词总表

| 件 | 判词 | rc | axioms | 证据 |
|---|---|---|---|---|
| 新模块 `Kepler.Nli.KcblrqcT0.T0Atoms`（175 行）编译 | **GO** | 0 | 三原子 + 2 通用引理全标准三 | logs/07_T0Atoms_v7.out, 08_ProbeT0.out |
| `#print axioms` 三原子探针 | **GO** | 0 | `[propext, Classical.choice, Quot.sound]` ×3，零 `sorryAx` | logs/08_ProbeT0.out |
| 接线 patched `NliKcblrqcSplit` 岛编译（+4/−3，陈述行逐字冻结） | **GO** | 0 | — | logs/09_NliKcblrqcSplit_patched.out |
| patched `Nli.lean` e2e 岛编译（pool432c 快路） | **GO** | 0 | 三接线原子标准三；前台仍含剩余 sorryAx（预期） | logs/15_Nli_e2e.*, 16_ProbeFinal.out |
| G7（`deltaX_ge_128`） | **不重做**（任务明示已被已落库 `C549StmtBridge.deltaX_ge_128` 覆盖） | — | — | — |

**一句话**：Kc T0 三原子（`KcblrqcIneqDef` 切片② r=0 行 (0,3)/(1,3)/(2,2)）
按勘误路线（tauq_lo/taup_lo，非 JEJTVGB_concl 提取）全部真证，
`NliKcblrqcSplit.lean` 三处 `:= sorry` 换真证（陈述行逐字冻结），
`#print axioms` 全标准三零 sorryAx；SORRIED 锥口径预期 462 → 459（`f2b63870` 口径 462 = wave-a 落库后；−3 待编排者复核）。

## 1. 路线（HOL taup_lo/tauq_lo 的 Lean 重建；对 kc-wave-a-w1 §4 勘误的落地）

1. **Lean `typeOfNode` 的结构红利**：HOL `type_of_node` 是抽象三元组，需
   `NODE_TYPE_lemma`（tame_general.hl:488，`lemma n`）化为 dart 级基数；
   Lean 折算 `typeOfNode`（TameLp/Part01.lean:367-371）**按定义**就是三张
   meet-node 面集的 `Set.ncard` 三元组，故假设
   `typeOfNode H d = (p,q,0)` 直接给出「q 张四边形面、0 张 exceptional 面」，
   **NODE_TYPE_lemma 无需消费**（在库 Part01:909 未用）。
   wave-a §4.2 的缺口 (a)（NODE_TYPE_lemma Lean 对应）**在 Lean 折算下不存在**。
2. **每面下界**（= wave-a 缺口 (b) 的化解）：四边形面 `0.206 ≤ tauVEF_p2`
   （`ineq_tau4_tauVEF_std`，Part02:4567，消费 `hmain.1 = JEJTVGB_std_concl`）；
   三角形面 `0 ≤ tauVEF_p2`（`ineq_tau3_tauVEF_std`，Part01:2071，消费
   `hmain.2.1 = JEJTVGB_std3_concl`）。wave-a 担心的 `tauVEF_p2` vs `tauVEF_std`
   函数层差**不是缺口**——goal 与下界件同为 `tauVEF_p2`，无需 a_tau 均值层
   （HOL 的 `a_tau`/`SUM_BOUND_GEN` 除法均值结构在 Lean 折算里直接以
   「面集 setSum + 逐面下界」替代，比 HOL 更直接）。
3. **exceptional 排除**：面 card ≥ 3 由 `CARD_FACE_GE_3_TL`（Part01:2578）+
   `SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL`（Part01:654，消费
   `hc.2.2.2.2.2.1`）装配；card = 3 ∨ 4 ∨ ≥ 5 三分，≥ 5 支与 r=0
   （ncard = 0 ⟹ 空集，`Set.ncard_pos` 反证）矛盾。
4. **合成**：`0.206·q ≤ Σ quad 面 ≤ Σ face-meeting 面`（两枚新通用 setSum
   有限和引理：`setSum_ge_const_mul`（逐点下界 ⟹ `c·ncard ≤ setSum`，
   HOL `SUM_BOUND_GEN` 下界形）+ `setSum_le_setSum_of_subset`（子集 +
   逐点非负 ⟹ 单调））。
5. **数值收口**：`bTame 0 3 = 0.618 = 0.206·3`、`bTame 1 3 = 0.618`、
   `bTame 2 2 = 0.412 = 0.206·2`（bTame 表 Part01:385；全部精确相等，
   无 slack 缺口）。
6. **G1–G6/G7**：本三原子**零几何桥需求**（不需要 azimDart 接线，不需要
   fully_surrounded 组合；`LpFan` 装配用既有 `contravening_lp_fan_of_fan`
   Part01:785）。G7 按任务不重做。

## 2. 交付面（patch.diff）

| 文件 | 内容 |
|---|---|
| `lean/Kepler/Nli/KcblrqcT0/T0Atoms.lean`（新增，175 行） | `setSum_ge_const_mul` + `setSum_le_setSum_of_subset`（通用）+ `faceMeeting_finite` + `core_le`（T0 核）+ 三原子真证（陈述 = NliKcblrqcSplit 冻结行逐字节转录） |
| `lean/Kepler/Nli/Assembly/NliKcblrqcSplit.lean`（+4/−3） | 1 import + 三处 `:= sorry` 换 `:= Kepler.Nli.KcblrqcT0.nliKcblrqcR0_*`（陈述行逐字冻结；其余 27 条原子不动） |

- `Nli.lean` **零改动**：前台 `nliKcblrqcIneqDef`（Nli.lean:5435）按位置分派
  消费 30 条原子名，原子陈述不变 ⟹ 前台自动改善。
- **与 `kc-wave-a-w1` patch 的重叠**：wave-a wiring 只改 `Nli.lean`
  （`nliLp_*` 三处）、assets 在 `Nli/WaveA/` 与 `Text/TaylorSecond/NLI6/C2570626711/`
  ——与本 patch（`Nli/KcblrqcT0/T0Atoms.lean` 新文件 +
  `NliKcblrqcSplit.lean` import/三体）**逐文件不相交**，无 rebase 冲突。
- 陈述冻结核对：patch 内三处 `-` 行 = `:= sorry` 尾、`+` 行 = 同语句换证；
  `git diff --stat` = `179 insertions, 3 deletions`（175 新文件 + 4/−3）。

## 3. patched Nli.lean e2e（**完成**；logs/15_Nli_e2e.* + logs/16_ProbeFinal.out）

自建补池驱动跑到 Shard0011 时，编排者巡检指出快路：`kc-wave-a-w1` 的完整池
`/tmp/kc-wave-a-w1/pool432b`（13,709 olean、0 symlink、含 NLI6 全链 + C549G5
全 18 shard + C549 1,983 叶 + C257 链 + wired Nli.olean）。采纳：CoW 克隆为
`pool432c`，overlay 本车道全部 fresh olean（KcblrqcT0 三件 + patched
`NliKcblrqcSplit.olean` + Wt0JetKit 等按 `f2b63870` 源重编件），然后：

- **patched `Nli.lean` 全量岛编译 rc=0、0 error**（峰值 RSS 10.76 GB；
  432 条剩余 `declaration uses sorry` 警告 = 其余债，与本车道无关）；
- 终探针（logs/16_ProbeFinal.out，import Kepler.Nli.Assembly.Nli）：
  - `Kepler.Assembly.nliKcblrqcR0_0_3` / `R0_1_3` / `R0_2_2`：**全标准三、零 sorryAx**；
  - `Kepler.Assembly.nliKcblrqcIneqDef`：`[propext, sorryAx, Classical.choice, Quot.sound]`
    ——仍含 `sorryAx`（其余 27 条原子 + 其余债未动，**预期**）；
  - 对照 `Kepler.Assembly.nliLp_2570626711`（wave-a 落库件）：标准三
    ——证 pool432c 自洽。

背景事实存档（对编排者）：主仓 `.lake-432` 池缺整个 NLI 证书层 olean（历史
lane 私有池现象），主池现状连 `Nli.lean` 都无法编译。本车道的递归补池驱动
（`scripts/backfill_nli.py`，serial ≤1 lean + guard，missing/unknown-prefix/
裸顶层 import 自动解析，mtime 跳过可 kill/resume，实测扛过三次平台 SIGKILL）
与补到一半的车道池（`/tmp/kc-t0-atoms-w1/pool`，C549 叶 ~450 件）保留可用。

## 4. 纪律遵守

- 主仓 tracked 零改动（本车道未写主仓；`docs/priority-queue.md` 的未暂存改动
  为编排者并行记账，非本车道所改）。
- 池 = APFS CoW 克隆（`cp -Rc`，Kepler/ 树内 0 symlink；`pool/shadow/` 4 条
  pre-existing symlink 按 2026-11-30 裁决不动）。
- ≤1 lean（build432.sh 内嵌 `guard_wait` + PPID=1 自杀检查；无 `exec` 起
  lean）；单次编译峰值 RSS 5.98 GB；无 lake build / auto_gate.sh / 地图仪器。
- 零新增 axiom/sorry/admit/native_decide（新增 175 行 grep 核对 0 命中；
  `#print axioms` 输出见 logs/08_ProbeT0.out）。零陈述改动。
- 永不超时（AGENTS §3）；所有长任务异步 + checkpoint。

## 5. 遗留与建议（给编排者）

1. **锥内 SORRIED 预期 −3**（466 → 463 口径待编排者按 pq 文件头复核）：
   三条 `nliKcblrqcR0_*` 原子脱离 sorryAx；前台 `nliKcblrqcIneqDef` 仍含
   `sorryAx`（其余 27 条原子 + `nliKcblrqcIneqDefIds` 等未动）。
2. **同法可再关 17 条 r=0 行**：`core_le` 对任意 `(p,q)` 型直接可用，但需
   每行的 `bTame p q ≤ 0.206·q` 数值支——只有 (0,3)/(1,3)/(2,2) 满足
   （`bTame 2 1 = 0.797 > 0.412` 等，须 taup 侧三角面下界或更强输入才能收，
   属 T1/T2 后续车道范畴）。
3. **主池 NLI olean 缺件是普遍现象**（历史 lane 池私有）：后续任何 Nli.lean
   级验收岛都要走本车道的递归补池脚本（`/tmp/kc-t0-atoms-w1/backfill_nli.sh`，
   已含在快照 scripts/），建议编排者考虑把补齐做进主池一次性固化。
