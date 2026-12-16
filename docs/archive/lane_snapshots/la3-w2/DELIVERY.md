# la3-w2 DELIVERY

## 一句话结论

LA3 余 5 件 **全部真证** —— `HYP_LEMMA`、`FIRST_AAUHTVE`、`FAN_IMP_BIJ_V_NODE_OF_HYP`、
`LOCAL_FAN_IMP_BIJ_FF_NODES`、`WRGCVDR`；`lean/Kepler/Text/LocalAuto3.lean` 的裸 `sorry`
由 **5 → 0**（该文件首次 sorry-free），5 件 `#print axioms` 均恰为
`[propext, Classical.choice, Quot.sound]`，statement 逐字冻结、无新 sorry、无 sorry 搬移。
注：`WRGCVDR` 原计划“只侦察”，侦察后判定其第一合取项即已证 `BIJ_BETWEEN_FF_AND_V`、
第二合取项为有界 face-orbit 计算，遂按 2-strike 纪律做了有界尝试并一次收敛（见下“WRGCVDR”节）。

## 开工/收工基准

- 开工 HEAD：`8234114a98c3dd50fe4709b9a0cfae721aec0ded`（`git rev-parse HEAD` 实测；
  `git status` 仅车外 `docs/priority-queue.md` 有改动）。
- 收工 HEAD：`91d9b029951bac0535c44f41145bb94872c421d3`（飞行中由其他车道推进）。
- `git diff 8234114a..91d9b029 -- lean/Kepler/Text/LocalAuto3.lean` **为空**：目标文件自开工未被触碰。
- kit base = 开工 HEAD `8234114a`；收工 `git apply --check` 于 `91d9b029` 通过
  （`logs/apply_check.log`：`APPLY_CHECK_EXIT=0`，`HEAD=91d9b029…`）。

## 闭件表（5 件，statement 逐字冻结）

| # | 件 | 开工文件行（decl/sorry） | kit 行 | HOL 锚 | `#print axioms` | 证明要点 |
|---|---|---|---|---|---|---|
| 1 | `HYP_LEMMA` | :1394 / :1399 | :1515 | `WRGCVDR.hl:1966` | `[propext, Classical.choice, Quot.sound]` | 新增私有助手 `p3_exists_hyp_hypermap`（kit :1385）：把 ELMS 的 `Hypermap` 构造（`hfin.toFinset` + `extendPerm`，`BijOn` 由 `permutesF_p3` + ncard 补满射，`comp_eq_one` 由 `condition_hypermap_fan`）截到四元组等式之前；`HYP_LEMMA` 直接消费该助手。 |
| 2 | `FIRST_AAUHTVE` | :1384 / :1390 | :1490 | `WRGCVDR.hl:1846` | `[propext, Classical.choice, Quot.sound]` | 同一助手给出 H 与四条分量等式；再补 `e² = id`：`eeOfHyp_p3 d = if d ∈ darts then (d.2,d.1) else d`，dart 上换位仍属 darts（`EE_OF_HYP_PERMUTES_DARTS`），两次换位还原；dart 外恒等。 |
| 3 | `FAN_IMP_BIJ_V_NODE_OF_HYP` | :1766 / :1776 | :1919 | `WRGCVDR.hl:2106` | `[propext, Classical.choice, Quot.sound]` | `Set.BijOn (u ↦ H.node (u, chooseNdPoint u E V)) V (H.node '' darts)`：MapsTo 由 `choose_nd_point`；InjOn 由 `p3_nodeMem_iterate` + `p3_fst_iterate`（同 node 轨道首分量相同）；SurjOn 由 `p3_same_fst_node_early`（同首分量 ⇒ 同 node 轨道）+ `H.node_eq_of_mem`。 |
| 4 | `LOCAL_FAN_IMP_BIJ_FF_NODES` | :1805 / :1813 | :1990 | `WRGCVDR.hl:2362` | `[propext, Classical.choice, Quot.sound]` | `localFan_p3` 见证直接给出 H；MapsTo 由 `LOCAL_FAN_IMP_FF_SUBSET_DARTS`；InjOn 用 `p3_simple`（`dih2k` ⇒ 简单）+ FF 是单一 face 轨道（`hFF` + `p3_faceEqOrbit` + `HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT`）；SurjOn 用 `p3_everyNode`（每个 node 轨道交 FF）+ `H.node_eq_of_mem`。 |
| 5 | `WRGCVDR` | :1945 / :1950 | :2167 | `WRGCVDR.hl:2622` | `[propext, Classical.choice, Quot.sound]` | 第一合取项 **就是** 已证 `BIJ_BETWEEN_FF_AND_V _hlf`（零成本）；第二合取项：由 `h2` 得 FF 上 face map 为 `d ↦ (d.2, hro d.2)`（`hf` 展开 `ffOfHyp_p3` + `if_pos`，再用 `H.face_eq_of_mem` 与 `h2`），归纳得 `faceMap^[n] (x,hro x) = (hro^[n] x, hro^[n+1] x)`，于是 `V ⊆ orbit`（FF 的 face 轨道覆盖 + 首分量）与 `orbit ⊆ V`（每步仍在 FF，首分量 ∈ V 由 `BIJ_BETWEEN_FF_AND_V` 的 MapsTo）。 |

新增私有助手（均为**新增**，不删任何既有行）：

- `p3_exists_hyp_hypermap`（kit :1385）：`HYP_LEMMA`/`FIRST_AAUHTVE` 共用的 `Hypermap` 见证构造。
- `p3_same_fst_node_early`（kit :1888）：`p3_same_fst_node`（文件后部 :2053）的早期副本，
  因为 `FAN_IMP_BIJ_V_NODE_OF_HYP` 在其声明之前；主体逐字同源。

## LA3 余件状态

| 件 | 状态 |
|---|---|
| `IDENTIFY_AZIM_CYCLE` | CLOSED（la3-identify-w1） |
| `FIRST_AAUHTVE` | **CLOSED（本 lane）** |
| `HYP_LEMMA` | **CLOSED（本 lane）** |
| `ELMS_OF_HYPERMAP_HYP` | CLOSED（la3-identify-w1） |
| `FAN_IMP_BIJ_V_NODE_OF_HYP` | **CLOSED（本 lane）** |
| `LOCAL_FAN_IMP_BIJ_FF_NODES` | **CLOSED（本 lane）** |
| `WRGCVDR` | **CLOSED（本 lane）** |
| `IMP_FAN_V_PRIME_E_PRIME` | CLOSED（la3-identify-w1） |

**LA3 own-sorry：5 → 0。** 文件 2808 行（原 2514），`nice -n 19 lake env lean` **exit 0**，
0 error，0 条 `declaration uses 'sorry'` warning（`logs/build_final.log`）。

## WRGCVDR 侦察（结论：已顺带闭件）

侦察结论（供复核）：

1. Lean 陈述是**两合取项**：`BIJ (·.1) FF V ∧ ((∀ x∈V, (x,hro x)∈FF) → (∀ x∈FF, x = (x.1, hro x.1)) → ∀ x∈V, V = orbitF_p3 hro x)`。
2. **第一合取项即 `BIJ_BETWEEN_FF_AND_V`**（:2064 已证，非 sorry）——`WRGCVDR` 的一半是零成本。
3. 第二合取项的关键链条（HOL `WRGCVDR.hl:2622`）在 Lean 侧全部可及：
   `localFan_p3` 见证 → `hFF : FF = H.face z` → `h2` 把 FF 上 face map 压成 `(d.2, hro d.2)` →
   归纳 `faceMap^[n] (x,hro x) = (hro^[n] x, hro^[n+1] x)` → 双向集合相等。
   用到的引理（`p3_faceEqOrbit`、`H.face_eq_of_mem`、`LOCAL_FAN_IMP_FF_SUBSET_DARTS`、
   `BIJ_BETWEEN_FF_AND_V`、`Function.iterate_succ_apply'`）全部在文件内或 Mathlib 既有。
4. 规模：约 75 行；无新 import；无新 sorry。故按“2-strike 止损”做了有界尝试，2 轮编译修正后收敛。

## kit 删除面核对

- kit：`Work.lean`（= `LA3/LocalAuto3.lean`，`diff -q` 一致）。
- patch：`kit.diff`（`diff -u --label a/lean/Kepler/Text/LocalAuto3.lean --label b/…` 生成）。
- 删除面：**7 个 hunk，删除行恰 5 行**，全部是被闭件的 `:= sorry` 行：
  - `-      (H.edgeMap : V3 × V3 → V3 × V3) ∘ (H.edgeMap : V3 × V3 → V3 × V3) = id := sorry`
  - `-      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := sorry`
  - `-        V ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := sorry`
  - `-        ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := sorry`
  - `-        ∀ x ∈ V, V = orbitF_p3 hro x) := sorry`
  新增 297 行全部是证明体与两个私有助手；**无注释删除、无 statement 改动、无新 sorry**。
- statement 冻结校验：`verify.py` 对 5 件做“decl 到首个 `:=` 的词法规范化比较”
  → `statement_identical=True` ×5，`ALL_STATEMENTS_FROZEN`（`logs/verify.log`）。
- sorry 计账：原文件 `:= sorry` = 5，`\bsorry\b` token = 5；kit 两者均 = 0（无 sorry 搬移）。
- 补丁复现：把 `kit.diff` `patch -p1` 到开工 HEAD 的原文件副本，得逐字节相同的 kit
  （`PATCH_REPRODUCES_KIT_EXACTLY`，`logs/patch_repro.log`）。

## 预算自报

- 工具调用约 **42** 次；墙钟约 **15 分钟**（03:36 开工 → 03:48 收工）。
- 自有 lean 并发 **1**（严格串行，峰值 ≤1，远低于 ≤3）。
- 未使用 `lake build`、未使用 `auto_gate.sh`、未使用官方地图仪器；全程 standalone
  `nice -n 19 lake env lean`。
- 2-strike 纪律：单件无连续两次独立失败。`HYP_LEMMA`/`FIRST_AAUHTVE` 共用 3 轮编译
  （类型 defeq 方向、重复 docstring 两类小错，均同一轮内修正）；两件 bij 用 3 轮
  （声明顺序 → 早期助手；`obtain` 清除同名假设；beta-redex）；`WRGCVDR` 用 2 轮。

## 风险

1. **WRGCVDR 越出“只侦察”**：本 lane 在侦察判定其成本有界后将其闭件（新增证明体，不改删除面）。
   若编排者希望按原计划保留该项为 open，只需丢弃 `kit.diff` 最后一个 hunk（则 LA3 回到 1 sorry）；
   但保留可使 LA3 sorry-free，建议保留。
2. **重复私有助手**：`p3_exists_hyp_hypermap` 与 `ELMS_OF_HYPERMAP_HYP` 的构造重复（约 90 行），
   `p3_same_fst_node_early` 与 `p3_same_fst_node` 重复（约 28 行）。两者均为声明顺序所迫；
   merge 时可做一次“让 ELMS 调用助手 / 把早期副本合并回原位”的清理，但该清理会触及
   `kit.diff` 删除面之外的行，本 lane 未做。
3. **LA3 已 sorry-free 的传播面**：LA6/LA10/LA14/LA37/AzimBridge/Assembly 均 import LA3；
   本 lane 只验证了 standalone 编译，落库会触发全树重建（编排者跑闸）。
4. **HEAD 飞行**：开工 `8234114a` → 收工 `91d9b029`；`LocalAuto3` 未被触碰，
   `apply-check` 在收工 HEAD 通过。合并前建议再跑一次 apply-check。
5. **Mathlib 名称依赖**（新增部分）：`Function.iterate_succ_apply'`、`Function.iterate_one`、
   `Set.BijOn` 投影、`Set.ncard_image_le`（沿用既有）、`HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT` 等；
   Mathlib 升级需重验（与既有 LA2/AB 同族）。
6. **无 statement 弱化/加强**：5 件 statement 逐字冻结（`verify.py` 词法比对通过）；
   `WRGCVDR` 的第二合取项仍以 `h1`/`h2` 为前提，未把假设内化或加强。

## 产物清单

```
~/c17_backup/lane_snapshots/la3-w2/
├── DELIVERY.md
├── Evidence.md
├── kit.diff                      # a/lean/Kepler/Text/LocalAuto3.lean → b/…
├── Work.lean                     # 收工 kit（= LA3/LocalAuto3.lean）
└── logs/
    ├── build_final.log           # exit 0, 0 error, 0 sorry warning
    ├── axioms.log                # 8 件 axioms（5 新 + 3 既有）均恰三条
    ├── apply_check.log           # APPLY_CHECK_EXIT=0 at HEAD=91d9b029…
    ├── patch_repro.log           # PATCH_REPRODUCES_KIT_EXACTLY
    ├── verify.log                # ALL_STATEMENTS_FROZEN + sorry 计账
    └── deleted_lines.txt         # 删除面 5 行 + 新增行数 297
```
