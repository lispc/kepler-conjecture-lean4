# DELIVERY — 车道 `ejrcfjd-w2-w3` — EJRCFJD 链 W2（HS 装配 + 轨道 kit）

- 日期：2026-10-29　|　基线：`/tmp/LA35_stack19.lean`（8,978 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack20.lean`（9,266 行 / 5 sorry 位不变）+ `kit-w2-ejrcfjd.diff`
- 自报预算：**工具调用 ≈120/120（触顶）；墙钟 ≈2h/2h（触顶）**——按任务书指令到顶即交付现状。
- 纪律：主仓 tracked 零改动；工作树唯一 untracked = `lean/Kepler/A2QITNPEAGlue.lean`；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行；零 `open Classical` 新增；零 native_decide；零 sorry/admit 新增（新增件全部零 sorry，且本轮 **landing 的是已验证零 sorry 的子集**）。

## 1. landed 内容（`kit-w2-ejrcfjd.diff`，对 stack19 apply-check PASS + roundtrip cmp IDENTICAL + 全文件直译 EXIT=0 零 error）

插入位置：stack19:5350 之后（W1 块末、EJRCFJD docstring 前）。288 行，**9 件**：

| 件 | 类型 | 内容 |
|---|---|---|
| `Fan.hypermapOfFan_darts_p35` | private | `hypermapOfFan` 的 dart 集 coe = `dart1OfFan V E`（AzimBridge `dartsLA1` 技术复刻；AzimBridge 不在 LA35 import 面） |
| `hypermapOfFan_edge/node/face_apply_p35` ×3 | private | 三映射在 dart 上的受限形式（if-form，AzimBridge 同款 `unfold hypermapOfFan extendPerm` 技术；**须 @-显式 `instDecidableEqProd` 实例**——LA3 的 `dartDecEq3` 会抢占综合，见 PLAN 踩坑 1） |
| `exists_other_p35` | private | `Set.ncard = 2` 的二元素 Exhaustion（`hfin : S.Finite` 前提） |
| `sigmaFan_two_p35` | private | 二邻点顶点上 `sigmaFan` 互换二邻点（epsFixed 模式） |
| `eeFiniteOfSubVDart_p35` | private | `⋃₀ E ⊆ V ∧ V.Finite → (EE_p3 v E).Finite` |
| `permOfBijOn_p35` + `_apply_mem/_notmem` + `permOfBijOn_permutesOn_p35` | def+private+public | **scout W2 item 1**：S 上双射延拓恒等 Perm（`Equiv.ofBijective`），含 `PermutesOn` 面 |
| `dartsOfHyp_finite_p35` | public | **scout W2 item 2 前半**：`⋃₀ E ⊆ V ∧ V.Finite → (dartsOfHyp_p3 E V).Finite`（⊆ V×ˢV 路线） |

axioms 实测（`probes/p_w2_final_out.txt`，`#print axioms` 全标准三期望，全文件直译 EXIT=0 零 error 零 sorryAx）。

## 2. 轨道 kit 本体（`lfUniqueFirst_p35`/`lfVertKit_p35`/consumers/`WEDGE_IN_FAN_LOFA_DETER2_p35`）——⛔ 未落地，残留

**数学已闭合，工程未落地**：完整的证明设计（在 `PLAN.md` §路线 已详述）在 20 轮探针迭代中把每一步都跑到了确切的 Lean 机制层面，最终剩 2 处机械卡点：

1. **`hdisj` 的 `Set.Finite.image` f-隐式无法钉死**：`(H.nodeMap '' FF).Finite` 的推导中 `Set.Finite.image` 的 `f` 隐参在 dot-form/⦃⦄-fun/`injOn`/named-arg 四种形态下均保持 metavariable（`Finite.image ?m hfinFF`）——Mathlib 该版本签名含 autoParam 化的 `hs` 参数，与显式 inj 参数的组合无法从调用面定型。**解法已定**：改走 `hfinD1.subset`（`H.nodeMap '' FF ⊆ ↑H.darts` 逐点 `PermutesOn.apply_mem`，witness `⟨z, hz, rfl⟩` 形态已验证走通到 `Finset.mem_coe.mpr`）+ `Set.ncard_image_le` 双向 le_antisymm 出 ncard 等式（`himg : FF = H.nodeMap.symm '' (H.nodeMap '' FF)` 的 ext 证明文本已备）。即：**删掉 `hfinI` 的 image 调用，换成 subset+image_le 组合**——下一车道 ~15 分钟机械活。
2. **`rfl`-rcases 的变量消除方向**：`rcases hz with rfl | rfl`（hz : z = b ∨ z = c）在本环境消去的是 `b`/`c`（非 `z`），导致后续 witness 文本中的 b/c 失效——已验证修法：witness 文本统一改用消去后存留的名字（`z`），或改 `rcases hz with h | h <;> subst h`。

轨道 kit 的六个关键机制（均已在本轮探针中逐一验证可用）：
- `letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b`——**必须**：LA3 的 `dartDecEq3` 实例会抢占 `DecidableEq (V3×V3)` 综合，与 `hypermapOfFan` 烘焙实例冲突（"synthesized not definitionally equal to inferred"）；且必须 `letI`（`haveI` 不透明，defeq 检查不过）。
- `@Hypermap.darts/edgeMap/nodeMap/faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)` @-显式投影（AzimBridge 同款）。
- Perm 恒等式从 `comp_eq_one` 场字段 + `Hypermap.edgeMap_mul_nodeMap` 派生：`e∘n = f.symm`（functional）、`e² = n² = 1`（HasOrders 2）。
- 计数闭式：`Set.ncard_union_lt hfinFF hfinI hne`（两参 Finite + ∩≠∅；ConformingAuto15:342 同款）+ `rw [two_mul] at hlt; exact lt_irrefl _ hlt`——无 Disjoint-API 依赖（该 Mathlib 的 `Set.disjoint_iff.mp` 产 **⊆ ∅ 形态**，`Set.mem_inter_iff` 不存在，用 `Set.disjoint_left.mp hdisj hXFF hmem2` 直用）。
- 逐点机：`hXuniq`（首坐标唯一）+ `hnf`（n∘f=e）+ `hen`（e∘n=f.symm）+ orbit-symm（`PermutesOn.exists_pow_apply_eq`）——`lfVertKit_p35` 六输出的完整 tactic 文本已在本轮探针迭代中收敛到只剩上述 2 个机械点（本轮 8-错误 → 2-错误的最后两轮 diff 可在 `/tmp/e2w3/kit_block.lean`（全量含轨道 kit 的迭代版）对照复核）。

## 3. 残留件状态表

| 件 | 状态 | 卡点/交接 |
|---|---|---|
| `lfUniqueFirst_p35`（轨道 kit 核心） | ⛔ 数学闭合、工程差 2 点 | §2 的 1+2；下一车道预计 ~50 行内收口 |
| `lfVertKit_p35` + 三 consumer + `WEDGE_IN_FAN_LOFA_DETER2_p35` | ⛔ 随上 | `lfUniqueFirst` 落地后即闭合（DETER2 = `wedgeInFanGt_two_p35 hP5 hP6 rfl` 一行装配，已定型） |
| `HS_EXISTS_p35` / nn/ff Perm + hypermap_lemma | ⛔ W3a | 卡点不变（azimCycle 可逆性几何件不在面内）；本轮新增的 `permOfBijOn_p35`/`dartsOfHyp_finite_p35`/`eePermOfHyp_p35` 三砖已就位 |
| `WEDGE_IN_FAN_LOFA_DETER2_p35` 的 HOL 保真前提 | ⚠ 注记 | Lean 面 `LocalFan`（hypermapOfFan 载体）不强制 2-正则（孤立点对 dart1OfFan 不可见），kit 各件显式携带 `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`；把它折进 `LocalFan` 需移植 HOL HYP 层 node-双射（`BIJ_BETWEEN_FF_AND_V`），单独立波 |

## 4. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean permOfBijOn_permutesOn_p35
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean dartsOfHyp_finite_p35
```
（private 件以这两个公开件闸验；本轮无其他公开新件。）

## 5. 纪律自报

- 工具调用 ≈120/120（触顶）；墙钟 ≈2h/2h（触顶）。探针 20 轮全文件直译（每次 8.9k–9.3k 行 + Mathlib import），单进程 nice -n 19 串行。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）。
- 新增零 sorry；landed 9 件全部零 sorry 零 admit；**未落地的轨道 kit 迭代版（`/tmp/e2w3/kit_block.lean`）含 2 处已知机械错误，未混入 stack20/diff**。
- 沙箱 `/tmp/e2w3/`（探针 20 轮 + rt/rt2/rt3 apply-check 沙盒）留存备查。
