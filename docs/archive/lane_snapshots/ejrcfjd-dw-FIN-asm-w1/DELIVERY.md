# DELIVERY — lane `ejrcfjd-dw-FIN-asm-w1`（EJRCFJD 深水·收官装配）

日期：2026-10-28 排程 / 2026-11-01 交付。基底 = 合并基底 **M2**（全部 20 车道 kit，
`/tmp/la35split/LA35Sfx31u.M2.lean`，14,315 行）。交付 = **纯文末追加 222 行**
（至 14,537 行），主件 `EJRCFJD_p35_CLOSED_p35` 以 `EJRCFJD_W4_ASSEMBLY_NOWRAP_p35`
填根，**EJRCFJD 在栈上闭合**。

## 1. 终件标准（四项全过）

| 项 | 结果 |
| --- | --- |
| 纯追加 cmp | `head -14315 …final.lean \| cmp - LA35Sfx31u.M2.lean` ✓（APPEND_IDENTICAL） |
| 终态探针 | `lean -M 14000`（单进程串行、nice -n 19、pty 日志）**EXIT=0 / 0 error** ✓ |
| axioms | `#print axioms Kepler.Text.EJRCFJD_p35_CLOSED_p35` = **`[propext, choice, Quot.sound]`**（无 sorryAx）✓ |
| 禁词 | 追加块内 `sorry`/`admit`/`native_decide`/`open Classical`/`maxHeartbeats` 零出现 ✓ |

主仓 tracked 文件零改动（本车道只写 `/tmp/la35split/lane_FIN/` 与本快照区）；
未运行任何 `lake` 子命令。

## 2. 与仓根目标的对形

仓根 `lean/Kepler/Text/LocalAuto35.lean:9899` 的 `EJRCFJD_p35`（根五 + `hEE2`
EV28 新签名/结论）与 `EJRCFJD_p35_CLOSED_p35` **token 级逐字同形**
（仅定理名与 `(v w : V3)` 换行位不同；diff 报 STMT_TOKEN_IDENTICAL）。**无形差。**

## 3. 装配树（槽 ← 件 ← 前提）

| 装配槽 | 供件（车道） | 前提 |
| --- | --- | --- |
| `HS/hHS` | `HS_EXISTS3_p35`（A-hs3） | 根五 + `hEE2` |
| `hdiag` | `diagNotEdge_p35`（R-e，private 同文件） | 根五 |
| `hfanAug` | `crFanAug_p35`（CR-cres） | 根五 + `hEE2` |
| `hdV/hdW` | `crDartV_p35` / `crDartW_p35`（CR） | `hfan` + `hEE2` + `hv/hw` |
| `hstepU/hstepW` | `hstepSlotOfPred_p35`（B-orbit B6） | `hgraph := hfanAug.2.1`；`hdEE`（B DELIVERY §2 配方，见 §4-1）；`hfin`（`eeFiniteOfAugFan_p35` B8）；`h2`（见 §4-2）；`hpred`（见 §4-3） |
| `hvisitU/hvisitW` | `hvisitSlotOfParam_p35`（B-orbit B7）× `F_PRIME_ABSTRACT_p35`（F2-face 主件） | F2 的 ∃（`k k' r vv` + 六束）；W 面为 `v:=w`/`w:=v` 换序实例（`hsubW/hdiagW/hHSw/hfanAugW/hdWw`，全经 `hAugW : E ∪ {{w,v}} = E ∪ {{v,w}}` 桥） |
| `hparamU/hparamW` | `FACE_CYCLE_PARAM_p35`（W4splice） | `hgraph + HS + hHS + hdV/hdWw + hstep + hvisit` |
| `hdUU/hdWU/hdUW/hdWW` | `w4SlotUU_p35` / `w4SlotWU_p35` / `w4SlotUW_p35` / `w4SlotWW_p35`（W2-slice） | 根五 + `hEE2` + `hnc` + `NU/NW` + `hcoreU/hcoreW`（WU/WW 加 `hnotcirc`） |
| `hnwUU/hnwWU/hnwUW/hnwWW` | `w2NwUU_p35` / `w2NwWU_p35` / `w2NwUW_p35` / `w2NwWW_p35`（W2-slice 次交付） | 同上 + `hnotcirc` |
| `hnc` | `hk3SliceNoncollinear_p35`（HK3 终件） | 根五 + `hEE2` |
| `hnotcirc` | `ncNotCircular_p35`（NC2-circ 主件） | 根五 + `hEE2` |
| `hcoreU/hcoreW` | `w2CoreOfF2_p35`（W2 桥）∘ `f2FaceCore_p35`（F2 核） | `hfan.1`（LocalFan）+ `hEE2` + 根五 + `hdiag` + `HS + hHS/hHSw` |
| `hsplitU/hsplitW` | `W4_SPLIT_RED_p35`（F）∘ `frSplitResidueU_p35` / `frSplitResidueW_p35`（FR-residue） | `HS + hHS + hd + hparam + hvisit + hres(=frSplitResidue*, 实例 dU:=(v,ρv)/dW:=(w,v)/dU':=(w,ρw)/dW':=(v,w))` |

根填：`exact EJRCFJD_W4_ASSEMBLY_NOWRAP_p35 V E FF v w hfan hv hw hwv hsub HS hHS
hfanAug hdV hdW hstepU hvisitU hstepW hvisitW (dU := (v, ρv)) (dW := (w, v))
(dU' := (w, ρw)) (dW' := (v, w)) hdUU hdWU hdUW hdWW hnwUU hnwWU hnwUW hnwWW
hsplitU hsplitW`（四 dart 隐参显式钉死，文档建议的防合成失败措施）。

## 4. 装配中实测的签名形差与桥（对任务书供给图的勘误）

1. **hdEE（B DELIVERY §2 配方落地）**：`rcases hdV with hord | hself` 后
   selfpair 支给出 `hp12 : (v,ρv).1 = (v,ρv).2` 与 `hpEE : EE_p3 (v,ρv).1 E′ = ∅`
   （注意是 **p.1** 而非 p.2——`selfPairs_p3` 的第三分量）；经 defeq 类型诗化
   `have hpEE' : EE_p3 v E′ = ∅ := hpEE` 后用对角边 `w ∈ EE_p3 v E′` 杀灭；
   ordpair 支 `show ({ρv, v}) ∈ E′` + `pairSwap_p35` rw 直得 `v ∈ EE_p3 ρv E′`。
2. **h2 对角端点支（B DELIVERY §3「角点支」的反例风险正式注销）**：hEE2 下
   每顶点 `(EE_p3 u E).ncard = 2 > 0` 强制 `u ∈ ⋃₀ E`，故 `⋃₀ E′` 上 h2 全由
   `EE_p3 u E` 内两相异邻居供给（一般形 helper `htwo : 2 ≤ S.ncard → ∃ a b ∈ S,
   a ≠ b` 一次写出，两载体复用）；B 车道预的 `ρv = w ∧ v ∉ ⋃₀ E` 角点支在
   hEE2 前提下不可能发生——**B DELIVERY §3 的「hstep 槽形需加防御前提」警告
   对本装配不适用**。
3. **`eeFiniteOfAugFan_p35`**：`(hVE) (hVf) (u : V3)` 三显参（u 是最后一个），
   不吃 `u ∈ ⋃₀ E′` 成员证明——`fun u _ => …`。
4. **`Set.ncard_empty`** 在本 Mathlib 下 `exact` 不能从期望类型补出 `α`
   （类型 `∀ α, ∅.ncard = 0`）；须走 `rw [hem, Set.ncard_empty]` 形（M2 既有
   用法同）。
5. **hnwUW 槽勘误（对 M2 NOWRAP 签名注释的读法）**：NOWRAP 的 `hnwUW` 槽体
   在 `E ∪ {{w, v}}`（与 `hnwWW` 同），`w2NwUW_p35` 输出**逐字直配，无需换序桥**
   （终探针第一轮曾按 `{{v, w}}` 误读架桥被 elaborator 打回，即为铁证）。
6. **W4_SPLIT_RED_p35 的 W 面实例**：其隐参 `v w` 只在 `hres` 前提中出现，
   结论不钉——W 面须 `(v := w) (w := v)` 显式钉死以对齐 `frSplitResidueW_p35`
   的 `{w, v}` 形。
7. **F_PRIME_ABSTRACT_p35**：`(V E FF v w)` 全显（无类型诗化），W 面换序实例
   传 `hfan hw hv (Ne.symm hwv) hsubW hdiagW HS hHSw hfanAugW hdWw hEE2`。

## 5. 文件清单（本快照区）

- `LA35Sfx31u.final.lean` — 终件（14,537 行 = M2 14,315 + 追加 222）。
- `kit-dw-FIN.diff` — 对 M2 的 patch；**正向 apply 后 cmp IDENTICAL、
  反向（-R）apply 后 cmp IDENTICAL** 双验证通过。
- `probe.log` — 终态编译探针（EXIT=0，0 error；仅 M2 既存 linter warnings）。
- `probe_axioms.log` — `#print axioms` 日志：`[propext, choice, Quot.sound]`。

## 6. 根闭合宣言

**EJRCFJD 已在栈上闭合。** 主件
`Kepler.Text.EJRCFJD_p35_CLOSED_p35`（`LA35Sfx31u.final.lean:14345` 起）
与仓根 `lean/Kepler/Text/LocalAuto35.lean:9899` 的 `EJRCFJD_p35` 目标
token 级同形，证据行：

```
$ tail -n … probe.log   →  EXIT=0（lean -M 14000，0 error）
$ tail -n … probe_axioms.log
'Kepler.Text.EJRCFJD_p35_CLOSED_p35' depends on axioms: [propext, choice, Quot.sound]
```

20 车道 kit（A/B/B2/B3/B6/B7/CR/F2/FR/F/W2/HK3/NC2/R-e/…）在合并基底 M2 上
经本收官装配一次填根贯通；HOL `PROVE_THE_SLICING_INTO_2_LEMMA` /
`PROVE_THE_SLICE_ASSUMPTION` 波（local_lemmas1.hl:5967 桥浪）在 LA35 面的移植
随之闭合。仓库主件替换：以 `EJRCFJD_p35_CLOSED_p35` 逐字替换
`LocalAuto35.lean:9899` 的 `sorry` 体即可（签名逐字同形）。
