# DELIVERY — 车道 `ejrcfjd-w2c-w3` — EJRCFJD 链 W2c（nn/ff Perm + hypermap coherence + HS_EXISTS）

- 日期：2026-10-30　|　基线：`/tmp/LA35_stack21.lean`（9,615 行 / 5 sorry 位）
- 产出：`/tmp/LA35_stack22.lean`（9,879 行 / 5 sorry 位不变）+ `kit-w2c-ejrcfjd.diff`（272 行，13 件，stack21 末尾追加 264 行）
- 自报预算：**工具调用 ≈50/110（未触顶）；墙钟 ≈1.1h/2h（未触顶）**
- 纪律：主仓 tracked 零改动；收工 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行；零 lake 子命令；未触 `lean/.lake/`；未触构建锁 `/tmp/kepler_build_lock.dir`；未跑闸；探针全部 `cd /tmp && LEAN_PATH=$(cat /tmp/leanpath.txt) nice -n 19` 单进程串行（6 轮全文件直译 + 1 轮 API 探针）；零 `open Classical` 新增（epsilon 走 `epsFixed_p35` 既有模式）；零 native_decide；零 sorry/admit 新增（13 件全部零 sorry，axioms 实测背书）。

## 1. landed 内容（`kit-w2c-ejrcfjd.diff`，插入 stack21 文件末尾）

| 件 | 类型 | 内容 |
|---|---|---|
| `finDartsMem_p35` | private | `(dartsOfHyp E V).Finite` 的 toFinset ↔ Set 双向成员桥（本版 Mathlib 的 `Finite.mem_toFinset` 是 **finset ↔ set 方向**，直用原文免 symm；`Finite.coe_toFinset` 非 rfl——probe1 踩坑） |
| `dartOther_p35` | private | **本波核心件**：`hEE2` 二正则下 dart `(v,w)` 的邻点伙伴 `(EE v E) = {w, c} ∧ c ≠ w ∧ (v,c) ∈ darts ∧ c 唯一`。孤立点 self-pair 支对 `hEE2` 自爆；有限性由 `Set.ncard_eq_two`（API 已探针确认）+ `exists_other_p35` 供给——**无需 V.Finite，也不需 hfin**（异类 `⊆` 被本版 Mathlib 的 SubsetElabAux 拒收，probe3 踩坑后改道） |
| `azimCycleDart_p35` / `ivsAzimDart_p35` | private | 二元邻点集上 `azim_cycle`/`ivs_azim_cycle` 坍缩为对换（`azimCycle2_p35` + `epsFixed_p35`；`azimCycle2_p35 (a := X) (p := Y)` 的 hap 需 **X ≠ Y 正向**，Ne.symm 方向错两轮） |
| `nnDart_p35` / `nnMaps_p35` / `nnInvol_p35` / `nnInjOn_p35` | private | node 映射 dart 级刻画：`(v,w) ↦ (v,c)`、闭于 darts、**dart 集上对合**（伙伴唯一性回卷）、对合 ⇒ InjOn（eePermOfHyp_p35 模式） |
| `ffDart_p35` / `ffMaps_p35` / `ffInjOn_p35` / `ffSurjOn_p35` | private | face 映射 dart 级刻画：`(v,w) ↦ (w,pred_w(v))`、闭于 darts、InjOn（首坐标钉头、伙伴唯一钉尾；**ff 不是对合**——面循环，SurjOn 走显式原像 `(c, v)`，c = w 在 v 处伙伴）；`ffDart` 调 `ivsAzimDart` 传**原 dart** 非 swapped（probe1 踩坑） |
| `HS_EXISTS_p35` | **public** | **scout §4 W2 item 3/4 合装**：`hfin + hVE + hEE2 → ∃ HS : Hypermap (V3×V3), IsHypE_p35 V E HS`。自建 witness（`hypermapOfFan` 路线弃用——载体是 dartsOfHyp 非 dart1OfFan）：`darts := hfin.toFinset`、edgeMap := `eePermOfHyp_p35 0 V E`、node/faceMap := `permOfBijOn_p35`（BijOn 由 nn 对合 / ff 显式原像装配）。**Hypermap 四证明字段全显式付账**：三个 `PermutesOn` = `*_of_hyp_p3` 的 off-dart 恒等支（零几何内容），`comp_eq_one` = 逐 dart 三步 `e∘n∘f = id`（f: (v,w)↦(w,c)，n: (w,c)↦(w,v)，e: ↦(v,w)；off-dart 三恒等）——即 HOL `hypermap_lemma` 全部四个合取项。IsHypE 四分量：darts coe（`coe_toFinset`）、edge（rfl）、node/face（funext + if 分支） |

## 2. axioms 实测（probes/p6_out.txt，全文件直译 + 15 条 `#print axioms`）

`HS_EXISTS_p35` 及全部 12 个 private 件 = **[propext, choice, Quot.sound]**（标准三期望，零 sorryAx）；同时复验 landed 面 `permOfBijOn_permutesOn_p35`、`dartsOfHyp_finite_p35` 仍为标准三。终态 `/tmp/LA35_stack22.lean` 无 #print，全文件直译 **EXIT=0 零 error**（probes/final_out.txt），5 个 sorry 警告位置与基线逐行一致（3092/6014/7871/7886/7900）。

## 3. diff 校验（全 PASS）

```
APPLY-CHECK=PASS（git apply --check 对 stack21 副本）
APPLY=OK + ROUNDTRIP-CMP=IDENTICAL（实际 apply 后 cmp stack22 逐字节）
REVERSE-CHECK=PASS + REVERSE-ROUNDTRIP=IDENTICAL（stack22 副本反 apply 后 cmp stack21）
```
格式：`--- a/lean/Kepler/Text/LocalAuto35.lean` / `+++ b/lean/Kepler/Text/LocalAuto35.lean` 双前缀，单 hunk `@@ -9613,3 +9613,267 @@`（文件末尾追加）。

## 4. W3a/W4 接口交接注记

1. **HS_EXISTS_p35 形态**（供 W4 装配 `EJRCFJD_p35` 的 `HS := ⟨…⟩` 分支）：前提 `(hfin : (dartsOfHyp_p3 E V).Finite) (hVE : ⋃₀ E ⊆ V) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)`。`hfin` 由 `dartsOfHyp_finite_p35`（V.Finite + hVE）供给；`hVE`/`hEE2` 是轨道 kit 同款前提（vv-周期链可 discharge：`EE (vv i) = {vv (i+k-1), vv (i+1)}`）。
2. **HOL 保真残差（重要）**：EJRCFJD 调用点的 `E' = E ∪ {{v, w}}` 在对角两端点有 **3 个邻点**，`hEE2` 对 E' 在这两点不成立——本波的二元坍缩（`azimCycle2_p35`）只覆盖 2 邻点节点。忠实 EJRCFJD 需要 3 元 `azim_cycle` 循环置换件（w2-w3 DELIVERY §3 早已登记的 "azimCycle 可逆性几何件不在面内"），属 W3a/b 切片波几何前置。两条可行路线：(a) 移植 azim 严格循环序 + argmax 可逆（LA1 azim 章）；(b) 对两个半扇分别应用 2-正则 HS_EXISTS 再拼装（W3a 的半扇本身就是 2-正则）。**本波交付使 2-正则世界（含半扇）的 HS 装配零残差**。
3. `comp_eq_one` 可用形：不用单独取用——`obtain ⟨HS, hHS⟩ := HS_EXISTS_p35 …` 后 `hHS.1` 给 darts coe、`HS.comp_eq_one` 给 Perm 级 `e∘n∘f = 1`、`HS.edgeMap/nodeMap/faceMap` 逐点即 `ee/nn/ffOfHyp_p3 0 V E`（IsHypE 后三分量）。`nnInvol_p35`（node 对合）与 `ffSurjOn_p35`（face 显式原像）亦可独立取用。
4. 本版 Mathlib API 形态备忘（新增实测）：`Set.ncard_eq_two : s.ncard = 2 ↔ ∃ x y, x ≠ y ∧ s = {x, y}` ✓ 在链；`Set.Finite.mem_toFinset : a ∈ hs.toFinset ↔ a ∈ s`（**finset↔set 方向**，与常见记忆相反）；`Set.Finite.coe_toFinset` 存在但**非 rfl**（`show ↑hs.toFinset = s` 换向失败）；异类集合 `⊆`（元素型不同）被 `⊆` 记法 elaborate 拒收——跨型包含一律写 ∀-lambda 或 `Set.mem_union_left` 全参形；括号内 `by` 块**必须单行**（多行 parse 静默吞 tactic，probe1/2 踩坑）；三元 ∧ 链分量是 `.1 / .2.1 / .2.2`。

## 5. 闸命令草案（未跑）

```
cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto35.lean HS_EXISTS_p35
```
（唯一公开新件；private 件由其 axioms 传递闸验。）

## 6. 纪律自报

- 工具调用 ≈50/110；墙钟 ≈1.1h/2h。探针 6 轮全文件直译（9.6k–9.9k 行 + Mathlib import，单轮 1.5–2 分钟）+ 1 轮轻量 API 探针（仅 import，probe 定型 `Set.ncard_eq_two` 等 8 个 API 形态）。
- 主仓 `git status --porcelain` = `?? lean/Kepler/A2QITNPEAGlue.lean` 唯一行（收工复验通过）；未触 `lean/.lake/`、构建锁；未跑闸。
- 新增 13 件全部零 sorry 零 admit；stack22 sorry 位 5 与基线逐行一致；沙箱 `/tmp/e2cw3/`（probe1–6、api_probe、rt/rt2 apply-check 沙盒）留存备查。
- 迭代账：probe1（20 err：括号内多行 by 块 parse、azimCycle2 hap 方向、∧ 分量索引、ffDart 传错 dart）→ probe2（5 err）→ probe3（3 err）→ probe4（hfin 参数剥离误伤 HS_EXISTS 签名）→ **probe5 EXIT=0** → probe6（全件 axioms）+ 终态直译 EXIT=0。
