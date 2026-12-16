# DELIVERY — ejrcfjd-w4root-w1（EJRCFJD 根体替换骨架，w4prep 替换点 (4)）

日期：2026-10-28。基座 `/tmp/LA35_stack31p.lean`（14,295 行 / 5 根 sorry，
w4prep 终态，与快照区副本 cmp 一致）。

## 1. 终态与 kit

- 终态 `/tmp/LA35_stack31q.lean`：**14,535 行 / 5 根 sorry**（:3092、:6014
  根 EJRCFJD、:7871、:7886、:7900 —— 原位零新增；`^\s*sorry\s*$` 口径）。
- 本波块 = **纯追加 240 行**（:14296–14535，EOF 在 `namespace Kepler.Text`
  内，栈文件本就无 `end` 收尾）。
- kit：`$S/kit-stack31p-w4root.diff`（246 行；双前缀
  `--- a/LA35_stack31p.lean` / `+++ b/LA35_stack31q.lean`；单 hunk
  `@@ -14293,3 +14293,243 @@` 纯追加）。
- **四连自验全过**（新目录 `/tmp/w4root_verify`，`/usr/bin/patch`——
  gpatch 不可用，纯追加 hunk 两实现行为一致）：
  1. cp 基座 + `patch -p1` 应用 → 无 .orig/.rej；
  2. `cmp` 被修补文件对终态 **IDENTICAL**；
  3. reverse（`patch -p1 -R`）+ reverse-`cmp` 对基座 **IDENTICAL**；
  4. census：14,535 行 / 5 处根 sorry ✓。

## 2. 件清单（7 件全 private；行号 = 终态行号）

| 件 | 行 | 形态 |
|---|---|---|
| `w4rAugPairComm_p35` | :14342 | 定理。对角增广边集两 dart 序一致 `(E ∪ {{w,v}}) = (E ∪ {{v,w}})`（`Set.pair_comm`）——根结论两支的换序桥（EE 一致性面的载体级形态）。 |
| `W4RootKchSlot_p35` | :14348 | private def。**hkch 槽形**（kchmam6 消费面）：`EJRCFJD_W4_SKELETON_p35` 的 `hkch` 合取体逐字，参数 `(V)(E')(fv)`。 |
| `W4RootSplitSlot_p35` | :14368 | private def。**切片供给槽形**：`hsplit` 槽逐字，参数 `(V)(E)(E')(FF)(fv)(dU)(dW)`。 |
| `w4rSliceHypermap_p35` | :14381 | 定理。**HS/HS′ 桥·构造半**：`IsHypE_p35 V E' HS` + 基 dart `hd` + `hVE : ⋃₀ E' ⊆ V` + `hparam : faceCycleParam_p35 V E' (HS.face d)` + `hfinG : (dartsOfHyp_p3 E' V).Finite` ⟹ `∃ HS', IsHypE_p35 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) HS'`。即 `HAFL_HALF_CIRCLE_SLICED_p35`/`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` 接口里悬置的 `HS'`/`hHS'` 输入的构造（HAFL 块头注记名「bridge wave, EJRCFJD_p35 scope」残差闭合）。三输入：局部 dart 有限性（局部载体 ⊆ 全局 dart；self_pairs 支被 `w4pEE2OfSlice_p35` 两元计数杀灭）、`⋃₀ (ePrime E' fv) ⊆ vPrime V fv`（边两端都是面端点；远端顶点由 `faceCycleParam` 的 ff-步供出）、逐点两元。 |
| `w4rSliceDartMem_p35` | :14433 | 定理。**HS/HS′ 桥·dart 半**：`hparam ⟹ ∀ p ∈ fv, p ∈ dartsOfHyp_p3 (ePrime_p3 E' fv) (vPrime_p3 V fv)`（基 dart 与任意面 dart 统一消费形）。 |
| `w4rFaceRoundTrip_p35` | :14440 | 定理。**HS/HS′ 桥·face 半**：`HS.face d = HS'.face d`（`LOCALIZE_PRESERVE_FACE_p35` + 基 dart 桥 `⟨0, rfl⟩`）。 |
| `EJRCFJD_W4_ROOT_p35` | :14457 | **主件：根体替换骨架（双例化 + 拼合）**。 |

主件假设槽位形态（逐条）：

- 根签名逐字 9 参：`V E FF v w (hfan : ConvexLocalFan V E FF) hv hw hwv hsub`。
- HS 见证（显式假设，忠实全扇超图，终装波供给）：`HS : Hypermap (V3 × V3)`、
  `hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS`。
- 机械供给：`hfinG : (dartsOfHyp_p3 (E ∪ {{v, w}}) V).Finite`；
  `hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}})`；
  `hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}})`（`hVE` 内部由
  `hfanAug.1` 供出，不占槽）。
- 基 dart（canonical 序，w 形由换序桥内部导出）：
  `hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V`、
  `hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V`。
- HAFL 链接口（W4a/W4b 波产出形态逐字）：
  `hstepU : ∀ p ∈ HS.face (v, ρv), ∃ c, ffOfHyp_p3 0 V (E∪{{v,w}}) p = (p.2, c) ∧ c ≠ p.1`、
  `hvisitU : Set.InjOn Prod.fst (HS.face (v, ρv))`（E∪{{v,w}} 形）；
  `hstepW`/`hvisitW` 同形于 w 面与 `E ∪ {{w, v}}` 序。
- **两槽显式假设化 × 双面（不碰）**：
  - kchmam6：`hkchU/hkchW : W4RootKchSlot_p35 V (E∪{{v,w}} 或 {{w,v}}) (该面)`；
  - monotrig2：`hdUU/hdWU/hdUW/hdWW : d* ∈ 面 ∧ w4pWindowData_p35 V E' 面 d*`
    （`hnowrap` = 窗口束末合取支，经 `w4pSandwichDiag_p35` 在骨架内真实消费）；
  - 切片供给：`hsplitU/hsplitW : W4RootSplitSlot_p35 …`。
- 结论 = **根结论逐字**：`∃ HSx, IsHypE_p35 V (E∪{{v,w}}) HSx ∧
  ConvexLocalFan (vPrime V (HSx.face (v, ρv))) (ePrime (E∪{{v,w}}) …) … ∧
  ConvexLocalFan (vPrime V (HSx.face (w, ρw))) (ePrime (E∪{{w,v}}) …) …`。

证明体（零 sorry）：`hfanAug.1` 供 hVE → `Set.pair_comm` 换序桥 7 件 w 形
hyp → 双面 `FACE_CYCLE_PARAM_p35`（hstep/hvisit ⟹ param）→ 双面
`w4rSliceHypermap_p35` 构造 HS′ → 双面 `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35`
产 `localFan_p3`（= 替换点 (3) 的 HAFL 链输出形态对齐）→
`refine ⟨HS, hHS, ?_, ?_⟩` + `EJRCFJD_W4_SKELETON_p35` 双例化拼合。

## 3. 根体 splice 分步说明（终装波执行；本体本波不做）

等 kchmam6 的 `KCHMAMG_thm_p35` 与 monotrig2 的 `hnowrap` 真输入到位后：

- **Step 0 前提备齐**（scs 世界 = `QKNVMLB1_LE4F_p35` 调用点，:6071 区）：
  1. `HS/hHS`：忠实全扇增广超图见证（`HS_EXISTS_p35` 路线经 3 元
     azim_cycle kit；或 F_PRIME 窗口世界直接构造）——唯一新增几何缺口；
  2. `hfinG`：`V = range vv` 周期有限 + `dartsOfHyp_finite_p35`；
  3. `hgraph`：`slicingGraph_p35 hk3c hper hinj hE hUW`
     （`HAFL_HALF_CIRCLE_SLICED_p35` 体内 :12899 同款四参）；
  4. `hfanAug`：`PROVE_SLICING_FAN_p35 hFAN hv hw hwv hcol hfan7new`
     （`hFAN` 由根 `hfan : ConvexLocalFan` 的 LocalFan 第一分量供出；
     `hcol`/`hfan7new` = 根 `hsub` 的 wedge 几何内容 = 半圆几何波份额）；
  5. `hdV/hdW`：`{v, ρv} ∈ E`（fan 边）落 ord_pairs 支、对角 dart
     `{v,w} ∈ E∪{{v,w}}` 直接；
  6. `hstepU/hvisitU`：`HALF_CIRCLE_STEP_p35` + `HVISIT_HALF_CIRCLE_p35`
     （u 面已在栈）；`hstepW/hvisitW`：w 面对称件（若缺 = 对称化小波）；
  7. `hdUU…hdWW`：对角 dart `dU/dW` ∈ 面 + `w4pWindowData_p35` 束
     （窗口轨道构造输出；末合取支 = monotrig2 `hnowrap`）；
  8. `hsplitU/hsplitW`：对角 dart 直取左两支；非对角 dart 走右支
     （`p ∈ FF` + 双两元 EE 面，w3b2 `SLICE_DARTS_*` 链 +
     `sliceEE_char_p35`）；
  9. `hkchU/hkchW`：w4prep 槽注记装配式——
     `KCHMAMG_thm_p35 (localFanLA1ofP3Slice_p35 hlf hparam.1)
     (w4pEE2OfSlice_p35 hsub hparam hfin) hplane hint`，
     `hplane`/`hint` 由 `w4pHintOfOZSlice_p35` 链（OZQVSFF 消费接线）供出。
- **Step 1 换体**：:6014 `sorry` 处写
  `exact EJRCFJD_W4_ROOT_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfinG
  hgraph hfanAug hdV hdW hstepU hvisitU hstepW hvisitW hkchU hkchW hdUU
  hdWU hdUW hdWW hsplitU hsplitW`（`dU dW dU' dW'` 隐参由窗口束首合成；
  若合成失败显式 `(dU := …)` 钉死）。
- **Step 2 验证**：全文件编译 → :6014 sorry 退场，LA35 根 sorry **5→4**
  （M0 −1，第三根退场）；axioms 复跑 `EJRCFJD_p35`（标准三）。

## 4. axioms 探针（round 2，抛弃副本 `/tmp/LA35_stack31q_ax.lean`，exit 0）

```
'_private.LA35_stack31q_ax.0.Kepler.Text.EJRCFJD_W4_ROOT_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31q_ax.0.Kepler.Text.w4rSliceHypermap_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31q_ax.0.Kepler.Text.w4rFaceRoundTrip_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31q_ax.0.Kepler.Text.w4rSliceDartMem_p35' depends on axioms: [propext, choice, Quot.sound]
'_private.LA35_stack31q_ax.0.Kepler.Text.w4rAugPairComm_p35' depends on axioms: [propext, choice, Quot.sound]
```

（defs `W4RootKchSlot_p35`/`W4RootSplitSlot_p35` 无证明义务；槽形与
`EJRCFJD_W4_SKELETON_p35` 槽逐字同形，defeq 消费已在探针+终态双验证。）

## 5. 量力项：hplane 的 V⊆P 轨道面侦察（HOL `LOFA_V_SUBSET_AFF_HULL`）

- **kchmam6 未内收**：`KCHMAMG_thm_p35` 不在栈；且 **kchmam5 血统
  （stack27k）未并入主线**——`kchKOMWBWC/kchOrbitMapV/kchLfCyclicSet/
  kchNoTwoV` 在 31p 全部 0 命中。
- HOL 原路（`local_lemmas.hl:2990`）：`(v,w) ∈ FF ∧ convex_local_fan ∧
  ∃ u ∈ V, aff_gt {0}{v,w} ∩ aff_lt {0}{u} ≠ ∅ ⟹ V ⊆ aff {v,w,0} ∧
  ¬ collinear {0,v,w}`（楔内点存在 ⟹ 扇平面性，KCHMAMG 体内 ll:3246/
  3296 两处消费）。
- 证明引擎：`LOCAL_FAN_ORBIT_MAP_V`（V = ρ-轨道覆盖）+ ρ-幂归纳；归纳步 =
  `EXISTS_INTERSECTION_PROPERPLY`（ll:2897：楔内点 ⟹ 弦
  `t ∈ aff{x,z} ∩ conv0{a,b}`，`{a,b} ⊆ {u,v,w}`；INTERSECTION_LEMMA 链）。
  **该件未渲染入 Lean 栈**（0 命中；monotrig 裁决的 Trig2 死重族近邻）。
- 后续可接路线（独立小波，估 150–300 行）：覆盖面 = kchmam5
  `kchOrbitMapV`（需先并 27k 血统）或 W4-root 窗口束 `hvert`；归纳步 =
  `EXISTS_INTERSECTION_PROPERPLY` 的 Lean 渲染（先侦察 INTERSECTION_LEMMA
  依赖链）或 JBDNJJB 第三条路。产出直接喂 `hkch` 槽的 `vPrime ⊆ A` 合取
  支，收窄 kchmam6 供给面。

## 6. 坑记录（本波实录）

1. `fvFinite_p35` 未用隐参 `(V E)` 调用点合成失败（环境已知坑再证）→
   `(V := _) (E := _)` 显式钉死（3 处调用点）。
2. `simp only [selfPairs_p3, Set.mem_setOf_eq]` 会把 `(a,b).1` 投影归约掉
   → 具名 obtain 显式解构后 `hEE2 _ hamem`。
3. `rcases … with rfl | rfl` 在 `z = b` 支会按 subst 方向消掉 `b` →
   显式 `hza/hzb + rw`。
4. `{a, b}` 第二成员 `Set.mem_insert_iff.mpr (Or.inr rfl)` 合成失败 →
   `Set.mem_insert_of_mem a (Set.mem_singleton_iff.mpr rfl)`。
5. `Hypermap.face` 基 dart 成员 `⟨0, rfl⟩` 可用（face = 轨道 setOf，0 步
   `Perm.pow_zero` + `Equiv.refl` defeq）。
6. 主仓 tracked `lean/Kepler/Assembly.lean` 有一处 **nli A2-W2 车道在飞
   修改**（`import Kepler.A2QITNPEAGlue`，2026-10-30），非本车道所为，
   未触碰；untracked `A2QITNPEAGlue.lean` 按约束不动。

## 7. 快照区清单（$S = lane_snapshots/ejrcfjd-w4root-w1/）

`LA35_stack31q.lean`（终态）、`kit-stack31p-w4root.diff`、
`draft-w4root-block-r1.lean`（落栈块）、`draft-w4root-probe1.lean`（API
探针，stub 版）、`w4root-r1.log`（round-1 全文件编译 exit 0 零 error）、
`axioms-probe.txt`（round-2 输出）、本 DELIVERY。

## 8. 预算自报

- 全文件编译 **2 轮**（= 硬上限，未超）：r1 = 终态本体（一次通过零
  error）；r2 = axioms 探针（抛弃副本）。
- API 探针（小文件）4 次；工具调用总数十位低段（远低于 110）；墙钟
  ≈ 45 分钟（估，低于 2h 上限）。
- A2 锁持有者（driver/watch）未杀未碰；lake 零调用；`lean/.lake/` 未触。
