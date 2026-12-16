# DELIVERY — 车道 ejrcfjd-dw-NC2-circ-w1（`¬ Circular V E` 主件装配 · 绕开 whnf 烧穿 + Lunar 支）

## 0. 总状态
- 基底 = 合并基底 **M1d**（`/tmp/la35split/LA35Sfx31u.M1d.lean`，10,922 行），
  **纯文末追加** 160 行至 11,082 行；交付前
  `head -10922 … | cmp - LA35Sfx31u.M1d.lean` 通过。
- `kit-dw-NC2.diff`（对 M1d）patch **正反向 round-trip 均 cmp IDENTICAL**。
- 终态探针：**EXIT=0，0 error；新增块区间（10923–11082）0 warning**
  （既有基底/NC 块 warning 未动，与 M1d 逐字一致）。
- `#print axioms` 5 件全部 `[propext, choice, Quot.sound]`（probe.axioms.log）。
- 禁词 grep（sorry/admit/native_decide/open Classical）新增块 **0 命中**；
  `maxHeartbeats` 仅新增 5 处 `set_option maxHeartbeats 400000 in` 探测器，
  文件级 5000000 行未动（cmp 证明），**无任何预算抬升**。
- **主件 `ncNotCircular_p35` 已闭**：NC 车道 DELIVERY §2 三行装配文本按写法
  纪律一次装成，whnf 5M 烧穿**未复现**（探测器 400k 内全部通过）。N 车道
  `hanti`（经 `ncHantiOfNotCircular_p35`）由此解锁。

## 1. 已闭件清单（public、零 sorry；主件 `ncNotCircular_p35` 无 nc2 前缀）
| # | 件 | 签名要点 | HOL 对应 |
|---|---|---|---|
| 1 | `nc2CircWedgePack_p35` | `(hfan : ConvexLocalFan V E FF) (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2) (hcirc : Circular V E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) (hsub : ∀ x ∈ FF, affGt {0} {v,w} ⊆ wedgeInFanGt_p3 x E) : ∃ rv y : V3, ∃ P : Set V3, rv ∈ V ∧ ivsRhoNode1 FF v ∈ V ∧ v ≠ 0 ∧ w ≠ 0 ∧ (v, rv) ∈ FF ∧ kchPlane_p35 P ∧ (0:V3) ∈ P ∧ V ⊆ P ∧ y ∈ P ∧ (0:ℝ) < azim 0 v rv y ∧ azim 0 v rv y < azim 0 v rv (ivsRhoNode1 FF v)` | NC §2 第 1 行重建件（头部打包） |
| 2 | `nc2CircSliceFalse_p35` | 同上七前提 `: False` | HOL 收口（:5730–5743 段矛盾） |
| 3 | **`ncNotCircular_p35`** | `{V E FF v w}` 隐式 + `(hfan) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w) (hsub) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) : ¬ Circular V E`（根五前提顺序 = `EJRCFJD_p35` LA35Pre:6004 同形 + `hEE2`） | `¬ circular V E`（切片前提形） |
| 4 | `nc2LunarOfCollinear_p35` | 根五 + `hEE2` + `(ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (hcol : Collinear ℝ ({0,a,b} : Set V3)) : Lunar a b V E` | CVLF 二分 + Circular 支消去（:5673 同位的 Lean 对偶） |
| 5 | `ncSliceNoncollinear_p35` | 根五 + `hEE2` + `(hnl : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → Collinear ℝ ({0,a,b} : Set V3) → ¬ Lunar a b V E)` : `∀ z ∈ ({v,w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t` | `PROVE_THE_SLICE_ASSUMPTION` 门形条件件（local_lemmas1.hl:5647 结论逐字） |

下游消费示例（N 车道 hanti）：`ncHantiOfNotCircular_p35 (ncNotCircular_p35 hfan hv hw hwv hsub hEE2) hu hu0 hE`。

## 2. 烧穿根因与绕法（playbook §6 候选条目）
- **NC 车道症状**（其 DELIVERY §2）：大上下文声明（头部 VPLANE/lfVertKit/
  wedgeMem 一串应用）内对其余定理再行应用，elaborator 稳定 `whnf` 5M 心跳
  超时；头部各 tactic 单独过、contra 应用单独过、合体烧；拆小声明 / pack ∃ /
  `Elab.async false` 均未根治。
- **本车道绕法 = 写法纪律七条**（全部在 NC2 块落地，装配一次通过，无须
  `Elab.async false`，无任何超 400k 读数）：
  1. 所有 `have` 不带类型注解（`have h := term`，类型随项而得、不让
     unifier 对大证明项反推）；
  2. 头部打包件 ∃ 结论**逐分量完全显式**（无 metavariable；楔端点
     `ivsRhoNode1 FF v` 逐字入型，obtain 后 contra 槽用命名隐参
     `(ivv := …)` 直给，杜绝 unifier 猜）；
  3. obtain 后逐分量 `have hX : <逐字形> := hX'` 钉形（小项对显式型的廉价
     check，而非 ascription 推导）；
  4. contra 应用逐槽 `refine ncDichContra_p35 … ?_ … ?_ … ?_`，三枚 `V ⊆ P`
     槽独立 `exact` 物化；dart 非共线槽 `{0, hdart.1, hdart.2}` ↔ `{0, v, rv}`
     只依赖投影 defeq（平凡 whnf，非烧点）；
  5. Set-literal 形逐字对齐：`insert a {b}`（`wedgeInFanGt_two_p35` 槽）与
     `{rhoNode1 FF v, ivsRhoNode1 FF v}`（lfVertKit 输出）同形直给，不让
     unifier 做集合展开；
  6. 隐式参数全部显式给（`(V := V) (E := E) (FF := FF) (v := v) (w := w)
     (a := z) (b := t)`），跨件应用零搜索；
  7. 三件拆分（pack / sliceFalse / main），单件 ≤ 40 行，各挂
     `set_option maxHeartbeats 400000 in` 探测器定位烧点。
- 结构性差异说明：NC 原头部把 `VPLANE_OF_CIRCULAR_p35` 的平面 P 与楔夹逼
  同声明装配；本车道把「P 的 affineSpan 载体性（`y ∈ P`）」独立成 4 个小
  have（`hPsub`/`hle` 经 `affineSpan_le`），该路径 NC 未走（其 `hyP` 未及
  验证）——此为三行文本里唯一的新数学胶水，其余均为 NC 已验证原料。

## 3. Lunar 支定尺（精确）
- **Lean 面事实**：`Lunar v w V E := ¬ Circular V E ∧ {v, w} ⊆ V ∧ v ≠ w ∧
  Collinear ℝ ({0, v, w} : Set V3)`（LocalAuto1，= HOL localization.hl:111）。
  首合取支即 `¬Circular`，故 `CVLF_CIRCULAR_LUNAR_p35`（LA35Pre:5297）是
  `Classical.em` 平凡二分装置（其 Lean 证明即 em 分支），**无独立数学内容**。
- **HOL `PROVE_THE_SLICE_ASSUMPTION`**（local_lemmas1.hl:5647，体 5654–5966）
  结构：WLOG（z=v 经 INSERT_COMM 对称，:5654–5660）→ CVLF 于共线对
  （circular ∨ lunar）→ **Circular 支**（:5678–5746，平面化 + 楔夹逼矛盾；
  本车道 `ncNotCircular_p35` 全闭）→ **Lunar 支**（:5747–5966）。
- **Lunar 支消费面（行号链，预算外未移植）**：
  1. `HKIRPEP`（local_lemmas.hl:6027；依赖 HALP_CIRCLE_IS_INTERSECTION /
     LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI / LUNAR_IMP_INTERIOR_ANGLE_EQQ /
     AFF_IVS_RHO_NODE_EQQ / CONVEX_LOFA_IMP_INANGLE_LE_PI /
     INTERIOR_ANGLE1_POS）——HOL 消费点 ：5747（`SPEC t`）；
  2. `CARD_V_TWO_HAFL_CIRCLE`（ρ-轨道对弧计数 `i + j = CARD V`）——:5752；
  3. `POINT_PRESENTED_IN_RHOND1`（轨道表示 `t = ITER i (ρ FF) v`）——:5759；
  4. `COLL_IN_AFF_GT_AFF_GT_EQ` + `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` +
     `AFF_GT_MONO_TRANS`（aff_gt 换元比较）——:5782 起。
  以上均不在 LA35 面（与 NC DELIVERY 头注同判）；属独立 HKIRPEP 波。
- **交付形态**：`nc2LunarOfCollinear_p35`（真闭件）把前沿压到
  **「`Lunar a b V E` + 根五 + `hEE2` ⟹ False」**；
  `ncSliceNoncollinear_p35` 以 `hnl`（Lunar 杀手门 = HOL :5747–5966 的结论
  形）条件化出全非共线。`hnl` 门与 NC 提议的「共线对必 circular」门经
  Lunar 定义首合取支平凡互转（`hnl a b → (共线对 → Circular)`：CVLF 后消
  Lunar 即得；反向取首合取支即得）。

## 4. 预算自报（2× 口径）
- 工具调用 ≈ 42 次（×2 = 84 当量；上限 110 内）；墙钟 ≈ 22 min（×2 =
  44 min 当量）。
- 探针 4 轮：主探针 ×3（投影路径修复 1 轮 + Lunar 门形修复 1 轮 + 终态 1
  轮，每轮 EXIT 输出齐全）+ axioms 探针 ×1。

## 5. 文件
- `$S/LA35Sfx31u.final.lean`（终态全文，11082 行）
- `$S/append_block.source.lean`（追加块源，160 行）
- `$S/kit-dw-NC2.diff`（对 M1d；正反向 patch round-trip cmp IDENTICAL）
- `$S/probe.final.log`（EXIT=0，0 error）、`$S/probe.axioms.log`
  （EXIT=0，5 件 axioms 清单）
