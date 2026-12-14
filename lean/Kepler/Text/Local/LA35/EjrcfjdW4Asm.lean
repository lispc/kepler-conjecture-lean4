/-
Kepler.Text.Local.LA35.EjrcfjdW4Asm — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdPlane

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## EJRCFJD chain W4-root — the root body replacement skeleton
(lane `ejrcfjd-w4root-w1`, 2026-10-28)
W4 收口替换点 (4)（w4prep 回报清单的第四条）：根定理 `EJRCFJD_p35`（:6004，
sorry 位 :6014）的**体替换骨架**。本波交付三层，根 sorry 本体不动：
1. **HS/HS′ 桥面**（真证）——切片扇 `HS`（增广载体
   `IsHypE_p35 V (E ∪ {{v,w}}) HS`）与切片载体 hypermap `HS′`
   （`IsHypE_p35 (vPrime V fv) (ePrime E' fv) HS′`，`fv = HS.face d`）的
   载体桥：
   - `w4rSliceHypermap_p35` — HS′ **构造**（HAFL_HALF_CIRCLE_SLICED 块头
     注记名的「bridge wave, EJRCFJD_p35 scope」残差在此闭合）：经
     `HS_EXISTS_p35` 三输入——局部 dart 有限性（局部载体 dart ⊆ 全局
     dart：`self_pairs` 支被切片两元邻域计数 `w4pEE2OfSlice_p35` 杀灭）、
     `⋃₀ (ePrime E' fv) ⊆ vPrime V fv`（ePrime 的边两端都是面端点；远端
     顶点由 `faceCycleParam` 的 ff-步供出）、逐点两元
     （`w4pEE2OfSlice_p35`）。
   - `w4rSliceDartMem_p35` — dart 桥：面 dart 嵌入局部载体
     （`param_dart_slice_p35` 消费形）。
   - `w4rFaceRoundTrip_p35` — face 往返：`HS.face d = HS'.face d`
     （`LOCALIZE_PRESERVE_FACE_p35` + 基 dart 桥）。
   - `w4rAugPairComm_p35` — 对角边两个 dart 序的集合一致面
     （`{w,v} = {v,w}`）：根结论第二支 `E ∪ {{w,v}}` 与第一支
     `E ∪ {{v,w}}` 的拼合桥（EE 一致性面的载体级形态；面级 EE 一致已由
     `sliceEE_char_p35` 在栈）。
2. **双例化 + 拼合**（真证装配）——`EJRCFJD_W4_ROOT_p35`：根签名逐字
   + HS 见证 + HAFL 链接口（W4a/W4b 波产出形态逐字：`hstep`/`hvisit`
   双面）+ 两槽显式假设化 × 双面（kchmam6 的 `hkch`——`W4RootKchSlot_p35`
   逐字槽形；monotrig2 的 `hnowrap` 内嵌于 `w4pWindowData_p35` 窗口束
   `hdUU/hdWU/hdUW/hdWW`；切片供给 `hsplit`——`W4RootSplitSlot_p35` 逐字
   槽形）⟹ 根结论面逐字（`∃ HS, IsHypE ∧ ConvexLocalFan ∧ ConvexLocalFan`）。
   证明 = `FACE_CYCLE_PARAM_p35` 双面产 param → 桥面构造 HS′ 双面 →
   `HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` 双面产 `localFan_p3`（替换点
   (3) 的 HAFL 链输出形态）→ `EJRCFJD_W4_SKELETON_p35` 双例化 → 结论面
   拼合（w 面经 `w4rAugPairComm_p35` 换序桥）。
3. **根体 splice 分步说明**——本体不做（等两槽真输入到位），步骤入
   DELIVERY（车道回报）。
槽位诚实账：`hkchU/hkchW`（kchmam6）、四窗口束末合取支 `hnowrap`
（monotrig2）、`hsplitU/hsplitW` 的对角支几何（W3a sector-placement 的
根级供给）、`hgraph/hfanAug`（PROVE_SLICING_FAN 的 hfan7new 面）、
`HS/hdV/hdW/hfinG`（忠实全扇超图见证 + 基 dart + 有限性）均为显式假设
——形态与既有栈件/两在飞波产出逐字对齐；骨架本体的每一步推理零 sorry。
-/

/-- 对角增广边集的两个 dart 序一致（pair comm）：根结论两支的换序桥。 -/
theorem w4rAugPairComm_p35 {E : Set (Set V3)} {v w : V3} :
    (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
  rw [Set.pair_comm w v]

/-- **KCHMAMG 槽形（kchmam6 消费面）**——`EJRCFJD_W4_SKELETON_p35` 的
`hkch` 槽逐字形，双例化时按面实例化（`E'` 取该面的 dart 序）。 -/
private def W4RootKchSlot_p35 (V : Set V3) (E' : Set (Set V3))
    (fv : Set (V3 × V3)) : Prop :=
  (∀ v ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv v = Real.pi) ∧
  ∃ A : Set V3,
    (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
    (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
    ∃ e : V3,
      (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
      cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e ∧
      ∀ v ∈ vPrime_p3 V fv,
        azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
          azim 0 e v (rhoNode1 fv v) =
            dihV (0:V3) e v (rhoNode1 fv v) ∧
          azim 0 e v (rhoNode1 fv v) =
            arcV 0 v (rhoNode1 fv v) ∧
          azim 0 e v (rhoNode1 fv v) < Real.pi

/-- **切片供给槽形（W3a sector-placement 消费面）**——
`EJRCFJD_W4_SKELETON_p35` 的 `hsplit` 槽逐字形。 -/
def W4RootSplitSlot_p35 (V : Set V3) (E : Set (Set V3))
    (E' : Set (Set V3)) (FF : Set (V3 × V3)) (fv : Set (V3 × V3))
    (dU dW : V3 × V3) : Prop :=
  ∀ p ∈ fv, p = dU ∨ p = dW ∨
    ∃ c : V3, c ≠ p.2 ∧ p ∈ FF ∧
      EE_p3 p.1 E = ({p.2, c} : Set V3) ∧
      EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3)

/-- **HS/HS′ 桥面（构造半）**——切片载体 hypermap `HS′` 的构造：
`IsHypE_p35 V E' HS` + 面 param + 全局 dart 有限性 ⟹ 存在
`IsHypE_p35 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) HS′`。
（`HAFL_HALF_CIRCLE_SLICED_p35`/`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35`
接口里悬置的 `HS'`/`hHS'` 输入在此供出。） -/
theorem w4rSliceHypermap_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (hVE : ⋃₀ E' ⊆ V) (hparam : faceCycleParam_p35 V E' (HS.face d))
    (hfinG : (dartsOfHyp_p3 E' V).Finite) :
    ∃ HS' : Hypermap (V3 × V3),
      IsHypE_p35 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) HS' := by
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  have hfvfin : (HS.face d).Finite := fvFinite_p35 (V := V) (E := E') HS d
  have hEE2 := w4pEE2OfSlice_p35 hsub hparam hfvfin
  refine HS_EXISTS_p35 (vPrime_p3 V (HS.face d)) (ePrime_p3 E' (HS.face d)) ?_ ?_ hEE2
  · -- 局部载体 dart 有限：⊆ 全局 dart 集（self_pairs 支被两元计数杀灭）
    have hEP : ePrime_p3 E' (HS.face d) ⊆ E' := by
      intro e he
      simp only [ePrime_p3, Set.mem_setOf_eq] at he
      obtain ⟨a, b, rfl, hE, -⟩ := he
      exact hE
    have hsubL : dartsOfHyp_p3 (ePrime_p3 E' (HS.face d)) (vPrime_p3 V (HS.face d))
        ⊆ dartsOfHyp_p3 E' V := by
      rintro ⟨a, b⟩ hdL
      rcases hdL with hord | hself
      · refine Set.mem_union_left _ ?_
        show ({a, b} : Set V3) ∈ E'
        simp only [ordPairs_p3, Set.mem_setOf_eq] at hord
        exact hEP hord
      · exfalso
        simp only [selfPairs_p3, Set.mem_setOf_eq] at hself
        obtain ⟨-, hamem, hEE⟩ := hself
        have h2 := hEE2 _ hamem
        rw [hEE] at h2
        simp at h2
    exact hfinG.subset hsubL
  · -- ePrime 的边两端都是面端点（远端由 param 的 ff-步供出）
    intro z hz
    obtain ⟨e, he, hze⟩ := hz
    simp only [ePrime_p3, Set.mem_setOf_eq] at he
    obtain ⟨a, b, rfl, hEe, hfv⟩ := he
    have hab : a ∈ V ∧ b ∈ V := by
      constructor
      · exact hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_iff.mpr (Or.inl rfl)) hEe)
      · exact hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_of_mem a (Set.mem_singleton_iff.mpr rfl)) hEe)
    rcases Set.mem_insert_iff.mp hze with hza | hzb
    · rw [hza]
      exact ⟨hab.1, ⟨b, hfv⟩⟩
    · rw [hzb]
      obtain ⟨c, -, hbc⟩ := hparam.2.2.2 (a, b) hfv
      exact ⟨hab.2, ⟨c, hbc⟩⟩

/-- **EJRCFJD 根体替换骨架（双例化 + 拼合）**——根签名逐字 + HS 见证 +
HAFL 链接口（W4a/W4b 产出形态逐字）+ 两槽显式假设化 × 双面 ⟹ 根结论面
逐字。终装波 splice 后根 sorry 退场（结论面与根陈述逐字同形，
`exact EJRCFJD_W4_ROOT_p35 ...` 一键替换）。 -/
private theorem EJRCFJD_W4_ROOT_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfinG : (dartsOfHyp_p3 (E ∪ {{v, w}}) V).Finite)
    (hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}}))
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    (hkchU : W4RootKchSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
    (hkchW : W4RootKchSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
    {dU dW dU' dW' : V3 × V3}
    (hdUU : dU ∈ HS.face (v, rhoNode1 FF v) ∧
      w4pWindowData_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU)
    (hdWU : dW ∈ HS.face (v, rhoNode1 FF v) ∧
      w4pWindowData_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dW)
    (hdUW : dU' ∈ HS.face (w, rhoNode1 FF w) ∧
      w4pWindowData_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dU')
    (hdWW : dW' ∈ HS.face (w, rhoNode1 FF w) ∧
      w4pWindowData_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dW')
    (hsplitU : W4RootSplitSlot_p35 V E (E ∪ {{v, w}}) FF
      (HS.face (v, rhoNode1 FF v)) dU dW)
    (hsplitW : W4RootSplitSlot_p35 V E (E ∪ {{w, v}}) FF
      (HS.face (w, rhoNode1 FF w)) dU' dW') :
    ∃ HSx : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HSx ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HSx.face (v, rhoNode1 FF v)))
        (HSx.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HSx.face (w, rhoNode1 FF w)))
        (HSx.face (w, rhoNode1 FF w)) := by
  have hVE : ⋃₀ (E ∪ {{v, w}}) ⊆ V := hfanAug.1
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hHSw : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [hAugW]; exact hHS
  have hgraphW : Kepler.Text.Fan.Graph (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hgraph
  have hfanAugW : Kepler.Text.Fan.FAN 0 V (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hfanAug
  have hfinGW : (dartsOfHyp_p3 (E ∪ {{w, v}}) V).Finite := by
    rw [hAugW]; exact hfinG
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hVE
  have hdWw : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact hdW
  -- U 半扇：param → 桥面构造 HS′ → HAFL 链输出
  have hsubU : HS.face (v, rhoNode1 FF v) ⊆ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    fvSubsetDarts_p35 HS hHS hdV
  have hparamU : faceCycleParam_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) :=
    FACE_CYCLE_PARAM_p35 hgraph HS hHS hdV hstepU hvisitU
  obtain ⟨HS'U, hHS'U⟩ := w4rSliceHypermap_p35 HS hHS hdV hVE hparamU hfinG
  have hselfU : (v, rhoNode1 FF v) ∈ HS.face (v, rhoNode1 FF v) := ⟨0, rfl⟩
  have hlfU := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraph HS hHS hfanAug hdV
    hstepU hvisitU HS'U hHS'U (param_dart_slice_p35 hparamU hselfU)
  -- W 半扇：换序桥过同一条链（w 形边集）
  have hsubW : HS.face (w, rhoNode1 FF w) ⊆ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact fvSubsetDarts_p35 HS hHS hdW
  have hparamW : faceCycleParam_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) :=
    FACE_CYCLE_PARAM_p35 hgraphW HS hHSw hdWw hstepW hvisitW
  obtain ⟨HS'W, hHS'W⟩ := w4rSliceHypermap_p35 HS hHSw hdWw hVEW hparamW hfinGW
  have hselfW : (w, rhoNode1 FF w) ∈ HS.face (w, rhoNode1 FF w) := ⟨0, rfl⟩
  have hlfW := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraphW HS hHSw hfanAugW hdWw
    hstepW hvisitW HS'W hHS'W (param_dart_slice_p35 hparamW hselfW)
  -- 拼合：同一 HS 见证下的双例化
  refine ⟨HS, hHS, ?_, ?_⟩
  · exact EJRCFJD_W4_SKELETON_p35 hlfU hsubU hparamU
      (fvFinite_p35 (V := V) (E := E ∪ {{v, w}}) HS (v, rhoNode1 FF v))
      hkchU hfan hdUU hdWU hsplitU
  · exact EJRCFJD_W4_SKELETON_p35 hlfW hsubW hparamW
      (fvFinite_p35 (V := V) (E := E ∪ {{w, v}}) HS (w, rhoNode1 FF w))
      hkchW hfan hdUW hdWW hsplitW


/-! ## monotrig2 会师件 s0-镜像波（lane `ejrcfjd-s0mirror-w1`，2026-10-28；
合并基 = stack31t）

目标原案：去掉 `HNOWRAP_OF_KCHMAMG_p35` 的取向前提 `hsgn`，交付无 hsgn 同陈述版
`HNOWRAP_OF_KCHMAMG_ALL_p35`。**数学裁决（诚实口径）：该冻结陈述为假**——s0 < 0
支不是同一链的可闭镜像，而是真反例面。反例（5 顶点凸扇，全部冻结前件满足、
结论翻转失败）：e = ẑ 轴，A = xy 平面，p.1 = (1,0,0)、p.2 = (0,−1,0)
（s0 = (ẑ×x̂)⬝p.2 = −1 < 0），v1 = (cos 60°, sin 60°, 0)、
v2 = (cos 170°, sin 170°, 0)、v3 = (cos 200°, sin 200°, 0)，fan 环向 =
e-取向 CCW-最小方位环 p.1 → v1 → v2 → v3 → p.2 → p.1（`hq` 全合取逐点满足，
p.2 ∈ vPrime 亦真），轨道 ρ 0 = p.1, ρ 1 = v1, ρ 2 = v2, ρ 3 = v3，k = 4。
在 i = 2 处：azim 0 p.1 p.2 (ρ 2) = π（v2 投影落 +ŷ 半平面）且
azim 0 p.1 p.2 (ρ 3) = 0（v3 投影落 −ŷ 半平面），nowrap 结论失败。根因：
`hq` 的 ε-最小环向锁死 e-取向——镜像 e ↦ −e 会把方位翻成
azim 0 (−e) v w = 2π − azim 0 e v w（非退化），`azimCycle_p3 V0 0 (−e)` 变
逆环向（取 ε-最大而非 ε-最小），`hq` 的「azimCycle = rhoNode1」与末合取支
「< π」双双破坏，路线 (a) 的镜像翻译无输入面可套；路线 (b) 的扫掠链在
s0 < 0 支对 q := p.1 的 ε-下界只给出 α_y ≤ 2π（无矛盾），而 q := p.2 支即便
补 `p.2 ∈ vPrime` 也无矛盾（反例中 p.2 ∈ vPrime 且全体 ε-下界一致满足）。

故本波按预算条款交付已闭子件 + 诚实剩余，**不定义 ALL 名**（防 sorry 伪闭）：

- `monoSinZero_p35`：[0, 2π) 内 sin-零 ⟹ 方位 0 或 π（闭）。
- `kchS0NeZero_p35`：s0 = 0 排除件（闭）。**e ≠ 0 可得性核实**：`hcy` 经
  `kchCyclicDotSelfPos_p35` 给 e ⬝ e > 0 ⟹ e ≠ 0（与 `HNOWRAP_OF_KCHMAMG_p35`
  体内 `hEpos`/`hEnz` 同源）；真正缺的面是 `e ⬝ p.2 = 0`（p.2 落平面 A）：
  `hplane` 只给 `vPrime_p3 V fv ⊆ A`，而冻结前件面不含 `p.2 ∈ vPrime`
  （`hrV` 只覆盖 j < k，无 ρ k = p.2 面）——见 `kchS0NeZeroOfPlane_p35` 的
  显式补前提。
- `kchS0NeZeroOfPlane_p35`：s0-排除件对冻结 hplane/hcy 面的消费级重述
  （显式补 `p.2 ∈ vPrime`；闭）。
- `monoHalfNeg_p35`：`monoHalfPos_p35` 的镜像门（s0 < 0：t > 0 ⟹ 方位 > π、
  t < 0 ⟹ 方位 < π；闭）——若后续波把取向选择换面重排（如 KCHMAMG 产出面
  补逆环向/双轴版 hq、或窗口束改带 azim 0 e p.1 p.2 ∈ (0, π) 取向面），此门
  与 `kchS0NeZeroOfPlane_p35` 是直接复用块。 -/

/-- sin-零半圆归位：0 ≤ α < 2π 且 sin α = 0 ⟹ α = 0 或 α = π。 -/
private theorem monoSinZero_p35 {α : ℝ} (ha0 : 0 ≤ α) (hlt : α < 2 * Real.pi)
    (hs : Real.sin α = 0) : α = 0 ∨ α = Real.pi := by
  rcases lt_or_ge α Real.pi with h | h
  · left
    rcases lt_or_ge 0 α with h0 | h0
    · exact absurd hs (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h0 h))
    · exact le_antisymm h0 ha0
  · right
    rcases lt_or_eq_of_le h with hπ | hEq
    · exfalso
      have hb' : 0 < 2 * Real.pi - α ∧ 2 * Real.pi - α < Real.pi :=
        ⟨by linarith, by linarith⟩
      have hp := Real.sin_pos_of_pos_of_lt_pi hb'.1 hb'.2
      have hsin' : Real.sin (2 * Real.pi - α) = -Real.sin α := by
        rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
      rw [hs, neg_zero] at hsin'
      linarith
    · exact hEq.symm

/-- **s0 = 0 排除件（public）**：e ⊥ p.1、e ⊥ p.2、e ⬝ e ≠ 0、三点非退化
⟹ (e × p.1) ⬝ p.2 ≠ 0。链：`JBDNJJB` 把三重积翻成 sin(azim 0 e p.1 p.2)，
`monoSinZero_p35` 归位到方位 ∈ {0, π}；两支分别经 `azim_eq_zero_iff_alt` +
`affGt_pair_iff` 与 `pmRenderPi_p35` 渲染成 p.2 = c•p.1 + hh•e（或
s•e + t•p.1）形，点积消去后 p.2 ∥ p.1，与 `hb` 矛盾。 -/
theorem kchS0NeZero_p35 {e p1 p2 : V3}
    (hE : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) ≠ 0)
    (hp1e : ((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
    (hp2e : ((p2 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
    (hp10 : p1 ≠ 0) (hp20 : p2 ≠ 0) (hb : ¬ Collinear3 0 p1 p2) :
    (crossProduct (e : Fin 3 → ℝ) (p1 : Fin 3 → ℝ)) ⬝ᵥ (p2 : Fin 3 → ℝ) ≠ 0 := by
  have hnc1 : ¬ Collinear3 0 e p1 := monoNotCollE_p35 (z := p1) hp10 hp1e hE
  have hnc2 : ¬ Collinear3 0 e p2 := monoNotCollE_p35 (z := p2) hp20 hp2e hE
  obtain ⟨T, hT, hsin⟩ := JBDNJJB (u := e) (v := p1) (w := p2) hnc1 hnc2
  intro h0
  have hsz : Real.sin (azim 0 e p1 p2) = 0 := by rw [hsin, h0, mul_zero]
  have ha0 : 0 ≤ azim 0 e p1 p2 := azim_nonneg 0 e p1 p2
  have hlt2 : azim 0 e p1 p2 < 2 * Real.pi := azim_lt_two_pi 0 e p1 p2
  rcases monoSinZero_p35 ha0 hlt2 hsz with hz | hz
  · -- 方位 0 支：p2 = c•p1 + hh•e，点积消去 hh 后 p2 ∥ p1
    exfalso
    have hmem : p2 ∈ affGt ({(0:V3), e} : Set V3) {p1} :=
      (azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := e) (w := p1) (x := p2)
        hnc1 hnc2).mp hz
    have h0ne : (0:V3) ≠ e := by
      intro hEq0
      rw [← hEq0] at hE
      exact hE (by rw [kchCoeZero_p35]; simp)
    have hp1ne : p1 ≠ e := by
      intro hEq1
      rw [hEq1] at hp1e
      exact hE hp1e
    obtain ⟨c, hc, hh, hp2eq⟩ := (affGt_pair_iff (v0 := (0:V3)) (v1 := e)
      (x := p1) (y := p2) h0ne hp10 hp1ne).mp hmem
    have hexp : ((p2 - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)
        = c * (((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
          + hh * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
      rw [hp2eq, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35, add_dotProduct,
        smul_dotProduct, smul_eq_mul, smul_dotProduct, smul_eq_mul,
        kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
        sub_zero]
    have htot : c * (((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
        + hh * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
      rw [← hexp, kchCoeSub_p35, kchCoeZero_p35, sub_zero]
      exact hp2e
    rw [hp1e, mul_zero, zero_add] at htot
    have hh0 : hh = 0 := (mul_eq_zero.mp htot).resolve_right hE
    rw [hh0, zero_smul, add_zero] at hp2eq
    exact hb ((collinear3_iff_smul (v := (0:V3)) (w := p1) (w1 := p2) hp10).mpr
      ⟨c, hp2eq⟩)
  · -- 方位 π 支：p2 = s•e + t•p1，点积消去 s 后 p2 ∥ p1
    exfalso
    have he0 : e ≠ 0 := by
      intro hEqE
      rw [hEqE] at hE
      exact hE (by rw [kchCoeZero_p35]; simp)
    obtain ⟨s, t, hp2eq⟩ := pmRenderPi_p35 (a := e) (b := p1) (x := p2)
      he0 hp10 hnc1 hz
    have hexp : ((p2 - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)
        = s * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
          + t * (((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
      rw [hp2eq, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35, add_dotProduct,
        smul_dotProduct, smul_eq_mul, smul_dotProduct, smul_eq_mul,
        kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
        sub_zero]
    have htot : s * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
        + t * (((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
      rw [← hexp, kchCoeSub_p35, kchCoeZero_p35, sub_zero]
      exact hp2e
    rw [hp1e, mul_zero, add_zero] at htot
    have hs0 : s = 0 := (mul_eq_zero.mp htot).resolve_right hE
    rw [hs0, zero_smul, zero_add] at hp2eq
    exact hb ((collinear3_iff_smul (v := (0:V3)) (w := p1) (w1 := p2) hp10).mpr
      ⟨t, hp2eq⟩)

/-- **s0-排除件（hplane 消费级重述，public）**：冻结面 `hplane` 的逐点形式
（vPrime 全落 e-正交面）+ `hcy`（e ≠ 0 经 `kchCyclicDotSelfPos_p35` 可得）
+ `p.1, p.2 ∈ vPrime` ⟹ s0 ≠ 0。显式补 `p.2 ∈ vPrime`：冻结前件面
（`HNOWRAP_OF_KCHMAMG_p35` 的 `hrV` 只覆盖 j < k）不含此面，此缺口即本波
诚实剩余之一。 -/
theorem kchS0NeZeroOfPlane_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {p : V3 × V3} {e : V3}
    (hv0 : p.1 ≠ 0) (hb0 : p.2 ≠ 0) (hb : ¬ Collinear3 0 p.1 p.2)
    (hv0V : p.1 ∈ vPrime_p3 V fv) (hp2V : p.2 ∈ vPrime_p3 V fv)
    (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
    (heperp : ∀ x ∈ vPrime_p3 V fv,
      ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) :
    (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ (p.2 : Fin 3 → ℝ) ≠ 0 := by
  have hEpos := kchCyclicDotSelfPos_p35 hcy
  exact kchS0NeZero_p35 (ne_of_gt hEpos)
    (by rw [dotProduct_comm]; exact heperp p.1 hv0V)
    (by rw [dotProduct_comm]; exact heperp p.2 hp2V)
    hv0 hb0 hb

/-- **kch 槽（去 ∃e 形）**：`W4RootKchSlot_p35 V E' fv` 逐字，轴 `e` 显式。 -/
def W4AsmKchSlot_p35 (V : Set V3) (E' : Set (Set V3))
    (fv : Set (V3 × V3)) (e : V3) : Prop :=
  (∀ z ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv z = Real.pi) ∧
  ∃ A : Set V3,
    (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
    (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
    (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
    cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e ∧
    ∀ z ∈ vPrime_p3 V fv,
      azimCycle_p3 (vPrime_p3 V fv) (0:V3) e z = rhoNode1 fv z ∧
        azim 0 e z (rhoNode1 fv z) = dihV (0:V3) e z (rhoNode1 fv z) ∧
        azim 0 e z (rhoNode1 fv z) = arcV 0 z (rhoNode1 fv z) ∧
        azim 0 e z (rhoNode1 fv z) < Real.pi

/-- **窗口槽（束去 hnowrap + 轨道供给）**：`w4pWindowData_p35` 的逐字展开
去掉末合取支，另加 `hrV`（窗口落切片载体）与 `hstep`（窗口步 dart 落面）
——`HNOWRAP_OF_KCHMAMG_p35` 的两根切片轨道供给。 -/
def W4AsmWindowSlot_p35 (V : Set V3) (E' : Set (Set V3))
    (fv : Set (V3 × V3)) (p : V3 × V3) : Prop :=
  ∃ c : V3, ∃ k : ℕ, ∃ ρ : ℕ → V3,
    EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3) ∧ p.2 ≠ c ∧ 2 ≤ k ∧
    ρ 0 = p.1 ∧ ρ (k - 1) = c ∧
    (∀ z ∈ vPrime_p3 V fv, ∃ j, j < k ∧ ρ j = z) ∧
    p.1 ≠ 0 ∧ ¬ Collinear3 0 p.1 p.2 ∧
    (∀ i, 0 < i → i < k → ¬ Collinear3 0 p.1 (ρ i)) ∧
    (∀ i, 0 < i → i < k → ρ i ≠ 0) ∧
    (∀ i, 0 < i → i < k → 0 ≤ azim 0 p.1 p.2 (ρ i) ∧
      azim 0 p.1 p.2 (ρ i) ≤ Real.pi) ∧
    (∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
      0 ≤ azim 0 (ρ i) (ρ (i + 1)) p.1 ∧
      azim 0 (ρ i) (ρ (i + 1)) p.1 ≤ Real.pi) ∧
    (∀ j, j < k → ρ j ∈ vPrime_p3 V fv) ∧
    (∀ i, i + 1 < k → (ρ i, ρ (i + 1)) ∈ fv)

/-- kch 槽重打包：`W4AsmKchSlot_p35 V E' fv e → W4RootKchSlot_p35 V E' fv`
（同一轴 `e` 进 `∃e`）。 -/
private theorem w4AsmKchPack_p35 {V : Set V3} {E' : Set (Set V3)} {fv : Set (V3 × V3)}
    {e : V3} (h : W4AsmKchSlot_p35 V E' fv e) : W4RootKchSlot_p35 V E' fv := by
  obtain ⟨h1, A, hpl, h0A, hsubA, hperp, hcy, hq⟩ := h
  exact ⟨h1, A, hpl, h0A, hsubA, e, hperp, hcy, hq⟩

/-- **窗口束重建（hsgn 穿线点）**：窗口槽 + 取向前提 `hsgn` + 面级供给
（LA1 LocalFan 桥 + 两元计数 + kch 面 + 基 dart 载体）⟹ 整束
`w4pWindowData_p35`。末合取支由 `HNOWRAP_OF_KCHMAMG_p35` 真实供出；
换 `HNOWRAP_OF_KCHMAMG_ALL_p35` 时删 `hsgn` 参即可（一行替换形）。 -/
private theorem w4AsmWindowPack_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {p : V3 × V3} {e : V3}
    (hw : W4AsmWindowSlot_p35 V E' fv p)
    (hsgn : 0 < (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ
      (p.2 : Fin 3 → ℝ))
    (hfanL : Kepler.Text.LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
    (hEE2 : ∀ u ∈ vPrime_p3 V fv, (EE_p3 u (ePrime_p3 E' fv)).ncard = 2)
    (hpv : p.1 ∈ vPrime_p3 V fv)
    (hplane : ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
          A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
        (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
        ∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0)
    (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
    (hq : ∀ z ∈ vPrime_p3 V fv,
      azimCycle_p3 (vPrime_p3 V fv) (0:V3) e z = rhoNode1 fv z ∧
        azim 0 e z (rhoNode1 fv z) = dihV (0:V3) e z (rhoNode1 fv z) ∧
        azim 0 e z (rhoNode1 fv z) = arcV 0 z (rhoNode1 fv z) ∧
        azim 0 e z (rhoNode1 fv z) < Real.pi) :
    w4pWindowData_p35 V E' fv p := by
  obtain ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hb, hvx, hvx0, hbnds,
    hdart, hrV, hstep⟩ := hw
  have hb0 : p.2 ≠ 0 := by
    intro hz
    refine hb ?_
    rw [hz]
    show Collinear ℝ ({(0:V3), p.1, (0:V3)} : Set V3)
    refine Collinear.subset ?_ (collinear_pair ℝ (0:V3) p.1)
    intro q hq2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 ⊢
    tauto
  have hnowrap := HNOWRAP_OF_KCHMAMG_p35 (V := V) (E' := E') (fv := fv) (p := p)
    (k := k) (ρ := ρ) (e := e) hr0 hv0 hb0 hb hvx hvx0 hfanL hEE2 hpv hrV hstep
    hplane hcy hq hsgn
  exact ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hb, hvx, hvx0, hbnds,
    hdart, hnowrap⟩

/-- **EJRCFJD W4 装配（hsgn 穿线形）**：根签名逐字 9 参 + 残余槽位
（HS 见证簇 / 基 dart / 半圆 hstep·hvisit 双面 / kch 去 ∃e 双面 / 窗口束
去 hnowrap ×4 + hsgn ×4 / hsplit 双面）⟹ 根结论面逐字。相对
`EJRCFJD_W4_ROOT_p35` 的收口：`hfinG`/`hgraph` 由增广 FAN 分量真证回收，
四支 `hnowrap` 由 `HNOWRAP_OF_KCHMAMG_p35`（经各自 `hsgn`）真证重建。
一键替换形（根体 6014）：`exact EJRCFJD_W4_ASSEMBLY_p35 V E FF v w hfan hv
hw hwv hsub HS hHS hfanAug hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU
hkchW hdUU hdWU hdUW hdWW hsgnUU hsgnWU hsgnUW hsgnWW hsplitU hsplitW`
（四 dart 隐参由窗口槽面成员定位，合成失败则 `(dU := …)` 钉死）。 -/
theorem EJRCFJD_W4_ASSEMBLY_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    (eU eW : V3)
    (hkchU : W4AsmKchSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) eU)
    (hkchW : W4AsmKchSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) eW)
    {dU dW dU' dW' : V3 × V3}
    (hdUU : dU ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU)
    (hdWU : dW ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dW)
    (hdUW : dU' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dU')
    (hdWW : dW' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dW')
    (hsgnUU : 0 < (crossProduct (eU : Fin 3 → ℝ) (dU.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dU.2 : Fin 3 → ℝ))
    (hsgnWU : 0 < (crossProduct (eU : Fin 3 → ℝ) (dW.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dW.2 : Fin 3 → ℝ))
    (hsgnUW : 0 < (crossProduct (eW : Fin 3 → ℝ) (dU'.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dU'.2 : Fin 3 → ℝ))
    (hsgnWW : 0 < (crossProduct (eW : Fin 3 → ℝ) (dW'.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dW'.2 : Fin 3 → ℝ))
    (hsplitU : W4RootSplitSlot_p35 V E (E ∪ {{v, w}}) FF
      (HS.face (v, rhoNode1 FF v)) dU dW)
    (hsplitW : W4RootSplitSlot_p35 V E (E ∪ {{w, v}}) FF
      (HS.face (w, rhoNode1 FF w)) dU' dW') :
    ∃ HSx : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HSx ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HSx.face (v, rhoNode1 FF v)))
        (HSx.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HSx.face (w, rhoNode1 FF w)))
        (HSx.face (w, rhoNode1 FF w)) := by
  -- 槽位回收：finite + graph 从增广 FAN 分量直出
  have hVE : ⋃₀ (E ∪ {{v, w}}) ⊆ V := hfanAug.1
  have hfinG : (dartsOfHyp_p3 (E ∪ {{v, w}}) V).Finite :=
    dartsOfHyp_finite_p35 hVE hfanAug.2.2.1.1
  have hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}}) := hfanAug.2.1
  -- 换序桥（w 面）
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hHSw : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [hAugW]; exact hHS
  have hgraphW : Kepler.Text.Fan.Graph (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hgraph
  have hfanAugW : Kepler.Text.Fan.FAN 0 V (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hfanAug
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hVE
  have hfinGW : (dartsOfHyp_p3 (E ∪ {{w, v}}) V).Finite :=
    dartsOfHyp_finite_p35 hVEW hfanAugW.2.2.1.1
  have hdWw : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact hdW
  -- U 半扇：param → HS′ 构造 → HAFL 链输出（ROOT 体同款）
  have hsubU : HS.face (v, rhoNode1 FF v) ⊆ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    fvSubsetDarts_p35 HS hHS hdV
  have hparamU : faceCycleParam_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) :=
    FACE_CYCLE_PARAM_p35 hgraph HS hHS hdV hstepU hvisitU
  obtain ⟨HS'U, hHS'U⟩ := w4rSliceHypermap_p35 HS hHS hdV hVE hparamU hfinG
  have hselfU : (v, rhoNode1 FF v) ∈ HS.face (v, rhoNode1 FF v) := ⟨0, rfl⟩
  have hlfU := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraph HS hHS hfanAug hdV
    hstepU hvisitU HS'U hHS'U (param_dart_slice_p35 hparamU hselfU)
  -- W 半扇：换序桥过同一条链
  have hsubW : HS.face (w, rhoNode1 FF w) ⊆ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact fvSubsetDarts_p35 HS hHS hdW
  have hparamW : faceCycleParam_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) :=
    FACE_CYCLE_PARAM_p35 hgraphW HS hHSw hdWw hstepW hvisitW
  obtain ⟨HS'W, hHS'W⟩ := w4rSliceHypermap_p35 HS hHSw hdWw hVEW hparamW hfinGW
  have hselfW : (w, rhoNode1 FF w) ∈ HS.face (w, rhoNode1 FF w) := ⟨0, rfl⟩
  have hlfW := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraphW HS hHSw hfanAugW hdWw
    hstepW hvisitW HS'W hHS'W (param_dart_slice_p35 hparamW hselfW)
  -- 面级供给：LA1 LocalFan 桥 + 切片两元计数
  have hfanLU : Kepler.Text.LocalFan (vPrime_p3 V (HS.face (v, rhoNode1 FF v)))
      (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
      (HS.face (v, rhoNode1 FF v)) :=
    localFanLA1ofP3Slice_p35 hlfU hparamU.1
  have hEE2U : ∀ u ∈ vPrime_p3 V (HS.face (v, rhoNode1 FF v)),
      (EE_p3 u (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))).ncard
        = 2 :=
    w4pEE2OfSlice_p35 hsubU hparamU
      (fvFinite_p35 (V := V) (E := E ∪ {{v, w}}) HS (v, rhoNode1 FF v))
  have hfanLW : Kepler.Text.LocalFan (vPrime_p3 V (HS.face (w, rhoNode1 FF w)))
      (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
      (HS.face (w, rhoNode1 FF w)) :=
    localFanLA1ofP3Slice_p35 hlfW hparamW.1
  have hEE2W : ∀ u ∈ vPrime_p3 V (HS.face (w, rhoNode1 FF w)),
      (EE_p3 u (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))).ncard
        = 2 :=
    w4pEE2OfSlice_p35 hsubW hparamW
      (fvFinite_p35 (V := V) (E := E ∪ {{w, v}}) HS (w, rhoNode1 FF w))
  -- kch 槽：先重打包（喂根骨架），再拆包取 hplane/hcy/hq（喂 HNOWRAP）
  have hkchUp : W4RootKchSlot_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) := w4AsmKchPack_p35 hkchU
  have hkchWp : W4RootKchSlot_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) := w4AsmKchPack_p35 hkchW
  obtain ⟨hintU, AU, ⟨u0, v0, w0, hncAU, hAdefU⟩, h0AU, hsubAU, heperpU, hcyU,
    hqU⟩ := hkchU
  obtain ⟨hintW, AW, ⟨u0', v0', w0', hncAW, hAdefW⟩, h0AW, hsubAW, heperpW, hcyW,
    hqW⟩ := hkchW
  have hplaneU : ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
      (0:V3) ∈ A ∧ vPrime_p3 V (HS.face (v, rhoNode1 FF v)) ⊆ A ∧
      ∀ x ∈ A, ((eU : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 :=
    ⟨AU, ⟨u0, v0, w0, hncAU, hAdefU⟩, h0AU, hsubAU, heperpU⟩
  have hplaneW : ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
      (0:V3) ∈ A ∧ vPrime_p3 V (HS.face (w, rhoNode1 FF w)) ⊆ A ∧
      ∀ x ∈ A, ((eW : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 :=
    ⟨AW, ⟨u0', v0', w0', hncAW, hAdefW⟩, h0AW, hsubAW, heperpW⟩
  -- 基 dart 载体（hv0V 供给）
  have hv0VU : dU.1 ∈ vPrime_p3 V (HS.face (v, rhoNode1 FF v)) :=
    ⟨(dartsOfHyp_ends_V_p35 hVE (hsubU hdUU.1)).1, dU.2, hdUU.1⟩
  have hvWVU : dW.1 ∈ vPrime_p3 V (HS.face (v, rhoNode1 FF v)) :=
    ⟨(dartsOfHyp_ends_V_p35 hVE (hsubU hdWU.1)).1, dW.2, hdWU.1⟩
  have hv0VW : dU'.1 ∈ vPrime_p3 V (HS.face (w, rhoNode1 FF w)) :=
    ⟨(dartsOfHyp_ends_V_p35 hVEW (hsubW hdUW.1)).1, dU'.2, hdUW.1⟩
  have hvWVW : dW'.1 ∈ vPrime_p3 V (HS.face (w, rhoNode1 FF w)) :=
    ⟨(dartsOfHyp_ends_V_p35 hVEW (hsubW hdWW.1)).1, dW'.2, hdWW.1⟩
  -- 四个窗口束重建：hnowrap 由 HNOWRAP_OF_KCHMAMG_p35 经 hsgn 真实供出
  have hdUUb : w4pWindowData_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) dU :=
    w4AsmWindowPack_p35 hdUU.2 hsgnUU hfanLU hEE2U hv0VU hplaneU hcyU hqU
  have hdWUb : w4pWindowData_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) dW :=
    w4AsmWindowPack_p35 hdWU.2 hsgnWU hfanLU hEE2U hvWVU hplaneU hcyU hqU
  have hdUWb : w4pWindowData_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) dU' :=
    w4AsmWindowPack_p35 hdUW.2 hsgnUW hfanLW hEE2W hv0VW hplaneW hcyW hqW
  have hdWWb : w4pWindowData_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) dW' :=
    w4AsmWindowPack_p35 hdWW.2 hsgnWW hfanLW hEE2W hvWVW hplaneW hcyW hqW
  -- 根骨架拼合
  exact EJRCFJD_W4_ROOT_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfinG hgraph
    hfanAug hdV hdW hstepU hvisitU hstepW hvisitW hkchUp hkchWp
    ⟨hdUU.1, hdUUb⟩ ⟨hdWU.1, hdWUb⟩ ⟨hdUW.1, hdUWb⟩ ⟨hdWW.1, hdWWb⟩
    hsplitU hsplitW

-- ===== merged block: lane D (续135 M1 合并, 编排者) =====


/-! ## EJRCFJD chain dw-D-kch — the KCHMAMG slots (`hkchU`/`hkchW`) of
`EJRCFJD_W4_ASSEMBLY_p35` (lane `ejrcfjd-dw-D-kch-w1`, 2026-10-28)

供出装配定理 `EJRCFJD_W4_ASSEMBLY_p35` 的两只 kch 槽。槽体是去 `∃e` 形的
`W4AsmKchSlot_p35`（轴显式）；本车道以 **∃-形**交付（`∃ eU, W4AsmKchSlot_p35
… eU`）——轴由 `KCHMAMG_thm_p35` 的平面-循环包选出，槽内自洽；F 车道取向件
以同一 `e` 陈述 hsgn 即可与装配一键对接（`obtain ⟨eU, hkchU⟩ := …` 后把
`eU`/`hkchU` 喂装配）。

装配式四参（w4splice DELIVERY §5 缺口 D）：
`KCHMAMG_thm_p35 (localFanLA1ofP3Slice_p35 hlf hparam.1)
  (w4pEE2OfSlice_p35 hsub hparam hfin) hplane hint`。前两参在本车道内由接口
前提（U 面：`HS`/`hHS`/`hfanAug`/`hdV`/`hstepU`/`hvisitU`；W 面经换序桥）
沿 `FACE_CYCLE_PARAM_p35` → `w4rSliceHypermap_p35` →
`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` 管线真证重建（与装配体 U/W 半扇
逐字同款）；KCHMAMG 结论体与槽体逐字同形（`hint ∧ ∃A … ∃e …`），把 `e`
从 `A`-存在式里提出来即槽——纯重打包，零几何。

**诚实残余（每槽两条 premise，根前提不可导）**：
- `hplane`：`∃ P, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ vPrime_p3 V fv ⊆ P`
  （切片顶点集落过 0 平面）；
- `hint`：`∀ z ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv z = Real.pi`。

**hplane 路 (ii) 验证结论（本波正式产物 `dwDhplaneOfCircular_p35` /
`dwDhplaneOfDartCross_p35`）**：对**原扇** (V, E, FF) 用
`VPLANE_OF_CIRCULAR_p35` / `VPLANE_OF_DART_CROSS_p35` 得 `P ⊇ V`，切片
顶点集 `vPrime_p3 V fv ⊆ V` 逐字收窄——确无鸡生蛋；但前提缺口 = 原扇
`hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2` 与 `Circular V E`（或 dart 交叉
见证）。两者都不在根前提面：`ConvexLocalFan` 的扇图允许额外弦（二邻居
计数不在 `FAN`/`ConvexLocalFan` 合取支内，二邻居计数在栈内只在切片载体
与 KCHMAMG/KOMWBWC 世界成立），`Circular` 的楔内开交叉见证同为根外几何
——故切片 hplane 以 premise 承入。`hint` 同理：`w4pHintOfOZSlice_p35`
首参即**切片** `ConvexLocalFan`（= 骨架结论本身，鸡生蛋），OZ 见证束须在
切片扇世界收集，亦以 premise 承入。零 sorry；两残余的根级供出定尺见
DELIVERY（后续路线：原扇 KCHMAMG 实例 + 内点 ρ/ι 迁移，或 3 元 azim_cycle
kit 之后在切片扇世界上 OZQVSFF 链）。 -/

/-- **路 (ii) 条件件（Circular 槽形）**：原扇二邻居计数 + `Circular V E`
⟹ 过 0 平面 `P ⊇ V`（`VPLANE_OF_CIRCULAR_p35`）；切片顶点集
`vPrime_p3 V fv ⊆ V` 逐字收窄，即 `KCHMAMG_thm_p35` 的 `hplane` 槽在切片
载体上的逐字形。原扇前提缺口（`hEE2`/`Circular`）见块头注。 -/
theorem dwDhplaneOfCircular_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hconv : ConvexLocalFan V E FF)
    (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2) (hcirc : Circular V E)
    (fv : Set (V3 × V3)) :
    ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ vPrime_p3 V fv ⊆ P := by
  obtain ⟨P, hP, h0P, hsubV⟩ := VPLANE_OF_CIRCULAR_p35 hconv hEE2 hcirc
  refine ⟨P, hP, h0P, ?_⟩
  intro z hz
  exact hsubV hz.1

/-- **路 (ii) 条件件（dart 交叉形）**：`VPLANE_OF_DART_CROSS_p35` 的切片
hplane 收窄版（HOL `LOFA_V_SUBSET_AFF_HULL` 逐字前提面：面 dart + 楔内
开交叉 + `u ∈ V`）。原扇前提缺口（`hEE2` + 交叉见证）见块头注。 -/
theorem dwDhplaneOfDartCross_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hconv : ConvexLocalFan V E FF)
    (hEE2 : ∀ x ∈ V, (EE_p3 x E).ncard = 2) {a b u : V3}
    (hd : (a, b) ∈ FF) (hu : u ∈ V)
    (hcross : ¬(affGt ({(0:V3)} : Set V3) ({a, b} : Set V3) ∩
      affLt ({(0:V3)} : Set V3) ({u} : Set V3) = ∅))
    (fv : Set (V3 × V3)) :
    ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧ vPrime_p3 V fv ⊆ P := by
  obtain ⟨P, hP, h0P, hsubV⟩ := VPLANE_OF_DART_CROSS_p35 hconv hEE2 hd hu hcross
  refine ⟨P, hP, h0P, ?_⟩
  intro z hz
  exact hsubV hz.1

/-- **kch 槽 U 面（∃e 形）**：接口前提下重建切片供给链（与装配体 U 半扇
逐字同款：`FACE_CYCLE_PARAM_p35` → `w4rSliceHypermap_p35` →
`HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35` → `localFanLA1ofP3Slice_p35` +
`w4pEE2OfSlice_p35`），`KCHMAMG_thm_p35` 结论体（`hint ∧ ∃A … ∃e …`）
逐字对齐槽体 `W4AsmKchSlot_p35`，轴 `e` 提升为槽的存在量。
残余前提 `hplaneU`/`hintU`（根级供出定尺见块头注/DELIVERY）。 -/
theorem dwDkchSlotU_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hplaneU : ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧
      vPrime_p3 V (HS.face (v, rhoNode1 FF v)) ⊆ P)
    (hintU : ∀ z ∈ vPrime_p3 V (HS.face (v, rhoNode1 FF v)),
      interiorAngle1 (0:V3) (HS.face (v, rhoNode1 FF v)) z = Real.pi) :
    ∃ eU : V3, W4AsmKchSlot_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) eU := by
  -- 切片供给链（装配体 U 半扇逐字）
  have hVE : ⋃₀ (E ∪ {{v, w}}) ⊆ V := hfanAug.1
  have hfinG : (dartsOfHyp_p3 (E ∪ {{v, w}}) V).Finite :=
    dartsOfHyp_finite_p35 hVE hfanAug.2.2.1.1
  have hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}}) := hfanAug.2.1
  have hsubU : HS.face (v, rhoNode1 FF v) ⊆ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    fvSubsetDarts_p35 HS hHS hdV
  have hparamU : faceCycleParam_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) :=
    FACE_CYCLE_PARAM_p35 hgraph HS hHS hdV hstepU hvisitU
  obtain ⟨HS'U, hHS'U⟩ := w4rSliceHypermap_p35 HS hHS hdV hVE hparamU hfinG
  have hselfU : (v, rhoNode1 FF v) ∈ HS.face (v, rhoNode1 FF v) := ⟨0, rfl⟩
  have hlfU := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraph HS hHS hfanAug hdV
    hstepU hvisitU HS'U hHS'U (param_dart_slice_p35 hparamU hselfU)
  have hfanLU : Kepler.Text.LocalFan (vPrime_p3 V (HS.face (v, rhoNode1 FF v)))
      (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
      (HS.face (v, rhoNode1 FF v)) :=
    localFanLA1ofP3Slice_p35 hlfU hparamU.1
  have hEE2U : ∀ u ∈ vPrime_p3 V (HS.face (v, rhoNode1 FF v)),
      (EE_p3 u (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))).ncard
        = 2 :=
    w4pEE2OfSlice_p35 hsubU hparamU
      (fvFinite_p35 (V := V) (E := E ∪ {{v, w}}) HS (v, rhoNode1 FF v))
  -- KCHMAMG 总装：结论体 = 槽体（hint ∧ ∃A … ∃e …）；轴提出即槽
  obtain ⟨-, A, ⟨u0, v0, w0, hncA, hAdef⟩, h0A, hsubA, e, hperp, hcy, hq⟩ :=
    KCHMAMG_thm_p35 hfanLU hEE2U hplaneU hintU
  exact ⟨e, hintU, A, ⟨u0, v0, w0, hncA, hAdef⟩, h0A, hsubA, hperp, hcy, hq⟩

/-- **kch 槽 W 面（∃e 形）**：U 面的换序对称件——`hHS`/`hfanAug`/`hdW`
承装配签名的 `E ∪ {{v, w}}` 序（与装配体 W 半扇同款换序桥
`Set.pair_comm`），`hstepW`/`hvisitW` 承 `E ∪ {{w, v}}` 序；残余前提
`hplaneW`/`hintW` 同 U 面。 -/
theorem dwDkchSlotW_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    (hplaneW : ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧
      vPrime_p3 V (HS.face (w, rhoNode1 FF w)) ⊆ P)
    (hintW : ∀ z ∈ vPrime_p3 V (HS.face (w, rhoNode1 FF w)),
      interiorAngle1 (0:V3) (HS.face (w, rhoNode1 FF w)) z = Real.pi) :
    ∃ eW : V3, W4AsmKchSlot_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) eW := by
  -- 换序桥（装配体 W 半扇逐字）
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hHSw : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [hAugW]; exact hHS
  have hgraphW : Kepler.Text.Fan.Graph (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hfanAug.2.1
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hfanAug.1
  have hfinGW : (dartsOfHyp_p3 (E ∪ {{w, v}}) V).Finite :=
    dartsOfHyp_finite_p35 hVEW hfanAug.2.2.1.1
  have hfanAugW : Kepler.Text.Fan.FAN 0 V (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hfanAug
  have hdWw : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact hdW
  -- 切片供给链（装配体 W 半扇逐字）
  have hsubW : HS.face (w, rhoNode1 FF w) ⊆ dartsOfHyp_p3 (E ∪ {{w, v}}) V :=
    fvSubsetDarts_p35 HS hHSw hdWw
  have hparamW : faceCycleParam_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) :=
    FACE_CYCLE_PARAM_p35 hgraphW HS hHSw hdWw hstepW hvisitW
  obtain ⟨HS'W, hHS'W⟩ := w4rSliceHypermap_p35 HS hHSw hdWw hVEW hparamW hfinGW
  have hselfW : (w, rhoNode1 FF w) ∈ HS.face (w, rhoNode1 FF w) := ⟨0, rfl⟩
  have hlfW := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraphW HS hHSw hfanAugW hdWw
    hstepW hvisitW HS'W hHS'W (param_dart_slice_p35 hparamW hselfW)
  have hfanLW : Kepler.Text.LocalFan (vPrime_p3 V (HS.face (w, rhoNode1 FF w)))
      (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
      (HS.face (w, rhoNode1 FF w)) :=
    localFanLA1ofP3Slice_p35 hlfW hparamW.1
  have hEE2W : ∀ u ∈ vPrime_p3 V (HS.face (w, rhoNode1 FF w)),
      (EE_p3 u (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))).ncard
        = 2 :=
    w4pEE2OfSlice_p35 hsubW hparamW
      (fvFinite_p35 (V := V) (E := E ∪ {{w, v}}) HS (w, rhoNode1 FF w))
  -- KCHMAMG 总装：结论体 = 槽体（hint ∧ ∃A … ∃e …）；轴提出即槽
  obtain ⟨-, A, ⟨u0, v0, w0, hncA, hAdef⟩, h0A, hsubA, e, hperp, hcy, hq⟩ :=
    KCHMAMG_thm_p35 hfanLW hEE2W hplaneW hintW
  exact ⟨e, hintW, A, ⟨u0, v0, w0, hncA, hAdef⟩, h0A, hsubA, hperp, hcy, hq⟩

/-- **kch 槽双面合装（装配对接形）**：U/W 两槽一次供出——`obtain
⟨eU, eW, hkchU, hkchW⟩ := dwDkchPair_p35 …` 后，`eU eW hkchU hkchW` 逐字
喂 `EJRCFJD_W4_ASSEMBLY_p35`（F 车道 hsgn 以同轴 `eU`/`eW` 定型）。 -/
theorem dwDkchPair_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    (hplaneU : ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧
      vPrime_p3 V (HS.face (v, rhoNode1 FF v)) ⊆ P)
    (hintU : ∀ z ∈ vPrime_p3 V (HS.face (v, rhoNode1 FF v)),
      interiorAngle1 (0:V3) (HS.face (v, rhoNode1 FF v)) z = Real.pi)
    (hplaneW : ∃ P : Set V3, kchPlane_p35 P ∧ (0:V3) ∈ P ∧
      vPrime_p3 V (HS.face (w, rhoNode1 FF w)) ⊆ P)
    (hintW : ∀ z ∈ vPrime_p3 V (HS.face (w, rhoNode1 FF w)),
      interiorAngle1 (0:V3) (HS.face (w, rhoNode1 FF w)) z = Real.pi) :
    ∃ eU eW : V3,
      W4AsmKchSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) eU ∧
      W4AsmKchSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) eW := by
  obtain ⟨eU, hU⟩ := dwDkchSlotU_p35 V E FF v w HS hHS hfanAug hdV hstepU
    hvisitU hplaneU hintU
  obtain ⟨eW, hW⟩ := dwDkchSlotW_p35 V E FF v w HS hHS hfanAug hdW hstepW
    hvisitW hplaneW hintW
  exact ⟨eU, eW, hU, hW⟩

-- ===== merged block: lane F (续135 M1 合并, 编排者) =====


/-! ## 车道 `ejrcfjd-dw-F-split-sgn-w1`（2026-10-28）：hsgn 四支经 KCHMAMG
产出面导出 + F 槽（`W4RootSplitSlot_p35`）sector-placement 残差归约

1. **hsgn**：装配定理 `EJRCFJD_W4_ASSEMBLY_p35` 的四支取向前提
   `hsgnUU/hsgnWU/hsgnUW/hsgnWW` 不是独立输入——在 KCHMAMG 产出面（kch 槽，
   轴 `e` 显式）+ 面 dart 载体 + 面上 `fst` 单射 + 窗口槽处可导出：
   `hq` 给 `azim 0 e d.1 (rhoNode1 fv d.1) < π`，`fst` 单射把 `rhoNode1 fv d.1`
   定值为 `d.2`、把 `d.2` 经窗口轨道首步 `ρ 1 ∈ vPrime` 送入切片载体；
   `kchS0NeZeroOfPlane_p35` 排除 s0 = 0，`kchCrossDotSmulSin_p35` 把三重积
   渲染成 `c • sin(azim)`（c ≥ 0），sin ≠ 0 + azim ∈ [0, π) ⟹ azim ∈ (0, π)
   ⟹ sin > 0 ⟹ 三重积 > 0。四支在
   `EJRCFJD_W4_ASSEMBLY_SGNFREE_p35`（装配签名去 `hsgn`×4，其余逐字）处
   实例化收口。
   （与 s0mirror 反例不冲突：反例的翻转 dart 第二坐标在环向「后方」，
   不是面 dart；面 dart 处 succ 由面成员 + 单射锁定。）
2. **F**：split 槽 `W4RootSplitSlot_p35 V E E' fv dU dW` 归约为逐 dart 的
   sector-placement 残差。闭掉的面：切片面上 dart 尾点的两元邻居形
   `EE_p3 p.1 (ePrime) = {p.2, c}`、`c ≠ p.2`（前驱 dart 存在 = ff 面上单射
   + 面有限满射；出/入边唯一 = `fst` 单射 + ff 单射）、以及原/增广载体在
   非对角点处的邻居一致（`{p.1, z} = {v, w}` 需 `p.1 ∈ {v, w}`）。剩余残差
   （`W4_SPLIT_RED_p35` 的 `hres`）= 每支非对角 dart 是原扇真 dart、首端
   避开对角端点、切片邻居集与增广载体邻居集一致——即 W3a sector-placement
   的根级供出，照实承入。装配级消费形 =
   `EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35`（`hsplitU/hsplitW` 换成双残差，
   其余逐字）。 -/

/-- **hsgn 槽导出件（四支 hsgnUU/hsgnWU/hsgnUW/hsgnWW 的公共参数化形）**：
kch 槽（KCHMAMG 产出面，轴 e 显式）+ 载体 + 面上 fst 单射 + 面成员 + 窗口槽
⟹ 取向前提 `0 < (e × d.1) ⬝ d.2`。 -/
theorem W4_SGN_OF_KCH_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {e : V3} {d : V3 × V3}
    (hkch : W4AsmKchSlot_p35 V E' fv e)
    (hVE : ⋃₀ E' ⊆ V)
    (hsub : fv ⊆ dartsOfHyp_p3 E' V)
    (hvisit : Set.InjOn Prod.fst fv)
    (hd : d ∈ fv)
    (hwin : W4AsmWindowSlot_p35 V E' fv d) :
    0 < (crossProduct (e : Fin 3 → ℝ) (d.1 : Fin 3 → ℝ)) ⬝ᵥ (d.2 : Fin 3 → ℝ) := by
  obtain ⟨-, A, -, -, hsubA, heperpA, hcy, hq⟩ := hkch
  obtain ⟨c₀, k, ρ, -, -, hk2, hr0, -, -, hv0, hb, -, -, -, -, hrV, hstep⟩ := hwin
  -- 面上出边唯一：rhoNode1 fv d.1 = d.2（ε-选择落在已有 fv-succ 上 + fst 单射）
  have heps : (d.1, rhoNode1 fv d.1) ∈ fv :=
    Classical.epsilon_spec (p := fun z => (d.1, z) ∈ fv) ⟨d.2, hd⟩
  have hrone : rhoNode1 fv d.1 = d.2 :=
    congrArg Prod.snd (hvisit heps hd rfl)
  -- 窗口轨道首步：(d.1, ρ 1) ∈ fv ⟹ d.2 = ρ 1 ∈ vPrime（hrV）
  have hstep01 : (d.1, ρ 1) ∈ fv := by
    have h01 := hstep 0 (by omega)
    rwa [hr0] at h01
  have hdeq : d.2 = ρ 1 := congrArg Prod.snd (hvisit hd hstep01 rfl)
  have hp2V : d.2 ∈ vPrime_p3 V fv := by rw [hdeq]; exact hrV 1 (by omega)
  have hv0V : d.1 ∈ vPrime_p3 V fv :=
    ⟨(dartsOfHyp_ends_V_p35 hVE (hsub hd)).1, d.2, hd⟩
  -- kch 面：azim 0 e d.1 d.2 < π
  have hlt : azim 0 e d.1 (rhoNode1 fv d.1) < Real.pi := (hq d.1 hv0V).2.2.2
  rw [hrone] at hlt
  -- p.2 ≠ 0（窗口非共线；w4AsmWindowPack 同款）
  have hb0 : d.2 ≠ 0 := by
    intro hz
    refine hb ?_
    rw [hz]
    show Collinear ℝ ({(0:V3), d.1, (0:V3)} : Set V3)
    refine Collinear.subset ?_ (collinear_pair ℝ (0:V3) d.1)
    intro q hq2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq2 ⊢
    tauto
  have heperp : ∀ x ∈ vPrime_p3 V fv,
      ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 :=
    fun x hx => heperpA x (hsubA hx)
  -- s0 ≠ 0（e ⊥ d.1、e ⊥ d.2 ∈ vPrime、cyclic ⟹ e ⬝ e ≠ 0）
  have hne0 := kchS0NeZeroOfPlane_p35 (V := V) (E' := E') (fv := fv) (p := d)
    (e := e) hv0 hb0 hb hv0V hp2V hcy heperp
  -- 渲染：s0 = c1 • sin(azim 0 e d.1 d.2)，c1 ≥ 0
  have hEdot := kchCyclicDotSelfPos_p35 hcy
  have hEnz : (e : V3) ≠ 0 := by
    intro hz
    rw [hz] at hEdot
    exact absurd (by rw [kchCoeZero_p35]; simp :
      ((0:V3) : Fin 3 → ℝ) ⬝ᵥ ((0:V3) : Fin 3 → ℝ) = 0) (ne_of_gt hEdot)
  have hncE : ¬ Collinear3 0 e d.1 := kchNotCollinear3_of_cyclicSet_p35 hcy hv0V
  obtain ⟨c1, hc1, hcid⟩ := kchCrossDotSmulSin_p35 e d.1 d.2 hEnz hncE
  have hsin : Real.sin (azim 0 e d.1 d.2) ≠ 0 := by
    intro hz
    apply hne0
    rw [hcid, hz, mul_zero]
  have ha0 : 0 ≤ azim 0 e d.1 d.2 := azim_nonneg 0 e d.1 d.2
  have hpos : 0 < azim 0 e d.1 d.2 := by
    rcases lt_or_eq_of_le ha0 with hh | hh
    · exact hh
    · exfalso
      apply hsin
      rw [← hh, Real.sin_zero]
  have hsinpos : 0 < Real.sin (azim 0 e d.1 d.2) :=
    Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hc1pos : 0 < c1 := by
    rcases lt_or_eq_of_le hc1 with hh | hh
    · exact hh
    · exfalso
      apply hne0
      rw [hcid, ← hh, zero_mul]
  rw [hcid]
  exact mul_pos hc1pos hsinpos

/-- **EJRCFJD W4 装配（hsgn 去前提形）**：装配签名逐字去四支 `hsgn`——
四支由 `W4_SGN_OF_KCH_p35` 经各自 kch 槽 + 面载体 + `hvisit` + 窗口槽真实
供出（hsgnUU/hsgnWU 对 `eU`/U 面，hsgnUW/hsgnWW 对 `eW`/W 面），其余槽位
与结论面逐字同 `EJRCFJD_W4_ASSEMBLY_p35`。 -/
theorem EJRCFJD_W4_ASSEMBLY_SGNFREE_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    (eU eW : V3)
    (hkchU : W4AsmKchSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) eU)
    (hkchW : W4AsmKchSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) eW)
    {dU dW dU' dW' : V3 × V3}
    (hdUU : dU ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU)
    (hdWU : dW ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dW)
    (hdUW : dU' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dU')
    (hdWW : dW' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dW')
    (hsplitU : W4RootSplitSlot_p35 V E (E ∪ {{v, w}}) FF
      (HS.face (v, rhoNode1 FF v)) dU dW)
    (hsplitW : W4RootSplitSlot_p35 V E (E ∪ {{w, v}}) FF
      (HS.face (w, rhoNode1 FF w)) dU' dW') :
    ∃ HSx : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HSx ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HSx.face (v, rhoNode1 FF v)))
        (HSx.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HSx.face (w, rhoNode1 FF w)))
        (HSx.face (w, rhoNode1 FF w)) := by
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hVE : ⋃₀ (E ∪ {{v, w}}) ⊆ V := hfanAug.1
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hVE
  have hsubU : HS.face (v, rhoNode1 FF v) ⊆ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    fvSubsetDarts_p35 HS hHS hdV
  have hsubW : HS.face (w, rhoNode1 FF w) ⊆ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact fvSubsetDarts_p35 HS hHS hdW
  -- 四支 hsgn：KCHMAMG 产出面真实导出
  have hsgnUU : 0 < (crossProduct (eU : Fin 3 → ℝ) (dU.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dU.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchU hVE hsubU hvisitU hdUU.1 hdUU.2
  have hsgnWU : 0 < (crossProduct (eU : Fin 3 → ℝ) (dW.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dW.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchU hVE hsubU hvisitU hdWU.1 hdWU.2
  have hsgnUW : 0 < (crossProduct (eW : Fin 3 → ℝ) (dU'.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dU'.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchW hVEW hsubW hvisitW hdUW.1 hdUW.2
  have hsgnWW : 0 < (crossProduct (eW : Fin 3 → ℝ) (dW'.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dW'.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchW hVEW hsubW hvisitW hdWW.1 hdWW.2
  exact EJRCFJD_W4_ASSEMBLY_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfanAug
    hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW
    hdUU hdWU hdUW hdWW hsgnUU hsgnWU hsgnUW hsgnWW hsplitU hsplitW

/-- **切片面 ff-前驱存在**：面 = ff-轨道，ff 在面上单射（载体 faceMap 的
单射分量）+ 面有限 ⟹ ff 在面上满射。 -/
private theorem w4fFacePred_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    {p : V3 × V3} (hp : p ∈ HS.face d) :
    ∃ q : V3 × V3, q ∈ HS.face d ∧ ffOfHyp_p3 0 V E' q = p := by
  have hmaps : Set.MapsTo (ffOfHyp_p3 0 V E') (HS.face d) (HS.face d) :=
    fun _ hq => fvStep_p35 HS hHS hq
  have hinj : Set.InjOn (ffOfHyp_p3 0 V E') (HS.face d) := by
    intro a _ha b _hb hab
    rw [← hHS.2.2.2] at hab
    exact HS.faceMap.injective hab
  have hncard : (HS.face d).ncard
      ≤ (ffOfHyp_p3 0 V E' '' (HS.face d)).ncard := by
    rw [InjOn.ncard_image hinj]
  have himg : ffOfHyp_p3 0 V E' '' (HS.face d) = HS.face d :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr hmaps) hncard
      (fvFinite_p35 (V := V) (E := E') HS d)
  have hp' : p ∈ ffOfHyp_p3 0 V E' '' (HS.face d) := by rw [himg]; exact hp
  obtain ⟨q, hq1, hq2⟩ := hp'
  exact ⟨q, hq1, hq2⟩

/-- **切片面上 dart 首端的两元邻居形（F 归约的闭掉面）**：对任意面 dart，
切片邻居集恰为 `{p.2, c}`、`c ≠ p.2`——前驱 dart（w4fFacePred_p35）经
`faceCycleParam` 的步进/两元合取，出边唯一由 `hvisit`、入边唯一由 ff 单射。 -/
private theorem w4fEESliceTwo_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d))
    (hvisit : Set.InjOn Prod.fst (HS.face d))
    {p : V3 × V3} (hp : p ∈ HS.face d) :
    ∃ c : V3, c ≠ p.2 ∧
      EE_p3 p.1 (ePrime_p3 E' (HS.face d)) = ({p.2, c} : Set V3) := by
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  have hfinj : Function.Injective (ffOfHyp_p3 0 V E') := by
    rw [← hHS.2.2.2]
    exact HS.faceMap.injective
  -- 前驱 dart q：ff q = p
  obtain ⟨q, hqf, hff⟩ := w4fFacePred_p35 HS hHS hp
  obtain ⟨cq, hffq, -⟩ := hparam.2.2.2 q hqf
  have hpq : (q.2, cq) = p := hffq.symm.trans hff
  have hq2 : q.2 = p.1 := congrArg Prod.fst hpq
  have hcq : cq = p.2 := congrArg Prod.snd hpq
  -- q 的步进合取：出边 (p.1, c) ∈ 面 ⟹ c = p.2（出边唯一）
  obtain ⟨c, hcne1, hstepc, -⟩ := hparam.2.2.1 q hqf
  rw [hq2] at hstepc
  have hcp2 : c = p.2 := congrArg Prod.snd (hvisit hstepc hp rfl)
  rw [hcp2] at hcne1
  refine ⟨q.1, hcne1, ?_⟩
  rw [sliceEE_char_p35 hsub hparam.1 p.1]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (hz | hz)
    · exact Or.inl (congrArg Prod.snd (hvisit hz hp rfl))
    · -- 入边唯一：两支 dart 步进到同一 fst 出边，ff 单射收口
      obtain ⟨c', hff', hmem'⟩ := hparam.2.2.2 (z, p.1) hz
      have hc' : c' = p.2 := congrArg Prod.snd (hvisit hmem' hp rfl)
      have hfcq : ffOfHyp_p3 0 V E' q = (p.1, cq) := by rw [hffq, hq2]
      have hfcz : ffOfHyp_p3 0 V E' (z, p.1) = (p.1, cq) := by
        rw [hff', hc', hcq]
      have heq : (z, p.1) = q := hfinj (hfcz.trans hfcq.symm)
      exact Or.inr (congrArg Prod.fst heq)
  · rintro (hz | hz)
    · exact Or.inl (by rw [hz]; exact hp)
    · exact Or.inr (by rw [hz]; rw [← hq2]; exact hqf)

/-- **F 槽归约件（split 槽 ⟸ sector-placement 残差）**：闭掉全部面循环
簿记（切片两元邻居形、原/增广载体在非对角点的邻居一致），剩余残差
`hres` = 每支非对角 dart 是原扇真 dart、首端避开对角端点、切片邻居集 =
增广载体邻居集（W3a sector-placement 的根级供出，逐 dart 形）。 -/
theorem W4_SPLIT_RED_p35 {V : Set V3} {E E' : Set (Set V3)}
    {FF : Set (V3 × V3)} {dU dW d : V3 × V3} {v w : V3}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    (hd : d ∈ dartsOfHyp_p3 E' V)
    (hparam : faceCycleParam_p35 V E' (HS.face d))
    (hvisit : Set.InjOn Prod.fst (HS.face d))
    (hres : ∀ p ∈ HS.face d, p = dU ∨ p = dW ∨
      p ∈ FF ∧ p.1 ∉ ({v, w} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 E' (HS.face d)) = EE_p3 p.1 (E ∪ {{v, w}})) :
    W4RootSplitSlot_p35 V E E' FF (HS.face d) dU dW := by
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  -- 原/增广载体在非对角点的邻居一致（{p.1, z} = {v, w} 需 p.1 ∈ {v, w}）
  have hEEplain : ∀ p ∈ HS.face d, p.1 ∉ ({v, w} : Set V3) →
      EE_p3 p.1 (E ∪ {{v, w}}) = EE_p3 p.1 E := by
    intro p hp hnw
    ext z
    simp only [EE_p3, Set.mem_setOf_eq]
    constructor
    · intro hz
      rcases hz with hz | hz
      · exact hz
      · exfalso
        have hz' : ({p.1, z} : Set V3) = {v, w} := Set.mem_singleton_iff.mp hz
        have hm : (p.1 : V3) ∈ ({p.1, z} : Set V3) :=
          Set.mem_insert_iff.mpr (Or.inl rfl)
        rw [hz'] at hm
        exact hnw hm
    · intro hz
      exact Set.mem_union_left _ hz
  intro p hp
  rcases hres p hp with h1 | h1 | ⟨hFF, hnw, hagr⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · obtain ⟨c0, hc0ne, hEEs⟩ := w4fEESliceTwo_p35 HS hHS hd hparam hvisit hp
    have hAgr1 : EE_p3 p.1 (E ∪ {{v, w}}) = ({p.2, c0} : Set V3) := by
      rw [← hagr]; exact hEEs
    have hAgr2 : EE_p3 p.1 (E ∪ {{v, w}}) = EE_p3 p.1 E := hEEplain p hp hnw
    refine Or.inr (Or.inr ⟨c0, hc0ne, hFF, ?_, ?_⟩)
    · rw [← hAgr2]; exact hAgr1
    · exact hEEs

/-- **EJRCFJD W4 装配（F 残差形）**：装配签名逐字去掉 `hsplitU/hsplitW` 槽
（并去 `hsgn`×4——由 `W4_SGN_OF_KCH_p35` 供出），换成双 sector-placement
残差 `hresU/hresW`，经 `W4_SPLIT_RED_p35` 真实重建 split 槽——F 槽的全部
剩余内容以此逐 dart 残差照实承入。 -/
theorem EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    (eU eW : V3)
    (hkchU : W4AsmKchSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) eU)
    (hkchW : W4AsmKchSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) eW)
    {dU dW dU' dW' : V3 × V3}
    (hdUU : dU ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU)
    (hdWU : dW ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dW)
    (hdUW : dU' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dU')
    (hdWW : dW' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dW')
    (hresU : ∀ p ∈ HS.face (v, rhoNode1 FF v), p = dU ∨ p = dW ∨
      p ∈ FF ∧ p.1 ∉ ({v, w} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
          = EE_p3 p.1 (E ∪ {{v, w}}))
    (hresW : ∀ p ∈ HS.face (w, rhoNode1 FF w), p = dU' ∨ p = dW' ∨
      p ∈ FF ∧ p.1 ∉ ({w, v} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
          = EE_p3 p.1 (E ∪ {{w, v}})) :
    ∃ HSx : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HSx ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HSx.face (v, rhoNode1 FF v)))
        (HSx.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HSx.face (w, rhoNode1 FF w)))
        (HSx.face (w, rhoNode1 FF w)) := by
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hHSw : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [hAugW]; exact hHS
  have hVE : ⋃₀ (E ∪ {{v, w}}) ⊆ V := hfanAug.1
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hVE
  have hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}}) := hfanAug.2.1
  have hgraphW : Kepler.Text.Fan.Graph (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hgraph
  have hdWw : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact hdW
  have hsubU : HS.face (v, rhoNode1 FF v) ⊆ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    fvSubsetDarts_p35 HS hHS hdV
  have hsubW : HS.face (w, rhoNode1 FF w) ⊆ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact fvSubsetDarts_p35 HS hHS hdW
  -- hsgn ×4（KCHMAMG 产出面导出）
  have hsgnUU' : 0 < (crossProduct (eU : Fin 3 → ℝ) (dU.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dU.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchU hVE hsubU hvisitU hdUU.1 hdUU.2
  have hsgnWU' : 0 < (crossProduct (eU : Fin 3 → ℝ) (dW.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dW.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchU hVE hsubU hvisitU hdWU.1 hdWU.2
  have hsgnUW' : 0 < (crossProduct (eW : Fin 3 → ℝ) (dU'.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dU'.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchW hVEW hsubW hvisitW hdUW.1 hdUW.2
  have hsgnWW' : 0 < (crossProduct (eW : Fin 3 → ℝ) (dW'.1 : Fin 3 → ℝ)) ⬝ᵥ
      (dW'.2 : Fin 3 → ℝ) :=
    W4_SGN_OF_KCH_p35 hkchW hVEW hsubW hvisitW hdWW.1 hdWW.2
  -- F 槽：残差重建
  have hparamU : faceCycleParam_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) :=
    FACE_CYCLE_PARAM_p35 hgraph HS hHS hdV hstepU hvisitU
  have hparamW : faceCycleParam_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) :=
    FACE_CYCLE_PARAM_p35 hgraphW HS hHSw hdWw hstepW hvisitW
  have hsplitU : W4RootSplitSlot_p35 V E (E ∪ {{v, w}}) FF
      (HS.face (v, rhoNode1 FF v)) dU dW :=
    W4_SPLIT_RED_p35 (V := V) (E := E) (E' := E ∪ {{v, w}}) (FF := FF)
      (dU := dU) (dW := dW) (d := (v, rhoNode1 FF v)) (v := v) (w := w)
      HS hHS hdV hparamU hvisitU hresU
  have hsplitW : W4RootSplitSlot_p35 V E (E ∪ {{w, v}}) FF
      (HS.face (w, rhoNode1 FF w)) dU' dW' :=
    W4_SPLIT_RED_p35 (V := V) (E := E) (E' := E ∪ {{w, v}}) (FF := FF)
      (dU := dU') (dW := dW') (d := (w, rhoNode1 FF w)) (v := w) (w := v)
      HS hHSw hdWw hparamW hvisitW hresW
  exact EJRCFJD_W4_ASSEMBLY_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfanAug
    hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW
    hdUU hdWU hdUW hdWW hsgnUU' hsgnWU' hsgnUW' hsgnWW' hsplitU hsplitW


-- ===== merged block: lane B (续135 M1 合并, 编排者) =====

/-! ## dw-B-orbit-w1 (EJRCFJD 深水攻坚，车道 B「orbit」)：装配定理
`EJRCFJD_W4_ASSEMBLY_p35` 的四个轨道槽（hstepU/hvisitU/hstepW/hvisitW）
的封闭子件 + 诚实前沿。纯追加块，不改既有行（2026-10-31）。

槽位归约（本波核心结论）：
- **hstep（双面）**：`hstepSlotOfPred_p35` —— 面步不折 backtracking 归结为
  两个前提：(a) `h2` 增广邻域至少两元（非对角顶点由 `twoNbrOfUnio_p35`
  封闭供给：ConvexLocalFan 的 `azimInFan ≤ π` 合取 ⟹ FF-dart 尾两邻
  （`twoNbrOfDart_p35`，cardff-re 移植）+ Dih2k 联合恒等式 ⟹ FF 首坐标
  覆盖 ⋃₀ E（`fstCoverOfUnio_p35`））；(b) `hpred` 方位环前驱存在性
  ——**本车道前沿**（栈内只有 2-元/3-元表，无一般 ≥2 元 azimCycle 前驱件，
  HOL 亦为 chapter-2 体内的隐式步骤）。
- **hvisit（双面）**：`hvisitSlotOfParam_p35` —— HVISIT_HALF_CIRCLE_p35
  的窗口算术体（hvisitWindow_p35 消费形）在抽象层重闭合，hvisit 槽归结为
  「抽象窗口参数化供给」——即 scs 世界 `F_PRIME_EQ_F_vv_p35` 的抽象根对应物
  （HOL DETERMINE_FV，local_lemmas1.hl:2672；其供给链在抽象根被
  hEE2（gap E，不在本车道接口）与 hsub 楔几何 sector-placement（gap C/F）
  两头闸住）。
- **对角端点角点（诚实账）**：h2 在 v, w 处除「ρv ≠ w / ρw ≠ v」支外还有
  角点支 `ρv = w ∧ v ∉ ⋃₀ E`（此时 EE_p3 v E' = {w} 单元，hstepU 在基 dart
  处**假**——ff (v,w) = (w, c), c = w = p.1）；该角点的根级排除属于
  gap C/E 接口（hsub 楔几何 + PROVE_THE_SLICE_ASSUMPTION），非本车道预算。
零 sorry：前沿以**显式前提**进入封闭件，下游补供即可全槽闭合。 -/

/-! #### B4: the azimuth-cycle never-self lemma (pure) -/

set_option linter.unusedVariables false in
theorem azimCycleNeSelf_p35 {W : Set V3} {u p : V3} (hWf : W.Finite)
    (hpW : p ∈ W) (hy : ∃ y ∈ W, y ≠ p) : azimCycle_p3 W (0:V3) u p ≠ p := by
  have hsub : ¬(W ⊆ {p}) := by
    intro hcc
    obtain ⟨y, hyW, hyne⟩ := hy
    exact hyne (hcc hyW)
  rw [azimCycle_p3, if_neg hsub]
  intro hc
  have hSf : (W \ {p}).Finite := hWf.subset (fun x hx => hx.1)
  have hSne : (W \ {p}).Nonempty := by
    obtain ⟨y, hyW, hyne⟩ := hy
    exact ⟨y, hyW, hyne⟩
  obtain ⟨t₁, ht₁S, ht₁min⟩ := Set.exists_min_image (W \ {p})
    (fun x => azim (0:V3) u p x) hSf hSne
  have hTf : ((W \ {p}) ∩ {x | azim (0:V3) u p x = azim (0:V3) u p t₁}).Finite :=
    hSf.subset Set.inter_subset_left
  have hTne : ((W \ {p}) ∩ {x | azim (0:V3) u p x = azim (0:V3) u p t₁}).Nonempty :=
    ⟨t₁, ht₁S, rfl⟩
  obtain ⟨t, htT, htmin⟩ := Set.exists_min_image
    ((W \ {p}) ∩ {x | azim (0:V3) u p x = azim (0:V3) u p t₁})
    (fun x => ‖projection (x - (0:V3)) (u - (0:V3))‖) hTf hTne
  have htS : t ∈ W \ {p} := htT.1
  have htW : t ∈ W := htS.1
  have htne : t ≠ p := htS.2
  have htEq : azim (0:V3) u p t = azim (0:V3) u p t₁ := htT.2
  have hsat : ∃ z, z ≠ p ∧ z ∈ W ∧ ∀ q ∈ W, q ≠ p →
      azim (0:V3) u p z < azim (0:V3) u p q ∨
        azim (0:V3) u p z = azim (0:V3) u p q ∧
          ‖projection (z - (0:V3)) (u - (0:V3))‖ ≤
            ‖projection (q - (0:V3)) (u - (0:V3))‖ := by
    refine ⟨t, htne, htW, ?_⟩
    intro q hqW hqp
    have hqS : q ∈ (W \ {p}) := ⟨hqW, hqp⟩
    have hle : azim (0:V3) u p t ≤ azim (0:V3) u p q := by
      rw [htEq]
      exact ht₁min q hqS
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, htmin q ⟨hqS, heq.symm.trans htEq⟩⟩
  exact (Classical.epsilon_spec hsat).1 hc

/-! #### B1: two-neighbour supply at a face-dart tail
(ported from cardff-re-w1 `re_block.lean`, unchanged statement) -/

theorem fstCoverOfUnio_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hfanL : LocalFan V E FF) {u : V3} (hu : u ∈ ⋃₀ E) :
    ∃ d ∈ FF, d.1 = u := by
  obtain ⟨hF, x₀, hx₀d, hFF, hdih, -⟩ := hfanL
  obtain ⟨e, heE, hue⟩ := hu
  obtain ⟨hfin, hcard⟩ := hF.2.1 e heE
  have hcard2 : e.ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card e hfin]
    exact hcard
  obtain ⟨z, hze, hzu, heq⟩ := exists_other_p35 hfin hcard2 hue
  have hcoe : (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan (0:V3) V E hF)) : Set (V3 × V3)) = Fan.dart1OfFan V E :=
    hypermapOfFan_darts_p35 hF
  have hdm0 : (u, z) ∈ Fan.dart1OfFan V E := by
    show ({u, z} : Set V3) ∈ E
    rw [← heq]
    exact heE
  have hun := hdih.2.1 x₀ hx₀d
  have hdz2 : (u, z) ∈ FF ∪
      ((↑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan (0:V3) V E hF)) : V3 × V3 → V3 × V3) '' FF) := by
    rw [hFF, hun, hcoe]
    exact hdm0
  rcases hdz2 with hmem | ⟨y, hyFF, hyeq⟩
  · exact ⟨(u, z), hmem, rfl⟩
  · have hyd1 : y ∈ Fan.dart1OfFan V E := by
      rw [hFF] at hyFF
      have hyd := orbitMap_subset_of_permutesOn
          (@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b)
            (Fan.hypermapOfFan (0:V3) V E hF)) hx₀d hyFF
      rw [hcoe] at hyd
      exact hyd
    rw [hypermapOfFan_node_apply_p35 hF y, if_pos hyd1] at hyeq
    have hy1 : y.1 = u := congrArg Prod.fst hyeq
    exact ⟨y, hyFF, hy1⟩

/-! #### B3: two-neighbour supply at every original-edge vertex (closed) -/

theorem twoNbrOfUnio_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hfan : ConvexLocalFan V E FF) {u : V3}
    (hu : u ∈ ⋃₀ E) : 1 < (EE_p3 u E).ncard := by
  obtain ⟨hL, hconv⟩ := hfan
  obtain ⟨d, hdFF, hdu⟩ := fstCoverOfUnio_p35 hL hu
  have h2 := twoNbrOfDart_p35 hconv hdFF
  rwa [hdu] at h2

/-! #### B8: augmented-neighbour finiteness (closed) -/

theorem eeFiniteOfAugFan_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hVf : V.Finite) (u : V3) : (EE_p3 u E').Finite := by
  have hsub : (EE_p3 u E') ⊆ V := by
    intro z hz
    refine hVE ⟨({u, z} : Set V3), ?_, Set.mem_insert_of_mem u rfl⟩
    show ({u, z} : Set V3) ∈ E'
    exact hz
  exact hVf.subset hsub

/-! #### B5: face darts of the carrier face have nonempty neighbour set
(closed; fixed-point propagation through the face permutation) -/

theorem faceDartEEne_p35 {V : Set V3} {E' : Set (Set V3)}
    (hgraph : Kepler.Text.Fan.Graph E')
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (hdEE : EE_p3 d.2 E' ≠ ∅) {p : V3 × V3} (hp : p ∈ HS.face d) :
    EE_p3 p.2 E' ≠ ∅ := by
  intro hEEp
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  obtain ⟨k, hk⟩ := hp
  have hpd : p ∈ dartsOfHyp_p3 E' V := hsub ⟨k, hk⟩
  have hpd2 := hpd
  rcases hpd with hord | hself
  · have hm : p.1 ∈ EE_p3 p.2 E' := by
      show ({p.2, p.1} : Set V3) ∈ E'
      rw [pairSwap_p35 p.2 p.1]
      exact hord
    rw [hEEp] at hm
    simp at hm
  · -- p is a self-pair dart (p.1 = p.2 with empty neighbour set): ff fixes p
    exfalso
    obtain ⟨hp12, -, hpEE⟩ := hself
    have hffx : ffOfHyp_p3 0 V E' p = p := by
      rw [ffOfHyp_p3, if_pos hpd2, ← hp12, hpEE, ivsAzimCycle_p3, if_pos rfl]
      have hp' : p = (p.1, p.2) := rfl
      rw [hp', hp12]
    have hffp : ((HS.faceMap : V3 × V3 → V3 × V3)) p = p := by
      rw [show (HS.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E' from hHS.2.2.2]
      exact hffx
    have hA : (HS.faceMap ^ (k + 1)) d = HS.faceMap ((HS.faceMap ^ k) d) := by
      rw [kchPermPowIterate_p35, kchPermPowIterate_p35, Function.iterate_succ_apply']
    have hB : (HS.faceMap ^ (k + 1)) d
        = (HS.faceMap ^ k) ((HS.faceMap : V3 × V3 → V3 × V3) d) := by
      rw [kchPermPowIterate_p35, kchPermPowIterate_p35, Function.iterate_succ_apply]
    have hcomm : HS.faceMap ((HS.faceMap ^ k) d)
        = (HS.faceMap ^ k) ((HS.faceMap : V3 × V3 → V3 × V3) d) := by
      rw [← hA, hB]
    rw [hk, hffp] at hcomm
    have hinj := Equiv.injective (HS.faceMap ^ k)
    have hdd : d = HS.faceMap d := hinj (hk.trans hcomm)
    -- ff d = d forces d.1 = d.2 (singleton-edge or self-pair dart) — both die
    have hdd12 : d.2 = d.1 := by
      have hfd : ffOfHyp_p3 0 V E' d = d := by
        rw [← hHS.2.2.2]
        exact hdd.symm
      rw [ffOfHyp_p3, if_pos hd] at hfd
      exact congrArg Prod.fst hfd
    rcases hd with hdord | hdself
    · have hsingle : ({d.1, d.2} : Set V3) = ({d.1} : Set V3) := by
        rw [hdd12]
        simp
      obtain ⟨hfin, hcard⟩ := hgraph ({d.1, d.2} : Set V3) hdord
      have hcard2 : ({d.1, d.2} : Set V3).ncard = 2 := by
        rw [Set.ncard_eq_toFinset_card ({d.1, d.2} : Set V3) hfin]
        exact hcard
      rw [hsingle] at hcard2
      simp at hcard2
    · exact hdEE (by rw [hdd12]; exact hdself.2.2)

/-! #### B6 (hstep slot, conditional): the no-backtracking face step -/

theorem hstepSlotOfPred_p35 {V : Set V3} {E' : Set (Set V3)}
    (hgraph : Kepler.Text.Fan.Graph E')
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (hdEE : EE_p3 d.2 E' ≠ ∅)
    (hfin : ∀ u ∈ ⋃₀ E', (EE_p3 u E').Finite)
    (h2 : ∀ u ∈ ⋃₀ E', ∀ z ∈ EE_p3 u E', ∃ y ∈ EE_p3 u E', y ≠ z)
    (hpred : ∀ u ∈ ⋃₀ E', ∀ z ∈ EE_p3 u E',
      ∃ x ∈ EE_p3 u E', azimCycle_p3 (EE_p3 u E') (0:V3) u x = z) :
    ∀ p ∈ HS.face d, ∃ c : V3, ffOfHyp_p3 0 V E' p = (p.2, c) ∧ c ≠ p.1 := by
  intro p hp
  have hEEne := faceDartEEne_p35 hgraph HS hHS hd hdEE hp
  have hsub : HS.face d ⊆ dartsOfHyp_p3 E' V := fvSubsetDarts_p35 HS hHS hd
  have hpdart : p ∈ dartsOfHyp_p3 E' V := hsub hp
  have hpdart2 := hpdart
  rcases hpdart with hord | hself
  · have hu : p.2 ∈ ⋃₀ E' :=
      ⟨({p.1, p.2} : Set V3), hord, Set.mem_insert_of_mem p.1 rfl⟩
    have hp1W : p.1 ∈ EE_p3 p.2 E' := by
      show ({p.2, p.1} : Set V3) ∈ E'
      rw [pairSwap_p35 p.2 p.1]
      exact hord
    have hWf := hfin p.2 hu
    rw [ffOfHyp_p3, if_pos hpdart2]
    refine ⟨ivsAzimCycle_p3 (EE_p3 p.2 E') (0:V3) p.2 p.1, rfl, ?_⟩
    have hne : ¬(EE_p3 p.2 E' = ∅) := hEEne
    have hc := Classical.epsilon_spec (hpred p.2 hu p.1 hp1W)
    rw [ivsAzimCycle_p3, if_neg hne]
    intro hce
    rw [hce] at hc
    exact azimCycleNeSelf_p35 hWf hc.1 (h2 p.2 hu p.1 hc.1) hc.2
  · obtain ⟨hp12, -, hpEE⟩ := hself
    rw [hp12] at hpEE
    exact absurd hpEE hEEne

/-! #### B7 (hvisit slot, conditional): node-visit injectivity from the
window parametrization -/

set_option linter.unusedVariables false in
theorem hvisitSlotOfParam_p35 {V : Set V3} {E' : Set (Set V3)}
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V)
    (k k' : ℕ) (hk0 : 0 < k) (hk'0 : 0 < k') (hlt : k' < k)
    (vv : ℕ → V3) (r : ℕ)
    (hper : Periodic vv k)
    (hinj : ∀ i j : ℕ, i < k → j < k → i ≠ j → vv i ≠ vv j)
    (hF : (Set.range fun i : ℕ => (vv (i % k' + r), vv ((i + 1) % k' + r)))
      = HS.face d) :
    Set.InjOn Prod.fst (HS.face d) := by
  rw [← hF]
  intro d₁ hd₁ d₂ hd₂ hfst
  obtain ⟨i, rfl⟩ := hd₁
  obtain ⟨j, rfl⟩ := hd₂
  have hf1 : vv (i % k' + r) = vv (j % k' + r) := hfst
  have h11 := hvisitWindow_p35 hk0 hk'0 hlt hper hinj r hf1
  have h11' : (i + 1) % k' = (j + 1) % k' := by
    have ht : (i % k' + 1) % k' = (j % k' + 1) % k' :=
      congrArg (fun t => (t + 1) % k') h11
    have key1 : (i + 1) % k' = (i % k' + 1) % k' := by rw [Nat.mod_add_mod]
    have key2 : (j + 1) % k' = (j % k' + 1) % k' := by rw [Nat.mod_add_mod]
    rw [key1, key2]
    exact ht
  have h12 : vv ((i + 1) % k' + r) = vv ((j + 1) % k' + r) :=
    congrArg (fun t => vv (t + r)) h11'
  show (vv (i % k' + r), vv ((i + 1) % k' + r))
      = (vv (j % k' + r), vv ((j + 1) % k' + r))
  rw [h11, h12]

-- ===== merged block: lane A2 (续135 M1 合并, 编排者) =====

end Kepler.Text
