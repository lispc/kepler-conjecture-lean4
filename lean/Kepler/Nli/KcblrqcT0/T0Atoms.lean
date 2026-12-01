import Kepler.Text.TameLp

/-!
  Kepler/Nli/KcblrqcT0/T0Atoms — `kc-t0-atoms-w1`（2026-12-01）。

  `NliKcblrqcSplit` 切片②的三条 T0 原子（r=0 行 (0,3)/(1,3)/(2,2)）真证：
  `nliKcblrqcR0_0_3` / `nliKcblrqcR0_1_3` / `nliKcblrqcR0_2_2`（陈述与
  `NliKcblrqcSplit.lean` 冻结行逐字节一致，接线由该文件 `:= sorry` 换指向本模块）。

  路线 = HOL `KCBLRQC.vhl` `taup_lo`（:377）/`tauq_lo`（:390）的 Lean 重建。
  关键结构差：HOL `type_of_node` 是抽象三元组，需 `NODE_TYPE_lemma` 化为
  dart 级基数；Lean 折算的 `typeOfNode`（TameLp/Part01.lean:367-371）**按定义**
  就是三张 meet-node 面集的 `Set.ncard` 三元组，故假设
  `typeOfNode H d = (p, q, 0)` 直接给出「q 张四边形面、r=0 无 exceptional 面」，
  无需 NODE_TYPE_lemma（该件在库 Part01:909，本模块不消费）。

  不等式核（`core_le`）：
  - 每张四边形面 `0.206 ≤ tauVEF_p2`（`ineq_tau4_tauVEF_std`，Part02:4567，
    消费 `hmain.1 = JEJTVGB_std_concl`）⟹ `0.206 * q ≤ Σ quad 面`；
  - 每张三角形面 `0 ≤ tauVEF_p2`（`ineq_tau3_tauVEF_std`，Part01:2071，
    消费 `hmain.2.1 = JEJTVGB_std3_concl`）；
  - exceptional 情形由 r=0（ncard = 0 ⟹ 空集）排除：面 card ≥ 3 由
    `CARD_FACE_GE_3_TL`（Part01:2578）+ `SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL`
    （Part01:654，消费 `hc.2.2.2.2.2.1`）给出，故 card = 3 ∨ card = 4 ∨
    card ≥ 5，末支与 r=0 矛盾；
  - `setSum` 单调（子集 + 逐点非负）合成 `0.206 * q ≤ Σ face-meeting`；
  - 数值：`bTame 0 3 = 0.618 = 0.206·3`、`bTame 1 3 = 0.618`、
    `bTame 2 2 = 0.412 = 0.206·2`（bTame 表 Part01:385）。

  零新增 axiom/sorry/admit/native_decide；两枚通用 setSum 有限和引理为
  `Set.Finite.toFinset` + `Finset.sum_le_sum` 直证（有限性仿
  TameCorrFloor `finiteSetOfFaceMeetingNode`，本模块 import 面 = TameLp
  同源，不引入该模块）。
-/

namespace Kepler.Nli.KcblrqcT0

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ### 通用 setSum 有限和引理 -/

/-- 有限集逐点下界 ⟹ `c * ncard ≤ setSum`（HOL `SUM_BOUND_GEN` 的下界形）。 -/
theorem setSum_ge_const_mul {α : Type*} {s : Set α} {f : α → ℝ} (c : ℝ)
    (hs : s.Finite) (h : ∀ x ∈ s, c ≤ f x) : c * s.ncard ≤ setSum s f := by
  rw [setSum, dif_pos hs, Set.ncard_eq_toFinset_card s hs]
  have h1 : ∑ x ∈ hs.toFinset, (c : ℝ) ≤ ∑ x ∈ hs.toFinset, f x :=
    Finset.sum_le_sum fun x hx => h x ((Set.Finite.mem_toFinset hs).mp hx)
  have h2 : ∑ x ∈ hs.toFinset, (c : ℝ) = c * hs.toFinset.card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rwa [h2] at h1

/-- 子集 + 逐点非负 ⟹ `setSum` 单调。 -/
theorem setSum_le_setSum_of_subset {α : Type*} {s t : Set α} {f : α → ℝ}
    (hsub : t ⊆ s) (hs : s.Finite) (h : ∀ x ∈ s, 0 ≤ f x) : setSum t f ≤ setSum s f := by
  have ht : t.Finite := hs.subset hsub
  rw [setSum, dif_pos ht, setSum, dif_pos hs]
  have hst : ht.toFinset ⊆ hs.toFinset := fun x hx =>
    (Set.Finite.mem_toFinset hs).mpr (hsub ((Set.Finite.mem_toFinset ht).mp hx))
  refine Finset.sum_le_sum_of_subset_of_nonneg hst fun x hx _ => h x
    ((Set.Finite.mem_toFinset hs).mp hx)

/-! ### T0 核 -/

/-- meet-node 面集有限（⊆ faceSet；仿 TameCorrFloor `finiteSetOfFaceMeetingNode`，
HOL `FINITE_set_of_face_meeting_node` WMLNYMD.hl:1005）。 -/
private theorem faceMeeting_finite {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfFaceMeetingNode H d).Finite := by
  refine H.faceSet_finite.subset fun F hF => ?_
  simp only [setOfFaceMeetingNode, Set.mem_setOf_eq] at hF
  obtain ⟨y, hy, rfl, -⟩ := hF
  simp only [Hypermap.faceSet, setOfOrbits, Set.mem_setOf_eq]
  exact ⟨y, hy, rfl⟩

/-- T0 核：`q` 张四边形面、`r=0` 时 `0.206 * q ≤ Σ face-meeting tauVEF_p2`。
路线 = HOL `tauq_lo`+`taup_lo`（KCBLRQC.vhl:390/:377）合成的 r=0 下界。 -/
private theorem core_le (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) (q : ℕ)
    (hq : (setOfQuadrilateralsMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d).ncard = q)
    (hr : (setOfExceptionalMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d).ncard = 0) :
    (0.206:ℝ) * q ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
  set H := hypermapOfFanTl V (ESTD V) hfan with hHdef
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  -- face 轨道 ≥ 3（CARD_FACE_GE_3_TL 装配，消费 surrounded 合取项）
  have hcard3 : ∀ z ∈ H.darts, 3 ≤ (H.face z).ncard := fun z hz =>
    CARD_FACE_GE_3_TL hfan (dartsTl_mem hz)
      (fun v hv => SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hc.2.2.2.2.2.1 v hv))
  have hfinFS : (setOfFaceMeetingNode H d).Finite := faceMeeting_finite H d
  -- 例外面集 ⊆ face-meeting 面集（有限性传递 + 供 ncard 反证）
  have hexcsub : setOfExceptionalMeetingNode H d ⊆ setOfFaceMeetingNode H d := by
    intro G hG
    simp only [setOfExceptionalMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq] at hG ⊢
    obtain ⟨z, hz, rfl, -, hzn⟩ := hG
    exact ⟨z, hz, rfl, hzn⟩
  have hexcfin : (setOfExceptionalMeetingNode H d).Finite := hfinFS.subset hexcsub
  -- 每张 face-meeting 面的 tauVEF 非负（三角面 tau3；四边形面 tau4；≥5 与 r=0 矛盾）
  have hnonneg : ∀ F ∈ setOfFaceMeetingNode H d, 0 ≤ tauVEF_p2 V (ESTD V) F := by
    intro F hF
    simp only [setOfFaceMeetingNode, Set.mem_setOf_eq] at hF
    obtain ⟨y, hy, rfl, hyn⟩ := hF
    by_cases hc3 : (H.face y).ncard = 3
    · exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y (Set.mem_setOf_eq.mpr ⟨hy, hc3⟩)
    by_cases hc4 : (H.face y).ncard = 4
    · exact le_trans (by norm_num) (ineq_tau4_tauVEF_std V hlpfan hmain.1 y
        (Set.mem_setOf_eq.mpr ⟨hy, hc4⟩))
    · have h3 := hcard3 y hy
      have h5 : 5 ≤ (H.face y).ncard := by omega
      have hexc : (setOfExceptionalMeetingNode H d).Nonempty :=
        ⟨H.face y, y, hy, rfl, h5, hyn⟩
      have hnc : 0 < (setOfExceptionalMeetingNode H d).ncard := (Set.ncard_pos hexcfin).mpr hexc
      omega
  -- 四边形面逐点 0.206 下界 + ncard = q
  have hquadsub : setOfQuadrilateralsMeetingNode H d ⊆ setOfFaceMeetingNode H d := by
    intro F hF
    simp only [setOfQuadrilateralsMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq] at hF ⊢
    obtain ⟨y, hy, rfl, -, hyn⟩ := hF
    exact ⟨y, hy, rfl, hyn⟩
  have hquad0 : (0.206:ℝ) * (setOfQuadrilateralsMeetingNode H d).ncard
      ≤ setSum (setOfQuadrilateralsMeetingNode H d)
      (fun f => tauVEF_p2 V (ESTD V) f) := by
    refine setSum_ge_const_mul 0.206 (hfinFS.subset hquadsub) fun F hF => ?_
    simp only [setOfQuadrilateralsMeetingNode, Set.mem_setOf_eq] at hF
    obtain ⟨y, hy, rfl, hc4, -⟩ := hF
    exact ineq_tau4_tauVEF_std V hlpfan hmain.1 y (Set.mem_setOf_eq.mpr ⟨hy, hc4⟩)
  rw [hq] at hquad0
  exact le_trans hquad0 (setSum_le_setSum_of_subset hquadsub hfinFS hnonneg)

/-! ### 三条 T0 原子（陈述 = NliKcblrqcSplit 冻结行逐字节转录） -/

/-- 切片② r=0 行 (0,3)：bTame 0 3 ≤ Σ face-meeting tauVEF_p2。
机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_0_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (0, 3, 0) →
      bTame 0 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d _hd htype
  simp only [typeOfNode, Prod.mk.injEq] at htype
  obtain ⟨_hp, hq, hr⟩ := htype
  calc bTame 0 3 = (0.206:ℝ) * 3 := by norm_num [bTame]
    _ ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := core_le V hfan hc hmain d 3 hq hr

/-- 切片② r=0 行 (1,3)：bTame 1 3 ≤ Σ face-meeting tauVEF_p2。
机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_1_3 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (1, 3, 0) →
      bTame 1 3 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d _hd htype
  simp only [typeOfNode, Prod.mk.injEq] at htype
  obtain ⟨_hp, hq, hr⟩ := htype
  calc bTame 1 3 = (0.206:ℝ) * 3 := by norm_num [bTame]
    _ ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := core_le V hfan hc hmain d 3 hq hr

/-- 切片② r=0 行 (2,2)：bTame 2 2 ≤ Σ face-meeting tauVEF_p2。
机器 ineq 对位 UNRESOLVED（LP 共享池，RECON §8）。 -/
theorem nliKcblrqcR0_2_2 :
  ∀ (hmain : lp_main_estimate) (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V → ∀ d ∈ dartOfFan V (ESTD V),
      typeOfNode (hypermapOfFanTl V (ESTD V) hfan) d = (2, 2, 0) →
      bTame 2 2 ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := by
  intro hmain V hfan hc d _hd htype
  simp only [typeOfNode, Prod.mk.injEq] at htype
  obtain ⟨_hp, hq, hr⟩ := htype
  calc bTame 2 2 = (0.206:ℝ) * 2 := by norm_num [bTame]
    _ ≤ setSum (setOfFaceMeetingNode (hypermapOfFanTl V (ESTD V) hfan) d)
        (fun f => tauVEF_p2 V (ESTD V) f) := core_le V hfan hc hmain d 2 hq hr

end Kepler.Nli.KcblrqcT0
