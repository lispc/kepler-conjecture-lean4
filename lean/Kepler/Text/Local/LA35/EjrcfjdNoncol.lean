/-
Kepler.Text.Local.LA35.EjrcfjdNoncol — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdAugNowrap

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## dw-B2-pred-w1 (EJRCFJD 深水攻坚，车道 B2「F1 方位环前驱存在性」)：纯追加块

B-DELIVERY §3 F1 逐字陈述（`azimCyclePred_p35`，无一般位置前提）在本波被
**机器证伪**（`b2AzimCyclePredFalse_p35`：取 `u₀ ≠ 0` 的右手 ON 标架 `e = f1,
ax = f3`，`W = {-e, e, 2e}`、`z = -e`——`e` 与 `2e` 同射线（正实数倍方位 0），
自 z 看两竞争者方位均 π 且投影范数 1 ≤ 2 打平，三点的 ε-值都钉死 ≠ -e，
前驱不存在）。交付改为：
- 修正纯引理 `b2AzimCyclePredInj_p35`：加 `Set.InjOn (azim 0 u z) W`（方位-自-z
  单射 / 无同射线对）前提后逐字闭出同形结论；
- 机器反例 `b2AzimCyclePredFalse_p35`（诚实账：F1 槽的精确定尺）；
- 辅件 `b2AzimSmulZero_p35`（正倍点方位 0）、`b2AzimSmulPi_p35`（负倍点方位 π）。
消费形：`hstepSlotOfPred_p35` 的 `hpred` 槽（B6，第 6609-6610 行）期望
`∀ u ∈ ⋃₀ E', ∀ z ∈ EE_p3 u E', ∃ x ∈ EE_p3 u E', azimCycle_p3 (EE_p3 u E') (0:V3) u x = z`；
装配时以 `b2AzimCyclePredInj_p35` 供给（W := EE_p3 u E'，四前提 hfin/hzW/h2/hinj
中前三者即 B8 + 槽形 h2，`hinj` 需下游从 fan 几何排出同射线对——sphere 半径
钉死 + 正倍点引理，gap C/E 接口，见 DELIVERY 注记）。零 sorry。 -/

/-- T2: 负实数倍的方位角为 π（轴锥开段跨轴线钉 π）。 -/
theorem b2AzimSmulPi_p35 {u y : V3} (c : ℝ) (hc : c < 0)
    (hcol : ¬ Collinear3 (0:V3) u y) : azim (0:V3) u y (c • y) = Real.pi := by
  have hcz : c ≠ 0 := ne_of_lt hc
  have hu0 : u ≠ (0:V3) := fun he => hcol (collinear3_of_eq he)
  have hcolc : ¬ Collinear3 (0:V3) u (c • y) := by
    intro hcol2
    obtain ⟨t, ht⟩ := (collinear3_iff_smul hu0).mp hcol2
    rw [sub_zero, sub_zero] at ht
    have hy' : y = (t / c) • u := by
      have h2 := congrArg (fun v : V3 => (c⁻¹ :ℝ) • v) ht
      rw [inv_smul_smul₀ hcz, smul_smul] at h2
      rw [show (c:ℝ)⁻¹ * t = t / c from by field_simp] at h2
      exact h2
    refine hcol ((collinear3_iff_smul hu0).mpr ⟨t / c, by rw [sub_zero, sub_zero, hy']⟩)
  exact ozAzmPi_p35 (v := u) (w := y) (u := c • y) (z := (0:V3)) hu0 hcol hcolc
    (-c) 1 0 (by linarith) one_pos
    (by rw [one_smul, ← add_smul, neg_add_cancel, zero_smul])
    (by rw [sub_zero, sub_zero, zero_smul])

/-- T1: 正实数倍的方位角为零（AZIM_EQ_0 射线关系）。 -/
theorem b2AzimSmulZero_p35 {u y : V3} (c : ℝ) (hc : 0 < c)
    (hcol : ¬ Collinear3 (0:V3) u y) : azim (0:V3) u y (c • y) = 0 := by
  have hcz : c ≠ 0 := ne_of_gt hc
  have hu0 : u ≠ (0:V3) := fun he => hcol (collinear3_of_eq he)
  have hy0 : y ≠ (0:V3) := fun h0 => hcol (collinear3_pair_left h0)
  have hcolc : ¬ Collinear3 (0:V3) u (c • y) := by
    intro hcol2
    obtain ⟨t, ht⟩ := (collinear3_iff_smul hu0).mp hcol2
    rw [sub_zero, sub_zero] at ht
    have hy' : y = (t / c) • u := by
      have h2 := congrArg (fun v : V3 => (c⁻¹ :ℝ) • v) ht
      rw [inv_smul_smul₀ hcz, smul_smul] at h2
      rw [show (c:ℝ)⁻¹ * t = t / c from by field_simp] at h2
      exact h2
    refine hcol ((collinear3_iff_smul hu0).mpr ⟨t / c, by rw [sub_zero, sub_zero, hy']⟩)
  rw [azim_eq_zero_iff hcol hcolc]
  rw [affGt_pair_iff (v0 := (0:V3)) (v1 := u) (x := c • y) (y := y)
    (Ne.symm hu0) (by
      intro hh
      rcases smul_eq_zero.mp hh with h | h
      · exact absurd h hc.ne'
      · exact hy0 h) (by
      intro hh
      refine hcol ((collinear3_iff_smul hu0).mpr ⟨c⁻¹, ?_⟩)
      rw [sub_zero, sub_zero, ← hh, smul_smul, inv_mul_cancel₀ hcz, one_smul])]
  refine ⟨c⁻¹, by positivity, ⟨0, ?_⟩⟩
  rw [sub_zero, sub_zero, sub_zero, zero_smul, add_zero, smul_smul,
    inv_mul_cancel₀ hcz, one_smul]

/-- b2 MAIN（前沿 F1 修正形）：方位环前驱存在性，加方位-自-z 单射（一般位置）前提。
无该前提的 B-DELIVERY 原陈述被 `b2AzimCyclePredFalse_p35` 机器证伪。 -/
theorem b2AzimCyclePredInj_p35 {W : Set V3} {u z : V3} (hWf : W.Finite) (hzW : z ∈ W)
    (h2 : ∃ y ∈ W, y ≠ z)
    (hinj : Set.InjOn (fun p => azim (0:V3) u z p) W) :
    ∃ x ∈ W, azimCycle_p3 W (0:V3) u x = z := by
  obtain ⟨y₀, hy₀W, hy₀ne⟩ := h2
  have hzz : azim (0:V3) u z z = 0 := azim_self (0:V3) u z
  have hu0 : u ≠ (0:V3) := by
    intro hu00
    have h0 : azim (0:V3) u z y₀ = 0 := by
      rw [hu00]
      unfold azim
      rw [if_pos (Or.inl (collinear3_of_eq (rfl : (0:V3) = (0:V3))))]
    exact hy₀ne (hinj hy₀W hzW (h0.trans hzz.symm))
  have hneq : ∀ p ∈ W, p ≠ z → azim (0:V3) u z p ≠ 0 := fun p hp pne heq =>
    pne (hinj hp hzW (heq.trans hzz.symm))
  have hncz : ¬ Collinear3 (0:V3) u z := by
    intro hcol
    have h0 : azim (0:V3) u z y₀ = 0 := by
      unfold azim
      rw [if_pos (Or.inl hcol)]
    exact hy₀ne (hinj hy₀W hzW (h0.trans hzz.symm))
  have hncp : ∀ p ∈ W, p ≠ z → ¬ Collinear3 (0:V3) u p := fun p hp pne hcol =>
    hneq p hp pne (by unfold azim; rw [if_pos (Or.inr hcol)])
  have hSf : (W \ {z}).Finite := hWf.subset (fun x hx => hx.1)
  have hSne : (W \ {z}).Nonempty := ⟨y₀, hy₀W, hy₀ne⟩
  obtain ⟨x, hxS, hxmax⟩ := Set.exists_max_image (W \ {z})
    (fun p => azim (0:V3) u z p) hSf hSne
  have hdom : ∀ q ∈ (W \ {z}), q ≠ x → azim (0:V3) u x z < azim (0:V3) u x q := by
    intro q hqS hqx
    have hqW : q ∈ W := hqS.1
    have hqz : q ≠ z := hqS.2
    have hle : azim (0:V3) u z q ≤ azim (0:V3) u z x := hxmax q hqS
    have hne : azim (0:V3) u z q ≠ azim (0:V3) u z x := by
      intro he
      exact hqx (hinj hqW hxS.1 he)
    have hlt : azim (0:V3) u z q < azim (0:V3) u z x := lt_of_le_of_ne hle hne
    have hθq0 : 0 < azim (0:V3) u z q :=
      lt_of_le_of_ne (azim_nonneg (0:V3) u z q) (fun he => hneq q hqW hqz he.symm)
    have hncq : ¬ Collinear3 (0:V3) u q := hncp q hqW hqz
    have hncx : ¬ Collinear3 (0:V3) u x := hncp x hxS.1 hxS.2
    have hadd := azimAddTriple_p35 (x := (0:V3)) (v := u) (u := z) (w1 := q) (w2 := x)
      hu0 hncz hncq hncx hle
    have hqxne : azim (0:V3) u q x ≠ 0 := by
      intro he
      rw [he, add_zero] at hadd
      exact hlt.ne hadd.symm
    have hcomp1 : azim (0:V3) u x z = 2 * Real.pi - azim (0:V3) u z x := by
      rw [azim_compl hncz hncx, if_neg (hneq x hxS.1 hxS.2)]
    have hcomp2 : azim (0:V3) u x q = 2 * Real.pi - azim (0:V3) u q x := by
      rw [azim_compl hncq hncx, if_neg hqxne]
    rw [hcomp1, hcomp2, hadd]
    linarith
  refine ⟨x, hxS.1, ?_⟩
  have hsub : ¬ (W ⊆ {x}) := by
    intro hcc
    exact hxS.2 (Set.mem_singleton_iff.mpr
      (Set.mem_singleton_iff.mp (hcc hzW)).symm)
  rw [azimCycle_p3, if_neg hsub]
  have hφz : (fun t : V3 => t ≠ x ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ x →
      azim (0:V3) u x t < azim (0:V3) u x q ∨
        azim (0:V3) u x t = azim (0:V3) u x q ∧
          ‖projection (t - (0:V3)) (u - (0:V3))‖ ≤
            ‖projection (q - (0:V3)) (u - (0:V3))‖) z := by
    refine ⟨Ne.symm hxS.2, hzW, ?_⟩
    intro q hqW hqx
    rcases eq_or_ne q z with rfl | hqz
    · exact Or.inr ⟨rfl, le_refl _⟩
    · exact Or.inl (hdom q ⟨hqW, hqz⟩ hqx)
  have hex : ∃ t, (fun t : V3 => t ≠ x ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ x →
      azim (0:V3) u x t < azim (0:V3) u x q ∨
        azim (0:V3) u x t = azim (0:V3) u x q ∧
          ‖projection (t - (0:V3)) (u - (0:V3))‖ ≤
            ‖projection (q - (0:V3)) (u - (0:V3))‖) t := ⟨z, hφz⟩
  have huniq : ∀ t, (fun t : V3 => t ≠ x ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ x →
      azim (0:V3) u x t < azim (0:V3) u x q ∨
        azim (0:V3) u x t = azim (0:V3) u x q ∧
          ‖projection (t - (0:V3)) (u - (0:V3))‖ ≤
            ‖projection (q - (0:V3)) (u - (0:V3))‖) t → t = z := by
    intro t ht
    rcases eq_or_ne t z with rfl | htz
    · rfl
    · exfalso
      obtain ⟨htx, htW, hball⟩ := ht
      rcases hball z hzW (Ne.symm hxS.2) with hq | ⟨heq1, -⟩
      · have h1 := hdom t ⟨htW, htz⟩ htx
        linarith
      · have h1 := hdom t ⟨htW, htz⟩ htx
        rw [heq1] at h1
        exact lt_irrefl _ h1
  exact huniq _ (Classical.epsilon_spec hex)

/-- b2 反例：B-DELIVERY §3 F1 逐字陈述为假。取 `u₀ ≠ 0` 的右手 ON 标架
`e = f1, ax = f3`，`W = {-e, e, 2e}`、`z = -e`：e 与 2e 同射线（方位 0），
自 z 看两竞争者方位均 π 且范数 1 ≤ 2 打平 ⟹ 三点的 ε-值都钉死 ≠ -e。 -/
theorem b2AzimCyclePredFalse_p35 :
    ¬ ∀ (W : Set V3) (u z : V3), W.Finite → z ∈ W → (∃ y ∈ W, y ≠ z) →
      ∃ x ∈ W, azimCycle_p3 W (0:V3) u x = z := by
  intro Hex
  obtain ⟨u₀, hu₀n⟩ : ∃ u : V3, u ≠ 0 :=
    ⟨EuclideanSpace.single (0:Fin 3) (1:ℝ), by
      intro h
      have h1 := congrArg (fun v : V3 => (WithLp.ofLp v : Fin 3 → ℝ) 0) h
      simp [EuclideanSpace.single] at h1⟩
  obtain ⟨e, e2, ax, hon, halign⟩ := exists_on3_eq_smul u₀ hu₀n
  obtain ⟨h11, h22, h33, h12, h13, h23, -⟩ := hon
  have hax0 : ax ≠ (0:V3) := by
    intro h0
    rw [h0, smul_zero] at halign
    exact hu₀n halign
  have he0 : e ≠ (0:V3) := by
    intro h0
    rw [h0] at h11
    simp [dotProduct] at h11
  have hncE : ¬ Collinear3 (0:V3) ax e := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hax0).mp hcol
    rw [sub_zero, sub_zero] at hc
    have hd : e ⬝ᵥ ax = c * (ax ⬝ᵥ ax) := by
      rw [hc, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
    rw [h13, h33] at hd
    norm_num at hd
    rw [← hd, zero_smul] at hc
    exact he0 hc
  have hncT : ∀ t : ℝ, t ≠ 0 → ¬ Collinear3 (0:V3) ax (t • e) := by
    intro t ht hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hax0).mp hcol
    rw [sub_zero, sub_zero] at hc
    have hd : (t • e) ⬝ᵥ ax = c * (ax ⬝ᵥ ax) := by
      rw [hc, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
    rw [WithLp.ofLp_smul, smul_dotProduct, h13, h33, smul_eq_mul] at hd
    norm_num at hd
    rw [← hd, zero_smul] at hc
    rcases smul_eq_zero.mp hc with h | h
    · exact ht h
    · exact he0 h
  have hp1 : e ⬝ᵥ e = (1:ℝ) := h11
  have hz1 : (((-1:ℝ) • e) ⬝ᵥ e) = (-1:ℝ) := by
    rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hp1]
    norm_num
  have hp21 : (((2:ℝ) • e) ⬝ᵥ e) = 2 := by
    rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hp1]
    norm_num
  have hne_zp1 : (-1:ℝ) • e ≠ e := by
    intro hh
    rw [hh] at hz1
    rw [hp1] at hz1
    linarith
  have hne_p21 : (2:ℝ) • e ≠ e := by
    intro hh
    rw [hh] at hp21
    rw [hp1] at hp21
    linarith
  have hne_zp2 : (-1:ℝ) • e ≠ (2:ℝ) • e := by
    intro hh
    have h3 := congrArg (fun v : V3 => v ⬝ᵥ e) hh
    rw [hz1, hp21] at h3
    linarith
  -- 方位值：同射线 0（T1），反射线 π（T2）
  have ha12 : azim (0:V3) ax e ((2:ℝ) • e) = 0 := b2AzimSmulZero_p35 2 two_pos hncE
  have ha21 : azim (0:V3) ax ((2:ℝ) • e) e = 0 := by
    have h := b2AzimSmulZero_p35 (y := (2:ℝ) • e) (1 / 2) (by norm_num)
      (hncT 2 two_ne_zero)
    rwa [show ((1:ℝ) / 2) • (2:ℝ) • e = e from by rw [smul_smul]; norm_num] at h
  have haz1 : azim (0:V3) ax e ((-1:ℝ) • e) = Real.pi :=
    b2AzimSmulPi_p35 (-1) (by linarith) hncE
  have haz2 : azim (0:V3) ax ((2:ℝ) • e) ((-1:ℝ) • e) = Real.pi := by
    have h := b2AzimSmulPi_p35 (y := (2:ℝ) • e) (-1 / 2) (by norm_num)
      (hncT 2 two_ne_zero)
    rwa [show ((-1:ℝ) / 2) • (2:ℝ) • e = (-1:ℝ) • e from by rw [smul_smul]; norm_num] at h
  have haz3 : azim (0:V3) ax ((-1:ℝ) • e) ((2:ℝ) • e) = Real.pi := by
    have h := b2AzimSmulPi_p35 (y := (-1:ℝ) • e) (-2) (by linarith)
      (hncT (-1) (by norm_num))
    rwa [show ((-2:ℝ) • ((-1:ℝ) • e)) = (2:ℝ) • e from by rw [smul_smul]; norm_num] at h
  have haz4 : azim (0:V3) ax ((-1:ℝ) • e) e = Real.pi := by
    have h := b2AzimSmulPi_p35 (y := (-1:ℝ) • e) (-1) (by linarith)
      (hncT (-1) (by norm_num))
    rwa [show ((-1:ℝ) • ((-1:ℝ) • e)) = e
      from by rw [smul_smul, show ((-1:ℝ) * (-1:ℝ)) = 1 from by norm_num, one_smul]] at h
  -- 范数事实
  have hpe : ‖e‖ = (1:ℝ) := by
    have h2e : ‖e‖ ^ 2 = (1:ℝ) := by rw [norm_sq_eq_dot]; exact hp1
    have hnn : 0 ≤ ‖e‖ := norm_nonneg _
    rcases sq_eq_one_iff.mp h2e with h | h
    · exact h
    · linarith
  have hp1n : ‖projection (e - (0:V3)) (ax - (0:V3))‖ ≤
      ‖projection ((2:ℝ) • e - (0:V3)) (ax - (0:V3))‖ := by
    have hproj1 : projection (e - (0:V3)) (ax - (0:V3)) = e := by
      rw [projection, sub_zero, sub_zero, h13, h33]
      norm_num [sub_zero, zero_smul]
    have hproj2 : projection ((2:ℝ) • e - (0:V3)) (ax - (0:V3)) = (2:ℝ) • e := by
      rw [projection, sub_zero, sub_zero, WithLp.ofLp_smul, smul_dotProduct, h13, h33]
      norm_num [sub_zero, zero_smul]
    rw [hproj1, hproj2, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hpe]
    norm_num
  -- 集合与成员
  set W : Set V3 := {(-1:ℝ) • e, e, (2:ℝ) • e} with hWdef
  have hWfin : W.Finite := by
    rw [hWdef]
    exact Set.Finite.insert ((-1:ℝ) • e)
      (Set.Finite.insert e (Set.finite_singleton ((2:ℝ) • e)))
  have hz₀W : (-1:ℝ) • e ∈ W := by rw [hWdef]; simp
  have heW : e ∈ W := by rw [hWdef]; simp
  have hp2W : (2:ℝ) • e ∈ W := by rw [hWdef]; simp
  have hWmem : ∀ v ∈ W, v = (-1:ℝ) • e ∨ v = e ∨ v = (2:ℝ) • e := by
    intro v hv
    rw [hWdef] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    tauto
  have hWsub : ∀ p ∈ W, ¬ (W ⊆ {p}) := by
    intro p hp hcc
    have h1 : (-1:ℝ) • e ∈ {p} := hcc hz₀W
    have h2 : e ∈ {p} := hcc heW
    rw [Set.mem_singleton_iff] at h1 h2
    exact hne_zp1 (h1.trans h2.symm)
  obtain ⟨x, hxW, hxval⟩ := Hex W ax ((-1:ℝ) • e) hWfin hz₀W
    ⟨e, heW, Ne.symm hne_zp1⟩
  rcases hWmem x hxW with hx0 | hx1 | hx2
  · -- x = z₀：ε-谓词首合取 t ≠ x 杀灭 value = z₀；witness = e
    rw [hx0] at hxval
    have heq1 : (Classical.epsilon (fun t : V3 => t ≠ (-1:ℝ) • e ∧ t ∈ W ∧
        ∀ q ∈ W, q ≠ (-1:ℝ) • e →
        azim (0:V3) ax ((-1:ℝ) • e) t < azim (0:V3) ax ((-1:ℝ) • e) q ∨
          azim (0:V3) ax ((-1:ℝ) • e) t = azim (0:V3) ax ((-1:ℝ) • e) q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖)) = (-1:ℝ) • e := by
      have h1 : azimCycle_p3 W (0:V3) ax ((-1:ℝ) • e)
          = Classical.epsilon (fun t : V3 => t ≠ (-1:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W,
              q ≠ (-1:ℝ) • e →
              azim (0:V3) ax ((-1:ℝ) • e) t < azim (0:V3) ax ((-1:ℝ) • e) q ∨
                azim (0:V3) ax ((-1:ℝ) • e) t = azim (0:V3) ax ((-1:ℝ) • e) q ∧
                  ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                    ‖projection (q - (0:V3)) (ax - (0:V3))‖) := by
        show (if W ⊆ {(-1:ℝ) • e} then ((-1:ℝ) • e) else
          (Classical.epsilon (fun t : V3 => t ≠ (-1:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W,
            q ≠ (-1:ℝ) • e →
            azim (0:V3) ax ((-1:ℝ) • e) t < azim (0:V3) ax ((-1:ℝ) • e) q ∨
              azim (0:V3) ax ((-1:ℝ) • e) t = azim (0:V3) ax ((-1:ℝ) • e) q ∧
                ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                  ‖projection (q - (0:V3)) (ax - (0:V3))‖)))
          = (Classical.epsilon (fun t : V3 => t ≠ (-1:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W,
            q ≠ (-1:ℝ) • e →
            azim (0:V3) ax ((-1:ℝ) • e) t < azim (0:V3) ax ((-1:ℝ) • e) q ∨
              azim (0:V3) ax ((-1:ℝ) • e) t = azim (0:V3) ax ((-1:ℝ) • e) q ∧
                ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                  ‖projection (q - (0:V3)) (ax - (0:V3))‖))
        exact if_neg (hWsub _ hz₀W)
      exact h1.symm.trans hxval
    have hφe : (fun t : V3 => t ≠ (-1:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ (-1:ℝ) • e →
        azim (0:V3) ax ((-1:ℝ) • e) t < azim (0:V3) ax ((-1:ℝ) • e) q ∨
          azim (0:V3) ax ((-1:ℝ) • e) t = azim (0:V3) ax ((-1:ℝ) • e) q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖) e := by
      refine ⟨Ne.symm hne_zp1, heW, ?_⟩
      intro q hqW hqx
      rcases hWmem q hqW with hq | hq | hq
      · exact absurd hq hqx
      · rw [hq]
        exact Or.inr ⟨rfl, le_refl _⟩
      · rw [hq]
        exact Or.inr ⟨by rw [haz4, haz3], hp1n⟩
    have hphi := Classical.epsilon_spec (show ∃ t, (fun t : V3 =>
        t ≠ (-1:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ (-1:ℝ) • e →
        azim (0:V3) ax ((-1:ℝ) • e) t < azim (0:V3) ax ((-1:ℝ) • e) q ∨
          azim (0:V3) ax ((-1:ℝ) • e) t = azim (0:V3) ax ((-1:ℝ) • e) q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖) t from ⟨e, hφe⟩)
    rw [heq1] at hphi
    exact hphi.1 rfl
  · -- x = e：witness = 2e；ε-值 z₀ 在 q := 2e 处违反方位支配
    rw [hx1] at hxval
    have heq1 : (Classical.epsilon (fun t : V3 => t ≠ e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ e →
        azim (0:V3) ax e t < azim (0:V3) ax e q ∨
          azim (0:V3) ax e t = azim (0:V3) ax e q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖)) = (-1:ℝ) • e := by
      have h1 : azimCycle_p3 W (0:V3) ax e
          = Classical.epsilon (fun t : V3 => t ≠ e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ e →
              azim (0:V3) ax e t < azim (0:V3) ax e q ∨
                azim (0:V3) ax e t = azim (0:V3) ax e q ∧
                  ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                    ‖projection (q - (0:V3)) (ax - (0:V3))‖) := by
        show (if W ⊆ {e} then e else
          (Classical.epsilon (fun t : V3 => t ≠ e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ e →
            azim (0:V3) ax e t < azim (0:V3) ax e q ∨
              azim (0:V3) ax e t = azim (0:V3) ax e q ∧
                ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                  ‖projection (q - (0:V3)) (ax - (0:V3))‖)))
          = (Classical.epsilon (fun t : V3 => t ≠ e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ e →
            azim (0:V3) ax e t < azim (0:V3) ax e q ∨
              azim (0:V3) ax e t = azim (0:V3) ax e q ∧
                ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                  ‖projection (q - (0:V3)) (ax - (0:V3))‖))
        exact if_neg (hWsub e heW)
      exact h1.symm.trans hxval
    have hwit : (fun t : V3 => t ≠ e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ e →
        azim (0:V3) ax e t < azim (0:V3) ax e q ∨
          azim (0:V3) ax e t = azim (0:V3) ax e q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖) ((2:ℝ) • e) := by
      refine ⟨hne_p21, hp2W, ?_⟩
      intro q hqW hqx
      rcases hWmem q hqW with hq | hq | hq
      · rw [hq]
        refine Or.inl ?_
        rw [ha12, haz1]
        linarith [Real.pi_pos]
      · exact absurd hq hqx
      · rw [hq]
        exact Or.inr ⟨rfl, le_refl _⟩
    have hphi := Classical.epsilon_spec (show ∃ t, (fun t : V3 =>
        t ≠ e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ e →
        azim (0:V3) ax e t < azim (0:V3) ax e q ∨
          azim (0:V3) ax e t = azim (0:V3) ax e q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖) t from ⟨(2:ℝ) • e, hwit⟩)
    rw [heq1] at hphi
    obtain ⟨-, -, hball⟩ := hphi
    rcases hball ((2:ℝ) • e) hp2W hne_p21 with hlt | ⟨heq2, -⟩
    · rw [haz1, ha12] at hlt
      linarith [Real.pi_pos]
    · rw [haz1, ha12] at heq2
      exact Real.pi_ne_zero heq2
  · -- x = 2e：witness = e；ε-值 z₀ 在 q := e 处违反方位支配
    rw [hx2] at hxval
    have heq1 : (Classical.epsilon (fun t : V3 => t ≠ (2:ℝ) • e ∧ t ∈ W ∧
        ∀ q ∈ W, q ≠ (2:ℝ) • e →
        azim (0:V3) ax ((2:ℝ) • e) t < azim (0:V3) ax ((2:ℝ) • e) q ∨
          azim (0:V3) ax ((2:ℝ) • e) t = azim (0:V3) ax ((2:ℝ) • e) q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖)) = (-1:ℝ) • e := by
      have h1 : azimCycle_p3 W (0:V3) ax ((2:ℝ) • e)
          = Classical.epsilon (fun t : V3 => t ≠ (2:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W,
              q ≠ (2:ℝ) • e →
              azim (0:V3) ax ((2:ℝ) • e) t < azim (0:V3) ax ((2:ℝ) • e) q ∨
                azim (0:V3) ax ((2:ℝ) • e) t = azim (0:V3) ax ((2:ℝ) • e) q ∧
                  ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                    ‖projection (q - (0:V3)) (ax - (0:V3))‖) := by
        show (if W ⊆ {(2:ℝ) • e} then ((2:ℝ) • e) else
          (Classical.epsilon (fun t : V3 => t ≠ (2:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W,
            q ≠ (2:ℝ) • e →
            azim (0:V3) ax ((2:ℝ) • e) t < azim (0:V3) ax ((2:ℝ) • e) q ∨
              azim (0:V3) ax ((2:ℝ) • e) t = azim (0:V3) ax ((2:ℝ) • e) q ∧
                ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                  ‖projection (q - (0:V3)) (ax - (0:V3))‖)))
          = (Classical.epsilon (fun t : V3 => t ≠ (2:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W,
            q ≠ (2:ℝ) • e →
            azim (0:V3) ax ((2:ℝ) • e) t < azim (0:V3) ax ((2:ℝ) • e) q ∨
              azim (0:V3) ax ((2:ℝ) • e) t = azim (0:V3) ax ((2:ℝ) • e) q ∧
                ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
                  ‖projection (q - (0:V3)) (ax - (0:V3))‖))
        exact if_neg (hWsub _ hp2W)
      exact h1.symm.trans hxval
    have hwit : (fun t : V3 => t ≠ (2:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ (2:ℝ) • e →
        azim (0:V3) ax ((2:ℝ) • e) t < azim (0:V3) ax ((2:ℝ) • e) q ∨
          azim (0:V3) ax ((2:ℝ) • e) t = azim (0:V3) ax ((2:ℝ) • e) q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖) e := by
      refine ⟨hne_p21.symm, heW, ?_⟩
      intro q hqW hqx
      rcases hWmem q hqW with hq | hq | hq
      · rw [hq]
        refine Or.inl ?_
        rw [ha21, haz2]
        linarith [Real.pi_pos]
      · rw [hq]
        exact Or.inr ⟨rfl, le_refl _⟩
      · exact absurd hq hqx
    have hphi := Classical.epsilon_spec (show ∃ t, (fun t : V3 =>
        t ≠ (2:ℝ) • e ∧ t ∈ W ∧ ∀ q ∈ W, q ≠ (2:ℝ) • e →
        azim (0:V3) ax ((2:ℝ) • e) t < azim (0:V3) ax ((2:ℝ) • e) q ∨
          azim (0:V3) ax ((2:ℝ) • e) t = azim (0:V3) ax ((2:ℝ) • e) q ∧
            ‖projection (t - (0:V3)) (ax - (0:V3))‖ ≤
              ‖projection (q - (0:V3)) (ax - (0:V3))‖) t from ⟨e, hwit⟩)
    rw [heq1] at hphi
    obtain ⟨-, -, hball⟩ := hphi
    rcases hball e heW hne_p21.symm with hlt | ⟨heq2, -⟩
    · rw [haz2, ha21] at hlt
      linarith [Real.pi_pos]
    · rw [haz2, ha21] at heq2
      exact Real.pi_ne_zero heq2


-- ===== merged block: lane FR (续137 M1c 合并, 编排者) =====

-- ===== merged block: lane FR (ejrcfjd-dw-FR-residue-w1, F 车道 split 槽逐 dart 残差, 2026-10-28) =====


-- refactor-c1a split marker: end of preamble, verbatim body follows

/-! ## dw-FR-residue-w1（EJRCFJD 深水攻坚，车道 FR）：F 车道 split 槽的
逐 dart 残差供出。纯追加块，不改既有行。

供给件（`W4_SPLIT_RED_p35` 的 `hres` 逐字形，U/W 双面）：
- `frSplitResidueOfCore_p35` — 抽象内核：`hfan : ConvexLocalFan` + `hEE2`
  （每顶点恰两邻）+ `hcore`（切片面 = 闭合 dart `(b, a)` ∪ ρ-轨道截段 +
  N = 首次命中 b 的下标）⟹ 面上每支 dart 是基 dart `(a, ρa)`、闭合 dart
  `(b, a)`，或「原扇真 dart + 首端避开对角端点 + 切片邻居集 = 增广载体
  邻居集」。
- `frSplitResidueU_p35` / `frSplitResidueW_p35` — U/W 面双例化（W 面经
  (v,w) ↔ (w,v) 换序；`hsub` 楔前提内核不需要——纯组合件）。
- `frSplitAsmCheck_p35` — 装配形核对：`EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35`
  全签名，`hresU/hresW` 槽由双残差逐字替换，`dU := (v, ρv)`、`dW := (w, v)`
  （W 面 `dU' := (w, ρw)`、`dW' := (v, w)`）。

数学（非切顶点 u 的两支）：u = ρ^[n] a（1 ≤ n < N）在原面上恰有两邻
`ρu`、`ιu`（`hEE2` + `lfVertKit_p35`）；两支 dart `(u, ρu)`、
`(ρ^[n-1] a, u)` 都在切片面内（hcore 窗形：n < N 且 n-1 < N，窗端点由
n ≥ 1 + 首命中排除；轨道中途折回 a 时该 dart 恰是基 dart，归第一支）⟹
`ePrime` 含 `{u, ρu}`、`{u, q.1}`；反向：面上触 u 的 dart 仅这两支（⊆ 向
由 `ePrime ⊆ E ∪ {{a,b}}` 与 u ∉ {a,b} 收口）⟹ 两邻居集相等。折回排除
（q.1 = ρu ⟹ ρ²u = u ⟹ V = {u, ρu} ⟹ ιu ∈ {u, ρu} 与 `lfVertKit_p35`
两相异矛盾）用 `kchOrbitMapV_p35`/`kchIterInV_p35`。 -/

set_option linter.unusedVariables false in
/-- **F 车道 split 残差·抽象内核**：面 `HS.face (a, ρa)` = 闭合 dart
`(b, a)` ∪ ρ-轨道截段（N = 首次命中 b 的下标）时，每支非对角 dart 供出
`W4_SPLIT_RED_p35` 的 hres 第三支。 -/
theorem frSplitResidueOfCore_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {HS : Hypermap (V3 × V3)} {a b : V3} (N : ℕ)
    (hfan : ConvexLocalFan V E FF) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hcore : HS.face (a, rhoNode1 FF a) = insert (b, a)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)} ∧
      (rhoNode1 FF)^[N] a = b ∧ ∀ n < N, (rhoNode1 FF)^[n] a ≠ b) :
    ∀ p ∈ HS.face (a, rhoNode1 FF a), p = (a, rhoNode1 FF a) ∨ p = (b, a) ∨
      p ∈ FF ∧ p.1 ∉ ({a, b} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a)))
          = EE_p3 p.1 (E ∪ {{a, b}}) := by
  obtain ⟨hfv, hNhit, hNmin⟩ := hcore
  have hfanL : LocalFan V E FF := hfan.1
  have hiterV : ∀ m : ℕ, (rhoNode1 FF)^[m] a ∈ V := kchIterInV_p35 hfanL hEE2 ha
  have horbmem : ∀ n < N, ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)
      ∈ HS.face (a, rhoNode1 FF a) := by
    intro n hn
    rw [hfv]
    refine Set.mem_insert_of_mem _ ?_
    simp only [Set.mem_setOf_eq]
    exact ⟨n, hn, rfl⟩
  -- ρ² 折回致 V 两元，与 lfVertKit_p35 的前驱事实矛盾
  have hVtwo : ∀ u : V3, u ∈ V → (rhoNode1 FF) ((rhoNode1 FF) u) = u → False := by
    intro u hu h2
    have horbU : orbitF_p3 (rhoNode1 FF) u = V := kchOrbitMapV_p35 hfanL hEE2 u hu
    have hfix : ∀ k : ℕ, (rhoNode1 FF)^[2 * k] u = u := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hrw : 2 * (k + 1) = 2 + 2 * k := by ring
        rw [hrw, Function.iterate_add_apply, ih]
        exact h2
    have hVsu : V = {u, rhoNode1 FF u} := by
      rw [← horbU]
      ext y
      simp only [orbitF_p3, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, rfl⟩
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · left
          have hk2 : m = 2 * k := by omega
          rw [hk2]
          exact hfix k
        · right
          have hk2 : m = 2 * k + 1 := by omega
          rw [hk2, Function.iterate_succ_apply' (rhoNode1 FF) (2 * k) u, hfix k]
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hiv : ivsRhoNode1 FF u ∈ V := (lfVertKit_p35 hfanL hEE2 hu).2.2.2.1
    rw [hVsu, Set.mem_insert_iff, Set.mem_singleton_iff] at hiv
    rcases hiv with h | h
    · exfalso
      have hrio := (lfVertKit_p35 hfanL hEE2 hu).2.2.1
      rw [h] at hrio
      have h1 : (EE_p3 u E).ncard = 1 := by
        rw [(lfVertKit_p35 hfanL hEE2 hu).2.2.2.2.1, hrio, h]
        simp
      have hc := hEE2 u hu
      rw [h1] at hc
      omega
    · exact absurd h.symm (lfVertKit_p35 hfanL hEE2 hu).2.2.2.2.2
  -- 内核：面上触 u 的两支 dart + hEE2 ⟹ 邻居集相等
  have hKey : ∀ u : V3, u ∈ V → u ∉ ({a, b} : Set V3) → ∀ p q : V3 × V3,
      p = (u, rhoNode1 FF u) → p ∈ FF → p ∈ HS.face (a, rhoNode1 FF a) →
      q.2 = u → q ∈ FF → q ∈ HS.face (a, rhoNode1 FF a) →
      EE_p3 u (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a)))
        = EE_p3 u (E ∪ {{a, b}}) := by
    intro u hu hne p q hpu hpFF hpfv hq2 hqFF hqfv
    have hkit := lfVertKit_p35 hfanL hEE2 hu
    have hEEp : EE_p3 u (E ∪ {{a, b}}) = EE_p3 u E := by
      ext z
      simp only [EE_p3, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (hz | hz)
        · exact hz
        · exfalso
          refine hne ?_
          have hm : (u : V3) ∈ ({u, z} : Set V3) := by simp
          rw [hz] at hm
          exact hm
      · exact fun hz => Or.inl hz
    rw [hEEp]
    have hsubL : ∀ z ∈ EE_p3 u (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a))),
        z ∈ EE_p3 u E := by
      intro z hz
      simp only [EE_p3, ePrime_p3, Set.mem_setOf_eq] at hz
      obtain ⟨x, y, hxy, hE', -⟩ := hz
      show ({u, z} : Set V3) ∈ E
      rcases hE' with hE | hE
      · rw [hxy]
        exact hE
      · exfalso
        refine hne ?_
        have hm : (u : V3) ∈ ({u, z} : Set V3) := by simp
        rw [hxy, Set.mem_singleton_iff.mp hE] at hm
        exact hm
    ext z
    constructor
    · exact hsubL z
    · intro hz
      rw [hkit.2.2.2.2.1, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · -- z = ρu：出边支 (u, ρu) 在面内
        subst hz
        have hE1 : ({u, rhoNode1 FF u} : Set V3) ∈ E := by
          have h0 := kchDartInE_p35 hfanL hpFF
          simp only [hpu] at h0
          exact h0
        have hpfv2 : (u, rhoNode1 FF u) ∈ HS.face (a, rhoNode1 FF a) := by
          rw [← hpu]
          exact hpfv
        exact ⟨u, rhoNode1 FF u, rfl, Set.mem_union_left _ hE1, hpfv2⟩
      · -- z = ιu：入边支 q + 折回排除
        subst hz
        have hq1L : q.1 ∈ EE_p3 u
            (ePrime_p3 (E ∪ {{a, b}}) (HS.face (a, rhoNode1 FF a))) := by
          have h0 : ({q.1, q.2} : Set V3) ∈ E := kchDartInE_p35 hfanL hqFF
          exact ⟨q.1, q.2, by rw [hq2, Set.pair_comm q.1 u], Set.mem_union_left _ h0, hqfv⟩
        have hq1E : q.1 ∈ EE_p3 u E := hsubL q.1 hq1L
        rw [hkit.2.2.2.2.1, Set.mem_insert_iff, Set.mem_singleton_iff] at hq1E
        rcases hq1E with hq1r | hq1i
        · exfalso
          have hr1 := kchRhoDet_p35 hfanL hEE2 hqFF
          rw [hq1r, hq2] at hr1
          exact hVtwo u hu hr1
        · rw [← hq1i]
          exact hq1L
  -- 面成员按 hcore 分解
  intro p hp
  rw [hfv] at hp
  rcases Set.mem_insert_iff.mp hp with hpb | hp'
  · exact Or.inr (Or.inl hpb)
  · simp only [Set.mem_setOf_eq] at hp'
    obtain ⟨n, hnN, rfl⟩ := hp'
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · -- n = 0：基 dart 本身
      exact Or.inl rfl
    · -- n ≥ 1：非对角 dart
      rcases eq_or_ne ((rhoNode1 FF)^[n] a) a with hua | hua
      · -- 轨道中途折回 a：恰是基 dart
        have h2 : (rhoNode1 FF)^[n + 1] a = rhoNode1 FF a := by
          rw [Function.iterate_succ_apply', hua]
        refine Or.inl ?_
        rw [hua, h2]
      · have hneB : ((rhoNode1 FF)^[n] a) ∉ ({a, b} : Set V3) := by
          intro hcon
          rcases Set.mem_insert_iff.mp hcon with h | h
          · exact hua h
          · exact hNmin n hnN h
        have hpFF' : ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a) ∈ FF := by
          have h0 := (lfVertKit_p35 hfanL hEE2 (hiterV n)).1
          rw [← Function.iterate_succ_apply' (rhoNode1 FF) n a] at h0
          exact h0
        have hqfv' : ((rhoNode1 FF)^[n - 1] a, (rhoNode1 FF)^[n] a)
            ∈ HS.face (a, rhoNode1 FF a) := by
          have h0 := horbmem (n - 1) (by omega)
          rwa [show ((n - 1 : ℕ) + 1) = n from by omega] at h0
        have hqFF' : ((rhoNode1 FF)^[n - 1] a, (rhoNode1 FF)^[n] a) ∈ FF := by
          have h0 := (lfVertKit_p35 hfanL hEE2 (hiterV (n - 1))).1
          rw [← Function.iterate_succ_apply' (rhoNode1 FF) (n - 1) a,
            show ((n - 1 : ℕ).succ) = n from by omega] at h0
          exact h0
        refine Or.inr (Or.inr ⟨hpFF', hneB, hKey ((rhoNode1 FF)^[n] a) (hiterV n) hneB
          ((rhoNode1 FF)^[n] a, (rhoNode1 FF)^[n + 1] a)
          ((rhoNode1 FF)^[n - 1] a, (rhoNode1 FF)^[n] a) ?_ hpFF' (horbmem n hnN)
          rfl hqFF' hqfv'⟩)
        rw [Function.iterate_succ_apply' (rhoNode1 FF) n a]

set_option linter.unusedVariables false in
/-- **U 面残差**（`W4_SPLIT_RED_p35` hres 的 U 面逐字形；装配实例化
`dU := (v, rhoNode1 FF v)`、`dW := (w, v)`）。前提仅 `hfan + hEE2 + hcore`
（U 面窗形：闭合 dart `(w, v)` ∪ ρ-轨道截段，N = 首次命中 w 的下标）。 -/
theorem frSplitResidueU_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} {N : ℕ} {HS : Hypermap (V3 × V3)}
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hcore : HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[N] v = w ∧ ∀ n < N, (rhoNode1 FF)^[n] v ≠ w) :
    ∀ p ∈ HS.face (v, rhoNode1 FF v), p = (v, rhoNode1 FF v) ∨ p = (w, v) ∨
      p ∈ FF ∧ p.1 ∉ ({v, w} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
          = EE_p3 p.1 (E ∪ {{v, w}}) :=
  frSplitResidueOfCore_p35 N hfan hv hw hwv hEE2 hcore

set_option linter.unusedVariables false in
/-- **W 面残差**（hres 的 W 面逐字形；装配实例化 `dU' := (w, rhoNode1 FF w)`、
`dW' := (v, w)`；对角端点换序 (w, v)，`{w, v} = {v, w}` 同集）。前提仅
`hfan + hEE2 + hcore`（W 面窗形：闭合 dart `(v, w)` ∪ ρ-轨道截段，
N = 首次命中 v 的下标）。 -/
theorem frSplitResidueW_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} {N : ℕ} {HS : Hypermap (V3 × V3)}
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hcore : HS.face (w, rhoNode1 FF w) = insert (v, w)
        {d : V3 × V3 | ∃ n < N, d = ((rhoNode1 FF)^[n] w, (rhoNode1 FF)^[n + 1] w)} ∧
      (rhoNode1 FF)^[N] w = v ∧ ∀ n < N, (rhoNode1 FF)^[n] w ≠ v) :
    ∀ p ∈ HS.face (w, rhoNode1 FF w), p = (w, rhoNode1 FF w) ∨ p = (v, w) ∨
      p ∈ FF ∧ p.1 ∉ ({w, v} : Set V3) ∧
        EE_p3 p.1 (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
          = EE_p3 p.1 (E ∪ {{w, v}}) :=
  frSplitResidueOfCore_p35 N hfan hw hv (Ne.symm hwv) hEE2 hcore

set_option linter.unusedVariables false in
/-- **装配形核对（F 车道交付面）**：`EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35`
全签名，`hresU/hresW` 槽由 `frSplitResidueU_p35`/`frSplitResidueW_p35`
逐字替换（`dU := (v, ρv)`、`dW := (w, v)`、`dU' := (w, ρw)`、
`dW' := (v, w)`），另加 `hEE2` + 双 `hcore` 显式前提。 -/
theorem frSplitAsmCheck_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (NU NW : ℕ)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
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
    (hdUU : (v, rhoNode1 FF v) ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v))
        (v, rhoNode1 FF v))
    (hdWU : (w, v) ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) (w, v))
    (hdUW : (w, rhoNode1 FF w) ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w))
        (w, rhoNode1 FF w))
    (hdWW : (v, w) ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) (v, w))
    (hcoreU : HS.face (v, rhoNode1 FF v) = insert (w, v)
        {d : V3 × V3 | ∃ n < NU, d = ((rhoNode1 FF)^[n] v, (rhoNode1 FF)^[n + 1] v)} ∧
      (rhoNode1 FF)^[NU] v = w ∧ ∀ n < NU, (rhoNode1 FF)^[n] v ≠ w)
    (hcoreW : HS.face (w, rhoNode1 FF w) = insert (v, w)
        {d : V3 × V3 | ∃ n < NW, d = ((rhoNode1 FF)^[n] w, (rhoNode1 FF)^[n + 1] w)} ∧
      (rhoNode1 FF)^[NW] w = v ∧ ∀ n < NW, (rhoNode1 FF)^[n] w ≠ v) :
    ∃ HSx : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HSx ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HSx.face (v, rhoNode1 FF v)))
        (HSx.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HSx.face (w, rhoNode1 FF w)))
        (HSx.face (w, rhoNode1 FF w)) :=
  EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35 V E FF v w hfan hv hw hwv hsub HS hHS hfanAug
    hdV hdW hstepU hvisitU hstepW hvisitW eU eW hkchU hkchW hdUU hdWU hdUW hdWW
    (frSplitResidueU_p35 hfan hv hw hwv hEE2 hcoreU)
    (frSplitResidueW_p35 hfan hv hw hwv hEE2 hcoreW)

-- ===== merged block: lane NC (续138 M1d 合并, 编排者) =====
/-! ## 非共线性车道（ejrcfjd-dw-NC-noncol-w1，2026-10-28）

HOL `PROVE_THE_SLICE_ASSUMPTION`（local_lemmas1.hl:5647，证明体 ：5654-5966）
的非共线性结论在 LA35 面的移植。

路线（HOL 反证路线；Circular 支全闭，Lunar 支按预算定尺为门形输入）：
- `Circular V E` 经 `VPLANE_OF_CIRCULAR_p35` 给过 0 平面 `P ⊇ V`；
- `affGt {0} {v,w}` 内取半和点 `y`（`affGt_two_mem_p35`）；`y ∈ aff{0,v,w} ⊆ P`；
- dart `(v, ρv) ∈ FF`（`lfVertKit_p35`）处 `hsub` + `WEDGE_IN_FAN_LOFA_DETER2_p35`
  给 `y ∈ wedge 0 v (ρv) (ιv)`，即 `0 < azim 0 v (ρv) y < azim 0 v (ρv) (ιv)`；
- 全体点共面 P ⟹ `azim 0 v (ρv) y` 与 `azim 0 v (ρv) (ιv)` 均落 `{0, π}`
  （`ncAzimPlaneDich_p35`：azim_master + ON 标架坐标 + cos=±1；即 HOL
  AZIM_COND_FOR_COPLANAR / AZIM_EQ_0_ALT 的消费形）⟹ 严格夹逼矛盾。
- 注记：Circular 支的矛盾**不消费** collinear 前提与内角 π 面（HOL KCHMAMG
  第一合取支 local_lemmas.hl:3197 因此不进入本件；HOL 在 ：5680 一带经
  KCHMAMG 提取 π 后仅用作楔端点 `azim 0 v (ρv) (ιv) = π`，此处由共面二分
  对楔端点直接取得，更强）。collinear 前提只在一般陈述化归 Circular 支时
  经 `CVLF_CIRCULAR_LUNAR_p35`（= HOL CVLF_COLLINEAR_CIRCULAR_LUNAR :944）
  消费（HOL :5673 同位）。
- 残差定尺：Lunar 支需 HKIRPEP 链（local_lemmas.hl:6027 及其依赖
  HALP_CIRCLE_IS_INTERSECTION / LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI /
  LUNAR_IMP_INTERIOR_ANGLE_EQQ / AFF_IVS_RHO_NODE_EQQ /
  CONVEX_LOFA_IMP_INANGLE_LE_PI / INTERIOR_ANGLE1_POS；HOL 消费点
  PROVE_THE_SLICE_ASSUMPTION 体 ：5747 起），以 `hgate`（共线对必 circular）
  门形显式承入 `ncSliceNoncollinear_p35`；Circular 支全闭于
  `ncSliceNoncollinearCirc_p35`（z=v / z=w 两支经 INSERT_COMM 对称全闭）。 -/

/-- `affineSpan ℝ {0, v, a}` 的线性化（后段 private `vplSpan3_p35` 的转写件，
本车道内 public 复用）。 -/
theorem ncSpan3_p35 (v a : V3) :
    (affineSpan ℝ ({(0:V3), v, a} : Set V3) : Set V3)
      = (Submodule.span ℝ ({v, a} : Set V3) : Set V3) :=
  vplSpan3_p35 v a

/-- `affineSpan ℝ {0, v, a}` 成员的二元系数提取。 -/
theorem ncSpanPairOfMem_p35 {v a y : V3}
    (hy : y ∈ (affineSpan ℝ ({(0:V3), v, a} : Set V3) : Set V3)) :
    ∃ c1 c2 : ℝ, y = c1 • v + c2 • a := by
  rw [ncSpan3_p35] at hy
  obtain ⟨c1, c2, hc⟩ := Submodule.mem_span_pair.mp hy
  exact ⟨c1, c2, hc.symm⟩

/-- 二元系数组合落回 `affineSpan ℝ {0, v, a}`。 -/
theorem ncMemSpanPair_p35 {v a y : V3} {c1 c2 : ℝ} (hy : y = c1 • v + c2 • a) :
    y ∈ (affineSpan ℝ ({(0:V3), v, a} : Set V3) : Set V3) := by
  rw [ncSpan3_p35]
  exact Submodule.mem_span_pair.mpr ⟨c1, c2, hy.symm⟩

/-- 三点线性组合的点积线性（V3 = WithLp 面；Pi 侧 dotProduct 线性转写）。 -/
theorem ncDotTri_p35 (α β γ : ℝ) (p q r s : V3) :
    ((α • p + β • q + γ • r : V3)) ⬝ᵥ s
      = α * (p ⬝ᵥ s) + β * (q ⬝ᵥ s) + γ * (r ⬝ᵥ s) := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct]
  ring

/-- `affGt {0} {v, w}` 内的取点（HOL `Planarity.exists_in_aff_gt_disjoint`
的消费形：`{0}` 与 `{v,w}` 不交时半和点落锥），同时给 `aff{0,v,w}` 成员
（HOL `AFF_GT_SUB_AFF_UNION` 消费链的代用面）。 -/
theorem ncExistsAffGt_p35 {v w : V3} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hwv : v ≠ w) :
    ∃ y : V3, y ∈ affGt ({(0:V3)} : Set V3) ({v, w} : Set V3) ∧
      y ∈ (affineSpan ℝ ({(0:V3), v, w} : Set V3) : Set V3) := by
  refine ⟨((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w), ?_, ?_⟩
  · exact affGt_two_mem_p35 (c1 := (1 / 2 : ℝ)) (c2 := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by simp only [show ((1:ℝ) - 1 / 2 - 1 / 2) = 0 from by norm_num,
        zero_smul, zero_add]) (Ne.symm hv0) (Ne.symm hw0) hwv
  · exact ncMemSpanPair_p35 (c1 := 1 / 2) (c2 := 1 / 2) rfl

/-- **azim 平面二分判据**（HOL `AZIM_COND_FOR_COPLANAR` 的消费形）：轴点、
参考点、目标点同落过 0 平面 `P`、参考点离轴（非 `Collinear3 0 v a`）时，
方位角只取 `0` 或 `π`。证明 = `azim_master` 的 ON 标架表示 + `y = c1•v + c2•a`
坐标比对 + `cos θ = ±1`（`Real.cos_eq_one_iff` 整数周期消去）。 -/
theorem ncAzimPlaneDich_p35 {P : Set V3} {v a y : V3}
    (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hv : v ∈ P) (hv0 : v ≠ 0)
    (ha : a ∈ P) (hnc : ¬ Collinear ℝ ({(0:V3), v, a} : Set V3)) (hy : y ∈ P) :
    azim (0:V3) v a y = 0 ∨ azim (0:V3) v a y = Real.pi := by
  by_cases hcoly : Collinear3 (0:V3) v y
  · exact Or.inl (azimDeg_p35 (Or.inr hcoly))
  · -- P = aff{0,v,a}，y 的二元坐标
    have hspan : (affineSpan ℝ ({(0:V3), v, a} : Set V3) : Set V3) = P :=
      kchPlaneDet_p35 hP (by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
        rcases hq with rfl | rfl | rfl
        · exact h0
        · exact hv
        · exact ha) hnc
    obtain ⟨c1, c2, hyc⟩ := ncSpanPairOfMem_p35 (by rw [hspan]; exact hy)
    -- 轴标架 + azim_master 表示
    obtain ⟨f1, f2, f3, hON, hvsm⟩ := exists_on3_eq_smul v hv0
    set nv : ℝ := ‖(v:V3)‖ with hnv
    obtain ⟨hθlo, hθhi, hex⟩ := azim_master (0:V3) v a y
    set θ : ℝ := azim (0:V3) v a y with hθdef
    have hvax : ((v - (0:V3) : V3)) = dist v (0:V3) • f3 := by
      rw [sub_zero, dist_eq_norm, sub_zero]; exact hvsm
    obtain ⟨h1, h2, hspec⟩ := hex
    obtain ⟨ψ, r1, r2, harep, hyrep, hr1, hr2⟩ :=
      hspec f1 f2 f3 hON hvax hv0
    have hafa : a = ((r1 * Real.cos ψ) • f1 + (r1 * Real.sin ψ) • f2
        + (h1 * nv) • f3 : V3) := by
      have h9 := harep
      simp only [sub_zero] at h9
      rw [h9]
      conv_lhs => rw [hvsm]
      rw [smul_smul]
    have hyf : ((y - (0:V3) : V3)) = ((c2 * (r1 * Real.cos ψ)) • f1
        + (c2 * (r1 * Real.sin ψ)) • f2 + ((c1 + c2 * h1) * nv) • f3 : V3) := by
      have h1' : ((y - (0:V3) : V3)) = c1 • v + c2 • a := by rw [sub_zero, ← hyc]
      have h2' : c1 • v = ((c1 * nv) • f3 : V3) := by
        conv_lhs => rw [hvsm]
        rw [smul_smul]
      rw [h1', h2', hafa]
      module
    -- ON 标架正交坐标
    have h31 : (f3 ⬝ᵥ f1) = 0 := by rw [dotProduct_comm]; exact hON.2.2.2.2.1
    have h32 : (f3 ⬝ᵥ f2) = 0 := by rw [dotProduct_comm]; exact hON.2.2.2.2.2.1
    have h21 : (f2 ⬝ᵥ f1) = 0 := by rw [dotProduct_comm]; exact hON.2.2.2.1
    have h12d : (f1 ⬝ᵥ f2) = 0 := hON.2.2.2.1
    have h11d : (f1 ⬝ᵥ f1) = 1 := hON.1
    have h22d : (f2 ⬝ᵥ f2) = 1 := hON.2.1
    have hz1 : ((v - (0:V3) : V3)) ⬝ᵥ f1 = 0 := by
      have e : (((0:ℝ) • f1 + (0:ℝ) • f2 + nv • (f3 - (0:V3)) : V3)) ⬝ᵥ f1
          = 0 * (f1 ⬝ᵥ f1) + 0 * (f2 ⬝ᵥ f1) + nv * ((f3 - (0:V3)) ⬝ᵥ f1) :=
        ncDotTri_p35 0 0 nv f1 f2 (f3 - (0:V3)) f1
      calc ((v - (0:V3) : V3)) ⬝ᵥ f1
          = (((0:ℝ) • f1 + (0:ℝ) • f2 + nv • (f3 - (0:V3)) : V3)) ⬝ᵥ f1 := by
            rw [sub_zero, hvsm]; simp
        _ = 0 * (f1 ⬝ᵥ f1) + 0 * (f2 ⬝ᵥ f1) + nv * ((f3 - (0:V3)) ⬝ᵥ f1) := e
        _ = 0 := by rw [sub_zero, h31]; ring
    have hz2 : ((v - (0:V3) : V3)) ⬝ᵥ f2 = 0 := by
      have e : (((0:ℝ) • f1 + (0:ℝ) • f2 + nv • (f3 - (0:V3)) : V3)) ⬝ᵥ f2
          = 0 * (f1 ⬝ᵥ f2) + 0 * (f2 ⬝ᵥ f2) + nv * ((f3 - (0:V3)) ⬝ᵥ f2) :=
        ncDotTri_p35 0 0 nv f1 f2 (f3 - (0:V3)) f2
      calc ((v - (0:V3) : V3)) ⬝ᵥ f2
          = (((0:ℝ) • f1 + (0:ℝ) • f2 + nv • (f3 - (0:V3)) : V3)) ⬝ᵥ f2 := by
            rw [sub_zero, hvsm]; simp
        _ = 0 * (f1 ⬝ᵥ f2) + 0 * (f2 ⬝ᵥ f2) + nv * ((f3 - (0:V3)) ⬝ᵥ f2) := e
        _ = 0 := by rw [sub_zero, h32]; ring
    -- 与 f1、f2 的坐标比对
    have key1 : r2 * Real.cos (ψ + θ) = c2 * (r1 * Real.cos ψ) := by
      have e1 : ((y - (0:V3) : V3)) ⬝ᵥ f1 = (r2 * Real.cos (ψ + θ)) * (f1 ⬝ᵥ f1)
          + (r2 * Real.sin (ψ + θ)) * (f2 ⬝ᵥ f1) + h2 * ((v - (0:V3) : V3) ⬝ᵥ f1) := by
        rw [hyrep, ncDotTri_p35]
      have e2 : ((y - (0:V3) : V3)) ⬝ᵥ f1
          = (c2 * (r1 * Real.cos ψ)) * (f1 ⬝ᵥ f1)
          + (c2 * (r1 * Real.sin ψ)) * (f2 ⬝ᵥ f1)
          + ((c1 + c2 * h1) * ‖(v:V3)‖) * (f3 ⬝ᵥ f1) := by
        rw [hyf, ncDotTri_p35]
      rw [h11d, h21, hz1] at e1
      rw [h11d, h21, h31] at e2
      linarith
    have key2 : r2 * Real.sin (ψ + θ) = c2 * (r1 * Real.sin ψ) := by
      have e1 : ((y - (0:V3) : V3)) ⬝ᵥ f2 = (r2 * Real.cos (ψ + θ)) * (f1 ⬝ᵥ f2)
          + (r2 * Real.sin (ψ + θ)) * (f2 ⬝ᵥ f2) + h2 * ((v - (0:V3) : V3) ⬝ᵥ f2) := by
        rw [hyrep, ncDotTri_p35]
      have e2 : ((y - (0:V3) : V3)) ⬝ᵥ f2
          = (c2 * (r1 * Real.cos ψ)) * (f1 ⬝ᵥ f2)
          + (c2 * (r1 * Real.sin ψ)) * (f2 ⬝ᵥ f2)
          + ((c1 + c2 * h1) * ‖(v:V3)‖) * (f3 ⬝ᵥ f2) := by
        rw [hyf, ncDotTri_p35]
      rw [h12d, h22d, hz2] at e1
      rw [h12d, h22d, h32] at e2
      linarith
    -- cos θ = c2 * r1 / r2
    have hcos : r2 * Real.cos θ = c2 * r1 := by
      have e1 : r2 * (Real.cos ψ * Real.cos θ - Real.sin ψ * Real.sin θ)
          = c2 * (r1 * Real.cos ψ) := by rw [← Real.cos_add ψ θ]; exact key1
      have e2 : r2 * (Real.sin ψ * Real.cos θ + Real.cos ψ * Real.sin θ)
          = c2 * (r1 * Real.sin ψ) := by rw [← Real.sin_add ψ θ]; exact key2
      have hcss : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
      have hA : r2 * Real.cos θ * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2)
          = c2 * r1 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by
        have p1 : r2 * Real.cos θ * Real.cos ψ ^ 2
            = (r2 * (Real.cos ψ * Real.cos θ - Real.sin ψ * Real.sin θ)) * Real.cos ψ
              + r2 * (Real.sin ψ * Real.sin θ) * Real.cos ψ := by ring
        have p2 : r2 * Real.cos θ * Real.sin ψ ^ 2
            = (r2 * (Real.sin ψ * Real.cos θ + Real.cos ψ * Real.sin θ)) * Real.sin ψ
              - r2 * (Real.cos ψ * Real.sin θ) * Real.sin ψ := by ring
        rw [mul_add, p1, p2, e1, e2]; ring
      rw [hcss] at hA
      linarith
    -- r2² = c2² r1²
    have hsq : r2 ^ 2 = c2 ^ 2 * r1 ^ 2 := by
      have e : (r2 * Real.cos (ψ + θ)) ^ 2 + (r2 * Real.sin (ψ + θ)) ^ 2
          = (c2 * (r1 * Real.cos ψ)) ^ 2 + (c2 * (r1 * Real.sin ψ)) ^ 2 := by
        rw [key1, key2]
      have p1 : (r2 * Real.cos (ψ + θ)) ^ 2 + (r2 * Real.sin (ψ + θ)) ^ 2
          = r2 ^ 2 * (Real.sin (ψ + θ) ^ 2 + Real.cos (ψ + θ) ^ 2) := by
        rw [mul_pow, mul_pow]; ring
      have p2 : (c2 * (r1 * Real.cos ψ)) ^ 2 + (c2 * (r1 * Real.sin ψ)) ^ 2
          = c2 ^ 2 * r1 ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow]; ring
      have hcss1 : Real.sin (ψ + θ) ^ 2 + Real.cos (ψ + θ) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (ψ + θ)
      have hcss2 : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
      rw [p1, p2, hcss1, hcss2] at e
      linarith
    have hr2c : 0 < r2 := hr2 hcoly
    have hr2nz : r2 ≠ 0 := ne_of_gt hr2c
    have hc2 : c2 ≠ 0 := by
      intro h0c
      rw [h0c, zero_pow two_ne_zero, zero_mul] at hsq
      exact hr2nz (sq_eq_zero_iff.mp hsq)
    have hdich : c2 * r1 = r2 ∨ c2 * r1 = -r2 := by
      have hfac : (c2 * r1 - r2) * (c2 * r1 + r2) = 0 := by
        have t1 : (c2 * r1 - r2) * (c2 * r1 + r2) = (c2 * r1) ^ 2 - r2 ^ 2 := by ring
        have t2 : (c2 * r1) ^ 2 = c2 ^ 2 * r1 ^ 2 := by ring
        rw [t1, t2, hsq]
        ring
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hdich with h | h
    · -- cos θ = 1，θ ∈ [0, 2π) ⟹ θ = 0
      left
      have hc1' : Real.cos θ = 1 := by
        have hh := hcos
        rw [h] at hh
        have hh2 : r2 * Real.cos θ = r2 * 1 := by rw [hh]; ring
        exact mul_left_cancel₀ hr2nz hh2
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθhi).mp hc1'
    · -- cos θ = -1 ⟹ cos(θ - π) = 1 ⟹ θ - π = 0 ⟹ θ = π
      right
      have hneg1 : Real.cos θ = -1 := by
        have hh := hcos
        rw [h] at hh
        have hh2 : r2 * Real.cos θ = r2 * (-1) := by rw [hh]; ring
        exact mul_left_cancel₀ hr2nz hh2
      have hcosp : Real.cos (θ - Real.pi) = 1 := by
        rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, hneg1]; ring
      have hpi : θ - Real.pi = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])).mp hcosp
      linarith

set_option Elab.async false in
/-- dich 应用收口（两枚方位角均落 `{0, π}`，与楔内严格夹逼 `0 < azim y < azim ιv`
不相容；从大上下文声明中拆出以规避 elaborate 超时，参パ KCHMAMG_thm_p35
前的 `Elab.async false` 先例）。 -/
theorem ncDichContra_p35 {P : Set V3} {v rv ivv y : V3}
    (hPk : kchPlane_p35 P) (h0P : (0:V3) ∈ P) (hvP : v ∈ P) (hv0 : v ≠ 0)
    (hρP : rv ∈ P) (hnc : ¬ Collinear ℝ ({(0:V3), v, rv} : Set V3))
    (hivP : ivv ∈ P) (hyP : y ∈ P)
    (hpos : 0 < azim (0:V3) v rv y)
    (hlt : azim (0:V3) v rv y < azim (0:V3) v rv ivv) : False := by
  have hdichy := ncAzimPlaneDich_p35 hPk h0P hvP hv0 hρP hnc hyP
  have hdichi := ncAzimPlaneDich_p35 hPk h0P hvP hv0 hρP hnc hivP
  rcases hdichy with hy0 | hyπ
  · rw [hy0] at hpos
    exact absurd hpos (by norm_num)
  · rw [hyπ] at hlt
    rcases hdichi with hi0 | hiπ
    · rw [hi0] at hlt; linarith
    · rw [hiπ] at hlt; linarith

set_option Elab.async false in
/-- 负射线落负开半空间（flyspeck affsign 直算）：`u ≠ 0` 时
`-u ∈ affLt {0} {u}`（系数 `f 0 = 2, f u = -1`，和为 1，`u` 的系数 `< 0`）。 -/
theorem ncNegMemAffLt_p35 {u : V3} (hu : u ≠ 0) :
    (-u : V3) ∈ affLt ({(0:V3)} : Set V3) ({u} : Set V3) := by
  set hfin : ({(0:V3)} ∪ {u} : Set V3).Finite :=
    (Set.finite_singleton (0:V3)).union (Set.finite_singleton u) with hfindef
  have hset : hfin.toFinset = ({(0:V3), u} : Finset V3) := by
    ext q
    simp
    tauto
  have hins : (0:V3) ∉ ({u} : Finset V3) := by
    intro hc
    exact hu (Finset.mem_singleton.mp hc).symm
  refine ⟨fun w => if w = u then -1 else 2, hfin, ?_, ?_, ?_⟩
  · rw [hset]
    show (-u : V3) = ∑ x ∈ ({(0:V3), u} : Finset V3), (if x = u then -1 else 2) • x
    rw [Finset.sum_insert hins, Finset.sum_singleton,
      if_neg (by intro hc; exact hu hc.symm), if_pos rfl]
    simp
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    rw [hw]
    norm_num
  · rw [hset]
    show (∑ x ∈ ({(0:V3), u} : Finset V3), if x = u then -1 else 2) = 1
    rw [Finset.sum_insert hins, Finset.sum_singleton,
      if_neg (by intro hc; exact hu hc.symm), if_pos rfl]
    norm_num

/-- **N 件 hanti 兑现（原边形）**：`¬Circular V E` 逐点给
`affGt {0} {v,w} ∩ affLt {0} {u} = ∅`，配 `-u ∈ affLt {0} {u}` 即
`-u ∉ affGt {0} {v,w}`——对原边 `{ρ i, ρ (i+1)} ∈ E` 直接消去 N 件的
`hanti` 显式前提。 -/
theorem ncHantiOfNotCircular_p35 {V : Set V3} {E : Set (Set V3)} {u v w : V3}
    (hnc : ¬ Circular V E) (hu : u ∈ V) (hu0 : u ≠ 0)
    (hE : ({v, w} : Set V3) ∈ E) :
    (-u : V3) ∉ affGt ({(0:V3)} : Set V3) ({v, w} : Set V3) := by
  intro hmem
  refine hnc ⟨v, w, u, hE, hu, ?_⟩
  intro hempty
  exact Set.eq_empty_iff_forall_notMem.mp hempty (-u)
    ⟨hmem, ncNegMemAffLt_p35 hu0⟩

-- ===== merged block: lane CR (续138 M1d 合并, 编排者) =====

-- ===== lane CR (ejrcfjd-dw-CR-cres-w1, 2026-10-28)：C 槽残余闭合（hfanAug 全闭）+ E 槽一行装配 =====
-- C+E §3 残余（R-C1 `hcol`、R-C2 `hfan7new` 的 e2 ∈ E 支）以 hEE2 为显式前提闭全：
-- hEE2 ⟹ 每顶点有边（edgeOfVertex_p35）⟹ 面尾 dart（tailOfEdge_p35）⟹ 开锥楔排除
-- （noRayOfFaceTail_p35）；e2 ∈ E 支 = 渲染分支 + 开锥-旧边锥楔排除（azim-0 平面论证）
-- + 边界射线 fan7-旧收口。主件 `crFanAug_p35`（public）经 PROVE_SLICING_FAN_p35 装配。

/-- 单点锥的 smul 成员：`x = r•u`、`0 ≤ r` ⟹ `x ∈ affGe {0} {u}`。 -/
private theorem crConeOneOfSmul_p35 {u : V3} (hu0 : (0:V3) ≠ u) {r : ℝ} (hr : 0 ≤ r)
    {x : V3} (hx : x = r • u) :
    x ∈ affGe ({0} : Set V3) ({u} : Set V3) := by
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  have hfin : (({(0:V3)} : Set V3) ∪ ({u} : Set V3)).Finite := by simp
  have h3 : hfin.toFinset = ({(0:V3), u} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0n : (0:V3) ∉ ({u} : Finset V3) := fun h => hu0 (Finset.mem_singleton.mp h)
  refine ⟨fun z => if z = u then r else 1 - r, hfin, ?_, ?_, ?_⟩
  · rw [h3, Finset.sum_insert h0n, Finset.sum_singleton]
    show x = (if (0:V3) = u then r else 1 - r) • (0:V3)
        + (if (u:V3) = u then r else 1 - r) • u
    rw [if_neg hu0, if_pos rfl, hx]
    simp
  · intro z hz
    simp only [Set.mem_singleton_iff] at hz
    show 0 ≤ (if z = u then r else 1 - r)
    rw [hz, if_pos rfl]
    exact hr
  · rw [h3, Finset.sum_insert h0n, Finset.sum_singleton]
    show (if (0:V3) = u then r else 1 - r) + (if (u:V3) = u then r else 1 - r) = 1
    rw [if_neg hu0, if_pos rfl]
    ring

/-- 开锥严格渲染：`x ∈ affGt {0} {v, w}` ⟹ 正系数组合（affGePairRender_p35 的严格版）。 -/
private theorem crGtPairRender_p35 {v w : V3} (hv0 : (0:V3) ≠ v) (hw0 : (0:V3) ≠ w)
    (hwv : w ≠ v) {x : V3} (hx : x ∈ affGt ({0} : Set V3) ({v, w} : Set V3)) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • v + t • w := by
  rw [affGt, Set.mem_setOf_eq, Affsign] at hx
  obtain ⟨f, hfin, hval, hsgn, hsum⟩ := hx
  have h3 : hfin.toFinset = ({(0:V3), v, w} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0n : (0:V3) ∉ ({v, w} : Finset V3) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hv0 h'
    · exact hw0 (Finset.mem_singleton.mp h')
  have hvn : (v:V3) ∉ ({w} : Finset V3) := fun h =>
    hwv (Finset.mem_singleton.mp h).symm
  have hsumV : ∑ q ∈ hfin.toFinset, f q • q
      = f (0:V3) • (0:V3) + f v • v + f w • w := by
    rw [h3, Finset.sum_insert h0n, Finset.sum_insert hvn, Finset.sum_singleton]
    simp [add_assoc]
  rw [hsumV] at hval
  refine ⟨f v, f w, hsgn v (by simp), hsgn w (by simp), ?_⟩
  rw [hval]
  simp [add_assoc]

/-- 方位角的射线-轴平移不变（消费形）：`x = c•z + t•y`（`0 < c`）时自 `z` 与自 `x`
的方位相同。 -/
private theorem crAzimConeRay_p35 {y b z x : V3} {c t : ℝ}
    (hy0 : y ≠ (0:V3)) (hc : 0 < c)
    (hx : x = c • z + t • y)
    (hnb : ¬ Collinear3 (0:V3) y b) (hnz : ¬ Collinear3 (0:V3) y z)
    (hnx : ¬ Collinear3 (0:V3) y x) :
    azim (0:V3) y b x = azim (0:V3) y b z := by
  obtain ⟨θ, hθ⟩ := azimSpec_exists (v := (0:V3)) (w := y) (w1 := b) (w2 := z) hnb hnz
  have h1 := azim_eq_of_spec (v := (0:V3)) (w := y) (w1 := b) (w2 := z) hnb hnz hθ
  have hrs := azimSpec_rayShift_p35 (v := (0:V3)) (w := y) (w1 := b) (w2 := z)
    (θ := θ) (c := c) (t := t) hy0 hc hθ
  have heq : (0:V3) + c • (z - (0:V3)) + t • (y - (0:V3)) = c • z + t • y := by
    simp only [sub_zero, zero_add]
  have hrs' : AzimSpec (0:V3) y b x θ := by
    rw [hx, ← heq]
    exact hrs
  exact (azim_eq_of_spec hnb hnx hrs').trans h1.symm

/-- 边的两元素提取（`Graph E` 的 HAS_SIZE 2）。 -/
private theorem crEdgePairElms_p35 {V : Set V3} {E : Set (Set V3)}
    (hF : Kepler.Text.Fan.FAN 0 V E) {e2 : Set V3} (he2 : e2 ∈ E) :
    ∃ y y' : V3, y ≠ y' ∧ e2 = ({y, y'} : Set V3) := by
  obtain ⟨hfin, hcard⟩ := hF.2.1 e2 he2
  have hnc : e2.ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card e2 hfin]
    exact hcard
  exact Set.ncard_eq_two.mp hnc

/-- 零向量在旧边锥中。 -/
private theorem crZeroConeEdge_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hfan : ConvexLocalFan V E FF) {e2 : Set V3} (he2 : e2 ∈ E) :
    (0:V3) ∈ affGe ({0} : Set V3) e2 := by
  have hLF := hfan.1
  have hF := hLF.1
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  obtain ⟨y, y', hyy, he2y⟩ := crEdgePairElms_p35 hF he2
  have hyV : y ∈ V := hF.1 (Set.mem_sUnion_of_mem
    (by rw [he2y]; simp) he2)
  have hy'V : y' ∈ V := hF.1 (Set.mem_sUnion_of_mem
    (by rw [he2y]; simp) he2)
  rw [he2y]
  exact zeroMemConePair_p35 (fun hc => h0V (hc ▸ hyV)) (fun hc => h0V (hc ▸ hy'V))
    (fun hc => hyy hc.symm)

/-- **C 残余核心（开锥-旧边锥楔排除）**：`e2 ∈ E` 的闭锥与对角开锥至多交于原点。
内点支 = 面尾 dart `(y, db)` 的楔（hsub + hEE2 两邻居展开）+ azim 正缩放不变
（`crAzimConeRay_p35`）+ azimCycle 取定另一邻居（LA35Pre `wedgeAzimCycle2_p35`）；
边界支 = 正缩放把 `y`/`y'` 归入对角开锥，被 `noRayOfFaceTail_p35` 排除。 -/
private theorem crOpenConeMissEdge_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {p q : V3} (hfan : ConvexLocalFan V E FF)
    (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {p, q} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {e2 : Set V3} (he2 : e2 ∈ E) {x : V3}
    (hxgt : x ∈ affGt ({0} : Set V3) ({p, q} : Set V3))
    (hxe : x ∈ affGe ({0} : Set V3) e2) :
    x = (0:V3) := by
  have hLF := hfan.1
  have hF := hLF.1
  have hVE := hF.1
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  have hp0 : (0:V3) ≠ p := fun hc => h0V (hc ▸ hp)
  have hq0 : (0:V3) ≠ q := fun hc => h0V (hc ▸ hq)
  obtain ⟨y, y', hyy, he2y⟩ := crEdgePairElms_p35 hF he2
  have hyy' : y' ≠ y := fun hc => hyy hc.symm
  have he2' : ({y, y'} : Set V3) ∈ E := by rw [← he2y]; exact he2
  have hyEe : y ∈ e2 := by rw [he2y]; simp
  have hy'Ee : y' ∈ e2 := by rw [he2y]; simp
  have hyV : y ∈ V := hVE (Set.mem_sUnion_of_mem hyEe he2)
  have hyV' : y' ∈ V := hVE (Set.mem_sUnion_of_mem hy'Ee he2)
  have hy0 : y ≠ (0:V3) := fun hc => h0V (hc ▸ hyV)
  have hy'0 : y' ≠ (0:V3) := fun hc => h0V (hc ▸ hyV')
  -- 面尾 dart 供给（y 与 y' 双向）与楔排除
  obtain ⟨db, hdb⟩ := tailOfEdge_p35 hLF he2'
  obtain ⟨db', hdb'⟩ := tailOfEdge_p35 hLF (by rw [Set.pair_comm y' y]; exact he2')
  have hny := noRayOfFaceTail_p35 hfan hsub hdb
  have hny' := noRayOfFaceTail_p35 hfan hsub hdb'
  -- 开锥与 e2 锥渲染
  obtain ⟨a, b, ha0, hb0, hxab⟩ := crGtPairRender_p35 hp0 hq0 (Ne.symm hpq) hxgt
  rw [he2y] at hxe
  obtain ⟨s, t, hs0, ht0, hxst⟩ :=
    affGePairRender_p35 (Ne.symm hy0) (Ne.symm hy'0) hyy' hxe
  rcases le_iff_eq_or_lt.mp hs0 with rfl | hs
  · -- s = 0：x = t•y'
    rcases le_iff_eq_or_lt.mp ht0 with rfl | ht
    · simp at hxst
      exact hxst
    · -- 边界射线：y' 正缩放归入对角开锥，楔排除
      have hx'eq : x = t • y' := by rw [hxst]; simp
      have hy'inv : y' = t⁻¹ • x := by
        rw [hx'eq, smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
      exact absurd (affGtPairOfSums_p35 hp0 hq0 (Ne.symm hpq)
        (mul_pos (inv_pos.mpr ht) ha0) (mul_pos (inv_pos.mpr ht) hb0) y'
        (by rw [hy'inv, hxab]; module)) hny'
  · -- s > 0
    rcases le_iff_eq_or_lt.mp ht0 with rfl | ht
    · -- 边界射线：y 正缩放归入对角开锥，楔排除
      have hxeq : x = s • y := by rw [hxst]; simp
      have hyinv : y = s⁻¹ • x := by
        rw [hxeq, smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
      exact absurd (affGtPairOfSums_p35 hp0 hq0 (Ne.symm hpq)
        (mul_pos (inv_pos.mpr hs) ha0) (mul_pos (inv_pos.mpr hs) hb0) y
        (by rw [hyinv, hxab]; module)) hny
    · -- 内点支：azim-0 平面论证（面尾 dart (y, db) 的楔）
      have hc2 : 1 < (EE_p3 y E).ncard := by rw [hEE2 y hyV]; norm_num
      have hwedge := hsub (y, db) hdb
      rw [wedgeUnpackPair_p35 (a := y) (b := db) hc2] at hwedge
      have hdE : ({y, db} : Set V3) ∈ E := kchFFSubDart1_p35 hLF hdb
      have hdEE : db ∈ EE_p3 y E := hdE
      have hncdb : ¬ Collinear3 (0:V3) y db :=
        hF.2.2.2.2.1 ({y, db} : Set V3) hdE
      have hncyy' : ¬ Collinear3 (0:V3) y y' :=
        hF.2.2.2.2.1 ({y, y'} : Set V3) he2'
      -- EE_p3 y E = {db, c2}（hEE2 两邻居；db 是其一）
      obtain ⟨c2, hdc2, hEEins⟩ :
          ∃ c2 : V3, db ≠ c2 ∧ (EE_p3 y E) = ({db, c2} : Set V3) := by
        obtain ⟨p1, q1, hpq1, hEE1⟩ := Set.ncard_eq_two.mp (hEE2 y hyV)
        have hdbins : db ∈ ({p1, q1} : Set V3) := by rw [← hEE1]; exact hdEE
        have hdb2 : db = p1 ∨ db = q1 := by
          rcases Set.mem_insert_iff.mp hdbins with hh | hh
          · exact Or.inl hh
          · exact Or.inr (Set.mem_singleton_iff.mp hh)
        rcases hdb2 with hh | hh
        · exact ⟨q1, fun hc => hpq1 (hh ▸ hc), by rw [hEE1, hh]⟩
        · exact ⟨p1, fun hc => hpq1 (hc.symm.trans hh),
            by rw [hEE1, hh, Set.pair_comm q1 p1]⟩
      have hdd : azimCycle_p3 (EE_p3 y E) (0:V3) y db = c2 :=
        wedgeAzimCycle2_p35 (0:V3) y (Ne.symm hdc2)
          (by rw [hEEins, Set.pair_comm])
      have hxw : x ∈ Kepler.Geom.wedge (0:V3) y db c2 := by
        rw [← hdd]
        exact hwedge hxgt
      obtain ⟨hncx, hpos, hupper⟩ := wedgeMem_p35 hxw
      -- 正缩放下 x 与 y' 同方位
      have hazim : azim (0:V3) y db x = azim (0:V3) y db y' :=
        crAzimConeRay_p35 (y := y) (b := db) (z := y') (c := t) (t := s) hy0 ht
          (by rw [hxst]; module) hncdb hncyy' hncx
      -- y' 是 y 的邻居：{db, c2} 两者皆矛盾
      have hy'ins : y' ∈ ({db, c2} : Set V3) := by rw [← hEEins]; exact he2'
      have hy'eq : y' = db ∨ y' = c2 := by
        rcases Set.mem_insert_iff.mp hy'ins with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Set.mem_singleton_iff.mp h1)
      rcases hy'eq with h1 | h1
      · rw [h1] at hazim
        rw [hazim, azim_self] at hpos
        exact (lt_irrefl (0:ℝ) hpos).elim
      · rw [h1] at hazim
        rw [hazim] at hupper
        exact (lt_irrefl _ hupper).elim

/-- **R-C2 之子（p ∈ e2、q ∉ e2 支）**：旧边 `e2` 与对角锥的 fan7 分配律，RHS 塌缩
为 `affGe {0} {p}`。 -/
private theorem crFan7NewEdgeHit_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {p q : V3} (hfan : ConvexLocalFan V E FF)
    (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {p, q} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {e2 : Set V3} (he2 : e2 ∈ E) (hpE : p ∈ e2) (hqE : q ∉ e2) :
    affGe ({0} : Set V3) ({p, q} : Set V3) ∩ affGe ({0} : Set V3) e2
      = affGe ({0} : Set V3) (({p, q} : Set V3) ∩ e2) := by
  have hLF := hfan.1
  have hF := hLF.1
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  have hp0 : (0:V3) ≠ p := fun hc => h0V (hc ▸ hp)
  have hq0 : (0:V3) ≠ q := fun hc => h0V (hc ▸ hq)
  have h7 : Kepler.Text.Fan.fan7 0 V E := hF.2.2.2.2.2
  have hint : ({p, q} : Set V3) ∩ e2 = ({p} : Set V3) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(h1 | h1), h2⟩
      · exact h1
      · exact absurd (h1 ▸ h2) hqE
    · rintro h1
      exact ⟨Or.inl h1, h1 ▸ hpE⟩
  rw [hint]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxA, hxB⟩
    obtain ⟨s, t, hs0, ht0, hxst⟩ := affGePairRender_p35 hp0 hq0 (Ne.symm hpq) hxA
    rcases le_iff_eq_or_lt.mp hs0 with rfl | hs
    · rcases le_iff_eq_or_lt.mp ht0 with rfl | ht
      · simp at hxst
        rw [hxst]
        exact zeroMemConeOne_p35 hp0
      · -- x = t•q ∈ cone{q}；h7：cone{q} ∩ cone e2 = {0}
        have h7q : affGe ({0} : Set V3) ({q} : Set V3) ∩ affGe ({0} : Set V3) e2
            = affGe ({0} : Set V3) (({q} : Set V3) ∩ e2) :=
          h7 ({q} : Set V3) (Set.mem_union_right _
            (show ({q} : Set V3) ∈ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)} from
              ⟨q, hq, rfl⟩)) e2 (Set.mem_union_left _ he2)
        rw [Set.singleton_inter_of_notMem hqE, affGeEmptySet_p35] at h7q
        have hxq : x = t • q := by rw [hxst]; simp
        have hx0 : x ∈ ({(0:V3)} : Set V3) := by
          rw [← h7q]
          exact ⟨crConeOneOfSmul_p35 hq0 ht.le hxq, hxB⟩
        rw [Set.mem_singleton_iff] at hx0
        rw [hx0]
        exact zeroMemConeOne_p35 hp0
    · rcases le_iff_eq_or_lt.mp ht0 with rfl | ht
      · simp at hxst
        exact crConeOneOfSmul_p35 hp0 hs.le hxst
      · -- 开锥点：与旧边闭锥至多交于原点
        have hxgt : x ∈ affGt ({0} : Set V3) ({p, q} : Set V3) :=
          affGtPairOfSums_p35 hp0 hq0 (Ne.symm hpq) hs ht x hxst
        rw [crOpenConeMissEdge_p35 hfan hp hq hpq hsub hEE2 he2 hxgt hxB]
        exact zeroMemConeOne_p35 hp0
  · intro hx
    have h7p : affGe ({0} : Set V3) ({p} : Set V3) ∩ affGe ({0} : Set V3) e2
        = affGe ({0} : Set V3) (({p} : Set V3) ∩ e2) :=
      h7 ({p} : Set V3) (Set.mem_union_right _
        (show ({p} : Set V3) ∈ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)} from
          ⟨p, hp, rfl⟩)) e2 (Set.mem_union_left _ he2)
    rw [Set.singleton_inter_of_mem hpE] at h7p
    have hxAB : x ∈ affGe ({0} : Set V3) ({p} : Set V3) ∩ affGe ({0} : Set V3) e2 := by
      rw [h7p]
      exact hx
    exact ⟨coneOneSubsetConePair_p35 hp0 hq0 (Ne.symm hpq) hx, hxAB.2⟩

/-- **R-C2 之子（不交支）**：旧边 `e2` 与对角锥无公共元素时 RHS 塌缩为 `{0}`。 -/
private theorem crFan7NewEdgeDisj_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {p q : V3} (hfan : ConvexLocalFan V E FF)
    (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {p, q} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {e2 : Set V3} (he2 : e2 ∈ E) (hpE : p ∉ e2) (hqE : q ∉ e2) :
    affGe ({0} : Set V3) ({p, q} : Set V3) ∩ affGe ({0} : Set V3) e2
      = affGe ({0} : Set V3) (({p, q} : Set V3) ∩ e2) := by
  have hLF := hfan.1
  have hF := hLF.1
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  have hp0 : (0:V3) ≠ p := fun hc => h0V (hc ▸ hp)
  have hq0 : (0:V3) ≠ q := fun hc => h0V (hc ▸ hq)
  have h7 : Kepler.Text.Fan.fan7 0 V E := hF.2.2.2.2.2
  have hint : ({p, q} : Set V3) ∩ e2 = (∅ : Set V3) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.notMem_empty]
    constructor
    · rintro ⟨(h1 | h1), h2⟩
      · exact hpE (h1 ▸ h2)
      · exact hqE (h1 ▸ h2)
    · exact fun h => h.elim
  rw [hint, affGeEmptySet_p35]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxA, hxB⟩
    obtain ⟨s, t, hs0, ht0, hxst⟩ := affGePairRender_p35 hp0 hq0 (Ne.symm hpq) hxA
    rcases le_iff_eq_or_lt.mp hs0 with rfl | hs
    · rcases le_iff_eq_or_lt.mp ht0 with rfl | ht
      · simp at hxst
        exact hxst
      · have h7q : affGe ({0} : Set V3) ({q} : Set V3) ∩ affGe ({0} : Set V3) e2
            = affGe ({0} : Set V3) (({q} : Set V3) ∩ e2) :=
          h7 ({q} : Set V3) (Set.mem_union_right _
            (show ({q} : Set V3) ∈ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)} from
              ⟨q, hq, rfl⟩)) e2 (Set.mem_union_left _ he2)
        rw [Set.singleton_inter_of_notMem hqE, affGeEmptySet_p35] at h7q
        have hxq : x = t • q := by rw [hxst]; simp
        have hx0 : x ∈ ({(0:V3)} : Set V3) := by
          rw [← h7q]
          exact ⟨crConeOneOfSmul_p35 hq0 ht.le hxq, hxB⟩
        rw [Set.mem_singleton_iff] at hx0
        exact hx0
    · rcases le_iff_eq_or_lt.mp ht0 with rfl | ht
      · have h7p : affGe ({0} : Set V3) ({p} : Set V3) ∩ affGe ({0} : Set V3) e2
            = affGe ({0} : Set V3) (({p} : Set V3) ∩ e2) :=
          h7 ({p} : Set V3) (Set.mem_union_right _
            (show ({p} : Set V3) ∈ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)} from
              ⟨p, hp, rfl⟩)) e2 (Set.mem_union_left _ he2)
        rw [Set.singleton_inter_of_notMem hpE, affGeEmptySet_p35] at h7p
        have hxp : x = s • p := by rw [hxst]; simp
        have hx0 : x ∈ ({(0:V3)} : Set V3) := by
          rw [← h7p]
          exact ⟨crConeOneOfSmul_p35 hp0 hs.le hxp, hxB⟩
        rw [Set.mem_singleton_iff] at hx0
        exact hx0
      · have hxgt : x ∈ affGt ({0} : Set V3) ({p, q} : Set V3) :=
          affGtPairOfSums_p35 hp0 hq0 (Ne.symm hpq) hs ht x hxst
        exact crOpenConeMissEdge_p35 hfan hp hq hpq hsub hEE2 he2 hxgt hxB
  · intro hx
    subst hx
    exact ⟨zeroMemConePair_p35 hp0 hq0 (Ne.symm hpq), crZeroConeEdge_p35 hfan he2⟩

/-- **R-C2 全闭（e2 ∈ E 支）**：旧边 `e2` 与对角锥的 fan7 分配律。`e2` 含
`v`、`w` 皆含（⟹ `e2 = {v,w}`，被 `hdiag` 排除）、含一（Hit）、皆不含（Disj）三分。 -/
private theorem crFan7NewEdge_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hdiag : ({v, w} : Set V3) ∉ E)
    {e2 : Set V3} (he2 : e2 ∈ E) :
    affGe ({0} : Set V3) ({v, w} : Set V3) ∩ affGe ({0} : Set V3) e2
      = affGe ({0} : Set V3) (({v, w} : Set V3) ∩ e2) := by
  by_cases hvE : v ∈ e2
  · by_cases hwE : w ∈ e2
    · -- e2 ⊇ {v,w} ⟹ e2 = {v,w} ∈ E，与 hdiag 矛盾
      exfalso
      obtain ⟨y1, y2, -, he2y1⟩ := crEdgePairElms_p35 hfan.1.1 he2
      rw [he2y1] at hvE hwE
      have hv' : v = y1 ∨ v = y2 := by
        rcases Set.mem_insert_iff.mp hvE with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      have hw' : w = y1 ∨ w = y2 := by
        rcases Set.mem_insert_iff.mp hwE with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      rcases hv' with h1 | h1
      · rcases hw' with h2 | h2
        · exact hwv (h1.trans h2.symm)
        · exact hdiag (by rw [h1, h2, ← he2y1]; exact he2)
      · rcases hw' with h2 | h2
        · exact hdiag (by rw [h1, h2, Set.pair_comm y2 y1, ← he2y1]; exact he2)
        · exact hwv (h1.trans h2.symm)
    · -- v ∈ e2、w ∉ e2：Hit（p := v, q := w）直接
      exact crFan7NewEdgeHit_p35 hfan hv hw hwv hsub hEE2 he2 hvE hwE
  · by_cases hwE : w ∈ e2
    · -- w ∈ e2、v ∉ e2：换序套用 Hit（p := w, q := v）
      have hsub' : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
        intro x hx z hz
        rw [Set.pair_comm w v] at hz
        exact hsub x hx hz
      rw [Set.pair_comm v w]
      exact crFan7NewEdgeHit_p35 hfan hw hv hwv.symm hsub' hEE2 he2 hwE hvE
    · exact crFan7NewEdgeDisj_p35 hfan hv hw hwv hsub hEE2 he2 hvE hwE

/-- **R-C1 全闭（hcol）**：根五 + `hEE2` ⟹ 对角与原点不共线。`hEE2` 供 `v` 的
边 ⟹ 面尾 dart（`tailOfEdge_p35`）⟹ `v ∉ affGt {0} {v,w}`（`noRayOfFaceTail_p35`）；
共线给 `w = c•v`（`c ≠ 0`），正负系数归位均得 `v ∈ affGt {0} {v,w}`，矛盾。 -/
private theorem crHcol_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ¬ Collinear ℝ (insert (0 : V3) {v, w}) := by
  have hF := hfan.1.1
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  have hv0 : (0:V3) ≠ v := fun hc => h0V (hc ▸ hv)
  have hw0 : (0:V3) ≠ w := fun hc => h0V (hc ▸ hw)
  intro hcol
  have hcol3 : Collinear3 (0:V3) v w := hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := v) (w1 := w)
    (Ne.symm hv0)).mp hcol3
  simp only [sub_zero] at hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact hw0 hc.symm
  -- hEE2 ⟹ v 有边 ⟹ 面尾 dart ⟹ 楔排除 v 射线
  obtain ⟨z, hzv⟩ := edgeOfVertex_p35 (V := V) (hEE2 v hv)
  obtain ⟨b, hdb⟩ := tailOfEdge_p35 hfan.1 hzv
  have hnoray := noRayOfFaceTail_p35 hfan hsub hdb
  rcases lt_or_gt_of_ne hc0 with hc' | hc'
  · -- c < 0：v = (1 - c)•v + 1•w
    refine hnoray (affGtPairOfSums_p35 (v := v) (w := w) (s := 1 - c) (t := 1)
      hv0 hw0 (Ne.symm hwv) (by linarith) (by norm_num) v ?_)
    rw [hc]
    module
  · -- 0 < c：v = (1/2)•v + (1/(2c))•w
    refine hnoray (affGtPairOfSums_p35 (v := v) (w := w) (s := 1/2)
      (t := 1/(2*c)) hv0 hw0 (Ne.symm hwv) (by norm_num)
      (div_pos (by norm_num) (by linarith)) v ?_)
    rw [hc, smul_smul]
    have hscal : ((1:ℝ)/(2*c)) * c = 1/2 := by field_simp
    rw [hscal]
    module

/-- **R-C2 合成（hfan7new 全形）**：M1 单点支（`fan7AugSingletonKill_p35`，
`u ∈ {v,w}` 支纯锥代数直出）+ e2 ∈ E 支（`crFan7NewEdge_p35`）+ 对角自交支。 -/
private theorem crFan7New_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hdiag : ({v, w} : Set V3) ∉ E) :
    ∀ e2 ∈ (E ∪ {{v, w}}) ∪ {s : Set V3 | ∃ u ∈ V, s = ({u} : Set V3)},
      affGe ({0} : Set V3) ({v, w} : Set V3) ∩ affGe ({0} : Set V3) e2
        = affGe ({0} : Set V3) (({v, w} : Set V3) ∩ e2) := by
  have h0V : (0:V3) ∉ V := hfan.1.1.2.2.2.1
  have hv0 : (0:V3) ≠ v := fun hc => h0V (hc ▸ hv)
  have hw0 : (0:V3) ≠ w := fun hc => h0V (hc ▸ hw)
  intro e2 he2
  rcases he2 with hE2 | hS2
  · rcases hE2 with hE | hD
    · exact crFan7NewEdge_p35 hfan hv hw hwv hsub hEE2 hdiag hE
    · -- e2 = {v, w}：自交
      rw [hD, Set.inter_self ({v, w} : Set V3)]
      exact Set.inter_self _
  · -- 单点支
    obtain ⟨u, huV, huD⟩ := hS2
    rw [huD]
    by_cases huab : u ∈ ({v, w} : Set V3)
    · have hueq : u = v ∨ u = w := by
        rcases Set.mem_insert_iff.mp huab with h | h
        · exact Or.inl h
        · exact Or.inr (Set.mem_singleton_iff.mp h)
      rcases hueq with hue | hue
      · -- u = v：纯锥代数
        rw [hue, Set.inter_singleton_of_mem (by simp : v ∈ ({v, w} : Set V3))]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, hxv⟩
          exact hxv
        · intro hxv
          exact ⟨coneOneSubsetConePair_p35 hv0 hw0 (Ne.symm hwv) hxv, hxv⟩
      · -- u = w：纯锥代数（换序）
        rw [hue, Set.inter_singleton_of_mem (by simp : w ∈ ({v, w} : Set V3))]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, hxw⟩
          exact hxw
        · intro hxw
          rw [Set.pair_comm v w]
          exact ⟨coneOneSubsetConePair_p35 hw0 hv0 hwv hxw, hxw⟩
    · -- u ∉ {v, w}：M1 单点支全闭件
      exact fan7AugSingletonKill_p35 hfan hv hw huV hwv
        (fun hc => huab (by rw [hc]; simp)) (fun hc => huab (by rw [hc]; simp))
        hsub (edgeOfVertex_p35 (V := V) (hEE2 u huV))

/-- **E 槽一行装配（v 面）**：`(v, ρv) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V`
（经 `slotE_ofEE2_p35`）。 -/
theorem crDartV_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hv : v ∈ V) :
    (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
  slotE_ofEE2_p35 hfan.1 hEE2 hv

/-- **E 槽一行装配（w 面）**：`(w, ρw) ∈ dartsOfHyp_p3 (E ∪ {{v,w}}) V`
（同件 `slotE_ofEE2_p35` 换 `v := w`）。 -/
theorem crDartW_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hw : w ∈ V) :
    (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
    rw [Set.pair_comm v w]
    exact slotE_ofEE2_p35 (v := w) (w := v) hfan.1 hEE2 hw

/-- **主件（hfanAug 全闭，public）**：根五前提（`ConvexLocalFan`、`v,w ∈ V`、
`v ≠ w`、`hsub`）+ `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` ⟹ 增广边集
`E ∪ {{v,w}}` 仍为 FAN（经 `PROVE_SLICING_FAN_p35` 装配：hcol 槽 =
`crHcol_p35`，hfan7new 槽 = `crFan7New_p35`，hdiag = `diagNotEdge_p35`）。 -/
theorem crFanAug_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} {v w : V3}
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}) :=
  PROVE_SLICING_FAN_p35 hfan.1.1 hv hw hwv
    (crHcol_p35 hfan hv hw hwv hsub hEE2)
    (crFan7New_p35 hfan hv hw hwv hsub hEE2 (diagNotEdge_p35 hfan hv hw hwv hsub))


-- DISCHARGES（ejrcfjd-dw-CR-cres-w1，2026-10-28）：
-- R-C1：`crHcol_p35`（根五 + hEE2 ⟹ hcol 期望形，楔排除 + 共线正负系数归位）。
-- R-C2：`crFan7NewEdge_p35`（e2 ∈ E 支：含双 = hdiag 排除、含一 = Hit、皆不含 =
--   Disj；开锥核 = `crOpenConeMissEdge_p35` 楔排除 + azim 正缩放 + azimCycle 邻居）
--   与 M1 单点支合成 `crFan7New_p35` ⟹ hfan7new 全形。
-- 主件：`crFanAug_p35`（public）= PROVE_SLICING_FAN_p35 装配 ⟹ FAN 0 V (E∪{{v,w}})。
-- E 槽：`crDartV_p35` / `crDartW_p35`（slotE_ofEE2_p35 一行装配）。

-- ===== lane CR 加项（编排者续批，最低优先级）：crAzimInjNbr_p35（hinjE 邻居方位单射）=====
-- 消费对接：B2a `b2AzimCyclePredInj_p35` 的 `hinj` 槽，实例化 W := EE_p3 u (E ∪ {{v,w}})。
-- 路 = fan7 路（路线 i）：方位相等经 HOL AZIM_EQ（`azim_eq_azim_iff`）给
-- `y2 ∈ affGt {0,u} {y1}`（渲染 y2 = α•y1 + β•u，α > 0）→ β 号定侧 → 邻居点落入
-- 对侧闭锥 → fan7′（crFanAug_p35 的增广扇）交出 cone{u} → 与 fan6′ 非共线矛盾。

/-- 双 apex 开锥渲染：`x ∈ affGt {0, u} {y}` ⟹ `x = a•y + b•u`（`0 < a`）。 -/
private theorem crApexRender_p35 {u y : V3} (hu0 : (0:V3) ≠ u) (huy : u ≠ y)
    (hy0 : (0:V3) ≠ y) {x : V3} (hx : x ∈ affGt ({0, u} : Set V3) ({y} : Set V3)) :
    ∃ a b : ℝ, 0 < a ∧ x = a • y + b • u := by
  rw [affGt, Set.mem_setOf_eq, Affsign] at hx
  obtain ⟨f, hfin, hval, hsgn, hsum⟩ := hx
  have h3 : hfin.toFinset = ({(0:V3), u, y} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h0n : (0:V3) ∉ ({u, y} : Finset V3) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hu0 h'
    · exact hy0 (Finset.mem_singleton.mp h')
  have hun : (u:V3) ∉ ({y} : Finset V3) := fun h =>
    huy (Finset.mem_singleton.mp h)
  have hsumV : ∑ q ∈ hfin.toFinset, f q • q
      = f (0:V3) • (0:V3) + f u • u + f y • y := by
    rw [h3, Finset.sum_insert h0n, Finset.sum_insert hun, Finset.sum_singleton]
    simp [add_assoc]
  rw [hsumV] at hval
  refine ⟨f y, f u, hsgn y (by simp), ?_⟩
  rw [hval]
  module

/-- **加件（hinjE，邻居方位单射）**：根五 + `hEE2` ⟹ 增广边集的每个顶点处，
邻居集上自任一邻居看的方位两两不同（`Set.InjOn (azim 0 u z) (EE_p3 u E′)`）。
机制：方位相等 ⟹（HOL AZIM_EQ `azim_eq_azim_iff`）`y2 ∈ affGt {0,u} {y1}` ⟹
渲染 `y2 = α•y1 + β•u`（`0 < α`）→ β 号定侧，邻居点落入对侧闭锥 → 增广 fan7′
（`crFanAug_p35`）在 `{u,y1},{u,y2}` 对上交出 `affGe {0} {u}` → 该点在 u 射线上，
与 fan6′ 的边非共线矛盾。消费对接：B2a `b2AzimCyclePredInj_p35` 的 `hinj` 槽
（W := EE_p3 u (E ∪ {{v,w}}) 实例化）。 -/
theorem crAzimInjNbr_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∀ u ∈ ⋃₀ (E ∪ {{v, w}}), ∀ z ∈ EE_p3 u (E ∪ {{v, w}}),
      Set.InjOn (azim (0:V3) u z) (EE_p3 u (E ∪ {{v, w}})) := by
  -- 增广扇全量供体
  have hFE' := crFanAug_p35 hfan hv hw hwv hsub hEE2
  have h7' : Kepler.Text.Fan.fan7 0 V (E ∪ {{v, w}}) := hFE'.2.2.2.2.2
  intro u hu z hz y1 hy1 y2 hy2 heq
  by_cases hy12 : y1 = y2
  · exact hy12
  · -- 顶点与邻居点的非退化
    have huV : u ∈ V := hFE'.1 hu
    have hu0 : (0:V3) ≠ u := fun hc => hFE'.2.2.2.1 (hc ▸ huV)
    have hy1E : ({u, y1} : Set V3) ∈ (E ∪ {{v, w}} : Set (Set V3)) := hy1
    have hy2E : ({u, y2} : Set V3) ∈ (E ∪ {{v, w}} : Set (Set V3)) := hy2
    have hy1V' : y1 ∈ V := hFE'.1 (Set.mem_sUnion_of_mem (by simp) hy1E)
    have hy2V : y2 ∈ V := hFE'.1 (Set.mem_sUnion_of_mem (by simp) hy2E)
    have hy10 : (0:V3) ≠ y1 := fun hc => hFE'.2.2.2.1 (hc ▸ hy1V')
    have hy20 : (0:V3) ≠ y2 := fun hc => hFE'.2.2.2.1 (hc ▸ hy2V)
    have hncz : ¬ Collinear3 (0:V3) u z :=
      hFE'.2.2.2.2.1 ({u, z} : Set V3) hz
    have hncy1 : ¬ Collinear3 (0:V3) u y1 :=
      hFE'.2.2.2.2.1 ({u, y1} : Set V3) hy1E
    have hncy2 : ¬ Collinear3 (0:V3) u y2 :=
      hFE'.2.2.2.2.1 ({u, y2} : Set V3) hy2E
    have huy1 : u ≠ y1 := by
      intro h
      rw [← h] at hncy1
      exact hncy1 (collinear3_pair_right (v0 := (0:V3)) (v1 := u) (x := u) rfl)
    have huy2 : u ≠ y2 := by
      intro h
      rw [← h] at hncy2
      exact hncy2 (collinear3_pair_right (v0 := (0:V3)) (v1 := u) (x := u) rfl)
    -- AZIM_EQ：方位相等 ⟹ y2 ∈ affGt {0,u} {y1} ⟹ 渲染 y2 = a•y1 + b•u（0 < a）
    have hmem : y2 ∈ affGt ({0, u} : Set V3) ({y1} : Set V3) :=
      (azim_eq_azim_iff (v0 := (0:V3)) (v1 := u) (w := z) (x := y1) (y := y2)
        hncz hncy1 hncy2).mp heq
    obtain ⟨a, b, ha0, hy2ab⟩ := crApexRender_p35 hu0 huy1 hy10 hmem
    -- fan7′：cone{u,y1} ∩ cone{u,y2} = cone{u}（y1 ≠ y2）
    have hinter : (({u, y1} : Set V3) ∩ ({u, y2} : Set V3)) = ({u} : Set V3) := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨(h | h), h'⟩
        · exact h
        · rcases h' with h'' | h''
          · exact absurd (h''.symm.trans h) huy1
          · exact absurd (h.symm.trans h'') hy12
      · intro h
        exact ⟨Or.inl h, Or.inl h⟩
    have h7pair : affGe ({0} : Set V3) ({u, y1} : Set V3) ∩ affGe ({0} : Set V3)
        ({u, y2} : Set V3) = affGe ({0} : Set V3) ({u} : Set V3) := by
      have h0 := h7' ({u, y1} : Set V3) (Set.mem_union_left _ hy1E)
        ({u, y2} : Set V3) (Set.mem_union_left _ hy2E)
      rw [hinter] at h0
      exact h0
    rcases Classical.em (b < 0) with hneg | hpos
    · -- b < 0：y1 = a⁻¹•y2 + (-a⁻¹b)•u ∈ cone{u,y2}，对称矛盾
      have hb0 : 0 ≤ -(a⁻¹ * b) := by
        have h2 : b * a⁻¹ < 0 := mul_neg_of_neg_of_pos hneg (inv_pos.mpr ha0)
        exact neg_nonneg.mpr (le_of_lt (by rw [mul_comm]; exact h2))
      have hy1cone : y1 ∈ affGe ({0} : Set V3) ({u, y2} : Set V3) := by
        have h0 := kchMemAffGePair_p35 (x := (0:V3)) (u := y2) (v := u) (z := y1)
          (s := a⁻¹)
          (t := -(a⁻¹ * b)) hy20 hu0 huy2.symm (le_of_lt (inv_pos.mpr ha0))
          hb0 (by
            rw [hy2ab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀
              (ne_of_gt ha0), one_smul, add_assoc, neg_smul,
              add_neg_cancel_right, smul_zero, zero_add])
        rw [Set.pair_comm y2 u] at h0
        exact h0
      have hy1self : y1 ∈ affGe ({0} : Set V3) ({u, y1} : Set V3) :=
        kchMemAffGePair_p35 (x := (0:V3)) (u := u) (v := y1) (z := y1)
          (s := 0) (t := 1)
          hu0 hy10 huy1 (by norm_num) (by norm_num) (by simp)
      have hy1u : y1 ∈ affGe ({0} : Set V3) ({u} : Set V3) := by
        rw [← h7pair]
        exact ⟨hy1self, hy1cone⟩
      obtain ⟨r, hr0, hy1r⟩ := affGeOneRender_p35 hu0 hy1u
      exact (hncy1 ((collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := y1)
        (Ne.symm hu0)).mpr ⟨r, by rw [hy1r]; simp⟩)).elim
    · -- 0 ≤ b：y2 ∈ cone{u,y1} ∩ cone{u,y2} = cone{u} ⟹ y2 在 u 射线上，矛盾
      have hβ : (0:ℝ) ≤ b := not_lt.mp hpos
      have hy2cone : y2 ∈ affGe ({0} : Set V3) ({u, y1} : Set V3) := by
        have h0 := kchMemAffGePair_p35 (x := (0:V3)) (u := y1) (v := u) (z := y2)
          (s := a) (t := b) hy10 hu0 huy1.symm (le_of_lt ha0) hβ
            (by rw [hy2ab]; simp)
        rw [Set.pair_comm y1 u] at h0
        exact h0
      have hy2self : y2 ∈ affGe ({0} : Set V3) ({u, y2} : Set V3) :=
        kchMemAffGePair_p35 (x := (0:V3)) (u := u) (v := y2) (z := y2)
          (s := 0) (t := 1)
          hu0 hy20 huy2 (by norm_num) (by norm_num) (by simp)
      have hy2u : y2 ∈ affGe ({0} : Set V3) ({u} : Set V3) := by
        rw [← h7pair]
        exact ⟨hy2cone, hy2self⟩
      obtain ⟨r, hr0, hy2r⟩ := affGeOneRender_p35 hu0 hy2u
      exact (hncy2 ((collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := y2)
        (Ne.symm hu0)).mpr ⟨r, by rw [hy2r]; simp⟩)).elim

-- DISCHARGES（加件，2026-10-28）：
-- `crAzimInjNbr_p35`（hinjE）：消费对接 = B2a `b2AzimCyclePredInj_p35` 的 `hinj`
-- 槽，W := EE_p3 u (E ∪ {{v,w}})；u/z/y1/y2 全部走增广扇 fan6′ 非共线 +
-- AZIM_EQ（azim_eq_azim_iff）+ 渲染定侧 + fan7′ 交锥。


-- ===== merged block: lane F2 (续140 M1e 合并, 编排者) =====

end Kepler.Text
