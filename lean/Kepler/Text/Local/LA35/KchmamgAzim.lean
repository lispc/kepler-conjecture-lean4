/-
Kepler.Text.Local.LA35.KchmamgAzim — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.CardFFSupply

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## KCHMAMG 本体闭合 W2 波（ejrcfjd-kchmam2-w1）：轨道面件 + KOMWBWC 叶件库

来源：LocalAuto5 的 cyclic/SUCCESEOR/POS_DIRECT 波已证语料（localFan_p2 /
rhoNode1_p2 / plane_p2 世界；LA2↔LA1 经 PackingAuto18/20 冲突不可 import），
适配到本文件 `LocalFan`（LocalAuto1 hypermapOfFan 结构版）+ W2 轨道 kit
（`lfUniqueFirst_p35`/`lfVertKit_p35`）。名字对照：`localFan_p2` ↦ `LocalFan`
（外加 `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` 两正则前提，W2 kit 消费序）；
`rhoNode1_p2` ↦ `rhoNode1`；`plane_p2` ↦ `kchPlane_p35`（内联三非共线点张成）；
`{ITER n (rho_node1 FF) v | n ≤ l} = U` ↦
`(fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U`；HOL `ITER n f v` ↦
`f^[n] v`。

本波落地：轨道面件（kchRhoDet/kchDartInV/kchDartInE/kchDartNonColl/kchIterInV/
kchRho2Ne）+ 叶件库（kchCollinear3Cross 三非共线点定平面/叉积消零桥、
kchMixedProdRangeAzim 方位角区间面、kchMemAffGePair affGe witness 形等）+
`kchKOMWBWC_p35`（HOL KOMWBWC 陈述定型 Prop 级）。

残差（kchmam3 装配波，草稿全文 /tmp/kc2w3/kit_draft_full.lean）：
KOMWBWC 两条 azim-cycle 合取的本体面 RHO_NODE_IS_SUCCESEOR_AZIM /
SEQUENCE_OF_RHO_NODE_IS_SUC / V_AZIM_SMALLEST_ELMS / FIRST_AZIM_CYCLE_EQ_RHO_NODE /
AZIM_LAST_POINT_IN_RHO_SET（LA5:2370-2715 语料 ≈300 行 + affGe/affGt 形 API：
WEDGE_GE_EQ_AFF_GE (LA5:2024 ≈200 行)/AZIM_EQ_0_GE_ALT2 (LA5:1951)/
mem_affGe_pair/affGt2_2/affGt_pair_iff/azim_eq_azim_iff_alt/wedge_eq_affGt）；
cyclic-set 面（LOCAL_FAN_IMP_CYCLIC_SET）与 pos-direct 面
（RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT）草稿已移植至最后残点（各 1-2 个
elaboration 细节，见草稿尾注）；`l < CARD FF ⟹ 前 l 迭代两两不同`
（LA5 `la5_orbit_cycle` 面）；OZQVSFF（ll:2056）。
下游 `azimCycle_p3` ε-辨识路线：SUCCESEOR 的严格最小 ⇒ `epsFixed_p35` 唯一化
（免 LocalAuto2 IDENTIFY_AZIM_CYCLE_p2 的 projection 局面）。 -/

/-- 内联 `plane`（sphere.hl:345 / flyspeck_multivariate.ml:305；`KCHMAMG_p35`
平面合取同款）。 -/
def kchPlane_p35 (A : Set V3) : Prop :=
  ∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
    A = affineSpan ℝ ({u, v, w} : Set V3)

/-- `WithLp.toLp` 消零（LA5 `la5_toLp_eq_zero`）。 -/
theorem kchToLpEqZero_p35 {f : Fin 3 → ℝ} :
    (WithLp.toLp 2 f : V3) = 0 ↔ f = 0 := by
  constructor
  · intro h
    simpa [WithLp.ofLp_toLp, WithLp.ofLp_zero] using
      congrArg (fun w : V3 => (w : Fin 3 → ℝ)) h
  · intro h
    subst h
    rfl

/-- 二三换位不变（LA5 `la5_collinear3_swap23`）。 -/
theorem kchCollSwap23_p35 {a b c : V3} :
    Collinear ℝ ({a, b, c} : Set V3) ↔ Collinear ℝ ({a, c, b} : Set V3) := by
  constructor <;> intro h
  · exact Collinear.subset (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) h
  · exact Collinear.subset (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) h

/-- Lagrange 恒等式 `a × (a × b) = (a·b) a − (a·a) b`（Fin 3 逐分量）。 -/
private theorem kchCrossCrossSelf_p35 (a b : Fin 3 → ℝ) :
    crossProduct a (crossProduct a b)
      = (a ⬝ᵥ b) • a - (a ⬝ᵥ a) • b := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem kchRange3_p35 {p q r : V3} :
    Set.range (![p, q, r] : Fin 3 → V3) = ({p, q, r} : Set V3) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl⟩
    fin_cases y <;> simp
  · rintro (h | h | h)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨2, by simp [h]⟩

/-- `affineSpan ℝ {0, a, b}` 成员的二元系数分解（LA5 `la5_pos_affSpan_origin`）。 -/
theorem kchPosAffSpanOrigin_p35 {a b z : V3}
    (hz : z ∈ (affineSpan ℝ ({(0:V3), a, b} : Set V3) : Set V3)) :
    ∃ s t : ℝ, z = s • a + t • b := by
  have hle : affineSpan ℝ ({(0:V3), a, b} : Set V3) ≤
      (Submodule.span ℝ ({a, b} : Set V3)).toAffineSubspace := by
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | hx
    · exact Submodule.zero_mem _
    · rcases hx with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact (Submodule.mem_span_pair).mpr ⟨0, 1, by simp⟩
  obtain ⟨s, t, hs⟩ := Submodule.mem_span_pair.mp (hle hz)
  exact ⟨s, t, hs.symm⟩

/-- 混积循环恒等式 `(a×b)·c = a·(b×c)`（LA5 `la5_dot_cross_cyclic`）。 -/
theorem kchDotCrossCyclic_p35 (a b c : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ c = a ⬝ᵥ (crossProduct b c) := by
  rw [dotProduct_comm, triple_product_permutation c a b]

/-- `π < x < 2π` 处 sin 负（HOL `PI_TO_TWO_PI_NEG_SIN`；LA5:1575）。 -/
private theorem kchPiTwoPiNegSin_p35 : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi →
    Real.sin x < 0 := by
  intro x h1 h2
  have h3 : Real.sin (x - Real.pi) > 0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show Real.sin x = -Real.sin (x - Real.pi) from by
    rw [Real.sin_sub]; simp [Real.cos_pi, Real.sin_pi]]
  linarith

/-- 混积正 ⇒ 方位角 ∈ (0, π)（HOL `MIXED_PROD_POS_IMP_RANGE_AZIM`；LA5:1568，
JBDNJJB 面改走本文件 `kchCrossDotSmulSin_p35`）。 -/
theorem kchMixedProdRangeAzim_p35 {u v w : V3} (hu : u ≠ 0)
    (h1 : ¬ Collinear3 0 u v) (h2 : ¬ Collinear3 0 u w)
    (h3 : 0 < (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)) :
    0 < azim 0 u v w ∧ azim 0 u v w < Real.pi := by
  obtain ⟨t, ht0, ht⟩ := kchCrossDotSmulSin_p35 u v w hu h1
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · exfalso
      rw [← h, zero_mul] at ht
      linarith
  have hsin : 0 < Real.sin (azim 0 u v w) := by
    have h1' : Real.sin (azim 0 u v w)
        = ((crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)) / t := by
      rw [ht]
      field_simp
    rw [h1']
    exact div_pos h3 htpos
  have hge : 0 ≤ azim 0 u v w := azim_nonneg 0 u v w
  have hlt2 : azim 0 u v w < 2 * Real.pi := azim_lt_two_pi 0 u v w
  have hne0 : azim 0 u v w ≠ 0 := by
    intro h0
    rw [h0, Real.sin_zero] at hsin
    norm_num at hsin
  have hnepi : azim 0 u v w ≠ Real.pi := by
    intro h0
    rw [h0, Real.sin_pi] at hsin
    norm_num at hsin
  by_cases hle : Real.pi ≤ azim 0 u v w
  · have hlt : Real.pi < azim 0 u v w := lt_of_le_of_ne hle (Ne.symm hnepi)
    have hneg := kchPiTwoPiNegSin_p35 (azim 0 u v w) hlt hlt2
    linarith
  · exact ⟨lt_of_le_of_ne hge (Ne.symm hne0), lt_of_not_ge hle⟩

/-! ### affGe 成员构件（HOL affGe11/22 面 witness 形） -/

/-! ### 轨道面件（W2 kit 消费） -/

/-- HOL `KOMWBWC`（local_lemmas.hl:1703）陈述定型：局部扇 + 单 ρ-轨道截段
`U = {ρ^[n] v | n ≤ l}` 落在过 0 平面内、轴 `e = v × ρv` ⇒ `U` 成 cyclic 集、
沿环相邻叉积取正、`azim_cycle` 槽位 = ρ-后继。azim 两合取与末点合取的本体
（SUCCESEOR/SEQUENCE/V_AZIM/FIRST/LAST，LA5:2370-2715 语料 + affGe/affGt 形
API WEDGE_GE_EQ_AFF_GE 等）待 kchmam3 装配波；cyclic-set 面（LOCAL_FAN_IMP_
CYCLIC_SET）与 pos-direct 面（RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT）草稿
已移植至最后残点，全文见 /tmp/kc2w3/kit_draft_full.lean。 -/
def kchKOMWBWC_p35 : Prop :=
  ∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)},
    LocalFan V E FF → (∀ u ∈ V, (EE_p3 u E).ncard = 2) →
      ∀ v : V3, v ∈ V → ∀ l : ℕ, ∀ U : Set V3,
        ((fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l) = U →
        ∀ P : Set V3, kchPlane_p35 P → (0:V3) ∈ P → U ⊆ P →
        ∀ e : V3,
          (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
            ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e →
          cyclicSet_p3 U 0 e ∧
            (∀ i : ℕ, i < l →
              0 < ((WithLp.toLp 2 (crossProduct
                  (((rhoNode1 FF)^[i] v : V3) : Fin 3 → ℝ)
                  (((rhoNode1 FF)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ
                ((e : V3) : Fin 3 → ℝ)) ∧
              ∀ x : V3, ∀ n : ℕ, x = (rhoNode1 FF)^[n] v → n < l →
                azimCycle_p3 U 0 e x = rhoNode1 FF x) ∧
            ∀ ls : V3, (rhoNode1 FF)^[l] v = ls →
              (∀ i : ℕ, i < l → ls ≠ (rhoNode1 FF)^[i] v) →
                azimCycle_p3 U 0 e ls = v

/-! ### KCHMAMG 残件收尾（ejrcfjd-kchmam3-w1）：共线↔叉积消零桥、非共线三元组、affGe witness 三件 -/

/-- coe→toLp roundtrip。 -/
private theorem kchCoeRt_p35 (w : V3) :
    (WithLp.toLp 2 (w : Fin 3 → ℝ) : V3) = w :=
  WithLp.toLp_ofLp 2 w

/-- coe 注入。 -/
theorem kchCoeInj_p35 {x y : V3} (h : (x : Fin 3 → ℝ) = (y : Fin 3 → ℝ)) : x = y := by
  have h2 := congrArg (fun f : Fin 3 → ℝ => (WithLp.toLp 2 f : V3)) h
  rw [kchCoeRt_p35, kchCoeRt_p35] at h2
  exact h2

private theorem kchCrossR0_p35 (a : Fin 3 → ℝ) : crossProduct a 0 = 0 := by
  funext i; fin_cases i <;> simp [cross_apply]

private theorem kchCrossL0_p35 (a : Fin 3 → ℝ) : crossProduct 0 a = 0 := by
  funext i; fin_cases i <;> simp [cross_apply]

theorem kchCrossSelf0_p35 (a : Fin 3 → ℝ) : crossProduct a a = 0 := by
  funext i; fin_cases i <;> simp [cross_apply] <;> ring

private theorem kchCrossSmulR_p35 (c : ℝ) (a : Fin 3 → ℝ) : crossProduct a (c • a) = 0 := by
  funext i; fin_cases i <;> simp [cross_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem kchDotSelfPos_p35 {a : Fin 3 → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a := by
  have hunfold : a ⬝ᵥ a = ∑ k ∈ Finset.univ, a k * a k := by
    simp [dotProduct]
  rw [hunfold]
  have h1 : ∀ k ∈ Finset.univ, 0 ≤ a k * a k := fun k _ => mul_self_nonneg _
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact Finset.sum_pos' h1 ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- PIECE 1: kchCollinear3Cross（原点形）。 -/
theorem kchCollinear3Cross_p35 {a b : V3} :
    Collinear ℝ ({(0:V3), a, b} : Set V3)
      ↔ (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) : V3) = 0 := by
  constructor
  · intro hcol
    by_cases ha0 : a = 0
    · rw [ha0]
      exact kchToLpEqZero_p35.mpr (kchCrossL0_p35 _)
    · obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mp hcol
      have hcoe : ((b - (0:V3) : V3) : Fin 3 → ℝ)
          = ((c • (a - (0:V3)) : V3) : Fin 3 → ℝ) :=
        congrArg (fun x : V3 => (x : Fin 3 → ℝ)) hc
      rw [kchCoeSub_p35, kchCoeZero_p35, kchCoeSmul_p35, kchCoeSub_p35, kchCoeZero_p35] at hcoe
      simp only [sub_zero] at hcoe
      exact kchToLpEqZero_p35.mpr (by rw [hcoe]; exact kchCrossSmulR_p35 c (a : Fin 3 → ℝ))
  · intro h0
    have hc0 : crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) = 0 := kchToLpEqZero_p35.mp h0
    by_cases ha0 : a = 0
    · rw [ha0]
      rw [show ({(0:V3), (0:V3), b} : Set V3) = ({0, b} : Set V3) from by
        ext z <;> simp <;> tauto]
      exact collinear_pair ℝ (0:V3) b
    · have ha0' : (a : Fin 3 → ℝ) ≠ 0 := by
        intro hc
        exact ha0 (kchCoeInj_p35 (hc.trans kchCoeZero_p35.symm))
      have hD0 : (a : Fin 3 → ℝ) ⬝ᵥ (a : Fin 3 → ℝ) ≠ 0 :=
        ne_of_gt (kchDotSelfPos_p35 ha0')
      have hL := kchCrossCrossSelf_p35 (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)
      rw [hc0, kchCrossR0_p35] at hL
      have hL2 : ((a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ)) • (a : Fin 3 → ℝ)
          = ((a : Fin 3 → ℝ) ⬝ᵥ (a : Fin 3 → ℝ)) • (b : Fin 3 → ℝ) :=
        sub_eq_zero.mp hL.symm
      have hscal : ((a : Fin 3 → ℝ) ⬝ᵥ (a : Fin 3 → ℝ))⁻¹
            * ((a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ))
          = (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ)
            / (a : Fin 3 → ℝ) ⬝ᵥ (a : Fin 3 → ℝ) := by
        field_simp
      set u : ℝ := (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ)
        / (a : Fin 3 → ℝ) ⬝ᵥ (a : Fin 3 → ℝ) with hu_def
      have hbF : (b : Fin 3 → ℝ) = u • (a : Fin 3 → ℝ) := by
        rw [← hscal, ← smul_smul, hL2, smul_smul, inv_mul_cancel₀ hD0, one_smul]
      have hbV3 : b - (0:V3) = u • (a - (0:V3)) := by
        have h5 : ((b - (0:V3) : V3) : Fin 3 → ℝ)
            = ((u • (a - (0:V3)) : V3) : Fin 3 → ℝ) := by
          rw [kchCoeSub_p35, kchCoeZero_p35, kchCoeSmul_p35, kchCoeSub_p35, kchCoeZero_p35]
          simp only [sub_zero]
          exact hbF
        have h6 := congrArg (fun f : Fin 3 → ℝ => (WithLp.toLp 2 f : V3)) h5
        simpa using h6
      exact (collinear3_iff_smul (v := (0:V3)) (w := a) (w1 := b) ha0).mpr ⟨u, hbV3⟩

/-- PIECE 4: kchMemAffGePair。 -/
theorem kchMemAffGePair_p35 {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v)
    (huv : u ≠ v) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hz : z = (1 - s - t) • x + s • u + t • v) :
    z ∈ affGe ({x} : Set V3) ({u, v} : Set V3) := by
  have hfin : (({x} ∪ {u, v} : Set V3)).Finite := by simp
  have hT : hfin.toFinset = ({x, u, v} : Finset V3) := by
    ext z
    simp
    tauto
  have hmem1 : (x:V3) ∉ ({u, v} : Finset V3) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hxu h'
    · exact hxv (Finset.mem_singleton.mp h')
  have hmem2 : (u:V3) ∉ ({v} : Finset V3) := fun h =>
    huv (Finset.mem_singleton.mp h)
  have hneuv : ¬ (v = u) := fun h => huv h.symm
  have hw1 : (if x = x then (1 - s - t : ℝ) else if x = u then s else t) = 1 - s - t := by
    rw [if_pos rfl]
  have hw2 : (if u = x then (1 - s - t : ℝ) else if u = u then s else t) = s := by
    rw [if_neg (Ne.symm hxu), if_pos rfl]
  have hw3 : (if v = x then (1 - s - t : ℝ) else if v = u then s else t) = t := by
    rw [if_neg (Ne.symm hxv), if_neg hneuv]
  have hw1' : (fun w : V3 => if w = x then (1 - s - t : ℝ) else if w = u then s else t) x
      = 1 - s - t := hw1
  have hw2' : (fun w : V3 => if w = x then (1 - s - t : ℝ) else if w = u then s else t) u
      = s := hw2
  have hw3' : (fun w : V3 => if w = x then (1 - s - t : ℝ) else if w = u then s else t) v
      = t := hw3
  refine ⟨fun w : V3 => if w = x then (1 - s - t : ℝ) else if w = u then s else t,
    hfin, ?_, ?_, ?_⟩
  · rw [hT, Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton,
      hw1', hw2', hw3', ← add_assoc]
    exact hz
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with h1 | h1
    · rw [h1]
      rw [hw2']
      exact hs
    · rw [h1]
      rw [hw3']
      exact ht
  · rw [hT, Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_singleton,
      hw1, hw2, hw3]
    ring
/-! ## KCHMAMG azim 槽装配（ejrcfjd-kchmam4-w1）

来源：LocalAuto5 的 azim-cycle 语料（localFan_p2 / rhoNode1_p2 / plane_p2 /
wedgeGe_p2 世界；LA5:2370-2712 五件 + LA5:123-160/783-860/1124-1430/1650-2230
依赖链）适配到本文件 `LocalFan`（LocalAuto1 hypermapOfFan 结构版）+ W2/W3 kit。
名字对照：`localFan_p2` ↦ `LocalFan`（外加 `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2`
两正则前提）；`rhoNode1_p2` ↦ `rhoNode1`；`plane_p2` ↦ `kchPlane_p35`；
`wedgeGe_p2` ↦ `wedgeGe`（PackingAuto2 同形 def）；`azimCycle_p2` ↦
`azimCycle_p3`；`{(rhoNode1_p2 FF)^[n] v | n ≤ l} = U` ↦
`(fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U`。LA5 依赖件逐名映射：
`FAN_IMP_V_DIFF` ↦ `kchFanVNeApex_p35`（fan2 = apex ∉ V 直取）；
`LOCAL_FAN_CHARACTER_OF_RHO_NODE` ↦ `kchCharLite_p35`（lfVertKit + fan6 两合取，
免 ORD2 半-单位元链）；`LOCAL_FAN_IMP_NOT_SEMI_IDE` ↦ 显式前件 `hno2`
（ρ²z ≠ z；HOL 经 dih2k 面数计数消解，p35 侧轨道-面共轭链留 kchmam5）；
`LOCAL_FAN_RHO_NODE_PROS` ↦ `lfVertKit_p35`；`LOCAL_FAN_IN_FF_IN_ORD_PAIRS` ↦
`kchDartInE_p35`；`COLLINEAR_CROSS_0` ↦ `kchCollinear3Cross_p35`；
`la5_noncol_triple_of_dot_cross_pos` ↦ `kchNoncolTriple5_p35`（五合取版）；
`JBDNJJB` ↦ `kchCrossDotSmulSin_p35`；`SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ` /
`THREE_NOT_COLL_DETER_PLANE`（kchmam3 弃件 kchPlaneDet 的新路线：finrank 骨架
逐字移植）/ `AFF_GE22` / `AZIM_EQ_0_GE_ALT2` / `WEDGE_GE_EQ_AFF_GE` /
`FAN_IN_AFF_GE_IMP_EQ` / `X_IN_AFF_GE11` / `collinear_triple_iff` /
`sum4_azim_fan`（TopologyFan 原名在 import 链内）↦ 本段对应件；
`la5_pos_affSpan_origin` ↦ 栈内 `kchPosAffSpanOrigin_p35`；
`la5_affSpan_origin_mem_span` ↦ 经 `kchPosAffSpanOrigin_p35` 替代；
`LOCAL_FAN_IMP_CYCLIC_SET` 消费面（U 内点与轴非共线）↦ `kchNoncolU_p35`
（plane-det + 混积消元，免 cyclic-set 本体）；`IDENTIFY_AZIM_CYCLE_p2` ↦
`kchAzimCycleEps_p35` + `epsFixed_p35` 严格最小唯一化（W2 头注既定路线）；
`la5_orbit_cycle` 面 ↦ `kchOrbitCycle_p35`（纯迭代周期计数）。

本轮落栈 23 件，全部 private `_p35`、零 sorry。 -/

/-- fan2 直取：扇顶点不在 V 内（LA5 `FAN_IMP_V_DIFF` 面）。 -/
theorem kchFanVNeApex_p35 {V : Set V3} {E : Set (Set V3)}
    (hfan : Kepler.Text.Fan.FAN 0 V E) : ∀ z : V3, z ∈ V → z ≠ (0:V3) := by
  intro z hz he
  exact hfan.2.2.2.1 (he ▸ hz)

/-- 三点共线 ↔ 第三点落两点仿射包 ∨ 前两点重合（LA5 `collinear_triple_iff`
逐字移植）。 -/
private theorem kchCollTripleIff_p35 {x v u : V3} :
    Collinear ℝ ({x, v, u} : Set V3) ↔ u ∈ affineSpan ℝ ({x, v} : Set V3) ∨ x = v := by
  constructor
  · intro hcol
    obtain ⟨p₀, r, hr⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
    obtain ⟨a, ha⟩ := hr x (by simp)
    obtain ⟨b, hb⟩ := hr v (by simp)
    obtain ⟨c, hc⟩ := hr u (by simp)
    simp only [vadd_eq_add] at ha hb hc
    rcases eq_or_ne x v with hx | hx
    · exact Or.inr hx
    · have hba : b - a ≠ 0 := by
        intro h0
        apply hx
        have h2 : x - v = 0 := by
          rw [ha, hb, sub_eq_zero.mp h0]
          abel
        exact sub_eq_zero.mp h2
      refine Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(c - a) / (b - a), ?_⟩)
      have hsub : v - x = (b - a) • r := by rw [hb, ha]; module
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      rw [hsub, smul_smul, div_mul_cancel₀ _ hba, ha, hc]
      module
  · intro h
    rcases h with hmem | hx
    · refine ((collinear_insert_of_mem_affineSpan_pair (p₁ := u) (p₂ := x)
        (p₃ := v) hmem).subset ?_)
      intro z hz; simp at hz ⊢; tauto
    · rw [hx]
      simpa using collinear_pair ℝ v u

/-- 单点仿射楔成员（LA5 `X_IN_AFF_GE11`；kchMemAffGePair witness 风格直构）。 -/
private theorem kchXInAffGe1_p35 (x c : V3) (hcx : c ≠ x) :
    x ∈ affGe ({c} : Set V3) ({x} : Set V3) := by
  have hfin : (({c} ∪ {x} : Set V3)).Finite := by simp
  have hT : hfin.toFinset = ({c, x} : Finset V3) := by
    ext z
    simp
    tauto
  have hmem1 : (c:V3) ∉ ({x} : Finset V3) := fun h => hcx (Finset.mem_singleton.mp h)
  refine ⟨fun w : V3 => if w = x then (1:ℝ) else 0, hfin, ?_, ?_, ?_⟩
  · rw [hT, Finset.sum_insert hmem1, Finset.sum_singleton]
    simp [hcx]
  · intro w _hw
    by_cases hwx : w = x
    · simp [hwx]
    · show 0 ≤ (if w = x then (1:ℝ) else 0)
      rw [if_neg hwx]
  · rw [hT, Finset.sum_insert hmem1, Finset.sum_singleton]
    simp [hcx]

/-- 混积正 ⇒ 三非共线 + azim ∈ (0,π) 五合取（LA5
`la5_noncol_triple_of_dot_cross_pos`；COLLINEAR_CROSS_0 面 ↦
kchCollinear3Cross，MIXED_PROD_POS_IMP_RANGE_AZIM 面 ↦ kchMixedProdRangeAzim）。 -/
theorem kchNoncolTriple5_p35 {a b c : V3}
    (hpos : 0 < (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((c : V3) : Fin 3 → ℝ)) :
    ¬ Collinear ℝ ({(0:V3), a, b} : Set V3) ∧
      ¬ Collinear ℝ ({(0:V3), a, c} : Set V3) ∧
      ¬ Collinear ℝ ({(0:V3), b, c} : Set V3) ∧
      0 < azim 0 c a b ∧ azim 0 c a b < Real.pi := by
  have hab : (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hz
    rw [hz] at hpos
    simp at hpos
  have hncAB : ¬ Collinear ℝ ({(0:V3), a, b} : Set V3) := by
    intro hcon
    exact hab (kchToLpEqZero_p35.mp ((kchCollinear3Cross_p35 (a := a) (b := b)).mp hcon))
  have hdotAC : (crossProduct ((a : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((b : V3) : Fin 3 → ℝ)
      = -((crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((c : V3) : Fin 3 → ℝ)) := by
    have hcbswap : crossProduct ((c : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ)
        = -(crossProduct ((b : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ)) :=
      (cross_anticomm b c).symm
    rw [kchDotCrossCyclic_p35, hcbswap, dotProduct_neg, ← kchDotCrossCyclic_p35 a b c]
  have hac : (crossProduct ((a : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hz
    have h1 : (crossProduct ((a : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((b : V3) : Fin 3 → ℝ) = 0 := by rw [hz]; simp
    rw [hdotAC] at h1
    linarith
  have hncAC : ¬ Collinear ℝ ({(0:V3), a, c} : Set V3) := by
    intro hcon
    exact hac (kchToLpEqZero_p35.mp ((kchCollinear3Cross_p35 (a := a) (b := c)).mp hcon))
  have hbc : (crossProduct ((b : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hz
    have h1 : (crossProduct ((b : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((a : V3) : Fin 3 → ℝ) = 0 := by rw [hz]; simp
    rw [kchDotCrossCyclic_p35, triple_product_permutation b c a, dotProduct_comm] at h1
    linarith
  have hncBC : ¬ Collinear ℝ ({(0:V3), b, c} : Set V3) := by
    intro hcon
    exact hbc (kchToLpEqZero_p35.mp ((kchCollinear3Cross_p35 (a := b) (b := c)).mp hcon))
  have hncCA : ¬ Collinear ℝ ({(0:V3), c, a} : Set V3) := by
    intro hc
    exact hncAC (Collinear.subset (s₁ := ({(0:V3), a, c} : Set V3))
      (s₂ := ({(0:V3), c, a} : Set V3))
      (fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto) hc)
  have hncCB : ¬ Collinear ℝ ({(0:V3), c, b} : Set V3) := by
    intro hc
    exact hncBC (Collinear.subset (s₁ := ({(0:V3), b, c} : Set V3))
      (s₂ := ({(0:V3), c, b} : Set V3))
      (fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto) hc)
  have h4 : 0 < (crossProduct ((c : V3) : Fin 3 → ℝ) ((a : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((b : V3) : Fin 3 → ℝ) := by
    rw [kchDotCrossCyclic_p35, dotProduct_comm]
    exact hpos
  have hcne : c ≠ 0 := by
    intro hcon
    rw [hcon] at h4
    rw [kchCoeZero_p35, kchCrossL0_p35, zero_dotProduct] at h4
    norm_num at h4
  exact ⟨hncAB, hncAC, hncBC,
    (kchMixedProdRangeAzim_p35 (u := c) (v := a) (w := b) hcne hncCA hncCB h4).1,
    (kchMixedProdRangeAzim_p35 (u := c) (v := a) (w := b) hcne hncCA hncCB h4).2⟩

/-- 迭代周期倍点（LA5 `la5_period_mul`）。 -/
theorem kchPeriodMul_p35 {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

/-- 迭代下标模周期归约（LA5 `la5_period_mod`）。 -/
theorem kchPeriodMod_p35 {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hsplit : n / q * q + n % q = n := Nat.div_add_mod' n q
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  calc f^[n] x = f^[n / q * q + n % q] x := by rw [hsplit]
    _ = f^[n / q * q] (f^[n % q] x) := Function.iterate_add_apply f (n / q * q) (n % q) x
    _ = f^[n % q] x := kchPeriodMul_p35 f hqx' (n / q)

/-- 轨道条件下重合迭代给出周期差（LA5 `la5_orbit_key`）。 -/
theorem kchOrbitKey_p35 {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p3 f x = V) {x : α} (hx : x ∈ V) {i j : ℕ}
    (hij2 : i ≤ j) (hij : f^[i] x = f^[j] x) : f^[j - i] x = x := by
  have hEq : j - i + i = j := by omega
  have hy : f^[j] x = f^[j - i] (f^[i] x) := by
    have h := Function.iterate_add_apply f (j - i) i x
    rwa [hEq] at h
  have hmem : ∀ n : ℕ, f^[n] x ∈ V := by
    intro n
    rw [← horb x hx]
    exact ⟨n, rfl⟩
  have hyV : f^[i] x ∈ V := hmem i
  have hxO : x ∈ orbitF_p3 f (f^[i] x) := by rw [horb (f^[i] x) hyV]; exact hx
  obtain ⟨t, hxt⟩ := hxO
  have hfix : f^[j - i] (f^[i] x) = f^[i] x := hy.symm.trans hij.symm
  calc f^[j - i] x = f^[j - i] (f^[t] (f^[i] x)) := by rw [hxt]
    _ = f^[(j - i) + t] (f^[i] x) := (Function.iterate_add_apply f (j - i) t (f^[i] x)).symm
    _ = f^[t + (j - i)] (f^[i] x) := by rw [Nat.add_comm]
    _ = f^[t] (f^[j - i] (f^[i] x)) := Function.iterate_add_apply f t (j - i) (f^[i] x)
    _ = f^[t] (f^[i] x) := by rw [hfix]
    _ = x := hxt

/-- 轨道成有限圈：最小周期 p、前 p 项两两相异且穷尽 V、`V.ncard = p`
（LA5 `la5_orbit_cycle`；纯迭代周期计数，无几何依赖）。 -/
theorem kchOrbitCycle_p35 {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p3 f x = V) {x : α} (hx : x ∈ V) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x ∧
      (∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x) ∧
      ({f^[n] x | n < p} : Set α) = V ∧ V.ncard = p := by
  have hmem : ∀ n : ℕ, f^[n] x ∈ V := by
    intro n
    rw [← horb x hx]
    exact ⟨n, rfl⟩
  have hper : ∃ p : ℕ, 0 < p ∧ f^[p] x = x := by
    have hfx : f x ∈ V := hmem 1
    have hxO : x ∈ orbitF_p3 f (f x) := by rw [horb (f x) hfx]; exact hx
    obtain ⟨n, hn⟩ := hxO
    exact ⟨n + 1, Nat.succ_pos n, by rw [Function.iterate_succ_apply f n x]; exact hn⟩
  have hex : ∃ n, 0 < n ∧ f^[n] x = x := hper
  have hp0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hpx : f^[Nat.find hex] x = x := (Nat.find_spec hex).2
  have hmin : ∀ m : ℕ, 0 < m → m < Nat.find hex → f^[m] x ≠ x :=
    fun m hm0 hmlt hcon => Nat.find_min hex hmlt ⟨hm0, hcon⟩
  have hkey : ∀ i j : ℕ, i ≤ j → f^[i] x = f^[j] x → f^[j - i] x = x :=
    fun i j hle hij' => kchOrbitKey_p35 horb hx hle hij'
  have hdis : ∀ i j : ℕ, i < j → j < Nat.find hex → f^[i] x ≠ f^[j] x := by
    intro i j hij hjp hcon
    exact hmin (j - i) (by omega) (by omega) (hkey i j (Nat.le_of_lt hij) hcon)
  have hset : ({f^[n] x | n < Nat.find hex} : Set α) = V := by
    ext y
    constructor
    · rintro ⟨n, -, rfl⟩
      exact hmem n
    · intro hy
      have hYO : y ∈ orbitF_p3 f x := by rw [horb x hx]; exact hy
      obtain ⟨m, hm⟩ := hYO
      refine ⟨m % Nat.find hex, Nat.mod_lt _ hp0, ?_⟩
      rw [← kchPeriodMod_p35 f hpx m]
      exact hm
  have hcard : V.ncard = Nat.find hex := by
    have himage : ({f^[n] x | n < Nat.find hex} : Set α) =
        (fun n : ℕ => f^[n] x) '' Set.Iio (Nat.find hex) := rfl
    rw [← hset, himage]
    have hInj : Set.InjOn (fun n : ℕ => f^[n] x) (Set.Iio (Nat.find hex)) := by
      intro i hi j hj hcon
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd hcon (hdis i j h (Set.mem_Iio.mp hj))
      · exact h
      · exact absurd hcon.symm (hdis j i h (Set.mem_Iio.mp hi))
    rw [Set.InjOn.ncard_image hInj]
    exact Set.ncard_Iio_nat _
  exact ⟨Nat.find hex, hp0, hpx, hdis, hset, hcard⟩

/-- 三非共线点集含于仿射包 ⇒ 仿射包相等（LA5 `SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ`
逐字移植；`la5_range3` ↦ `kchRange3_p35`）。 -/
private theorem kchSubNotColHullEq_p35 {a b c x y z : V3}
    (hsub : ({a, b, c} : Set V3) ⊆ affineSpan ℝ ({x, y, z} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({x, y, z} : Set V3) = affineSpan ℝ ({a, b, c} : Set V3) := by
  have hAI : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  have hA2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![a, b, c] : Set V3)) = 2 :=
    hAI.finrank_vectorSpan (by norm_num)
  have hK2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![x, y, z] : Set V3)) ≤ 2 :=
    finrank_vectorSpan_range_le ℝ ![x, y, z] (by norm_num)
  have hAK : affineSpan ℝ ({a, b, c} : Set V3) ≤ affineSpan ℝ ({x, y, z} : Set V3) :=
    affineSpan_le.mpr hsub
  have hdirA : (affineSpan ℝ ({a, b, c} : Set V3)).direction
      = vectorSpan ℝ (Set.range ![a, b, c] : Set V3) := by
    rw [direction_affineSpan, ← kchRange3_p35]
  have hdirK : (affineSpan ℝ ({x, y, z} : Set V3)).direction
      = vectorSpan ℝ (Set.range ![x, y, z] : Set V3) := by
    rw [direction_affineSpan, ← kchRange3_p35]
  haveI hfdA : FiniteDimensional ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  haveI hfdK : FiniteDimensional ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  have hfdA2 : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction = 2 := by
    rw [hdirA]
    exact hA2
  have hfdK2 : Module.finrank ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction ≤ 2 := by
    rw [hdirK]
    exact hK2
  have hdirEq : (affineSpan ℝ ({a, b, c} : Set V3)).direction
      = (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hAK)
      (le_antisymm (Submodule.finrank_mono (AffineSubspace.direction_le hAK))
        (hfdK2.trans hfdA2.ge))
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirEq ?_ hAK).symm
  rw [affineSpan_nonempty]
  exact ⟨a, by simp⟩

/-- 三非共线点定平面（LA5 `THREE_NOT_COLL_DETER_PLANE`；kchmam3 弃件
kchPlaneDet 的新路线）。 -/
theorem kchPlaneDet_p35 {P : Set V3} {a b c : V3} (hP : kchPlane_p35 P)
    (hsub : ({a, b, c} : Set V3) ⊆ P)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({a, b, c} : Set V3) = P := by
  obtain ⟨u, v, w, hnc, hPdef⟩ := hP
  have hsub2 : ({a, b, c} : Set V3) ⊆ affineSpan ℝ ({u, v, w} : Set V3) := by
    rw [← hPdef]
    exact hsub
  have h := kchSubNotColHullEq_p35 (a := a) (b := b) (c := c) (x := u) (y := v)
    (z := w) hsub2 hcol
  rw [hPdef, h]

/-- 双双对的 affGe 楔成员四系数刻画（LA5 `AFF_GE22` 逐字移植）。 -/
theorem kchAffGe22_p35 (a b x y : V3) (hdis : Disjoint ({a, b} : Set V3) ({x, y} : Set V3)) :
    affGe ({a, b} : Set V3) ({x, y} : Set V3) =
      {z : V3 | ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧
        aa + bb + xx + yy = 1 ∧ z = aa • a + bb • b + xx • x + yy • y} := by
  have hd' := Set.disjoint_left.mp hdis
  have hax : a ≠ x := fun he => hd' (Set.mem_insert _ _) (by rw [he]; simp)
  have hay : a ≠ y := fun he => hd' (Set.mem_insert _ _) (by rw [he]; simp)
  have hbx : b ≠ x := fun he =>
    hd' (Set.mem_insert_of_mem _ (Set.mem_singleton b)) (by rw [he]; simp)
  have hby : b ≠ y := fun he =>
    hd' (Set.mem_insert_of_mem _ (Set.mem_singleton b)) (by rw [he]; simp)
  ext z
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hval, hpos, hsum⟩
    by_cases hab : a = b
    · by_cases hxy : x = y
      · -- a = b, x = y: 求和集 {a, x}
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hT : hfin.toFinset = ({a, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax]), Finset.sum_singleton] at hval hsum
        refine ⟨f a, 0, f x, 0, hpos x (by simp), by norm_num, by linarith, ?_⟩
        rw [← hab, ← hxy, hval]
        simp
      · -- a = b: 求和集 {a, x, y}
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x, y} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hT : hfin.toFinset = ({a, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax, hay]),
          Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hsum
        refine ⟨f a, 0, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, ?_⟩
        rw [← hab, hval]
        module
    · by_cases hxy : x = y
      · -- x = y: 求和集 {a, b, x}
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, b, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
          tauto
        have hT : hfin.toFinset = ({a, b, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax, hab]),
          Finset.sum_insert (by simp [hbx]), Finset.sum_singleton] at hval hsum
        refine ⟨f a, f b, f x, 0, hpos x (by simp), by norm_num, by linarith, ?_⟩
        rw [← hxy, hval]
        module
      · -- 四点互异
        have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          simp
          tauto
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax, hay, hab]),
          Finset.sum_insert (by simp [hbx, hby]),
          Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hsum
        exact ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith,
          by rw [hval]; abel⟩
  · rintro ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩
    have hfin : (({a, b} : Set V3) ∪ ({x, y} : Set V3)).Finite :=
      ((Set.finite_singleton b).insert a).union ((Set.finite_singleton y).insert x)
    by_cases hab : a = b
    · by_cases hxy : x = y
      · -- a = b, x = y: f 在 {a, x} 上
        have hzy' : z = (aa + bb) • a + (xx + yy) • x := by
          rw [hzy, hab, ← hxy]; module
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hTeq : hfin.toFinset = ({a, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        refine ⟨fun w => if w = x then xx + yy else aa + bb, hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax]), Finset.sum_singleton]
          show z = (if a = x then xx + yy else aa + bb) • a +
            (if x = x then xx + yy else aa + bb) • x
          rw [if_neg hax, if_pos (rfl : x = x)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]; show 0 ≤ (if x = x then (xx + yy : ℝ) else aa + bb)
            rw [if_pos (rfl : x = x)]; linarith
          · rw [hw]; show 0 ≤ (if y = x then (xx + yy : ℝ) else aa + bb)
            rw [if_pos hxy.symm]; linarith
        · rw [hTeq, Finset.sum_insert (by simp [hax]), Finset.sum_singleton]
          show (if a = x then xx + yy else aa + bb) +
            (if x = x then xx + yy else aa + bb) = 1
          rw [if_neg hax, if_pos (rfl : x = x)]
          linarith
      · -- a = b: f 在 {a, x, y} 上
        have hzy' : z = (aa + bb) • a + (xx • x + yy • y) := by
          rw [hzy, hab]; module
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x, y} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hTeq : hfin.toFinset = ({a, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        refine ⟨fun w => if w = x then xx else if w = y then yy else aa + bb,
          hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show z = (if a = x then xx else if a = y then yy else aa + bb) • a +
            ((if x = x then xx else if x = y then yy else aa + bb) • x +
              (if y = x then xx else if y = y then yy else aa + bb) • y)
          rw [if_neg hax, if_neg hay, if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            show 0 ≤ (if x = x then (xx : ℝ) else if x = y then yy else aa + bb)
            rw [if_pos (rfl : x = x)]
            exact hxx
          · rw [hw]
            show 0 ≤ (if y = x then (xx : ℝ) else if y = y then yy else aa + bb)
            rw [if_neg (Ne.symm hxy), if_pos (rfl : y = y)]
            exact hyy
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show (if a = x then xx else if a = y then yy else aa + bb) +
            ((if x = x then xx else if x = y then yy else aa + bb) +
              (if y = x then xx else if y = y then yy else aa + bb)) = 1
          rw [if_neg hax, if_neg hay, if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          linarith
    · by_cases hxy : x = y
      · -- x = y: f 在 {a, b, x} 上
        have hzy' : z = aa • a + (bb • b + (xx + yy) • x) := by
          rw [hzy, ← hxy]; module
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, b, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
          tauto
        have hTeq : hfin.toFinset = ({a, b, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        refine ⟨fun w => if w = x then xx + yy else if w = b then bb else aa,
          hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax, hab]),
            Finset.sum_insert (by simp [hbx]), Finset.sum_singleton]
          show z = (if a = x then xx + yy else if a = b then bb else aa) • a +
            ((if b = x then xx + yy else if b = b then bb else aa) • b +
              (if x = x then xx + yy else if x = b then bb else aa) • x)
          rw [if_neg hax, if_neg hab, if_neg hbx, if_pos (rfl : b = b),
            if_pos (rfl : x = x)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            show 0 ≤ (if x = x then (xx + yy : ℝ) else if x = b then bb else aa)
            rw [if_pos (rfl : x = x)]
            linarith
          · rw [hw]
            show 0 ≤ (if y = x then (xx + yy : ℝ) else if y = b then bb else aa)
            rw [if_pos hxy.symm]
            linarith
        · rw [hTeq, Finset.sum_insert (by simp [hax, hab]),
            Finset.sum_insert (by simp [hbx]), Finset.sum_singleton]
          show (if a = x then xx + yy else if a = b then bb else aa) +
            ((if b = x then xx + yy else if b = b then bb else aa) +
              (if x = x then xx + yy else if x = b then bb else aa)) = 1
          rw [if_neg hax, if_neg hab, if_neg hbx, if_pos (rfl : b = b),
            if_pos (rfl : x = x)]
          linarith
      · -- 四点互异: f 在 {a, b, x, y} 上
        have hzy' : z = aa • a + (bb • b + (xx • x + yy • y)) := by
          rw [hzy]; abel
        have hTeq : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          simp
          tauto
        refine ⟨fun w => if w = x then xx else if w = y then yy else
          if w = b then bb else aa, hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay, hab]),
            Finset.sum_insert (by simp [hbx, hby]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show z = (if a = x then xx else if a = y then yy else if a = b then bb else aa) • a +
            ((if b = x then xx else if b = y then yy else if b = b then bb else aa) • b +
              ((if x = x then xx else if x = y then yy else if x = b then bb else aa) • x +
                (if y = x then xx else if y = y then yy else if y = b then bb else aa) • y))
          rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
            if_pos (rfl : b = b), if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            show 0 ≤ (if x = x then (xx : ℝ) else if x = y then yy else
              if x = b then bb else aa)
            rw [if_pos (rfl : x = x)]
            exact hxx
          · rw [hw]
            show 0 ≤ (if y = x then (xx : ℝ) else if y = y then yy else
              if y = b then bb else aa)
            rw [if_neg (Ne.symm hxy), if_pos (rfl : y = y)]
            exact hyy
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay, hab]),
            Finset.sum_insert (by simp [hbx, hby]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show (if a = x then xx else if a = y then yy else if a = b then bb else aa) +
            ((if b = x then xx else if b = y then yy else if b = b then bb else aa) +
              ((if x = x then xx else if x = y then yy else if x = b then bb else aa) +
                (if y = x then xx else if y = y then yy else if y = b then bb else aa))) = 1
          rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
            if_pos (rfl : b = b), if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          linarith

/-- 线上方位角退化为 0 的两侧等价（LA5 `AZIM_EQ_0_GE_ALT2` 逐字移植；
`collinear_triple_iff` ↦ `kchCollTripleIff_p35`）。 -/
private theorem kchAzimEq0GeAlt2_p35 (v0 v1 w x : V3)
    (hw : ¬ Collinear ℝ ({v0, v1, w} : Set V3)) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have hw' : ¬ Collinear3 v0 v1 w := hw
  have hv0v1 : v0 ≠ v1 := fun he => hw' (collinear3_of_eq he.symm)
  have hw0 : w ≠ v0 := fun he => hw' (collinear3_pair_left he)
  have hw1' : w ≠ v1 := fun he => hw' (collinear3_pair_right he)
  have hdisj : Disjoint ({v0, v1} : Set V3) ({w} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu1 with h | h
    · exact hw0 ((Set.mem_singleton_iff.mp hu2).symm.trans h)
    · exact hw1' ((Set.mem_singleton_iff.mp hu2).symm.trans
        (Set.mem_singleton_iff.mp h))
  by_cases hxc : Collinear ℝ ({v0, v1, x} : Set V3)
  · -- x 在 v0v1 线上：两侧恒真
    have hax0 : azim v0 v1 w x = 0 := by
      unfold azim
      exact if_pos (Or.inr hxc)
    have hline : x ∈ affineSpan ℝ ({v0, v1} : Set V3) := by
      rcases (kchCollTripleIff_p35 (x := v0) (v := v1) (u := x)).mp hxc with h | h
      · exact h
      · exact absurd h hv0v1
    refine ⟨fun _ => ?_, fun _ => hax0⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    rw [mem_affGe_pair hdisj hv0v1]
    refine ⟨1 - t, t, 0, by norm_num, by norm_num, ?_⟩
    rw [AffineMap.lineMap_apply] at ht
    simp only [vsub_eq_sub, vadd_eq_add] at ht
    rw [← ht]
    module
  · -- 非退化 x：经 affGt 版本（azim_eq_zero_iff_alt）与 affGt ⊆ affGe
    rw [azim_eq_zero_iff_alt hw' hxc]
    constructor
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      exact ⟨f, hfin, hval, fun u hu => le_of_lt (hpos u hu), hsum⟩
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      -- 展开求和（支撑集 {v0, v1, w}）；hval0/hsum0 保留原形式供 Affsign 目标使用
      have hval0 := hval
      have hsum0 := hsum
      have hT : hfin.toFinset = ({v0, v1, w} : Finset V3) := by
        ext z
        rw [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        simp [Set.mem_singleton_iff]
        tauto
      rw [hT] at hval hsum
      rw [Finset.sum_insert (by simp [hv0v1, Ne.symm hw0]),
        Finset.sum_insert (by simp [Ne.symm hw1']), Finset.sum_singleton] at hval hsum
      by_cases hfw : f w = 0
      · -- f w = 0：x 落在 v0v1 线上，与 hxc 矛盾（空支）
        exfalso
        have hx2 : x = f v0 • v0 + f v1 • v1 := by rw [hfw] at hval; simpa using hval
        have hfv0 : f v0 = 1 - f v1 := by linarith
        rw [hfv0] at hx2
        have hxmem : x ∈ affineSpan ℝ ({v0, v1} : Set V3) :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨f v1, by
            rw [AffineMap.lineMap_apply]
            simp only [vsub_eq_sub, vadd_eq_add]
            rw [hx2]
            module⟩
        exact hxc ((kchCollTripleIff_p35 (x := v0) (v := v1) (u := x)).mpr
          (Or.inl hxmem))
      · refine ⟨f, hfin, hval0, fun u hu => ?_, hsum0⟩
        rw [Set.mem_singleton_iff] at hu
        rw [hu]
        exact lt_of_le_of_ne (hpos w (by simp)) (Ne.symm hfw)

/-- 闭楔 = 仿射楔（LA5 `WEDGE_GE_EQ_AFF_GE` 逐字移植；`wedgeGe_p2` ↦
`wedgeGe`，`collinear_triple_iff` ↦ `kchCollTripleIff_p35`）。 -/
theorem kchWedgeGeEqAffGe_p35 {v0 v1 w1 w2 : V3} (hlt : azim v0 v1 w1 w2 < Real.pi)
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)) :
    wedgeGe v0 v1 w1 w2 = affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
  have hw1' : ¬ Collinear3 v0 v1 w1 := hw1
  have hw2' : ¬ Collinear3 v0 v1 w2 := hw2
  have hv0v1 : v0 ≠ v1 := fun he => hw1' (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ v0 := fun he => hw1' (collinear3_pair_left he)
  have hw1v1 : w1 ≠ v1 := fun he => hw1' (collinear3_pair_right he)
  have hw2v0 : w2 ≠ v0 := fun he => hw2' (collinear3_pair_left he)
  have hw2v1 : w2 ≠ v1 := fun he => hw2' (collinear3_pair_right he)
  have hdisj12 : Disjoint ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu2 with h2 | h2
    · rcases Set.mem_insert_iff.mp hu1 with h1 | h1
      · exact hw1v0 (h2.symm.trans h1)
      · exact hw1v1 (h2.symm.trans (Set.mem_singleton_iff.mp h1))
    · rcases Set.mem_insert_iff.mp hu1 with h1 | h1
      · exact hw2v0 ((Set.mem_singleton_iff.mp h2).symm.trans h1)
      · exact hw2v1 ((Set.mem_singleton_iff.mp h2).symm.trans
          (Set.mem_singleton_iff.mp h1))
  have hdisj1 : Disjoint ({v0, v1} : Set V3) ({w1} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu1 with h1 | h1
    · exact hw1v0 ((Set.mem_singleton_iff.mp hu2).symm.trans h1)
    · exact hw1v1 ((Set.mem_singleton_iff.mp hu2).symm.trans
        (Set.mem_singleton_iff.mp h1))
  have hdisj2 : Disjoint ({v0, v1} : Set V3) ({w2} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu1 with h1 | h1
    · exact hw2v0 ((Set.mem_singleton_iff.mp hu2).symm.trans h1)
    · exact hw2v1 ((Set.mem_singleton_iff.mp hu2).symm.trans
        (Set.mem_singleton_iff.mp h1))
  -- 单调包：affGe {v0,v1} {w1} / {w2} / affGt {v0,v1} {w1,w2} 均含于 affGe {v0,v1} {w1,w2}
  have hMono1 : ∀ z : V3, z ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    obtain ⟨t1, t2, t3, ht3, hsumt, hzq⟩ := (mem_affGe_pair hdisj1 hv0v1).mp hz
    rw [kchAffGe22_p35 v0 v1 w1 w2 hdisj12]
    exact ⟨t1, t2, t3, 0, ht3, by norm_num, by linarith, by rw [hzq]; simp⟩
  have hMono2 : ∀ z : V3, z ∈ affGe ({v0, v1} : Set V3) ({w2} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    obtain ⟨t1, t2, t3, ht3, hsumt, hzq⟩ := (mem_affGe_pair hdisj2 hv0v1).mp hz
    rw [kchAffGe22_p35 v0 v1 w1 w2 hdisj12]
    exact ⟨t1, t2, 0, t3, by norm_num, ht3, by linarith, by rw [hzq]; simp⟩
  have hMono3 : ∀ z : V3, z ∈ affGt ({v0, v1} : Set V3) ({w1, w2} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    rw [affGt2_2 hdisj12] at hz
    obtain ⟨t1, t2, t3, t4, ht3, ht4, hsumt, hzq⟩ := hz
    rw [kchAffGe22_p35 v0 v1 w1 w2 hdisj12]
    exact ⟨t1, t2, t3, t4, le_of_lt ht3, le_of_lt ht4, hsumt, hzq⟩
  have hMono4 : ∀ z : V3, z ∈ affGt ({v0, v1} : Set V3) ({w2} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hz
    have hzq' : z = (1 - c - h) • v0 + h • v1 + c • w2 := by
      have h2 : z = v0 + (c • (w2 - v0) + h • (v1 - v0)) := by
        rw [← hzq]; module
      rw [h2]; module
    have hz2 : z ∈ affGe ({v0, v1} : Set V3) ({w2} : Set V3) := by
      rw [mem_affGe_pair hdisj2 hv0v1]
      exact ⟨1 - c - h, h, c, le_of_lt hc, by ring, hzq'⟩
    exact hMono2 z hz2
  by_cases hw20 : azim v0 v1 w1 w2 = 0
  · -- 退化：wedgeGe = {azim w1 z = 0} = affGe {v0,v1} {w1}
    ext z
    constructor
    · rintro ⟨hle1, hle2⟩
      rw [hw20] at hle2
      have hz0 : azim v0 v1 w1 z = 0 := le_antisymm hle2 hle1
      exact hMono1 z ((kchAzimEq0GeAlt2_p35 v0 v1 w1 z hw1).mp hz0)
    · rintro hz
      rw [kchAffGe22_p35 v0 v1 w1 w2 hdisj12] at hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := hz
      have hw2m : w2 ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) :=
        (kchAzimEq0GeAlt2_p35 v0 v1 w1 w2 hw1).mp hw20
      obtain ⟨t1, t2, t3, ht3, hsumt, hw2q⟩ := (mem_affGe_pair hdisj1 hv0v1).mp hw2m
      have hyyt : yy * t1 + yy * t2 + yy * t3 = yy := by
        rw [← mul_add, ← mul_add, hsumt, mul_one]
      have hyy3 : 0 ≤ yy * t3 := mul_nonneg hyy ht3
      have hz1m : z ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) := by
        rw [mem_affGe_pair hdisj1 hv0v1]
        refine ⟨aa + yy * t1, bb + yy * t2, xx + yy * t3, by linarith, ?_, ?_⟩
        · linarith
        · rw [hzy, hw2q]
          simp only [smul_add, smul_smul, add_smul]
          abel
      have hz0 : azim v0 v1 w1 z = 0 := (kchAzimEq0GeAlt2_p35 v0 v1 w1 z hw1).mpr hz1m
      refine ⟨azim_nonneg v0 v1 w1 z, ?_⟩
      rw [hw20, hz0]
  · -- 主情形：0 < azim v0 v1 w1 w2 < π
    have h0w2 : 0 < azim v0 v1 w1 w2 :=
      lt_of_le_of_ne (azim_nonneg v0 v1 w1 w2) (Ne.symm hw20)
    ext z
    constructor
    · rintro ⟨hle1, hle2⟩
      by_cases hz0 : azim v0 v1 w1 z = 0
      · exact hMono1 z ((kchAzimEq0GeAlt2_p35 v0 v1 w1 z hw1).mp hz0)
      · have hzlt : 0 < azim v0 v1 w1 z := lt_of_le_of_ne hle1 (Ne.symm hz0)
        have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := by
          intro hcol
          exact hz0 (by
            unfold azim
            exact if_pos (Or.inr hcol))
        by_cases heq : azim v0 v1 w1 z = azim v0 v1 w1 w2
        · -- w2 侧边界
          have hzGt : z ∈ affGt ({v0, v1} : Set V3) ({w2} : Set V3) :=
            (azim_eq_azim_iff_alt hw1' hncz hw2').mp heq
          exact hMono4 z hzGt
        · -- 严格内侧：wedge = affGt {v0,v1} {w1,w2}
          have hzW : z ∈ Kepler.Geom.wedge v0 v1 w1 w2 := by
            simp only [Kepler.Geom.wedge, Set.mem_setOf_eq]
            exact ⟨hncz, hzlt, lt_of_le_of_ne hle2 heq⟩
          have hwEq := wedge_eq_affGt hw1' hw2' h0w2 hlt
          rw [hwEq] at hzW
          exact hMono3 z hzW
    · rintro hz
      rw [kchAffGe22_p35 v0 v1 w1 w2 hdisj12] at hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := hz
      by_cases hyy0 : yy = 0
      · -- w1 侧：azim w1 z = 0
        have hz1m : z ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) := by
          rw [mem_affGe_pair hdisj1 hv0v1]
          refine ⟨aa, bb, xx, hxx, by linarith, ?_⟩
          rw [hyy0] at hzy
          simpa using hzy
        have haz0 : azim v0 v1 w1 z = 0 := (kchAzimEq0GeAlt2_p35 v0 v1 w1 z hw1).mpr hz1m
        refine ⟨azim_nonneg v0 v1 w1 z, ?_⟩
        rw [haz0]
        exact azim_nonneg v0 v1 w1 w2
      · -- yy > 0
        have hyypos : 0 < yy := lt_of_le_of_ne hyy (Ne.symm hyy0)
        by_cases hxx0 : xx = 0
        · -- w2 侧：azim w1 z = azim w1 w2
          have hzy2 : z - v0 = yy • (w2 - v0) + bb • (v1 - v0) := by
            have h1 : z = aa • v0 + bb • v1 + yy • w2 := by
              rw [hxx0] at hzy; simpa using hzy
            have haa : aa = 1 - bb - yy := by
              have hxx1 : xx = 0 := hxx0
              linarith
            rw [haa] at h1
            rw [h1]
            module
          have hzGt : z ∈ affGt ({v0, v1} : Set V3) ({w2} : Set V3) :=
            affGt_pair_iff hv0v1 hw2v0 hw2v1 |>.mpr ⟨yy, hyypos, bb, hzy2⟩
          -- 射线成员推出非共线
          have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := by
            intro hcol
            obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hzGt
            rcases (kchCollTripleIff_p35 (x := v0) (v := v1) (u := z)).mp hcol with
              hmem | h01
            · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
              have ht2 : z - v0 = t • (v1 - v0) := by
                rw [← ht, AffineMap.lineMap_apply]
                simp only [vsub_eq_sub, vadd_eq_add]
                module
              have h3 : c • (w2 - v0) + h • (v1 - v0) = t • (v1 - v0) := by
                rw [← hzq]; exact ht2
              have hstep : c • (w2 - v0) = (t - h) • (v1 - v0) := by
                have h4 : (t - h) • (v1 - v0) = t • (v1 - v0) - h • (v1 - v0) := by
                  rw [sub_smul]
                rw [h4, ← h3]
                abel
              have h5 : c • (w2 - v0) = c • (((t - h) / c) • (v1 - v0)) := by
                rw [smul_smul, mul_comm c ((t - h) / c),
                  div_mul_cancel₀ (t - h) (ne_of_gt hc)]
                exact hstep
              have h6 : w2 - v0 = ((t - h) / c) • (v1 - v0) :=
                smul_right_injective _ (ne_of_gt hc) h5
              have hwm : w2 ∈ affineSpan ℝ ({v0, v1} : Set V3) :=
                mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(t - h) / c, by
                  rw [AffineMap.lineMap_apply]
                  simp only [vsub_eq_sub, vadd_eq_add]
                  rw [← h6]
                  module⟩
              exact hw2 ((kchCollTripleIff_p35 (x := v0) (v := v1) (u := w2)).mpr
                (Or.inl hwm))
            · exact absurd h01 hv0v1
          have heq := (azim_eq_azim_iff_alt hw1' hncz hw2').mpr hzGt
          exact ⟨azim_nonneg v0 v1 w1 z, le_of_eq heq⟩
        · -- 严格内侧
          have hzGt : z ∈ affGt ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
            rw [affGt2_2 hdisj12]
            simp only [Set.mem_setOf_eq]
            exact ⟨aa, bb, xx, yy, lt_of_le_of_ne hxx (Ne.symm hxx0),
              hyypos, hone, hzy⟩
          have hwEq := wedge_eq_affGt hw1' hw2' h0w2 hlt
          rw [← hwEq] at hzGt
          simp only [Kepler.Geom.wedge, Set.mem_setOf_eq] at hzGt
          obtain ⟨-, h1, h2⟩ := hzGt
          exact ⟨le_of_lt h1, le_of_lt h2⟩

/-- 边点楔收缩（LA5 `FAN_IN_AFF_GE_IMP_EQ` 逐字移植）。 -/
theorem kchFanInAffGeImpEq_p35 {x a b v : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Kepler.Text.Fan.FAN x V E) (hv : v ∈ V)
    (he : ({a, b} : Set V3) ∈ E) (hmem : v ∈ affGe ({x} : Set V3) ({a, b} : Set V3)) :
    v = a ∨ v = b := by
  by_cases hcase : v = a ∨ v = b
  · exact hcase
  · exfalso
    have hvx : v ≠ x := fun he2 => hfan.2.2.2.1 (he2 ▸ hv)
    have h7 := hfan.2.2.2.2.2 ({a, b} : Set V3) (Set.mem_union_left _ he) ({v} : Set V3)
      (Set.mem_union_right _ ⟨v, hv, rfl⟩)
    have habv : (({a, b} : Set V3) ∩ {v} : Set V3) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro z hz
      have h1 : z ∈ ({a, b} : Set V3) := hz.1
      have h2 : z = v := hz.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h | h
      · exact hcase (Or.inl (h2.symm.trans h))
      · exact hcase (Or.inr (h2.symm.trans h))
    have hv2 : v ∈ affGe ({x} : Set V3) ({v} : Set V3) := kchXInAffGe1_p35 v x (Ne.symm hvx)
    have hint : v ∈ affGe ({x} : Set V3) ({a, b} : Set V3) ∩
        affGe ({x} : Set V3) ({v} : Set V3) := ⟨hmem, hv2⟩
    rw [h7, habv] at hint
    -- v ∈ affGe {x} ∅ → v = x
    have hcollapse : ∀ z : V3, z ∈ affGe ({x} : Set V3) (∅ : Set V3) → z = x := by
      intro z hz
      simp only [affGe, Set.mem_setOf_eq, Affsign] at hz
      obtain ⟨f, hfin, hval, -, hsum⟩ := hz
      have hTs : hfin.toFinset = ({x} : Finset V3) := by
        ext w
        simpa using hfin.mem_toFinset w
      rw [hTs] at hval hsum
      rw [Finset.sum_singleton] at hsum
      simpa [hsum] using hval
    exact hvx (hcollapse v hint)

/-- ρ-轨道沿平面的沿环正定向（LA5 `RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT`
逐字移植；半-单位元面 `LOCAL_FAN_IMP_NOT_SEMI_IDE` 以显式前件 `hno2` 承载，
HOL 侧经 dih2k 面数计数消解——p35 侧轨道-面共轭链留 kchmam5）。 -/
theorem kchPosDirect_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hno2 : ∀ z : V3, z ∈ V → rhoNode1 FF (rhoNode1 FF z) ≠ z)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ i : ℕ, i < l →
      0 < ((WithLp.toLp 2 (crossProduct
          (((rhoNode1 FF)^[i] v : V3) : Fin 3 → ℝ)
          (((rhoNode1 FF)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)) := by
  have hmemV : ∀ n : ℕ, (rhoNode1 FF)^[n] v ∈ V := kchIterInV_p35 hfanL hEE2 hv
  have hkeep := hfanL
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfanL
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ (0:V3) := fun z hz he2 => hF.2.2.2.1 (he2 ▸ hz)
  have hUmem : ∀ n : ℕ, n ≤ l → (rhoNode1 FF)^[n] v ∈ U := by
    intro n hn
    rw [← hU]
    exact ⟨n, hn, rfl⟩
  -- 基例准备：e ≠ 0 与 e ⬝ e > 0
  have hne0 : e ≠ 0 := by
    intro hz
    refine (kchCharLite_p35 hkeep hEE2 hv).2 ?_
    exact kchCollinear3Cross_p35.mpr (by rw [he, hz])
  have hdotpos : 0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
    refine kchDotSelfPos_p35 ?_
    intro hc
    exact hne0 (kchCoeInj_p35 (hc.trans kchCoeZero_p35.symm))
  intro i
  induction i with
  | zero =>
    intro _
    show 0 < ((WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3))
    rw [he]
    exact hdotpos
  | succ k ih =>
    intro hil
    -- px, py, pz 命名与基本事实
    set px : V3 := (rhoNode1 FF)^[k] v with hpxdef
    set py : V3 := (rhoNode1 FF)^[k + 1] v with hpydef
    set pz : V3 := (rhoNode1 FF)^[k + 2] v with hpzdef
    have hpyeq : rhoNode1 FF px = py :=
      (Function.iterate_succ_apply' (rhoNode1 FF) k v).symm
    have hpyeq2 : rhoNode1 FF py = pz :=
      (Function.iterate_succ_apply' (rhoNode1 FF) (k + 1) v).symm
    have hpxV : px ∈ V := hmemV k
    have hpyV : py ∈ V := hmemV (k + 1)
    have hpzV : pz ∈ V := hmemV (k + 2)
    have hpx0 : px ≠ 0 := hVne0 px hpxV
    have hpy0 : py ≠ 0 := hVne0 py hpyV
    have hpz0 : pz ≠ 0 := hVne0 pz hpzV
    have hpxne0 : (0:V3) ≠ px := fun hcon => hpx0 hcon.symm
    have hpyne0 : (0:V3) ≠ py := fun hcon => hpy0 hcon.symm
    have hpxpy : (px, py) ∈ FF := by
      rw [← hpyeq]
      exact (lfVertKit_p35 hkeep hEE2 hpxV).1
    have hpypz : (py, pz) ∈ FF := by
      rw [← hpyeq2]
      exact (lfVertKit_p35 hkeep hEE2 hpyV).1
    have hpxE : ({px, py} : Set V3) ∈ E :=
      kchDartInE_p35 hkeep hpxpy
    have hpyE : ({py, pz} : Set V3) ∈ E :=
      kchDartInE_p35 hkeep hpypz
    have hnc : ¬ Collinear ℝ ({(0:V3), px, py} : Set V3) := by
      rw [← hpyeq]
      exact (kchCharLite_p35 hkeep hEE2 hpxV).2
    have hnc2 : ¬ Collinear ℝ ({(0:V3), py, pz} : Set V3) := by
      rw [← hpyeq2]
      exact (kchCharLite_p35 hkeep hEE2 hpyV).2
    have hpxne : px ≠ py := by
      intro hcon
      refine hnc ?_
      rw [hcon]
      simpa using collinear_pair ℝ (0:V3) py
    have hpxne2 : px ≠ pz := by
      intro hcon
      refine hno2 px hpxV ?_
      rw [hpyeq, hpyeq2]
      exact hcon.symm
    have hpzne : py ≠ pz := by
      intro hcon
      refine hnc2 ?_
      rw [hcon]
      simpa using collinear_pair ℝ (0:V3) pz
    have hk2 : k + 2 ≤ l := by omega
    -- U/P 成员
    have hsub0 : ({(0:V3), px, py} : Set V3) ⊆ P := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact h0
      · rcases hz with rfl | rfl
        · exact hsub (hUmem k (by omega))
        · exact hsub (hUmem (k + 1) (by omega))
    have hspan : affineSpan ℝ ({(0:V3), px, py} : Set V3) = P :=
      kchPlaneDet_p35 hP hsub0 hnc
    have hpzP : pz ∈ P := hsub (hUmem (k + 2) (by omega))
    obtain ⟨s, w, hpzcombo⟩ := kchPosAffSpanOrigin_p35 (by rw [hspan]; exact hpzP)
    -- IH（像素层换算）
    have ihk : 0 < (crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ) := ih (by omega)
    -- 反对称：py × px = -(px × py)
    have hskew : (crossProduct ((py : V3) : Fin 3 → ℝ) ((px : V3) : Fin 3 → ℝ))
        = -((crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ))) :=
      (cross_anticomm ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ)).symm
    -- 目标换算
    rw [show (WithLp.toLp 2 (crossProduct ((py : V3) : Fin 3 → ℝ)
      ((pz : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)
      = (crossProduct ((py : V3) : Fin 3 → ℝ) ((pz : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ) from rfl]
    have hkey : (crossProduct ((py : V3) : Fin 3 → ℝ) ((pz : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ)
        = -((s:ℝ) * ((crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((e : V3) : Fin 3 → ℝ))) := by
      rw [hpzcombo, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35, kchCrossAdd'_p35,
        kchCrossSmul'_p35, kchCrossSmul'_p35, add_dotProduct, smul_dotProduct,
        smul_dotProduct, kchCrossSelf0_p35, zero_dotProduct, dotProduct_comm,
        hskew, dotProduct_neg, dotProduct_comm]
      ring
    rw [hkey]
    have hcontrad : (0:ℝ) ≤ s → False := by
      intro hsw
      by_cases hw : 0 ≤ w
      · -- w ≥ 0：pz ∈ aff_ge {0} {px,py}，fan7 收缩出 pz = 0
        have hdisj01 : Disjoint ({(0:V3)} : Set V3) ({px, py} : Set V3) := by
          refine Set.disjoint_left.mpr ?_
          intro u hu1 hu2
          rcases Set.mem_insert_iff.mp hu2 with h | h
          · exact hpxne0 ((Set.mem_singleton_iff.mp hu1).symm.trans h)
          · exact hpyne0 ((Set.mem_singleton_iff.mp hu1).symm.trans
              (Set.mem_singleton_iff.mp h))
        have hpzw : pz ∈ affGe ({(0:V3)} : Set V3) ({px, py} : Set V3) := by
          rw [mem_affGe_singleton_pair hdisj01 hpxne]
          refine ⟨1 - s - w, s, w, hsw, hw, by linarith, ?_⟩
          rw [hpzcombo]
          simp
        have hpzself : pz ∈ affGe ({(0:V3)} : Set V3) ({pz} : Set V3) := by
          rw [mem_affGe_singleton (x := (0:V3)) (v := pz) (fun hcon => hpz0 hcon.symm)]
          exact ⟨0, 1, by norm_num, by norm_num, by simp⟩
        have h7 := hF.2.2.2.2.2 ({px, py} : Set V3) (Set.mem_union_left _ hpxE)
          ({pz} : Set V3) (Set.mem_union_right _ ⟨pz, hpzV, rfl⟩)
        have hempty : (({px, py} : Set V3) ∩ {pz} : Set V3) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr ?_
          intro z hz
          obtain ⟨h1, h2⟩ := hz
          rcases Set.mem_insert_iff.mp h1 with h1 | h1
          · exact hpxne2 (h1.symm.trans h2)
          · exact hpzne (h1.symm.trans h2)
        have hint : pz ∈ affGe ({(0:V3)} : Set V3) ({px, py} : Set V3) ∩
            affGe ({(0:V3)} : Set V3) ({pz} : Set V3) := ⟨hpzw, hpzself⟩
        rw [h7, hempty] at hint
        have hcollapse : ∀ z2 : V3, z2 ∈ affGe ({(0:V3)} : Set V3) (∅ : Set V3) →
            z2 = 0 := by
          intro z2 hz2
          simp only [affGe, Set.mem_setOf_eq, Affsign] at hz2
          obtain ⟨f, hfin, hval, -, hsum⟩ := hz2
          have hTs : hfin.toFinset = ({(0:V3)} : Finset V3) := by
            ext w2
            simpa using hfin.mem_toFinset w2
          rw [hTs] at hval hsum
          rw [Finset.sum_singleton] at hsum
          simpa [hsum] using hval
        exact hpz0 (hcollapse pz hint)
      · -- w < 0：s • px ∈ aff_ge {0} {py,pz} ∩ aff_ge {0} {px}，fan7 收缩出 s = 0
        have hwneg : w < 0 := by linarith
        have hdisj2 : Disjoint ({(0:V3)} : Set V3) ({py, pz} : Set V3) := by
          refine Set.disjoint_left.mpr ?_
          intro u hu1 hu2
          rcases Set.mem_insert_iff.mp hu2 with h | h
          · exact hpyne0 ((Set.mem_singleton_iff.mp hu1).symm.trans h)
          · exact hpz0 (h.symm.trans (Set.mem_singleton_iff.mp hu1))
        have hspx1 : s • px ∈ affGe ({(0:V3)} : Set V3) ({py, pz} : Set V3) := by
          rw [mem_affGe_singleton_pair hdisj2 hpzne]
          refine ⟨w, -w, 1, by linarith, by norm_num, by linarith, ?_⟩
          rw [hpzcombo]
          simp
        have hspx2 : s • px ∈ affGe ({(0:V3)} : Set V3) ({px} : Set V3) := by
          rw [mem_affGe_singleton hpxne0]
          refine ⟨1 - s, s, hsw, by linarith, ?_⟩
          simp
        have h7 := hF.2.2.2.2.2 ({py, pz} : Set V3) (Set.mem_union_left _ hpyE)
          ({px} : Set V3) (Set.mem_union_right _ ⟨px, hpxV, rfl⟩)
        have hempty : (({py, pz} : Set V3) ∩ {px} : Set V3) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr ?_
          intro z hz
          obtain ⟨h1, h2⟩ := hz
          rcases Set.mem_insert_iff.mp h1 with h1 | h1
          · exact hpxne (h2.symm.trans h1)
          · exact hpxne2 (h2.symm.trans (Set.mem_singleton_iff.mp h1))
        have hint : s • px ∈ affGe ({(0:V3)} : Set V3) ({py, pz} : Set V3) ∩
            affGe ({(0:V3)} : Set V3) ({px} : Set V3) := ⟨hspx1, hspx2⟩
        rw [h7, hempty] at hint
        have hcollapse : ∀ z2 : V3, z2 ∈ affGe ({(0:V3)} : Set V3) (∅ : Set V3) →
            z2 = 0 := by
          intro z2 hz2
          simp only [affGe, Set.mem_setOf_eq, Affsign] at hz2
          obtain ⟨f, hfin, hval, -, hsum⟩ := hz2
          have hTs : hfin.toFinset = ({(0:V3)} : Finset V3) := by
            ext w2
            simpa using hfin.mem_toFinset w2
          rw [hTs] at hval hsum
          rw [Finset.sum_singleton] at hsum
          simpa [hsum] using hval
        have hspx0 : s • px = 0 := hcollapse (s • px) hint
        rcases smul_eq_zero.mp hspx0 with h0z | h0z
        · -- s = 0：pz = w • py 与 hnc2 矛盾
          refine hnc2 ?_
          rw [kchCollTripleIff_p35 (x := (0:V3)) (v := py) (u := pz)]
          refine Or.inl ?_
          have hpz2 : pz = w • py := by
            rw [h0z] at hpzcombo
            simpa using hpzcombo
          rw [hpz2]
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨w, ?_⟩
          rw [AffineMap.lineMap_apply]
          simp only [vsub_eq_sub, vadd_eq_add]
          simp
        · exact hpx0 h0z
    rcases lt_trichotomy (0:ℝ) s with hs | hs | hs
    · exact absurd (le_of_lt hs) hcontrad
    · exact absurd (le_of_eq hs) hcontrad
    · -- s < 0：目标直取
      rw [show -((s:ℝ) * ((crossProduct ((px : V3) : Fin 3 → ℝ)
          ((py : V3) : Fin 3 → ℝ)) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)))
        = (-s) * ((crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) from by ring]
      exact mul_pos (by linarith) ihk

/-- U 内点与轴 e 非共线（LA5 `LOCAL_FAN_IMP_CYCLIC_SET` +
`CYCLIC_SET_IMP_NOT_COLLINEAR` 的消费面替代：plane-det 定平面 + 混积消元，
免 cyclic-set 本体）。 -/
theorem kchNoncolU_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : (fun n : ℕ => (rhoNode1 FF)^[n] v) '' Set.Iic l = U)
    {P : Set V3} (hP : kchPlane_p35 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) : V3) = e)
    (hdotpos : 0 < (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
    {z : V3} (hzU : z ∈ U) : ¬ Collinear3 0 e z := by
  have hmemV : ∀ n : ℕ, (rhoNode1 FF)^[n] v ∈ V := kchIterInV_p35 hfanL hEE2 hv
  have hkeep := hfanL
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfanL
  have hVne0 : ∀ z2 : V3, z2 ∈ V → z2 ≠ (0:V3) := fun z2 hz2 he2 => hF.2.2.2.1 (he2 ▸ hz2)
  have hUmem : ∀ n : ℕ, n ≤ l → (rhoNode1 FF)^[n] v ∈ U := by
    intro n hn
    rw [← hU]
    exact ⟨n, hn, rfl⟩
  have hne0 : e ≠ 0 := by
    intro hz
    refine (kchCharLite_p35 hkeep hEE2 hv).2 ?_
    exact kchCollinear3Cross_p35.mpr (by rw [he, hz])
  have hzV : z ∈ V := by
    rw [← hU] at hzU
    obtain ⟨k, -, hzk⟩ := hzU
    rw [← hzk]
    exact hmemV k
  by_cases hl0 : l = 0
  · -- l = 0：U = {v}，z = v，混积自消零直驳
    have hzv : z = v := by
      rw [← hU, hl0] at hzU
      obtain ⟨k, hkle, hzk⟩ := hzU
      have hk0 : k = 0 := by
        have hkle2 := Set.mem_Iic.mp hkle
        omega
      rw [hk0] at hzk
      simpa using hzk.symm
    have hzdot0 : (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z : V3) : Fin 3 → ℝ) = 0 := by
      rw [hzv, dotProduct_comm, ← cross_anticomm (rhoNode1 FF v) v, dotProduct_neg,
        dot_cross_self]
      norm_num
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := e) (w1 := z) hne0).mp hcol
    have hcoez : ((z : V3) : Fin 3 → ℝ) = c • ((e : V3) : Fin 3 → ℝ) := by
      have h1 : ((z - (0:V3) : V3) : Fin 3 → ℝ) = ((c • (e - (0:V3)) : V3) : Fin 3 → ℝ) :=
        congrArg (fun x2 : V3 => (x2 : Fin 3 → ℝ)) hc
      rw [kchCoeSub_p35, kchCoeZero_p35, kchCoeSmul_p35, kchCoeSub_p35, kchCoeZero_p35] at h1
      simpa using h1
    rw [hcoez, dotProduct_smul, smul_eq_mul] at hzdot0
    rcases mul_eq_zero.mp hzdot0 with hc0 | hX0
    · rw [hc0, zero_smul] at hcoez
      exact hVne0 z hzV (kchCoeInj_p35 (hcoez.trans kchCoeZero_p35.symm))
    · rw [hX0] at hdotpos
      norm_num at hdotpos
  · -- l ≥ 1：{0, v, ρv} ⊆ P，plane-det 定平面后混积消元
    have hvP : v ∈ P := hsub (hUmem 0 (by omega))
    have hrhoP : rhoNode1 FF v ∈ P := hsub (hUmem 1 (by omega))
    have hncVR : ¬ Collinear ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) := by
      intro hcon
      have hcz := kchToLpEqZero_p35.mp
        ((kchCollinear3Cross_p35 (a := v) (b := rhoNode1 FF v)).mp hcon)
      rw [hcz, zero_dotProduct] at hdotpos
      norm_num at hdotpos
    have hsub0 : ({(0:V3), v, rhoNode1 FF v} : Set V3) ⊆ P := by
      intro z2 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2
      rcases hz2 with rfl | hz2
      · exact h0
      · rcases hz2 with rfl | rfl
        · exact hvP
        · exact hrhoP
    have hspan : affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) = P :=
      kchPlaneDet_p35 hP hsub0 hncVR
    have hzP : z ∈ P := hsub hzU
    have hzdot : (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ ((z : V3) : Fin 3 → ℝ) = 0 :=
      kchCrossDotZero_of_mem_p35 (a := v) (b := rhoNode1 FF v) (by
        rw [← hspan] at hzP
        exact hzP)
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := e) (w1 := z) hne0).mp hcol
    have hcoez : ((z : V3) : Fin 3 → ℝ) = c • ((e : V3) : Fin 3 → ℝ) := by
      have h1 : ((z - (0:V3) : V3) : Fin 3 → ℝ) = ((c • (e - (0:V3)) : V3) : Fin 3 → ℝ) :=
        congrArg (fun x2 : V3 => (x2 : Fin 3 → ℝ)) hc
      rw [kchCoeSub_p35, kchCoeZero_p35, kchCoeSmul_p35, kchCoeSub_p35, kchCoeZero_p35] at h1
      simpa using h1
    rw [hcoez, dotProduct_smul, smul_eq_mul] at hzdot
    rcases mul_eq_zero.mp hzdot with hc0 | hX0
    · rw [hc0, zero_smul] at hcoez
      exact hVne0 z hzV (kchCoeInj_p35 (hcoez.trans kchCoeZero_p35.symm))
    · rw [hX0] at hdotpos
      norm_num at hdotpos

/-- `azimCycle_p3` 的 ε-分支展开（W2 头注既定路线：IDENTIFY_AZIM_CYCLE_p2 的
projection 局面以免除，唯一化走 `epsFixed_p35` 严格最小）。 -/
theorem kchAzimCycleEps_p35 (W : Set V3) (v w p : V3) (hsub : ¬ (W ⊆ {p})) :
    azimCycle_p3 W v w p =
      Classical.epsilon fun u : V3 => u ≠ p ∧ u ∈ W ∧ ∀ q ∈ W, q ≠ p →
        azim v w p u < azim v w p q ∨
          azim v w p u = azim v w p q ∧
            ‖projection (u - v) (w - v)‖ ≤ ‖projection (q - v) (w - v)‖ := by
  rw [azimCycle_p3, if_neg hsub]

end Kepler.Text
