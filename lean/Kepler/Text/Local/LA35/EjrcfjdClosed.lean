/-
Kepler.Text.Local.LA35.EjrcfjdClosed — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.HkirpepCore

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## HK Wave 2：HKIRPEP 链三前沿（C 锥桥 / A OZQVSFF / B 方位单调）

命名 `hk2` 前缀 + `_p35`；纯文末追加；零 sorry。 -/

-- ===== 前沿 C（hkAzimCone_p35）=====

/-- 坐标引理：u 在「f₁-f₂-轴 ax」分解下的 f₁/f₂ 坐标 = (α, β)
（ON 标架点积提取；ax 为轴向量）。 -/
private theorem hk2DotRep_p35 {f1 f2 ax u : V3} {α β δ : ℝ}
    (c1 : (f1 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ) = 1)
    (c2 : (f2 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ) = 1)
    (c12 : (f1 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ) = 0)
    (cax1 : (ax : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ) = 0)
    (cax2 : (ax : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ) = 0)
    (hu : (u : V3) = α • f1 + β • f2 + δ • ax) :
    u ⬝ᵥ f1 = α ∧ u ⬝ᵥ f2 = β := by
  rw [hu]
  constructor
  · have c21 : (f2 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]; exact c12
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
      c1, c21, cax1, smul_eq_mul, mul_one, mul_zero, add_zero]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
      c2, c12, cax2, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

set_option maxHeartbeats 400000 in
/-- 前沿 C：平面扇 dial 桥。x = μ•a + ν•g、dial(x), dial(g) ∈ (0, π)
（e-定向、a-向零点）⟹ ν > 0 ⟹ x ∈ affGt {0,a} {g}。
证法：取 e-同向 ON 标架，双 AzimSpec 展开（a、g 与 a、x），垂直分量
恒等式 ν·r₁·r₂·sin γ = r₁′·r₂′·sin θ（两侧皆正）⟹ ν > 0；
成员 = `affGt_pair_iff` 直构。 -/
theorem hk2AzimCone_p35 : hkAzimCone_p35 := by
  intro e a g x μ ν hnc hx hxp hxl hgp hgl
  -- 非退化
  have ha0 : a ≠ (0:V3) := fun he => hnc (collinear3_of_eq he)
  have hg0 : g ≠ (0:V3) := fun he => hnc (collinear3_pair_left he)
  have hga : g ≠ a := fun he => hnc (collinear3_pair_right he)
  have hncEA : ¬ Collinear3 (0:V3) e a := by
    intro hc
    exact absurd (azimDeg_p35 (Or.inl hc)) (ne_of_gt hxp)
  have hncEX : ¬ Collinear3 (0:V3) e x := by
    intro hc
    exact absurd (azimDeg_p35 (Or.inr hc)) (ne_of_gt hxp)
  have hncEG : ¬ Collinear3 (0:V3) e g := by
    intro hc
    exact absurd (azimDeg_p35 (Or.inr hc)) (ne_of_gt hgp)
  have he0 : e ≠ (0:V3) := fun he => hncEA (collinear3_of_eq he)
  -- 轴标架
  obtain ⟨f1, f2, f3, hON, hve⟩ := exists_on3_eq_smul (e - (0:V3):V3)
    (sub_ne_zero.mpr he0)
  have hax : (e - (0:V3):V3) = dist e (0:V3) • f3 := by
    rw [dist_eq_norm]
    exact hve
  have h13 : (f1 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ) = 0 := hON.2.2.2.2.1
  have h31 : (f3 : Fin 3 → ℝ) ⬝ᵥ (f1 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact h13
  have h23 : (f2 : Fin 3 → ℝ) ⬝ᵥ (f3 : Fin 3 → ℝ) = 0 := hON.2.2.2.2.2.1
  have h32 : (f3 : Fin 3 → ℝ) ⬝ᵥ (f2 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact h23
  have hD1 : (e - (0:V3):V3) ⬝ᵥ f1 = 0 := by
    rw [hve, WithLp.ofLp_smul, smul_dotProduct, h31]
    exact mul_zero _
  have hD2 : (e - (0:V3):V3) ⬝ᵥ f2 = 0 := by
    rw [hve, WithLp.ofLp_smul, smul_dotProduct, h32]
    exact mul_zero _
  have eD1 : (e:V3) ⬝ᵥ f1 = 0 := by
    rw [show (e:V3) = (e - (0:V3):V3) from (sub_zero e).symm]
    exact hD1
  have eD2 : (e:V3) ⬝ᵥ f2 = 0 := by
    rw [show (e:V3) = (e - (0:V3):V3) from (sub_zero e).symm]
    exact hD2
  -- g-方位的 AzimSpec 展开（ψ、γ 槽）
  obtain ⟨γ, hγ⟩ := azimSpec_exists (v := (0:V3)) (w := e) (w1 := a) (w2 := g) hncEA hncEG
  have hγd : azim (0:V3) e a g = γ := azim_eq_of_spec hncEA hncEG hγ
  obtain ⟨h1g, h2g, hframesG⟩ := hγ.2.2
  obtain ⟨ψ, r₁, r₂, hrepG⟩ := hframesG f1 f2 f3 hON hax he0
  have hag := hrepG.1
  have hgr := hrepG.2.1
  have hr₁ := hrepG.2.2.1
  have hr₂ := hrepG.2.2.2
  simp only [sub_zero] at hag hgr
  -- x-方位的 AzimSpec 展开（ψ′、θ 槽）
  obtain ⟨θ, hθ⟩ := azimSpec_exists (v := (0:V3)) (w := e) (w1 := a) (w2 := x) hncEA hncEX
  have hθd : azim (0:V3) e a x = θ := azim_eq_of_spec hncEA hncEX hθ
  obtain ⟨h1x, h2x, hframesX⟩ := hθ.2.2
  obtain ⟨ψ', r₁', r₂', hrepX⟩ := hframesX f1 f2 f3 hON hax he0
  have hag' := hrepX.1
  have hxr := hrepX.2.1
  have hr₁' := hrepX.2.2.1
  have hr₂' := hrepX.2.2.2
  simp only [sub_zero] at hag' hxr
  -- 坐标提取（同一标架）
  obtain ⟨ha1, ha2⟩ := hk2DotRep_p35 (ax := (e:V3)) hON.1 hON.2.1 hON.2.2.2.1 eD1 eD2 hag
  obtain ⟨hg1, hg2⟩ := hk2DotRep_p35 (ax := (e:V3)) hON.1 hON.2.1 hON.2.2.2.1 eD1 eD2 hgr
  obtain ⟨ha1', ha2'⟩ := hk2DotRep_p35 (ax := (e:V3)) hON.1 hON.2.1 hON.2.2.2.1 eD1 eD2 hag'
  obtain ⟨hx1, hx2⟩ := hk2DotRep_p35 (ax := (e:V3)) hON.1 hON.2.1 hON.2.2.2.1 eD1 eD2 hxr
  -- x 坐标的线性性
  have hlin1 : x ⬝ᵥ f1 = μ * (a ⬝ᵥ f1) + ν * (g ⬝ᵥ f1) := by
    rw [hx]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  have hlin2 : x ⬝ᵥ f2 = μ * (a ⬝ᵥ f2) + ν * (g ⬝ᵥ f2) := by
    rw [hx]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  -- 正弦恒等式（dial 以 a-向为零点）
  have sγ : Real.sin γ = Real.sin (ψ + γ) * Real.cos ψ - Real.cos (ψ + γ) * Real.sin ψ := by
    have h := Real.sin_sub (ψ + γ) ψ
    rwa [show (ψ + γ) - ψ = γ from by ring] at h
  have sθ : Real.sin θ = Real.sin (ψ' + θ) * Real.cos ψ' - Real.cos (ψ' + θ) * Real.sin ψ' := by
    have h := Real.sin_sub (ψ' + θ) ψ'
    rwa [show (ψ' + θ) - ψ' = θ from by ring] at h
  -- 垂直分量恒等式
  have key : ν * (r₁ * r₂ * Real.sin γ) = r₁' * r₂' * Real.sin θ := by
    calc ν * (r₁ * r₂ * Real.sin γ)
        = ν * ((g ⬝ᵥ f2) * (a ⬝ᵥ f1) - (g ⬝ᵥ f1) * (a ⬝ᵥ f2)) := by
          rw [sγ, hg2, hg1, ha1, ha2]; ring
      _ = (x ⬝ᵥ f2) * (a ⬝ᵥ f1) - (x ⬝ᵥ f1) * (a ⬝ᵥ f2) := by
          rw [hlin1, hlin2]; ring
      _ = r₁' * r₂' * Real.sin θ := by
          rw [sθ, hx2, hx1, ha1', ha2']; ring
  -- ν > 0
  have hγpos : 0 < γ := by rw [← hγd]; exact hgp
  have hγlt : γ < Real.pi := by rw [← hγd]; exact hgl
  have hθpos : 0 < θ := by rw [← hθd]; exact hxp
  have hθlt : θ < Real.pi := by rw [← hθd]; exact hxl
  have hS : (0:ℝ) < r₁ * r₂ * Real.sin γ :=
    mul_pos (mul_pos hr₁ hr₂) (Real.sin_pos_of_pos_of_lt_pi hγpos hγlt)
  have hT : (0:ℝ) < r₁' * r₂' * Real.sin θ :=
    mul_pos (mul_pos hr₁' hr₂') (Real.sin_pos_of_pos_of_lt_pi hθpos hθlt)
  have hνpos : 0 < ν := by
    by_contra hc
    have h1 : ν * (r₁ * r₂ * Real.sin γ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) hS.le
    linarith
  -- 开锥成员
  refine (affGt_pair_iff (v0 := (0:V3)) (v1 := a) (x := g) (y := x) (Ne.symm ha0)
    hg0 hga).mpr ⟨ν, hνpos, μ, ?_⟩
  have hx2' : (x - (0:V3):V3) = ν • (g - (0:V3):V3) + μ • (a - (0:V3):V3) := by
    simp only [sub_zero]
    rw [hx]
    module
  exact hx2'


-- ===== 前沿 A（hkOzqvsff_p35）=====

set_option maxHeartbeats 400000 in
/-- 前沿 A：HOL `OZQVSFF`（local_lemmas.hl:2056）抽象渲染。
证法：`b2AzimSmulPi_p35` 出对径轴 π（w = c•v, c<0 特例，免 LDURDPN 全形）；
`kchDartNonColl_p35`（fan6）出 ρu/ιu 离轴；`azimInFan_two_p35`/
`wedgeInFanGe_two_p35` 把凸性两合取塌缩到二点邻居集的 azim/wedge；
`azimAddTriple_p35` 双案夹出 dial(v) = 0（或 dial(w) = 0）与
azim 0 u (ρu) (ιu) = π；`azim_eq_zero_iff` 出 ρu ∈ affGt {0,u} {v/w}
（结论 2），`azim_eq_azim_iff` 出 w（或 v）∈ affGt {0,u} {ιu}
⟹ ιu 落 span{u, v}（结论 3）。 -/
theorem hk2Ozqvsff_p35 : hkOzqvsff_p35 := by
  intro V E FF hfan hEE2 v w u hv hw hu huv huw hcw hu0 hnc0vu
  obtain ⟨c, hc0, hcw⟩ := hcw
  have hlf : LocalFan V E FF := hfan.1
  have hconv := hfan.2
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have hv0 : v ≠ (0:V3) := fun he => h0V (he ▸ hv)
  have hw0 : w ≠ (0:V3) := fun he => h0V (he ▸ hw)
  have h0u : (0:V3) ≠ u := Ne.symm hu0
  obtain ⟨hdart, hivdart, -, hivV, hEEu, hriv⟩ := lfVertKit_p35 hlf hEE2 hu
  -- fan6：dart 过 0 非共线（注记：不用 set 命名 ρu/ιu——set 的 let-绑定会
  -- 让 whnf 穿透 rhoNode1 的 epsilon 展开，KCHMAMG 同款确定性超时）
  -- 注记：kchDartNonColl 不可带 ρu-注解直接用（unifier 对 d.2 =?= ρu 会
  -- 无界 whnf，KCHMAMG 同款确定性超时）；先无注解 have 再定形。
  have hncR0 := kchDartNonColl_p35 hlf hdart
  have hncR : ¬ Collinear3 (0:V3) u (rhoNode1 FF u) := hncR0
  have hncI0 := kchDartNonColl_p35 hlf hivdart
  have hsetUI : ({(0:V3), ivsRhoNode1 FF u, u} : Set V3)
      = ({(0:V3), u, ivsRhoNode1 FF u} : Set V3) := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hncI : ¬ Collinear3 (0:V3) u (ivsRhoNode1 FF u) :=
    fun hc => (hncI0 : ¬ Collinear ℝ ({(0:V3), ivsRhoNode1 FF u, u} : Set V3))
      (by rw [hsetUI]; exact hc)
  have hsetVU : ({(0:V3), v, u} : Set V3) = ({(0:V3), u, v} : Set V3) := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hncUV : ¬ Collinear3 (0:V3) u v := by
    intro hc
    apply hnc0vu
    show Collinear ℝ ({(0:V3), v, u} : Set V3)
    rw [hsetVU]
    exact hc
  -- w = c•v（c<0）⟹ ¬Coll3 0 u w；对径轴 π
  have hcne : c ≠ 0 := ne_of_lt hc0
  have hncUW : ¬ Collinear3 (0:V3) u w := by
    intro hc
    obtain ⟨t, ht⟩ := (collinear3_iff_smul hu0).mp hc
    simp only [sub_zero] at ht
    have hcv : (t:ℝ) • (u:V3) = (c:ℝ) • v := ht.symm.trans hcw
    have h5 := congrArg (fun q : V3 => (c⁻¹:ℝ) • q) hcv
    rw [inv_smul_smul₀ hcne, smul_smul] at h5
    apply hncUV
    exact (collinear3_iff_smul hu0).mpr ⟨c⁻¹ * t, by rw [sub_zero, sub_zero, ← h5]⟩
  have hpi : azim (0:V3) u v w = Real.pi := by
    rw [hcw]
    exact b2AzimSmulPi_p35 c hc0 hncUV
  have hpiWV : azim (0:V3) u w v = Real.pi := by
    rw [azim_compl hncUV hncUW, hpi, if_neg (by simp)]
    ring
  -- 凸性两合取塌缩到二点邻居集
  have hwedge1 : V ⊆ wedgeGe (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u) := by
    have h1 := wedgeInFanGe_two_p35 (p := (u, rhoNode1 FF u)) (b := rhoNode1 FF u)
      (c := ivsRhoNode1 FF u) hEEu hriv rfl
    have h2 : V ⊆ wedgeInFanGe (u, rhoNode1 FF u) E := (hconv (u, rhoNode1 FF u) hdart).2
    rwa [h1] at h2
  have hdialI : azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u) ≤ Real.pi := by
    have h1 := azimInFan_two_p35 (p := (u, rhoNode1 FF u)) (b := rhoNode1 FF u)
      (c := ivsRhoNode1 FF u) hEEu hriv rfl
    have h2 : azimInFan (u, rhoNode1 FF u) E ≤ Real.pi := (hconv (u, rhoNode1 FF u) hdart).1
    rwa [h1] at h2
  have hdv : 0 ≤ azim (0:V3) u (rhoNode1 FF u) v ∧
      azim (0:V3) u (rhoNode1 FF u) v ≤
        azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u) := by
    have h := hwedge1 hv
    simp only [wedgeGe, Set.mem_setOf_eq] at h
    exact h
  have hdw : 0 ≤ azim (0:V3) u (rhoNode1 FF u) w ∧
      azim (0:V3) u (rhoNode1 FF u) w ≤
        azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u) := by
    have h := hwedge1 hw
    simp only [wedgeGe, Set.mem_setOf_eq] at h
    exact h
  -- ιu 非退化（结论 3 的 affGt 条件）
  have hiv0 : ivsRhoNode1 FF u ≠ (0:V3) := fun he => h0V (he ▸ hivV)
  have hivu : ivsRhoNode1 FF u ≠ u := by
    intro he
    apply hncI
    rw [he]
    exact collinear3_pair_right (rfl : u = u)
  -- 结论 3 换算器：target = ct•v 落 {0,u}-ιu 锥 ⟹ ιu 落 span{u, v}
  have key3 : ∀ ct c' h' : ℝ, ct ≠ 0 → 0 < c' →
      ct • v = c' • (ivsRhoNode1 FF u) + h' • u →
      ∃ ω' s' : ℝ, ivsRhoNode1 FF u = ω' • u + s' • v := by
    intro ct c' h' hct0 hc'0 hmem
    refine ⟨-(c'⁻¹ * h'), c'⁻¹ * ct, ?_⟩
    have h8 : c' • (ivsRhoNode1 FF u) = ct • v - h' • u := by
      rw [eq_sub_iff_add_eq]
      exact hmem.symm
    have h9 : ivsRhoNode1 FF u = ((c'⁻¹:ℝ)) • (c' • ivsRhoNode1 FF u) := by
      rw [inv_smul_smul₀ (ne_of_gt hc'0)]
    rw [h9, h8, smul_sub]
    module
  -- 双案夹逼
  rcases le_total (azim (0:V3) u (rhoNode1 FF u) v)
      (azim (0:V3) u (rhoNode1 FF u) w) with hle | hle
  · -- 案 A：dial(v) ≤ dial(w)：dial(v) = 0、dial(ιu) = dial(w) = π
    have hadd := azimAddTriple_p35 (x := (0:V3)) (v := u) (u := rhoNode1 FF u)
      (w1 := v) (w2 := w) hu0 hncR hncUV hncUW hle
    rw [hpi] at hadd
    have hvz : azim (0:V3) u (rhoNode1 FF u) v = 0 := by
      have h1 := hdw.2.trans hdialI
      linarith
    have hivpi : azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u) = Real.pi := by
      have h1 := hdw.2.trans hdialI
      linarith
    have hdwpi : azim (0:V3) u (rhoNode1 FF u) w = Real.pi := by
      rw [hadd, hvz]; ring
    refine ⟨hivpi, ?_, ?_⟩
    · -- 结论 2：ρu ∈ affGt {0,u} {v} ⟹ ρu = ω•u + s•v
      obtain ⟨s, hs0, ωr, hm2⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := u) (x := v) (y := rhoNode1 FF u) h0u hv0
          (Ne.symm huv)).mp ((azim_eq_zero_iff hncR hncUV).mp hvz)
      have h2 : (rhoNode1 FF u) = s • v + ωr • u := by simpa only [sub_zero] using hm2
      exact ⟨ωr, s, by rw [h2]; module⟩
    · -- 结论 3：w ∈ affGt {0,u} {ιu} ⟹ ιu = ω•u + s•v
      have hweq : azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u)
          = azim (0:V3) u (rhoNode1 FF u) w := by rw [hivpi, hdwpi]
      obtain ⟨c', hc'0, h', hmW⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := u) (x := ivsRhoNode1 FF u) (y := w)
          h0u hiv0 hivu).mp ((azim_eq_azim_iff hncR hncI hncUW).mp hweq)
      have hw' : (w:V3) = c' • (ivsRhoNode1 FF u) + h' • u := by
        simpa only [sub_zero] using hmW
      exact key3 c c' h' hcne hc'0 (by rw [← hcw]; exact hw')
  · -- 案 B：dial(w) ≤ dial(v)：dial(w) = 0、dial(ιu) = dial(v) = π
    have hadd := azimAddTriple_p35 (x := (0:V3)) (v := u) (u := rhoNode1 FF u)
      (w1 := w) (w2 := v) hu0 hncR hncUW hncUV hle
    rw [hpiWV] at hadd
    have hwz : azim (0:V3) u (rhoNode1 FF u) w = 0 := by
      have h1 := hdv.2.trans hdialI
      linarith
    have hivpi : azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u) = Real.pi := by
      have h1 := hdv.2.trans hdialI
      linarith
    have hdvpi : azim (0:V3) u (rhoNode1 FF u) v = Real.pi := by
      rw [hadd, hwz]; ring
    refine ⟨hivpi, ?_, ?_⟩
    · -- 结论 2：ρu ∈ affGt {0,u} {w} ⟹ ρu = ω•u + s•v
      obtain ⟨s, hs0, ωr, hm2⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := u) (x := w) (y := rhoNode1 FF u) h0u hw0
          (Ne.symm huw)).mp ((azim_eq_zero_iff hncR hncUW).mp hwz)
      have h2 : (rhoNode1 FF u) = s • w + ωr • u := by simpa only [sub_zero] using hm2
      refine ⟨ωr, s * c, ?_⟩
      rw [h2, hcw, smul_smul]
      module
    · -- 结论 3：v ∈ affGt {0,u} {ιu} ⟹ ιu = ω•u + s•v
      have hweq : azim (0:V3) u (rhoNode1 FF u) (ivsRhoNode1 FF u)
          = azim (0:V3) u (rhoNode1 FF u) v := by rw [hivpi, hdvpi]
      obtain ⟨c'', hc''0, h'', hmV⟩ :=
        (affGt_pair_iff (v0 := (0:V3)) (v1 := u) (x := ivsRhoNode1 FF u) (y := v)
          h0u hiv0 hivu).mp ((azim_eq_azim_iff hncR hncI hncUV).mp hweq)
      have hv' : (v:V3) = c'' • (ivsRhoNode1 FF u) + h'' • u := by
        simpa only [sub_zero] using hmV
      exact key3 1 c'' h'' one_ne_zero hc''0 (by rw [one_smul]; exact hv')


-- ===== merged block: lane HK3 (续147 M2 合并, 编排者) =====

-- ===== 车道 HK3 (ejrcfjd-dw-HK3-mono-w1, 2026-10-28)：前沿 B `hkAzimMono_p35` 全闭 =====
-- ===== + 无门非共线终件 `hk3SliceNoncollinear_p35`（HKIRPEP 非共线全链闭）。 =====

/- 本块渲染架构（HK2 DELIVERY §3 七步蓝图逐字执行；新件名 `hk3` 前缀 + `_p35`）：

- **步骤 1（现成件）**：`kchOrbitCycle_p35 (kchOrbitMapV_p35 …)` 出轨道周期 p =
  V.ncard，n < p 即窗口 [0,n] 两两相异；
- **步骤 2（现成件）**：件1 `hkInteriorAnglePi_p35`（模前沿 A，HK2 已闭）出步进引擎
  ρz = ω•z + s•a，件2 `hkHalfCircularPlane_p35` 平面化：∀ m ≤ n, ρ^[m]a 落
  span{a, ρa}；
- **步骤 3**：e := a × ρa（toLp-coe 形，对齐 `kchAzimSequence_p35` 的 he 槽 = rfl）；
  e ≠ 0（kchCollinear3Cross）+ e ⬝ a = e ⬝ ρa = 0（kchDotCrossCyclic 换位 +
  kchCrossSelf0）⟹ ¬Coll3 0 e a / ¬Coll3 0 e ρa（正交辅件 hk3OrthNoncol_p35）；
- **步骤 4（现成件 + 一线换位）**：dial(a) = 0（azim_self）；b = c•a（c < 0，
  Collinear 排正支 `hkFan7RayKill_p35`）⟹ dial(b) = π（`b2AzimSmulPi_p35`，
  前沿 A 同件）；dial(ρa) ∈ (0, π)（`kchMixedProdRangeAzim_p35`：混积换位
  (e×a)⬝ρa = (a×ρa)⬝e = e⬝e > 0，免 AzimSpec 帧）；
- **步骤 5+6（步进引擎 + 窗口单调；核心）**：`kchAzimSequence_p35`（KCHMAMG 面 =
  HOL `SEQUENCE_OF_RHO_NODE_IS_SUC` 港件，LA35Pre 现成）：窗口
  U = {ρ^[k]a | k ≤ n} ⊆ 平面 P := affineSpan {0, a, ρa}（件2 系数 +
  affineSpan_insert_zero 渲染）+ hno2（`kchNoTwoV_p35`）在 y := a 处给出方位梯
  dial(z_k) < dial(z_{k+1})（1 ≤ k ≤ n−1）；基步 0 < dial(z_1) 由步骤 4 混积；
  严格递增链归纳（hchain）⟹ ∀ k < m ≤ n 严格小于；终点 dial(z_n) = π 自动封顶，
  无 overshoot 分析（蓝图 §3 步骤 6 同款）；
- **终件** `hk3SliceNoncollinear_p35`（public 一行装配）：
  `hkSliceNoncollinearFull_p35 hk2Ozqvsff_p35 hk3AzimMono_p35 hk2AzimCone_p35
  hfan hv hw hwv hsub hEE2` —— 根五 + hEE2 无门非共线全链闭。

WHNF 陷阱遵循 HK2 DELIVERY §2：rhoNode1 全拼写不用 set；本块不触 AzimSpec 帧
函数（混积面替代）。零 sorry；既有行零改动（纯文末追加）。 -/

/-- 正交辅件：x ≠ 0、y ≠ 0 且 `y ⬝ x = 0` ⟹ `¬ Collinear3 0 x y`
（Collinear 排 0-支：y = t•x 与 y ⬝ x = t(x⬝x) = 0 矛盾）。 -/
private theorem hk3OrthNoncol_p35 (x y : V3) (hx : x ≠ (0:V3)) (hy : y ≠ (0:V3))
    (h : (y : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) : ¬ Collinear3 (0:V3) x y := by
  intro hcon
  obtain ⟨t, ht⟩ := (collinear3_iff_smul hx).mp hcon
  have ht' : y = t • x := by simpa only [sub_zero] using ht
  have h1 : (y : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ)
      = t * (((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ)) := by
    rw [ht']
    simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
  have hxcoe : ((x : V3) : Fin 3 → ℝ) ≠ 0 := fun hz => hx (kchCoeInj_p35 hz)
  have he2 : 0 < ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) := kchDotSelfPos_p35 hxcoe
  have ht0 : t = 0 := by
    rw [h1] at h
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt he2)
  rw [ht0, zero_smul] at ht'
  exact hy ht'

set_option maxHeartbeats 400000 in
/-- 前沿 B：Lunar 对径轨道段的方位角单调（HOL `RHO_NODE1_MONO_WITH_AZIM`
ll:4557 轨道段窗口形 + 终点平角 `azim 0 e a b = π`；e 为轨道平面法向
`a × ρa`，toLp-coe 形）。证法 = HK2 DELIVERY §3 蓝图：步骤 1–5 全现成件
（kchOrbitCycle / 件1 / 件2 / hkFan7RayKill / b2AzimSmulPi /
kchMixedProdRangeAzim），核心单调由 KCHMAMG 面 `kchAzimSequence_p35`
（HOL `SEQUENCE_OF_RHO_NODE_IS_SUC` 港件）在 y := a 处一次给出方位梯；
严格递增链 + 终点 π 封顶。 -/
theorem hk3AzimMono_p35 : hkAzimMono_p35 := by
  intro V E FF hfan hEE2 a b ha hb hab hL hcol n hn hnW hn2
  have hlf : LocalFan V E FF := hfan.1
  have h0V : (0:V3) ∉ V := hlf.1.2.2.2.1
  have ha0 : a ≠ (0:V3) := fun he => h0V (by rw [← he]; exact ha)
  -- 步骤1：轨道窗口 [0,n] 两两相异
  obtain ⟨p, -, -, hdis, -, hpV⟩ := kchOrbitCycle_p35 (kchOrbitMapV_p35 hlf hEE2) ha
  have hnp : n < p := by rw [← hpV]; exact hn
  have hdisW : ∀ i j : ℕ, i < j → j ≤ n → (rhoNode1 FF)^[i] a ≠ (rhoNode1 FF)^[j] a :=
    fun i j hij hjn => hdis i j hij (lt_of_le_of_lt hjn hnp)
  -- 步骤4a：b 的负系数形（Collinear 排正支 fan7）
  obtain ⟨c, hcw⟩ := (collinear3_iff_smul ha0).mp hcol
  have hcw' : b = c • a := by simp only [sub_zero] at hcw; exact hcw
  have hb0 : b ≠ (0:V3) := fun he => h0V (by rw [← he]; exact hb)
  have hc0 : c < 0 := by
    by_cases h : (0:ℝ) ≤ c
    · exact (hkFan7RayKill_p35 hfan ha hb hab hb0 ⟨c, h, hcw'⟩).elim
    · exact lt_of_not_ge h
  -- 步骤3：e := a × ρa（toLp-coe 形；非退化 + 双正交）
  have hkit := nlLunarKitA1_p35 hlf hEE2 ha h0V
  have he0 : (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) : V3) ≠ (0:V3) := by
    intro hz
    exact hkit.2.2 (kchCollinear3Cross_p35.mpr hz)
  have hxc0 : (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) ≠ 0 :=
    fun hz => he0 (kchToLpEqZero_p35.mpr hz)
  have hecoe : (((WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) : V3)) : Fin 3 → ℝ)
      = crossProduct (a : Fin 3 → ℝ) ((rhoNode1 FF a : V3) : Fin 3 → ℝ) := rfl
  have h0 : (crossProduct (a : Fin 3 → ℝ) ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) ⬝ᵥ
      (a : Fin 3 → ℝ) = 0 := by
    rw [kchDotCrossCyclic_p35 (a : Fin 3 → ℝ) ((rhoNode1 FF a : V3) : Fin 3 → ℝ)
      (a : Fin 3 → ℝ), dotProduct_comm,
      kchDotCrossCyclic_p35 ((rhoNode1 FF a : V3) : Fin 3 → ℝ) (a : Fin 3 → ℝ)
        (a : Fin 3 → ℝ), kchCrossSelf0_p35 (a : Fin 3 → ℝ), dotProduct_zero]
  have hdotA : (a : Fin 3 → ℝ) ⬝ᵥ (((WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) : V3)) : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact h0
  have hG : (crossProduct (a : Fin 3 → ℝ) ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ) = 0 := by
    rw [kchDotCrossCyclic_p35 (a : Fin 3 → ℝ) ((rhoNode1 FF a : V3) : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ),
      kchCrossSelf0_p35 ((rhoNode1 FF a : V3) : Fin 3 → ℝ), dotProduct_zero]
  have hdotG : ((rhoNode1 FF a : V3) : Fin 3 → ℝ) ⬝ᵥ (((WithLp.toLp 2 (crossProduct
      (a : Fin 3 → ℝ) ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) : V3)) : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]; exact hG
  have hncEA : ¬ Collinear3 (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a :=
    hk3OrthNoncol_p35 _ a he0 ha0 hdotA
  have hncEG : ¬ Collinear3 (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) (rhoNode1 FF a) :=
    hk3OrthNoncol_p35 _ (rhoNode1 FF a) he0 hkit.2.1 hdotG
  -- 步骤4b：dial(ρa) ∈ (0, π)（混积换位 (e×a)⬝ρa = (a×ρa)⬝e = e⬝e > 0）
  have hmix : 0 < (crossProduct (((WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) : V3)) : Fin 3 → ℝ) (a : Fin 3 → ℝ)) ⬝ᵥ
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ) := by
    rw [kchDotCrossCyclic_p35 (((WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ)) : V3)) : Fin 3 → ℝ) (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ), dotProduct_comm, hecoe]
    exact kchDotSelfPos_p35 hxc0
  have hd1pos := kchMixedProdRangeAzim_p35
    (u := WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) (v := a) (w := rhoNode1 FF a)
    he0 hncEA hncEG hmix
  -- 步骤5+6：窗口 U ⊆ 平面 P := affineSpan {0, a, ρa}（件2 系数渲染）
  have hstep : ∀ z ∈ V, z ≠ a → z ≠ b → ∃ ω s : ℝ, rhoNode1 FF z = ω • z + s • a :=
    fun z hz hza hzb =>
      (hkInteriorAnglePi_p35 hk2Ozqvsff_p35 hfan hEE2 ha hb hab hcol hz hza hzb).2.1
  have hplane := hkHalfCircularPlane_p35 hfan hEE2 ha hb hstep n hn hnW
  have hP : kchPlane_p35 (affineSpan ℝ ({(0:V3), a, rhoNode1 FF a} : Set V3)) :=
    ⟨(0:V3), a, rhoNode1 FF a, hkit.2.2, rfl⟩
  have h0P : (0:V3) ∈ (affineSpan ℝ ({(0:V3), a, rhoNode1 FF a} : Set V3)) := by
    show (0:V3) ∈ (affineSpan ℝ (insert (0:V3) ({a, rhoNode1 FF a} : Set V3)) : Set V3)
    rw [affineSpan_insert_zero]
    exact Submodule.zero_mem _
  have hsubU : ((fun k : ℕ => (rhoNode1 FF)^[k] a) '' Set.Iic n) ⊆
      (affineSpan ℝ ({(0:V3), a, rhoNode1 FF a} : Set V3)) := by
    intro z hz
    obtain ⟨k, hk, hzz⟩ := hz
    obtain ⟨μ, ν, hμν⟩ := hplane k (Set.mem_Iic.mp hk)
    have hzm : (rhoNode1 FF)^[k] a ∈
        (affineSpan ℝ ({(0:V3), a, rhoNode1 FF a} : Set V3)) := by
      rw [hμν]
      show (μ • a + ν • rhoNode1 FF a) ∈
        (affineSpan ℝ (insert (0:V3) ({a, rhoNode1 FF a} : Set V3)) : Set V3)
      rw [affineSpan_insert_zero]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert a (Set.singleton (rhoNode1 FF a)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem a (Set.mem_singleton (rhoNode1 FF a)))))
    rw [← hzz]
    exact hzm
  -- 方位梯（SEQUENCE 港件，y := a）
  have hno2 := kchNoTwoV_p35 hlf hEE2
  have hseq := kchAzimSequence_p35 hlf hEE2 hno2 ha rfl hP h0P hsubU rfl
  -- 梯步：dial(z_k) < dial(z_{k+1})（1 ≤ k，k+1 ≤ n）
  have hdstep : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
      azim (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
        ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a ((rhoNode1 FF)^[k] a) <
      azim (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
        ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a ((rhoNode1 FF)^[k + 1] a) := by
    intro k hk1 hk2
    have hne2 : a ≠ rhoNode1 FF ((rhoNode1 FF)^[k] a) := by
      have h2 := hdisW 0 (k + 1) (by omega) hk2
      rw [Function.iterate_succ_apply'] at h2
      exact h2
    have hs := hseq ((rhoNode1 FF)^[k] a) k rfl (by omega) a
      (Set.mem_image_of_mem (fun k : ℕ => (rhoNode1 FF)^[k] a)
        (Set.mem_Iic.mpr (Nat.zero_le n)))
      (hdisW 0 k hk1 (by omega)) hne2
    rw [Function.iterate_succ_apply']
    exact hs
  -- 基步：0 = dial(z_0) < dial(z_1)
  have hd0lt1 : azim (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
      ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a a <
      azim (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
        ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a (rhoNode1 FF a) := by
    rw [azim_self]
    exact hd1pos.1
  -- 严格递增链（终点 π 封顶，无需 overshoot）
  have hchain : ∀ k m : ℕ, k < m → m ≤ n →
      azim (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
        ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a ((rhoNode1 FF)^[k] a) <
      azim (0:V3) (WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
        ((rhoNode1 FF a : V3) : Fin 3 → ℝ))) a ((rhoNode1 FF)^[m] a) := by
    intro k m
    induction m with
    | zero => intro hkm _; exact absurd hkm (Nat.not_lt_zero k)
    | succ m ih =>
      intro hkm hm
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · have hk0 : k = 0 := by omega
        have hm1 : m + 1 = 1 := by omega
        subst hk0
        rw [hm1, Function.iterate_zero_apply, Function.iterate_one, azim_self]
        exact hd1pos.1
      · rcases Nat.lt_or_ge k m with hlt | hge
        · exact lt_trans (ih hlt (by omega)) (hdstep m (by omega) (by omega))
        · have hkm2 : k = m := by omega
          rw [hkm2]
          exact hdstep m (by omega) (by omega)
  refine ⟨WithLp.toLp 2 (crossProduct (a : Fin 3 → ℝ)
    ((rhoNode1 FF a : V3) : Fin 3 → ℝ)), ?_, ?_⟩
  · intro k m hkm hm
    exact hchain k m hkm hm
  · rw [hcw']
    exact b2AzimSmulPi_p35 c hc0 hncEA

-- ===== 终件（public）：根五 + hEE2 无门非共线全链闭 =====

/-- 终件（public）：凸局部扇根五前提 + `hEE2` ⟹ 切片非共线全形
`∀ z ∈ {v,w}, ∀ t ∈ V, t ≠ z → ¬ Collinear3 0 z t`。
= `hkSliceNoncollinearFull_p35` 一行装配（前沿 A/B/C 全闭输入：
`hk2Ozqvsff_p35`（HK2）+ `hk3AzimMono_p35`（本块）+ `hk2AzimCone_p35`（HK2））；
HKIRPEP 非共线全链闭。 -/
theorem hk3SliceNoncollinear_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t :=
  hkSliceNoncollinearFull_p35 hk2Ozqvsff_p35 hk3AzimMono_p35 hk2AzimCone_p35
    hfan hv hw hwv hsub hEE2

-- ===== merged block: lane FIN (终装配, ejrcfjd-dw-FIN-asm-w1, 2026-10-28) =====
/-! ## EJRCFJD 收官装配 — `EJRCFJD_p35_CLOSED_p35`（lane `ejrcfjd-dw-FIN-asm-w1`）

仓根 `EJRCFJD_p35`（`LocalAuto35.lean:9899`，根五 + `hEE2` 新签名，逐字同形）的
终件：全部 20 车道 kit（合并基底 M2）之上，以 `EJRCFJD_W4_ASSEMBLY_NOWRAP_p35`
填根。装配树（槽 ← 件 ← 前提）：
- `HS/hHS` ← `HS_EXISTS3_p35`（A）← 根五 + `hEE2`；
- `hfanAug` ← `crFanAug_p35`（CR）；`hdV/hdW` ← `crDartV_p35`/`crDartW_p35`（CR）；
- `hstepU/hstepW` ← `hstepSlotOfPred_p35`（B6）← `hgraph`（=hfanAug.2.1）+ `hdEE`
  （B DELIVERY §2 配方：selfpair 支由对角边杀灭）+ `hfin`（`eeFiniteOfAugFan_p35`，
  B8；`u` 为第三显参）+ `h2`（`twoNbrOfUnio_p35`（B3）×2 提升；hEE2 下对角端点
  亦有 `(EE u E).ncard = 2 > 0` 故 `u ∈ ⋃₀ E`，B DELIVERY §3 角点支由 `hEE2`
  直接闭合）+ `hpred`（`b2AzimCyclePredInj_p35`（B2a）× `hinj`
  （`crAzimInjNbr_p35`，CR））；
- `hvisitU/hvisitW` ← `hvisitSlotOfParam_p35`（B7）× `F_PRIME_ABSTRACT_p35`
  （F2 主件；W 面为 `v := w`/`w := v` 换序实例）；
- `hdUU/hdWU/hdUW/hdWW` ← `w4SlotUU_p35`/`w4SlotWU_p35`/`w4SlotUW_p35`/
  `w4SlotWW_p35`（W2）；`hnwUU/hnwWU/hnwUW/hnwWW` ← `w2NwUU_p35` 同族（W2；
  NOWRAP 的 hnwUW 槽体在 `E ∪ {{w, v}}`、hnwWW 槽同，`w2NwUW/WW_p35` 逐字直配，
  换序桥不消费）；
  `hnc` ← `hk3SliceNoncollinear_p35`（HK3）；`hnotcirc` ← `ncNotCircular_p35`
  （NC2；`w4SlotWU/WW` 与 `w2Nw*` 对角 dart 槽需之）；
- `hcoreU/hcoreW` ← `w2CoreOfF2_p35`（W2 桥）∘ `f2FaceCore_p35`（F2）；
- `hsplitU/hsplitW` ← `W4_SPLIT_RED_p35`（F）∘ `frSplitResidueU_p35`/
  `frSplitResidueW_p35`（FR）← `hcore`（`hparam` ← `FACE_CYCLE_PARAM_p35` 链，
  W 面 `v := w`/`w := v` 隐参钉死）。
-/

theorem EJRCFJD_p35_CLOSED_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∃ HS : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HS ∧
      ConvexLocalFan (vPrime_p3 V (HS.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
        (HS.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HS.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
        (HS.face (w, rhoNode1 FF w)) := by
  -- R-e：对角非边（两向）
  have hdiag : ({v, w} : Set V3) ∉ E := diagNotEdge_p35 hfan hv hw hwv hsub
  have hdiagW : ({w, v} : Set V3) ∉ E := by
    intro hc
    refine hdiag ?_
    rw [Set.pair_comm] at hc
    exact hc
  have hsubW : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx y hy
    rw [Set.pair_comm w v] at hy
    exact hsub x hx hy
  -- A：增广载体超图见证
  obtain ⟨HS, hHS⟩ := HS_EXISTS3_p35 V E FF v w hfan hv hw hwv hsub hEE2
  -- CR：增广扇与两基 dart
  have hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}) :=
    crFanAug_p35 hfan hv hw hwv hsub hEE2
  have hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    crDartV_p35 hfan hEE2 hv
  have hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    crDartW_p35 hfan hEE2 hw
  -- 换序桥（W 面）
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hHSw : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [hAugW]; exact hHS
  have hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}}) := hfanAug.2.1
  have hgraphW : Kepler.Text.Fan.Graph (E ∪ {{w, v}}) := by rw [hAugW]; exact hgraph
  have hfanAugW : Kepler.Text.Fan.FAN 0 V (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hfanAug
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hfanAug.1
  have hdWw : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact hdW
  -- B 前提束：hfin（B8）与 hdEE（B DELIVERY §2 配方）
  have hVf : V.Finite := hfan.1.1.2.2.1.1
  have hfinE : ∀ u ∈ ⋃₀ (E ∪ {{v, w}}), (EE_p3 u (E ∪ {{v, w}})).Finite :=
    fun u _ => eeFiniteOfAugFan_p35 hfanAug.1 hVf u
  have hfinW : ∀ u ∈ ⋃₀ (E ∪ {{w, v}}), (EE_p3 u (E ∪ {{w, v}})).Finite :=
    fun u _ => eeFiniteOfAugFan_p35 hVEW hVf u
  have hdEEv : EE_p3 (rhoNode1 FF v) (E ∪ {{v, w}}) ≠ ∅ := by
    intro he
    rcases hdV with hord | hself
    · have hmem : (v : V3) ∈ EE_p3 (rhoNode1 FF v) (E ∪ {{v, w}}) := by
        show ({rhoNode1 FF v, v} : Set V3) ∈ (E ∪ {{v, w}} : Set (Set V3))
        rw [pairSwap_p35 (rhoNode1 FF v) v]
        exact hord
      rw [he] at hmem
      simp at hmem
    · obtain ⟨hp12, -, hpEE⟩ := hself
      have hpEE' : EE_p3 v (E ∪ {{v, w}}) = ∅ := hpEE
      have hwE : (w : V3) ∈ EE_p3 v (E ∪ {{v, w}}) := by
        show ({v, w} : Set V3) ∈ (E ∪ {{v, w}} : Set (Set V3))
        exact Set.mem_union_right E (Set.mem_singleton _)
      rw [hpEE'] at hwE
      simp at hwE
  have hdEEw : EE_p3 (rhoNode1 FF w) (E ∪ {{w, v}}) ≠ ∅ := by
    intro he
    rcases hdWw with hord | hself
    · have hmem : (w : V3) ∈ EE_p3 (rhoNode1 FF w) (E ∪ {{w, v}}) := by
        show ({rhoNode1 FF w, w} : Set V3) ∈ (E ∪ {{w, v}} : Set (Set V3))
        rw [pairSwap_p35 (rhoNode1 FF w) w]
        exact hord
      rw [he] at hmem
      simp at hmem
    · obtain ⟨hp12, -, hpEE⟩ := hself
      have hpEE' : EE_p3 w (E ∪ {{w, v}}) = ∅ := hpEE
      have hvE : (v : V3) ∈ EE_p3 w (E ∪ {{w, v}}) := by
        show ({w, v} : Set V3) ∈ (E ∪ {{w, v}} : Set (Set V3))
        exact Set.mem_union_right E (Set.mem_singleton _)
      rw [hpEE'] at hvE
      simp at hvE
  -- B3×2：hEE2 ⟹ 每点两相异原邻居（B DELIVERY §3 角点支由 hEE2 闭合）
  have htwo : ∀ S : Set V3, 2 ≤ S.ncard → ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
    intro S hc
    have h0 : S.ncard ≠ 0 := by omega
    have hne : S ≠ ∅ := fun hem => h0 (by rw [hem, Set.ncard_empty])
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
    refine ⟨a, ha, ?_⟩
    by_contra h1
    have hsub1 : S ⊆ {a} := by
      intro t ht
      by_contra ht1
      exact h1 ⟨t, ht, fun hcc => ht1 hcc.symm⟩
    have hle := Set.ncard_le_ncard hsub1 (Set.finite_singleton a)
    rw [Set.ncard_singleton] at hle
    omega
  have h2E : ∀ u ∈ ⋃₀ (E ∪ {{v, w}}), ∀ z ∈ EE_p3 u (E ∪ {{v, w}}),
      ∃ y ∈ EE_p3 u (E ∪ {{v, w}}), y ≠ z := by
    intro u hu z hz
    have huV : u ∈ V := hfanAug.1 hu
    obtain ⟨a, haE, b, hbE, hab⟩ :=
      htwo (EE_p3 u E) (by have := hEE2 u huV; omega)
    by_cases hza : z = a
    · refine ⟨b, ?_, ?_⟩
      · show ({u, b} : Set V3) ∈ (E ∪ {{v, w}} : Set (Set V3))
        exact Set.mem_union_left _ hbE
      · intro hcc
        rw [hza] at hcc
        exact hab hcc.symm
    · refine ⟨a, ?_, ?_⟩
      · show ({u, a} : Set V3) ∈ (E ∪ {{v, w}} : Set (Set V3))
        exact Set.mem_union_left _ haE
      · exact fun hcc => hza hcc.symm
  have h2W : ∀ u ∈ ⋃₀ (E ∪ {{w, v}}), ∀ z ∈ EE_p3 u (E ∪ {{w, v}}),
      ∃ y ∈ EE_p3 u (E ∪ {{w, v}}), y ≠ z := by
    rw [hAugW]; exact h2E
  -- CR×B2a：方位单射（hinj）与前驱存在（hpred）
  have hinjE : ∀ u ∈ ⋃₀ (E ∪ {{v, w}}), ∀ z ∈ EE_p3 u (E ∪ {{v, w}}),
      Set.InjOn (azim (0:V3) u z) (EE_p3 u (E ∪ {{v, w}})) :=
    crAzimInjNbr_p35 hfan hv hw hwv hsub hEE2
  have hpredE : ∀ u ∈ ⋃₀ (E ∪ {{v, w}}), ∀ z ∈ EE_p3 u (E ∪ {{v, w}}),
      ∃ x ∈ EE_p3 u (E ∪ {{v, w}}),
        azimCycle_p3 (EE_p3 u (E ∪ {{v, w}})) (0:V3) u x = z :=
    fun u hu z hz =>
      b2AzimCyclePredInj_p35 (hfinE u hu) hz (h2E u hu z hz) (hinjE u hu z hz)
  have hinjW : ∀ u ∈ ⋃₀ (E ∪ {{w, v}}), ∀ z ∈ EE_p3 u (E ∪ {{w, v}}),
      Set.InjOn (azim (0:V3) u z) (EE_p3 u (E ∪ {{w, v}})) := by
    rw [hAugW]; exact crAzimInjNbr_p35 hfan hv hw hwv hsub hEE2
  have hpredW : ∀ u ∈ ⋃₀ (E ∪ {{w, v}}), ∀ z ∈ EE_p3 u (E ∪ {{w, v}}),
      ∃ x ∈ EE_p3 u (E ∪ {{w, v}}),
        azimCycle_p3 (EE_p3 u (E ∪ {{w, v}})) (0:V3) u x = z :=
    fun u hu z hz =>
      b2AzimCyclePredInj_p35 (hfinW u hu) hz (h2W u hu z hz) (hinjW u hu z hz)
  -- B6：hstep 双面
  have hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1 :=
    hstepSlotOfPred_p35 hgraph HS hHS hdV hdEEv hfinE h2E hpredE
  have hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1 :=
    hstepSlotOfPred_p35 hgraphW HS hHSw hdWw hdEEw hfinW h2W hpredW
  -- B7×F2：hvisit 双面
  obtain ⟨k1, k1', r1, vv1, hk10, hk1'0, hk1lt, hper1, hinj1, hF1⟩ :=
    F_PRIME_ABSTRACT_p35 V E FF v w hfan hv hw hwv hsub hdiag HS hHS hfanAug hdV hEE2
  have hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)) :=
    hvisitSlotOfParam_p35 HS hHS hdV k1 k1' hk10 hk1'0 hk1lt vv1 r1 hper1 hinj1 hF1
  obtain ⟨k2, k2', r2, vv2, hk20, hk2'0, hk2lt, hper2, hinj2, hF2⟩ :=
    F_PRIME_ABSTRACT_p35 V E FF w v hfan hw hv (Ne.symm hwv) hsubW hdiagW HS hHSw
      hfanAugW hdWw hEE2
  have hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)) :=
    hvisitSlotOfParam_p35 HS hHSw hdWw k2 k2' hk20 hk2'0 hk2lt vv2 r2 hper2 hinj2 hF2
  -- FACE_CYCLE_PARAM 链（W4_SPLIT_RED 的 hparam 槽）
  have hparamU : faceCycleParam_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) :=
    FACE_CYCLE_PARAM_p35 hgraph HS hHS hdV hstepU hvisitU
  have hparamW : faceCycleParam_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) :=
    FACE_CYCLE_PARAM_p35 hgraphW HS hHSw hdWw hstepW hvisitW
  -- HK3 / NC2
  have hnc : ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t :=
    hk3SliceNoncollinear_p35 hfan hv hw hwv hsub hEE2
  have hnotcirc : ¬ Circular V E := ncNotCircular_p35 hfan hv hw hwv hsub hEE2
  -- W2 桥：hcore 双面
  obtain ⟨NU, hcoreU⟩ := w2CoreOfF2_p35 hfan.1 hEE2 hv hw hwv hsub hdiag HS hHS
  obtain ⟨NW, hcoreW⟩ :=
    w2CoreOfF2_p35 hfan.1 hEE2 hw hv (Ne.symm hwv) hsubW hdiagW HS hHSw
  -- W2：四窗口槽 + 四 hnw 槽
  have hdUU := w4SlotUU_p35 V E FF v w NU HS hfan hv hw hwv hsub hEE2 hnc hcoreU
  have hdWU :=
    w4SlotWU_p35 V E FF v w NU HS hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreU
  have hdUW := w4SlotUW_p35 V E FF v w NW HS hfan hv hw hwv hsub hEE2 hnc hcoreW
  have hdWW :=
    w4SlotWW_p35 V E FF v w NW HS hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreW
  have hnwUU :=
    w2NwUU_p35 V E FF v w NU HS hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreU
  have hnwWU :=
    w2NwWU_p35 V E FF v w NU HS hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreU
  have hnwUW :=
    w2NwUW_p35 V E FF v w NW HS hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreW
  have hnwWW :=
    w2NwWW_p35 V E FF v w NW HS hfan hv hw hwv hsub hEE2 hnc hnotcirc hcoreW
  -- F+FR：hsplit 双面
  have hsplitU : W4RootSplitSlot_p35 V E (E ∪ {{v, w}}) FF
      (HS.face (v, rhoNode1 FF v)) (v, rhoNode1 FF v) (w, v) :=
    W4_SPLIT_RED_p35 HS hHS hdV hparamU hvisitU
      (frSplitResidueU_p35 hfan hv hw hwv hEE2 hcoreU)
  have hsplitW : W4RootSplitSlot_p35 V E (E ∪ {{w, v}}) FF
      (HS.face (w, rhoNode1 FF w)) (w, rhoNode1 FF w) (v, w) :=
    W4_SPLIT_RED_p35 (v := w) (w := v) HS hHSw hdWw hparamW hvisitW
      (frSplitResidueW_p35 hfan hv hw hwv hEE2 hcoreW)
  -- NOWRAP 填根（四 dart 隐参钉死）
  exact EJRCFJD_W4_ASSEMBLY_NOWRAP_p35 V E FF v w hfan hv hw hwv hsub HS hHS
    hfanAug hdV hdW hstepU hvisitU hstepW hvisitW
    (dU := (v, rhoNode1 FF v)) (dW := (w, v)) (dU' := (w, rhoNode1 FF w))
    (dW' := (v, w))
    hdUU hdWU hdUW hdWW hnwUU hnwWU hnwUW hnwWW hsplitU hsplitW

/-- HOL SUBGOAL of the LE4F segment: `norm (u - w) <= cstab`, from the
`bm p q <= cstab` hypothesis through the MMs bound and `periodic2`
(QKNVMLB.hl LE4F second script block). -/
theorem q1_norm_diag_p35 (s : ScsV39) (p q : ℕ) (vv : ℕ → V3)
    (hP2bm : Periodic2 s.bm s.k) (hMM : vv ∈ MMsV39 s) (hc : s.bm p q ≤ cstab) :
    norm (vv (p % s.k) - vv (q % s.k)) ≤ cstab := by
  have h1 : dist (vv (p % s.k)) (vv (q % s.k)) ≤ s.bm (p % s.k) (q % s.k) :=
    hMM.2.2.2.2.2 _ _
  rw [per2_mod_p35 hP2bm p q] at hc
  rw [← dist_eq_norm]
  exact h1.trans hc

/-- HOL `EJRCFJD` (Local_lemmas1.hl:5967): the diag-slicing
convex-local-fan lemma, rendered in the `IsHypE_p35` carrier form (the HOL
`HS = hypermap (HYP (vec 0,V,E UNION {{v,w}}))` equation becomes the
existential `HS`; cf. the encoding notes at the `V/E/F_PRIME` trio).
NEEDS: `THE_SLICING_INTO_2_LEMMA` + `PROVE_THE_SLICE_ASSUMPTION`
(Local_lemmas1 -- LocalAuto2-importing world, unreachable from LA35
imports) -- bridge wave, same home as `F_PRIME_EQ_F_vv_p35` (estimate and
plan: lkgrqui-qknv2-w2 DELIVERY §3.3).  `EJRCFJD_p8` (LocalAuto8) is the
NKEZBFC.hl:1685 `slicev/slicee/slicef` rendering of the same HOL family;
this `_p35` form is the Local_lemmas1.hl:5967 one consumed by
`QKNVMLB1_LE4F/EQ4F` (the `!x. x IN FF ==> aff_gt {vec 0} {v, w} SUBSET
wedge_in_fan_gt x E` hypothesis is `TECOXBMv2_p35`'s conclusion).
**EV28 (2026-10-31, user-approved EVOLUTION)**: premise `hEE2` added.  HOL's
`local_fan` admits no isolated vertex (`darts_of_hyp = ord_pairs ∪
self_pairs`, localization.hl:42–45, killed by `dih2k`), so `∀ v ∈ V, CARD (EE
v E) = 2` is a *theorem* there (`LOFA_IMP_EE_TWO_ELMS`).  Our `LocalFan`
(`hypermapOfFan`, no self_pairs) cannot see isolated vertices, and under such
a junk `v` the face `HS.face (v, rhoNode1 FF v)` is an unconstrained
`Classical.epsilon` — the five-premise form is neither provable nor
refutable.  `hEE2` restores exactly the HOL premise strength (queue 续 133/135,
lane `ejrcfjd-dw-J-junk-w1` DELIVERY). -/
theorem EJRCFJD_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E) :
    ∃ HS : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HS ∧
      ConvexLocalFan (vPrime_p3 V (HS.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)))
        (HS.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HS.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)))
        (HS.face (w, rhoNode1 FF w)) := by
  obtain ⟨hL, -⟩ := id hfan
  obtain ⟨-, -, -, -, -, hpsi⟩ := id hL
  exact EJRCFJD_p35_CLOSED_p35 V E FF v w hfan hv hw hwv hsub hpsi
  -- DISCHARGES: local_lemmas1.hl:5967 (bridge wave; THE_SLICING_INTO_2_LEMMA
  -- + PROVE_THE_SLICE_ASSUMPTION unreachable from the LA35 import face).

/-- HOL `QKNVMLB1_LE4F` (QKNVMLB.hl:4838, proof ~225 ln). -/
theorem QKNVMLB1_LE4F_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv vv' : ℕ → V3)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj)
    (hs'' : s'' = scsHalfSliceV39 s q p d'' mkj)
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hd' : d' < 0.9)
    (h4 : 4 < s.k ∧ s.bm p q ≤ cstab) (hMM : vv ∈ MMsV39 s) :
    BBsV39 s' vv' := by
  subst hs'
  subst hvv'
  have hk0 : 0 < s.k := by have := hscs.2.1; omega
  have hBB : BBsV39 s vv := hMM.1.1.1
  -- HOL script blocks 2-4: range / periodicity / a-b window through the
  -- half-slice re-indexing (QKNVMLB.hl:4873-5060, engine-w1 sub-lemmas).
  obtain ⟨h1, h2, h3⟩ := q1_head_p35 s p q d' mkj vv hBB hscs hdiag hMM
  refine ⟨h1, h2, h3, ?_⟩
  -- component 4 (HOL: cases on `3 <= k' ==> k' <= 3 \/ ~(k' <= 3)`).
  have hP2bm : Periodic2 s.bm s.k := hscs.2.2.2.2.2.2.2.2.2.1
  rcases Nat.lt_or_ge (scsHalfSliceV39 s p q d' mkj).k 4 with hk'3 | hk'4
  · -- k' <= 3: the fan disjunct is trivial.
    exact Or.inl (by omega)
  · -- 4 <= k': the half slice is a genuine diag slice of the s-fan
    -- (HOL final script block, QKNVMLB.hl:5040-5064).
    refine Or.inr ?_
    have hfan0 : ConvexLocalFan (Set.range vv)
        (Set.range fun i => {vv i, vv (i + 1)})
        (Set.range fun i => (vv i, vv (i + 1))) := by
      rcases hBB.2.2.2 with hle | hfan
      · omega
      · exact hfan
    -- HOL SUBGOAL norm (u - w) <= cstab from the bm p q <= cstab hypothesis.
    have hnorm : norm (vv (p % s.k) - vv (q % s.k)) ≤ cstab :=
      q1_norm_diag_p35 s p q vv hP2bm hMM h4.2
    have huw : vv (p % s.k) ≠ vv (q % s.k) :=
      NOT_EQ_DIAG_p35 s p q _ _ vv hscs hdiag hnorm rfl rfl hBB
    -- TECOXBMv2: the diag wedge contains every fan face wedge.
    have hwedge := TECOXBMv2_p35 s p q (vv (p % s.k)) (vv (q % s.k))
      (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) vv hscs hdiag hnorm rfl rfl rfl rfl rfl hBB
    -- EJRCFJD: the diag slice of the s-fan is again a convex local fan.
    obtain ⟨HS, hHS, hfanU, -⟩ :=
      EJRCFJD_p35 (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
        (Set.range fun i => (vv i, vv (i + 1))) (vv (p % s.k)) (vv (q % s.k))
        hfan0 (IN_IMAGE_VV_p35 vv (p % s.k)) (IN_IMAGE_VV_p35 vv (q % s.k)) huw hwedge
    -- EV30 (lf-alpha alpha2): the root no longer takes hEE2; the 2-regularity
    -- conjunct is intrinsic to ConvexLocalFan and supplied inside the root.
    -- the V/E/F_PRIME re-labelling trio identifies the re-indexed sets with
    -- the slice face's vertex/edge/dart sets.
    have hVp := V_PRIME_EQ_V_vv_p35 s (scsHalfSliceV39 s p q d' mkj) s'' p q d' d'' mkj
      s.k (scsHalfSliceV39 s p q d' mkj).k (vv (p % s.k)) (vv (q % s.k))
      (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) vv HS rfl hs''.symm rfl rfl rfl rfl rfl rfl rfl
      hnorm hscs hdiag hBB hHS
    have hEp := E_PRIME_EQ_E_vv_p35 s (scsHalfSliceV39 s p q d' mkj) s'' p q d' d'' mkj
      s.k (scsHalfSliceV39 s p q d' mkj).k (vv (p % s.k)) (vv (q % s.k))
      (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) vv HS rfl hs''.symm rfl rfl rfl rfl rfl rfl rfl
      hnorm hscs hdiag hBB hHS
    have hFp := F_PRIME_EQ_F_vv_p35 s (scsHalfSliceV39 s p q d' mkj) s'' p q d' d'' mkj
      s.k (scsHalfSliceV39 s p q d' mkj).k (vv (p % s.k)) (vv (q % s.k))
      (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) vv HS rfl hs''.symm rfl rfl rfl rfl rfl rfl rfl
      hnorm hscs hdiag hBB hHS
    rw [hVp, hEp, hFp]
    exact hfanU

  -- DISCHARGES: source 4838-5064; MMs → BBs transport along the slice
  -- (a/b-window re-indexing through scsHalfSliceV39).

/-- HOL `QKNVMLB1` (QKNVMLB.hl:5223).  RULING 2026-09-21 IV: this twin's
index convention `vv (i % s'.k + p % s.k)` is the FAITHFUL encoding -- it
is verbatim the proved original's `vv'` (QKNVMLB.hl:5225).  The LA1
registry concl carries the appendix.hl:1055 statement-let form
`vv ((i+p) % s'.k)`, which is unproved upstream and is NOT bridged here;
the registry correction belongs to the registry-refactor round (ruling
recorded at LocalConcl `QKNVMLB1_discharged`). -/
theorem QKNVMLB1_p35 (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop) (vv : ℕ → V3)
    (hMM : vv ∈ MMsV39 s) (hbm : s.bm p q < 4)
    (h4 : s.k = 4 ∨ s.bm p q ≤ cstab) (hscs : isScsV39 s) (hd' : d' < 0.9)
    (hdiag : scsDiag s.k p q) (s' : ScsV39)
    (hs' : s' = scsHalfSliceV39 s p q d' mkj) (vv' : ℕ → V3)
    (hvv' : vv' = fun i => vv (i % s'.k + p % s.k)) :
    BBsV39 s' vv' := by
  -- engine-w1 E2 assembly (verified real-form body): k = 4 -> EQ4F;
  -- else bm <= cstab with 4 < k -> LE4F (the k = 4 + bm <= cstab corner
  -- also goes to EQ4F via cstab < 4).
  have h3k : 3 < s.k := SCS_K_PRIME_CASE_3_p35 s p q hscs hdiag
  have hc4 : cstab ≤ 4 := by norm_num [cstab]
  rcases h4 with hk4 | hcstab
  · exact QKNVMLB1_EQ4F_p35 (s'' := scsHalfSliceV39 s q p d' mkj) s s' p q d' mkj vv vv'
      hs' rfl hvv' hscs hdiag hd' ⟨hk4.symm, le_of_lt hbm⟩ hMM
  · rcases Nat.eq_or_lt_of_le (by omega : 4 ≤ s.k) with he4 | hk4
    · exact QKNVMLB1_EQ4F_p35 (s'' := scsHalfSliceV39 s q p d' mkj) s s' p q d' mkj vv vv'
        hs' rfl hvv' hscs hdiag hd' ⟨he4, by linarith⟩ hMM
    · exact QKNVMLB1_LE4F_p35 (s'' := scsHalfSliceV39 s q p d' mkj) s s' p q d' mkj vv vv'
        hs' rfl hvv' hscs hdiag hd' ⟨hk4, hcstab⟩ hMM

  -- DISCHARGES: composes QKNVMLB1_EQ4F_p35 (k = 4) / QKNVMLB1_LE4F_p35
  -- (4 < k, via SCS_K_PRIME_CASE_3_p35) on the bm < 4 / bm ≤ cstab split;
  -- blocked by QKNVMLB1_LE4F/EQ4F.

/-- HOL `INTER_SLICE_SCS_EMPTY` (QKNVMLB.hl:5495). -/
theorem INTER_SLICE_SCS_EMPTY_p35 (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop)
    (hs' : scsHalfSliceV39 s p q d' mkj = s')
    (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
    (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) :
    {y | ∃ i < s'.k - 1, y = (i + p % s.k) % s.k} ∩
      {y | ∃ i < s''.k - 1, y = (i + q % s.k) % s.k} = ∅ := by
  rcases lt_trichotomy (p % s.k) (q % s.k) with h | h | h
  · exact INTER_SLICE_SCS_EMPTY1_p35 s s' s'' p q d' d'' mkj hs' hs'' hscs hdiag h
  · exact absurd h hdiag.1
  · rw [Set.inter_comm]
    exact INTER_SLICE_SCS_EMPTY1_p35 s s'' s' q p d'' d' mkj hs'' hs' hscs
      ⟨fun e => hdiag.1 e.symm, fun e => hdiag.2.2 e.symm, fun e => hdiag.2.1 e.symm⟩ h

end Kepler.Text
