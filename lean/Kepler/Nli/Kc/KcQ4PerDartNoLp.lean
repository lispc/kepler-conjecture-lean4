/-
  Kepler.Nli.Kc.KcQ4PerDartNoLp — lane `kc-q4-final-close-w1` (2026-12-10).

  No-`hlpineq` Q4 supply + unconditional `KcQ4PerDart` + `p3` certified fact:

  * `quad3862621143RevisedWlog_noHlpineq` / `quad3862621143Revised_noHlpineq` :
    `Quad.quad3862621143Revised` (`LpGeoQuadAtoms.lean:486-700`) with the 8
    `LpIneqs` lookups replaced by the proved statements of LP rows #099..#105
    and #126 (`JNTEFVP 1`).
  * `ineq119TauVEF_noHlpineq` : `Quad.ineq119TauVEF` (`LpGeoQuadSupply.lean:230`)
    with `quad3862621143Revised` replaced by the above and `#098`
    (`3862621143 side`) replaced by `LpCompact.lpW0_3862621143_side`.
  * `kcQ4PerDart_uncond` : unconditional `KcQ4PerDart` combining
    `ineq119TauVEF_noHlpineq` with the D1 geometric dictionary
    (`SplitFan.dart4_tauVEF_eq_tauq` at `y` and `f y`, and
    `SplitFan.dart4_azim_cross_split` at `y`).
  * `kcP3Certified` : `CertifiedIneqHolds "4667071578"` from
    `LpCompact.lpW0_4667071578` (LP #086).

  Trust: zero `axiom` / `sorry` / `admit` / `native_decide`; never imports
  `Kepler.Nli.Assembly.Nli` (no import cycle) and never names `LpIneqs`.
-/
import Kepler.Text.LP.GeoCore.LpGeoQuadSupply
import Kepler.Text.LP.GeoCore.LpGeoD1Assembly
import Kepler.Nli.Kc.Q3Q4PerDart
import Kepler.Nli.WaveA.CJNTEFVP1Close
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root829
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root251
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root640
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root196
import Kepler.Text.TaylorSecond.NLI6.LP829Family.Root672
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root325res
import Kepler.Text.TaylorSecond.NLI6.LP829Res.Root842res
import Kepler.Nli.Engines.LpCompact.CloseW0

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Kc.Q4NoLp

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Nli.KcArithKit
open Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Ineq106
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Nli.Kc.Q3Q4
open Kepler.Nli.KcQuadBridge

noncomputable section

/-! ## §1 Proved LP facts needed by Q4 (`ineq119`) and `p3` (`4667071578`) -/

/-- LP #126 `JNTEFVP 1`, proved in `WaveA.CJNT`. -/
theorem kcFact126 : Kepler.Assembly.lpIneqStatement_126 :=
  Kepler.Nli.WaveA.CJNT.cjnt_bridge_126 Kepler.Nli.WaveA.CJNT.cPos

/-- LP #105 `8425800388`, proved in `LP829Res.Root842res`. -/
theorem kcFact105 : Kepler.Assembly.lpIneqStatement_105 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Res.lp842_proved

/-- LP #104 `3253650737`, proved in `LP829Res.Root325res`. -/
theorem kcFact104 : Kepler.Assembly.lpIneqStatement_104 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Res.lp325_proved

/-- LP #103 `6723997360`, proved in `LP829Family.Root672`. -/
theorem kcFact103 : Kepler.Assembly.lpIneqStatement_103 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Family.lp672_proved

/-- LP #102 `1968758929`, proved in `LP829Family.Root196`. -/
theorem kcFact102 : Kepler.Assembly.lpIneqStatement_102 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Family.lp196_proved

/-- LP #101 `6404645741`, proved in `LP829Family.Root640`. -/
theorem kcFact101 : Kepler.Assembly.lpIneqStatement_101 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Family.lp640_proved

/-- LP #100 `2513405547`, proved in `LP829Family.Root251`. -/
theorem kcFact100 : Kepler.Assembly.lpIneqStatement_100 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Family.lp251_proved

/-- LP #099 `8293089898`, proved in `LP829Family.Root829`. -/
theorem kcFact099 : Kepler.Assembly.lpIneqStatement_099 :=
  Kepler.Text.TaylorSecond.NLI6.LP829Family.lp829_proved

/-- LP #098 `3862621143 side`, proved in `LpCompact.CloseW0`. -/
theorem kcFact098 : Kepler.Assembly.lpIneqStatement_098 :=
  Kepler.Nli.Engines.LpCompact.lpW0_3862621143_side

/-- LP #086 `4667071578` (`p3`), wrapped as `CertifiedIneqHolds "4667071578"`. -/
theorem kcP3Certified : Kepler.Assembly.CertifiedIneqHolds "4667071578" := by
  unfold Kepler.Assembly.CertifiedIneqHolds Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "4667071578" ∈ Kepler.Assembly.lpIneqIds)]
  exact Kepler.Nli.Engines.LpCompact.lpW0_4667071578

/-! ## §2 `quad3862621143Revised` without `hlpineq` -/

/-- `Quad.quad3862621143RevisedWlog` (`LpGeoQuadAtoms.lean:486`) with the 8
`LpIneqs` lookups replaced by `kcFact126`/`kcFact105`/`kcFact104`/`kcFact103`/
`kcFact102`/`kcFact101`/`kcFact100`/`kcFact099`. -/
theorem quad3862621143RevisedWlog_noHlpineq :
    ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
      (3.01 ≤ y0 ∧ y0 ≤ 4 * h0) →
      (2 ≤ y1 ∧ y1 ≤ 2 * h0) → (2 ≤ y2 ∧ y2 ≤ 2 * h0) →
      (2 ≤ y3 ∧ y3 ≤ 2 * h0) → (2 ≤ y5 ∧ y5 ≤ 2 * h0) →
      (2 ≤ y6 ∧ y6 ≤ 2 * h0) → (2 ≤ y7 ∧ y7 ≤ 2 * h0) →
      (2 ≤ y8 ∧ y8 ≤ 2 * h0) → (2 ≤ y9 ∧ y9 ≤ 2 * h0) →
      (taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5 < 0.206 ∨
       taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5
         - 0.453 * (dihY y1 y2 y7 y9 y0 y6 + dihY y1 y3 y7 y8 y0 y5) + 0.777 > 0 ∨
       deltaY y1 y2 y7 y9 y0 y6 < 0 ∨ deltaY y1 y3 y7 y8 y0 y5 < 0 ∨
       dihY y1 y3 y7 y8 y0 y5 < dihY y1 y2 y7 y9 y0 y6) := by
  intro y0 y1 y2 y3 y5 y6 y7 y8 y9 h0b h1b h2b h3b h5b h6b h7b h8b h9b
  set t1 : ℝ := taum y1 y2 y7 y9 y0 y6 with ht1
  set t2 : ℝ := taum y1 y3 y7 y8 y0 y5 with ht2
  set d1 : ℝ := dihY y1 y2 y7 y9 y0 y6 with hd1
  set d2 : ℝ := dihY y1 y3 y7 y8 y0 y5 with hd2
  set e1 : ℝ := deltaY y1 y2 y7 y9 y0 y6 with he1
  set e2 : ℝ := deltaY y1 y3 y7 y8 y0 y5 with he2
  have hy1 : 0 < y1 := by linarith [h1b.1]
  by_cases hA : t1 + t2 < 0.206
  · exact Or.inl hA
  by_cases hS : d1 + d2 ≤ 2.15
  · exact Or.inr (Or.inl (by
      have ht : 0.206 ≤ t1 + t2 := not_lt.mp hA
      nlinarith))
  push Not at hS
  by_cases hC : e1 < 0
  · exact Or.inr (Or.inr (Or.inl hC))
  by_cases hE : e2 < 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))
  by_cases hO : d2 < d1
  · exact Or.inr (Or.inr (Or.inr (Or.inr hO)))
  push Not at hC hE hO
  have hy1sq : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h1b.1], by nlinarith [h1b.2]⟩
  have hy2sq : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h2b.1], by nlinarith [h2b.2]⟩
  have hy3sq : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h3b.1], by nlinarith [h3b.2]⟩
  have hy5sq : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h5b.1], by nlinarith [h5b.2]⟩
  have hy6sq : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h6b.1], by nlinarith [h6b.2]⟩
  have hy7sq : (4 : ℝ) ≤ y7 * y7 ∧ y7 * y7 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h7b.1], by nlinarith [h7b.2]⟩
  have hy8sq : (4 : ℝ) ≤ y8 * y8 ∧ y8 * y8 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h8b.1], by nlinarith [h8b.2]⟩
  have hy9sq : (4 : ℝ) ≤ y9 * y9 ∧ y9 * y9 ≤ ((2 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h9b.1], by nlinarith [h9b.2]⟩
  have hy0sq : (8 : ℝ) ≤ y0 * y0 ∧ y0 * y0 ≤ ((4 : ℝ) * h0) ^ 2 :=
    ⟨by nlinarith [h0b.1], by nlinarith [h0b.2]⟩
  have h126 := kcFact126
  have hJ1raw := h126 (y1 * y1) (y7 * y7) (y2 * y2) (y9 * y9) (y6 * y6) (y0 * y0)
    hy1sq hy7sq hy2sq hy9sq hy6sq hy0sq
  have hJ2raw := h126 (y1 * y1) (y7 * y7) (y3 * y3) (y8 * y8) (y5 * y5) (y0 * y0)
    hy1sq hy7sq hy3sq hy8sq hy5sq hy0sq
  have hperm1 : deltaX4 (y1 * y1) (y7 * y7) (y2 * y2) (y9 * y9) (y6 * y6) (y0 * y0)
      = deltaX4 (y1 * y1) (y2 * y2) (y7 * y7) (y9 * y9) (y0 * y0) (y6 * y6) := by
    unfold deltaX4; ring
  have hperm2 : deltaX4 (y1 * y1) (y7 * y7) (y3 * y3) (y8 * y8) (y5 * y5) (y0 * y0)
      = deltaX4 (y1 * y1) (y3 * y3) (y7 * y7) (y8 * y8) (y0 * y0) (y5 * y5) := by
    unfold deltaX4; ring
  have hJ1 : 0 < delta4Y y1 y2 y7 y9 y0 y6 := by
    rw [show delta4Y y1 y2 y7 y9 y0 y6
        = deltaX4 (y1 * y1) (y2 * y2) (y7 * y7) (y9 * y9) (y0 * y0) (y6 * y6)
        from rfl, ← hperm1]
    exact hJ1raw
  have hJ2 : 0 < delta4Y y1 y3 y7 y8 y0 y5 := by
    rw [show delta4Y y1 y3 y7 y8 y0 y5
        = deltaX4 (y1 * y1) (y3 * y3) (y7 * y7) (y8 * y8) (y0 * y0) (y5 * y5)
        from rfl, ← hperm2]
    exact hJ2raw
  by_cases hy039 : 3.9 < y0
  · have h105 := kcFact105
    have hb105_1 : (4 * Kepler.Assembly.x1DeltaY y1 y2 y7 y9 y0 y6
          < 3.418 * Kepler.Assembly.delta4SquaredY y1 y2 y7 y9 y0 y6)
        ∨ deltaY y1 y2 y7 y9 y0 y6 < 0 :=
      h105 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨le_of_lt hy039, h0b.2⟩ h6b
    have hd105_1 : d1 < Real.arctan (Real.sqrt 3.418) := by
      rcases hb105_1 with hlt | hδ
      · have := (dihY_lt_atn_sqrt_iff (b := 3.418) (by norm_num) hy1 hC hJ1).mp hlt
        simpa [← hd1] using this
      · exact absurd hδ (not_lt.mpr hC)
    have hd105_2 : d2 < Real.arctan (Real.sqrt 3.418) := by
      have hb105_2 := h105 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨le_of_lt hy039, h0b.2⟩ h5b
      rcases hb105_2 with hlt | hδ
      · have := (dihY_lt_atn_sqrt_iff (b := 3.418) (by norm_num) hy1 hE hJ2).mp hlt
        simpa [← hd2] using this
      · exact absurd hδ (not_lt.mpr hE)
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_3418]
  push Not at hy039
  have h104 := kcFact104
  have hd104_1 : d1 < Real.arctan (Real.sqrt 38.0) := by
    have hlt := h104 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b
    have := (dihY_lt_atn_sqrt_iff (b := 38.0) (by norm_num) hy1 hC hJ1).mp hlt
    simpa [← hd1] using this
  have hd104_2 : d2 < Real.arctan (Real.sqrt 38.0) := by
    have hlt := h104 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b
    have := (dihY_lt_atn_sqrt_iff (b := 38.0) (by norm_num) hy1 hE hJ2).mp hlt
    simpa [← hd2] using this
  by_cases hd111 : 1.11 < d1
  · have h103 := kcFact103
    have ht103_1 : t1 > 0.501 / 2 := by
      rcases h103 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b with hlt | ht
      · have hlt' : d1 < Real.arctan (Real.sqrt 4.05) := by
          have := (dihY_lt_atn_sqrt_iff (b := 4.05) (by norm_num) hy1 hC hJ1).mp hlt
          simpa [← hd1] using this
        linarith [atn_sqrt_405]
      · simpa [← ht1] using ht
    have ht103_2 : t2 > 0.501 / 2 := by
      rcases h103 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b with hlt | ht
      · have hlt' : d2 < Real.arctan (Real.sqrt 4.05) := by
          have := (dihY_lt_atn_sqrt_iff (b := 4.05) (by norm_num) hy1 hE hJ2).mp hlt
          simpa [← hd2] using this
        linarith [atn_sqrt_405, hd111, hO]
      · simpa [← ht2] using ht
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_38]
  push Not at hd111
  have hd104a : 1.04 < d2 := by linarith
  have ht102_2 : t2 > 0.21 := by
    have h102 := kcFact102
    rcases h102 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b with hlt | ht
    · have hlt' : d2 < Real.arctan (Real.sqrt 2.9) := by
        have := (dihY_lt_atn_sqrt_iff (b := 2.9) (by norm_num) hy1 hE hJ2).mp hlt
        simpa [← hd2] using this
      linarith [atn_sqrt_29]
    · simpa [← ht2] using ht
  by_cases hd945 : 0.945 < d1
  · have ht101_1 : t1 > 0.155 := by
      have h101 := kcFact101
      rcases h101 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b with hlt | ht
      · have hlt' : d1 < Real.arctan (Real.sqrt 1.914) := by
          have := (dihY_lt_atn_sqrt_iff (b := 1.914) (by norm_num) hy1 hC hJ1).mp hlt
          simpa [← hd1] using this
        linarith [atn_sqrt_1914]
      · simpa [← ht1] using ht
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_38]
  push Not at hd945
  have hd105b : 1.205 < d2 := by linarith
  have ht100_2 : t2 > 0.316 := by
    have h100 := kcFact100
    rcases h100 y1 y3 y7 y8 y0 y5 h1b h3b h7b h8b ⟨h0b.1, hy039⟩ h5b with hlt | ht
    · have hlt' : d2 < Real.arctan (Real.sqrt 6.8158) := by
        have := (dihY_lt_atn_sqrt_iff (b := 6.8158) (by norm_num) hy1 hE hJ2).mp hlt
        simpa [← hd2] using this
      linarith [atn_sqrt_68158]
    · simpa [← ht2] using ht
  by_cases hd074 : 0.74 < d1
  · have ht099_1 : t1 > -0.026 := by
      have h099 := kcFact099
      rcases h099 y1 y2 y7 y9 y0 y6 h1b h2b h7b h9b ⟨h0b.1, hy039⟩ h6b with hlt | ht
      · have hlt' : d1 < Real.arctan (Real.sqrt 0.833) := by
          have := (dihY_lt_atn_sqrt_iff (b := 0.833) (by norm_num) hy1 hC hJ1).mp hlt
          simpa [← hd1] using this
        linarith [atn_sqrt_833]
      · simpa [← ht1] using ht
    refine Or.inr (Or.inl ?_)
    linarith [atn_sqrt_38]
  push Not at hd074
  exfalso
  linarith [atn_sqrt_38]

/-- `Quad.quad3862621143Revised` without `hlpineq`. -/
theorem quad3862621143Revised_noHlpineq :
    ∀ y0 y1 y2 y3 y5 y6 y7 y8 y9 : ℝ,
      (3.01 ≤ y0 ∧ y0 ≤ 4 * h0) →
      (2 ≤ y1 ∧ y1 ≤ 2 * h0) → (2 ≤ y2 ∧ y2 ≤ 2 * h0) →
      (2 ≤ y3 ∧ y3 ≤ 2 * h0) → (2 ≤ y5 ∧ y5 ≤ 2 * h0) →
      (2 ≤ y6 ∧ y6 ≤ 2 * h0) → (2 ≤ y7 ∧ y7 ≤ 2 * h0) →
      (2 ≤ y8 ∧ y8 ≤ 2 * h0) → (2 ≤ y9 ∧ y9 ≤ 2 * h0) →
      (taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5 < 0.206 ∨
       taum y1 y2 y7 y9 y0 y6 + taum y1 y3 y7 y8 y0 y5
         - 0.453 * (dihY y1 y2 y7 y9 y0 y6 + dihY y1 y3 y7 y8 y0 y5) + 0.777 > 0 ∨
       deltaY y1 y2 y7 y9 y0 y6 < 0 ∨ deltaY y1 y3 y7 y8 y0 y5 < 0) := by
  intro y0 y1 y2 y3 y5 y6 y7 y8 y9 h0b h1b h2b h3b h5b h6b h7b h8b h9b
  by_cases hO : dihY y1 y3 y7 y8 y0 y5 < dihY y1 y2 y7 y9 y0 y6
  · have h := quad3862621143RevisedWlog_noHlpineq y0 y1 y3 y2 y6 y5 y7 y9 y8
      h0b h1b h3b h2b h6b h5b h7b h9b h8b
    rcases h with h | h | h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso; linarith
  · have h := quad3862621143RevisedWlog_noHlpineq y0 y1 y2 y3 y5 y6 y7 y8 y9
      h0b h1b h2b h3b h5b h6b h7b h8b h9b
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h hO

/-! ## §3 `ineq119TauVEF` (Q4 port) without `hlpineq` -/

/-- `Quad.ineq119TauVEF` (`LpGeoQuadSupply.lean:230`) with the `LpIneqs` premise
dropped: `quad3862621143Revised` is replaced by `quad3862621143Revised_noHlpineq`
and `"3862621143 side"` is replaced by `kcFact098`. -/
theorem ineq119TauVEF_noHlpineq {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hmain : Kepler.Text.lp_main_estimate)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)).ncard = 4)
    (_hb5 : y5Fan V (ESTD V) (v, w) ≤ 2.52) (_hb6 : y6Fan (v, w) ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) (v, w) ≤ 2.52) (hb9 : y9Fan V (ESTD V) (v, w) ≤ 2.52)
    (htauq : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V (ESTD V) (v, w))
        (y4pFan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w))
        (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w)))
    (htauq_f : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y2Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y3Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y5Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y6Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y7Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y8Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y9Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w))))
    (hsplit : azimDart V (ESTD V) (v, w) =
      dihY (y1Fan (v, w)) (y3Fan V (ESTD V) (v, w)) (y7Fan V (ESTD V) (v, w))
          (y8Fan V (ESTD V) (v, w)) (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
          (y5Fan V (ESTD V) (v, w))
        + dihY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
          (y9Fan V (ESTD V) (v, w)) (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
          (y6Fan (v, w))) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w))
      - 0.453 * azimDart V (ESTD V) (v, w) + 0.777 ≥ 0 := by
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  set f := fFanPairExt 0 V (ESTD V) (v, w) with hf
  set c : ℝ := y4pFan V (ESTD V) f with hc
  have hfd : f ∈ dart1OfFan V (ESTD V) := yk_fd_in hfan hd
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face f).ncard = 4 := by
    have hmem1 : f ∈ orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap (v, w) := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      show fFanPair 0 V (ESTD V) (v, w) = f
      rw [hf]
      simp only [fFanPairExt, if_pos hd]
    have hEq := orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
    show (orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap f).ncard = 4
    rw [hEq]
    exact h4
  have hcge : (2.52 : ℝ) ≤ c := y4pFan_ge_252_of_card_gt_3 hlpfan hfd (by omega)
  have hcle : c ≤ 4 * h0 := y4pFan_le_4h0 hfan hsub hfd
  have hcross := tauqCrossSplitOf hfan hd h4 htauq htauq_f
  set u : V3 := inverse1SigmaFan 0 V (ESTD V) w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V (ESTD V) u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw0, hσw'v0, hx0, hx1, hx2, hx3⟩ := hcyc
  have hσvw : sigmaFan 0 V (ESTD V) v w = w' := by
    rw [hw'_def]; exact hσvw0
  have hfw : f = (w, u) := hf.trans hx0
  have hfdu : (w, u) ∈ dart1OfFan V (ESTD V) := by rw [← hfw]; exact hfd
  have hσwu : sigmaFan 0 V (ESTD V) w u = v := by
    have h := (INVERSE1_SIGMA_FAN hfan).2.1 v (by rw [Set.pair_comm]; exact hd)
    rwa [← hu_def] at h
  have hc_eq : c = dist u v := by
    rw [hc, hfw]
    rw [(ys_eq_alt hfan hfdu).2.2.2.1, hσwu]
  have hy7 : y7Fan V (ESTD V) (v, w) = ‖u‖ := (y78_eq hfan hd h4).2
  have hy8 : y8Fan V (ESTD V) (v, w) = dist w' u := (y78_eq hfan hd h4).1
  have hy9 : y9Fan V (ESTD V) (v, w) = dist w u := by
    have h := y9_eq hfan hd h4
    dsimp only at h
    rw [← hu_def] at h
    exact h
  obtain ⟨y1e, y2e, y3e, y4pe, y5e, y6e⟩ := ys_eq hfan hd
  have hy5' : y5Fan V (ESTD V) (v, w) = dist v w' := by
    rw [y5e, hσvw]
  have hy3' : y3Fan V (ESTD V) (v, w) = ‖w'‖ := by
    rw [y3e, hσvw]
  have b1 : (2 : ℝ) ≤ y1Fan (v, w) ∧ y1Fan (v, w) ≤ 2 * h0 :=
    ⟨y1_lo hfan hsub hd, y1_hi hfan hsub hd⟩
  have b2 : (2 : ℝ) ≤ y2Fan (v, w) ∧ y2Fan (v, w) ≤ 2 * h0 :=
    ⟨y2_lo hfan hsub hd, y2_hi hfan hsub hd⟩
  have b3 : (2 : ℝ) ≤ y3Fan V (ESTD V) (v, w) ∧ y3Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y3_lo hfan hsub hd, y3_hi hfan hsub hd⟩
  have b5 : (2 : ℝ) ≤ y5Fan V (ESTD V) (v, w) ∧ y5Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y5_lo hfan hpack hd, y5_hi_std2 hfan rfl hd⟩
  have b6 : (2 : ℝ) ≤ y6Fan (v, w) ∧ y6Fan (v, w) ≤ 2 * h0 :=
    ⟨y6_lo hfan hpack hd, y6_hi_std2 rfl hd⟩
  have b7 : (2 : ℝ) ≤ y7Fan V (ESTD V) (v, w) ∧ y7Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y7_lo hfan hsub hd, y7_hi hfan hsub hd⟩
  have b8 : (2 : ℝ) ≤ y8Fan V (ESTD V) (v, w) ∧ y8Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y8_lo hfan hpack hd, by linarith [hb8, hh0]⟩
  have b9 : (2 : ℝ) ≤ y9Fan V (ESTD V) (v, w) ∧ y9Fan V (ESTD V) (v, w) ≤ 2 * h0 :=
    ⟨y9_lo hfan hpack hd, by linarith [hb9, hh0]⟩
  by_cases hc301 : 3.01 ≤ c
  · have hC3 := quad3862621143Revised_noHlpineq c (y1Fan (v, w)) (y2Fan (v, w))
      (y3Fan V (ESTD V) (v, w)) (y5Fan V (ESTD V) (v, w)) (y6Fan (v, w))
      (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) (y9Fan V (ESTD V) (v, w))
      ⟨hc301, hcle⟩ b1 b2 b3 b5 b6 b7 b8 b9
    rcases hC3 with hq | hcomb | hδ1 | hδ2
    · have hge := ineq_tau4_tauVEF_std V hlpfan hmain.1 (v, w)
        ⟨mem_dartsTl hd, h4⟩
      rw [htauq] at hge
      linarith
    · rw [htauq, hcross, hsplit]
      linarith
    · exfalso
      have hpos : 0 ≤ deltaY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
          (y9Fan V (ESTD V) (v, w)) c (y6Fan (v, w)) := by
        have h := DELTA_Y_POS_4POINTS (0 : V3) w u v
        rw [dist_zero_left, dist_zero_left, dist_zero_left, ← hc_eq] at h
        rw [show ‖w‖ = y2Fan (v, w) from rfl,
            show ‖u‖ = y7Fan V (ESTD V) (v, w) from hy7.symm,
            show ‖v‖ = y1Fan (v, w) from rfl,
            show dist w v = y6Fan (v, w) from by rw [y6e, dist_comm],
            show dist w u = y9Fan V (ESTD V) (v, w) from hy9.symm] at h
        have hp : deltaY (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w)) (y1Fan (v, w))
            c (y6Fan (v, w)) (y9Fan V (ESTD V) (v, w))
            = deltaY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
              (y9Fan V (ESTD V) (v, w)) c (y6Fan (v, w)) := by
          unfold deltaY deltaX; ring_nf
        rwa [hp] at h
      linarith
    · exfalso
      have hpos : 0 ≤ deltaY (y1Fan (v, w)) (y3Fan V (ESTD V) (v, w))
          (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) c
          (y5Fan V (ESTD V) (v, w)) := by
        have h := DELTA_Y_POS_4POINTS (0 : V3) v w' u
        rw [dist_zero_left, dist_zero_left, dist_zero_left] at h
        rw [show ‖v‖ = y1Fan (v, w) from rfl,
            show ‖w'‖ = y3Fan V (ESTD V) (v, w) from hy3'.symm,
            show ‖u‖ = y7Fan V (ESTD V) (v, w) from hy7.symm,
            show dist w' u = y8Fan V (ESTD V) (v, w) from hy8.symm,
            show dist v u = c from by rw [dist_comm, ← hc_eq],
            show dist v w' = y5Fan V (ESTD V) (v, w) from hy5'.symm] at h
        exact h
      linarith
  · push Not at hc301
    have hside := kcFact098
    have hbox5 : (2 * h0 : ℝ) ≤ c ∧ c ≤ 3.01 :=
      ⟨by linarith [hcge, hh0], hc301.le⟩
    have h1s := hside (y1Fan (v, w)) (y3Fan V (ESTD V) (v, w))
      (y7Fan V (ESTD V) (v, w)) (y8Fan V (ESTD V) (v, w)) c (y5Fan V (ESTD V) (v, w))
      b1 b3 b7 b8 hbox5 b5
    have h2s := hside (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V (ESTD V) (v, w))
      (y9Fan V (ESTD V) (v, w)) c (y6Fan (v, w)) b1 b2 b7 b9 hbox5 b6
    rw [htauq, hcross, hsplit]
    linarith

/-! ## §4 Unconditional `KcQ4PerDart` (no `LpIneqs`, D1 discharged) -/

/-- **`KcQ4PerDart` unconditional**: no `LpIneqs`, no geometric premise —
the D1 dictionary is supplied by `dart4_tauVEF_eq_tauq` and
`dart4_azim_cross_split`. -/
theorem kcQ4PerDart_uncond (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hmain : lp_main_estimate) (hc : Contravening V) {d : V3 × V3}
    (hd : d ∈ dartOfFan V (ESTD V)) :
    KcQ4PerDart V hfan d := by
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  intro y hy
  have hyd : y ∈ dart1OfFan V (ESTD V) :=
    dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1)
  have h4 : ((kcH V hfan).face y).ncard = 4 := hy.2
  obtain ⟨hb5, hb6, hb8, hb9⟩ :=
    dart4Box252 hfan hlpfan.2.2.2.1 hlpfan.2.2.2.2 hyd
  have hfd : fFanPairExt 0 V (ESTD V) y ∈ dart1OfFan V (ESTD V) :=
    yk_fd_in hlpfan.1 hyd
  have hface_eq : (hypermapOfFanTl V (ESTD V) hlpfan.1).face
        (fFanPairExt 0 V (ESTD V) y) =
      (hypermapOfFanTl V (ESTD V) hlpfan.1).face y := by
    have hmem1 : fFanPairExt 0 V (ESTD V) y ∈
        orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap y := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hyd]
      simp only [fFanPairExt, if_pos hyd]
    exact orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face
      (fFanPairExt 0 V (ESTD V) y)).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face y) =
      tauq (y1Fan (fFanPairExt 0 V (ESTD V) y))
        (y2Fan (fFanPairExt 0 V (ESTD V) y))
        (y3Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) y))
        (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) y))
        (y5Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) y))
        (y6Fan (fFanPairExt 0 V (ESTD V) y))
        (y7Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) y))
        (y8Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) y))
        (y9Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) y)) := by
    rw [← hface_eq]
    exact dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfd h4f
  exact ineq119TauVEF_noHlpineq (V := V) hlpfan hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hyd h4)
    htauq_f
    (dart4_azim_cross_split hlpfan.1 hlpfan.2.1 hyd h4)

#print axioms kcP3Certified
#print axioms quad3862621143Revised_noHlpineq
#print axioms ineq119TauVEF_noHlpineq
#print axioms kcQ4PerDart_uncond

end

end Kepler.Nli.Kc.Q4NoLp
