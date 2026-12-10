import Kepler.Text.LP.GeoCore.LpGeoQuadSupply
import Kepler.Nli.Kc.QuadIneqBridge

/-!
  Kepler/Nli/Kc/Q3Q4PerDart — lane `kc-q3q4-bridge-w1` 阶段 K1（2026-12-10）。

  `KcQ3PerDart`/`KcQ4PerDart`（`Kepler/Nli/Kc/QuadIneqBridge.lean:54/61`，
  HOL `ineq120_tauVEF`/`ineq119_tauVEF` 的逐 4-dart 形）的条件式真证：

  * `kcQ3PerDart_of_htauq`：逐 dart 消费 D3 端口 `ineq120TauVEF`
    （`LpGeoQuadSupply.lean:396`，HOL `lp_ineqs_quads.vhl:169`）；
  * `kcQ4PerDart_of_htauq`：逐 dart 消费 D1 端口 `ineq119TauVEF`
    （`LpGeoQuadSupply.lean:230`，HOL `lp_ineqs_quads.vhl:63`）。

  **条件前提（D1 债，user/orchestrator 2026-12-10 decision A）**：几何字典
  `dart4_tauVEF_eq_tauq`（`lp_ineqs_proofs:1905`）与 `dart4_azim_cross_split`
  （`:2158`）在 split-face kit（`add_triangle-compiled.hl`）内，Lean 树尚无；
  w3 的 S3/S4 在飞，S4 落地后可无条件化。此处的字典以逐 dart 假设传入：

  - `Dart4TauEqTauqAt V E hfan y z`：`tauVEF(face y) = tauq(z 的九个 yFan)`；
  - `Dart4AzimSplit V E y`：`azimDart y` 的两个 `dihY` 拆分。

  数值核（quad 原子 + `3287695934` y4' 界）已在 `LpGeoQuadSupply` 的端口内
  （C1/C2/C3 quad 原子 + `y4pFan_hi`）；本模块只做逐 dart 装配。

  信任：零 `axiom`/`sorry`/`admit`/`native_decide`。
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Kc.Q3Q4

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Nli.KcArithKit
open Kepler.Text.LP.GeoCore.Quad

noncomputable section

/-! ## §1 D1 几何字典（显式前提形） -/

/-- **`dart4_tauVEF_eq_tauq` 逐 dart 形**（HOL `lp_ineqs_proofs:1905`，D1 债）：
`tauVEF (face y)` 等于 `y` 与 `z` 的九个 fan 坐标的 `tauq`。`z = y` 给
`ineq120`/`ineq119` 的 `htauq_d`；`z = f y` 给 `ineq119` 的 `htauq_f`
（`tauqCrossSplitOf` 同口径，两侧 LHS 都是 `tauVEF (face y)`）。 -/
def Dart4TauEqTauqAt (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (y z : V3 × V3) : Prop :=
  tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face y)
    = tauq (y1Fan z) (y2Fan z) (y3Fan V E z) (y4pFan V E z) (y5Fan V E z)
        (y6Fan z) (y7Fan V E z) (y8Fan V E z) (y9Fan V E z)

/-- **`dart4_azim_cross_split` 逐 dart 形**（HOL `lp_ineqs_proofs:2158`，D1 债）：
`azimDart y` = 两个 `dihY` 之和（`w` 与 `w'` 两侧；`u` 在中间）。 -/
def Dart4AzimSplit (V : Set V3) (E : Set (Set V3)) (y : V3 × V3) : Prop :=
  azimDart V E y =
    dihY (y1Fan y) (y3Fan V E y) (y7Fan V E y) (y8Fan V E y)
        (y4pFan V E (fFanPairExt 0 V E y)) (y5Fan V E y)
      + dihY (y1Fan y) (y2Fan y) (y7Fan V E y) (y9Fan V E y)
        (y4pFan V E (fFanPairExt 0 V E y)) (y6Fan y)

/-! ## §2 逐 dart 盒（D3 端口要求的 `y5/y6/y8/y9 ≤ 2.52`） -/

/-- 四边形 dart 的 `y5, y6, y8, y9 ≤ 2.52` 盒（`dartStd4Box` 的逐 dart 供给：
`y5_hi_std2`/`y6_hi_std2`/`y8_hi_std`/`y9_hi_std` + `2·h0 = 2.52`）。 -/
theorem dart4Box252 {V : Set V3} (hfan : FAN 0 V (ESTD V))
    (hsub : V ⊆ ballAnnulus) (hpack : Packing V) {y : V3 × V3}
    (hyd : y ∈ dart1OfFan V (ESTD V)) :
    y5Fan V (ESTD V) y ≤ 2.52 ∧ y6Fan y ≤ 2.52 ∧
      y8Fan V (ESTD V) y ≤ 2.52 ∧ y9Fan V (ESTD V) y ≤ 2.52 := by
  have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact ⟨by linarith [y5_hi_std2 hfan rfl hyd],
    by linarith [y6_hi_std2 rfl hyd],
    by linarith [y8_hi_std hfan rfl hyd],
    by linarith [y9_hi_std hfan rfl hyd]⟩

/-! ## §3 K1：逐 4-dart q3/q4 的条件真证 -/

/-- **`KcQ3PerDart`（条件式）**：逐 dart 消费 D3 端口 `ineq120TauVEF`
（HOL `ineq120_tauVEF`），唯一几何前提 = 逐 dart 的 `dart4_tauVEF_eq_tauq`
（D1 债，`htauq`）。 -/
theorem kcQ3PerDart_of_htauq (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hlpfan : LpFan V (ESTD V)) (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) (hc : Contravening V) {d : V3 × V3}
    (hd : d ∈ dartOfFan V (ESTD V))
    (htauq : ∀ y ∈ quadDarts (kcH V hfan) d,
      Dart4TauEqTauqAt V (ESTD V) hfan y y) :
    Kepler.Nli.KcQuadBridge.KcQ3PerDart V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  intro y hy
  have hyd : y ∈ dart1OfFan V (ESTD V) :=
    dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1)
  have h4 : ((kcH V hfan).face y).ncard = 4 := hy.2
  obtain ⟨hb5, hb6, hb8, hb9⟩ :=
    dart4Box252 hfan hlpfan.2.2.2.1 hlpfan.2.2.2.2 hyd
  exact ineq120TauVEF (V := V) hlpfan hlpineq hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9 (htauq y hy)

/-- **`KcQ4PerDart`（条件式）**：逐 dart 消费 D1 端口 `ineq119TauVEF`
（HOL `ineq119_tauVEF`），几何前提 = `dart4_tauVEF_eq_tauq`（`d` 与 `f d`
两侧）与 `dart4_azim_cross_split`（D1 债）。 -/
theorem kcQ4PerDart_of_htauq (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hlpfan : LpFan V (ESTD V)) (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) (hc : Contravening V) {d : V3 × V3}
    (hd : d ∈ dartOfFan V (ESTD V))
    (htauq : ∀ y ∈ quadDarts (kcH V hfan) d,
      Dart4TauEqTauqAt V (ESTD V) hfan y y)
    (htauq_f : ∀ y ∈ quadDarts (kcH V hfan) d,
      Dart4TauEqTauqAt V (ESTD V) hfan y (fFanPairExt 0 V (ESTD V) y))
    (hsplit : ∀ y ∈ quadDarts (kcH V hfan) d,
      Dart4AzimSplit V (ESTD V) y) :
    Kepler.Nli.KcQuadBridge.KcQ4PerDart V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  intro y hy
  have hyd : y ∈ dart1OfFan V (ESTD V) :=
    dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1)
  have h4 : ((kcH V hfan).face y).ncard = 4 := hy.2
  obtain ⟨hb5, hb6, hb8, hb9⟩ :=
    dart4Box252 hfan hlpfan.2.2.2.1 hlpfan.2.2.2.2 hyd
  exact ineq119TauVEF (V := V) hlpfan hlpineq hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9
    (htauq y hy) (htauq_f y hy) (hsplit y hy)

#print axioms dart4Box252
#print axioms kcQ3PerDart_of_htauq
#print axioms kcQ4PerDart_of_htauq

end

end Kepler.Nli.Kc.Q3Q4
