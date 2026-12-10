/-
  Kepler.Nli.Kc.KcQ3PerDartNoLp — lane `kc-16-q3-wiring-w1` (2026-12-10).

  Per-dart `KcQ3PerDart` assembly without any `LpIneqs` premise:

  * `kcQ3PerDart_noLp`   : the `Q3Q4PerDart.kcQ3PerDart_of_htauq` body with
    the D3 port `Quad.ineq120TauVEF` replaced by
    `KcQ3NoLp.ineq120TauVEF_noHlpineq` (the 9 LP rows are proved facts);
  * `kcQ3PerDart_uncond` : the same with the D1 geometric dictionary
    discharged unconditionally by `SplitFan.dart4_tauVEF_eq_tauq`
    (`LpGeoD1Assembly.lean:251`) — no premise at all beyond
    `hmain` / `Contravening`.

  Trust: zero `axiom` / `sorry` / `admit` / `native_decide`; never imports
  `Kepler.Nli.Assembly.Nli` (no import cycle) and never mentions
  `LpIneqs`, `nliLp_*`, `3862621143 side` or `4667071578`.
-/
import Kepler.Text.LP.GeoCore.LpKcQ3NoHlpineq
import Kepler.Nli.Kc.Q3Q4PerDart

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Kc.Q3Q4NoLp

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Nli.KcArithKit
open Kepler.Text.LP.GeoCore.KcQ3NoLp
open Kepler.Text.LP.GeoCore.SplitFan
open Kepler.Nli.Kc.Q3Q4
open Kepler.Nli.KcQuadBridge

noncomputable section

/-- `KcQ3PerDart` from the no-`hlpineq` D3 port; the only remaining premise
is the D1 geometric identity `htauq` (per-dart `dart4_tauVEF_eq_tauq`). -/
theorem kcQ3PerDart_noLp (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hlpfan : LpFan V (ESTD V)) (hmain : lp_main_estimate) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V))
    (htauq : ∀ y ∈ quadDarts (kcH V hfan) d,
      Dart4TauEqTauqAt V (ESTD V) hfan y y) :
    KcQ3PerDart V hfan d := by
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  intro y hy
  have hyd : y ∈ dart1OfFan V (ESTD V) :=
    dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1)
  have h4 : ((kcH V hfan).face y).ncard = 4 := hy.2
  obtain ⟨hb5, hb6, hb8, hb9⟩ :=
    dart4Box252 hfan hlpfan.2.2.2.1 hlpfan.2.2.2.2 hyd
  exact ineq120TauVEF_noHlpineq (V := V) hlpfan hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9 (htauq y hy)

/-- **`KcQ3PerDart` unconditional**: no `LpIneqs`, no geometric premise —
the D1 dictionary is supplied by `dart4_tauVEF_eq_tauq`. -/
theorem kcQ3PerDart_uncond (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hmain : lp_main_estimate) (hc : Contravening V) {d : V3 × V3}
    (hd : d ∈ dartOfFan V (ESTD V)) :
    KcQ3PerDart V hfan d := by
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hHd : d ∈ (kcH V hfan).darts := dartOfFan_mem_darts V hfan hc hd
  refine kcQ3PerDart_noLp V hfan hlpfan hmain hc hd ?_
  intro y hy
  exact dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1
    (dartsTl_mem (node_mem_darts (kcH V hfan) hHd hy.1)) hy.2

#print axioms kcQ3PerDart_noLp
#print axioms kcQ3PerDart_uncond

end

end Kepler.Nli.Kc.Q3Q4NoLp
