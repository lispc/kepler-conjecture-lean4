/-
  Kepler.Text.LP.GeoCore.LpGeoWitness — the CK1 assembly: the MainSat-half
  of the `LpGeoCoreX` witness (lane `lp-u1-geoport-w1`, 2026-12-08).

  Composes CK1a (`LpCond`), CK1b (`LpIsoBridge`) and CK1c (`LpGeoPoint`):

  * `geoMainWitnessX_of_fanIso` — `Contravening V` + `FanHypermapIsoList
    V hfan L` (+ the archive goodness pair) ⟹ `∃ P, NonnegX P ∧
    MainSatX ⟨L⟩ P` where the witness point is the geometric `lpGeoPoint`.
    This is the `∃ P, NonnegX P ∧ _ ∧ MainSatX ⟨L⟩ P` half of `LpGeoCoreX`;
    the `ModelSatX ⟨L⟩ P` conjunct is CK2/CK3 (the 225-family supply).

  * `LpGeoCoreX_mainHalf` — the `LpBridgeFix.LpGeoCoreX` statement with the
    `ModelSatX` conjunct dropped (the honest CK1 endpoint).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; axiom probes at
  the bottom.
-/
import Kepler.Text.LP.GeoCore.LpGeoPoint
import LpBridgeFix

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.Witness

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP.G5

/-- **CK1 装配主件**：`Contravening` + Assembly 形同构 + archive 双 goodness
⟹ 几何见证点存在（非负 + 主行）。CK2/CK3 在同一点上补 `ModelSatX`。 -/
theorem geoMainWitnessX_of_fanIso {V : Set V3}
    (hc : Kepler.Assembly.Contravening V)
    {hfan : FAN 0 V (Kepler.Assembly.ESTD V)} {L : fgraph ℕ} {hL : GoodList L}
    (hnodes : Kepler.Text.TameLp.GoodListNodesTl L hL)
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L) :
    ∃ P : LpPointX, NonnegX P ∧ MainSatX ⟨L⟩ P := by
  obtain ⟨h', g, h, hlpfan, hgood, hnodes', hgBij, hcomm, hbijH, hgdec, hiff,
    hh'1, hh'2, hzero⟩ :=
    Kepler.Text.LP.GeoCore.Iso.contraveningLpCondOfFanIso hc hnodes hiso
  -- V 有限（LpFan 的 FAN 合取项）
  have hVfin : V.Finite := hlpfan.1.2.2.1.1
  refine ⟨Point.lpGeoPoint V (Kepler.Assembly.ESTD V) hfan g h ⟨L⟩,
    Point.nonnegX_lpGeoPoint V (Kepler.Assembly.ESTD V) hfan g h ⟨L⟩,
    Point.mainSatX_of_contravening g h hbijH hVfin hc⟩

/-- **CK1 端点形**：`LpBridgeFix.LpGeoCoreX` 去掉 `ModelSatX` 合取项后的
诚实端点（MainSat 半边已闭合）。archive 级 `GoodListNodesTl` 供给（CK1d
数据校验件，`good_list_nodes` 是 HOL tame 证书的逐图义务）作显式假设；
落地后此行由 CK1d 的分片定理直接供给。 -/
theorem LpGeoCoreX_mainHalf
    (hnodesAll : ∀ L ∈ Kepler.Assembly.tameArchiveLists,
      ∃ hL : GoodList L, Kepler.Text.TameLp.GoodListNodesTl L hL) :
    Kepler.Assembly.LpIneqs → Kepler.Text.lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ MainSatX ⟨L⟩ P := by
  intro _ _ V hfan L hL hiso hc
  obtain ⟨hL', hn⟩ := hnodesAll L hL
  exact @geoMainWitnessX_of_fanIso _ hc hfan L hL' hn hiso

#print axioms geoMainWitnessX_of_fanIso
#print axioms LpGeoCoreX_mainHalf

end Kepler.Text.LP.GeoCore.Witness
