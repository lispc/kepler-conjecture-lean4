/-
  Kepler.Text.LP.GeoCore.LpGeoCoreMain — CK1d closure: the `LpGeoCoreX`
  main half with the archive nodes certificate supplied, lane
  `lp-u1-geoport-w1` (2026-12-08).

  `LpGeoWitness.LpGeoCoreX_mainHalf` carries the archive `GoodListNodesTl`
  supply as an explicit hypothesis (`hnodesAll`).  Here it is discharged by
  the CK1d archive certificate (`LpNodesAll.goodListNodesArchiveAll`):

  * `LpGeoCoreX_mainHalf_closed` — the `LpGeoCoreX` statement with the
    `ModelSatX` conjunct dropped, ALL U1-side hypotheses discharged
    (remaining gap = CK2/CK3's 225-family `ModelSatX` supply).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; axiom probes at
  the bottom.
-/
import Kepler.Text.LP.GeoCore.LpGeoWitness
import Kepler.Text.LP.GeoCore.LpNodesAll

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.Witness

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP.G5

/-- **CK1d 闭合形**：`LpGeoCoreX` 去掉 `ModelSatX` 合取项的端点，且
archive 的 `GoodListNodesTl` 供给已由 CK1d 证书消去——U1 侧假设全清。 -/
theorem LpGeoCoreX_mainHalf_closed :
    Kepler.Assembly.LpIneqs → Kepler.Text.lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ MainSatX ⟨L⟩ P :=
  LpGeoCoreX_mainHalf (fun L hL => Nodes.goodListNodesArchiveAll L hL)

#print axioms LpGeoCoreX_mainHalf_closed

end Kepler.Text.LP.GeoCore.Witness
