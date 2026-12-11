/-
Phase 2 acceptance gate G2: the tame plane graph classification theorem.

Assembles `KernCert.completeness_tame` with the four per-seed certificate facts:
- Tri (`p = 0`): unified 3-in-1 pure-kernel Two-Phase Iso-DAG certificate in
  `TriIsoCert/Main.lean` (`TriIsoCert.same_0_tame`, zero `native_decide`,
  zero `sorryAx`, pure Standard Three).
- Quad (`p = 1`): unified 3-in-1 pure-kernel Two-Phase Iso-DAG certificate in
  `QuadIsoCert/Main.lean` (`QuadIsoCert.same_1_tame`, zero `native_decide`,
  zero `sorryAx`, pure Standard Three).
- Hex (`p = 3`): unified 3-in-1 pure-kernel `ProdCert` v2 Iso-DAG certificate in
  `HexIsoCert/Main.lean` (`HexIsoCert.Main.same_3_tame`, 165 shards, zero
  `native_decide`, zero `sorryAx`, pure Standard Three).
- Pent (`p = 2`): existing `CertPent` (198 `native_decide` shards: Pent/PentR*).
-/
import Kepler.Graphs.TriIsoCert.Main
import Kepler.Graphs.QuadIsoCert.Main
import Kepler.Graphs.CertPent
import Kepler.Graphs.HexIsoCert.Main

namespace Kepler.Graphs

/-- **G2**: every tame plane graph is isomorphic (in the sense of
`PlaneGraphIso.iso_fgraph`, which allows mirror images) to a graph in the
Flyspeck-Tame Archive. -/
theorem tame_classification {g : Graph} (hpg : PlaneGraphs g) (ht : tame g) :
    inIso g.fgraph Archive :=
  KernCert.completeness_tame TriIsoCert.same_0_tame QuadIsoCert.same_1_tame
    (fun g h _ => same_2 g h) HexIsoCert.Main.same_3_tame hpg ht

end Kepler.Graphs
