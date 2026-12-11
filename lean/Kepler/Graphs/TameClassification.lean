/-
Phase 2 acceptance gate G2: the tightened `S7` tame plane graph classification theorem.

Assembles all four per-seed pure-kernel certificates with ZERO `native_decide`:
- Tri (`p = 0`): unified 3-in-1 pure-kernel Two-Phase Iso-DAG certificate in
  `TriIsoCert/Main.lean` (`TriIsoCert.same_0_tame`, lifted via `tameTightS7_imp_tame`,
  zero `native_decide`, zero `sorryAx`, pure Standard Three).
- Quad (`p = 1`): unified 3-in-1 pure-kernel Two-Phase Iso-DAG certificate in
  `QuadIsoCert/Main.lean` (`QuadIsoCert.same_1_tame`, lifted via `tameTightS7_imp_tame`,
  zero `native_decide`, zero `sorryAx`, pure Standard Three).
- Pent (`p = 2`): unified 3-in-1 pure-kernel `ProdCert` v2 + `TameTight S7` Iso-DAG
  certificate in `PentIsoCertS7/Main.lean` (`PentIsoCertS7.same_2_tame_tight_archive`,
  80 shards, zero `native_decide`, zero `sorryAx`, pure Standard Three).
- Hex (`p = 3`): unified 3-in-1 pure-kernel `ProdCert` v2 Iso-DAG certificate in
  `HexIsoCert/Main.lean` (`HexIsoCert.Main.same_3_tame`, 165 shards, lifted via
  `tameTightS7_imp_tame`, zero `native_decide`, zero `sorryAx`, pure Standard Three).
-/
import Kepler.Graphs.TriIsoCert.Main
import Kepler.Graphs.QuadIsoCert.Main
import Kepler.Graphs.PentIsoCertS7.Main
import Kepler.Graphs.HexIsoCert.Main

namespace Kepler.Graphs

/-- **G2 (S7 tightened, zero `native_decide`)**: every `S7`-tightened tame plane
graph is isomorphic (in the sense of `PlaneGraphIso.iso_fgraph`, which allows
mirror images) to a graph in the Flyspeck-Tame Archive. -/
theorem tame_classification_tight_s7 {g : Graph} (hpg : PlaneGraphs g)
    (ht : TameTight.tameTightS7 g) : inIso g.fgraph Archive := by
  have ht0 : tame g := TameTight.tameTightS7_imp_tame ht
  obtain ⟨p, hr, hfin⟩ := hpg
  have hinv : ∀ g', RTranCl (next_plane p) (Seed p) g' → inv g' :=
    fun g' hg' =>
      RTranCl_induct hg' inv_Seed (fun a b hab ha => inv_inv_next_plane a b hab ha)
  have hr0 : RTranCl (next_plane0 p) (Seed p) g :=
    RTranCl_subset2 hr
      (fun g' hg' x hx => mgp_next_plane0_if_next_plane (inv_mgp (hinv g' hg')) hx)
  have hp : p ≤ 3 := tame5 hr0 hfin ht0
  have htep : TameEnumP p g := ⟨TameEnum_comp hr hfin ht0, hfin⟩
  have hc : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact TriIsoCert.same_0_tame g htep ht0
  · exact QuadIsoCert.same_1_tame g htep ht0
  · exact PentIsoCertS7.same_2_tame_tight_archive g htep ht
  · exact HexIsoCert.Main.same_3_tame g htep ht0

end Kepler.Graphs
