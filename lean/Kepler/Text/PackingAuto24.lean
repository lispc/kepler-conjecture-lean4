/-
PackingAuto24: port of `scripts/packing/REUHADY.hl` (Flyspeck chapter
"packing / Marchal cells", Vu Khac Ky, 8357 lines; 1 def + 11 theorems,
headlined by the measure-splitting/annulus book lemma `REUHADY1`).

FILE MAP (how this feeds the final Kepler count)
  The chapter establishes that, along a short edge `u0u1` of a saturated
  packing, the Marchal cells lying inside the closed azimuth wedge
  `wedge_ge u0 u1 n1 n2` have total dihedral angle exactly
  `azim u0 u1 n1 n2` (`REUHADY1`, the 8100-line giant refinement proof).
  Supporting kit: Harrison wedge lemmas (`WEDGE_SIMPLE`,
  `WEDGE_GE_WEDGE`: closed wedge = open wedge + the two azimuth level
  sets), Harrison `Arg`/halfline lemmas (`ARG_EQ_SUBSET_HALFLINE`,
  `ARG_DIV_EQ_SUBSET_HALFLINE`), the coplanarity of azimuth level sets
  (`COPLANAR_AZIM_EQ`), and the measure facts
  `MEASURABLE_CONIC_CAP_WEDGE_GE` /
  `VOLUME_CONIC_CAP_WEDGE_GE_VS_CONIC_CAP` (wedge proportionality of
  conic-cap volume) that downstream annulus estimates consume.
  Downstream in HL, OXLZLEZ3.hl instantiates `REUHADY1` on leaf cells
  (its `REUHADY`); the pack_concl conclusions `REUHADY_concl` /
  `REUHADY_concl_version2` (already stated in PackingAuto2) are
  discharged from `REUHADY1` only with the extra leaf-cell wedge
  disjointness input (HL `Leaf_cell.WEDGE_GE_ALMOST_DISJOINT`), so the
  capstones here are stated statement-identically to PackingAuto2 for
  merge-time discharge; since 2026-09-30 they are WIRED to `REUHADY1`
  with every other hypothesis synthesized genuinely in this file
  (wedge disjointness included), so their remaining content is exactly
  `REUHADY1` + the `p24_REUHADY_nondeg_azim` azimuth exclusion (2026-10-08
  split of the `p24_REUHADY_nondeg` shim; its `vl1 ≠ vl2` half is
  genuinely closed via `azim_self`).

ENCODING NOTES
  - HOL `real^3` <-> `V3` (Kepler.Geom); `packing` <-> `Packing`;
    `saturated` <-> `PackingAuto2.saturated`; `hl`, `barV`,
    `truncate_simplex`, `set_of_list`, `EL 2`, `mcell_set`, `edgeX`,
    `dihX`, `sum` over sets, `aff_ge`, `wedge_ge` <-> the PackingAuto2
    definitions `hl`, `barV`, `truncateSimplex`, `setOfList`, `elV`,
    `mcellSet`, `edgeX`, `setSum`, `affGe`, `wedgeGe` (imported;
    `wedge_ge` is NOT redefined here).
  - HOL `wedge` (open wedge) <-> `Kepler.Text.wedge` (PackingAuto15 /
    Kepler.Geom.Azim); `conic_cap` <-> `conicCap` (PackingAuto15);
    `collinear{...}` <-> `Collinear3`; `coplanar` <-> `Coplanar ℝ`.
  - HOL `real^2` content (the `Arg` halfline lemmas, planar rays) <->
    `ℂ`: `Complex.arg` is native; the closed halfline `aff_ge {vec 0}
    {b}` is the closed ray `{z : ℂ | ∃ t ≥ 0, z = t • b}` (real-scalar
    smul), matching PackingAuto22's real^2-↔-ℂ precedent.
  - `measurable s` <-> `MeasurableSet s` for Lebesgue `volume`
    (PackingAuto10 style); HOL `vol` <-> `volume.real` (real-valued
    Lebesgue measure, `MeasureTheory.Measure.real` under
    `open MeasureTheory`).

SORRY INVENTORY (giants, with blockers)
  - `REUHADY1`: the 8100-line `prove_by_refinement` giant (HL lines
    239-8356) — REDUCED (2026-09-30 REUHADY wave): the preamble segments
    (a) `barV V 1 [u0;u1]` (= `p24_barV1`, first genuine copy; PA15:578
    twin still a ported sorry), (b) GLTVHUM k-decomposition at k=3
    (= `p24_gltvhum3`, via PA6:1108 public genuine) and (c) leaf-triple
    singleton + omega identification (= `p24_leaf_singleton`, via
    PA12:1677 + PA5:2296, both closed 2026-09-30; PA24 now imports PA12),
    composed into the fan structure `p24_voronoi_pair_split`, are all
    GENUINE (private chain before the theorem). The single residual
    `sorry` is exactly (d), the dihedral-splitting bulk (HL ~400-8356:
    mcell4 leaf-cell realization over the fan + conic-cap/azimuth measure
    sandwich); full map in the REUHADY1 docstring. 2026-10-08 wave: the
    (d) azim-additivity + setSum final-assembly kit landed genuinely
    (`p24_azim_base_shift`, `p24_wedge_ge_split`, `p24_setSum_congr`/
    `_superset_eq`/`_union`; new imports `TopologyFan`/`LuneVolume`),
    shrinking the open work to the mcell4 realization + measure sandwich.
    2026-10-19 二发/三发 waves (lane pa24reuhady): the (d) bulk itself is now
    a layered scaffold (see chapter `## (d) 段分层施工骨架`) with its (d)-local
    pieces genuine (D-FIN finiteness / D6 union-sum bridge / junk-zero
    definitional / D7 end wall / `p24_barV2_far_noncollinear` / final
    assembly `p24_wedge_setSum_eq_azim`); `REUHADY1` is rewritten as a
    genuine assembly over the three scaffold items. File-level `sorryAx`
    entries are now exactly: the two open scaffolds (`p24_cell_cap_dihX`
    = D3+D4+D5 per-arm ratio, HL 2386-7358+8187-8241; `p24_cap_wedge_cover`
    = D1+D2 corridor/cover, HL 345-2386) plus, via scaffold 1
    `p24_wedge_cells_pair_null` — CLOSED 三发 2026-10-19 through
    `import Kepler.Text.PackingAuto17` + `AJRIPQN` — the upstream SF-20
    shim debt (PA13 `SLTSTLO2`/`DDZUPHJ`, PA10 `RVFXZBU` i=2,3, PA14
    `QZKSYKG1`/`QZKSYKG2`). Axiom probe (same day): `p24_barV2_far_noncollinear`
    and `p24_cap_wedge_vol` print [propext, Classical.choice, Quot.sound]
    only (三零); the assembly/`REUHADY1` carry the scaffold `sorryAx` as
    ledgered.
  - `coplanarAzimEq`: FILLED (2026-09-30) from the documented route
    (frame + `azim_eq_azim_iff` + coplanarity plumbing; ingredients
    `p24_exists_azim_point` / `p24_mem_affineSpan_triple`).
  - `measurableConicCapWedgeGe`: FILLED (2026-09-30) via the documented
    ℂ-transport route (private `azim_sub_self` copy + `azim_eq_ang_of_frame`
    + `measurable_ang`, CCV `ccv_measSet_wedge` template): the closed wedge
    `wedgeGe` itself is the continuous preimage of a ℂ Borel fan whose
    closed interval bounds absorb both boundary azimuth level sets, so
    neither `coplanarAzimEq` nor coplanar-nullness is needed here.
  - `volumeConicCapWedgeGeVsConicCap`: FILLED (2026-09-30) once CCV
    (ConicCapVolume) delivered `volumeConicCap` / `volumeConicCapWedge`;
    the closed-vs-open wedge gap is the two azimuth boundary level sets,
    coplanar by `coplanarAzimEq` and null by `p24_coplanar_measure_null`
    (the `MEASURE_NEGLIGIBLE_SYMDIFF` content, as an outer-measure
    sandwich).
  - `REUHADY_p24` / `REUHADY_version2_p24`: RESTRUCTURED (2026-09-30,
    最小件波) — no longer standalone `sorry`s; both now apply `REUHADY1`
    with every other hypothesis synthesized genuinely in this file:
    `WEDGE_GE_ALMOST_DISJOINT_p24` (genuine, gives `REUHADY1`'s closed
    wedge-intersection hypothesis), `p24_REUHADY_extract` (barV/pair
    extraction: `u0,u1 ∈ V` + `¬Collinear3`), `p24_hl_pair_lt_sqrt2`
    (pair half-length, `HL_2` local copy). REMAINING file-level `sorry`
    input: `REUHADY1` itself only — the non-flat-cell existence
    `p24_exists_mcell_not_flat` (the (β) `v1 = v2` residual) is GENUINE
    since the 2026-10-10..12 waves (branch assembly `p24_caseB2_branch`;
    axiom-level taint persists only via upstream PA2/PA10/PA11 interface
    stubs, see the capstone docstrings). The (α)
    `v1 ≠ v2` azimuth exclusion is GENUINE (2026-10-08/09 wave):
    `p24_nondeg_azim_ne` (coordinate kit `p24_tri_data` + the strengthened
    `p24_tri_gamma` with the γ-relation, disk+cone bounds, final packing
    contradiction) closes the `v1 ≠ v2` branch of
    `p24_REUHADY_nondeg_azim`; the OXLZLEZ3 `FCHKUGT`/`EWYBJUA`
    degenerate-branch exclusion has sorried twins at PA18:2159/:2532).
  - `WEDGE_GE_ALMOST_DISJOINT_p24`: FILLED (2026-09-30) genuinely — the
    leaf_cell.hl:154-208 closed-wedge disjointness over
    `p24_exp_azim_mul` (azim exp-additivity via `azim_eq_ang_of_frame` +
    `ang_mul_exp`) and `azim_compl`. PA18:906's same-name twin remains a
    `ported sorry`; pick one at merge.
  - `GRUTOTI1_concl_p24`: SHIMMED (2026-09-19) to the statement-identical
    `PackingAuto2.GRUTOTI1_concl` interface (still `sorry`ed there; the
    Auto23 lane owns the real proof). Delete the `_p24` copy at merge.
    A public re-export `GRUTOTI1_concl_p24_pub` (same file, same
    statement) was added so the PackingConcl assembly can name the twin
    (its `private` is file-scoped).
-/

import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto5
import Kepler.Text.PackingAuto6
import Kepler.Text.PackingAuto12
import Kepler.Text.PackingAuto17
import Kepler.Text.PackingAuto23
import Kepler.Text.ConicCapVolume
import Kepler.Text.Polytope
import Kepler.Text.TopologyFan
import Kepler.Geom.Azim
import Kepler.Geom.LuneVolume
import Mathlib
import Kepler.Text.PackingAuto24.Part01
import Kepler.Text.PackingAuto24.Part02

set_option maxHeartbeats 5000000
set_option linter.unusedVariables false

