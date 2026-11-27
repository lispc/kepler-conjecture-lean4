/-
PackingAuto22: port of `scripts/packing/counting_spheres.hl` (Flyspeck chapter
"packing / Counting Spheres", T. Hales, 7335 lines; 1 def + 92 theorems).

FILE MAP (how this feeds the final Kepler count)
  This chapter is the density-asymptotics machinery feeding the final Kepler
  count: a packing's points inside the ball `B(0,r)` number at most
  `pi r^3 / sqrt 18 + c r^2`, and the local "counting" side of the Kepler
  inequality reduces to classifying polyhedral Voronoi cells around packing
  points.  The file carries three payloads.
  (a) Planar polyhedron kit (polytope1-style, `real^2`): supporting-hyperplane
      facet representations (`facet_rep_*`), cyclic `Arg`-sorting of facets
      (`poly_sort_*`, `POLYSORT_BIJ2`), the bisector-insertion toolkit, and the
      EUSOTYP/EUSOTYP2 "Euler stereotypical" theorems producing the g/h vertex
      walks around a facet used to sum dihedral angles.
  (b) Volumetric reduction: `fchanged`/`sol` analysis of facets (`GOTCJAH`:
      `2*pi - 2*n*asn(t*sin(pi/n)) <= sol 0 WF`), rcone geometry, wedge
      decomposition, and the 4*pi facet solid-angle sum
      `POLYHEDRON_FACET_SUM_4Pi`.
  (c) Counting endgame: finiteness of packings in the annulus
      (`fat_lemma1`), weak saturation (`weak_saturation`,
      `SATURATE_BALL_ANNULUS`), the YSSKQOY theta-angle bank feeding
      `DLWCHEM` (a saturated annulus packing has `CARD V = 13 \/ 14 \/ 15`)
      and `XULJEPR` (existence of a unit-norm-2 center forces the local
      annulus inequality).  DLWCHEM/XULJEPR are the counting branch facts
      consumed by the final Kepler count (packing2/counting lane).
  Source layout: 1 `new_definition` (`poly_sort_fn`) + 2 `new_specification`s
  (`facet_rep_a/b`, `bisector_point`) + 92 theorems.

ENCODING NOTES
  - HOL `real^3` <-> `V3` (Kepler.Geom); `packing` <-> `Packing`
    (Kepler/Statement.lean:35); `ball_annulus` <-> `ballAnnulus`
    (PackingAuto2: `closedBall 0 (2*h0) \ ball 0 2`, the Marchal annulus);
    `2 % v` scaling <-> `t • v`; `vec 0` <-> `0`.
  - HOL `real^2` (planar section: facets, `Arg`-sorts, EUSOTYP_simple) <-> `ℂ`:
    complex `Arg`, `/`, `norm` are native there; the planar dot product is
    `dot2 a b = (a * conj b).re` (= the standard real inner product under
    re/im coordinates); planar `polyhedron/facet_of` are faithful copies of
    polytope1.ml facet_of/polyhedron (H-representation, aff_dim form).
  - HOL `Arg` (Ysskqoy kit, range `[0, 2π)`) <-> `holArg` (the `[0, 2π)` lift
    of `Complex.arg`, defined in the encoding layer below).  SF22/SF27
    statement-fix batch (minesweep report §3): `ARG_ORDER`, `insert_v`,
    `poly_sort_fn`, `POLYSORT_BIJ2`, `EUSOTYP_simple` are stated over
    `holArg`, the faithful HOL `Arg` (same defect class as the ARG_INV_ALT
    port note at its block).
  - SF30 (bisector refill wave): the `bisector_point` family joins the
    `holArg` list — `bisector_point_exists`/`bisector_point_props` are
    restated over `holArg` (the frozen spec was `Complex.arg`-based, same
    defect class as the SF22/SF27 batch above); the refill consumes `hmin`
    directly as a `holArg` inequality and only uses the exact polar
    representation `p22_holArg_cos_sin` — never an `arg`-order to
    `holArg`-order transfer (`holArg` is injective but NOT monotone in
    `Complex.arg`).
  - `facet_rep_a/b` and `bisector_point` are `new_specification`s: ported via
    `Classical.choose` from their existence theorems (faithful and
    choice-free-in-statements).
  - `measurable s` <-> `MeasurableSet volume s` (PackingAuto10
    style); `radial_norm r x C` <-> `Kepler.Geom.radialNorm`; `normball p r`
    <-> `Metric.closedBall p r` (HOL closed ball); `sol` <-> `Kepler.Geom.sol`.
  - `BIJ f a b` <-> `Set.BijOn f a b`; `INJ f a b` <-> `Set.InjOn f a b` plus
    image containment; `HAS_SIZE n` <-> `s.Finite ∧ s.ncard = n`; `CARD s` <->
    `s.ncard`; `1..n` <-> `Finset.Icc 1 n`; sums over sets <-> `∑ x ∈ s.toFinset`
    under `open Classical in` (HOL `sum V f`).
  - `is_realinterval s` <-> `∃ a b, s = Icc a b`; `real_interval [a,b]` <->
    `Icc a b`; `has_real_derivative f f' (atreal x within s)` <->
    `HasDerivWithinAt f f' s x`; the Calc_derivative artifact `derived_form`
    is encoded pointwise as `derivedFormP22 f f' x s`.
  - Fan/hypermap kit: `hypermap1_of_fanx (x,V,E)` is `Fan.hypermapOfFan`
    (Fan.lean:1189; the `hfan : FAN x V E` proof argument is the same
    irrelevance-witness convention as ConformingDefs.lean:14-18); flyspeck
    `dart/edge_map/face_map/node/face_set/number_of_faces/plain_hypermap/
    simple_hypermap H` map to the `Hypermap` API fields.  DEF-FIX
    (`docs/def-fix-charters/pa22-poly-defix/gate-PackingAuto22.md`): the
    former `_p22` stubs (`verticesP22`/`edgesP22`/`dartsetLeadsIntoFanP22`
    = `∅`, `topologicalComponentYfanP22` = `True`, `d1FanP22` = `∅`,
    `eFanP22` = `id`, `hypermap1OfFanxP22` = the empty hypermap) are now
    `Set.extremePoints ℝ p`, `Polytope.edges p`, `Fan.dart1OfFan`,
    `Fan.eFanPair`, `dartsetLeadsIntoFan`, `Fan.topologicalComponentYfan`,
    `Fan.hypermapOfFan`.  The dart type is the contracted pair `V3 × V3`
    (`Fan.contractedDart`, fan_defs.hl:128), matching `Fan.hypermapOfFan`.
  - `cone0 x U` is DEFINED here as `affGt {x} U` (flyspeck cone0 = aff_gt of
    the apex through U; CONE0_AFF_GT becomes rfl).
  - `regular_spherical_polygon_area th k` is DEFINED here in closed form
    `2*pi - 2*k*asn(cos th * sin (pi/k))` (matches its flyspeck value at
    `th = cos 0.797`, i.e. theorem regular_spherical_polygon_area_797);
    `asnFnhk`, `vol_solid_triangle`, `local_annulus_inequality`,
    `pack_ineq_def_a` are `_p22` stubs (`weakly_saturated` now aliases the
    real PackingAuto3 definition, DEF-FIX 2026-11-06).

## NEEDS (giant fill-in markers)
  - `weaklySaturatedP22`: DEF-FIX 2026-11-06 (lane `pa22-10-chain`): the
    former `True` stub is now the alias `weakly_saturated` of PackingAuto3
    (import added; the real `weak_saturation` proof below consumes it).
    `localAnnulusInequalityP22`, `packIneqDefAP22`: NEEDS pack1.hl
    (PackingAuto1, no olean).  `asnFnhkP22`: NEEDS Ysskqoy.hl
    (PackingAuto18 bank, no olean).  `volSolidTriangleP22`: NEEDS sphere.hl
    vol_solid_triangle.  `THETA_BOUNDS`: NEEDS Flyspeck_constants.bounds
    (`h0 < sqrt 3`, cf. PackingAuto15.H0_LT_SQRT2, not importable here).
-/

import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto3
import Kepler.Text.PackingAuto5
import Kepler.Text.PackingAuto6
import Kepler.Text.PackingAuto7
import Kepler.Text.PackingAuto8
import Kepler.Text.PackingAuto10
import Kepler.Text.PackingAuto11
import Kepler.Text.PackingAuto12
import Kepler.Text.PackingAuto13
import Kepler.Text.PackingAuto15
import Kepler.Text.Polytope
import Kepler.Text.P22EdgeCount
import Kepler.Text.IneqClosureDefs
import Kepler.Text.PolyAuto7
import Kepler.Text.ConformingAuto23
import Mathlib
import Kepler.Text.PackingAuto22.Part01
import Kepler.Text.PackingAuto22.Part02
import Kepler.Text.PackingAuto22.Part03

set_option maxHeartbeats 5000000
set_option linter.unusedVariables false

