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

set_option maxHeartbeats 5000000
set_option linter.unusedVariables false

namespace Kepler.Text

-- 4.36: `Set` is a structure, so `s x` no longer elaborates (no `CoeFun (Set α) …`).
-- Restore the 4.32 application reading file-locally.
private instance instCoeFunSet436 (α : Type*) : CoeFun (Set α) (fun _ => α → Prop) := ⟨Set.Mem⟩

open Kepler.Geom Set Classical

/-! ## Encoding layer (planar section, notation wrappers) -/

/-- Planar dot product on `ℂ` standing in for HOL `dot` on `real^2`. -/
def dot2 (x y : ℂ) : ℝ := (x * star y).re

/-- HOL `Arg` for nonzero arguments (Ysskqoy `ARG` kit, range `[0, 2π)`),
rebuilt from `Complex.arg` (range `(-π, π]`) by lifting negative arguments to
`arg + 2π`.  The original port of `ARG_INV_ALT` used `Complex.arg` directly,
which makes the identity false (HOL `Arg(x/y) = 2*pi - Arg(y/x)` relies on
`Arg` taking values in `[0, 2π)`).  SF22/SF27 statement-fix batch (minesweep
report §3): the same defect class hit `ARG_ORDER`, `insert_v`, `poly_sort_fn`,
`POLYSORT_BIJ2` and `EUSOTYP_simple`; all five are restated over `holArg`.
Defined here in the encoding layer (moved up verbatim from the ARG_INV_ALT
block mid-file) so the earlier poly-sort kit can use it. -/
noncomputable def holArg (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

/-- SF22/SF27 linkage kit: `holArg` is an injective lift of `Complex.arg`
(the two branches map `(-π, 0)` and `[0, π]` to the disjoint intervals
`(π, 2π)` and `[0, π]`), so equal `holArg`s have equal principal arguments.
Used to re-port `poly_sort_antisym` off `Complex.arg`. -/
private theorem p22_holArg_eq_iff (z1 z2 : ℂ) :
    holArg z1 = holArg z2 ↔ Complex.arg z1 = Complex.arg z2 := by
  have hun : ∀ z : ℂ, holArg z =
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi :=
    fun z => rfl
  rw [hun z1, hun z2]
  by_cases h1 : 0 ≤ Complex.arg z1 <;> by_cases h2 : 0 ≤ Complex.arg z2
  · rw [if_pos h1, if_pos h2]
  · rw [if_pos h1, if_neg h2]
    constructor
    · intro heq
      have hb1 := Complex.arg_le_pi z1
      have hb2 := Complex.neg_pi_lt_arg z2
      linarith
    · intro harg
      rw [harg] at h1
      have h2n : Complex.arg z2 < 0 := not_le.mp h2
      linarith
  · rw [if_neg h1, if_pos h2]
    constructor
    · intro heq
      have hb1 := Complex.neg_pi_lt_arg z1
      have hb2 := Complex.arg_le_pi z2
      linarith
    · intro harg
      rw [← harg] at h2
      have h1n : Complex.arg z1 < 0 := not_le.mp h1
      linarith
  · rw [if_neg h1, if_neg h2]
    constructor
    · intro heq; linarith
    · intro harg; linarith

/-- HOL `asn` (arcsin). -/
noncomputable def asn (x : ℝ) : ℝ := Real.arcsin x

/-- HOL `acs` (arccos). -/
noncomputable def acs (x : ℝ) : ℝ := Real.arccos x

/-- HOL `arclength` (sphere.hl:258): `pi/2 + atn2(sqrt(ups_x(a²,b²,c²)),
c² - a² - b²)`.  Alias of the canonical `IneqClosureDefs.arcLengthICD`
(same term, single source of truth; the A4 body is its definition body). -/
noncomputable def arclength22 (r h d : ℝ) : ℝ := arcLengthICD r h d

/-- Planar copy of HOL `aff_dim` (convex1.ml:3784; twin of Polytope.affDim):
`∅ ↦ -1`, else the finrank of the direction of the affine hull. -/
noncomputable def affDimC (s : Set ℂ) : ℤ :=
  if s = ∅ then -1 else (Module.finrank ℝ (vectorSpan ℝ s) : ℤ)

/-- Planar copy of Polytope.`FaceOf` (polytope1.ml:22 face kit). -/
def faceOfC (t s : Set ℂ) : Prop :=
  t ⊆ s ∧ Convex ℝ t ∧
    ∀ a b x : ℂ, a ∈ s → b ∈ s → x ∈ t → x ∈ openSegment ℝ a b → a ∈ t ∧ b ∈ t

/-- Planar copy of HOL `facet_of` (polytope1.ml:1506): `f facet_of s <=>
f face_of s /\ ~(f = {}) /\ aff_dim f = aff_dim s - &1`. -/
def facetOfC (f s : Set ℂ) : Prop :=
  faceOfC f s ∧ f ≠ ∅ ∧ affDimC f = affDimC s - 1

/-- Planar copy of HOL `polyhedron` (polytope1.ml:2546): finite intersection
of halfspaces `{x | a dot x ≤ b}` with `a ≠ 0` (H-representation). -/
def polyhedronC (P : Set ℂ) : Prop :=
  ∃ F : Set (Set ℂ), F.Finite ∧ P = ⋂₀ F ∧
    ∀ h ∈ F, ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b}

/-- HOL `P hull S` = convex hull of `P ∪ S`. -/
noncomputable def hullP22 (P S : Set V3) : Set V3 := convexHull ℝ (P ∪ S)

/-- HOL `normball p r` (measure.hl): the (open) ball, as in flyspeck `ball`. -/
noncomputable def normballP22 (p : V3) (r : ℝ) : Set V3 := Metric.ball p r

/-- HOL `is_realinterval s` (Calc_derivative). -/
def isRealIntervalP22 (s : Set ℝ) : Prop := ∃ a b : ℝ, s = Icc a b

/-- HOL `derived_form` (Calc_derivative kit), encoded pointwise. -/
def derivedFormP22 (f f' : ℝ → ℝ) (x : ℝ) (_s : Set ℝ) : Prop :=
  HasDerivWithinAt f (f' x) _s x

/-- HOL `measurable s` (measure.hl) on ℝ³. -/
def measurableP22 (s : Set V3) : Prop := MeasurableSet s

/-! ## `_p22` fan kit: DEF-FIX wiring to the in-tree fan/polytope API

  (`docs/def-fix-charters/pa22-poly-defix/gate-PackingAuto22.md`)

  The former stubs here (`hypermap1OfFanxP22` = the empty hypermap,
  `verticesP22`/`edgesP22`/`dartsetLeadsIntoFanP22` = `∅`,
  `topologicalComponentYfanP22` = `True`, `d1FanP22` = `∅`, `eFanP22` =
  `id`) made the six statements #4–#8 FALSE-AS-STATED.  They are now the
  real Flyspeck objects, all already ported and standard-three:
  `Fan.hypermapOfFan`, `Set.extremePoints`, `Polytope.edges`,
  `Fan.dart1OfFan`, `Fan.eFanPair`, `dartsetLeadsIntoFan`,
  `Fan.topologicalComponentYfan`.  Darts are the contracted pairs of the
  fan chapter (HOL 4-tuples `(x,v,w,w1)` ↦ `(v,w)`, `Fan.contractedDart`),
  so `pr2`/`pr3` (HOL `pr23 = (x,y,z,t) ↦ (y,z)`, conforming.hl:2249) are
  the two components. -/

/-- HOL dart type: the contracted dart `(v,w)` of `hypermap1_of_fanx`
(`real^3#2`; `Fan.contractedDart`, fan_defs.hl:128). -/
abbrev Dart3 := V3 × V3

/-- HOL `pr2` (conforming.hl:2249 `pr23 = (x,y,z,t) ↦ (y,z)`): the second
dart component. -/
def pr2 (d : Dart3) : V3 := d.1

/-- HOL `pr3` (conforming.hl:2249): the third dart component. -/
def pr3 (d : Dart3) : V3 := d.2

/-- HOL `hypermap1_of_fanx (x,V,E)` (fan.hl) — the proof-parameterized
`Fan.hypermapOfFan` (`Hypermap (V3 × V3)`; `hfan` is its irrelevance
witness, the convention of `ConformingDefs.lean:14-18`). -/
noncomputable def hypermap1OfFanxP22 (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) : Hypermap Dart3 :=
  Fan.hypermapOfFan x V E hfan

/-- HOL `d_fan (x,V,E)` = `dart (hypermap1_of_fanx (x,V,E))`. -/
noncomputable def dFanP22 (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) : Set Dart3 :=
  (hypermap1OfFanxP22 x V E hfan).darts

/-- HOL `d1_fan (x,V,E)` (fan.hl:952, the `(x,v,w,σ v w)` darts): under
the contracted encoding its `(v,w)` projection is `Fan.dart1OfFan`. -/
def d1FanP22 (x : V3) (V : Set V3) (E : Set (Set V3)) : Set Dart3 :=
  Fan.dart1OfFan V E

/-- HOL `e_fan (x,V,E)` (fan.hl): the edge swap `Fan.eFanPair`. -/
def eFanP22 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : Dart3) : Dart3 :=
  Fan.eFanPair V E d

/-- HOL `set_of_edge v V E`: vertices adjacent to `v`. -/
def setOfEdgeP22 (v : V3) (V : Set V3) (E : Set (Set V3)) : Set V3 :=
  {w : V3 | {v, w} ∈ E}

/-- HOL `vertices p` (flyspeck_multivariate.ml:6884): the extreme points. -/
def verticesP22 (p : Set V3) : Set V3 := Set.extremePoints ℝ p

/-- HOL `edges p` (flyspeck_multivariate.ml:6887) = `Polytope.edges`
(`{e | ∃ v w, e = {v,w} ∧ edgeOf (segment ℝ v w) p}`). -/
noncomputable def edgesP22 (p : Set V3) : Set (Set V3) := edges p

/-- HOL `dartset_leads_into_fan (x,V,E) f` (fan.hl): `dartsetLeadsIntoFan`. -/
noncomputable def dartsetLeadsIntoFanP22 (x : V3) (V : Set V3) (E : Set (Set V3))
    (f : Set Dart3) : Set V3 :=
  dartsetLeadsIntoFan x V E f

/-- HOL `topological_component_yfan (x,V,E) U` (yfan.hl): membership in
`Fan.topologicalComponentYfan`. -/
def topologicalComponentYfanP22 (x : V3) (V : Set V3) (E : Set (Set V3))
    (U : Set V3) : Prop :=
  U ∈ Fan.topologicalComponentYfan x V E

/-- DEF-FIX bridge: `Polytope.edges p` agrees with the edge set used by
`POLYHEDRON_FAN`/`WBLARHH`/`AMHFNXP_BIJ` (`edges_p7`, which unpacks
`edgeOf` inline and replaces `affDim (segment ℝ v w) = 1` by `v ≠ w`,
cf. `affDim_segment`). -/
theorem edgesP22_eq_edgesP7 (p : Set V3) : edgesP22 p = edges_p7 p := by
  ext e
  constructor
  · rintro ⟨v, w, rfl, hface, hdim⟩
    exact ⟨v, w, rfl, (affDim_segment v w).mp hdim, hface.1, hface.2.1, hface.2.2⟩
  · rintro ⟨v, w, rfl, hvw, hsub, hconv, hface⟩
    exact ⟨v, w, rfl, ⟨hsub, hconv, hface⟩, (affDim_segment v w).mpr hvw⟩

/-- DEF-FIX bridge: `dFanP22` is the contracted HOL `d1_fan` (the
`finite_dart1_fan` finset of `hypermapOfFan` is exactly `dart1OfFan`). -/
theorem dFanP22_eq_dart1 (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) : dFanP22 x V E hfan = Fan.dart1OfFan V E := by
  have h := (Fan.finite_dart1_fan hfan).coe_toFinset
  simpa only [dFanP22, hypermap1OfFanxP22, Fan.hypermapOfFan] using h

/-- The `FAN` witness of a bounded polyhedron (`POLYHEDRON_FAN` inlined as
in counting_spheres.hl:4842, with `edgesP22 = Polytope.edges`). -/
theorem fanOfPolyhedronP22 (p : Set V3) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) :
    Fan.FAN 0 (verticesP22 p) (edgesP22 p) := by
  rw [edgesP22_eq_edgesP7]
  exact POLYHEDRON_FAN hb hp hi

/-- `hypermap1_of_fanx (vec 0, vertices p, edges p)` for a bounded
polyhedron (the term used by `BIJ_FACET_HYPERFACE`/`HYPERFACE_EXISTS`/
`BIJ_DART_POLYEDGE`). -/
noncomputable def hypermapOfPolyhedronP22 (p : Set V3) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) : Hypermap Dart3 :=
  hypermap1OfFanxP22 0 (verticesP22 p) (edgesP22 p) (fanOfPolyhedronP22 p hb hp hi)

/-- HOL `cone0 x U` (sphere.hl:290 `cone0 v S = affsign sgn_gt {v} S`), i.e.
the open cone `aff_gt {x} U` (`Kepler.Geom.affGt`, counting_spheres.hl:3770
CONE0_AFF_GT). -/
def cone0P22 (x : V3) (U : Set V3) : Set V3 := affGt {x} U

/-- HOL `pad2d3d : real^2 -> real^3`: embed the plane as the 3rd-coordinate-0
subspace (planar `real^2` encoded as `ℂ`). -/
def pad2d3dP22 (z : ℂ) : V3 :=
  WithLp.toLp 2 (fun i : Fin 3 => match i with | 0 => z.re | 1 => z.im | 2 => 0)

/-- HOL `dropout 3 : real^3 -> real^2`: forget the 3rd coordinate. -/
def dropout3P22 (v : V3) : ℂ :=
  Complex.mk ((v : Fin 3 → ℝ) 0) ((v : Fin 3 → ℝ) 1)

/-- HOL `asnFnhk` (sphere.hl:786-787) — alias of the canonical
`IneqClosureDefs.asnFnhk` (same body; `k : ℕ` cast to `ℝ`). -/
noncomputable def asnFnhkP22 (h : ℝ) (k : ℕ) (a b c d : ℝ) : ℝ := asnFnhk h (k : ℝ) a b c d

/-- HOL `regular_spherical_polygon_area th k`, closed form `2*pi - 2*k*asn
(th * sin (pi/k))` (`th` taken as the cosine of the half-angle, matching the
flyspeck usage `regular_spherical_polygon_area (cos 0.797) k`; NEEDS
spherical.hl def to replace). -/
noncomputable def regularSphericalPolygonAreaP22 (th : ℝ) (k : ℕ) : ℝ :=
  2 * Real.pi - 2 * k * asn (th * Real.sin (Real.pi / k))

/-- NEEDS HOL `vol_solid_triangle x u v w r` (sphere.hl). Stub: 0. -/
noncomputable def volSolidTriangleP22 (x u v w : V3) (r : ℝ) : ℝ := 0

/-- HOL `weakly_saturated V r c` (TARJJUW.hl:21-25) — DEF-FIX 2026-11-06
(lane `pa22-10-chain`): the former stub `True` is replaced by an alias of the
in-tree real definition `PackingAuto3.weakly_saturated` (single source of
truth, no body copy; `PackingAuto3` only imports Polytope/Statement/Mathlib,
so this is acyclic).  Downstream statement sites are textually unchanged. -/
def weaklySaturatedP22 (V : Set V3) (r c : ℝ) : Prop := weakly_saturated V r c

/-- HOL `local_annulus_inequality` (pack_defs.hl:202-203) — SF-43: stub 换
本体 = PA2:541 `localAnnulusInequality`（定义转发，下游签名零改）。 -/
def localAnnulusInequalityP22 (V : Set V3) : Prop := localAnnulusInequality V

/-- HOL `6096597438 b` + `6096597438 a` (ineq.hl:1662/1651, Flypaper
`UKBRPFE`): the `cos 0.797` area bound in the verbatim HOL boxes
`[3,64]×[1,1]⁵` and `[1,1]`. -/
def UKBRPFE_bank : Prop :=
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 3 ≤ x1 → x1 ≤ 64 → 1 ≤ x2 → x2 ≤ 1 → 1 ≤ x3 → x3 ≤ 1 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asn797k x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1) ∧
  (∀ h : ℝ, 1 ≤ h → h ≤ 1 → 0.591 - 0.0331 * 64 + 0.506 * lfun 1 + 1 < 0)

/-- HOL `8055810915` (ineq.hl:1635, Flypaper `WAZLDCD`): non-overlap of the
unit-sphere disks, verbatim HOL box `[4, 2.52²]×[4,4]×[(2h0)²,(2h0)²]×[1,1]³`. -/
def WAZLDCD_bank : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    4 ≤ x1 → x1 ≤ (2.52 : ℝ) ^ 2 → 4 ≤ x2 → x2 ≤ 4 →
    (2 * h0) ^ 2 ≤ x3 → x3 ≤ (2 * h0) ^ 2 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.797 + acs (Real.sqrt x1 / 4) - Real.pi / 6 <
      arclength22 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)

/-- HOL `1965189142 a` + `1965189142 34` (ineq.hl:1599/1588, Flypaper
`BIEFJHU`): the `h`-family area bound in the verbatim HOL boxes
`[1,1.26]×[3,34]×[1,1]⁴` and `[1,1.26]×[1,1]⁵`. -/
def BIEFJHU_bank : Prop :=
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 3 ≤ x2 → x2 ≤ 34 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asnFnhk x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x2 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6) ∧
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 1 ≤ x2 → x2 ≤ 1 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.591 - 0.0331 * 34 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6 < 0)

/-- HOL `pack_ineq_def_a` (YSSKQOY.hl:30-31): the conjunction of the five
`ineq` entries tagged `UKBRPFE`/`WAZLDCD`/`BIEFJHU` (ineq.hl:1587-1662),
grouped by Flypaper family. -/
def packIneqDefAP22 : Prop := UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank

/-! ## #1 Finiteness, annulus membership, facet representations -/

/-- HOL `fat_lemma1` (Fatugpd.lemma1): packings in the annulus are finite. -/
theorem fat_lemma1 (S : Set V3) (hP : Packing S) (hS : S ⊆ ballAnnulus) : S.Finite := by
  have hb : S ⊆ Metric.ball 0 (2 * h0 + 1) := fun v hv =>
    Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hS hv).1)
  exact (hP.finite_inter_ball (2 * h0 + 1)).subset fun v hv => ⟨hv, hb hv⟩

/-- HOL `ckq_in_ball_annulus` (pack_defs.hl ball_annulus membership). -/
theorem ckq_in_ball_annulus (v : V3) :
    v ∈ ballAnnulus ↔ 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 ∧ v ≠ 0 := by
  constructor
  · intro h
    have h2 : ¬ (‖v‖ < 2) := by rw [← dist_zero_right]; exact h.2
    have h1 : dist v 0 ≤ 2 * h0 := Metric.mem_closedBall.mp h.1
    exact ⟨le_of_not_gt h2, by rwa [dist_zero_right] at h1,
      fun hv => h2 (by rw [hv]; simp)⟩
  · rintro ⟨h1, h2, -⟩
    exact ⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]), by
      rw [Metric.mem_ball, dist_zero_right]; linarith⟩

/-- HOL `lemma` (counting_spheres.hl:47): upward closure at the endpoint. -/
theorem endpoint_closure_lemma (a2 b c : ℝ) (ha : 0 < a2) (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ t → t < c → a2 * t ≤ b) :
    ∀ t : ℝ, 0 ≤ t → t ≤ c → a2 * t ≤ b := by
  intro t ht htc
  rcases eq_or_lt_of_le htc with heq | hlt
  · subst heq
    by_contra hcon
    have hb : b < a2 * t := by linarith
    have h1 : b / a2 < t := (div_lt_iff₀ ha).mpr (by linarith)
    have hq : a2 * (t / 2) ≤ b := h (t / 2) (by positivity) (by linarith)
    have hlow : t / 2 ≤ b / a2 := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    have ht0 : 0 ≤ (b / a2 + t) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
    have h3 : (b / a2 + t) / 2 < t := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
    have h4 : a2 * ((b / a2 + t) / 2) = (b + a2 * t) / 2 := by
      field_simp
    have h5 := h ((b / a2 + t) / 2) ht0 h3
    rw [h4] at h5
    linarith
  · exact h t ht hlt

/-- HOL `facet_rep_uniq` (counting_spheres.hl:161). GIANT. -/
theorem facet_rep_uniq (P c1 c2 : Set ℂ) (a : ℂ) (b1 b2 : ℝ)
    (hP : polyhedronC P) (h1 : facetOfC c1 P) (h2 : facetOfC c2 P)
    (s1 : P ⊆ {x : ℂ | dot2 a x ≤ b1}) (s2 : P ⊆ {x : ℂ | dot2 a x ≤ b2})
    (e1 : c1 = P ∩ {x : ℂ | dot2 a x = b1}) (e2 : c2 = P ∩ {x : ℂ | dot2 a x = b2}) :
    b1 = b2 ∧ c1 = c2 := by
  -- The new `facetOfC` carries `f ≠ ∅` as its second conjunct (§3a ★note): a
  -- nonempty point of each facet pins the supporting value from both sides
  -- (b1 ≤ b2 ≤ b1 by the supporting inequalities at x and y).
  have h1ne : c1.Nonempty := Set.nonempty_iff_ne_empty.mpr h1.2.1
  have h2ne : c2.Nonempty := Set.nonempty_iff_ne_empty.mpr h2.2.1
  obtain ⟨x, hx1⟩ := h1ne
  obtain ⟨y, hy1⟩ := h2ne
  have hxP : x ∈ P := ((e1 ▸ hx1).1 : x ∈ P)
  have hyP : y ∈ P := ((e2 ▸ hy1).1 : y ∈ P)
  have hxb1 : dot2 a x = b1 := (e1 ▸ hx1).2
  have hyb2 : dot2 a y = b2 := (e2 ▸ hy1).2
  have hb12 : b1 ≤ b2 := by rw [← hxb1]; exact s2 hxP
  have hb21 : b2 ≤ b1 := by rw [← hyb2]; exact s1 hyP
  refine ⟨le_antisymm hb12 hb21, ?_⟩
  rw [e1, e2, le_antisymm hb12 hb21]

/-- Expansion of the planar dot product in coordinates. -/
theorem dot2_expand (z w : ℂ) : dot2 z w = z.re * w.re + z.im * w.im := by
  rw [dot2, Complex.mul_re]
  simp

theorem dot2_comm (z w : ℂ) : dot2 z w = dot2 w z := by
  rw [dot2_expand, dot2_expand]
  ring

theorem dot2_sub_r (z u w : ℂ) : dot2 z (u - w) = dot2 z u - dot2 z w := by
  rw [dot2_expand, dot2_expand, dot2_expand]
  simp [mul_sub]
  ring

theorem dot2_sub_l (z u w : ℂ) : dot2 (u - w) z = dot2 u z - dot2 w z := by
  rw [dot2_expand, dot2_expand, dot2_expand]
  simp [sub_mul]
  ring

/-- HOL `norm1_cauchy_eq` (counting_spheres.hl:216): unit vectors with inner
product 1 coincide. -/
theorem norm1_cauchy_eq (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : dot2 x y = 1) : x = y := by
  have key : ∀ w : ℂ, dot2 w w = ‖w‖ ^ 2 := by
    intro w
    have hns : Complex.normSq w = w.re * w.re + w.im * w.im := Complex.normSq_apply w
    rw [dot2_expand, Complex.sq_norm]
    linarith
  have hxs : dot2 x x = 1 := by rw [key, hx]; norm_num
  have hys : dot2 y y = 1 := by rw [key, hy]; norm_num
  have h0 : dot2 (x - y) (x - y) = 0 := by
    rw [dot2_sub_l, dot2_sub_r, dot2_sub_r, dot2_comm y x]
    linarith
  rw [key] at h0
  have hxy0 : x - y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact eq_of_sub_eq_zero hxy0

/-- Homogeneity of `dot2` in the second argument (private frozen copy kept for
the `facet_rep_*` kit; identical to the public `dot2_smul_right`). -/
private theorem p22_dot2_smul_right (a x : ℂ) (c : ℝ) : dot2 a (c • x) = c * dot2 a x := by
  rw [dot2_expand, dot2_expand]
  have h1 : (c • x : ℂ).re = c * x.re := by simp
  have h2 : (c • x : ℂ).im = c * x.im := by simp
  rw [h1, h2]
  ring

/-- Self inner product equals squared norm (used by `facet_rep_in_facet`). -/
private theorem p22_dot2_self (w : ℂ) : dot2 w w = ‖w‖ ^ 2 := by
  rw [dot2_expand, Complex.sq_norm, Complex.normSq_apply]

/-- Cauchy–Schwarz for the planar dot product (counting_spheres.hl:227 proof
core: `NORM_CAUCHY_SCHWARZ`). -/
private theorem p22_dot2_cauchy (x y : ℂ) : dot2 x y ≤ ‖x‖ * ‖y‖ := by
  have hxs : ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by
    rw [Complex.sq_norm]; exact Complex.normSq_apply x
  have hys : ‖y‖ ^ 2 = y.re * y.re + y.im * y.im := by
    rw [Complex.sq_norm]; exact Complex.normSq_apply y
  have hnn : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases lt_or_ge (dot2 x y) 0 with h0 | h0
  · linarith
  · have hs : (dot2 x y) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      rw [dot2_expand, mul_pow, hxs, hys]
      nlinarith [sq_nonneg (x.re * y.im - x.im * y.re)]
    have hle : |dot2 x y| ≤ |‖x‖ * ‖y‖| := (sq_le_sq).mp hs
    calc dot2 x y ≤ |dot2 x y| := le_abs_self _
      _ ≤ |‖x‖ * ‖y‖| := hle
      _ = ‖x‖ * ‖y‖ := abs_of_nonneg hnn

/-- Additivity of `dot2` in the second argument. -/
theorem dot2_add_right (a x y : ℂ) : dot2 a (x + y) = dot2 a x + dot2 a y := by
  rw [dot2_expand, dot2_expand, dot2_expand]
  simp [Complex.add_re, Complex.add_im]
  ring

/-- Homogeneity of `dot2` in the second argument. -/
theorem dot2_smul_right (a x : ℂ) (c : ℝ) : dot2 a (c • x) = c * dot2 a x := by
  rw [dot2_expand, dot2_expand]
  have h1 : (c • x : ℂ).re = c * x.re := by simp
  have h2 : (c • x : ℂ).im = c * x.im := by simp
  rw [h1, h2]
  ring

/-- A nonzero complex vector has positive self inner product. -/
theorem dot2_self_pos (a : ℂ) (ha : a ≠ 0) : 0 < dot2 a a := by
  rw [dot2_expand]
  have h1 : a.re ≠ 0 ∨ a.im ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact ha (Complex.ext hcon.1 hcon.2)
  rcases h1 with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a.im]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a.re]

/-- HOL `DOT_EQ_IMP_INEQ_LEMMA` (counting_spheres.hl:274). Filled: the shared
hyperplane hypothesis forces `dot2 a' x = (b'/b) * dot2 a x`, so half-space
membership transfers. -/
theorem DOT_EQ_IMP_INEQ_LEMMA (a a' : ℂ) (b b' : ℝ)
    (hiff : ∀ x : ℂ, dot2 a x = b ↔ dot2 a' x = b') (hb : 0 < b) (hb' : 0 < b') :
    ∀ x : ℂ, dot2 a x ≠ 0 → (dot2 a x ≤ b ↔ dot2 a' x ≤ b') := by
  intro x hx
  have key : dot2 a' x = b' * (dot2 a x) / b := by
    have hy : dot2 a ((b / dot2 a x) • x) = b := by
      rw [dot2_smul_right]
      field_simp
    have h2 := (hiff _).mp hy
    rw [dot2_smul_right a' x (b / dot2 a x)] at h2
    have h6 := congrArg (fun t => t * dot2 a x) h2
    rw [mul_right_comm, div_mul_cancel₀ _ hx] at h6
    rw [eq_div_iff (ne_of_gt hb), mul_comm]
    exact h6
  constructor
  · intro hle
    rw [key, div_le_iff₀ hb]
    exact mul_le_mul_of_nonneg_left hle hb'.le
  · intro hle
    rw [key, div_le_iff₀ hb] at hle
    exact le_of_mul_le_mul_left hle hb'

/-- HOL `DOT_EQ_IMP_INEQ` (counting_spheres.hl:302). Filled via the transfer
identity `dot2 a' x = (b'/b) * dot2 a x` (a hyperplane point exists once
`a' ≠ 0`, which also forces `b > 0`; the `a' = 0` case collapses to `a = 0`). -/
theorem DOT_EQ_IMP_INEQ (a a' : ℂ) (b b' : ℝ)
    (hiff : ∀ x : ℂ, dot2 a x = b ↔ dot2 a' x = b') (hb : 0 ≤ b) (hb' : 0 < b') :
    ∀ x : ℂ, dot2 a x ≤ b ↔ dot2 a' x ≤ b' := by
  by_cases ha'0 : a' = 0
  · subst ha'0
    have ha0 : a = 0 := by
      by_contra hne
      have haa : 0 < dot2 a a := dot2_self_pos a hne
      have haa0 : dot2 a a ≠ 0 := ne_of_gt haa
      have hx0 : dot2 a ((b / dot2 a a) • a) = b := by
        rw [dot2_smul_right]; field_simp
      have h2 := (hiff _).mp hx0
      rw [dot2_smul_right (0:ℂ) a (b / dot2 a a)] at h2
      simp [dot2_expand] at h2
      linarith
    subst ha0
    intro x
    constructor <;> intro _ <;>
      simp only [dot2_expand, Complex.zero_re, Complex.zero_im, zero_mul, add_zero] <;>
      linarith
  · have haa'0 : dot2 a' a' ≠ 0 := ne_of_gt (dot2_self_pos a' ha'0)
    have hx₀a' : dot2 a' ((b' / dot2 a' a') • a') = b' := by
      rw [dot2_smul_right]; field_simp
    have hx₀a : dot2 a ((b' / dot2 a' a') • a') = b := (hiff _).mpr hx₀a'
    have hbpos : 0 < b := by
      rcases eq_or_lt_of_le hb with heq | hlt
      · exfalso
        have h1 : dot2 a 0 = 0 := by simp [dot2_expand]
        rw [heq] at h1
        have h2 := (hiff (0:ℂ)).mp h1
        simp [dot2_expand] at h2
        linarith
      · exact hlt
    have key : ∀ y : ℂ, dot2 a' y = (b' / b) * dot2 a y := by
      intro y
      have hLam : dot2 a (y + ((b - dot2 a y) / b) • ((b' / dot2 a' a') • a')) = b := by
        rw [dot2_add_right, dot2_smul_right, hx₀a,
          div_mul_cancel₀ (b - dot2 a y) (ne_of_gt hbpos)]
        ring
      have h2 := (hiff _).mp hLam
      rw [dot2_add_right, dot2_smul_right, hx₀a'] at h2
      field_simp at h2 ⊢
      linear_combination h2
    intro y
    have hy' : dot2 a' y * b = b' * dot2 a y := by
      rw [key y, mul_right_comm, div_mul_cancel₀ (b') (ne_of_gt hbpos)]
    constructor
    · intro h
      rw [key y]
      calc (b' / b) * dot2 a y ≤ (b' / b) * b :=
            mul_le_mul_of_nonneg_left h (div_nonneg hb'.le hbpos.le)
        _ = b' := div_mul_cancel₀ (b') (ne_of_gt hbpos)
    · intro h
      have h2 := mul_le_mul_of_nonneg_right h hbpos.le
      rw [hy'] at h2
      exact le_of_mul_le_mul_left h2 hb'


theorem affDimC_empty : affDimC (∅ : Set ℂ) = -1 :=
  if_pos rfl

theorem affDimC_singleton (x : ℂ) : affDimC {x} = 0 := by
  rw [affDimC, if_neg (by simp)]
  simp [vectorSpan_singleton]

theorem affDimC_mono {s t : Set ℂ} (hsub : s ⊆ t) (hs : s.Nonempty) :
    affDimC s ≤ affDimC t := by
  have hs' : s ≠ ∅ := nonempty_iff_ne_empty.1 hs
  have ht' : t ≠ ∅ := nonempty_iff_ne_empty.1 (hs.mono hsub)
  simp only [affDimC, if_neg hs', if_neg ht']
  exact Nat.cast_le.2 (Submodule.finrank_mono (vectorSpan_mono ℝ hsub))

/-- The linear functional `x ↦ dot2 a x`. -/
def dotRightC (a : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun x := dot2 a x
  map_add' x y := dot2_add_right a x y
  map_smul' r x := by
    show dot2 a (r • x) = (RingHom.id ℝ) r • dot2 a x
    rw [dot2_smul_right]
    simp



theorem dotRightC_apply (a x : ℂ) : dotRightC a x = dot2 a x := rfl

theorem dotRightC_surjective {a : ℂ} (ha : a ≠ 0) : Function.Surjective (dotRightC a) := by
  intro r
  refine ⟨(r / dot2 a a) • a, ?_⟩
  have hnz : dot2 a a ≠ 0 := ne_of_gt (dot2_self_pos a ha)
  rw [dotRightC_apply, dot2_smul_right, div_mul_eq_mul_div]
  field_simp

theorem affDimC_hyperplane {a : ℂ} (ha : a ≠ 0) (b : ℝ) :
    affDimC {x : ℂ | dot2 a x = b} = 1 := by
  set H := {x : ℂ | dot2 a x = b} with hH
  have hker : ∀ x : ℂ, x ∈ LinearMap.ker (dotRightC a) ↔ dot2 a x = 0 :=
    fun x => LinearMap.mem_ker
  have hsurj : Function.Surjective (dotRightC a) := dotRightC_surjective ha
  obtain ⟨p0, hp0'⟩ := hsurj b
  have hp0 : dot2 a p0 = b := hp0'
  have key : vectorSpan ℝ H = LinearMap.ker (dotRightC a) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro z ⟨p, hp, q, hq, rfl⟩
      simp only [hH, Set.mem_setOf_eq] at hp hq
      have hp' : dot2 a p = b := hp
      have hq' : dot2 a q = b := hq
      have hdiff : dot2 a (p - q) = dot2 a p - dot2 a q := dot2_sub_r a p q
      show dot2 a (p - q) = 0
      rw [hdiff, hp', hq', sub_self]
    · intro z hz
      have hzk : dotRightC a z = 0 := LinearMap.mem_ker.1 hz
      have hpmz : p0 - z ∈ H := by
        simp only [hH, Set.mem_setOf_eq]
        have hsplit : dot2 a (p0 - z) = dot2 a p0 - dot2 a z := dot2_sub_r a p0 z
        rw [hsplit, hp0, show dot2 a z = 0 from hzk, sub_zero]
      show z ∈ vectorSpan ℝ H
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨p0, by rw [hH]; exact hp0, p0 - z, hpmz,
        by rw [vsub_eq_sub, sub_sub_self]⟩)
  have h1 : Module.finrank ℝ (LinearMap.ker (dotRightC a)) = 1 := by
    have hnk := LinearMap.finrank_range_add_finrank_ker (dotRightC a)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at hnk
    have h2 : Module.finrank ℝ ℝ = 1 := by
      first
        | exact Module.finrank_self ℝ
        | exact finrank_self
        | norm_num
    rw [h2, Complex.finrank_real_complex] at hnk
    omega
  have hHne : H.Nonempty := ⟨p0, by rw [hH]; exact hp0⟩
  rw [affDimC, if_neg (nonempty_iff_ne_empty.1 hHne), key, h1]
  norm_num

/-- Full-dimensionality from `affineSpan = univ`. -/
theorem affDimC_eq_two_of_affineSpan_eq_univ {P : Set ℂ}
    (haff : (affineSpan ℝ P : Set ℂ) = univ) (hne : P ≠ ∅) : affDimC P = 2 := by
  rw [affDimC, if_neg hne]
  have haff' : (affineSpan ℝ P) = (⊤ : AffineSubspace ℝ ℂ) := by
    refine le_antisymm le_top ?_
    rw [AffineSubspace.le_def']
    intro x _
    show x ∈ (affineSpan ℝ P : Set ℂ)
    rw [haff]
    trivial
  have hvtop : vectorSpan ℝ P = ⊤ := by
    rw [← direction_affineSpan ℝ P, haff', AffineSubspace.direction_top]
  rw [hvtop, finrank_top, Complex.finrank_real_complex]
  norm_num

/-! ## AFF_DIM_EQ_AFFINE_HULL ℂ kit -/

/-- `HOL AFF_DIM_EQ_AFFINE_HULL` ℂ 版：等维数 + 含于仿射子空间 → 仿射包相等。 -/
theorem affineSpanC_eq_of_affDimC_eq {s H : Set ℂ} (hs : s.Nonempty) (hsub : s ⊆ H)
    (Hsp : AffineSubspace ℝ ℂ) (hH : (↑Hsp : Set ℂ) = H) (hdim : affDimC s = affDimC H) :
    (affineSpan ℝ s : Set ℂ) = H := by
  have hHne : (↑Hsp : Set ℂ).Nonempty := hs.mono (by rw [hH]; exact hsub)
  have hHne2 : H ≠ ∅ := by
    rw [← hH]
    exact Set.nonempty_iff_ne_empty.1 hHne
  have hKle : (affineSpan ℝ s) ≤ Hsp := affineSpan_le.2 (by rw [hH]; exact hsub)
  -- vectorSpan of the carrier equals the direction
  have hspan : (affineSpan ℝ (↑Hsp : Set ℂ)) = Hsp := by
    refine le_antisymm (affineSpan_le.2 Set.Subset.rfl) ?_
    rw [AffineSubspace.le_def']
    intro x hx
    exact subset_affineSpan ℝ _ hx
  have hvdir : vectorSpan ℝ (↑Hsp : Set ℂ) = Hsp.direction := by
    rw [← direction_affineSpan ℝ (↑Hsp : Set ℂ), hspan]
  have hfinZ : (Module.finrank ℝ ↥(affineSpan ℝ s).direction : ℤ)
      = (Module.finrank ℝ ↥Hsp.direction : ℤ) := by
    rw [direction_affineSpan ℝ s]
    have h1 : affDimC s = (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) := by
      rw [affDimC, if_neg (nonempty_iff_ne_empty.1 hs)]
    have h2 : affDimC H = (Module.finrank ℝ (vectorSpan ℝ H) : ℤ) := by
      rw [affDimC, if_neg hHne2]
    have h2' : affDimC H = (Module.finrank ℝ ↥Hsp.direction : ℤ) := by
      rw [h2, ← hvdir, hH]
    rw [← h1]
    calc affDimC s = affDimC H := hdim
      _ = (Module.finrank ℝ ↥Hsp.direction : ℤ) := h2'
  have hfin := Nat.cast_injective hfinZ
  have hdir : (affineSpan ℝ s).direction = Hsp.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (le_trans (AffineSubspace.direction_le hKle) (le_of_eq hvdir.symm)) hfin
  have hspanne : (affineSpan ℝ s : Set ℂ).Nonempty := ⟨_, subset_affineSpan ℝ s hs.some_mem⟩
  have hHcoe : ∀ x : ℂ, x ∈ (↑Hsp : Set ℂ) ↔ x ∈ H := fun x => by rw [hH]
  refine Set.ext fun x => ?_
  constructor
  · exact fun hx => (hHcoe x).1 (SetLike.mem_coe.2 (hKle hx))
  · intro hx
    obtain ⟨y, hy⟩ := hspanne
    have hxx : x = (x -ᵥ y) +ᵥ y := (vsub_vadd x y).symm
    have hvy : x -ᵥ y ∈ Hsp.direction :=
      AffineSubspace.vsub_mem_direction ((hHcoe x).2 hx) (SetLike.mem_coe.2 (hKle hy))
    have hmem : (x -ᵥ y) +ᵥ y ∈ (affineSpan ℝ s : Set ℂ) :=
      AffineSubspace.vadd_mem_of_mem_direction (by rw [hdir]; exact hvy) hy
    rwa [← hxx] at hmem


/-- The hyperplane `{x | dot2 a x = b}` as the carrier of an affine subspace. -/
theorem coe_dotHyperplaneC {a : ℂ} {b : ℝ} {p0 : ℂ} (hp0 : dot2 a p0 = b) :
    (↑(AffineSubspace.mk' p0 (LinearMap.ker (dotRightC a))) : Set ℂ)
      = {x : ℂ | dot2 a x = b} := by
  refine Set.ext fun x => ?_
  show (x -ᵥ p0) ∈ (LinearMap.ker (dotRightC a)) ↔ x ∈ {x : ℂ | dot2 a x = b}
  rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, dotRightC_apply, dotRightC_apply, hp0,
    sub_eq_zero]
  exact Iff.rfl

/-- HOL `CONTAINS_BALL_AFFINE_HULL` (Packing3) ℂ 版：含开球 → 仿射包为全空间. -/
theorem CONTAINS_BALL_AFFINE_HULL_C {s : Set ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball x r ⊆ s) : (affineSpan ℝ s : Set ℂ) = univ := by
  have h1 : affineSpan ℝ (Metric.ball x r) = ⊤ :=
    Metric.isOpen_ball.affineSpan_eq_top ⟨x, Metric.mem_ball_self hr⟩
  have h2 : (affineSpan ℝ s) = (⊤ : AffineSubspace ℝ ℂ) := by
    rw [eq_top_iff, ← h1]
    exact affineSpan_mono ℝ hsub
  rw [h2]
  rfl

/-- HOL `affine_facet_hyper` (counting_spheres.hl:320). Filled (kit wave): the
facet equals `P ∩ H` for the hyperplane `H`, hence `affDimC c = affDimC P - 1`
with `affDimC P = 2` (full-dim) and `affDimC H = 1` (`affDimC_hyperplane`), so
`affineSpanC_eq_of_affDimC_eq` identifies the affine span with `H`. -/
theorem affine_facet_hyper (P c : Set ℂ) (a : ℂ) (b : ℝ)
    (hc : facetOfC c P) (hP : polyhedronC P) (haff : (affineSpan ℝ P : Set ℂ) = univ)
    (ha : a ≠ 0) (h : P ∩ {x : ℂ | dot2 a x = b} = c) :
    (affineSpan ℝ c : Set ℂ) = {x : ℂ | dot2 a x = b} := by
  have hcsubP : c ⊆ P := by rw [← h]; exact Set.inter_subset_left
  have hcsub : c ⊆ {x : ℂ | dot2 a x = b} := by rw [← h]; exact Set.inter_subset_right
  have hcne : c.Nonempty := nonempty_iff_ne_empty.2 hc.2.1
  have hPne : P ≠ ∅ := by
    obtain ⟨xc, hxc⟩ := hcne
    intro hcc
    rw [hcc] at hcsubP
    exact hcsubP hxc
  have hPdim : affDimC P = 2 := affDimC_eq_two_of_affineSpan_eq_univ haff hPne
  have hcdim : affDimC c = affDimC {x : ℂ | dot2 a x = b} := by
    rw [hc.2.2, hPdim, affDimC_hyperplane ha b]
    norm_num
  obtain ⟨p0, hp0⟩ : ∃ p0 : ℂ, dot2 a p0 = b := ⟨(b / dot2 a a) • a, by
    have hdd : dot2 a a ≠ 0 := ne_of_gt (dot2_self_pos a ha)
    rw [dot2_smul_right]
    field_simp⟩
  exact affineSpanC_eq_of_affDimC_eq hcne hcsub _
    (coe_dotHyperplaneC hp0) hcdim

/-! ## FACET_OF_POLYHEDRONC_EXPLICIT kit — ℂ port of the Polytope.lean
minrep/slice mechanism (template :252-1790; planar-encoding-fix.md §2.3).
The V3 dot `⬝ᵥ` becomes `dot2`, `dotRight` becomes `dotRightC`; the minrep
statement keeps the `affineSpan` conjunct of the V3 template verbatim. -/

/-- ℂ twin of Polytope.`mem_rint_iff` (:252). -/
private theorem p22_mem_rint_iffC {s : Set ℂ} {x : ℂ} :
    x ∈ intrinsicInterior ℝ s ↔
      x ∈ s ∧ ∃ ε > 0, (Metric.ball x ε ∩ (affineSpan ℝ s : Set ℂ)) ⊆ s := by
  constructor
  · intro hmem
    rw [mem_intrinsicInterior] at hmem
    obtain ⟨y, hy, rfl⟩ := hmem
    have hxmem : ↑y ∈ s := Set.mem_preimage.1 (interior_subset hy)
    refine ⟨hxmem, ?_⟩
    obtain ⟨t, htsub, htopen, hyt⟩ := mem_interior.1 hy
    have hopen := Metric.isOpen_iff.1 htopen
    obtain ⟨ε, hε, hball⟩ := hopen y hyt
    refine ⟨ε, hε, fun w hw => ?_⟩
    have hwball : (⟨w, hw.2⟩ : ↥(affineSpan ℝ s)) ∈ Metric.ball y ε :=
      Metric.mem_ball.2 (show dist (w : ℂ) (y : ℂ) < ε from hw.1)
    exact Set.mem_preimage.1 (htsub (hball hwball))
  · rintro ⟨hxmem, ε, hε, hsub⟩
    have hxaff : x ∈ (affineSpan ℝ s : Set ℂ) := subset_affineSpan ℝ s hxmem
    have hsub' : Metric.ball (⟨x, hxaff⟩ : ↥(affineSpan ℝ s)) ε ⊆
        (Subtype.val ⁻¹' s) := by
      intro w hw
      have hwball : w.1 ∈ Metric.ball x ε := hw
      exact Set.mem_preimage.2 (hsub (Set.mem_inter hwball w.2))
    rw [mem_intrinsicInterior]
    exact ⟨⟨x, hxaff⟩, mem_interior.2 ⟨Metric.ball (⟨x, hxaff⟩ : ↥(affineSpan ℝ s)) ε,
      hsub', Metric.isOpen_ball, Metric.mem_ball_self hε⟩, rfl⟩

/-- ℂ twin of Polytope.`affineSpan_lineq` (:280). -/
private theorem p22_affineSpan_lineqC {s : Set ℂ} {p p' q : ℂ}
    (hp : p ∈ (affineSpan ℝ s : Set ℂ)) (hp' : p' ∈ (affineSpan ℝ s : Set ℂ))
    (hq : q ∈ (affineSpan ℝ s : Set ℂ)) (t : ℝ) :
    p' + t • (q - p) ∈ (affineSpan ℝ s : Set ℂ) := by
  have hdir : t • (q -ᵥ p) ∈ (affineSpan ℝ s).direction :=
    Submodule.smul_mem _ t (AffineSubspace.vsub_mem_direction hq hp)
  have hvadd : (t • (q -ᵥ p)) +ᵥ p' = p' + t • (q - p) := by
    rw [vadd_eq_add, vsub_eq_sub]
    module
  rw [← hvadd]
  exact AffineSubspace.vadd_mem_of_mem_direction hdir hp'

/-- ℂ twin of Polytope.`subset_of_faceOf` (:369). -/
private theorem p22_subset_of_faceOfC {t s u : Set ℂ} (hface : faceOfC t s) (husub : u ⊆ s)
    (hdisj : ¬Disjoint t (intrinsicInterior ℝ u)) : u ⊆ t := by
  obtain ⟨b, hb⟩ := Set.not_disjoint_iff.1 hdisj
  obtain ⟨hbu, ε, hε0, hball⟩ := p22_mem_rint_iffC.1 hb.2
  have hbt : b ∈ t := hb.1
  have hbu_aff : b ∈ (affineSpan ℝ u : Set ℂ) := subset_affineSpan ℝ u hbu
  intro c hc
  by_cases hcb : c = b
  · rw [hcb]
    exact hbt
  · have hnb : ‖b - c‖ ≠ 0 := by
      intro h
      exact hcb (sub_eq_zero.1 (norm_eq_zero.mp h)).symm
    set lam := ε / (2 * ‖b - c‖) with hlam
    have hlam0 : 0 < lam := by
      rw [hlam]
      exact div_pos hε0 (by positivity)
    have hdm : b + lam • (b - c) ∈ u := by
      refine hball (Set.mem_inter ?_ ?_)
      · refine Metric.mem_ball.2 ?_
        have hdd : dist (b + lam • (b - c)) b = lam * ‖b - c‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hlam0]
        rw [hdd, hlam]
        have h2 : (ε / (2 * ‖b - c‖)) * ‖b - c‖ = ε / 2 := by field_simp
        rw [h2]
        linarith
      · exact p22_affineSpan_lineqC (subset_affineSpan ℝ u hc) hbu_aff hbu_aff lam
    have hd : b + lam • (b - c) ∈ s := husub hdm
    have hbseg : b ∈ openSegment ℝ c (b + lam • (b - c)) := by
      have hpos : 0 < 1 + lam := by linarith
      have hnn : (1 + lam : ℝ) ≠ 0 := by linarith
      have hkey : (1 + lam) • b = lam • c + (b + lam • (b - c)) := by module
      have hkey2 : b + lam • (b - c) = (1 + lam) • b - lam • c := by
        rw [hkey]
        module
      refine ⟨lam / (1 + lam), 1 / (1 + lam), div_pos hlam0 hpos,
        div_pos zero_lt_one hpos, by field_simp; ring, ?_⟩
      rw [hkey2, smul_sub, one_div, div_eq_inv_mul, smul_smul, smul_smul,
        mul_comm (1 + lam)⁻¹ lam, inv_mul_cancel₀ hnn, one_smul, add_sub_cancel]
    exact (hface.2.2 c _ b (husub hc) hd hbt hbseg).1

/-- ℂ twin of Polytope.`faceOf_eq` (:416). -/
private theorem p22_faceOfC_eq {s t u : Set ℂ} (ht : faceOfC t s) (hu : faceOfC u s)
    (h : ¬Disjoint (intrinsicInterior ℝ t) (intrinsicInterior ℝ u)) : t = u := by
  refine subset_antisymm ?_ ?_
  · refine p22_subset_of_faceOfC hu ht.1 fun hd => h ?_
    exact (Disjoint.mono_left intrinsicInterior_subset hd).symm
  · refine p22_subset_of_faceOfC ht hu.1 fun hd => h ?_
    exact Disjoint.mono_left intrinsicInterior_subset hd

/-- ℂ twin of Polytope.`faceOf_disjoint_rinterior` (:427). -/
private theorem p22_faceOfC_disjoint_rinterior {f s : Set ℂ} (hf : faceOfC f s)
    (hne : f ≠ s) : Disjoint f (intrinsicInterior ℝ s) := by
  by_contra h
  exact hne (subset_antisymm hf.1 (p22_subset_of_faceOfC hf (subset_refl s) h))

/-- ℂ twin of Polytope.`faceOf_eq_affineInter` (:461). -/
private theorem p22_faceOfC_eq_affineInter {t s : Set ℂ} (_hs : Convex ℝ s)
    (hface : faceOfC t s) : (affineSpan ℝ t : Set ℂ) ∩ s ⊆ t := by
  by_cases hte : t = ∅
  · rintro (y ⟨hyaff, -⟩)
    rw [hte, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hyaff
    exact absurd hyaff (by simp)
  · obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.2 hte
    obtain ⟨x0i, hx0i⟩ := Set.Nonempty.intrinsicInterior hface.2.1 ⟨x0, hx0⟩
    obtain ⟨hx0mem, ε, hε0, hball⟩ := p22_mem_rint_iffC.1 hx0i
    have hx0aff : x0i ∈ (affineSpan ℝ t : Set ℂ) := subset_affineSpan ℝ t hx0mem
    rintro y ⟨hyaff, hys⟩
    by_cases hey : y = x0i
    · rw [hey]
      exact hx0mem
    ·
      have hnpos : 0 < ‖y - x0i‖ := norm_pos_iff.2 (sub_ne_zero.2 hey)
      have h3p : 0 < 3 * ‖y - x0i‖ := by linarith
      set α := min (ε / (3 * ‖y - x0i‖)) (1 / 2) with hαdef
      have hα0 : 0 < α := lt_min (div_pos hε0 h3p) one_half_pos
      have hαhalf : α ≤ 1 / 2 := min_le_right _ _
      have hαe : α * ‖y - x0i‖ ≤ ε / 3 := by
        rw [le_div_iff₀ (by linarith : (0:ℝ) < 3)]
        have h1 : α ≤ ε / (3 * ‖y - x0i‖) := min_le_left _ _
        rw [le_div_iff₀ h3p] at h1
        nlinarith
      have hx0' : x0i + α • (y - x0i) ∈ t := by
        refine hball (Set.mem_inter ?_ (p22_affineSpan_lineqC hx0aff hx0aff hyaff α))
        refine Metric.mem_ball.2 ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hα0]
        calc α * ‖y - x0i‖ ≤ ε / 3 := hαe
          _ < ε := by linarith
      have hx0's : x0i + α • (y - x0i) ∈ s := hface.1 hx0'
      have hx0'a : x0i + α • (y - x0i) ∈ (affineSpan ℝ t : Set ℂ) :=
        p22_affineSpan_lineqC hx0aff hx0aff hyaff α
      have hdmid : x0i + α • (y - x0i) + α • (y - (x0i + α • (y - x0i))) ∈ t := by
        refine hball (Set.mem_inter ?_ (p22_affineSpan_lineqC hx0'a hx0'a hyaff α))
        refine Metric.mem_ball.2 ?_
        have hdd : (x0i + α • (y - x0i) + α • (y - (x0i + α • (y - x0i)))) - x0i
            = ((2 - α) * α) • (y - x0i) := by
          have h1 : (x0i + α • (y - x0i) + α • (y - (x0i + α • (y - x0i)))) - x0i
              = α • (y - x0i) + α • ((y - x0i) - α • (y - x0i)) := by
            module
          rw [h1, smul_sub, ← smul_smul]
          module
        rw [dist_eq_norm, hdd, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 - α),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ α)]
        have hnn : (0:ℝ) ≤ 2 - α := by linarith
        have h5 : (2 - α) * (α * ‖y - x0i‖) ≤ (2 - α) * (ε / 3) :=
          mul_le_mul_of_nonneg_left hαe hnn
        have h6 : (2 - α) * (ε / 3) ≤ 2 * (ε / 3) :=
          mul_le_mul_of_nonneg_right (show (2:ℝ) - α ≤ 2 by linarith)
            (by linarith)
        linarith
      have hdmidseg : x0i + α • (y - x0i) + α • (y - (x0i + α • (y - x0i)))
          ∈ openSegment ℝ (x0i + α • (y - x0i)) y := by
        refine ⟨1 - α, α, by linarith, by linarith, by ring, ?_⟩
        module
      exact (hface.2.2 _ _ _ hx0's hys hdmid hdmidseg).2

/-- A planar halfspace is convex. -/
private theorem p22_convex_halfspaceC (a : ℂ) (b : ℝ) :
    Convex ℝ {x : ℂ | dot2 a x ≤ b} := by
  intro u hu v hv c d hc hd hcd
  simp only [Set.mem_setOf_eq] at hu hv ⊢
  rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
  have h1 : c * dot2 a u ≤ c * b := mul_le_mul_of_nonneg_left hu hc
  have h2 : d * dot2 a v ≤ d * b := mul_le_mul_of_nonneg_left hv hd
  have h3 : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
  linarith

/-- A planar polyhedron is convex (doc §2.2 scratch twin). -/
private theorem p22_polyhedronC_convex {P : Set ℂ} (hP : polyhedronC P) : Convex ℝ P := by
  obtain ⟨F, hFfin, hs, hFprop⟩ := hP
  refine hs ▸ convex_sInter ?_
  intro G hG
  obtain ⟨a, b, -, hGeq⟩ := hFprop G hG
  rw [hGeq]
  exact p22_convex_halfspaceC a b

/-- HOL `POLYHEDRON_INTER_AFFINE_MINIMAL` ℂ 版 (Polytope:831)：polyhedronC 容许
*冗余无关*的有限半空间表示（真子族必严格放大 `affineSpan ∩ ⋂₀`）。 -/
private theorem p22_polyhedronC_minrep {P : Set ℂ} (hP : polyhedronC P) :
    ∃ F : Set (Set ℂ), F.Finite ∧
      P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F ∧
      (∀ h ∈ F, ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b}) ∧
      ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F' := by
  classical
  obtain ⟨F0, hF0, hs0, hF0prop⟩ := hP
  have hs0' : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F0 := by
    refine Set.ext fun x => ?_
    constructor
    · intro hx
      exact ⟨subset_affineSpan ℝ P hx, hs0 ▸ hx⟩
    · rintro ⟨-, hx⟩
      exact hs0 ▸ hx
  set Swit : Set (Set (Set ℂ)) := {G : Set (Set ℂ) | G.Finite ∧
    P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ G ∧
    (∀ h ∈ G, ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b})} with hSwit
  have hWne : Swit.Nonempty := ⟨F0, by
    rw [hSwit, Set.mem_setOf_eq]
    exact ⟨hF0, hs0', hF0prop⟩⟩
  set F := Function.argminOn (f := Set.ncard) Swit hWne with hFdef
  have hFmem : F ∈ Swit := Function.argminOn_mem (f := Set.ncard) Swit hWne
  obtain ⟨hF, hs, hFprop⟩ : (F.Finite ∧ P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F ∧
      ∀ h ∈ F, ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b}) := hFmem
  refine ⟨F, hF, hs, hFprop, ?_⟩
  intro F' hsub
  have hsubFF : F' ⊆ F := hsub.1
  have hF'fin : F'.Finite := hF.subset hsubFF
  have hF'prop : ∀ h ∈ F', ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b} :=
    fun h hk => hFprop h (hsubFF hk)
  have hssub : P ⊆ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F' := by
    refine Set.subset_inter (subset_affineSpan ℝ P) ?_
    calc P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F := hs
      _ ⊆ ⋂₀ F := Set.inter_subset_right
      _ ⊆ ⋂₀ F' := Set.sInter_subset_sInter hsubFF
  refine Set.ssubset_iff_subset_ne.2 ⟨hssub, fun heq => ?_⟩
  have hF'mem : F' ∈ Swit := by
    rw [hSwit, Set.mem_setOf_eq]
    exact ⟨hF'fin, heq, hF'prop⟩
  have hlt : F'.ncard < F.ncard := Set.ncard_lt_ncard hsub hF
  exact Function.not_lt_argminOn (f := Set.ncard) Swit hF'mem hlt

/-- ℂ twin of Polytope.`convex_of_minrep` (:1105). -/
private theorem p22_convex_of_minrep {P : Set ℂ} {F : Set (Set ℂ)}
    (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b}) :
    Convex ℝ P := by
  have haff : Convex ℝ (affineSpan ℝ P : Set ℂ) := (affineSpan ℝ P).convex
  have hinter : Convex ℝ (⋂₀ F) := convex_sInter (fun G hG => by
    obtain ⟨a, b, -, hGeq⟩ := hFprop G hG
    rw [hGeq]
    exact p22_convex_halfspaceC a b)
  refine hs ▸ Convex.inter haff hinter

/-- Continuity of the planar linear functional `x ↦ dot2 a x`. -/
private theorem p22_continuous_dot2C (a : ℂ) : Continuous (dot2 a) := by
  have h : dot2 a = fun x => a.re * x.re + a.im * x.im := by
    funext x
    exact dot2_expand a x
  rw [h]
  refine Continuous.add ?_ ?_
  · exact Continuous.mul continuous_const Complex.continuous_re
  · exact Continuous.mul continuous_const Complex.continuous_im

/-- HOL `RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT` ℂ 版 (Polytope:874)。 -/
private theorem p22_rint_minrepC {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ)
    (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F') :
    intrinsicInterior ℝ P = {x : ℂ | x ∈ P ∧ ∀ h ∈ F, dot2 (a h) x < b h} := by
  classical
  haveI : Finite F := hF
  ext x
  constructor
  · intro hx
    obtain ⟨hxmem, ε, hε0, hball⟩ := p22_mem_rint_iffC.1 hx
    refine ⟨hxmem, fun h hk => ?_⟩
    obtain ⟨haH, hh⟩ := hFprop h hk
    have hxInter : x ∈ ⋂₀ F := by rw [hs] at hxmem; exact hxmem.2
    have hxh : x ∈ h := Set.mem_sInter.1 hxInter h hk
    rw [hh, Set.mem_setOf_eq] at hxh
    have hxA : dot2 (a h) x ≤ b h := hxh
    by_contra hcon
    push_neg at hcon
    have heq : dot2 (a h) x = b h := le_antisymm hxA hcon
    have hsdiff : F \ {h} ⊂ F := by
      refine Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset, fun hEq => ?_⟩
      have hmem' : h ∈ F \ {h} := by rw [hEq]; exact hk
      exact absurd hmem'.2 (by simp)
    obtain ⟨-, z, hzT, hzs⟩ := Set.ssubset_iff_exists.1 (hmin _ hsdiff)
    have hzaff : z ∈ (affineSpan ℝ P : Set ℂ) := hzT.1
    have hall : ∀ i ∈ F \ {h}, z ∈ i := fun i hi =>
      Set.mem_sInter.1 hzT.2 i hi
    have hzF : z ∉ ⋂₀ F := by
      rw [hs] at hzs
      exact fun hz' => hzs ⟨hzaff, hz'⟩
    obtain ⟨i, hiF, hzi⟩ : ∃ i ∈ F, z ∉ i := by
      by_contra hcon'
      push_neg at hcon'
      exact hzF (Set.mem_sInter.2 hcon')
    have hih : i = h := by
      by_contra hne
      exact hzi (hall i ⟨hiF, by simp [hne]⟩)
    have hAz : b h < dot2 (a h) z := by
      have hkz : z ∉ h := by rw [← hih]; exact hzi
      rw [hh] at hkz
      simpa only [Set.mem_setOf_eq, not_le] using hkz
    set t : ℝ := min (1 / 2) (ε / (2 * (‖z - x‖ + 1))) with htdef
    have ht0 : 0 < t := lt_min (by norm_num : (0:ℝ) < 1 / 2)
      (div_pos hε0 (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num : (1 / 2 : ℝ) < 1)
    have hwball : ‖x + t • (z - x) - x‖ < ε := by
      have hstep : x + t • (z - x) - x = t • (z - x) := by rw [smul_sub]; module
      rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
      have h1 : t ≤ ε / (2 * (‖z - x‖ + 1)) := min_le_right _ _
      have hK0 : 0 ≤ ε / (2 * (‖z - x‖ + 1)) := div_nonneg hε0.le (by positivity)
      have h2 : ‖z - x‖ ≤ ‖z - x‖ + 1 := by linarith [norm_nonneg (z - x)]
      calc t * ‖z - x‖ ≤ (ε / (2 * (‖z - x‖ + 1))) * ‖z - x‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg (z - x))
        _ ≤ (ε / (2 * (‖z - x‖ + 1))) * (‖z - x‖ + 1) :=
          mul_le_mul_of_nonneg_left h2 hK0
        _ = ε / 2 := by field_simp
      linarith
    have hxaff : x ∈ (affineSpan ℝ P : Set ℂ) := subset_affineSpan ℝ P hxmem
    have hwdist : dist (x + t • (z - x)) x < ε := by
      rw [dist_eq_norm]
      exact hwball
    have hw : x + t • (z - x) ∈ P :=
      hball ⟨Metric.mem_ball.2 hwdist, p22_affineSpan_lineqC hxaff hxaff hzaff t⟩
    have hws : x + t • (z - x) ∈ ⋂₀ F := by rw [hs] at hw; exact hw.2
    have hwh : x + t • (z - x) ∈ h := Set.mem_sInter.1 hws h hk
    rw [hh, Set.mem_setOf_eq] at hwh
    have hwA : dot2 (a h) (x + t • (z - x)) ≤ b h := hwh
    have hAw : dot2 (a h) (x + t • (z - x))
        = dot2 (a h) x + t * (dot2 (a h) z - dot2 (a h) x) := by
      have e1 : dot2 (a h) (x + t • (z - x))
          = dot2 (a h) x + dot2 (a h) (t • (z - x)) := dot2_add_right _ _ _
      have e2 : dot2 (a h) (t • (z - x)) = t * (dot2 (a h) (z - x)) :=
        dot2_smul_right _ _ _
      have e3 : dot2 (a h) (z - x) = dot2 (a h) z - dot2 (a h) x := dot2_sub_r _ _ _
      rw [e1, e2, e3]
    rw [heq] at hAw
    rw [hAw] at hwA
    have hpos' : 0 < t * (dot2 (a h) z - b h) := mul_pos ht0 (by linarith)
    linarith
  · rintro ⟨hxmem, hstrict⟩
    set O : Set ℂ := ⋂ h : {y // y ∈ F}, {y : ℂ | dot2 (a h) y < b h} with hO
    have hOopen : IsOpen O := by
      rw [hO]
      exact isOpen_iInter_of_finite fun h => isOpen_lt
        (p22_continuous_dot2C (a h.1)) continuous_const
    have hxO : x ∈ O := by
      rw [hO, Set.mem_iInter]
      exact fun h => hstrict h.1 h.2
    obtain ⟨δ, hδ0, hballδ⟩ := Metric.isOpen_iff.1 hOopen x hxO
    refine p22_mem_rint_iffC.2 ⟨hxmem, δ, hδ0, fun y hy => ?_⟩
    rw [hs]
    refine ⟨hy.2, fun i hi => ?_⟩
    obtain ⟨-, hhi⟩ := hFprop i hi
    have hyO : y ∈ O := hballδ (Metric.mem_ball.2 hy.1)
    rw [hO] at hyO
    have hyi : dot2 (a i) y < b i := Set.mem_iInter.1 hyO ⟨i, hi⟩
    rw [hhi]
    exact Set.mem_setOf.2 (le_of_lt hyi)

/-- ℂ twin of Polytope.`faceOf_supporting_eq` (:983): a supporting hyperplane
cuts a face. -/
private theorem p22_faceOfC_supporting_eq {s : Set ℂ} (hs : Convex ℝ s) (a : ℂ) (c : ℝ)
    (hsub : ∀ x ∈ s, dot2 a x ≤ c) :
    faceOfC (s ∩ {x : ℂ | dot2 a x = c}) s := by
  refine ⟨Set.inter_subset_left, ?_, ?_⟩
  · intro p hp q hq u v hu1 hv1 hab
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hp hq ⊢
    obtain ⟨hps, hpP⟩ := hp
    obtain ⟨hqs, hqP⟩ := hq
    refine ⟨hs hps hqs hu1 hv1 hab, ?_⟩
    have e1 : dot2 a (u • p + v • q) = u * (dot2 a p) + v * (dot2 a q) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
    rw [e1, hpP, hqP]
    have hcc : (u + v) * c = c := by rw [hab, one_mul]
    linarith [mul_add u v c, mul_comm v c, hcc]
  · rintro p q x hps hqs hx hseg
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hx ⊢
    obtain ⟨hxs, hxe⟩ := hx
    obtain ⟨u, v, hu0, hv0, huv, hxuv⟩ := hseg
    have e1 : dot2 a (u • p + v • q) = u * (dot2 a p) + v * (dot2 a q) := by
      rw [dot2_add_right, dot2_smul_right, dot2_smul_right]
    have hpx : dot2 a x = u * (dot2 a p) + v * (dot2 a q) := by
      rw [← hxuv, e1]
    rw [hxe] at hpx
    have key : u * (c - dot2 a p) + v * (c - dot2 a q) = 0 := by
      have h2 : u * (c - dot2 a p) + v * (c - dot2 a q)
          = (u + v) * c - (u * (dot2 a p) + v * (dot2 a q)) := by ring
      rw [h2, huv, one_mul, ← hpx]
      ring
    have hpp : dot2 a p = c := by
      by_contra hne
      have hgt : dot2 a p < c := lt_of_le_of_ne (hsub p hps) hne
      have hppos : 0 < u * (c - dot2 a p) := mul_pos hu0 (sub_pos.2 hgt)
      have hqpos : 0 ≤ v * (c - dot2 a q) :=
        mul_nonneg hv0.le (sub_nonneg.2 (hsub q hqs))
      linarith
    have hqq : dot2 a q = c := by
      by_contra hne
      have hgt : dot2 a q < c := lt_of_le_of_ne (hsub q hqs) hne
      have hppos : 0 < v * (c - dot2 a q) := mul_pos hv0 (sub_pos.2 hgt)
      have hqpos : 0 ≤ u * (c - dot2 a p) :=
        mul_nonneg hu0.le (sub_nonneg.2 (hsub p hps))
      linarith
    exact ⟨⟨hps, hpp⟩, ⟨hqs, hqq⟩⟩

/-- ℂ twin of Polytope.`FACE_OF_POLYHEDRON_SLICE` (:1030). -/
private theorem p22_faceOfC_slice {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ) (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F')
    (h : Set ℂ) (hk : h ∈ F) :
    faceOfC (P ∩ {x : ℂ | dot2 (a h) x = b h}) P := by
  obtain ⟨-, hh⟩ := hFprop h hk
  have hsup : ∀ x ∈ P, dot2 (a h) x ≤ b h := by
    intro x hx
    have hxInter : x ∈ ⋂₀ F := by rw [hs] at hx; exact hx.2
    have hxh : x ∈ h := Set.mem_sInter.1 hxInter h hk
    rw [hh, Set.mem_setOf_eq] at hxh
    exact hxh
  exact p22_faceOfC_supporting_eq
    (p22_convex_of_minrep hF hs (fun k hk => ⟨a k, b k, (hFprop k hk).1, (hFprop k hk).2⟩))
    (a h) (b h) hsup

/-- ℂ twin of Polytope.`slice_sides` (:1115). -/
private theorem p22_slice_sides {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ) (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F')
    (hsne : P ≠ ∅) (h : Set ℂ) (hh : h ∈ F) :
    ∃ x z : ℂ, x ∈ P ∧ (∀ i ∈ F, dot2 (a i) x < b i) ∧
      z ∈ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ (F \ {h}) ∧
      dot2 (a h) x < b h ∧ b h < dot2 (a h) z := by
  have hconv := p22_convex_of_minrep hF hs
    (fun k hk => ⟨a k, b k, (hFprop k hk).1, (hFprop k hk).2⟩)
  have hrie : intrinsicInterior ℝ P = {x : ℂ | x ∈ P ∧ ∀ i ∈ F, dot2 (a i) x < b i} :=
    p22_rint_minrepC a b hF hs hFprop hmin
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hconv (nonempty_iff_ne_empty.2 hsne)
  have hx' : x ∈ P ∧ ∀ i ∈ F, dot2 (a i) x < b i := by rw [hrie] at hx; exact hx
  have hsdiff : F \ {h} ⊂ F := by
    refine Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset, fun hEq => ?_⟩
    have hmem' : h ∈ F \ {h} := by rw [hEq]; exact hh
    exact absurd hmem'.2 (by simp)
  obtain ⟨-, z, hzT, hzs⟩ := Set.ssubset_iff_exists.1 (hmin _ hsdiff)
  have hzaff : z ∈ (affineSpan ℝ P : Set ℂ) := hzT.1
  have hzF : z ∉ ⋂₀ F := by
    rw [hs] at hzs
    exact fun hz' => hzs ⟨hzaff, hz'⟩
  obtain ⟨i, hiF, hzi⟩ : ∃ i ∈ F, z ∉ i := by
    by_contra hcon'
    push_neg at hcon'
    exact hzF (Set.mem_sInter.2 hcon')
  have hih : i = h := by
    by_contra hne
    exact hzi (Set.mem_sInter.1 hzT.2 i ⟨hiF, by simp [hne]⟩)
  have hzA : b h < dot2 (a h) z := by
    have hkz : z ∉ h := by rw [← hih]; exact hzi
    rw [(hFprop h hh).2] at hkz
    simpa only [Set.mem_setOf_eq, not_le] using hkz
  exact ⟨x, z, hx'.1, hx'.2, ⟨hzaff, hzT.2⟩, hx'.2 h hh, hzA⟩

/-- ℂ twin of Polytope.`slice_cross` (:1152). -/
private theorem p22_slice_cross {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ) (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F')
    (hsne : P ≠ ∅) (h : Set ℂ) (hh : h ∈ F) :
    ∃ x : ℂ, x ∈ P ∧ dot2 (a h) x = b h ∧
      (∀ i ∈ F, i ≠ h → dot2 (a i) x < b i) ∧ x ∈ (affineSpan ℝ P : Set ℂ) := by
  obtain ⟨p, z, hps, hpstrict, hzs, hpl, hzg⟩ :=
    p22_slice_sides a b hF hs hFprop hmin hsne h hh
  have hpaff : p ∈ (affineSpan ℝ P : Set ℂ) := subset_affineSpan ℝ P hps
  have hzaff : z ∈ (affineSpan ℝ P : Set ℂ) := hzs.1
  obtain ⟨t, htp, ht1, htden⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      t * (dot2 (a h) z - dot2 (a h) p) = b h - dot2 (a h) p :=
    ⟨(b h - dot2 (a h) p) / (dot2 (a h) z - dot2 (a h) p),
      div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith), div_mul_cancel₀ _ (by linarith)⟩
  have hqdot : ∀ w : ℂ, dot2 w (p + t • (z - p)) = dot2 w p + t * (dot2 w z - dot2 w p) := by
    intro w
    have e1 : dot2 w (p + t • (z - p)) = dot2 w p + dot2 w (t • (z - p)) :=
      dot2_add_right _ _ _
    have e2 : dot2 w (t • (z - p)) = t * (dot2 w (z - p)) := dot2_smul_right _ _ _
    have e3 : dot2 w (z - p) = dot2 w z - dot2 w p := dot2_sub_r _ _ _
    rw [e1, e2, e3]
  refine ⟨p + t • (z - p), ?_, ?_, ?_, ?_⟩
  · rw [hs]
    refine ⟨p22_affineSpan_lineqC hpaff hpaff hzaff t, fun i hi => ?_⟩
    rw [(hFprop i hi).2, Set.mem_setOf_eq, hqdot (a i)]
    by_cases hih : i = h
    · rw [← hih] at htden
      linarith
    · have hiz : dot2 (a i) z ≤ b i := by
        have hzi : z ∈ i :=
          Set.mem_sInter.1 hzs.2 i ((Set.mem_sdiff i).2 ⟨hi, hih⟩)
        rw [(hFprop i hi).2] at hzi
        exact hzi
      have hstep : t * (dot2 (a i) z - dot2 (a i) p) ≤ t * (b i - dot2 (a i) p) :=
        mul_le_mul_of_nonneg_left (by linarith) htp.le
      have hkey : t * (b i - dot2 (a i) p) < b i - dot2 (a i) p := by
        refine lt_of_lt_of_le
          (mul_lt_mul_of_pos_right ht1 (by linarith [hpstrict i hi])) ?_
        rw [one_mul]
      linarith
  · rw [hqdot (a h)]
    linarith
  · intro i hi hih
    rw [hqdot (a i)]
    have hiz : dot2 (a i) z ≤ b i := by
      have hzi : z ∈ i := Set.mem_sInter.1 hzs.2 i ((Set.mem_sdiff i).2 ⟨hi, hih⟩)
      rw [(hFprop i hi).2] at hzi
      exact hzi
    have hstep : t * (dot2 (a i) z - dot2 (a i) p) ≤ t * (b i - dot2 (a i) p) :=
      mul_le_mul_of_nonneg_left (by linarith) htp.le
    have hkey : t * (b i - dot2 (a i) p) < b i - dot2 (a i) p := by
      refine lt_of_lt_of_le
        (mul_lt_mul_of_pos_right ht1 (by linarith [hpstrict i hi])) ?_
      rw [one_mul]
    linarith
  · exact p22_affineSpan_lineqC hpaff hpaff hzaff t

/-- ℂ twin of Polytope.`vectorSpan_slice` (:1212): the span of a nonempty
hyperplane slice of `P` is the direction of `P` killed by the slice normal. -/
private theorem p22_vectorSpan_slice {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ) (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F')
    (hsne : P ≠ ∅) (h : Set ℂ) (hh : h ∈ F) :
    vectorSpan ℝ (P ∩ {x : ℂ | dot2 (a h) x = b h})
      = vectorSpan ℝ P ⊓ LinearMap.ker (dotRightC (a h)) := by
  classical
  obtain ⟨x0, hx0s, hx0eq, hx0st, hx0aff⟩ := p22_slice_cross a b hF hs hFprop hmin hsne h hh
  haveI : Finite F := hF
  have hlin : ∀ u x y : ℂ, ∀ r : ℝ, dot2 u (x + r • y) = dot2 u x + r * (dot2 u y) := by
    intro u x y r
    have e1 : dot2 u (x + r • y) = dot2 u x + dot2 u (r • y) := dot2_add_right _ _ _
    have e2 : dot2 u (r • y) = r * dot2 u y := dot2_smul_right _ _ _
    rw [e1, e2]
  refine le_antisymm (le_inf (vectorSpan_mono ℝ Set.inter_subset_left) ?_) ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hp hq
    change (p -ᵥ q) ∈ ((LinearMap.ker (dotRightC (a h)) : Submodule ℝ ℂ) : Set ℂ)
    rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_sub,
      dotRightC_apply, dotRightC_apply]
    have hp' : dot2 (a h) p = b h := hp.2
    have hq' : dot2 (a h) q = b h := hq.2
    rw [hp', hq', sub_self]
  · intro w hw
    obtain ⟨hwW, hwK⟩ := Submodule.mem_inf.1 hw
    have hwK' : dotRightC (a h) w = 0 := LinearMap.mem_ker.1 hwK
    have hwK'' : dot2 (a h) w = 0 := hwK'
    have hwdir : w ∈ (affineSpan ℝ P).direction := by
      rw [direction_affineSpan]
      exact hwW
    set O : Set ℂ := ⋂ i : {y // y ∈ F}, {y : ℂ | dot2 (a i) y < b i ∨ i.1 = h} with hO
    have hOopen : IsOpen O := by
      rw [hO]
      refine isOpen_iInter_of_finite fun i => ?_
      by_cases hih : i.1 = h
      · have hset : {y : ℂ | dot2 (a i) y < b i ∨ i.1 = h} = (univ : Set ℂ) := by
          ext y
          simp [hih]
        rw [hset]
        exact isOpen_univ
      · have hset : {y : ℂ | dot2 (a i) y < b i ∨ i.1 = h}
            = {y : ℂ | dot2 (a i) y < b i} := by
          ext y
          simp [hih]
        rw [hset]
        exact isOpen_lt (p22_continuous_dot2C (a i.1)) continuous_const
    have hx0O : x0 ∈ O := by
      rw [hO, Set.mem_iInter]
      intro i
      by_cases hih : i.1 = h
      · right
        exact hih
      · left
        exact hx0st i.1 i.2 hih
    obtain ⟨ε, hε0, hballO⟩ := Metric.isOpen_iff.1 hOopen x0 hx0O
    have htex : ∃ t : ℝ, 0 < t ∧ ‖x0 + t • w - x0‖ < ε := by
      refine ⟨ε / (2 * (‖w‖ + 1)), div_pos hε0 (by positivity), ?_⟩
      have hstep : x0 + (ε / (2 * (‖w‖ + 1))) • w - x0
          = (ε / (2 * (‖w‖ + 1))) • w := by rw [add_sub_cancel_left]
      rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε0 (by positivity))]
      calc (ε / (2 * (‖w‖ + 1))) * ‖w‖
          ≤ (ε / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w])
              (div_nonneg hε0.le (by positivity))
        _ = ε / 2 := by field_simp
      linarith
    obtain ⟨t, ht0, htball⟩ := htex
    have htbdist : dist (x0 + t • w) x0 < ε := by
      rw [dist_eq_norm]
      exact htball
    have hqA : x0 + t • w ∈ (affineSpan ℝ P : Set ℂ) := by
      have hv : (t • w) +ᵥ x0 = x0 + t • w := by rw [vadd_eq_add]; module
      rw [← hv]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hwdir) hx0aff
    have hqH : dot2 (a h) (x0 + t • w) = b h := by
      rw [hlin, hx0eq, hwK'', mul_zero, add_zero]
    have h1 : x0 + t • w ∈ ⋂₀ F := by
      refine Set.mem_sInter.2 fun i hi => ?_
      rw [(hFprop i hi).2, Set.mem_setOf_eq]
      by_cases hih : i = h
      · have hie : dot2 (a i) (x0 + t • w) = b i := by rw [hih]; exact hqH
        rw [hie]
      · have hqO : x0 + t • w ∈ O := hballO (Metric.mem_ball.2 htbdist)
        rw [hO] at hqO
        rcases Set.mem_iInter.1 hqO ⟨i, hi⟩ with h1' | h2
        · exact le_of_lt h1'
        · exact absurd h2 hih
    have hqs : x0 + t • w ∈ P := by
      rw [hs]
      exact ⟨hqA, h1⟩
    have hmemH : x0 + t • w ∈ {y : ℂ | dot2 (a h) y = b h} := by
      rw [Set.mem_setOf_eq]
      exact hqH
    have hmemH0 : x0 ∈ {y : ℂ | dot2 (a h) y = b h} := by
      rw [Set.mem_setOf_eq]
      exact hx0eq
    have hgen : (x0 + t • w - x0 : ℂ) ∈ vectorSpan ℝ (P ∩ {y : ℂ | dot2 (a h) y = b h}) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨x0 + t • w, ⟨hqs, hmemH⟩,
        x0, ⟨hx0s, hmemH0⟩, by rw [vsub_eq_sub]⟩)
    have hscale : w = (1 / t) • (x0 + t • w - x0) := by
      have hstep : x0 + t • w - x0 = t • w := by rw [add_sub_cancel_left]
      rw [hstep, smul_smul, one_div, inv_mul_cancel₀ ht0.ne', one_smul]
    rw [hscale]
    exact Submodule.smul_mem _ _ hgen

/-- ℂ twin of Polytope.`affDim_slice` (:1318): the slice has codimension one. -/
private theorem p22_affDim_slice {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ) (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F')
    (hsne : P ≠ ∅) (h : Set ℂ) (hh : h ∈ F) :
    affDimC (P ∩ {x : ℂ | dot2 (a h) x = b h}) = affDimC P - 1 := by
  classical
  obtain ⟨x0, hx0s, hx0eq, -, -⟩ := p22_slice_cross a b hF hs hFprop hmin hsne h hh
  have hune : (P ∩ {x : ℂ | dot2 (a h) x = b h}).Nonempty :=
    ⟨x0, ⟨hx0s, by rw [Set.mem_setOf_eq]; exact hx0eq⟩⟩
  obtain ⟨p, z, hps, -, hzs, hpl, hzg⟩ := p22_slice_sides a b hF hs hFprop hmin hsne h hh
  have hpaff : p ∈ (affineSpan ℝ P : Set ℂ) := subset_affineSpan ℝ P hps
  have hzaff : z ∈ (affineSpan ℝ P : Set ℂ) := hzs.1
  have hwW : z - p ∈ vectorSpan ℝ P := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hzaff hpaff
  have hwne : dotRightC (a h) (z - p) ≠ 0 := by
    show dot2 (a h) (z - p) ≠ 0
    rw [dot2_sub_r]
    linarith
  have hzp : (z - p : ℂ) ≠ 0 := fun hc => hwne (by rw [hc]; simp)
  have hveq : vectorSpan ℝ (P ∩ {x : ℂ | dot2 (a h) x = b h})
      = vectorSpan ℝ P ⊓ LinearMap.ker (dotRightC (a h)) :=
    p22_vectorSpan_slice a b hF hs hFprop hmin hsne h hh
  have hsup : ((vectorSpan ℝ P ⊓ LinearMap.ker (dotRightC (a h))) ⊔
      (ℝ ∙ (z - p) : Submodule ℝ ℂ)) = vectorSpan ℝ P := by
    refine le_antisymm (sup_le inf_le_left ?_) ?_
    · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hwW)
    · intro v hv
      have hd0 : dotRightC (a h) (z - p) ≠ 0 := hwne
      refine Submodule.mem_sup.2 ⟨v - (dotRightC (a h) v / dotRightC (a h) (z - p)) • (z - p),
        ?_, (dotRightC (a h) v / dotRightC (a h) (z - p)) • (z - p), ?_, ?_⟩
      · refine ⟨Submodule.sub_mem (p := vectorSpan ℝ P) hv
            (Submodule.smul_mem _ _ hwW), ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.map_sub, LinearMap.map_smul,
          smul_eq_mul]
        field_simp
        ring
      · exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
      · rw [sub_add_cancel]
  have hinf : ((vectorSpan ℝ P ⊓ LinearMap.ker (dotRightC (a h))) ⊓
      (ℝ ∙ (z - p) : Submodule ℝ ℂ)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hvW, hvS⟩ := Submodule.mem_inf.1 hv
    obtain ⟨-, hvK⟩ := Submodule.mem_inf.1 hvW
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hvS
    have hker : dotRightC (a h) v = 0 := hvK
    rw [← hc, LinearMap.map_smul, smul_eq_mul] at hker
    have hcv : c = 0 := by
      rcases mul_eq_zero.1 hker with h0 | h0
      · exact h0
      · exact absurd h0 hwne
    rw [← hc, hcv, zero_smul]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ P ⊓ LinearMap.ker (dotRightC (a h))) (ℝ ∙ (z - p))
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hzp] at h1
  simp only [affDimC, if_neg (nonempty_iff_ne_empty.1 hune), if_neg hsne]
  rw [hveq]
  have e1 : (↑(Module.finrank ℝ (vectorSpan ℝ P)) : ℤ)
      = ↑(Module.finrank ℝ
          (vectorSpan ℝ P ⊓ LinearMap.ker (dotRightC (a h)) : Submodule ℝ ℂ)) + 1 := by
    omega
  omega

/-! ## #13 facetOfCPolyhedronExplicit (ℂ port of Polytope.lean:1390,
HOL polytope.ml:4718 FACET_OF_POLYHEDRON_EXPLICIT) -/

/-- HOL `FACET_OF_POLYHEDRON_EXPLICIT` ℂ 版：对给定冗余无关半空间表示的
polyhedron，facets 恰为单个约束切出的超平面截口。 -/
theorem facetOfCPolyhedronExplicit {P : Set ℂ} {F : Set (Set ℂ)}
    (a : Set ℂ → ℂ) (b : Set ℂ → ℝ) (hF : F.Finite)
    (hs : P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F')
    (c : Set ℂ) :
    facetOfC c P ↔ ∃ h, h ∈ F ∧ c = P ∩ {x : ℂ | dot2 (a h) x = b h} := by
  classical
  have hrie : intrinsicInterior ℝ P = {y : ℂ | y ∈ P ∧ ∀ i ∈ F, dot2 (a i) y < b i} :=
    p22_rint_minrepC a b hF hs hFprop hmin
  constructor
  · rintro ⟨hface, hcne, hcdim⟩
    by_cases hse : P = ∅
    · rw [hse] at hface
      exact absurd (Set.eq_empty_of_subset_empty hface.1) hcne
    · have hconv : Convex ℝ P := p22_convex_of_minrep hF hs
        (fun h hk => ⟨a h, b h, (hFprop h hk).1, (hFprop h hk).2⟩)
      have hcs : c ≠ P := by
        intro heq
        rw [heq] at hcdim
        have hpos : (0 : ℤ) ≤ affDimC P := by
          simp only [affDimC, if_neg hse]
          have hh : (0 : ℤ) ≤ (Module.finrank ℝ (vectorSpan ℝ P) : ℤ) := by
            exact_mod_cast Nat.zero_le _
          exact hh
        linarith
      -- a point of the relative interior of the facet
      obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hface.2.1
        (nonempty_iff_ne_empty.2 hcne)
      have hxc : x ∈ c := (p22_mem_rint_iffC.1 hx).1
      have hxinS : x ∈ P := hface.1 hxc
      have hxnot : x ∉ intrinsicInterior ℝ P :=
        Set.disjoint_left.1 (p22_faceOfC_disjoint_rinterior hface hcs) hxc
      -- the tight constraint `j` of the minimal representation at `x`
      obtain ⟨j, hjF, hj⟩ : ∃ i ∈ F, ¬(dot2 (a i) x < b i) := by
        by_contra hcon
        push_neg at hcon
        exact hxnot (by rw [hrie]; exact ⟨hxinS, hcon⟩)
      have hxmem2 : x ∈ ⋂₀ F := by
        rw [hs] at hxinS
        exact hxinS.2
      have hxj : dot2 (a j) x ≤ b j := by
        have h0 : x ∈ j := Set.mem_sInter.1 hxmem2 j hjF
        rw [(hFprop j hjF).2] at h0
        exact h0
      have hjeq : dot2 (a j) x = b j := le_antisymm hxj (not_lt.1 hj)
      have hxu : x ∈ P ∩ {y : ℂ | dot2 (a j) y = b j} :=
        ⟨hxinS, by rw [Set.mem_setOf_eq]; exact hjeq⟩
      -- the facet is contained in the slice (both faces, rint's meet at x)
      have hcu : c ⊆ P ∩ {y : ℂ | dot2 (a j) y = b j} :=
        p22_subset_of_faceOfC (p22_faceOfC_slice a b hF hs hFprop hmin j hjF)
          hface.1 (Set.not_disjoint_iff.2 ⟨x, hxu, hx⟩)
      -- dimension descent
      have hun : (P ∩ {y : ℂ | dot2 (a j) y = b j}).Nonempty := ⟨x, hxu⟩
      have hc' : c.Nonempty := nonempty_iff_ne_empty.2 hcne
      have hcdim' := p22_affDim_slice a b hF hs hFprop hmin hse j hjF
      have hfeq2 : Module.finrank ℝ (vectorSpan ℝ c)
          = Module.finrank ℝ (vectorSpan ℝ (P ∩ {y : ℂ | dot2 (a j) y = b j})) := by
        have h1 : affDimC c = affDimC (P ∩ {y : ℂ | dot2 (a j) y = b j}) := by
          rw [hcdim, hcdim']
        simp only [affDimC, if_neg (nonempty_iff_ne_empty.1 hc'),
          if_neg (nonempty_iff_ne_empty.1 hun)] at h1
        exact_mod_cast h1
      have hveq : vectorSpan ℝ c = vectorSpan ℝ (P ∩ {y : ℂ | dot2 (a j) y = b j}) :=
        Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hcu)
          (le_of_eq hfeq2.symm)
      have heq2 : (affineSpan ℝ c : AffineSubspace ℝ ℂ)
          = affineSpan ℝ (P ∩ {y : ℂ | dot2 (a j) y = b j}) := by
        refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
          ⟨x, subset_affineSpan ℝ _ hxc⟩ (affineSpan_mono ℝ hcu)
        rw [direction_affineSpan, direction_affineSpan, hveq]
      -- the slice is contained in the facet, since their spans agree
      refine ⟨j, hjF, subset_antisymm hcu ?_⟩
      intro y hy
      refine p22_faceOfC_eq_affineInter hconv hface ⟨?_, hy.1⟩
      rw [heq2]
      exact subset_affineSpan ℝ _ hy
  · rintro ⟨j, hjF, rfl⟩
    by_cases hse : P = ∅
    · -- an irredundant representation of `P = ∅` uses `F = ∅`
      have hFe : F = ∅ := by
        by_contra hFne
        have hne0 : (∅ : Set (Set ℂ)) ⊂ F :=
          Set.ssubset_iff_subset_ne.2 ⟨Set.empty_subset _, Ne.symm hFne⟩
        obtain ⟨-, w, hwT, -⟩ := Set.ssubset_iff_exists.1 (hmin _ hne0)
        rw [hse, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hwT
        exact absurd hwT.1 (by simp)
      exact absurd hjF (by rw [hFe]; simp)
    · obtain ⟨x0, hx0s, hx0eq, -, -⟩ := p22_slice_cross a b hF hs hFprop hmin hse j hjF
      refine ⟨p22_faceOfC_slice a b hF hs hFprop hmin j hjF, ?_, ?_⟩
      · exact nonempty_iff_ne_empty.1
          ⟨x0, ⟨hx0s, by rw [Set.mem_setOf_eq]; exact hx0eq⟩⟩
      · exact p22_affDim_slice a b hF hs hFprop hmin hse j hjF

/-- Skolemized minimal halfspace representation of a planar polyhedron
(ℂ twin of Polytope.`minrep_skolem` :1736). -/
private theorem p22_minrep_skolem {P : Set ℂ} (hP : polyhedronC P) :
    ∃ F : Set (Set ℂ), F.Finite ∧ P = (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F ∧
      ∃ a : Set ℂ → ℂ, ∃ b : Set ℂ → ℝ,
        (∀ h ∈ F, a h ≠ 0 ∧ h = {x : ℂ | dot2 (a h) x ≤ b h}) ∧
        ∀ F', F' ⊂ F → P ⊂ (affineSpan ℝ P : Set ℂ) ∩ ⋂₀ F' := by
  classical
  obtain ⟨F, hF, hs, hFprop, hmin⟩ := p22_polyhedronC_minrep hP
  have hFprop' : ∀ h : Set ℂ, ∃ a : ℂ, ∃ b : ℝ, h ∈ F →
      a ≠ 0 ∧ h = {x : ℂ | dot2 a x ≤ b} := by
    intro h
    by_cases hh : h ∈ F
    · obtain ⟨a, b, ha, hb⟩ := hFprop h hh
      exact ⟨a, b, fun _ => ⟨ha, hb⟩⟩
    · refine ⟨0, 0, fun hF0 => absurd hF0 hh⟩
  choose a b ha hb using hFprop'
  exact ⟨F, hF, hs, a, b, fun h hh => ⟨ha h hh, hb h hh⟩, hmin⟩

/-- HOL `FACET_OF_POLYHEDRON` ℂ 版 (Polytope:1753)：polyhedron 的每个 facet
由单个支撑半空间切出。 -/
theorem p22_facetOfCPolyhedron {P : Set ℂ} (hP : polyhedronC P) {c : Set ℂ}
    (hcf : facetOfC c P) :
    ∃ a : ℂ, ∃ b : ℝ, a ≠ 0 ∧ P ⊆ {x : ℂ | dot2 a x ≤ b} ∧
      c = P ∩ {x : ℂ | dot2 a x = b} := by
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := p22_minrep_skolem hP
  obtain ⟨j, hjF, rfl⟩ := (facetOfCPolyhedronExplicit a b hF hs hFprop hmin c).1 hcf
  refine ⟨a j, b j, (hFprop j hjF).1, ?_, rfl⟩
  intro x hx
  rw [hs] at hx
  have h0 : x ∈ j := Set.mem_sInter.1 hx.2 j hjF
  rw [(hFprop j hjF).2] at h0
  exact h0

/-- HOL `eus1` (counting_spheres.hl:85): facets of a planar polyhedron have
supporting-hyperplane representations.  GIANT. -/
theorem eus1 (P c : Set ℂ) (hP : polyhedronC P) (hc : facetOfC c P) :
    ∃ a : ℂ, ∃ b : ℝ, ‖a‖ = 1 ∧
      (∀ r : ℝ, 0 < r → (∀ p : ℂ, ‖p‖ < r → p ∈ P) → r ≤ b) ∧
      P ⊆ {x : ℂ | dot2 a x ≤ b} ∧
      c = P ∩ {x : ℂ | dot2 a x = b} := by
  -- the supporting halfspace from the facet kit, rescaled to a unit normal
  obtain ⟨a₀, b₀, ha₀, hsub₀, heq₀⟩ := p22_facetOfCPolyhedron hP hc
  have ht : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  have htne : ‖a₀‖ ≠ 0 := ne_of_gt ht
  -- homogeneity of `dot2` in its *first* argument (via commutativity)
  have hsmull : ∀ (t : ℝ) (u w : ℂ), dot2 (t • u) w = t * dot2 u w := by
    intro t u w
    rw [dot2_comm (t • u) w, dot2_smul_right w u t, dot2_comm w u]
  -- the unit normal â := ‖a₀‖⁻¹ • a₀
  have hnormâ : ‖((‖a₀‖⁻¹ : ℝ) • a₀ : ℂ)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ htne]
  refine ⟨(‖a₀‖⁻¹ : ℝ) • a₀, b₀ / ‖a₀‖, hnormâ, ?_, ?_, ?_⟩
  · -- the ball pins the supporting value: r ≤ b₀ / ‖a₀‖
    intro r hr hball
    have h0in : (0 : ℂ) ∈ P := hball 0 (by simpa using hr)
    have hb₀nn : 0 ≤ b₀ := by
      have h0 := hsub₀ h0in
      rw [Set.mem_setOf_eq, dot2_expand] at h0
      simpa using h0
    -- every ball point pins the supporting value from below: s * ‖a₀‖ ≤ b₀
    have hpt : ∀ s : ℝ, 0 ≤ s → s < r → s * ‖a₀‖ ≤ b₀ := by
      intro s hsnn hslt
      have hnb : ‖(s • ((‖a₀‖⁻¹ : ℝ) • a₀) : ℂ)‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsnn, hnormâ, mul_one]
        exact hslt
      have hle := hsub₀ (hball _ hnb)
      rw [Set.mem_setOf_eq, smul_smul, dot2_smul_right, p22_dot2_self] at hle
      have hconv : (s * ‖a₀‖⁻¹) * ‖a₀‖ ^ 2 = s * ‖a₀‖ := by field_simp
      rw [hconv] at hle
      exact hle
    by_contra hcon
    push_neg at hcon
    have hbllt : b₀ < r * ‖a₀‖ := (div_lt_iff₀ ht).mp hcon
    have hb₀dnn : 0 ≤ b₀ / ‖a₀‖ := div_nonneg hb₀nn ht.le
    have hsnn : 0 ≤ (b₀ / ‖a₀‖ + r) / 2 := div_nonneg (by linarith) (by norm_num)
    have hmid : (b₀ / ‖a₀‖ + r) / 2 < r := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
    have hle := hpt _ hsnn hmid
    have hgt : b₀ < (b₀ / ‖a₀‖ + r) / 2 * ‖a₀‖ := by
      have h2t : ((b₀ / ‖a₀‖ + r) / 2 * ‖a₀‖) * 2 = b₀ + r * ‖a₀‖ := by field_simp
      linarith
    linarith
  · -- the supporting halfspace, rescaled
    intro x hx
    have hle : dot2 a₀ x ≤ b₀ := hsub₀ hx
    rw [Set.mem_setOf_eq, dot2_comm, dot2_smul_right, dot2_comm, le_div_iff₀ ht,
      mul_assoc, mul_comm (dot2 a₀ x) ‖a₀‖, ← mul_assoc, inv_mul_cancel₀ htne,
      one_mul]
    exact hle
  · -- the facet is exactly the slice of the rescaled hyperplane
    rw [heq₀]
    ext x
    refine ⟨fun hx' => ?_, fun hx' => ?_⟩
    · obtain ⟨hxP, hxe⟩ := hx'
      rw [Set.mem_setOf_eq] at hxe
      refine ⟨hxP, ?_⟩
      rw [Set.mem_setOf_eq, hsmull, hxe]
      ring
    · obtain ⟨hxP, hxe⟩ := hx'
      rw [Set.mem_setOf_eq, hsmull] at hxe
      refine ⟨hxP, ?_⟩
      rw [Set.mem_setOf_eq]
      have h2 := congrArg (fun v : ℝ => v * ‖a₀‖) hxe
      field_simp at h2
      exact h2

/-- The facet representation pair chosen by `facet_rep_spec`. -/
private noncomputable def facetRepPair : Set ℂ × Set ℂ → ℂ × ℝ :=
  fun Pc => if h : polyhedronC Pc.1 ∧ facetOfC Pc.2 Pc.1 then
    ((eus1 Pc.1 Pc.2 h.1 h.2).choose,
      Classical.choose (Classical.choose_spec (eus1 Pc.1 Pc.2 h.1 h.2)))
    else (0, 0)

/-- HOL `facet_rep_spec` (counting_spheres.hl:184): a global choice of facet
representations; gives `facet_rep_a` / `facet_rep_b`. -/
theorem facet_rep_spec :
    ∃ a : Set ℂ → Set ℂ → ℂ, ∃ b : Set ℂ → Set ℂ → ℝ, ∀ (P c : Set ℂ),
      polyhedronC P → facetOfC c P →
        ‖a P c‖ = 1 ∧
        (∀ r : ℝ, 0 < r → (∀ p : ℂ, ‖p‖ < r → p ∈ P) → r ≤ b P c) ∧
        P ⊆ {x : ℂ | dot2 (a P c) x ≤ b P c} ∧
        c = P ∩ {x : ℂ | dot2 (a P c) x = b P c} := by
  classical
  refine ⟨fun P c => (facetRepPair (P, c)).1, fun P c => (facetRepPair (P, c)).2, ?_⟩
  intro P c hP hF
  have hspec := Classical.choose_spec (Classical.choose_spec (eus1 P c hP hF))
  simp only [facetRepPair]
  split
  · exact hspec
  · rename_i h
    exact absurd (And.intro hP hF) h

/-- HOL `facet_rep_def` (new_specification of `facet_rep_a`). -/
noncomputable def facet_rep_a (P c : Set ℂ) : ℂ := Classical.choose facet_rep_spec P c

/-- HOL `facet_rep_def` (new_specification of `facet_rep_b`). -/
noncomputable def facet_rep_b (P c : Set ℂ) : ℝ :=
  Classical.choose (Classical.choose_spec facet_rep_spec) P c

/-- Unfolding of the `facet_rep_a/b` specification. -/
theorem facet_rep_props (P c : Set ℂ) (hP : polyhedronC P) (hc : facetOfC c P) :
    ‖facet_rep_a P c‖ = 1 ∧
      (∀ r : ℝ, 0 < r → (∀ p : ℂ, ‖p‖ < r → p ∈ P) → r ≤ facet_rep_b P c) ∧
      P ⊆ {x : ℂ | dot2 (facet_rep_a P c) x ≤ facet_rep_b P c} ∧
      c = P ∩ {x : ℂ | dot2 (facet_rep_a P c) x = facet_rep_b P c} :=
  (Classical.choose_spec (Classical.choose_spec facet_rep_spec)) P c hP hc

/-- HOL `facet_rep_uniq_c` (counting_spheres.hl:200). Filled from
`facet_rep_uniq` applied at the common normal direction. -/
theorem facet_rep_uniq_c (P c1 c2 : Set ℂ) (hP : polyhedronC P)
    (h1 : facetOfC c1 P) (h2 : facetOfC c2 P)
    (h : facet_rep_a P c1 = facet_rep_a P c2) : c1 = c2 := by
  have s1 : P ⊆ {x : ℂ | dot2 (facet_rep_a P c1) x ≤ facet_rep_b P c1} :=
    (facet_rep_props P c1 hP h1).2.2.1
  have e1 : c1 = P ∩ {x : ℂ | dot2 (facet_rep_a P c1) x = facet_rep_b P c1} :=
    (facet_rep_props P c1 hP h1).2.2.2
  have s2 : P ⊆ {x : ℂ | dot2 (facet_rep_a P c1) x ≤ facet_rep_b P c2} := by
    have hs := (facet_rep_props P c2 hP h2).2.2.1
    rw [← h] at hs
    exact hs
  have e2 : c2 = P ∩ {x : ℂ | dot2 (facet_rep_a P c1) x = facet_rep_b P c2} := by
    have he := (facet_rep_props P c2 hP h2).2.2.2
    rw [← h] at he
    exact he
  exact (facet_rep_uniq P c1 c2 (facet_rep_a P c1) (facet_rep_b P c1)
    (facet_rep_b P c2) hP h1 h2 s1 s2 e1 e2).2

/-- HOL `facet_rep_in_facet` (counting_spheres.hl:227). GIANT. -/
theorem facet_rep_in_facet (P c1 c2 : Set ℂ) (r : ℝ) (hP : polyhedronC P)
    (h1 : facetOfC c1 P) (h2 : facetOfC c2 P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (h : facet_rep_b P c1 ≤ dot2 (facet_rep_a P c1) (r • facet_rep_a P c2)) :
    c1 = c2 := by
  have hpr1 := facet_rep_props P c1 hP h1
  have hpr2 := facet_rep_props P c2 hP h2
  have hn1 : ‖facet_rep_a P c1‖ = 1 := hpr1.1
  have hn2 : ‖facet_rep_a P c2‖ = 1 := hpr2.1
  -- every ball point pins the supporting value from below: r ≤ facet_rep_b P c1
  have hpt : ∀ t : ℝ, 0 ≤ t → t < r → t ≤ facet_rep_b P c1 := by
    intro t htnn htlt
    have hnb : ‖(t • facet_rep_a P c1 : ℂ)‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htnn, hn1]
      simpa using htlt
    have hle : dot2 (facet_rep_a P c1) (t • facet_rep_a P c1) ≤ facet_rep_b P c1 :=
      hpr1.2.2.1 (hrad _ hnb)
    rw [p22_dot2_smul_right, p22_dot2_self, hn1] at hle
    simpa using hle
  have hrb : r ≤ facet_rep_b P c1 := by
    by_contra hcon
    have hblt : facet_rep_b P c1 < r := lt_of_not_ge hcon
    rcases lt_or_ge (facet_rep_b P c1) 0 with hneg | hpos
    · have h0 := hpt 0 (by norm_num) hr
      linarith
    · have ht := hpt ((facet_rep_b P c1 + r) / 2) (by linarith) (by linarith)
      linarith
  -- the hypothesis plus Cauchy–Schwarz forces the inner product to be 1
  rw [p22_dot2_smul_right] at h
  have hcs0 : dot2 (facet_rep_a P c1) (facet_rep_a P c2)
      ≤ ‖facet_rep_a P c1‖ * ‖facet_rep_a P c2‖ :=
    p22_dot2_cauchy _ _
  rw [hn1, hn2, mul_one] at hcs0
  have h1cd : (1 : ℝ) ≤ dot2 (facet_rep_a P c1) (facet_rep_a P c2) := by
    have hmul : r * 1 ≤ r * dot2 (facet_rep_a P c1) (facet_rep_a P c2) := by
      rw [mul_one]; exact hrb.trans h
    exact le_of_mul_le_mul_left hmul hr
  have haeq : facet_rep_a P c1 = facet_rep_a P c2 :=
    norm1_cauchy_eq _ _ hn1 hn2 (le_antisymm hcs0 h1cd)
  exact facet_rep_uniq_c P c1 c2 hP h1 h2 haeq

/-- HOL `facet_rep_refl` (counting_spheres.hl:257). Filled: ball points pin the
supporting value from below (`r ≤ facet_rep_b P c`), and `dot2 â (r • â) = r`. -/
theorem facet_rep_refl (P c : Set ℂ) (r : ℝ) (hP : polyhedronC P)
    (hc : facetOfC c P) (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) :
    dot2 (facet_rep_a P c) (r • facet_rep_a P c) ≤ facet_rep_b P c := by
  have hpr := facet_rep_props P c hP hc
  have hn1 : ‖facet_rep_a P c‖ = 1 := hpr.1
  -- every ball point pins the supporting value from below
  have hpt : ∀ t : ℝ, 0 ≤ t → t < r → t ≤ facet_rep_b P c := by
    intro t htnn htlt
    have hnb : ‖(t • facet_rep_a P c : ℂ)‖ < r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htnn, hn1]
      simpa using htlt
    have hle : dot2 (facet_rep_a P c) (t • facet_rep_a P c) ≤ facet_rep_b P c :=
      hpr.2.2.1 (hrad _ hnb)
    rw [p22_dot2_smul_right, p22_dot2_self, hn1] at hle
    simpa using hle
  have hrb : r ≤ facet_rep_b P c := by
    by_contra hcon
    have hblt : facet_rep_b P c < r := lt_of_not_ge hcon
    rcases lt_or_ge (facet_rep_b P c) 0 with hneg | hpos
    · have h0 := hpt 0 (by norm_num) hr
      linarith
    · have ht := hpt ((facet_rep_b P c + r) / 2) (by linarith) (by linarith)
      linarith
  rw [p22_dot2_smul_right, p22_dot2_self, hn1]
  simpa using hrb

/-- HOL `POLYHEDRON_MEMBER` (counting_spheres.hl:346). Filled (EXPLICIT kit
wave): the ball makes `P` full-dimensional; the minimal representation then
satisfies `P = ⋂₀ F`; per constraint the slice is a `facetOfC`
(`facetOfCPolyhedronExplicit`), whose two hyperplane descriptions
(`affine_facet_hyper` twice) transfer the hypothesis via `DOT_EQ_IMP_INEQ`. -/
theorem POLYHEDRON_MEMBER (P : Set ℂ) (r : ℝ) (x : ℂ) (hP : polyhedronC P)
    (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (h : ∀ c : Set ℂ, facetOfC c P → dot2 (facet_rep_a P c) x ≤ facet_rep_b P c) :
    x ∈ P := by
  classical
  -- the ball around 0 makes the polyhedron full-dimensional
  have haff := CONTAINS_BALL_AFFINE_HULL_C (s := P) (x := (0 : ℂ)) (r := r) hr
    (fun p hp => hrad p (by simpa [dist_zero_right] using hp))
  obtain ⟨F, hFfin, hs, a, b, hFprop, hmin⟩ := p22_minrep_skolem hP
  have hs' : P = ⋂₀ F := by rw [hs, haff, Set.univ_inter]
  rw [hs']
  refine Set.mem_sInter.2 fun h₀ h₀F => ?_
  obtain ⟨ha₀, h₀eq⟩ := hFprop h₀ h₀F
  -- the hyperplane slice of constraint h₀ is a facet (EXPLICIT kit)
  set c₀ : Set ℂ := P ∩ {y : ℂ | dot2 (a h₀) y = b h₀} with hc₀def
  have hc₀fac : facetOfC c₀ P :=
    (facetOfCPolyhedronExplicit a b hFfin hs hFprop hmin c₀).2 ⟨h₀, h₀F, hc₀def.symm⟩
  obtain ⟨hn1, hbball, hsub, hceq⟩ := facet_rep_props P c₀ hP hc₀fac
  have hbpos : 0 < facet_rep_b P c₀ :=
    lt_of_lt_of_le hr (hbball r hr hrad)
  have hanz : facet_rep_a P c₀ ≠ 0 := by
    intro h0
    rw [h0] at hn1
    exact absurd hn1 (by simp)
  -- both hyperplanes are the affine hull of the slice
  have hA1 : (affineSpan ℝ c₀ : Set ℂ) = {y : ℂ | dot2 (a h₀) y = b h₀} :=
    affine_facet_hyper P c₀ (a h₀) (b h₀) hc₀fac hP haff ha₀ hc₀def.symm
  have hA2 : (affineSpan ℝ c₀ : Set ℂ)
      = {y : ℂ | dot2 (facet_rep_a P c₀) y = facet_rep_b P c₀} :=
    affine_facet_hyper P c₀ (facet_rep_a P c₀) (facet_rep_b P c₀) hc₀fac hP haff
      hanz hceq.symm
  -- hence the two hyperplanes coincide as point sets
  have hiff : ∀ y : ℂ, dot2 (a h₀) y = b h₀ ↔
      dot2 (facet_rep_a P c₀) y = facet_rep_b P c₀ := by
    intro y
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have m1 : y ∈ (affineSpan ℝ c₀ : Set ℂ) := by
        rw [hA1]
        exact Set.mem_setOf.2 hm
      have m2 : y ∈ {y : ℂ | dot2 (facet_rep_a P c₀) y = facet_rep_b P c₀} := by
        rw [← hA2]
        exact m1
      exact Set.mem_setOf.1 m2
    · have m1 : y ∈ (affineSpan ℝ c₀ : Set ℂ) := by
        rw [hA2]
        exact Set.mem_setOf.2 hm
      have m2 : y ∈ {y : ℂ | dot2 (a h₀) y = b h₀} := by
        rw [← hA1]
        exact m1
      exact Set.mem_setOf.1 m2
  -- `0 ∈ P` pins `b h₀` from below
  have h0P : (0 : ℂ) ∈ P := hrad 0 (by simpa using hr)
  have h0in : (0 : ℂ) ∈ h₀ := by
    have h0P' : (0 : ℂ) ∈ ⋂₀ F := by rw [← hs']; exact h0P
    exact Set.mem_sInter.1 h0P' h₀ h₀F
  have hb₀ : 0 ≤ b h₀ := by
    have h0m : dot2 (a h₀) (0 : ℂ) ≤ b h₀ := by
      have hk := h0in
      rw [h₀eq, Set.mem_setOf_eq] at hk
      exact hk
    have h00 : dot2 (a h₀) (0 : ℂ) = 0 := by rw [dot2_expand]; norm_num
    rw [h00] at h0m
    exact h0m
  have hfin := DOT_EQ_IMP_INEQ (a h₀) (facet_rep_a P c₀) (b h₀)
    (facet_rep_b P c₀) hiff hb₀ hbpos
  show x ∈ h₀
  rw [h₀eq, Set.mem_setOf_eq]
  exact (hfin x).mpr (h c₀ hc₀fac)

/-- HOL `facet_rep_in_poly` (counting_spheres.hl:435). Filled (EXPLICIT kit
wave): `POLYHEDRON_MEMBER` + `facet_rep_refl` (`c' = c` arm) +
`facet_rep_in_facet` (`c' ≠ c` arm). -/
theorem facet_rep_in_poly (P c : Set ℂ) (r : ℝ) (hP : polyhedronC P)
    (hc : facetOfC c P) (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) :
    (r • facet_rep_a P c : ℂ) ∈ P := by
  refine POLYHEDRON_MEMBER P r (r • facet_rep_a P c) hP hr hrad fun c' hc' => ?_
  by_cases heq : c' = c
  · rw [heq]
    exact facet_rep_refl P c r hP hc hr hrad
  · by_contra hcon
    push_neg at hcon
    exact heq (facet_rep_in_facet P c' c r hP hc' hc hr hrad (le_of_lt hcon))

/-- HOL `facet_arg_lt_pi` (counting_spheres.hl:453). Filled (EXPLICIT kit wave):
by contradiction, `p := (A+1) • (I * facet_rep_a P c)` lies in `P` by
`POLYHEDRON_MEMBER` — every facet normal satisfies `Im (â'/â) ≤ 0` under the
negated goal — yet `‖p‖ = A+1` exceeds the boundedness radius `A`. -/
theorem facet_arg_lt_pi (P c : Set ℂ) (r : ℝ) (hP : polyhedronC P)
    (hb : Bornology.IsBounded P) (hc : facetOfC c P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) :
    ∃ c' : Set ℂ, facetOfC c' P ∧
      0 < Complex.arg (facet_rep_a P c' / facet_rep_a P c) ∧
      Complex.arg (facet_rep_a P c' / facet_rep_a P c) < Real.pi := by
  classical
  -- the boundedness radius
  obtain ⟨A, hA⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hb
  have hAle : ∀ x ∈ P, ‖x‖ ≤ A := by
    intro x hx
    have h1 := hA hx
    rwa [Metric.mem_closedBall, dist_zero_right] at h1
  -- the reference facet normal
  have hpr := facet_rep_props P c hP hc
  have hn1 : ‖facet_rep_a P c‖ = 1 := hpr.1
  have hac : facet_rep_a P c ≠ 0 := by
    intro h0
    rw [h0] at hn1
    exact absurd hn1 (by simp)
  by_contra hcon
  have h0P : (0 : ℂ) ∈ P := hrad 0 (by simpa using hr)
  have hAnonneg : 0 ≤ A := le_trans (norm_nonneg 0) (hAle 0 h0P)
  set p : ℂ := (A + 1) • (Complex.I * facet_rep_a P c) with hpdef
  have hpnorm : ‖p‖ = A + 1 := by
    rw [hpdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < A + 1),
      norm_mul, Complex.norm_I, hn1]
    norm_num
  -- `p ∈ P` via POLYHEDRON_MEMBER
  have hpP : p ∈ P := by
    refine POLYHEDRON_MEMBER P r p hP hr hrad fun c' hc' => ?_
    have hpr' := facet_rep_props P c' hP hc'
    have hb'pos : 0 < facet_rep_b P c' := lt_of_lt_of_le hr (hpr'.2.1 r hr hrad)
    -- `Im (â'/â) ≤ 0` from the negated goal
    have him : (facet_rep_a P c' / facet_rep_a P c).im ≤ 0 := by
      by_contra himpos
      push_neg at himpos
      have hzne : facet_rep_a P c' / facet_rep_a P c ≠ 0 := by
        have hac' : facet_rep_a P c' ≠ 0 := by
          intro h0
          rw [h0] at hpr'
          exact absurd hpr'.1 (by simp)
        exact div_ne_zero hac' hac
      have hargpos : 0 < Complex.arg (facet_rep_a P c' / facet_rep_a P c) := by
        have h1 : 0 ≤ Complex.arg (facet_rep_a P c' / facet_rep_a P c) :=
          Complex.arg_nonneg_iff.2 (le_of_lt himpos)
        have h2 : Complex.arg (facet_rep_a P c' / facet_rep_a P c) ≠ 0 := by
          intro h0
          have hzig := (Complex.arg_eq_zero_iff.1 h0).2
          exact absurd hzig (ne_of_gt himpos)
        exact lt_of_le_of_ne h1 (Ne.symm h2)
      have harglt : Complex.arg (facet_rep_a P c' / facet_rep_a P c) < Real.pi :=
        (Complex.arg_lt_pi_iff).2 (Or.inr (ne_of_gt himpos))
      exact hcon ⟨c', hc', hargpos, harglt⟩
    -- `dot2 â' p = (A+1) * Im (â'/â)`
    have hkey : dot2 (facet_rep_a P c') p
        = (A + 1) * (facet_rep_a P c' / facet_rep_a P c).im := by
      have hsq : Complex.normSq (facet_rep_a P c) = 1 := by
        rw [← Complex.sq_norm, hn1]
        norm_num
      rw [hpdef, p22_dot2_smul_right, dot2_expand, Complex.I_mul_re, Complex.I_mul_im,
        div_eq_inv_mul, Complex.mul_im, Complex.inv_re,
        Complex.inv_im, hsq]
      field_simp
      ring
    have hkey' : dot2 (facet_rep_a P c') p ≤ 0 := by
      rw [hkey]
      exact mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ A + 1 by linarith) him
    exact le_trans hkey' (le_of_lt hb'pos)
  -- contradiction with the boundedness radius
  have hfinal : ‖p‖ ≤ A := hAle p hpP
  rw [hpnorm] at hfinal
  linarith

/-- HOL `eus_cos` (counting_spheres.hl:510). -/
theorem eus_cos (phi psi : ℝ) (h1 : 0 ≤ psi) (h2 : psi ≤ phi)
    (h3 : phi ≤ 2 * Real.pi - psi) : Real.cos phi ≤ Real.cos psi := by
  have hanti := Real.strictAntiOn_cos
  rcases le_total phi Real.pi with hpi | hpi
  · have hpile : psi ≤ Real.pi := le_trans h2 hpi
    rcases lt_or_eq_of_le h2 with hlt | heq
    · exact le_of_lt (hanti (Set.mem_Icc.mpr ⟨h1, hpile⟩)
        (Set.mem_Icc.mpr ⟨by linarith, hpi⟩) hlt)
    · rw [← heq]
  · have hpsi : psi ≤ Real.pi := by linarith
    have h4 : 2 * Real.pi - phi ≤ Real.pi := by linarith
    have h5 : psi ≤ 2 * Real.pi - phi := by linarith
    have h6 : Real.cos (2 * Real.pi - phi) = Real.cos phi := by
      have h7 : Real.cos phi = Real.cos (phi - 2 * Real.pi) := by
        simpa using (Real.cos_periodic (phi - 2 * Real.pi)).symm
      rw [show 2 * Real.pi - phi = -(phi - 2 * Real.pi) by ring, Real.cos_neg]
      exact h7.symm
    rcases lt_or_eq_of_le h5 with hlt | heq
    · have hm := hanti (Set.mem_Icc.mpr ⟨h1, hpsi⟩)
        (Set.mem_Icc.mpr ⟨by linarith, h4⟩) hlt
      rw [h6] at hm
      exact le_of_lt hm
    · rw [heq, h6]

/-- HOL `insert_v` (counting_spheres.hl:529): the bisector insertion point
lies in the polyhedron. GIANT.
SF27 statement-fix (minesweep report §3): the three `Complex.arg` hypotheses
are lifted to `holArg` (range `[0, 2π)`, the faithful HOL `Arg`).  Over the
principal range `(-π, π]` the `h5` antecedent
`Complex.arg (â'' / â) < 2 * psi` is met by every lower-half-plane facet, so
`h5` no longer says "c is the nearest facet in cyclic order" and the HOL
proof (insert_v, counting_spheres.hl:529) cannot be ported; the statement was
frozen, so it is restated over `holArg`. -/
theorem insert_v (P c c' : Set ℂ) (r : ℝ) (v : ℂ) (psi : ℝ)
    (hP : polyhedronC P) (hc : facetOfC c P) (hc' : facetOfC c' P)
    (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (h1 : holArg (v / facet_rep_a P c) = psi) (h2 : 0 < psi)
    (h3 : psi < Real.pi / 2)
    (h4 : holArg (facet_rep_a P c' / facet_rep_a P c) = 2 * psi)
    (h5 : ∀ c'' : Set ℂ, facetOfC c'' P →
      holArg (facet_rep_a P c'' / facet_rep_a P c) < 2 * psi → c'' = c)
    (h6 : ‖v‖ = r / Real.cos psi) : v ∈ P := by
  sorry -- DEF-FIX: refill per counting_spheres.hl:529 §3a

/-- HOL `facet_rep_a_uniq` (counting_spheres.hl:640). Filled: the positive-real
multiple hypothesis forces `‖facet_rep_a P c1‖ = s` and `s = 1`, so the normal
directions coincide and `facet_rep_uniq_c` identifies the facets. -/
theorem facet_rep_a_uniq (P c1 c2 : Set ℂ) (r : ℝ) (hP : polyhedronC P)
    (h1 : facetOfC c1 P) (h2 : facetOfC c2 P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (h : ∃ s : ℝ, 0 < s ∧ facet_rep_a P c1 = s • facet_rep_a P c2) :
    c1 = c2 := by
  obtain ⟨s, hs0, hseq⟩ := h
  have hn1 : ‖facet_rep_a P c1‖ = 1 := (facet_rep_props P c1 hP h1).1
  have hn2 : ‖facet_rep_a P c2‖ = 1 := (facet_rep_props P c2 hP h2).1
  have hns : ‖facet_rep_a P c1‖ = s := by
    rw [hseq, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hn2, mul_one]
  have hs1 : s = 1 := by rw [← hns, hn1]
  rw [hs1, one_smul] at hseq
  exact facet_rep_uniq_c P c1 c2 hP h1 h2 hseq

/-- HOL `poly_sort_fn` (counting_spheres.hl:678, the chapter's single
`new_definition`).
SF27 statement-fix (minesweep report §3): the comparison is lifted from
`Complex.arg` (range `(-π, π]`) to `holArg` (range `[0, 2π)`, the faithful
HOL `Arg`) — the principal-value order is not the cyclic order (it sorts the
lower half plane after the upper one), so the HOL sorted-facet predicate is
not expressible over `Complex.arg`.  Proven consumers re-ported accordingly:
`poly_sort_antisym` (holArg hop via `p22_holArg_eq_iff`), `poly_sort_trans`
(no change, `le_trans` is generic), `POLY_SORT_LEMMA` (sort key lifted to
`holArg`), `POLY_SORT`/`POLY_SORT_BIJ` (Complex.arg-ordered; re-derived via
`p22_facet_arg_injOn`). -/
def poly_sort_fn (P : Set ℂ) (u : ℂ) (c1 c2 : Set ℂ) : Prop :=
  facetOfC c1 P ∧ facetOfC c2 P ∧
    holArg (facet_rep_a P c1 / u) ≤ holArg (facet_rep_a P c2 / u)

/-- HOL `poly_sort_antisym` (counting_spheres.hl:682). Filled: the two
`poly_sort_fn` hypotheses give equal arguments; `Complex.arg_eq_arg_iff` makes
the normals positive-real multiples and `facet_rep_a_uniq` concludes.
SF27 linkage: equal `holArg`s are converted to equal `Complex.arg`s by
`p22_holArg_eq_iff`; the rest of the proof is unchanged. -/
theorem poly_sort_antisym (P : Set ℂ) (u : ℂ) (c1 c2 : Set ℂ) (r : ℝ)
    (hP : polyhedronC P) (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (h12 : poly_sort_fn P u c1 c2) (h21 : poly_sort_fn P u c2 c1) (hu : u ≠ 0) :
    c1 = c2 := by
  have harg : Complex.arg (facet_rep_a P c1 / u) = Complex.arg (facet_rep_a P c2 / u) :=
    (p22_holArg_eq_iff _ _).mp (le_antisymm h12.2.2 h21.2.2)
  have ha1 : facet_rep_a P c1 ≠ 0 := by
    intro h0
    have h1 : ‖facet_rep_a P c1‖ = 1 := (facet_rep_props P c1 hP h12.1).1
    rw [h0] at h1
    exact absurd h1 (by simp)
  have ha2 : facet_rep_a P c2 ≠ 0 := by
    intro h0
    have h1 : ‖facet_rep_a P c2‖ = 1 := (facet_rep_props P c2 hP h21.1).1
    rw [h0] at h1
    exact absurd h1 (by simp)
  have hd1 : facet_rep_a P c1 / u ≠ 0 := div_ne_zero ha1 hu
  have hd2 : facet_rep_a P c2 / u ≠ 0 := div_ne_zero ha2 hu
  -- equal arguments ⟹ positive-real multiple of each other
  have hkey : ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
        * (facet_rep_a P c1 / u) = facet_rep_a P c2 / u := by
      exact_mod_cast (Complex.arg_eq_arg_iff hd1 hd2).mp harg
  have hpos : 0 < ‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ :=
    div_pos (norm_pos_iff.mpr hd2) (norm_pos_iff.mpr hd1)
  -- cancel `/ u`
  have hcancel : ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
      * facet_rep_a P c1 = facet_rep_a P c2 := by
    calc ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
        * facet_rep_a P c1 = ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
            * (facet_rep_a P c1 / u) * u := by
          rw [mul_assoc, div_mul_cancel₀ _ hu]
      _ = (facet_rep_a P c2 / u) * u := by rw [hkey]
      _ = facet_rep_a P c2 := by
          rw [div_mul_cancel₀ _ hu]
  refine facet_rep_a_uniq P c1 c2 r hP h12.1 h21.1 hr hrad
    ⟨(‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖)⁻¹, inv_pos.mpr hpos, ?_⟩
  have htne : ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast ne_of_gt hpos
  rw [Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ htne]
  exact hcancel

/-- HOL `poly_sort_trans` (counting_spheres.hl:715). GIANT. -/
theorem poly_sort_trans (P : Set ℂ) (u : ℂ) (c1 c2 c3 : Set ℂ) (r : ℝ)
    (hP : polyhedronC P) (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (hu : u ≠ 0) (h12 : poly_sort_fn P u c1 c2) (h23 : poly_sort_fn P u c2 c3) :
    poly_sort_fn P u c1 c3 := ⟨h12.1, h23.2.1, le_trans h12.2.2 h23.2.2⟩

/-- SF22/SF27 linkage kit: the principal-argument map is still injective on
the facet set of a polyhedron (equal `Complex.arg`s make the facet normals
positive-real multiples by `Complex.arg_eq_arg_iff`; both are unit vectors,
so the multiplier is 1; then `facet_rep_uniq_c`).  Extracted from the
pre-SF27 `POLY_SORT_LEMMA` proof so the `Complex.arg`-ordered `POLY_SORT`/
`POLY_SORT_BIJ` keep standing proofs beside the `holArg`-cyclic
`poly_sort_fn` kit. -/
private theorem p22_facet_arg_injOn (P : Set ℂ) (u : ℂ) (s : Set (Set ℂ))
    (hs : s = {c : Set ℂ | facetOfC c P}) (hP : polyhedronC P) (hu : u ≠ 0) :
    Set.InjOn (fun c : Set ℂ => Complex.arg (facet_rep_a P c / u)) s := by
  intro c1 hc1 c2 hc2 harg
  have hf1 : facetOfC c1 P := by
    have h1 : c1 ∈ s := hc1
    rw [hs] at h1
    exact h1
  have hf2 : facetOfC c2 P := by
    have h1 : c2 ∈ s := hc2
    rw [hs] at h1
    exact h1
  have hn1 : ‖facet_rep_a P c1‖ = 1 := (facet_rep_props P c1 hP hf1).1
  have hn2 : ‖facet_rep_a P c2‖ = 1 := (facet_rep_props P c2 hP hf2).1
  have ha1 : facet_rep_a P c1 ≠ 0 := by
    intro h0
    rw [h0] at hn1
    exact absurd hn1 (by simp)
  have ha2 : facet_rep_a P c2 ≠ 0 := by
    intro h0
    rw [h0] at hn2
    exact absurd hn2 (by simp)
  have hd1 : facet_rep_a P c1 / u ≠ 0 := div_ne_zero ha1 hu
  have hd2 : facet_rep_a P c2 / u ≠ 0 := div_ne_zero ha2 hu
  have hkey : ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
      * (facet_rep_a P c1 / u) = facet_rep_a P c2 / u := by
    exact_mod_cast (Complex.arg_eq_arg_iff hd1 hd2).mp harg
  have hcancel : ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
      * facet_rep_a P c1 = facet_rep_a P c2 := by
    calc ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
        * facet_rep_a P c1 = ((‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ : ℝ) : ℂ)
            * (facet_rep_a P c1 / u) * u := by
          rw [mul_assoc, div_mul_cancel₀ _ hu]
      _ = (facet_rep_a P c2 / u) * u := by rw [hkey]
      _ = facet_rep_a P c2 := by
          rw [div_mul_cancel₀ _ hu]
  set k : ℝ := ‖facet_rep_a P c2 / u‖ / ‖facet_rep_a P c1 / u‖ with hkdef
  have hkpos : 0 < k := div_pos (norm_pos_iff.mpr hd2) (norm_pos_iff.mpr hd1)
  -- unit norms force the positive multiplier to be 1
  have hnorm : ‖facet_rep_a P c2‖ = ‖((k : ℝ) : ℂ)‖ * ‖facet_rep_a P c1‖ := by
    rw [← hcancel, norm_mul]
  rw [hn2, hn1, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hk : k = 1 := by
    rw [← abs_of_pos hkpos]
    exact hnorm.symm
  rw [hk, Complex.ofReal_one, one_mul] at hcancel
  exact facet_rep_uniq_c P c1 c2 hP hf1 hf2 hcancel

/-! ## TOPOLOGICAL_SORT ℂ 版：有限集上单射实值函数的严格递增枚举 -/

/-- HOL `TOPOLOGICAL_SORT` 直译（counting_spheres.hl 的 `poly_sort` 族共用）：
有限集上的单射实值函数可排成严格递增枚举。 -/
private theorem p22_enum_sorted {α : Type*} [Nonempty α] {g : α → ℝ} {s : Set α}
    {n : ℕ} (hs : s.Finite) (hcard : s.ncard = n)
    (hinj : Set.InjOn g s) :
    ∃ f : ℕ → α, s = f '' Set.Icc 1 n ∧
      ∀ j k : ℕ, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k → g (f j) < g (f k) := by
  classical
  haveI : Finite ↥s := hs
  haveI : Fintype ↥s := Fintype.ofFinite _
  set t : Finset ↥s := Finset.univ with htdef
  set vals : Finset ℝ := t.image (fun c : ↥s => g c) with hvdef
  have hvcard : vals.card = n := by
    rw [hvdef, htdef, Finset.card_image_of_injOn]
    · rw [Finset.card_univ, Set.fintypeCard_eq_ncard]
      exact hcard
    · intro a ha b hab habc
      exact Subtype.ext (hinj a.prop b.prop habc)
  set e := vals.orderIsoOfFin hvcard with hedef
  have hidx : ∀ k : ℕ, 1 ≤ k → k ≤ n → k - 1 < n := by
    intro k hk1 hkn
    omega
  set w : ℕ → ℝ := fun k =>
    if h : 1 ≤ k ∧ k ≤ n then ((e ⟨k - 1, hidx k h.1 h.2⟩ : ↥vals) : ℝ) else 0 with hwdef
  set f : ℕ → α := fun k =>
    if h : ∃ c ∈ s, g c = w k then Classical.choose h else Classical.arbitrary α with hfdef
  have hwval : ∀ k : ℕ, 1 ≤ k → k ≤ n → w k ∈ (vals : Set ℝ) := by
    intro k hk1 hkn
    simp only [hwdef]
    rw [dif_pos ⟨hk1, hkn⟩]
    exact (e ⟨k - 1, hidx k hk1 hkn⟩).2
  have hwlt : ∀ j k : ℕ, 1 ≤ j → j < k → k ≤ n → w j < w k := by
    intro j k hj1 hjk hkn
    simp only [hwdef]
    rw [dif_pos ⟨hj1, le_trans (le_of_lt hjk) hkn⟩, dif_pos ⟨hj1.trans (le_of_lt hjk), hkn⟩]
    have hilt : (⟨j - 1, hidx j hj1 (le_trans (le_of_lt hjk) hkn)⟩ : Fin n)
        < (⟨k - 1, hidx k (hj1.trans (le_of_lt hjk)) hkn⟩ : Fin n) := by
      have hidxj : ((⟨j - 1, hidx j hj1 (le_trans (le_of_lt hjk) hkn)⟩ : Fin n) : ℕ) = j - 1 := rfl
      have hidxk : ((⟨k - 1, hidx k (hj1.trans (le_of_lt hjk)) hkn⟩ : Fin n) : ℕ) = k - 1 := rfl
      rw [Fin.lt_def, hidxj, hidxk]
      exact Nat.sub_lt_sub_right hj1 hjk
    have hle : ((e ⟨j - 1, hidx j hj1 (le_trans (le_of_lt hjk) hkn)⟩ : ↥vals) : ℝ)
        ≤ ((e ⟨k - 1, hidx k (hj1.trans (le_of_lt hjk)) hkn⟩ : ↥vals) : ℝ) := by
      rw [Subtype.coe_le_coe]
      exact e.map_rel_iff.2 hilt.le
    have hne : ((e ⟨j - 1, hidx j hj1 (le_trans (le_of_lt hjk) hkn)⟩ : ↥vals) : ℝ)
        ≠ ((e ⟨k - 1, hidx k (hj1.trans (le_of_lt hjk)) hkn⟩ : ↥vals) : ℝ) := by
      intro hcc
      have hfe : (⟨j - 1, hidx j hj1 (le_trans (le_of_lt hjk) hkn)⟩ : Fin n)
          = (⟨k - 1, hidx k (hj1.trans (le_of_lt hjk)) hkn⟩ : Fin n) :=
        e.injective (Subtype.coe_injective hcc)
      have hveq : j - 1 = k - 1 := congrArg Fin.val hfe
      have hlt2 : j - 1 < k - 1 := Nat.sub_lt_sub_right hj1 hjk
      rw [hveq] at hlt2
      exact lt_irrefl _ hlt2
    exact lt_of_le_of_ne hle hne
  have hfval : ∀ k : ℕ, 1 ≤ k → k ≤ n → g (f k) = w k ∧ f k ∈ s := by
    intro k hk1 hkn
    have hwmem := hwval k hk1 hkn
    have hv : w k ∈ g '' s := by
      rw [hvdef, htdef, SetLike.mem_coe, Finset.mem_image] at hwmem
      obtain ⟨a, -, hga⟩ := hwmem
      exact ⟨a, a.prop, hga⟩
    obtain ⟨c, hcs, hgc⟩ := hv
    have hex : ∃ c ∈ s, g c = w k := ⟨c, hcs, hgc⟩
    simp only [hfdef]
    rw [dif_pos hex]
    exact ⟨(Classical.choose_spec hex).2, (Classical.choose_spec hex).1⟩
  refine ⟨f, ?_, ?_⟩
  · refine Set.ext fun c => ?_
    constructor
    · intro hcs
      have hgmem : g c ∈ (vals : Set ℝ) := by
        rw [hvdef, htdef, SetLike.mem_coe, Finset.mem_image]
        exact ⟨⟨c, hcs⟩, Finset.mem_univ _, rfl⟩
      set i := e.symm ⟨g c, hgmem⟩ with hidef
      have hil : i.val < n := i.isLt
      have heq : ((e i : ↥vals) : ℝ) = g c := by
        rw [hidef]
        exact congrArg Subtype.val (OrderIso.apply_symm_apply e ⟨g c, hgmem⟩)
      have hwval1 : w (i.val + 1) = g c := by
        simp only [hwdef]
        rw [dif_pos (by omega : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n)]
        have hfin : (⟨i.val + 1 - 1, hidx (i.val + 1) (by omega) (by omega)⟩ : Fin n) = i := by
          refine Fin.ext ?_
          show i.val + 1 - 1 = i.val
          omega
        rw [hfin]
        exact heq
      have hfval1 : g (f (i.val + 1)) = g c := by
        have hv1 := hfval (i.val + 1) (by omega) (by omega)
        rw [hv1.1]
        exact hwval1
      refine ⟨i.val + 1, ⟨by omega, by omega⟩, ?_⟩
      have hex : ∃ c' ∈ s, g c' = w (i.val + 1) := ⟨c, hcs, hwval1.symm⟩
      simp only [hfdef]
      rw [dif_pos hex]
      have hfeq : g (Classical.choose hex) = g c := by
        rw [(Classical.choose_spec hex).2]
        exact hwval1
      exact hinj (Classical.choose_spec hex).1 hcs hfeq
    · rintro ⟨k, hk, rfl⟩
      exact (hfval k hk.1 hk.2).2
  · intro j k hj hk hjk
    rw [(hfval j hj.1 hj.2).1, (hfval k hk.1 hk.2).1]
    exact hwlt j k hj.1 hjk hk.2

/-- HOL `POLY_SORT_LEMMA` (counting_spheres.hl:729). Filled (EXPLICIT kit
wave): the argument map is injective on the facet set (`poly_sort_antisym`);
`p22_enum_sorted` (TOPOLOGICAL_SORT) produces the increasing enumeration.
SF27 linkage: with `poly_sort_fn` stated over `holArg` the enumeration is
built over the `holArg` map (injective on facets by `poly_sort_antisym`), so
the conclusion is the holArg-cyclic order statement. -/
theorem POLY_SORT_LEMMA (P : Set ℂ) (n : ℕ) (s : Set (Set ℂ)) (r : ℝ) (u : ℂ)
    (hs : s = {c : Set ℂ | facetOfC c P}) (hP : polyhedronC P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) (hu : u ≠ 0)
    (hsize : s.Finite ∧ s.ncard = n) :
    ∃ f : ℕ → Set ℂ, s = f '' Set.Icc 1 n ∧ ∀ j k : ℕ, j ∈ Set.Icc 1 n →
      k ∈ Set.Icc 1 n → j < k → ¬ poly_sort_fn P u (f k) (f j) := by
  have hinj : Set.InjOn (fun c : Set ℂ => holArg (facet_rep_a P c / u)) s := by
    intro c1 hc1 c2 hc2 harg
    have hf1 : facetOfC c1 P := by
      have h1 : c1 ∈ s := hc1
      rw [hs] at h1
      exact h1
    have hf2 : facetOfC c2 P := by
      have h1 : c2 ∈ s := hc2
      rw [hs] at h1
      exact h1
    exact poly_sort_antisym P u c1 c2 r hP hr hrad
      ⟨hf1, hf2, le_of_eq harg⟩ ⟨hf2, hf1, le_of_eq harg.symm⟩ hu
  obtain ⟨f, hfim, hfmono⟩ := p22_enum_sorted (α := Set ℂ) hsize.1 hsize.2 hinj
  refine ⟨f, hfim, ?_⟩
  intro j k hj hk hjk hcon
  exact absurd hcon.2.2 (not_le.2 (hfmono j k hj hk hjk))

/-- HOL `POLY_SORT` (counting_spheres.hl:746). Filled (EXPLICIT kit wave).
SF27 linkage: `poly_sort_fn` is now stated over `holArg` (the `[0, 2π)`
cyclic order), which orders facets differently from the principal-value
`Complex.arg` order of THIS conclusion, so `POLY_SORT_LEMMA` (holArg twin)
can no longer feed it; instead the enumeration is built directly over the
`Complex.arg` map, injective on facets by `p22_facet_arg_injOn`. -/
theorem POLY_SORT (P : Set ℂ) (n : ℕ) (s : Set (Set ℂ)) (r : ℝ) (u : ℂ)
    (hs : s = {c : Set ℂ | facetOfC c P}) (hP : polyhedronC P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) (hu : u ≠ 0)
    (hsize : s.Finite ∧ s.ncard = n) :
    ∃ f : ℕ → Set ℂ, s = f '' Set.Icc 1 n ∧ ∀ j k : ℕ, j ∈ Set.Icc 1 n →
      k ∈ Set.Icc 1 n → j < k →
      Complex.arg (facet_rep_a P (f j) / u) <
        Complex.arg (facet_rep_a P (f k) / u) := by
  have hinj := p22_facet_arg_injOn P u s hs hP hu
  obtain ⟨f, hfim, hfmono⟩ := p22_enum_sorted (α := Set ℂ) hsize.1 hsize.2 hinj
  exact ⟨f, hfim, hfmono⟩

/-- HOL `POLY_SORT_BIJ` (counting_spheres.hl:795). Filled (EXPLICIT kit wave).
SF27 linkage check: consumes only `POLY_SORT`'s (unchanged, still proved)
statement; proof unchanged. -/
theorem POLY_SORT_BIJ (P : Set ℂ) (n : ℕ) (s : Set (Set ℂ)) (r : ℝ) (u : ℂ)
    (hs : s = {c : Set ℂ | facetOfC c P}) (hP : polyhedronC P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) (hu : u ≠ 0)
    (hsize : s.Finite ∧ s.ncard = n) :
    ∃ f : ℕ → Set ℂ, s = f '' Set.Icc 1 n ∧ Set.BijOn f (Set.Icc 1 n) s ∧
      ∀ j k : ℕ, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k →
      Complex.arg (facet_rep_a P (f j) / u) <
        Complex.arg (facet_rep_a P (f k) / u) := by
  obtain ⟨f, hfim, hfstrict⟩ := POLY_SORT P n s r u hs hP hr hrad hu hsize
  have hfmem : ∀ k ∈ Set.Icc 1 n, f k ∈ s := by
    intro k hk
    have h1 : f k ∈ f '' Set.Icc 1 n := ⟨k, hk, rfl⟩
    rw [← hfim] at h1
    exact h1
  refine ⟨f, hfim, ⟨?_, ?_, ?_⟩, hfstrict⟩
  · intro k hk
    exact hfmem k hk
  · intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt := hfstrict a b ha hb h
      rw [hab] at hlt
      exact lt_irrefl _ hlt
    · have hlt := hfstrict b a hb ha h
      rw [hab.symm] at hlt
      exact lt_irrefl _ hlt
  · intro c hc
    have h1 : c ∈ f '' Set.Icc 1 n := by rw [← hfim]; exact hc
    obtain ⟨k, hk, rfl⟩ := h1
    exact ⟨k, hk, rfl⟩

/-- HOL `facet_rep_nz` (counting_spheres.hl:817). -/
theorem facet_rep_nz (P c : Set ℂ) (hP : polyhedronC P) (hc : facetOfC c P) :
    facet_rep_a P c ≠ 0 := by
  have h := facet_rep_props P c hP hc
  intro h0
  rw [h0] at h
  exact absurd h.1 (by simp)


/-! ## SF30 bisector refill kit (branch-safe `holArg` linkage, 2026-10-08)

`bisector_point_exists` is refilled WITHOUT any `arg`-order to `holArg`-order
transfer: `holArg` is not monotone in `Complex.arg` (the `(-π, 0)` branch maps
reversely onto `(π, 2π)`, so only injectivity holds).  Instead, the refill
consumes the minimality hypothesis directly as a `holArg` inequality and only
touches `holArg` through the exact polar representation `p22_holArg_cos_sin`
(valid on both branches), with angle uniqueness from `p22_cos_sin_eq`. -/

/-- SF30 kit: real part of the unit ray `cos ψ + I * sin ψ`. -/
private theorem p22_cosI_sin_re (ψ : ℝ) :
    (Real.cos ψ + Complex.I * Real.sin ψ).re = Real.cos ψ := by
  rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]

/-- SF30 kit: imaginary part of the unit ray `cos ψ + I * sin ψ`. -/
private theorem p22_cosI_sin_im (ψ : ℝ) :
    (Real.cos ψ + Complex.I * Real.sin ψ).im = Real.sin ψ := by
  rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, Complex.ofReal_re, one_mul, zero_add, zero_add]

/-- SF30 kit: real part of the unit ray times a vector. -/
private theorem p22_cosI_sin_mul_re (ψ : ℝ) (w : ℂ) :
    ((Real.cos ψ + Complex.I * Real.sin ψ) * w).re
      = Real.cos ψ * w.re - Real.sin ψ * w.im := by
  rw [Complex.mul_re, p22_cosI_sin_re, p22_cosI_sin_im]

/-- SF30 kit: imaginary part of the unit ray times a vector. -/
private theorem p22_cosI_sin_mul_im (ψ : ℝ) (w : ℂ) :
    ((Real.cos ψ + Complex.I * Real.sin ψ) * w).im
      = Real.cos ψ * w.im + Real.sin ψ * w.re := by
  rw [Complex.mul_im, p22_cosI_sin_re, p22_cosI_sin_im]

/-- SF30 kit: `holArg` is nonnegative. -/
private theorem p22_holArg_nonneg (z : ℂ) : 0 ≤ holArg z := by
  rw [show holArg z =
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi from rfl]
  split
  · assumption
  · rename_i h
    have h1 : Complex.arg z < 0 := not_le.mp h
    have h2 := Complex.neg_pi_lt_arg z
    linarith

/-- SF30 kit: `holArg` is below `2π`. -/
private theorem p22_holArg_lt_two_pi (z : ℂ) : holArg z < 2 * Real.pi := by
  rw [show holArg z =
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi from rfl]
  split
  · have h1 := Complex.arg_le_pi z
    have h2 : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith
  · rename_i h
    have h1 : Complex.arg z < 0 := not_le.mp h
    linarith

/-- SF30 kit: an angle in `[0, 2π)` is determined by its `cos` and `sin`. -/
private theorem p22_cos_sin_eq (θ θ' : ℝ) (h1 : 0 ≤ θ) (h2 : θ < 2 * Real.pi)
    (h1' : 0 ≤ θ') (h2' : θ' < 2 * Real.pi)
    (hc : Real.cos θ = Real.cos θ') (hs : Real.sin θ = Real.sin θ') : θ = θ' := by
  have hpy : Real.cos θ' * Real.cos θ' + Real.sin θ' * Real.sin θ' = 1 := by
    have h := Real.sin_sq_add_cos_sq θ'
    rw [pow_two, pow_two] at h
    linarith
  have hc1 : Real.cos (θ - θ') = 1 := by
    rw [Real.cos_sub, hc, hs]
    exact hpy
  have hb1 : -(2 * Real.pi) < θ - θ' := by linarith [h1, h2', Real.pi_pos]
  have hb2 : θ - θ' < 2 * Real.pi := by linarith [h2, h1', Real.pi_pos]
  have h0 := (Real.cos_eq_one_iff_of_lt_of_lt hb1 hb2).mp hc1
  linarith

/-- SF30 kit: the exact polar representation behind `holArg`, valid on both
branches of the lift — this is what makes every refill computation
branch-safe. -/
private theorem p22_holArg_cos_sin (z : ℂ) (hz : z ≠ 0) :
    ‖z‖ • (Real.cos (holArg z) + Complex.I * Real.sin (holArg z)) = z := by
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hkey : ∀ α : ℝ, α = Complex.arg z ∨ α = Complex.arg z + 2 * Real.pi →
      ‖z‖ * Real.cos α = z.re ∧ ‖z‖ * Real.sin α = z.im := by
    intro α hor
    rcases hor with hα | hα
    · constructor
      · rw [hα, Complex.cos_arg hz]
        field_simp
      · rw [hα, Complex.sin_arg z]
        field_simp
    · constructor
      · rw [hα, show Real.cos (Complex.arg z + 2 * Real.pi)
            = Real.cos (Complex.arg z) from Real.cos_periodic _, Complex.cos_arg hz]
        field_simp
      · rw [hα, show Real.sin (Complex.arg z + 2 * Real.pi)
            = Real.sin (Complex.arg z) from Real.sin_periodic _, Complex.sin_arg z]
        field_simp
  rcases le_or_gt 0 (Complex.arg z) with h | h
  · have h1 := hkey (holArg z) (Or.inl (if_pos h))
    refine Complex.ext ?_ ?_
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, p22_cosI_sin_re]
      exact h1.1
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, p22_cosI_sin_im]
      exact h1.2
  · have h1 := hkey (holArg z) (Or.inr (if_neg (not_le.mpr h)))
    refine Complex.ext ?_ ?_
    · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, p22_cosI_sin_re]
      exact h1.1
    · rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, p22_cosI_sin_im]
      exact h1.2

/-- HOL `bisector_point_exists` (counting_spheres.hl:825). GIANT.
SF30 statement-fix (same defect class as SF22/SF27, minesweep report §3): the
four `Complex.arg`s of the specification are lifted to `holArg` (range
`[0, 2π)`, the faithful HOL `Arg`).  Over the principal range `(-π, π]` the
`hpsi`/`hmin` data express a different facet configuration (the `(-π, 0) ↦
(π, 2π)` branch reversal), so the HOL proof is not portable to the frozen
statement; the statement is restated over `holArg`.
Refill (holArg non-monotonicity discipline): no step transfers an `arg` order
into a `holArg` order — `hmin` is consumed directly as a `holArg` inequality,
and `holArg` enters only through the exact representation
`z = ‖z‖ • (cos (holArg z) + I * sin (holArg z))` (`p22_holArg_cos_sin`,
branch-safe) with uniqueness `p22_cos_sin_eq`.  The `P v` arm applies
`POLYHEDRON_MEMBER` directly; the HOL proof routes it through `insert_v`,
whose core is exactly the per-facet `dot2` bound inlined here (so this refill
does not depend on the still-open `insert_v`). -/
theorem bisector_point_exists (P c c' : Set ℂ) (r : ℝ) :
    ∃ v : ℂ, ∀ psi : ℝ, polyhedronC P → facetOfC c P → facetOfC c' P → 0 < r →
      (∀ p : ℂ, ‖p‖ < r → p ∈ P) →
      psi = holArg (facet_rep_a P c' / facet_rep_a P c) / 2 →
      (∀ c'' : Set ℂ, facetOfC c'' P →
        holArg (facet_rep_a P c'' / facet_rep_a P c) < 2 * psi → c'' = c) →
      psi < Real.pi / 2 → c' ≠ c →
      v ∈ P ∧ ‖v‖ = r / Real.cos psi ∧
      holArg (v / facet_rep_a P c) = psi ∧
      holArg (facet_rep_a P c' / v) = psi := by
  set a : ℂ := facet_rep_a P c with hac
  set a' : ℂ := facet_rep_a P c' with hac'
  refine ⟨(r / Real.cos (holArg (a' / a) / 2)) •
      ((Real.cos (holArg (a' / a) / 2) + Complex.I * Real.sin (holArg (a' / a) / 2)) * a),
    ?_⟩
  intro psi hP hc hc' hr hrad hpsi hmin hlt hne
  obtain rfl : psi = holArg (a' / a) / 2 := hpsi
  set psi : ℝ := holArg (a' / a) / 2 with hpsidef
  -- facet representation facts
  have hprc := facet_rep_props P c hP hc
  have hprc' := facet_rep_props P c' hP hc'
  have hn1 : ‖a‖ = 1 := hprc.1
  have hn1' : ‖a'‖ = 1 := hprc'.1
  have hac0 : a ≠ 0 := by
    intro h0
    rw [h0] at hn1
    exact absurd hn1 (by simp)
  have hac0' : a' ≠ 0 := by
    intro h0
    rw [h0] at hn1'
    exact absurd hn1' (by simp)
  -- angle bookkeeping
  have hnn : 0 ≤ psi := div_nonneg (p22_holArg_nonneg _) (by norm_num)
  have hlt2pi : psi < 2 * Real.pi := by linarith [hlt, Real.pi_pos]
  have hcos : 0 < Real.cos psi :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hnn, Real.pi_pos], hlt⟩
  set t : ℝ := r / Real.cos psi with htdef
  set u : ℂ := Real.cos psi + Complex.I * Real.sin psi with hudef
  have ht0 : 0 < t := div_pos hr hcos
  have htnz : t ≠ 0 := ne_of_gt ht0
  have htc : (t : ℂ) ≠ 0 := by simpa using htnz
  have hu1 : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hudef, p22_cosI_sin_re, p22_cosI_sin_im]
      have h := Real.sin_sq_add_cos_sq psi
      rw [pow_two, pow_two] at h
      linarith
    have hnn2 : 0 ≤ ‖u‖ := norm_nonneg _
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact h1
    · exact absurd h1 (by linarith)
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu1]; norm_num)
  -- the witness point and its norm
  set v : ℂ := t • (u * a) with hvdef
  have hvt : ‖v‖ = t := by
    rw [hvdef, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, norm_mul, hu1, hn1]
    norm_num
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hvt
    exact absurd hvt.symm (ne_of_gt ht0)
  -- polar form of a'/a and the double-angle square
  have hzu : ‖a' / a‖ = 1 := by
    rw [norm_div, hn1', hn1]
    norm_num
  have hzne : a' / a ≠ 0 := div_ne_zero hac0' hac0
  have hzrep := p22_holArg_cos_sin (a' / a) hzne
  rw [hzu, one_smul] at hzrep
  have h2psi : holArg (a' / a) = 2 * psi := by rw [hpsidef]; ring
  rw [h2psi] at hzrep
  have hu2 : u * u = Real.cos (2 * psi) + Complex.I * Real.sin (2 * psi) := by
    refine Complex.ext ?_ ?_
    · rw [p22_cosI_sin_re, hudef, Complex.mul_re, p22_cosI_sin_re, p22_cosI_sin_im,
        Real.cos_two_mul']
      ring
    · rw [p22_cosI_sin_im, hudef, Complex.mul_im, p22_cosI_sin_re, p22_cosI_sin_im,
        Real.sin_two_mul]
      ring
  have hzsq : a' / a = u * u := by rw [hu2]; exact hzrep.symm
  -- (1) `holArg (v / a) = psi`: v / a lies on the positive psi ray
  have hva : v / a = t • u := by
    rw [hvdef, Complex.real_smul, mul_div_assoc, mul_comm u a,
      mul_div_cancel_left₀ u hac0, ← Complex.real_smul]
  have hvna : ‖v / a‖ = t := by
    rw [hva, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu1]
    norm_num
  have hre1 : (v / a).re = t * Real.cos psi := by
    have h1 := congrArg Complex.re hva
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hudef, p22_cosI_sin_re] at h1
    exact h1
  have him1 : (v / a).im = t * Real.sin psi := by
    have h1 := congrArg Complex.im hva
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, hudef, p22_cosI_sin_im] at h1
    exact h1
  have hArg1 : holArg (v / a) = psi := by
    have hdva : v / a ≠ 0 := div_ne_zero hv0 hac0
    have hrep := p22_holArg_cos_sin (v / a) hdva
    have hr1 := congrArg Complex.re hrep
    have hi1 := congrArg Complex.im hrep
    rw [hvna, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre1] at hr1
    rw [hvna, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, him1] at hi1
    have hc1 : Real.cos (holArg (v / a)) = Real.cos psi := by
      have h := mul_left_cancel₀ htnz hr1
      rw [p22_cosI_sin_re] at h
      exact h
    have hs1 : Real.sin (holArg (v / a)) = Real.sin psi := by
      have h := mul_left_cancel₀ htnz hi1
      rw [p22_cosI_sin_im] at h
      exact h
    exact p22_cos_sin_eq _ _ (p22_holArg_nonneg _) (p22_holArg_lt_two_pi _) hnn hlt2pi hc1 hs1
  -- (2) `holArg (a' / v) = psi`: a' / v is the reciprocal-scaled psi ray
  have hmul : (t : ℂ) * (a' / v) = u := by
    have hv' : v = (t : ℂ) * (u * a) := by rw [hvdef, Complex.real_smul]
    rw [hv', mul_div_assoc' _ _ _, mul_div_mul_left _ _ htc]
    rw [show a' / (u * a) = (a' / a) / u from by field_simp]
    rw [hzsq, mul_div_cancel_left₀ u hu0]
  have hvna' : ‖a' / v‖ * t = 1 := by
    have h1 := congrArg norm hmul
    rw [norm_mul, hu1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at h1
    calc ‖a' / v‖ * t = t * ‖a' / v‖ := mul_comm _ _
      _ = 1 := h1
  have hre2 : (a' / v).re * t = Real.cos psi := by
    have h1 := congrArg Complex.re hmul
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hudef, p22_cosI_sin_re, mul_comm t (a' / v).re] at h1
    exact h1
  have him2 : (a' / v).im * t = Real.sin psi := by
    have h1 := congrArg Complex.im hmul
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      hudef, p22_cosI_sin_im, mul_comm t (a' / v).im] at h1
    exact h1
  have hArg2 : holArg (a' / v) = psi := by
    have hdv : a' / v ≠ 0 := div_ne_zero hac0' hv0
    have hrep := p22_holArg_cos_sin (a' / v) hdv
    have hr2 := congrArg Complex.re hrep
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hr2
    have hi2 := congrArg Complex.im hrep
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] at hi2
    -- hr2 : ‖a'/v‖ * Real.cos (holArg (a'/v)) = (a'/v).re
    have hr3 : Real.cos (holArg (a' / v)) = Real.cos psi := by
      have h3 := congrArg (fun r : ℝ => r * t) hr2
      rw [mul_right_comm, hvna', one_mul, hre2, p22_cosI_sin_re] at h3
      exact h3
    have hi3 : Real.sin (holArg (a' / v)) = Real.sin psi := by
      have h3 := congrArg (fun r : ℝ => r * t) hi2
      rw [mul_right_comm, hvna', one_mul, him2, p22_cosI_sin_im] at h3
      exact h3
    exact p22_cos_sin_eq _ _ (p22_holArg_nonneg _) (p22_holArg_lt_two_pi _) hnn hlt2pi hr3 hi3
  refine ⟨?_, hvt.trans htdef, hArg1, hArg2⟩
  -- (3) `v ∈ P`: POLYHEDRON_MEMBER with the per-facet dot2 bound
  -- (the core of HOL `insert_v`, inlined here)
  refine POLYHEDRON_MEMBER P r v hP hr hrad fun c'' hc'' => ?_
  have hpr2 := facet_rep_props P c'' hP hc''
  have hb2 : r ≤ facet_rep_b P c'' := hpr2.2.1 r hr hrad
  set a2 : ℂ := facet_rep_a P c'' with ha2def
  have hn2 : ‖a2‖ = 1 := hpr2.1
  have ha20 : a2 ≠ 0 := by
    intro h0
    rw [h0] at hn2
    exact absurd hn2 (by simp)
  set z : ℂ := a2 / a with hzdef
  have hz1 : ‖z‖ = 1 := by
    rw [hzdef, norm_div, hn2, hn1]
    norm_num
  have hz0 : z ≠ 0 := div_ne_zero ha20 hac0
  have hzrep := p22_holArg_cos_sin z hz0
  rw [hz1, one_smul] at hzrep
  have hzre : z.re = Real.cos (holArg z) := by
    have h := congrArg Complex.re hzrep
    rw [p22_cosI_sin_re] at h
    exact h.symm
  have hzim : z.im = Real.sin (holArg z) := by
    have h := congrArg Complex.im hzrep
    rw [p22_cosI_sin_im] at h
    exact h.symm
  have hns1 : Complex.normSq a = 1 := by rw [← Complex.sq_norm, hn1]; norm_num
  have hdiv_re : z.re = a2.re * a.re + a2.im * a.im := by
    rw [hzdef, Complex.div_re, hns1]
    simp
  have hdiv_im : z.im = a2.im * a.re - a2.re * a.im := by
    rw [hzdef, Complex.div_im, hns1]
    simp
  have hure : (u * a).re = Real.cos psi * a.re - Real.sin psi * a.im :=
    p22_cosI_sin_mul_re psi a
  have huim : (u * a).im = Real.cos psi * a.im + Real.sin psi * a.re :=
    p22_cosI_sin_mul_im psi a
  have hdot : dot2 a2 v = t * Real.cos (holArg z - psi) := by
    calc dot2 a2 v
        = t * dot2 a2 (u * a) := by rw [hvdef]; exact p22_dot2_smul_right _ _ _
      _ = t * (a2.re * (u * a).re + a2.im * (u * a).im) := by rw [dot2_expand]
      _ = t * (Real.cos psi * (a2.re * a.re + a2.im * a.im)
            + Real.sin psi * (a2.im * a.re - a2.re * a.im)) := by
          rw [hure, huim]
          ring
      _ = t * Real.cos (holArg z - psi) := by
          rw [← hdiv_re, ← hdiv_im, hzre, hzim, Real.cos_sub]
          ring
  rcases eq_or_ne c'' c with heq2 | hne2
  · -- the reference facet: z = a / a = 1, angle 0
    have ha2a : a2 = a := by
      rw [ha2def, heq2]
    have hz1' : z = 1 := by
      rw [hzdef, ha2a, div_self hac0]
    have hhol1 : holArg z = 0 := by
      rw [hz1']
      rw [show holArg (1 : ℂ) =
          if 0 ≤ Complex.arg (1 : ℂ) then Complex.arg (1 : ℂ)
            else Complex.arg (1 : ℂ) + 2 * Real.pi from rfl]
      rw [Complex.arg_one]
      simp
    rw [hdot, hhol1, show (0 : ℝ) - psi = -psi from by ring, Real.cos_neg, htdef,
      div_mul_cancel₀ r (ne_of_gt hcos)]
    exact hb2
  · -- c'' ≠ c: the minimality hypothesis pins holArg z ≥ 2ψ, then eus_cos
    have hge : 2 * psi ≤ holArg z := by
      rcases lt_or_ge (holArg z) (2 * psi) with h | h
      · exact absurd (hmin c'' hc'' h) hne2
      · exact h
    rw [hdot]
    refine le_trans (mul_le_mul_of_nonneg_left
      (eus_cos (holArg z - psi) psi hnn (by linarith)
        (by linarith [p22_holArg_lt_two_pi z])) (le_of_lt ht0)) ?_
    rw [htdef, div_mul_cancel₀ r (ne_of_gt hcos)]
    exact hb2

/-- HOL `bisector_point` (new_specification, counting_spheres.hl:943).
SF30 linkage: the underlying existence theorem is now stated over `holArg`
(range `[0, 2π)`, the faithful HOL `Arg`); the chosen point is unchanged in
kind. -/
noncomputable def bisector_point (P c c' : Set ℂ) (r : ℝ) : ℂ :=
  Classical.choose (bisector_point_exists P c c' r)

/-- Unfolding of the `bisector_point` specification.
SF30 linkage: the `Complex.arg`s are lifted to `holArg` along with
`bisector_point_exists`. -/
theorem bisector_point_props (P c c' : Set ℂ) (r : ℝ) (psi : ℝ)
    (hP : polyhedronC P) (hc : facetOfC c P) (hc' : facetOfC c' P) (hr : 0 < r)
    (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P)
    (hpsi : psi = holArg (facet_rep_a P c' / facet_rep_a P c) / 2)
    (hmin : ∀ c'' : Set ℂ, facetOfC c'' P →
      holArg (facet_rep_a P c'' / facet_rep_a P c) < 2 * psi → c'' = c)
    (hlt : psi < Real.pi / 2) (hne : c' ≠ c) :
    bisector_point P c c' r ∈ P ∧ ‖bisector_point P c c' r‖ = r / Real.cos psi ∧
      holArg (bisector_point P c c' r / facet_rep_a P c) = psi ∧
      holArg (facet_rep_a P c' / bisector_point P c c' r) = psi :=
  Classical.choose_spec (bisector_point_exists P c c' r)
    psi hP hc hc' hr hrad hpsi hmin hlt hne

/-- HOL `regular_spherical_polygon_area_asnFnhk` (counting_spheres.hl:945).
GIANT (relies on the Ysskqoy `asnFnhk` kit).  SF-103: the right-hand side is
`2 * asnFnhk h k 1 1 1 1` — HOL carries no outer `k` here, because `asnFnhk`
already multiplies by `k` (`sphere.hl:786-787`); contrast `…_797` below,
whose `asn` does not. -/
theorem regular_spherical_polygon_area_asnFnhk (h : ℝ) (k : ℕ) (hk : 3 ≤ k)
    (hh : 1 ≤ h ∧ h ≤ h0) :
    regularSphericalPolygonAreaP22
        (h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2) k =
      2 * Real.pi - 2 * asnFnhkP22 h k 1 1 1 1 := by
  -- 真化后本件是定义级等式（`4.0 = 4` 是唯一缺口）：两边展开到同一个 `asn`
  -- 项上，`regularSphericalPolygonAreaP22` 的 `max 0` 与 `asnFnhkP22` 的 `k *`
  -- 逐字对齐，`ring` 收口。`pa22-fanstub-scout` 的 `probe_easy.lean` 判 PROVABLE。
  have h4 : (4.0 : ℝ) = 4 := by norm_num
  simp only [regularSphericalPolygonAreaP22, asnFnhkP22, asnFnhk, asn, h4]
  ring

/-- HOL `regular_spherical_polygon_area_797` (counting_spheres.hl:955). -/
theorem regular_spherical_polygon_area_797 (k : ℕ) (hk : 3 ≤ k) :
    regularSphericalPolygonAreaP22 (Real.cos 0.797) k =
      2 * Real.pi - 2 * k * asn (Real.cos 0.797 * Real.sin (Real.pi / k)) := by
  unfold regularSphericalPolygonAreaP22
  congr 1

/-! ## UKBRPFE numeric kit (PA22c wave): Taylor/asin bounds for the
`regular_spherical_polygon_area` gap `2π - 2k·asn(cos 0.797·sin(π/k))`.
STATUS: fully consumed (PA22d wave): base `k = 3` (`p22_ukb_base3` /
`p22_ukb3`), `k ∈ {4..11}` finite cases (`p22_ukb_base4..11`) and `k ≥ 12`
directly (`p22_ukb_hi`, no derivative machinery needed); `UKBRPFE_explicit`
closed - no NEEDS left in this chain. -/

private theorem p22_pi_lb : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2

private theorem p22_pi_ub : Real.pi < 3.15 := Real.pi_lt_d2

/- ## sin high-order bound: alternating Taylor upper bound -/
/-- `cos t ≤ 1 - t²/2 + t⁴/24` for `0 ≤ t ≤ 4`. -/
private theorem p22_cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  rcases lt_or_eq_of_le ht with ht0 | rfl
  · have h2 := Real.cos_two_mul_eq_one_sub (t / 2)
    rw [show (2:ℝ) * (t / 2) = t from by ring] at h2
    have h16 : t ^ 2 ≤ 16 := by nlinarith
    have hage : 0 ≤ t / 2 - t ^ 3 / 48 := by
      have h316 : t ^ 3 ≤ 16 * t := by nlinarith [h16, ht]
      nlinarith
    have hsin : t / 2 - t ^ 3 / 48 ≤ Real.sin (t / 2) := by
      have h3 := Real.sin_gt_sub_cube (x := t / 2) (by linarith)
      have hrw : (t / 2) ^ 3 / 6 = t ^ 3 / 48 := by ring
      rw [hrw] at h3
      linarith
    have hspos : 0 ≤ Real.sin (t / 2) := by linarith
    have hss : 0 ≤ Real.sin (t / 2) + (t / 2 - t ^ 3 / 48) := by linarith
    have hsa : 0 ≤ Real.sin (t / 2) - (t / 2 - t ^ 3 / 48) := by linarith
    have hsq : (t / 2 - t ^ 3 / 48) ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      nlinarith [hss, hsa]
    have hexpl : 2 * (t / 2 - t ^ 3 / 48) ^ 2
        = t ^ 2 / 2 - t ^ 4 / 24 + t ^ 6 / 1152 := by ring
    have ht6 : (0:ℝ) ≤ t ^ 6 := by positivity
    have h2a : t ^ 2 / 2 - t ^ 4 / 24 ≤ 2 * (t / 2 - t ^ 3 / 48) ^ 2 := by
      rw [hexpl]; linarith
    rw [h2]
    linarith [hsq, h2a]
  · norm_num [Real.cos_zero]

/-- `sin y ≤ y - y³/6 + y⁵/120` for `0 ≤ y ≤ 4` (alternating Taylor upper bound). -/
private theorem p22_sin_le_taylor5 {y : ℝ} (hy : 0 ≤ y) (hy4 : y ≤ 4) :
    Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := by
  set h : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t with hh
  have hf : (fun r : ℝ => r - r ^ 3 / 6 + r ^ 5 / 120 - Real.sin r)
      = fun r => (r + ((-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5)) - Real.sin r := by
    funext r; ring
  have hd : ∀ t : ℝ, deriv h t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
    intro t
    rw [hh, hf]
    have dF : DifferentiableAt ℝ
        (fun r : ℝ => r + ((-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5)) t := by
      fun_prop
    have hrest : deriv
        (fun r : ℝ => (r + ((-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5)) - Real.sin r) t
        = deriv (fun r : ℝ => r + ((-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5)) t
          - deriv Real.sin t :=
      deriv_fun_sub dF (Real.differentiable_sin t)
    have hid1 : deriv (fun r : ℝ => r) t = 1 := by simp [deriv_id'']
    have d1 : DifferentiableAt ℝ (fun r : ℝ => r) t := by fun_prop
    have d23 : DifferentiableAt ℝ (fun r : ℝ => (-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5) t := by
      fun_prop
    have d3 : DifferentiableAt ℝ (fun r : ℝ => (-1 / 6) * r ^ 3) t := by fun_prop
    have d4 : DifferentiableAt ℝ (fun r : ℝ => (1 / 120) * r ^ 5) t := by fun_prop
    have hadd1 : deriv (fun r : ℝ => r + ((-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5)) t
        = deriv (fun r : ℝ => r) t
          + deriv (fun r : ℝ => (-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5) t :=
      deriv_fun_add d1 d23
    have hadd2 : deriv (fun r : ℝ => (-1 / 6) * r ^ 3 + (1 / 120) * r ^ 5) t
        = deriv (fun r : ℝ => (-1 / 6) * r ^ 3) t
          + deriv (fun r : ℝ => (1 / 120) * r ^ 5) t :=
      deriv_fun_add d3 d4
    have hcm1 : deriv (fun r : ℝ => (-1 / 6) * r ^ 3) t
        = (-1 / 6) * deriv (fun r : ℝ => r ^ 3) t :=
      congrFun (deriv_const_mul_field' (-1 / 6)) t
    have hcm2 : deriv (fun r : ℝ => (1 / 120) * r ^ 5) t
        = (1 / 120) * deriv (fun r : ℝ => r ^ 5) t :=
      congrFun (deriv_const_mul_field' (1 / 120)) t
    have hp3 : deriv (fun r : ℝ => r ^ 3) t = 3 * t ^ 2 := deriv_pow_field (n := 3) (x := t)
    have hp5 : deriv (fun r : ℝ => r ^ 5) t = 5 * t ^ 4 := deriv_pow_field (n := 5) (x := t)
    have hsin1 : deriv Real.sin t = Real.cos t :=
      (Real.hasDerivAt_sin t).deriv
    rw [hrest, hadd1, hadd2, hid1, hcm1, hcm2, hp3, hp5, hsin1]
    ring
  have hdiff : Differentiable ℝ h := by fun_prop
  have key : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s := by
    intro s hs
    rcases le_or_gt s 4 with hle4 | hge4
    · have hc := p22_cos_le_taylor4 hs hle4
      linarith
    · have hs2pos : (0:ℝ) ≤ s ^ 2 := by nlinarith
      have hsub : 0 ≤ s ^ 2 - 12 := by nlinarith [hge4]
      have hs4 : (0:ℝ) ≤ s ^ 4 / 24 - s ^ 2 / 2 := by
        have he : s ^ 4 / 24 - s ^ 2 / 2 = s ^ 2 * (s ^ 2 - 12) / 24 := by ring
        rw [he]
        exact div_nonneg (mul_nonneg hs2pos hsub) (by norm_num)
      linarith [Real.cos_le_one s, hs4]
  have hge : ∀ t : ℝ, 0 ≤ deriv h t := by
    intro t
    rw [hd t]
    rcases le_or_gt t 0 with hneg | hnonneg
    · have h2 := hd (-t)
      rw [show (-t:ℝ) ^ 2 = t ^ 2 from by ring, show (-t:ℝ) ^ 4 = t ^ 4 from by ring,
        Real.cos_neg] at h2
      have hk := key (-t) (by linarith)
      rw [show (-t:ℝ) ^ 2 = t ^ 2 from by ring, show (-t:ℝ) ^ 4 = t ^ 4 from by ring,
        Real.cos_neg] at hk
      exact hk
    · exact key t (le_of_lt hnonneg)
  have hmono : Monotone h := monotone_of_deriv_nonneg hdiff hge
  have h0 : h 0 = 0 := by
    rw [hh]; norm_num [Real.sin_zero]
  have hle : h 0 ≤ h y := hmono (by nlinarith)
  rw [h0] at hle
  have hle2 : 0 ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - Real.sin y := hle
  linarith

/- ## cos 0.797 numeric window -/
/-- `cos 0.797 ≤ 0.6991`, via half angle + `sin_gt_sub_cube`. -/
private theorem p22_cc_le : Real.cos 0.797 ≤ 6991 / 10000 := by
  have h := Real.cos_two_mul_eq_one_sub ((0.797:ℝ) / 2)
  rw [show (2:ℝ) * (0.797 / 2) = 0.797 from by ring] at h
  have hsin : (3879:ℝ) / 10000 < Real.sin (0.797 / 2) := by
    have h3 := Real.sin_gt_sub_cube (x := (0.797 / 2)) (by norm_num)
    norm_num at h3 ⊢
    linarith
  rw [h]
  nlinarith

/-- `0.65 ≤ cos 0.797`, via `one_sub_sq_div_two_le_cos`. -/
private theorem p22_cc_lb : (65:ℝ) / 100 ≤ Real.cos 0.797 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := (0.797:ℝ))
  norm_num at h ⊢
  linarith

/- ## arcsin upper bounds -/
/-- `arcsin v ≤ v / √(1 - v²)` for `0 ≤ v < 1` (tan dominates arcsin). -/
private theorem p22_asn_le_tan {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    asn v ≤ v / Real.sqrt (1 - v ^ 2) := by
  show Real.arcsin v ≤ v / Real.sqrt (1 - v ^ 2)
  rcases eq_or_lt_of_le hv with rfl | hv0
  · simp
  · have ha1 : 0 < Real.arcsin v := Real.arcsin_pos.mpr hv0
    have ha2 : Real.arcsin v < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hv1
    have hlt := Real.lt_tan ha1 ha2
    have htan : Real.tan (Real.arcsin v) = v / Real.sqrt (1 - v ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith) (by linarith),
        Real.cos_arcsin]
    linarith

/-- arcsin upper bound with cubic correction:
`arcsin w ≤ w + (w³/3) · (√(1-w²)⁻¹ / (1 + √(1-w²)))` for `0 ≤ w < 1`
(via `1/√(1-t²) - 1 = t²/(√(1-t²)(1+√(1-t²)))` on `[0,w]` and monotone integrals). -/
private theorem p22_asn_le_add {w : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) :
    asn w ≤ w + (Real.sqrt (1 - w ^ 2))⁻¹ / (1 + Real.sqrt (1 - w ^ 2)) * (w ^ 3 / 3) := by
  show Real.arcsin w ≤ _
  set s := Real.sqrt (1 - w ^ 2) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hcpol : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Set.uIcc (0:ℝ) w) := by fun_prop
  have hcon : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2))
      (Set.uIcc (0:ℝ) w) :=
    ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn hcpol) (by
        intro t ht
        rw [Set.uIcc_of_le hw] at ht
        obtain ⟨ht0, htw⟩ := ht
        have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
        simpa using ne_of_gt (Real.sqrt_pos.mpr hp))
  -- hint: arcsin as an integral of its derivative
  have hint : ∫ t in (0:ℝ)..w, 1 / Real.sqrt (1 - t ^ 2) = asn w := by
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) w, HasDerivAt asn (1 / Real.sqrt (1 - t ^ 2)) t :=
      fun t ht => by
        rw [Set.uIcc_of_le hw] at ht
        obtain ⟨ht0, htw⟩ := ht
        exact Real.hasDerivAt_arcsin (x := t) (by nlinarith) (by nlinarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcon.intervalIntegrable]
    simp [asn, Real.arcsin_zero]
  -- integrand bound: 1/√(1-t²) ≤ 1 + (s⁻¹/(1+s))·t²  on [0,w]
  have hdiff : ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) w →
      1 / Real.sqrt (1 - t ^ 2) ≤ 1 + (s⁻¹ / (1 + s)) * t ^ 2 := by
    intro t ht
    obtain ⟨ht0, htw⟩ := ht
    have ht1 : t < 1 := lt_of_le_of_lt htw hw1
    have hpos : 0 < 1 - t ^ 2 := by nlinarith
    have hX : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
    have hge : s ≤ Real.sqrt (1 - t ^ 2) := by
      apply Real.sqrt_le_sqrt
      have htw1 : t * t ≤ t * w := mul_le_mul_of_nonneg_left htw ht0
      have htw2 : t * w ≤ w * w := mul_le_mul_of_nonneg_right htw hw
      linarith [htw1, htw2]
    have hXsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
    have hinv1 : (Real.sqrt (1 - t ^ 2))⁻¹ ≤ s⁻¹ :=
      (inv_le_inv₀ hX hspos).mpr hge
    have hp2 : (0:ℝ) < 1 + Real.sqrt (1 - t ^ 2) := by linarith [hpos]
    have hsb : (0:ℝ) < 1 + s := by positivity
    have hinv2 : ((1:ℝ) + Real.sqrt (1 - t ^ 2))⁻¹ ≤ (1 + s)⁻¹ :=
      (inv_le_inv₀ hp2 hsb).mpr (by linarith [hge])
    have hden : s * (1 + s) ≤ Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) := by
      calc s * (1 + s) ≤ Real.sqrt (1 - t ^ 2) * (1 + s) :=
            mul_le_mul_of_nonneg_right hge (by linarith)
        _ ≤ Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith [hge]) (le_of_lt hX)
    have hdenpos : (0:ℝ) < Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)) := by
      positivity
    have hstep : (1:ℝ) / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)))
        ≤ s⁻¹ / (1 + s) := by
      have hpp : (0:ℝ) < s * (1 + s) := mul_pos hspos (by linarith)
      have h2 : (1:ℝ) / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)))
          ≤ (1:ℝ) / (s * (1 + s)) := one_div_le_one_div_of_le hpp hden
      have h3 : (1:ℝ) / (s * (1 + s)) = s⁻¹ / (1 + s) := by field_simp
      rw [← h3]
      exact h2
    have hXne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt hX
    have hsplit : 1 / Real.sqrt (1 - t ^ 2) - 1
        = (1 - Real.sqrt (1 - t ^ 2)) / Real.sqrt (1 - t ^ 2) := by
      rw [eq_div_iff hXne, sub_mul, div_mul_cancel₀ _ hXne]
      ring
    have hrat : (1:ℝ) - Real.sqrt (1 - t ^ 2)
        = t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) := by
      have hne : (1:ℝ) + Real.sqrt (1 - t ^ 2) ≠ 0 := by positivity
      rw [eq_div_iff hne]
      nlinarith [hXsq]
    have hmain : 1 / Real.sqrt (1 - t ^ 2) - 1 ≤ (s⁻¹ / (1 + s)) * t ^ 2 := by
      rw [hsplit, hrat]
      have hd : t ^ 2 / (1 + Real.sqrt (1 - t ^ 2)) / Real.sqrt (1 - t ^ 2)
          = t ^ 2 * (1 / (Real.sqrt (1 - t ^ 2) * (1 + Real.sqrt (1 - t ^ 2)))) := by
        field_simp
      rw [hd, mul_comm (s⁻¹ / (1 + s)) (t ^ 2)]
      exact mul_le_mul_of_nonneg_left hstep (sq_nonneg t)
    linarith [hmain]
  -- integrate
  have hI1 : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) MeasureTheory.volume (0:ℝ) w :=
    hcon.intervalIntegrable
  have hc1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (by
      fun_prop : ContinuousOn (fun _ : ℝ => (1:ℝ)) (Set.uIcc (0:ℝ) w))
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (by
      fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (Set.uIcc (0:ℝ) w))
  have hI2 : IntervalIntegrable (fun t : ℝ => (s⁻¹ / (1 + s)) * t ^ 2) MeasureTheory.volume (0:ℝ) w :=
    hbase.const_mul (s⁻¹ / (1 + s))
  have hI12 : IntervalIntegrable (fun t : ℝ => 1 + (s⁻¹ / (1 + s)) * t ^ 2)
      MeasureTheory.volume (0:ℝ) w := by simpa using hc1.add hI2
  have hmono := intervalIntegral.integral_mono_on (by nlinarith) hI1 hI12 hdiff
  have hpow : ∫ t in (0:ℝ)..w, 1 + (s⁻¹ / (1 + s)) * t ^ 2
      = w + (s⁻¹ / (1 + s)) * (w ^ 3 / 3) := by
    rw [intervalIntegral.integral_add hc1 hI2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hint] at hmono
  rw [hpow] at hmono
  exact hmono

/- ## UKBRPFE exemplar: the k = 3 base case -/
/-- Numeric core of `UKBRPFE_explicit` at `k = 3`:
`2.097 - 0.0331 * 3 ≤ 2π - 6 * asn (cos 0.797 * sin (π/3))`. -/
private theorem p22_ukb_base3 : (2.097 - 0.0331 * 3 : ℝ)
    ≤ 2 * Real.pi - 2 * 3 * asn (Real.cos 0.797 * Real.sin (Real.pi / 3)) := by
  have hsin3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsqrt3 : Real.sqrt 3 / 2 ≤ 7 / 8 := by
    have h1 : Real.sqrt 3 ≤ 7 / 4 := by
      rw [Real.sqrt_le_iff]
      norm_num
    linarith
  set v := Real.cos 0.797 * Real.sin (Real.pi / 3) with hvdef
  have ccle7 : Real.cos 0.797 ≤ 7 / 10 := le_trans p22_cc_le (by norm_num)
  have hsinle : Real.sin (Real.pi / 3) ≤ 7 / 8 := by rw [hsin3]; linarith [hsqrt3]
  have hpos1 : (0:ℝ) ≤ Real.cos 0.797 := by linarith [p22_cc_lb]
  have hpos2 : (0:ℝ) ≤ Real.sin (Real.pi / 3) := by rw [hsin3]; positivity
  have hstep : Real.cos 0.797 * Real.sin (Real.pi / 3) ≤ 49 / 80 := by
    have h1 : Real.cos 0.797 * Real.sin (Real.pi / 3)
        ≤ (7:ℝ) / 10 * Real.sin (Real.pi / 3) := mul_le_mul_of_nonneg_right ccle7 hpos2
    have h2 : (7:ℝ) / 10 * Real.sin (Real.pi / 3) ≤ (7:ℝ) / 10 * (7 / 8) :=
      mul_le_mul_of_nonneg_left hsinle (by positivity)
    have h3 : (7:ℝ) / 10 * (7 / 8) = 49 / 80 := by norm_num
    linarith [h1, h2, h3]
  have hv80 : v ≤ 49 / 80 := by rw [hvdef]; exact hstep
  have hv0 : 0 ≤ v := by rw [hvdef]; exact mul_nonneg hpos1 hpos2
  have hv1 : v < 1 := by
    have h1 : (49:ℝ) / 80 < 1 := by norm_num
    linarith
  have hv2m : v * v ≤ (49 / 80) * (49 / 80) := by
    have ha : v * v ≤ v * (49 / 80) := mul_le_mul_of_nonneg_left hv80 hv0
    have hb : v * (49 / 80) ≤ (49 / 80) * (49 / 80) :=
      mul_le_mul_of_nonneg_right hv80 (by positivity)
    nlinarith [ha, hb]
  have h492' : ((49:ℝ) / 80) * ((49:ℝ) / 80) = 2401 / 6400 := by norm_num
  have hv2le : (v:ℝ) * v ≤ 2401 / 6400 := by linarith [hv2m, h492']
  have hs : (79:ℝ) / 100 ≤ Real.sqrt (1 - v ^ 2) := by
    have h792 : ((79:ℝ)/100) ^ 2 = 6241 / 10000 := by norm_num
    have h79eq : ((79:ℝ)/100) = Real.sqrt (((79:ℝ)/100) ^ 2) := by
      rw [Real.sqrt_sq (show (0:ℝ) ≤ 79 / 100 by norm_num)]
    rw [h79eq, show v ^ 2 = v * v from by ring]
    exact Real.sqrt_le_sqrt (by linarith [h792, hv2m, h492'])
  have hsinvp : (0:ℝ) < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hv3 : v * (v * v) ≤ (49 / 80) * ((49 / 80) * (49 / 80)) := by
    have ha : v * (v * v) ≤ (49 / 80) * (v * v) :=
      mul_le_mul_of_nonneg_right hv80 (mul_nonneg hv0 hv0)
    have hb : (49 / 80) * (v * v) ≤ (49 / 80) * ((49 / 80) * (49 / 80)) :=
      mul_le_mul_of_nonneg_left hv2m (by positivity)
    exact le_trans ha hb
  have hv3pos : (0:ℝ) ≤ v * (v * v) :=
    mul_nonneg hv0 (mul_nonneg hv0 hv0)
  have h493 : (49:ℝ) / 80 * (2401 / 6400) = 117649 / 512000 := by norm_num
  have hK : (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) ≤ 5 / 7 := by
    have hipos : (0:ℝ) < 1 + Real.sqrt (1 - v ^ 2) := by linarith
    have h79s : (79:ℝ) / 100 ≤ Real.sqrt (1 - v ^ 2) := hs
    have ha : (Real.sqrt (1 - v ^ 2))⁻¹ ≤ ((79:ℝ) / 100)⁻¹ :=
      (inv_le_inv₀ hsinvp (by norm_num)).mpr h79s
    have hb : (1 + Real.sqrt (1 - v ^ 2))⁻¹ ≤ ((179:ℝ) / 100)⁻¹ :=
      (inv_le_inv₀ hipos (by norm_num)).mpr (by linarith)
    calc (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2))
        = (Real.sqrt (1 - v ^ 2))⁻¹ * (1 + Real.sqrt (1 - v ^ 2))⁻¹ := by ring
      _ ≤ ((79:ℝ) / 100)⁻¹ * ((179:ℝ) / 100)⁻¹ := mul_le_mul ha hb (by positivity)
          (by norm_num)
      _ ≤ 5 / 7 := by norm_num
  have hub := p22_asn_le_add hv0 hv1
  have hdiv : v * (v * v) / 3 ≤ (49 / 80) * ((49 / 80) * (49 / 80)) / 3 :=
    div_le_div_of_nonneg_right hv3 (by norm_num : (0:ℝ) ≤ 3)
  have hbound : v + (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) * (v ^ 3 / 3)
      ≤ 49 / 80 + (5 / 7) * ((49 / 80) ^ 3 / 3) := by
    have hprod : (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) * (v ^ 3 / 3)
        ≤ (5 / 7) * ((49 / 80) ^ 3 / 3) := by
      rw [show v ^ 3 = v * (v * v) from by ring]
      refine le_trans (mul_le_mul_of_nonneg_right hK
        (div_nonneg hv3pos (by norm_num))) ?_
      rw [← show (49:ℝ) / 80 * ((49:ℝ) / 80 * ((49:ℝ) / 80)) = (49 / 80) ^ 3 from by ring]
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    exact add_le_add hv80 hprod
  have hub3 : asn v ≤ 6700 / 10000 := by
    have hnum : (49:ℝ) / 80 + (5 / 7) * ((49 / 80) ^ 3 / 3) ≤ 6700 / 10000 := by norm_num
    linarith [hub, hbound, hnum]
  have hpi : (3.14:ℝ) * 2 ≤ 2 * Real.pi := by
    linarith [p22_pi_lb]
  linarith [hub3, hpi]

/-- The UKBRPFE base case at `k = 3`, in the shape of the theorem. -/
private theorem p22_ukb3 : (0.591 - 0.0331 * 3 + 0.506 * lfun 1 + 1 : ℝ)
    ≤ max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) 3) := by
  have hlf : (0.506 * lfun 1 : ℝ) = 0.506 := by
    have h1 : lfun (1:ℝ) = 1 := by norm_num [lfun, h0]
    rw [h1]
    norm_num
  have harea : regularSphericalPolygonAreaP22 (Real.cos 0.797) 3
      = 2 * Real.pi - 2 * 3 * asn (Real.cos 0.797 * Real.sin (Real.pi / 3)) := rfl
  have hub3 := p22_ukb_base3
  have hgoal : (0.591:ℝ) - 0.0331 * 3 + 0.506 + 1 = 2.097 - 0.0331 * 3 := by norm_num
  rw [hlf, hgoal, harea]
  refine le_trans hub3 (le_max_right _ _)

/-! ## UKBRPFE fill-in wave (PA22d).  Erratum-aware route (see NEEDS at
`UKBRPFE_explicit`): (a) `k ∈ {4..11}` finite cases by the base3 template
(`p22_asn_le_add` + `p22_sin_le_taylor5`, per-`k` rational windows, margins
≥ 0.079 at k = 6); (b) `k ≥ 12` a direct bound from `sin y ≤ y` + the same
`asn` window with `v ≤ 2.205/k` (margin ≈ 0.145 at k = 12) - no derivative
machinery needed after all.  Numeric windows machine-checked against exact
rational arithmetic at fill time; true-gap margins: k = 6 worst finite case
≈ 0.079, hi-case ≈ 0.145 at k = 12. -/

/-- `a / c ≤ b / c` for `0 < c` (pinned helper; the bundled name varies
across Mathlib versions). -/
private theorem p22_div_le_div_right {a b c : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hc.le)

/-- `a / c ≤ b / c` for a natural divisor `c > 0`. -/
private theorem p22_div_le_div_nat_right {a b : ℝ} {c : ℕ} (hc : (0:ℝ) < c) (hab : a ≤ b) :
    a / c ≤ b / c := by
  have e1 : a / c = (c:ℝ)⁻¹ * a := by field_simp
  have e2 : b / c = (c:ℝ)⁻¹ * b := by field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hc.le)

/-- `a / d ≤ a / c` for naturals `0 < c ≤ d` (larger divisor, smaller
quotient). -/
private theorem p22_div_le_div_nat_left {a : ℝ} {c d : ℕ} (ha : 0 ≤ a) (hc : (0:ℝ) < (c:ℝ))
    (hcd : c ≤ d) : a / d ≤ a / c := by
  have hd : (0:ℝ) < (d:ℝ) := lt_of_lt_of_le hc (by exact_mod_cast hcd)
  have hinv : (d:ℝ)⁻¹ ≤ (c:ℝ)⁻¹ := (inv_le_inv₀ hd hc).mpr (by exact_mod_cast hcd)
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hinv ha

/-- `a / d ≤ a / c` for reals `0 < c ≤ d`. -/
private theorem p22_div_le_div_real_left {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hcd : c ≤ d) : a / d ≤ a / c := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hinv : d⁻¹ ≤ c⁻¹ := (inv_le_inv₀ hd hc).mpr hcd
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right hinv ha

/-- Shared assembly for the UKBRPFE gap: given `v ≤ Vt`, `0 < s ≤ √(1 - v²)`
and the rational window check
`2k·(Vt + s⁻¹/(1+s)·Vt³/3) ≤ 4.183 + 0.0331k`, close
`2.097 - 0.0331k ≤ 2π - 2k·asn v` (the `UKBRPFE_explicit` shape before the
`max 0` / `lfun 1` decoration). -/
private theorem p22_ukb_gen (k : ℕ) (v Vt s : ℝ)
    (hv : v = Real.cos 0.797 * Real.sin (Real.pi / k))
    (hvV : v ≤ Vt) (hv0 : 0 ≤ v) (hV0 : 0 ≤ Vt) (hV1 : Vt < 1)
    (hs : s ≤ Real.sqrt (1 - v ^ 2)) (hs0 : 0 < s)
    (hnum : (2:ℝ) * k * (Vt + s⁻¹ / (1 + s) * (Vt ^ 3 / 3)) ≤ 4.183 + 0.0331 * k) :
    (2.097 - 0.0331 * k : ℝ) ≤ 2 * Real.pi - 2 * k * asn v := by
  have hv1 : v < 1 := lt_of_le_of_lt hvV hV1
  have hub := p22_asn_le_add hv0 hv1
  have hv2lt : v ^ 2 < 1 := by
    have h : v * v ≤ v * 1 := mul_le_mul_of_nonneg_left hv1.le hv0
    calc v ^ 2 = v * v := by ring
      _ ≤ v * 1 := h
      _ = v := by ring
      _ < 1 := hv1
  have hRpos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (by linarith [hv2lt])
  have hR : (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) ≤ s⁻¹ / (1 + s) := by
    have h1 : (Real.sqrt (1 - v ^ 2))⁻¹ ≤ s⁻¹ := (inv_le_inv₀ hRpos hs0).mpr hs
    have h2 : (1 + Real.sqrt (1 - v ^ 2))⁻¹ ≤ (1 + s)⁻¹ :=
      (inv_le_inv₀ (by linarith [hRpos]) (by linarith [hs0])).mpr (by linarith)
    calc (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2))
        = (Real.sqrt (1 - v ^ 2))⁻¹ * (1 + Real.sqrt (1 - v ^ 2))⁻¹ := by ring
      _ ≤ s⁻¹ * (1 + s)⁻¹ :=
          mul_le_mul h1 h2 (inv_nonneg.mpr (by linarith [hRpos]))
            (inv_nonneg.mpr (by linarith [hs0]))
      _ = s⁻¹ / (1 + s) := by ring
  have hv3 : v ^ 3 ≤ Vt ^ 3 := pow_le_pow_left₀ hv0 hvV 3
  have hcpos : 0 ≤ s⁻¹ / (1 + s) := div_nonneg (inv_nonneg.mpr hs0.le) (by linarith)
  have hv3ge : (0:ℝ) ≤ v ^ 3 := by
    calc (0:ℝ) ≤ v * (v * v) := mul_nonneg hv0 (mul_nonneg hv0 hv0)
      _ = v ^ 3 := by ring
  have hv3pos : 0 ≤ v ^ 3 / 3 := div_nonneg hv3ge (by norm_num)
  have hbound : v + (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) * (v ^ 3 / 3)
      ≤ Vt + s⁻¹ / (1 + s) * (Vt ^ 3 / 3) := by
    refine add_le_add hvV ?_
    calc (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) * (v ^ 3 / 3)
        ≤ s⁻¹ / (1 + s) * (v ^ 3 / 3) := mul_le_mul_of_nonneg_right hR hv3pos
      _ ≤ s⁻¹ / (1 + s) * (Vt ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left (p22_div_le_div_right (by norm_num) hv3) hcpos
  have hkpos : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
  have hmul : 0 ≤ (2:ℝ) * k := mul_nonneg (by norm_num) hkpos
  have h1 : (2:ℝ) * k * asn v ≤ 4.183 + 0.0331 * k := by
    calc (2:ℝ) * k * asn v
        ≤ (2:ℝ) * k
            * (v + (Real.sqrt (1 - v ^ 2))⁻¹ / (1 + Real.sqrt (1 - v ^ 2)) * (v ^ 3 / 3)) :=
          mul_le_mul_of_nonneg_left hub hmul
      _ ≤ (2:ℝ) * k * (Vt + s⁻¹ / (1 + s) * (Vt ^ 3 / 3)) :=
          mul_le_mul_of_nonneg_left hbound hmul
      _ ≤ 4.183 + 0.0331 * k := hnum
  have hpi : (6.28:ℝ) ≤ 2 * Real.pi := by linarith [p22_pi_lb]
  linarith

/-- Finite-`k` preparation: with `s` a rational lower bound for `√(1 - Vt²)`,
`Vt := 0.6991·T(π/k)`, `T y = y - y³/6 + y⁵/120` the Taylor-5/rational window
of `v = cos 0.797·sin(π/k)` (using `π ∈ (3.14, 3.15)` termwise), produce
`v ≤ Vt`, `0 ≤ v` and `s ≤ √(1 - v²)`. -/
private theorem p22_ukb_pre (k : ℕ) (s : ℝ) (hk4 : 4 ≤ k) (hs0 : 0 < s)
    (hsle : s ^ 2 ≤ 1 - ((6991:ℝ) / 10000 * ((3.15:ℝ) / k
      - ((3.14:ℝ) / k) ^ 3 / 6 + ((3.15:ℝ) / k) ^ 5 / 120)) ^ 2) :
    Real.cos 0.797 * Real.sin (Real.pi / k)
      ≤ (6991:ℝ) / 10000 * ((3.15:ℝ) / k
          - ((3.14:ℝ) / k) ^ 3 / 6 + ((3.15:ℝ) / k) ^ 5 / 120)
      ∧ 0 ≤ Real.cos 0.797 * Real.sin (Real.pi / k)
      ∧ s ≤ Real.sqrt (1 - (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 4) hk4
  have hy0 : 0 ≤ Real.pi / k := div_nonneg Real.pi_pos.le hkpos.le
  have hyU : Real.pi / k ≤ (3.15:ℝ) / k :=
    p22_div_le_div_nat_right hkpos (le_of_lt p22_pi_ub)
  have hyL : (3.14:ℝ) / k ≤ Real.pi / k :=
    p22_div_le_div_nat_right hkpos (le_of_lt p22_pi_lb)
  have hy4 : Real.pi / k ≤ 4 := by
    have h1 : (3.15:ℝ) / k ≤ (3.15:ℝ) / 4 :=
      p22_div_le_div_nat_left (by norm_num : (0:ℝ) ≤ 3.15) (by norm_num : (0:ℝ) < 4) hk4
    linarith
  have hsin : Real.sin (Real.pi / k)
      ≤ Real.pi / k - (Real.pi / k) ^ 3 / 6 + (Real.pi / k) ^ 5 / 120 :=
    p22_sin_le_taylor5 hy0 hy4
  have h30 : 0 ≤ (3.14:ℝ) / k := div_nonneg (by norm_num) hkpos.le
  have hy3L : ((3.14:ℝ) / k) ^ 3 ≤ (Real.pi / k) ^ 3 := pow_le_pow_left₀ h30 hyL 3
  have hy5U : (Real.pi / k) ^ 5 ≤ ((3.15:ℝ) / k) ^ 5 := pow_le_pow_left₀ hy0 hyU 5
  have hT : Real.pi / k - (Real.pi / k) ^ 3 / 6 + (Real.pi / k) ^ 5 / 120
      ≤ (3.15:ℝ) / k - ((3.14:ℝ) / k) ^ 3 / 6 + ((3.15:ℝ) / k) ^ 5 / 120 := by
    linarith
  have hsin0 : 0 ≤ Real.sin (Real.pi / k) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi hy0 ?_
    have h3 : Real.pi / k ≤ (3.15:ℝ) / 4 :=
      le_trans hyU (p22_div_le_div_nat_left (by norm_num : (0:ℝ) ≤ 3.15)
        (by norm_num : (0:ℝ) < 4) hk4)
    exact le_trans h3 (by linarith [p22_pi_lb])
  have hV : Real.cos 0.797 * Real.sin (Real.pi / k)
      ≤ (6991:ℝ) / 10000 * ((3.15:ℝ) / k
          - ((3.14:ℝ) / k) ^ 3 / 6 + ((3.15:ℝ) / k) ^ 5 / 120) := by
    calc Real.cos 0.797 * Real.sin (Real.pi / k)
        ≤ (6991:ℝ) / 10000 * Real.sin (Real.pi / k) :=
          mul_le_mul_of_nonneg_right p22_cc_le hsin0
      _ ≤ (6991:ℝ) / 10000
            * (Real.pi / k - (Real.pi / k) ^ 3 / 6 + (Real.pi / k) ^ 5 / 120) :=
          mul_le_mul_of_nonneg_left hsin (by norm_num)
      _ ≤ (6991:ℝ) / 10000
            * ((3.15:ℝ) / k - ((3.14:ℝ) / k) ^ 3 / 6 + ((3.15:ℝ) / k) ^ 5 / 120) :=
          mul_le_mul_of_nonneg_left hT (by norm_num)
  have hv0 : 0 ≤ Real.cos 0.797 * Real.sin (Real.pi / k) :=
    mul_nonneg (by linarith [p22_cc_lb]) hsin0
  refine ⟨hV, hv0, ?_⟩
  have hv2 : (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2
      ≤ ((6991:ℝ) / 10000 * ((3.15:ℝ) / k
          - ((3.14:ℝ) / k) ^ 3 / 6 + ((3.15:ℝ) / k) ^ 5 / 120)) ^ 2 :=
    pow_le_pow_left₀ hv0 hV 2
  have hss : s ^ 2 ≤ 1 - (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2 := by
    linarith [hsle, hv2]
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs0.le).symm
    _ ≤ Real.sqrt (1 - (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2) :=
        Real.sqrt_le_sqrt hss

/-- `k ≥ 12` case: `sin y ≤ y` suffices (no Taylor), `v ≤ 2.205/k ≤ 2.205/12`,
uniform window `s = 0.98`; margin ≈ 0.145 at `k = 12`, growing in `k`. -/
private theorem p22_ukb_hi (k : ℕ) (hk : 12 ≤ k) :
    (2.097 - 0.0331 * k : ℝ) ≤
      2 * Real.pi - 2 * k * asn (Real.cos 0.797 * Real.sin (Real.pi / k)) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℕ) < 12) hk
  have hk12 : (12:ℝ) ≤ k := by exact_mod_cast hk
  have hy0 : 0 ≤ Real.pi / k := div_nonneg Real.pi_pos.le hkpos.le
  have hyU : Real.pi / k ≤ (3.15:ℝ) / k :=
    p22_div_le_div_nat_right hkpos (le_of_lt p22_pi_ub)
  have hy4 : Real.pi / k ≤ 4 := by
    have h1 : Real.pi / k ≤ (3.15:ℝ) / 12 := le_trans hyU
      (p22_div_le_div_nat_left (by norm_num : (0:ℝ) ≤ 3.15) (by norm_num : (0:ℝ) < 12) hk)
    linarith
  have hsinle : Real.sin (Real.pi / k) ≤ Real.pi / k := by
    have hT := p22_sin_le_taylor5 hy0 hy4
    have hy2 : (Real.pi / k) ^ 2 ≤ 16 := by nlinarith [hy4, hy0]
    have hy3 : (0:ℝ) ≤ (Real.pi / k) ^ 3 := by nlinarith [hy0]
    have hy5 : (Real.pi / k) ^ 5 ≤ 16 * (Real.pi / k) ^ 3 := by
      calc (Real.pi / k) ^ 5 = (Real.pi / k) ^ 3 * (Real.pi / k) ^ 2 := by ring
        _ ≤ (Real.pi / k) ^ 3 * 16 := mul_le_mul_of_nonneg_left hy2 hy3
        _ = 16 * (Real.pi / k) ^ 3 := by ring
    linarith
  have hsin0 : 0 ≤ Real.sin (Real.pi / k) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi hy0 ?_
    have h3 : Real.pi / k ≤ (3.15:ℝ) / 12 := le_trans hyU
      (p22_div_le_div_nat_left (by norm_num : (0:ℝ) ≤ 3.15) (by norm_num : (0:ℝ) < 12) hk)
    exact le_trans h3 (by linarith [p22_pi_lb])
  have hv0 : 0 ≤ Real.cos 0.797 * Real.sin (Real.pi / k) :=
    mul_nonneg (by linarith [p22_cc_lb]) hsin0
  have hvA : Real.cos 0.797 * Real.sin (Real.pi / k) ≤ (7:ℝ) / 10 * 3.15 / k := by
    have hcc : Real.cos 0.797 ≤ 7 / 10 := le_trans p22_cc_le (by norm_num)
    calc Real.cos 0.797 * Real.sin (Real.pi / k)
        ≤ (7:ℝ) / 10 * Real.sin (Real.pi / k) :=
          mul_le_mul_of_nonneg_right hcc hsin0
      _ ≤ (7:ℝ) / 10 * (Real.pi / k) :=
          mul_le_mul_of_nonneg_left hsinle (by norm_num)
      _ ≤ (7:ℝ) / 10 * ((3.15:ℝ) / k) :=
          mul_le_mul_of_nonneg_left hyU (by norm_num)
      _ = (7:ℝ) / 10 * 3.15 / k := by ring
  have hv2 : (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2
      ≤ ((7:ℝ) / 10 * 3.15 / 12) ^ 2 := by
    refine pow_le_pow_left₀ hv0 ?_ 2
    exact le_trans hvA
      (p22_div_le_div_nat_left (by norm_num : (0:ℝ) ≤ (7:ℝ) / 10 * 3.15)
        (by norm_num : (0:ℝ) < 12) hk)
  have hsq : ((49:ℝ) / 50) ^ 2
      ≤ 1 - (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2 := by
    have hnum : ((49:ℝ) / 50) ^ 2 ≤ 1 - ((7:ℝ) / 10 * 3.15 / 12) ^ 2 := by norm_num
    linarith [hnum, hv2]
  have hsQ : (49:ℝ) / 50 ≤
      Real.sqrt (1 - (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2) := by
    calc (49:ℝ) / 50 = Real.sqrt (((49:ℝ) / 50) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - (Real.cos 0.797 * Real.sin (Real.pi / k)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
  have hV0 : 0 ≤ (7:ℝ) / 10 * 3.15 / k := div_nonneg (by norm_num) hkpos.le
  have hV1 : (7:ℝ) / 10 * 3.15 / k < 1 :=
    (div_lt_one hkpos).mpr
      (lt_of_lt_of_le (by norm_num : (7:ℝ) / 10 * 3.15 < 12) hk12)
  refine p22_ukb_gen k (Real.cos 0.797 * Real.sin (Real.pi / k))
    ((7:ℝ) / 10 * 3.15 / k) (49 / 50) rfl hvA hv0 hV0 hV1 hsQ (by norm_num) ?_
  · have hkne : (k:ℝ) ≠ 0 := ne_of_gt hkpos
    have hsplit : (2:ℝ) * k * ((7:ℝ) / 10 * 3.15 / k
        + (49 / 50)⁻¹ / (1 + 49 / 50) * (((7:ℝ) / 10 * 3.15 / k) ^ 3 / 3))
        = 2 * ((7:ℝ) / 10 * 3.15)
          + (49 / 50)⁻¹ / (1 + 49 / 50)
            * (2 * ((7:ℝ) / 10 * 3.15) ^ 3 / (3 * (k:ℝ) ^ 2)) := by
      field_simp
    have hk2 : (144:ℝ) ≤ (k:ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12) hk12 2
      norm_num at h
      linarith
    have hbound2 : (49 / 50)⁻¹ / (1 + 49 / 50)
            * (2 * ((7:ℝ) / 10 * 3.15) ^ 3 / (3 * (k:ℝ) ^ 2))
        ≤ (49 / 50)⁻¹ / (1 + 49 / 50)
            * (2 * ((7:ℝ) / 10 * 3.15) ^ 3 / (3 * 144)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact p22_div_le_div_real_left (by positivity) (by positivity)
        (by linarith [hk2] : (3:ℝ) * 144 ≤ 3 * (k:ℝ) ^ 2)
    rw [hsplit]
    have hfin : (2:ℝ) * ((7:ℝ) / 10 * 3.15)
        + (49 / 50)⁻¹ / (1 + 49 / 50) * (2 * ((7:ℝ) / 10 * 3.15) ^ 3 / (3 * 144))
        ≤ 4.183 + 0.0331 * 12 := by norm_num
    have hlin : ((0.0331:ℝ) * ((12:ℕ):ℝ) ≤ (0.0331:ℝ) * (k:ℝ)) := by
      linarith [hk12]
    linarith

/-! ## finite cases `k = 4, ..., 11` (base3 template, per-k windows) -/

private theorem p22_ukb_base4 : (2.097 - 0.0331 * 4 : ℝ)
    ≤ 2 * Real.pi - 2 * 4 * asn (Real.cos 0.797 * Real.sin (Real.pi / 4)) := by
  have hpre := p22_ukb_pre 4 ((43:ℝ) / 50) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 4 (Real.cos 0.797 * Real.sin (Real.pi / 4))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 4 - ((3.14:ℝ) / 4) ^ 3 / 6 + ((3.15:ℝ) / 4) ^ 5 / 120))
    ((43:ℝ) / 50) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base5 : (2.097 - 0.0331 * 5 : ℝ)
    ≤ 2 * Real.pi - 2 * 5 * asn (Real.cos 0.797 * Real.sin (Real.pi / 5)) := by
  have hpre := p22_ukb_pre 5 ((91:ℝ) / 100) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 5 (Real.cos 0.797 * Real.sin (Real.pi / 5))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 5 - ((3.14:ℝ) / 5) ^ 3 / 6 + ((3.15:ℝ) / 5) ^ 5 / 120))
    ((91:ℝ) / 100) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base6 : (2.097 - 0.0331 * 6 : ℝ)
    ≤ 2 * Real.pi - 2 * 6 * asn (Real.cos 0.797 * Real.sin (Real.pi / 6)) := by
  have hpre := p22_ukb_pre 6 ((93:ℝ) / 100) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 6 (Real.cos 0.797 * Real.sin (Real.pi / 6))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 6 - ((3.14:ℝ) / 6) ^ 3 / 6 + ((3.15:ℝ) / 6) ^ 5 / 120))
    ((93:ℝ) / 100) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base7 : (2.097 - 0.0331 * 7 : ℝ)
    ≤ 2 * Real.pi - 2 * 7 * asn (Real.cos 0.797 * Real.sin (Real.pi / 7)) := by
  have hpre := p22_ukb_pre 7 ((19:ℝ) / 20) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 7 (Real.cos 0.797 * Real.sin (Real.pi / 7))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 7 - ((3.14:ℝ) / 7) ^ 3 / 6 + ((3.15:ℝ) / 7) ^ 5 / 120))
    ((19:ℝ) / 20) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base8 : (2.097 - 0.0331 * 8 : ℝ)
    ≤ 2 * Real.pi - 2 * 8 * asn (Real.cos 0.797 * Real.sin (Real.pi / 8)) := by
  have hpre := p22_ukb_pre 8 ((24:ℝ) / 25) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 8 (Real.cos 0.797 * Real.sin (Real.pi / 8))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 8 - ((3.14:ℝ) / 8) ^ 3 / 6 + ((3.15:ℝ) / 8) ^ 5 / 120))
    ((24:ℝ) / 25) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base9 : (2.097 - 0.0331 * 9 : ℝ)
    ≤ 2 * Real.pi - 2 * 9 * asn (Real.cos 0.797 * Real.sin (Real.pi / 9)) := by
  have hpre := p22_ukb_pre 9 ((97:ℝ) / 100) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 9 (Real.cos 0.797 * Real.sin (Real.pi / 9))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 9 - ((3.14:ℝ) / 9) ^ 3 / 6 + ((3.15:ℝ) / 9) ^ 5 / 120))
    ((97:ℝ) / 100) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base10 : (2.097 - 0.0331 * 10 : ℝ)
    ≤ 2 * Real.pi - 2 * 10 * asn (Real.cos 0.797 * Real.sin (Real.pi / 10)) := by
  have hpre := p22_ukb_pre 10 ((97:ℝ) / 100) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 10 (Real.cos 0.797 * Real.sin (Real.pi / 10))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 10 - ((3.14:ℝ) / 10) ^ 3 / 6 + ((3.15:ℝ) / 10) ^ 5 / 120))
    ((97:ℝ) / 100) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num

private theorem p22_ukb_base11 : (2.097 - 0.0331 * 11 : ℝ)
    ≤ 2 * Real.pi - 2 * 11 * asn (Real.cos 0.797 * Real.sin (Real.pi / 11)) := by
  have hpre := p22_ukb_pre 11 ((49:ℝ) / 50) (by norm_num) (by norm_num) (by norm_num)
  refine p22_ukb_gen 11 (Real.cos 0.797 * Real.sin (Real.pi / 11))
    ((6991:ℝ) / 10000 * ((3.15:ℝ) / 11 - ((3.14:ℝ) / 11) ^ 3 / 6 + ((3.15:ℝ) / 11) ^ 5 / 120))
    ((49:ℝ) / 50) rfl hpre.1 hpre.2.1 (by norm_num) (by norm_num) hpre.2.2 (by norm_num) ?_
  norm_num


/-! ## BIEFJHU_explicit wave (PA22g): algebraic h-slide + polynomial asn
majorants.  Corrected route (supersedes the PA22e scout note below): the old
"reduce to h = 1" endpoint argument was WRONG (the gap is not worst at the
endpoint; for k = 5 the true worst point is interior, t ~ 1.05-1.10, true float
margin ~ 0.008).  Instead the h-range [1, h0] is covered by the chord/Phi-window
slide `p22_bjf_incle` (piecewise for k in {3,4,5,6} via `p22_bjf_route2` with
split b; single-piece k >= 7 via `p22_bjf_route1`), the k-windows
`2k*asn(sqrt3/2*sin(pi/k))` are polynomial majorants (`p22_bjf_w3..w11`,
`p22_bjf_wtail`), and every numeric certificate was re-verified in exact
rational arithmetic (min slide-budget slacks: k=3 0.024, k=4 0.015, k=5 0.003,
k=6 0.006, k in {7..11} >= 0.022, tail 0.047). -/


private theorem p22_bjf_sqrt3_le : (433:ℝ)/250 ≤ Real.sqrt 3 :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem p22_bjf_sqrt3_ub : Real.sqrt 3 ≤ 433015 / 250000 := by
  have h : (3:ℝ) ≤ (433015 / 250000) ^ 2 := by norm_num
  have h2 : Real.sqrt 3 ≤ Real.sqrt ((433015 / 250000) ^ 2) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 433015 / 250000)] at h2
  exact h2

private theorem p22_bjf_sqrt3_half : (sqrt3:ℝ)/2 ≤ 86603 / 100000 := by
  unfold sqrt3
  linarith [p22_bjf_sqrt3_ub]

private theorem p22_bjf_sqrt3_half2 : (sqrt3:ℝ)/2 ≤ 8661 / 10000 := by
  unfold sqrt3
  linarith [p22_bjf_sqrt3_ub]

private theorem p22_bjf_sqrt3_quarter : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := by
  unfold sqrt3
  linarith [p22_bjf_sqrt3_ub]

/-- shared: `0 < 1 - x²` for `0 ≤ x < 1` (used by the BIEFJHU kit). -/
private theorem p22_bjf_sq_sub_pos {x : ℝ} (hx : x < 1) (hx0 : 0 ≤ x) :
    0 < 1 - x ^ 2 := by
  rcases lt_or_eq_of_le hx0 with hpos | h0eq
  · have hsq : x ^ 2 < x := by
      have e : x ^ 2 = x * x := by ring
      rw [e]; linarith [mul_lt_mul_of_pos_right hx hpos]
    linarith
  · subst h0eq; norm_num

/-- auxiliary: `T h` = the spherical-cap cosine parameter of `BIEFJHU_explicit`. -/
private noncomputable def p22_bjf_T (h : ℝ) : ℝ :=
  h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2

private theorem p22_bjf_T1 : p22_bjf_T 1 = sqrt3 / 2 := by
  unfold p22_bjf_T sqrt3
  have h34 : (1:ℝ) - (1/2)^2 = 3/4 := by norm_num
  rw [h34, Real.sqrt_div (x := (3:ℝ)) (by norm_num)]
  ring

private theorem p22_bjf_Tdiff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p22_bjf_T b - p22_bjf_T a
      = (b - a) * (sqrt3 / 4)
        - (Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)) / 2 := by
  unfold p22_bjf_T sqrt3
  ring

/-- cos-representation: `T h = cos(pi/3 - arcsin(h/2))`. -/
private theorem p22_bjf_Tcos (h : ℝ) (hh : 0 ≤ h) (h1 : h ≤ 2) :
    p22_bjf_T h = Real.cos (Real.pi / 3 - Real.arcsin (h / 2)) := by
  unfold p22_bjf_T sqrt3
  rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_arcsin, Real.sin_arcsin (by linarith) (by linarith)]
  ring

/-- `T` is increasing on `[1, h0]`. -/
private theorem p22_bjf_Tmono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ h0) :
    p22_bjf_T a ≤ p22_bjf_T b := by
  have ha0 : (0:ℝ) ≤ a := le_trans (by norm_num) ha
  have hb0 : (0:ℝ) ≤ b := le_trans ha0 hab
  have hab2 : a / 2 ≤ b / 2 := by linarith
  have h126 : (h0:ℝ) = 126 / 100 := by norm_num [h0]
  have hble : (b:ℝ) ≤ 126 / 100 := by rw [← h126]; exact hb
  have hsqrt3ge := p22_bjf_sqrt3_le
  have hrange : ∀ x : ℝ, 1 ≤ x → x ≤ h0 →
      0 ≤ Real.pi / 3 - Real.arcsin (x / 2)
      ∧ Real.pi / 3 - Real.arcsin (x / 2) ≤ Real.pi := by
    intro x hx1 hxh
    have hxi : (x:ℝ) ≤ 126 / 100 := by rw [← h126]; exact hxh
    have hx2 : x / 2 ≤ Real.sqrt 3 / 2 := by
      have h1 : (x:ℝ)/2 ≤ 63 / 100 := by linarith
      have h2 : (433:ℝ)/500 ≤ Real.sqrt 3 / 2 := by linarith [hsqrt3ge]
      linarith
    have hppi : (0:ℝ) < Real.pi := Real.pi_pos
    have hpi4 : (0:ℝ) < Real.pi / 2 := by linarith
    have hasin : Real.arcsin (x / 2) ≤ Real.pi / 3 := by
      refine le_trans (Real.arcsin_le_arcsin hx2) ?_
      have h3 : Real.arcsin (Real.sin (Real.pi / 3)) = Real.pi / 3 :=
        Real.arcsin_sin (by linarith) (by linarith)
      rw [Real.sin_pi_div_three] at h3
      rw [h3]
    constructor
    · have h4 : (0:ℝ) ≤ Real.arcsin (x / 2) := Real.arcsin_nonneg.mpr (by linarith)
      linarith [hasin, h4]
    · have h4b : (0:ℝ) ≤ Real.arcsin (x / 2) := Real.arcsin_nonneg.mpr (by linarith)
      have h5 : Real.arcsin (x / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      linarith [h5, h4b, Real.pi_pos]
  have hxeq : p22_bjf_T a = Real.cos (Real.pi / 3 - Real.arcsin (a / 2)) :=
    p22_bjf_Tcos a ha0 (by linarith [h126, hble])
  have hbeq : p22_bjf_T b = Real.cos (Real.pi / 3 - Real.arcsin (b / 2)) :=
    p22_bjf_Tcos b hb0 (by linarith [h126, hble])
  rw [hxeq, hbeq]
  refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
  · exact (hrange b (le_trans ha hab) hb).1
  · exact (hrange a ha (le_trans hab hb)).2
  · have h1 : Real.arcsin (a / 2) ≤ Real.arcsin (b / 2) := Real.arcsin_le_arcsin hab2
    linarith

/-- sqrt-subtraction identity used by the chord bounds. -/
private theorem p22_bjf_sqrtAB (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpos : 0 < Real.sqrt x + Real.sqrt y) :
    Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
  have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
  have h2 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
  rw [eq_div_iff (ne_of_gt hpos)]
  nlinarith [h1, h2]

/-- global chord: `T b - T a ≤ (b-a)*2887/10000` on `[1, h0]` (slope `≤ 1/(2√3)`). -/
private theorem p22_bjf_chord {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ h0) :
    p22_bjf_T b - p22_bjf_T a ≤ (b - a) * 2887 / 10000 := by
  have h126 : (h0:ℝ) = 126 / 100 := by norm_num [h0]
  have ha0 : (0:ℝ) ≤ a := le_trans (by norm_num) ha
  have hab0 : (0:ℝ) ≤ b - a := sub_nonneg.mpr hab
  have hTdiff := p22_bjf_Tdiff ha0 (le_trans ha0 hab)
  have hA0 : (0:ℝ) ≤ 1 - (a / 2) ^ 2 := by nlinarith
  have hB0 : (0:ℝ) ≤ 1 - (b / 2) ^ 2 := by nlinarith
  have hA0s : (0:ℝ) < 1 - (a / 2) ^ 2 :=
    p22_bjf_sq_sub_pos (by linarith : (a:ℝ) / 2 < 1) (by linarith : (0:ℝ) ≤ a / 2)
  have hB0s : (0:ℝ) < 1 - (b / 2) ^ 2 :=
    p22_bjf_sq_sub_pos (by linarith : (b:ℝ) / 2 < 1) (by linarith : (0:ℝ) ≤ b / 2)
  have hpos : (0:ℝ) < Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2) :=
    add_pos (Real.sqrt_pos.mpr hA0s) (Real.sqrt_pos.mpr hB0s)
  have hWsub : Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)
      = ((b:ℝ) ^ 2 - a ^ 2) / 4
        / (Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2)) := by
    rw [p22_bjf_sqrtAB (1 - (a / 2) ^ 2) (1 - (b / 2) ^ 2) hA0 hB0 hpos]
    have h4 : (1:ℝ) - (a / 2) ^ 2 - (1 - (b / 2) ^ 2) = ((b:ℝ) ^ 2 - a ^ 2) / 4 := by ring
    rw [h4]
  have hb1 : (1:ℝ) ≤ b := le_trans ha hab
  have hsqb : (1:ℝ) ≤ b * b := by
    have hbb : (1:ℝ) * 1 ≤ b * b :=
      mul_le_mul hb1 hb1 (by norm_num) (le_trans (by norm_num) hb1)
    simpa using hbb
  have hb2 : (1:ℝ) ≤ b ^ 2 := by rw [show b ^ 2 = b * b from by ring]; exact hsqb
  have hBle : Real.sqrt (1 - (b / 2) ^ 2) ≤ Real.sqrt 3 / 2 := by
    have h3 : (1:ℝ) - (b / 2) ^ 2 ≤ 3 / 4 := by linarith
    have h4 : Real.sqrt (1 - (b / 2) ^ 2) ≤ Real.sqrt (3 / 4) := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)] at h4
    norm_num at h4
    exact h4
  have hsqa : (1:ℝ) ≤ a * a := by
    have haa : (1:ℝ) * 1 ≤ a * a :=
      mul_le_mul ha ha (by norm_num) (le_trans (by norm_num) ha)
    simpa using haa
  have ha2 : (1:ℝ) ≤ a ^ 2 := by rw [show a ^ 2 = a * a from by ring]; exact hsqa
  have hAle : Real.sqrt (1 - (a / 2) ^ 2) ≤ Real.sqrt 3 / 2 := by
    have h3 : (1:ℝ) - (a / 2) ^ 2 ≤ 3 / 4 := by linarith
    have h4 : Real.sqrt (1 - (a / 2) ^ 2) ≤ Real.sqrt (3 / 4) := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)] at h4
    norm_num at h4
    exact h4
  have hsum : Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2) ≤ Real.sqrt 3 := by
    have h4 : Real.sqrt 3 / 2 + Real.sqrt 3 / 2 = Real.sqrt 3 := by ring
    rw [← h4]; linarith
  have hs3p : (0:ℝ) < Real.sqrt 3 :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (by linarith [p22_bjf_sqrt3_le])
  -- W := (√(1-a²/4) - √(1-b²/4))/2 ≥ (b-a)/(4√3)
  have hS : Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2) > 0 :=
    add_pos (Real.sqrt_pos.mpr hA0s) (Real.sqrt_pos.mpr hB0s)
  have hWge : (Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)) / 2
      ≥ (b - a) / (4 * Real.sqrt 3) := by
    have hW2 : (Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)) / 2
        = ((b:ℝ) ^ 2 - a ^ 2) / (8 * (Real.sqrt (1 - (a / 2) ^ 2)
          + Real.sqrt (1 - (b / 2) ^ 2))) := by
      have hSne : (8:ℝ) * (Real.sqrt (1 - (a / 2) ^ 2)
          + Real.sqrt (1 - (b / 2) ^ 2)) ≠ 0 := by positivity
      rw [hWsub]
      field_simp
      ring
    have e1 : (b:ℝ) ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
    have h2le : (2:ℝ) ≤ a + b := by linarith
    have h43 : (0:ℝ) < 4 * Real.sqrt 3 := by positivity
    have h8S : (0:ℝ) < 8 * (Real.sqrt (1 - (a / 2) ^ 2)
        + Real.sqrt (1 - (b / 2) ^ 2)) := by positivity
    rw [ge_iff_le, hW2, le_div_iff₀ h8S, div_mul_eq_mul_div, div_le_iff₀ h43, e1,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hab0
    have hp43 : (0:ℝ) ≤ 4 * Real.sqrt 3 := by positivity
    nlinarith [hsum, h2le, hp43]
  -- conclude: (b-a)*√3/4 - W ≤ (b-a)/(2√3) ≤ (b-a)*2887/10000
  have hident : (b - a) * (sqrt3 / 4) - (b - a) / (4 * Real.sqrt 3)
      = (b - a) / (2 * Real.sqrt 3) := by
    have hs : sqrt3 = Real.sqrt 3 := rfl
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [hs]
    field_simp
    rw [show Real.sqrt 3 ^ 2 = 3 from by rw [pow_two]; exact hsq]
    ring
  have hrec : (1:ℝ) / (2 * Real.sqrt 3) ≤ 125 / 433 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.sqrt 3)]
    have h : (433:ℝ)/250 ≤ Real.sqrt 3 := p22_bjf_sqrt3_le
    nlinarith
  have h1 : (b - a) * (sqrt3 / 4) - (b - a) / (4 * Real.sqrt 3)
      ≤ (b - a) / (2 * Real.sqrt 3) := by rw [hident]
  have h3 : (b - a) / (2 * Real.sqrt 3) = (b - a) * (1 / (2 * Real.sqrt 3)) := by
    field_simp
  have hpos2 : (0:ℝ) ≤ b - a := hab0
  have hfin : ((b:ℝ) - a) * (1 / (2 * Real.sqrt 3)) ≤ (b - a) * 2887 / 10000 := by
    have h2' : (125:ℝ) / 433 ≤ 2887 / 10000 := by norm_num
    have h3' : ((b:ℝ) - a) * (1 / (2 * Real.sqrt 3)) ≤ ((b:ℝ) - a) * (125 / 433) :=
      mul_le_mul_of_nonneg_left hrec hab0
    have h5' : ((b:ℝ) - a) * (2887 / 10000) = ((b:ℝ) - a) * 2887 / 10000 := by ring
    have h4' : ((b:ℝ) - a) * (125 / 433) ≤ ((b:ℝ) - a) * (2887 / 10000) :=
      mul_le_mul_of_nonneg_left h2' hab0
    linarith [h3', h4', h5']
  have hstep : ((b:ℝ) - a) * (sqrt3 / 4) - (Real.sqrt (1 - (a / 2) ^ 2)
      - Real.sqrt (1 - (b / 2) ^ 2)) / 2
      ≤ ((b:ℝ) - a) * (1 / (2 * Real.sqrt 3)) := by linarith [hWge, h1, h3]
  calc p22_bjf_T b - p22_bjf_T a
      = (b - a) * (sqrt3 / 4) - (Real.sqrt (1 - (a / 2) ^ 2)
          - Real.sqrt (1 - (b / 2) ^ 2)) / 2 := hTdiff
    _ ≤ ((b:ℝ) - a) * (1 / (2 * Real.sqrt 3)) := hstep
    _ ≤ ((b:ℝ) - a) * 2887 / 10000 := hfin

/-- chord between `a ≤ b` in `[1, h0]` with slope bound `kappa ≥ sqrt3/4 - a/(8r)`,
    `r ≥ √(1-(a/2)²)`. -/
private theorem p22_bjf_chord_b {a b r kappa : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b)
    (hb0 : b ≤ h0) (hr : Real.sqrt (1 - (a / 2) ^ 2) ≤ r) (hr0 : 0 < r)
    (hcle : sqrt3 / 4 - a / (8 * r) ≤ kappa) :
    p22_bjf_T b - p22_bjf_T a ≤ (b - a) * kappa := by
  have h126 : (h0:ℝ) = 126 / 100 := by norm_num [h0]
  have h2lt : (h0:ℝ) < 2 := by norm_num [h0]
  have ha0 : (0:ℝ) ≤ a := le_trans (by norm_num) ha1
  have hab0 : (0:ℝ) ≤ b - a := sub_nonneg.mpr hab
  have hTdiff := p22_bjf_Tdiff ha0 (le_trans ha0 hab)
  have hA0 : (0:ℝ) ≤ 1 - (a / 2) ^ 2 := by nlinarith
  have hB0 : (0:ℝ) ≤ 1 - (b / 2) ^ 2 := by nlinarith
  have hA0s : (0:ℝ) < 1 - (a / 2) ^ 2 :=
    p22_bjf_sq_sub_pos (by linarith : (a:ℝ) / 2 < 1) (by linarith : (0:ℝ) ≤ a / 2)
  have hB0s : (0:ℝ) < 1 - (b / 2) ^ 2 :=
    p22_bjf_sq_sub_pos (by linarith : (b:ℝ) / 2 < 1) (by linarith : (0:ℝ) ≤ b / 2)
  have hpos : (0:ℝ) < Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2) :=
    add_pos (Real.sqrt_pos.mpr hA0s) (Real.sqrt_pos.mpr hB0s)
  have hWsub : Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)
      = ((b:ℝ) ^ 2 - a ^ 2) / 4
        / (Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2)) := by
    rw [p22_bjf_sqrtAB (1 - (a / 2) ^ 2) (1 - (b / 2) ^ 2) hA0 hB0 hpos]
    have h4 : (1:ℝ) - (a / 2) ^ 2 - (1 - (b / 2) ^ 2) = ((b:ℝ) ^ 2 - a ^ 2) / 4 := by ring
    rw [h4]
  have hS : Real.sqrt (1 - (a / 2) ^ 2) + Real.sqrt (1 - (b / 2) ^ 2) ≤ 2 * r := by
    have h1 : Real.sqrt (1 - (b / 2) ^ 2) ≤ Real.sqrt (1 - (a / 2) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have h2 : Real.sqrt (1 - (a / 2) ^ 2) ≤ r := hr
    linarith
  have hWge : (Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)) / 2
      ≥ (b - a) * a / (8 * r) := by
    have hW2 : (Real.sqrt (1 - (a / 2) ^ 2) - Real.sqrt (1 - (b / 2) ^ 2)) / 2
        = ((b:ℝ) ^ 2 - a ^ 2) / (8 * (Real.sqrt (1 - (a / 2) ^ 2)
          + Real.sqrt (1 - (b / 2) ^ 2))) := by
      have hSne : (8:ℝ) * (Real.sqrt (1 - (a / 2) ^ 2)
          + Real.sqrt (1 - (b / 2) ^ 2)) ≠ 0 := by positivity
      rw [hWsub]
      field_simp
      ring
    have hstep1 : (b - a) * a * (8 * (Real.sqrt (1 - (a / 2) ^ 2)
        + Real.sqrt (1 - (b / 2) ^ 2))) ≤ (b - a) * a * (8 * (2 * r)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (mul_nonneg hab0 ha0)
    have e1 : (b:ℝ) ^ 2 - a ^ 2 = (b - a) * (a + b) := by ring
    have hstep2 : (b - a) * a * (8 * (2 * r)) ≤ ((b:ℝ) ^ 2 - a ^ 2) * (8 * r) := by
      rw [e1]
      have hr0' : (0:ℝ) ≤ r := le_of_lt hr0
      have hcore : (a:ℝ) * (8 * (2 * r)) ≤ (a + b) * (8 * r) := by
        have e2 : (a:ℝ) * (8 * (2 * r)) = (a * r) * 16 := by ring
        have e3 : (a + b) * (8 * r) = (a * r) * 8 + (b * r) * 8 := by ring
        rw [e2, e3]
        have hbr : (a:ℝ) * r ≤ b * r := mul_le_mul_of_nonneg_right hab hr0'
        linarith
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hcore hab0
    have h8S : (0:ℝ) < 8 * (Real.sqrt (1 - (a / 2) ^ 2)
        + Real.sqrt (1 - (b / 2) ^ 2)) := by positivity
    have h8rp : (0:ℝ) < 8 * r := by positivity
    have hcore : (a:ℝ) * (8 * (Real.sqrt (1 - (a / 2) ^ 2)
        + Real.sqrt (1 - (b / 2) ^ 2))) ≤ (a + b) * (8 * r) := by
      have hr0' : (0:ℝ) ≤ r := le_of_lt hr0
      have hsum' : (a + b) * (8 * r) = (a:ℝ) * (8 * r) + (b:ℝ) * (8 * r) := by ring
      rw [hsum']
      have habr : (a:ℝ) * (8 * r) ≤ (b:ℝ) * (8 * r) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
      have hS8 : (a:ℝ) * (8 * (Real.sqrt (1 - (a / 2) ^ 2)
          + Real.sqrt (1 - (b / 2) ^ 2))) ≤ (a:ℝ) * (8 * (2 * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by norm_num)) ha0
      have h16 : (a:ℝ) * (8 * (2 * r)) = (a:ℝ) * (8 * r) + (a:ℝ) * (8 * r) := by ring
      linarith [hS8, h16, habr]
    rw [ge_iff_le, hW2, le_div_iff₀ h8S, div_mul_eq_mul_div, div_le_iff₀ h8rp, e1,
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcore hab0
  have h1 : p22_bjf_T b - p22_bjf_T a
      ≤ (b - a) * (sqrt3 / 4) - (b - a) * a / (8 * r) := by
    linarith [hTdiff, hWge]
  have h2 : (b - a) * (sqrt3 / 4) - (b - a) * a / (8 * r) ≤ (b - a) * kappa := by
    have e2 : (b - a) * (sqrt3 / 4) - (b - a) * a / (8 * r)
        = (b - a) * (sqrt3 / 4 - a / (8 * r)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hcle hab0
  exact le_trans h1 h2

/-- `asn` increment bound (derivative majorized at the right end). -/
private theorem p22_bjf_asn_inc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    asn y - asn x ≤ (y - x) / Real.sqrt (1 - y ^ 2) := by
  show Real.arcsin y - Real.arcsin x ≤ _
  have hyQ : (0:ℝ) < 1 - y ^ 2 := p22_bjf_sq_sub_pos (by linarith) (le_trans hx hxy)
  have hle : ∀ t ∈ Set.Icc x y,
      1 / Real.sqrt (1 - t ^ 2) ≤ 1 / Real.sqrt (1 - y ^ 2) := by
    intro t ht
    obtain ⟨ht0, hty⟩ := ht
    have hQt : (0:ℝ) < 1 - t ^ 2 := by nlinarith
    have hsle : Real.sqrt (1 - y ^ 2) ≤ Real.sqrt (1 - t ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hyQ) hsle
  have hcpol : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Set.uIcc x y) := by fun_prop
  have hcon : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2)) (Set.uIcc x y) := by
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn hcpol) ?_
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    obtain ⟨ht0, hty⟩ := ht
    have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
    simpa using ne_of_gt (Real.sqrt_pos.mpr hp)
  have hint : ∫ t in x..y, 1 / Real.sqrt (1 - t ^ 2) = asn y - asn x := by
    have hderiv : ∀ t ∈ Set.uIcc x y, HasDerivAt asn (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      obtain ⟨ht0, hty⟩ := ht
      exact Real.hasDerivAt_arcsin (x := t) (by nlinarith) (by nlinarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcon.intervalIntegrable]
  have hcon2 : ContinuousOn (fun _ : ℝ => 1 / Real.sqrt (1 - y ^ 2)) (Set.uIcc x y) := by
    fun_prop
  have hi1 : IntervalIntegrable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2))
      MeasureTheory.volume x y := hcon.intervalIntegrable
  have hi2 : IntervalIntegrable (fun _ : ℝ => 1 / Real.sqrt (1 - y ^ 2))
      MeasureTheory.volume x y := hcon2.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (by nlinarith) hi1 hi2 hle
  have hconst : ∫ t in x..y, (1:ℝ) / Real.sqrt (1 - y ^ 2)
      = (y - x) / Real.sqrt (1 - y ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hint, hconst] at hmono
  exact hmono

/-- Phi-window slide: `2k*(asn y - asn x) ≤ 2k*S*phi` from the Phi-certificate
    `phi²(1-(tau*sig)²) ≥ sig²`, `y = T h*sin(pi/k) ≤ tau*sig < 1`, `y - x ≤ S*sig`. -/
private theorem p22_bjf_incle {k : ℕ} {h x y sig tau phi S : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y = p22_bjf_T h * Real.sin (Real.pi / k))
    (hT0 : 0 ≤ p22_bjf_T h) (hy1 : y < 1) (hTtau : p22_bjf_T h ≤ tau)
    (htau0 : 0 ≤ tau) (hsub : y - x ≤ S * sig) (hS0 : 0 ≤ S)
    (hsin0 : 0 ≤ Real.sin (Real.pi / k)) (hsig : Real.sin (Real.pi / k) ≤ sig)
    (hphiP : 0 < phi) (hQ0p : 0 < 1 - (tau * sig) ^ 2)
    (hphi : (1 - (tau * sig) ^ 2) * phi ^ 2 ≥ sig ^ 2) :
    2 * (k:ℝ) * (asn y - asn x) ≤ 2 * (k:ℝ) * S * phi := by
  have hy0 : (0:ℝ) ≤ y := by rw [hy]; exact mul_nonneg hT0 hsin0
  have hinc := p22_bjf_asn_inc hx0 hxy hy1
  have hy2 : y ^ 2 ≤ (tau * sig) ^ 2 := by
    rw [hy]
    refine pow_le_pow_left₀ (mul_nonneg hT0 hsin0) ?_ 2
    exact mul_le_mul hTtau hsig hsin0 htau0
  have hQ : (0:ℝ) < 1 - y ^ 2 := p22_bjf_sq_sub_pos (by linarith) hy0
  have hsqrt1 : Real.sqrt (1 - y ^ 2) ≥ Real.sqrt (1 - (tau * sig) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsq1 : (sig / phi) ^ 2 ≤ 1 - (tau * sig) ^ 2 := by
    have hpow : (sig / phi) ^ 2 = sig ^ 2 / phi ^ 2 := by rw [div_pow]
    rw [hpow]
    exact (div_le_iff₀ (by nlinarith [hphiP])).mpr (by linarith)
  have hsig0 : (0:ℝ) ≤ sig := le_trans hsin0 hsig
  have hsq2 : sig / phi ≤ Real.sqrt (1 - (tau * sig) ^ 2) :=
    (Real.le_sqrt (div_nonneg hsig0 (le_of_lt hphiP)) (le_of_lt hQ0p)).mpr hsq1
  have hsigle : (sig:ℝ) ≤ phi * Real.sqrt (1 - y ^ 2) := by
    have h3 : (sig:ℝ)/phi ≤ Real.sqrt (1 - y ^ 2) := le_trans hsq2 hsqrt1
    have h4 : (sig:ℝ) = phi * (sig / phi) := by field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 (le_of_lt hphiP)
  have hstep : (y - x) / Real.sqrt (1 - y ^ 2) ≤ S * phi := by
    have hchain : y - x ≤ (S * phi) * Real.sqrt (1 - y ^ 2) := by
      have hs1 : y - x ≤ S * (phi * Real.sqrt (1 - y ^ 2)) := by
        calc y - x ≤ S * sig := hsub
          _ ≤ S * (phi * Real.sqrt (1 - y ^ 2)) := mul_le_mul_of_nonneg_left hsigle hS0
      have hrw : S * (phi * Real.sqrt (1 - y ^ 2)) = (S * phi) * Real.sqrt (1 - y ^ 2) := by
        ring
      rw [hrw] at hs1
      exact hs1
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).mpr hchain
  calc 2 * (k:ℝ) * (asn y - asn x)
      ≤ 2 * (k:ℝ) * ((y - x) / Real.sqrt (1 - y ^ 2)) :=
        mul_le_mul_of_nonneg_left hinc (by positivity)
    _ ≤ 2 * (k:ℝ) * (S * phi) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 2 * (k:ℝ) * S * phi := by ring

/-- quadratic majorant: `asn w ≤ w+w³/6+w⁵/10` for `w² ≤ 17/64`. -/
private theorem p22_bjf_asn_quad {w : ℝ} (hw : 0 ≤ w) (hwu : w ^ 2 ≤ 17 / 64) :
    asn w ≤ w + w ^ 3 / 6 + w ^ 5 / 10 := by
  show Real.arcsin w ≤ _
  have hdom : ∀ t ∈ Set.Icc (0:ℝ) w,
      1 / Real.sqrt (1 - t ^ 2) ≤ 1 + ((1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) := by
    intro t ht
    obtain ⟨ht0, htw⟩ := ht
    have hu : t ^ 2 ≤ (17:ℝ) / 64 := by nlinarith
    have hu0 : (0:ℝ) ≤ t ^ 2 := by nlinarith
    have hQ : 0 < 1 - t ^ 2 := by nlinarith
    have hu2p : (0:ℝ) ≤ t ^ 4 := by
      have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 2)
    have hu2 : t ^ 4 ≤ (17:ℝ)/64 * t ^ 2 := by
      have e : t ^ 4 = t ^ 2 * t ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hu0
    have hu3 : t ^ 6 ≤ (17:ℝ)/64 * t ^ 4 := by
      have e : t ^ 6 = t ^ 2 * t ^ 4 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hu2p
    have hcert : 1 - 3 * t ^ 2 - t ^ 4 - t ^ 6 ≥ 0 := by linarith
    have hkey : (1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) ^ 2 * (1 - t ^ 2) ≥ 1 := by
      have hex : (1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) ^ 2 * (1 - t ^ 2)
          = 1 + t ^ 4 * (1 - 3 * t ^ 2 - t ^ 4 - t ^ 6) / 4 := by ring
      rw [hex]
      exact le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (by nlinarith) hcert) (by norm_num : (0:ℝ) ≤ 4))
    have hP : (0:ℝ) < 1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4 := by nlinarith
    have hge : (0:ℝ) ≤ 1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4 := le_of_lt hP
    have hsq : (1:ℝ) ≤ (1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) * Real.sqrt (1 - t ^ 2) := by
      have hQnn : (0:ℝ) ≤ 1 - t ^ 2 := le_of_lt hQ
      have h2 : (1:ℝ) ≤ Real.sqrt ((1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) ^ 2
          * (1 - t ^ 2)) := le_trans (by rw [Real.sqrt_one]) (Real.sqrt_le_sqrt hkey)
      have h3 : Real.sqrt ((1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) ^ 2 * (1 - t ^ 2))
          = (1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4) * Real.sqrt (1 - t ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg (1 + (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4)),
          Real.sqrt_sq hge]
      rw [← h3]; exact h2
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).mpr (by linarith [hsq])
  have hcpol : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Set.uIcc (0:ℝ) w) := by fun_prop
  have hcon : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2))
      (Set.uIcc (0:ℝ) w) := by
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn hcpol) ?_
    intro t ht
    rw [Set.uIcc_of_le hw] at ht
    obtain ⟨ht0, htw⟩ := ht
    have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
    simpa using ne_of_gt (Real.sqrt_pos.mpr hp)
  have hint : ∫ t in (0:ℝ)..w, 1 / Real.sqrt (1 - t ^ 2) = asn w := by
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) w, HasDerivAt asn (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hw] at ht
      obtain ⟨ht0, htw⟩ := ht
      exact Real.hasDerivAt_arcsin (x := t) (by nlinarith) (by nlinarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcon.intervalIntegrable]
    simp [asn, Real.arcsin_zero]
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 2) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hbase4 : IntervalIntegrable (fun t : ℝ => t ^ 4) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 4) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hc1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => 1) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hI2 : IntervalIntegrable (fun t : ℝ =>
      (1:ℝ) + ((1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4)) MeasureTheory.volume (0:ℝ) w :=
    hc1.add ((hbase.const_mul (1/2)).add (hbase4.const_mul (1/2)))
  have hmono := intervalIntegral.integral_mono_on (by nlinarith) hcon.intervalIntegrable
    hI2 hdom
  have hpow : ∫ t in (0:ℝ)..w, (1:ℝ) + ((1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4)
      = w + w ^ 3 / 6 + w ^ 5 / 10 := by
    rw [intervalIntegral.integral_add hc1
      (show IntervalIntegrable (fun t : ℝ => (1:ℝ)/2 * t ^ 2 + (1:ℝ)/2 * t ^ 4)
        MeasureTheory.volume (0:ℝ) w from (hbase.const_mul (1/2)).add (hbase4.const_mul (1/2))),
      intervalIntegral.integral_add (hbase.const_mul (1/2)) (hbase4.const_mul (1/2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    ring
  rw [hint] at hmono
  rw [hpow] at hmono
  exact hmono





/-- septic majorant: `asn w ≤ w+w³/6+w⁵/10+3w⁷/28` for `w² ≤ 7/10`.
    Certificate: `(1+u/2+u²/2+3u³/4)²(1-u) = 1 + u²(1/4+3u/4-u²-u³/4-3u⁴/16-9u⁵/16)`. -/
private theorem p22_bjf_asn_sept {w : ℝ} (hw : 0 ≤ w) (hwu : w ^ 2 ≤ 7 / 10) :
    asn w ≤ w + w ^ 3 / 6 + w ^ 5 / 10 + 3 * w ^ 7 / 28 := by
  show Real.arcsin w ≤ _
  have hdom : ∀ t ∈ Set.Icc (0:ℝ) w,
      1 / Real.sqrt (1 - t ^ 2)
      ≤ 1 + ((1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6)) := by
    intro t ht
    obtain ⟨ht0, htw⟩ := ht
    have hu0 : (0:ℝ) ≤ t ^ 2 := by nlinarith
    have hu : t ^ 2 ≤ (7:ℝ) / 10 := by nlinarith
    have hQ : 0 < 1 - t ^ 2 := by nlinarith
    have hp2 : (0:ℝ) ≤ t ^ 4 := by
      have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 2)
    have hp3 : (0:ℝ) ≤ t ^ 6 := by
      have e : t ^ 6 = (t ^ 3) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 3)
    have hp4 : (0:ℝ) ≤ t ^ 8 := by
      have e : t ^ 8 = (t ^ 4) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 4)
    have hp5 : (0:ℝ) ≤ t ^ 10 := by
      have e : t ^ 10 = (t ^ 5) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 5)
    have h2 : t ^ 4 ≤ (7:ℝ)/10 * t ^ 2 := by
      have e : t ^ 4 = t ^ 2 * t ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hu0
    have h3 : t ^ 6 ≤ (7:ℝ)/10 * t ^ 4 := by
      have e : t ^ 6 = t ^ 2 * t ^ 4 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp2
    have h4 : t ^ 8 ≤ (7:ℝ)/10 * t ^ 6 := by
      have e : t ^ 8 = t ^ 2 * t ^ 6 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp3
    have h5 : t ^ 10 ≤ (7:ℝ)/10 * t ^ 8 := by
      have e : t ^ 10 = t ^ 2 * t ^ 8 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp4
    have hcert : (1:ℝ)/4 + 3 * t ^ 2 / 4 - t ^ 4 - t ^ 6 / 4 - 3 * t ^ 8 / 16
        - 9 * t ^ 10 / 16 ≥ 0 := by linarith
    have hkey : (1 + (1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6)) ^ 2
        * (1 - t ^ 2) ≥ 1 := by
      have hex : (1 + (1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6)) ^ 2
          * (1 - t ^ 2)
          = 1 + t ^ 4 * ((1:ℝ)/4 + 3 * t ^ 2 / 4 - t ^ 4 - t ^ 6 / 4 - 3 * t ^ 8 / 16
            - 9 * t ^ 10 / 16) := by ring
      rw [hex]
      exact le_add_of_nonneg_right (mul_nonneg hp2 hcert)
    have hP : (0:ℝ) < 1 + (1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6) := by
      nlinarith
    have hge : (0:ℝ) ≤ 1 + (1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6) :=
      le_of_lt hP
    have hsq : (1:ℝ) ≤ (1 + (1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6))
        * Real.sqrt (1 - t ^ 2) := by
      have hQnn : (0:ℝ) ≤ 1 - t ^ 2 := le_of_lt hQ
      have h2' : (1:ℝ) ≤ Real.sqrt ((1 + (1:ℝ)/2 * t ^ 2
          + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6)) ^ 2 * (1 - t ^ 2)) :=
        le_trans (by rw [Real.sqrt_one]) (Real.sqrt_le_sqrt hkey)
      have h3' : Real.sqrt ((1 + (1:ℝ)/2 * t ^ 2
          + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6)) ^ 2 * (1 - t ^ 2))
          = (1 + (1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6))
            * Real.sqrt (1 - t ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg (1 + (1:ℝ)/2 * t ^ 2
          + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6))), Real.sqrt_sq hge]
      rw [← h3']; exact h2'
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).mpr (by linarith [hsq])
  have hcpol : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Set.uIcc (0:ℝ) w) := by fun_prop
  have hcon : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2))
      (Set.uIcc (0:ℝ) w) := by
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn hcpol) ?_
    intro t ht
    rw [Set.uIcc_of_le hw] at ht
    obtain ⟨ht0, htw⟩ := ht
    have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
    simpa using ne_of_gt (Real.sqrt_pos.mpr hp)
  have hint : ∫ t in (0:ℝ)..w, 1 / Real.sqrt (1 - t ^ 2) = asn w := by
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) w, HasDerivAt asn (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hw] at ht
      obtain ⟨ht0, htw⟩ := ht
      exact Real.hasDerivAt_arcsin (x := t) (by nlinarith) (by nlinarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcon.intervalIntegrable]
    simp [asn, Real.arcsin_zero]
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 2) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hbase4 : IntervalIntegrable (fun t : ℝ => t ^ 4) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 4) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hbase6 : IntervalIntegrable (fun t : ℝ => t ^ 6) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 6) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hc1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => 1) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hI2 : IntervalIntegrable (fun t : ℝ =>
      (1:ℝ) + ((1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6)))
      MeasureTheory.volume (0:ℝ) w :=
    hc1.add ((hbase.const_mul (1/2)).add ((hbase4.const_mul (1/2)).add
      (hbase6.const_mul (3/4))))
  have hmono := intervalIntegral.integral_mono_on (by nlinarith) hcon.intervalIntegrable
    hI2 hdom
  have hpow : ∫ t in (0:ℝ)..w, (1:ℝ) + ((1:ℝ)/2 * t ^ 2 + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6))
      = w + w ^ 3 / 6 + w ^ 5 / 10 + 3 * w ^ 7 / 28 := by
    rw [intervalIntegral.integral_add hc1
      (show IntervalIntegrable (fun t : ℝ => (1:ℝ)/2 * t ^ 2
        + ((1:ℝ)/2 * t ^ 4 + (3:ℝ)/4 * t ^ 6))
        MeasureTheory.volume (0:ℝ) w
        from (hbase.const_mul (1/2)).add ((hbase4.const_mul (1/2)).add
          (hbase6.const_mul (3/4)))),
      intervalIntegral.integral_add (hbase.const_mul (1/2))
        ((hbase4.const_mul (1/2)).add (hbase6.const_mul (3/4))),
      intervalIntegral.integral_add (hbase4.const_mul (1/2)) (hbase6.const_mul (3/4)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    ring
  rw [hint] at hmono
  rw [hpow] at hmono
  exact hmono


/-- arcsin series bound with inflated 9th-order term (tail `≤ d₄u⁴/(1-u)`,
    `d₄ = 35/128`, window `u ≤ 3/8`):
    `asn w ≤ w+w³/6+3w⁵/40+5w⁷/112+7w⁹/144` for `w² ≤ 3/8`.
    Certificate: `(1+u/2+3u²/8+5u³/16+7u⁴/16)²(1-u)
      = 1 + 21u⁴/64 - 21u⁵/32 - 63u⁶/256 - 39u⁷/256 - 21u⁸/256 - 49u⁹/256 ≥ 1`
    on `u ≤ 3/8` (exact-rational/LP-checked). -/
private theorem p22_bjf_asn_ser4 {w : ℝ} (hw : 0 ≤ w) (hwu : w ^ 2 ≤ 3 / 8) :
    asn w ≤ w + w ^ 3 / 6 + 3 * w ^ 5 / 40 + 5 * w ^ 7 / 112 + 7 * w ^ 9 / 144 := by
  show Real.arcsin w ≤ _
  have hdom : ∀ t ∈ Set.Icc (0:ℝ) w,
      1 / Real.sqrt (1 - t ^ 2)
      ≤ 1 + ((1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4 + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) := by
    intro t ht
    obtain ⟨ht0, htw⟩ := ht
    have hu0 : (0:ℝ) ≤ t ^ 2 := by nlinarith
    have hu : t ^ 2 ≤ (3:ℝ) / 8 := by nlinarith
    have hQ : 0 < 1 - t ^ 2 := by nlinarith
    have hp2 : (0:ℝ) ≤ t ^ 4 := by
      have e : t ^ 4 = (t ^ 2) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 2)
    have hp3 : (0:ℝ) ≤ t ^ 6 := by
      have e : t ^ 6 = (t ^ 3) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 3)
    have hp4 : (0:ℝ) ≤ t ^ 8 := by
      have e : t ^ 8 = (t ^ 4) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 4)
    have hp5 : (0:ℝ) ≤ t ^ 10 := by
      have e : t ^ 10 = (t ^ 5) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 5)
    have hp6 : (0:ℝ) ≤ t ^ 12 := by
      have e : t ^ 12 = (t ^ 6) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 6)
    have hp7 : (0:ℝ) ≤ t ^ 14 := by
      have e : t ^ 14 = (t ^ 7) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 7)
    have hp8 : (0:ℝ) ≤ t ^ 16 := by
      have e : t ^ 16 = (t ^ 8) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 8)
    have hp9 : (0:ℝ) ≤ t ^ 18 := by
      have e : t ^ 18 = (t ^ 9) ^ 2 := by ring
      rw [e]; exact sq_nonneg (t ^ 9)
    have h2 : t ^ 4 ≤ (3:ℝ)/8 * t ^ 2 := by
      have e : t ^ 4 = t ^ 2 * t ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hu0
    have h3 : t ^ 6 ≤ (3:ℝ)/8 * t ^ 4 := by
      have e : t ^ 6 = t ^ 2 * t ^ 4 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp2
    have h4 : t ^ 8 ≤ (3:ℝ)/8 * t ^ 6 := by
      have e : t ^ 8 = t ^ 2 * t ^ 6 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp3
    have h5 : t ^ 10 ≤ (3:ℝ)/8 * t ^ 8 := by
      have e : t ^ 10 = t ^ 2 * t ^ 8 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp4
    have h6 : t ^ 12 ≤ (3:ℝ)/8 * t ^ 10 := by
      have e : t ^ 12 = t ^ 2 * t ^ 10 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp5
    have h7 : t ^ 14 ≤ (3:ℝ)/8 * t ^ 12 := by
      have e : t ^ 14 = t ^ 2 * t ^ 12 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp6
    have h8 : t ^ 16 ≤ (3:ℝ)/8 * t ^ 14 := by
      have e : t ^ 16 = t ^ 2 * t ^ 14 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp7
    have h9 : t ^ 18 ≤ (3:ℝ)/8 * t ^ 16 := by
      have e : t ^ 18 = t ^ 2 * t ^ 16 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hu hp8
    have hcert : (0:ℝ) ≤ (21:ℝ)/64 * t ^ 8 - (21:ℝ)/32 * t ^ 10 - (63:ℝ)/256 * t ^ 12
        - (39:ℝ)/256 * t ^ 14 - (21:ℝ)/256 * t ^ 16 - (49:ℝ)/256 * t ^ 18 := by
      linarith
    have hkey : (1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
        + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) ^ 2 * (1 - t ^ 2) ≥ 1 := by
      have hex : (1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
          + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) ^ 2 * (1 - t ^ 2)
          = 1 + (21:ℝ)/64 * t ^ 8 - (21:ℝ)/32 * t ^ 10 - (63:ℝ)/256 * t ^ 12
            - (39:ℝ)/256 * t ^ 14 - (21:ℝ)/256 * t ^ 16 - (49:ℝ)/256 * t ^ 18 := by
        ring
      rw [hex]
      linarith
    have hP : (0:ℝ) < 1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
        + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8)) := by
      nlinarith
    have hge : (0:ℝ) ≤ 1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
        + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8)) := le_of_lt hP
    have hsq : (1:ℝ) ≤ (1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
        + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) * Real.sqrt (1 - t ^ 2) := by
      have hQnn : (0:ℝ) ≤ 1 - t ^ 2 := le_of_lt hQ
      have h2' : (1:ℝ) ≤ Real.sqrt ((1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
          + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) ^ 2 * (1 - t ^ 2)) :=
        le_trans (by rw [Real.sqrt_one]) (Real.sqrt_le_sqrt hkey)
      have h3' : Real.sqrt ((1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
          + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) ^ 2 * (1 - t ^ 2))
          = (1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
            + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8))) * Real.sqrt (1 - t ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg (1 + (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
          + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8)))), Real.sqrt_sq hge]
      rw [← h3']; exact h2'
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).mpr (by linarith [hsq])
  have hcpol : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Set.uIcc (0:ℝ) w) := by fun_prop
  have hcon : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 2))
      (Set.uIcc (0:ℝ) w) := by
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn hcpol) ?_
    intro t ht
    rw [Set.uIcc_of_le hw] at ht
    obtain ⟨ht0, htw⟩ := ht
    have hp : (0:ℝ) < 1 - t ^ 2 := by nlinarith
    simpa using ne_of_gt (Real.sqrt_pos.mpr hp)
  have hint : ∫ t in (0:ℝ)..w, 1 / Real.sqrt (1 - t ^ 2) = asn w := by
    have hderiv : ∀ t ∈ Set.uIcc (0:ℝ) w, HasDerivAt asn (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hw] at ht
      obtain ⟨ht0, htw⟩ := ht
      exact Real.hasDerivAt_arcsin (x := t) (by nlinarith) (by nlinarith)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcon.intervalIntegrable]
    simp [asn, Real.arcsin_zero]
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 2) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hbase4 : IntervalIntegrable (fun t : ℝ => t ^ 4) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 4) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hbase6 : IntervalIntegrable (fun t : ℝ => t ^ 6) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 6) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hbase8 : IntervalIntegrable (fun t : ℝ => t ^ 8) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => t ^ 8) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hc1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume (0:ℝ) w :=
    ContinuousOn.intervalIntegrable (u := fun t : ℝ => 1) (a := (0:ℝ)) (b := w) (by fun_prop)
  have hI2 : IntervalIntegrable (fun t : ℝ =>
      (1:ℝ) + ((1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
        + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8)))) MeasureTheory.volume (0:ℝ) w :=
    hc1.add ((hbase.const_mul (1/2)).add ((hbase4.const_mul (3/8)).add
      ((hbase6.const_mul (5/16)).add (hbase8.const_mul (7/16)))))
  have hmono := intervalIntegral.integral_mono_on (by nlinarith) hcon.intervalIntegrable
    hI2 hdom
  have hpow : ∫ t in (0:ℝ)..w, (1:ℝ) + ((1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
      + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8)))
      = w + w ^ 3 / 6 + 3 * w ^ 5 / 40 + 5 * w ^ 7 / 112 + 7 * w ^ 9 / 144 := by
    rw [intervalIntegral.integral_add hc1
      (show IntervalIntegrable (fun t : ℝ => (1:ℝ)/2 * t ^ 2 + ((3:ℝ)/8 * t ^ 4
        + ((5:ℝ)/16 * t ^ 6 + (7:ℝ)/16 * t ^ 8)))
        MeasureTheory.volume (0:ℝ) w
        from (hbase.const_mul (1/2)).add ((hbase4.const_mul (3/8)).add
          ((hbase6.const_mul (5/16)).add (hbase8.const_mul (7/16))))),
      intervalIntegral.integral_add (hbase.const_mul (1/2))
        ((hbase4.const_mul (3/8)).add
          ((hbase6.const_mul (5/16)).add (hbase8.const_mul (7/16)))),
      intervalIntegral.integral_add (hbase4.const_mul (3/8))
        ((hbase6.const_mul (5/16)).add (hbase8.const_mul (7/16))),
      intervalIntegral.integral_add (hbase6.const_mul (5/16)) (hbase8.const_mul (7/16)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow,
      integral_pow]
    ring
  rw [hint] at hmono
  rw [hpow] at hmono
  exact hmono


/-- shared: `sin(pi/k) ≥ 0` for `k ≥ 1`. -/
private theorem p22_bjf_sinpos {k : ℕ} (hk : 1 ≤ k) : 0 ≤ Real.sin (Real.pi / k) := by
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hk
  refine Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le hk0.le) ?_
  have h1 : Real.pi / k ≤ Real.pi / 1 :=
    p22_div_le_div_real_left (le_of_lt Real.pi_pos) (by norm_num) (by exact_mod_cast hk)
  linarith

/-- shared: `T h ≤ 235273/250000` on `[1, h0]` (= `√3/2 + 0.26*2887/10⁴`). -/
private theorem p22_bjf_hTbound {h : ℝ} (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    p22_bjf_T h ≤ 235273 / 250000 := by
  have h126 : (h0:ℝ) = 126 / 100 := by norm_num [h0]
  have hch := p22_bjf_chord (a := 1) (b := h) (le_refl 1) hh1 hh0
  have hT1 : p22_bjf_T 1 = sqrt3 / 2 := p22_bjf_T1
  have hs := p22_bjf_sqrt3_half
  rw [hT1] at hch
  have h26 : (h0:ℝ) - 1 = 26 / 100 := by rw [h126]; norm_num
  have hsub : ((h:ℝ) - 1) * 2887 / 10000 ≤ ((h0:ℝ) - 1) * 2887 / 10000 := by
    refine p22_div_le_div_right (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hsub2 : ((h0:ℝ) - 1) * 2887 / 10000 = 26 / 100 * 2887 / 10000 := by rw [h26]
  linarith

/-- Phi-window certificate for the tail (`k ≥ 12`): monotone reduction to the
`k = 12` worst case + exact rational check. -/
private theorem p22_bjf_tail_phi (k : ℕ) (hk : 12 ≤ k) :
    ((1:ℝ) - ((235273:ℝ) / 250000 * ((31416:ℝ) / 10000 / k)) ^ 2)
      * ((270126977:ℝ) / 1000000000) ^ 2 ≥ ((31416:ℝ) / 10000 / k) ^ 2 := by
  have hk1 : ((k:ℝ)) ≥ 12 := by exact_mod_cast hk
  have hsp : (0:ℝ) ≤ (31416:ℝ)/10000/k :=
    div_nonneg (by norm_num) (le_of_lt (by exact_mod_cast lt_of_lt_of_le (by norm_num) hk))
  have hs : (31416:ℝ)/10000/k ≤ (31416:ℝ)/10000/12 :=
    p22_div_le_div_real_left (by norm_num) (by norm_num) hk1
  have hs2 : ((31416:ℝ)/10000/k)^2 ≤ ((31416:ℝ)/10000/12)^2 :=
    pow_le_pow_left₀ hsp hs 2
  have hτp : (0:ℝ) ≤ (235273:ℝ)/250000*(31416/10000/k) := by positivity
  have hτ : ((235273:ℝ)/250000*(31416/10000/k))^2
      ≤ ((235273:ℝ)/250000*(31416/10000/12))^2 :=
    pow_le_pow_left₀ hτp (mul_le_mul_of_nonneg_left hs (by positivity)) 2
  have hkey : ((270126977:ℝ)/1000000000)^2
      - ((270126977:ℝ)/1000000000)^2 * (((235273:ℝ)/250000)*((31416:ℝ)/10000/12))^2
      ≥ ((31416:ℝ)/10000/12)^2 := by norm_num
  have hφp : (0:ℝ) ≤ ((270126977:ℝ)/1000000000) ^ 2 := by positivity
  have hsub' : (1:ℝ) - ((235273:ℝ)/250000*(31416/10000/12))^2
      ≤ (1:ℝ) - ((235273:ℝ)/250000*(31416/10000/k))^2 := by linarith [hτ]
  have hstep := mul_le_mul_of_nonneg_right hsub' hφp
  have hkey2 : (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
      * ((270126977:ℝ)/1000000000) ^ 2 ≥ ((31416:ℝ)/10000/12)^2 := by
    have he : ((270126977:ℝ)/1000000000)^2
          - ((270126977:ℝ)/1000000000)^2 * (((235273:ℝ)/250000)*((31416:ℝ)/10000/12))^2
        = (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
          * ((270126977:ℝ)/1000000000) ^ 2 := by
      ring
    have hk := hkey
    rw [he] at hk
    exact hk
  calc (1 - ((235273:ℝ)/250000*(31416/10000/k))^2)
      * ((270126977:ℝ)/1000000000) ^ 2
      ≥ (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
        * ((270126977:ℝ)/1000000000) ^ 2 := by rw [ge_iff_le]; exact hstep
    _ ≥ ((31416:ℝ)/10000/12)^2 := by rw [ge_iff_le]; exact hkey2
    _ ≥ ((31416:ℝ)/10000/k)^2 := by rw [ge_iff_le]; exact hs2

/-- tail slide-budget (k-cancellation): with the tail Phi `phi0*12/k` the
budget is `0.26*24*C*phi0 = 0.4867 <= 2*pi - 5.777` (exact check). -/
private theorem p22_bjf_tail_mono (k : ℕ) (hk : 12 ≤ k) :
    ((126:ℝ)/100 - 1) * (2 * (k:ℝ) * (2887 / 10000)
        * ((270126977:ℝ)/1000000000 * 12 / (k:ℝ)))
      ≤ 2 * Real.pi - 5777 / 1000 := by
  have hk0 : ((k:ℝ)) ≠ 0 := by positivity
  have hcancel : ((126:ℝ)/100 - 1) * (2 * (k:ℝ) * (2887 / 10000)
      * ((270126977:ℝ)/1000000000 * 12 / (k:ℝ)))
      = ((126:ℝ)/100 - 1) * (24 * (2887 / 10000)
        * ((270126977:ℝ)/1000000000)) := by
    field_simp <;> norm_num
  have hnum : ((126:ℝ)/100 - 1) * (24 * (2887 / 10000)
      * ((270126977:ℝ)/1000000000)) ≤ 506 / 1000 := by norm_num
  have hπ : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by
    have := Real.pi_gt_d4
    linarith
  linarith [hcancel, hnum, hπ]

/-- single-piece slide route (`k ≥ 7`): case split `2k*C*phi ≤ LF`; the
LF-dominated case telescopes to 0.506, the other uses the h0-budget `hmono`. -/
private theorem p22_bjf_route1 {k : ℕ} {h sig phi : ℝ} (hh1 : 1 ≤ h) (hh0 : h ≤ h0)
    (hwin : (2:ℝ)*k*asn ((sqrt3/2)*Real.sin (Real.pi/k)) ≤ 5.186 + 0.0331*k)
    (hsin0 : 0 ≤ Real.sin (Real.pi / k)) (hsig : Real.sin (Real.pi / k) ≤ sig)
    (hTb : p22_bjf_T h ≤ 235273 / 250000) (hT0 : 0 ≤ p22_bjf_T h)
    (hQ1 : (235273:ℝ)/250000 * sig < 1)
    (hQ0p : 0 < 1 - (235273 / 250000 * sig) ^ 2)
    (hphi : (1 - (235273 / 250000 * sig) ^ 2) * phi ^ 2 ≥ sig ^ 2) (hphiP : 0 < phi)
    (hmono : ((126:ℝ)/100 - 1) * (2 * k * (2887 / 10000) * phi) ≤ 2 * Real.pi - 5777 / 1000) :
    (0.591 - 0.0331 * k + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (k:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / k)) := by
  have h126 : (h0:ℝ) = 126 / 100 := by norm_num [h0]
  have hpos126 : (0:ℝ) ≤ 126 / 100 - h := by linarith [h126, hh0]
  have hlf : (0.506:ℝ) * lfun h = (253 / 130) * (126 / 100 - h) := by
    have h1 : lfun h = (h0 - h) / (h0 - 1) := rfl
    have h2 : (h0:ℝ) - 1 = 26 / 100 := by rw [h126]; norm_num
    rw [h1, h2, h126]
    field_simp
    ring
  have hv1 : 0 ≤ (sqrt3:ℝ)/2 * Real.sin (Real.pi/k) :=
    mul_nonneg (by unfold sqrt3; positivity) hsin0
  have hxy0 := p22_bjf_Tmono (a := 1) (b := h) (le_refl 1) hh1 hh0
  rw [p22_bjf_T1] at hxy0
  have hxy : (sqrt3:ℝ)/2 * Real.sin (Real.pi/k)
      ≤ p22_bjf_T h * Real.sin (Real.pi / k) :=
    mul_le_mul_of_nonneg_right hxy0 hsin0
  have hy1 : p22_bjf_T h * Real.sin (Real.pi/k) < 1 := by
    have h1 : p22_bjf_T h * Real.sin (Real.pi/k) ≤ (235273:ℝ)/250000 * sig :=
      mul_le_mul hTb hsig hsin0 (by positivity)
    linarith
  have hch1 := p22_bjf_chord (a := 1) (b := h) (le_refl 1) hh1 hh0
  have hS0 : (0:ℝ) ≤ (h - 1) * 2887 / 10000 := by
    linarith [sub_nonneg.mpr hh1]
  have hsub1 : p22_bjf_T h * Real.sin (Real.pi / k)
      - (sqrt3:ℝ)/2 * Real.sin (Real.pi / k)
      ≤ ((h:ℝ) - 1) * 2887 / 10000 * sig := by
    have e0 : p22_bjf_T h * Real.sin (Real.pi / k)
        - (sqrt3:ℝ)/2 * Real.sin (Real.pi / k)
        = (p22_bjf_T h - p22_bjf_T 1) * Real.sin (Real.pi / k) := by
      rw [p22_bjf_T1]; ring
    rw [e0]
    calc (p22_bjf_T h - p22_bjf_T 1) * Real.sin (Real.pi / k)
        ≤ ((h:ℝ) - 1) * 2887 / 10000 * Real.sin (Real.pi / k) :=
          mul_le_mul_of_nonneg_right (by linarith [hch1]) hsin0
      _ ≤ ((h:ℝ) - 1) * 2887 / 10000 * sig := by
          refine mul_le_mul_of_nonneg_left hsig ?_
          linarith [sub_nonneg.mpr hh1]
  have hinc := p22_bjf_incle (k := k) (h := h) (x := (sqrt3:ℝ)/2 * Real.sin (Real.pi/k))
    (y := p22_bjf_T h * Real.sin (Real.pi / k)) (sig := sig) (tau := 235273 / 250000)
    (phi := phi) (S := (h - 1) * 2887 / 10000)
    hv1 hxy rfl hT0 hy1 hTb (by norm_num) hsub1 hS0 hsin0 hsig
    hphiP hQ0p hphi
  have hπ : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by
    have := Real.pi_gt_d4
    linarith
  have eM : (2:ℝ) * (k:ℝ) * ((h - 1) * 2887 / 10000) * phi
      = (h - 1) * (2 * k * (2887 / 10000) * phi) := by ring
  have hsplit : (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k))
      = 2 * k * asn ((sqrt3 / 2) * Real.sin (Real.pi / k))
        + (2 * (k:ℝ) * (asn (p22_bjf_T h * Real.sin (Real.pi / k))
          - asn ((sqrt3 / 2) * Real.sin (Real.pi / k)))) := by ring
  rw [hlf]
  rcases le_or_gt (2 * k * (2887 / 10000) * phi) (253 / 130) with hc | hc
  · have h5 : (h - 1) * (2 * k * (2887 / 10000) * phi) ≤ (h - 1) * (253 / 130) :=
      mul_le_mul_of_nonneg_left hc (by linarith)
    have e1 : ((h:ℝ) - 1) * (253 / 130) = (253 / 130) * h - 253 / 130 := by ring
    have e2 : (253:ℝ) / 130 * (126 / 100 - h)
        = 253 * 126 / 13000 - (253 / 130) * h := by ring
    have htot : (0.591:ℝ) - 0.0331 * k + (253 / 130) * (126 / 100 - h)
        + (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k)) ≤ 6283 / 1000 := by
      linarith [hsplit, hwin, hinc, eM, h5, e1, e2]
    linarith [htot, hπ]
  · have hLFM : (253:ℝ) / 130 * (126 / 100 - h)
        ≤ (126 / 100 - h) * (2 * k * (2887 / 10000) * phi) := by
      nlinarith [hc, hpos126]
    have e1 : ((126:ℝ) / 100 - h) * (2 * k * (2887 / 10000) * phi)
        + ((h:ℝ) - 1) * (2 * k * (2887 / 10000) * phi)
        = ((126:ℝ) / 100 - 1) * (2 * k * (2887 / 10000) * phi) := by ring
    have htot : (0.591:ℝ) - 0.0331 * k + (253 / 130) * (126 / 100 - h)
        + (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k))
        ≤ (2:ℝ) * Real.pi := by
      linarith [hsplit, hwin, hinc, eM, hLFM, e1, hmono, hπ]
    linarith [htot]

set_option maxHeartbeats 800000 in
/-- two-piece slide route (`k ∈ {3,4,5,6}`): split `[1,h0]` at `b`; piece 1 on
the global chord with window `ta/phiA`, piece 2 on the `b`-chord with window
`tb/phiB`; endpoint budgets `hX1/hX2`, total budgets `hB/hB506`. -/
private theorem p22_bjf_route2 {k : ℕ} {h b sig ta tb kappa phiA phiB A B : ℝ}
    (hh1 : 1 ≤ h) (hh0 : h ≤ h0) (hb1 : 1 ≤ b) (hbb : b ≤ h0)
    (hwin : (2:ℝ) * k * asn ((sqrt3/2) * Real.sin (Real.pi/k)) ≤ A)
    (hsin0 : 0 ≤ Real.sin (Real.pi / k)) (hsig : Real.sin (Real.pi / k) ≤ sig)
    (htaP : (0:ℝ) ≤ ta) (htbP : (0:ℝ) ≤ tb)
    (hT0 : 0 ≤ p22_bjf_T h) (hT0b : 0 ≤ p22_bjf_T b)
    (hTa : ∀ x : ℝ, 1 ≤ x → x ≤ b → p22_bjf_T x ≤ ta) (hQa : ta * sig < 1)
    (hQaP : 0 < 1 - (ta * sig) ^ 2)
    (hphiA : (1 - (ta * sig) ^ 2) * phiA ^ 2 ≥ sig ^ 2) (hphiAP : 0 < phiA)
    (hTb : ∀ x : ℝ, 1 ≤ x → x ≤ h0 → p22_bjf_T x ≤ tb) (hQb : tb * sig < 1)
    (hQbP : 0 < 1 - (tb * sig) ^ 2)
    (hphiB : (1 - (tb * sig) ^ 2) * phiB ^ 2 ≥ sig ^ 2) (hphiBP : 0 < phiB)
    (hkappa0 : 0 ≤ kappa)
    (hchorda : ∀ x : ℝ, b ≤ x → x ≤ h0 → p22_bjf_T x - p22_bjf_T b ≤ (x - b) * kappa)
    (hX1 : (253:ℝ)/130*(126/100-b) + (b-1)*(2*k*(2887/10000)*phiA) ≤ B)
    (hX2 : (b-1)*(2*k*(2887/10000)*phiA) + ((126:ℝ)/100-b)*(2*k*kappa*phiB) ≤ B)
    (hB : (0.591 - 0.0331 * k) + A + B ≤ 6283 / 1000)
    (hB506 : (0.591 - 0.0331 * k) + A + 506 / 1000 ≤ 6283 / 1000) :
    (0.591 - 0.0331 * k + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (k:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / k)) := by
  have h126 : (h0:ℝ) = 126 / 100 := by norm_num [h0]
  have hπ : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by
    have := Real.pi_gt_d4
    linarith
  have hpos126 : (0:ℝ) ≤ 126 / 100 - h := by linarith [h126, hh0]
  have hposb : (0:ℝ) ≤ 126 / 100 - b := by linarith [h126, hbb]
  have hlf : (0.506:ℝ) * lfun h = (253 / 130) * (126 / 100 - h) := by
    have h1 : lfun h = (h0 - h) / (h0 - 1) := rfl
    have h2 : (h0:ℝ) - 1 = 26 / 100 := by rw [h126]; norm_num
    rw [h1, h2, h126]
    field_simp
    ring
  have hv1 : 0 ≤ (sqrt3:ℝ)/2 * Real.sin (Real.pi/k) :=
    mul_nonneg (by unfold sqrt3; positivity) hsin0
  have hsplit : (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k))
      = 2 * k * asn ((sqrt3 / 2) * Real.sin (Real.pi / k))
        + (2 * (k:ℝ) * (asn (p22_bjf_T b * Real.sin (Real.pi / k))
          - asn ((sqrt3 / 2) * Real.sin (Real.pi / k))))
        + (2 * (k:ℝ) * (asn (p22_bjf_T h * Real.sin (Real.pi / k))
          - asn (p22_bjf_T b * Real.sin (Real.pi / k)))) := by ring
  rw [hlf]
  rcases le_or_gt h b with hcase | hcase
  · -- piece 1: h ∈ [1, b]
    have hTa' : p22_bjf_T h ≤ ta := hTa h hh1 hcase
    have hxy0 := p22_bjf_Tmono (a := 1) (b := h) (le_refl 1) hh1 hh0
    rw [p22_bjf_T1] at hxy0
    have hxy : (sqrt3:ℝ)/2 * Real.sin (Real.pi/k)
        ≤ p22_bjf_T h * Real.sin (Real.pi / k) :=
      mul_le_mul_of_nonneg_right hxy0 hsin0
    have hy1 : p22_bjf_T h * Real.sin (Real.pi/k) < 1 := by
      have h1 : p22_bjf_T h * Real.sin (Real.pi/k) ≤ ta * sig :=
        mul_le_mul hTa' hsig hsin0 htaP
      linarith
    have hch1 := p22_bjf_chord (a := 1) (b := h) (le_refl 1) hh1 hh0
    have hS0 : (0:ℝ) ≤ (h - 1) * 2887 / 10000 := by
      linarith [sub_nonneg.mpr hh1]
    have hsub1 : p22_bjf_T h * Real.sin (Real.pi / k)
        - (sqrt3:ℝ)/2 * Real.sin (Real.pi / k)
        ≤ ((h:ℝ) - 1) * 2887 / 10000 * sig := by
      have e0 : p22_bjf_T h * Real.sin (Real.pi / k)
          - (sqrt3:ℝ)/2 * Real.sin (Real.pi / k)
          = (p22_bjf_T h - p22_bjf_T 1) * Real.sin (Real.pi / k) := by
        rw [p22_bjf_T1]; ring
      rw [e0]
      calc (p22_bjf_T h - p22_bjf_T 1) * Real.sin (Real.pi / k)
          ≤ ((h:ℝ) - 1) * 2887 / 10000 * Real.sin (Real.pi / k) :=
            mul_le_mul_of_nonneg_right (by linarith [hch1]) hsin0
        _ ≤ ((h:ℝ) - 1) * 2887 / 10000 * sig := by
            refine mul_le_mul_of_nonneg_left hsig ?_
            linarith [sub_nonneg.mpr hh1]
    have hinc := p22_bjf_incle (k := k) (h := h)
      (x := (sqrt3:ℝ)/2 * Real.sin (Real.pi/k))
      (y := p22_bjf_T h * Real.sin (Real.pi / k)) (sig := sig) (tau := ta)
      (phi := phiA) (S := (h - 1) * 2887 / 10000)
      hv1 hxy rfl hT0 hy1 hTa' htaP hsub1 hS0 hsin0 hsig
      hphiAP hQaP hphiA
    have eM : (2:ℝ) * (k:ℝ) * ((h - 1) * 2887 / 10000) * phiA
        = (h - 1) * (2 * k * (2887 / 10000) * phiA) := by ring
    rcases le_or_gt (2 * k * (2887 / 10000) * phiA) (253 / 130) with hcm | hcm
    · have hL1 : (253:ℝ)/130*(126/100-h) ≤ ((126:ℝ)/100-h)*(253/130) := by
        nlinarith [hpos126]
      have hL2 : (h - 1) * (2 * k * (2887 / 10000) * phiA) ≤ (h - 1) * (253 / 130) :=
        mul_le_mul_of_nonneg_left hcm (by linarith)
      have e2 : ((126:ℝ)/100-h)*(253/130) + ((h:ℝ)-1)*(253/130)
          = ((126:ℝ)/100-1)*(253/130) := by ring
      have h506 : ((126:ℝ)/100-1)*(253/130) = 506/1000 := by norm_num
      have htot : (0.591:ℝ) - 0.0331 * k + (253 / 130) * (126 / 100 - h)
          + (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k)) ≤ 6283 / 1000 := by
        linarith [hsplit, hwin, hinc, eM, hL1, hL2, e2, h506, hB506]
      linarith [htot, hπ]
    · have hL2 : (h - 1) * (2 * k * (2887 / 10000) * phiA)
        ≤ (b - 1) * (2 * k * (2887 / 10000) * phiA) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have htot : (0.591:ℝ) - 0.0331 * k + (253 / 130) * (126 / 100 - h)
          + (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k)) ≤ 6283 / 1000 := by
        nlinarith [hsplit, hwin, hinc, eM, hL2, hcm, hcase, hX1, hB]
      linarith [htot, hπ]
  · -- piece 2: h ∈ [b, h0]
    have hbh : (b:ℝ) ≤ h := le_of_lt hcase
    have hTmono' : p22_bjf_T b ≤ p22_bjf_T h := p22_bjf_Tmono hb1 hbh hh0
    have hxya0 := p22_bjf_Tmono (a := 1) (b := b) (le_refl 1) hb1 hbb
    rw [p22_bjf_T1] at hxya0
    have hxya : (sqrt3:ℝ)/2 * Real.sin (Real.pi/k)
        ≤ p22_bjf_T b * Real.sin (Real.pi / k) :=
      mul_le_mul_of_nonneg_right hxya0 hsin0
    have hxyb : p22_bjf_T b * Real.sin (Real.pi/k)
        ≤ p22_bjf_T h * Real.sin (Real.pi / k) :=
      mul_le_mul_of_nonneg_right hTmono' hsin0
    have hTb' : p22_bjf_T b ≤ ta := hTa b hb1 (le_refl _)
    have hTh' : p22_bjf_T h ≤ tb := hTb h hh1 hh0
    have hchorda'' := p22_bjf_chord (a := 1) (b := b) (le_refl 1) hb1 hbb
    have hya : p22_bjf_T b * Real.sin (Real.pi/k) < 1 := by
      have h1 : p22_bjf_T b * Real.sin (Real.pi/k) ≤ ta * sig :=
        mul_le_mul hTb' hsig hsin0 htaP
      linarith
    have hyb : p22_bjf_T h * Real.sin (Real.pi/k) < 1 := by
      have h1 : p22_bjf_T h * Real.sin (Real.pi/k) ≤ tb * sig :=
        mul_le_mul hTh' hsig hsin0 htbP
      linarith
    have hS0b : (0:ℝ) ≤ (b - 1) * 2887 / 10000 := by
      linarith [sub_nonneg.mpr hb1]
    have hsub1b : p22_bjf_T b * Real.sin (Real.pi / k)
        - (sqrt3:ℝ)/2 * Real.sin (Real.pi / k)
        ≤ ((b:ℝ) - 1) * 2887 / 10000 * sig := by
      have e0 : p22_bjf_T b * Real.sin (Real.pi / k)
          - (sqrt3:ℝ)/2 * Real.sin (Real.pi / k)
          = (p22_bjf_T b - p22_bjf_T 1) * Real.sin (Real.pi / k) := by
        rw [p22_bjf_T1]; ring
      rw [e0]
      calc (p22_bjf_T b - p22_bjf_T 1) * Real.sin (Real.pi / k)
          ≤ ((b:ℝ) - 1) * 2887 / 10000 * Real.sin (Real.pi / k) :=
            mul_le_mul_of_nonneg_right (by linarith [hchorda'']) hsin0
        _ ≤ ((b:ℝ) - 1) * 2887 / 10000 * sig := by
            refine mul_le_mul_of_nonneg_left hsig ?_
            linarith [sub_nonneg.mpr hb1]
    have hS2 : (0:ℝ) ≤ (h - b) * kappa :=
      mul_nonneg (by linarith) hkappa0
    have hsub2 : p22_bjf_T h * Real.sin (Real.pi / k)
        - p22_bjf_T b * Real.sin (Real.pi / k) ≤ ((h:ℝ) - b) * kappa * sig := by
      have e0 : p22_bjf_T h * Real.sin (Real.pi / k)
          - p22_bjf_T b * Real.sin (Real.pi / k)
          = (p22_bjf_T h - p22_bjf_T b) * Real.sin (Real.pi / k) := by ring
      rw [e0]
      have h1 : (0:ℝ) ≤ p22_bjf_T h - p22_bjf_T b := by linarith
      calc (p22_bjf_T h - p22_bjf_T b) * Real.sin (Real.pi / k)
          ≤ ((h:ℝ) - b) * kappa * Real.sin (Real.pi / k) :=
            mul_le_mul_of_nonneg_right (hchorda h hbh hh0) hsin0
        _ ≤ ((h:ℝ) - b) * kappa * sig :=
            mul_le_mul_of_nonneg_left hsig (mul_nonneg (by linarith) hkappa0)
    have hinc1 := p22_bjf_incle (k := k) (h := b)
      (x := (sqrt3:ℝ)/2 * Real.sin (Real.pi/k))
      (y := p22_bjf_T b * Real.sin (Real.pi / k)) (sig := sig) (tau := ta)
      (phi := phiA) (S := (b - 1) * 2887 / 10000)
      hv1 hxya rfl hT0b hya hTb' htaP hsub1b hS0b hsin0 hsig
      hphiAP hQaP hphiA
    have hinc2 := p22_bjf_incle (k := k) (h := h)
      (x := p22_bjf_T b * Real.sin (Real.pi / k))
      (y := p22_bjf_T h * Real.sin (Real.pi / k)) (sig := sig) (tau := tb)
      (phi := phiB) (S := (h - b) * kappa)
      (by linarith) hxyb rfl hT0 hyb hTh' htbP hsub2 hS2
      hsin0 hsig hphiBP hQbP hphiB
    have eMb : (2:ℝ) * (k:ℝ) * ((b - 1) * 2887 / 10000) * phiA
        = (b - 1) * (2 * k * (2887 / 10000) * phiA) := by ring
    rcases le_or_gt (2 * k * kappa * phiB) (253 / 130) with hc2 | hc2
    · have hL1 : (253:ℝ)/130*(126/100-h) + ((h:ℝ)-b)*(2*k*kappa*phiB)
        ≤ (253:ℝ)/130*(126/100-b) := by
        have hw2 : ((h:ℝ)-b)*(2*k*kappa*phiB) ≤ ((h:ℝ)-b)*(253/130) :=
          mul_le_mul_of_nonneg_left hc2 (by linarith [hbh])
        have e : (253:ℝ)/130*(126/100-h) + ((h:ℝ)-b)*(253/130)
            = (253:ℝ)/130*(126/100-b) := by ring
        linarith
      have h1 : (2:ℝ) * k * asn (p22_bjf_T b * Real.sin (Real.pi / k))
          - 2 * k * asn ((sqrt3:ℝ)/2 * Real.sin (Real.pi/k))
          ≤ (b - 1) * (2 * k * (2887 / 10000) * phiA) := by linarith [hinc1, eMb]
      have htot : (0.591:ℝ) - 0.0331 * k + (253 / 130) * (126 / 100 - h)
          + (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k)) ≤ 6283 / 1000 := by
        linarith [hsplit, hwin, hinc2, h1, hL1, hX1, hB]
      linarith [htot, hπ]
    · have hL1 : (253:ℝ)/130*(126/100-h) ≤ ((126:ℝ)/100-h)*(2*k*kappa*phiB) := by
        nlinarith [hc2, hpos126]
      have h1 : (2:ℝ) * k * asn (p22_bjf_T b * Real.sin (Real.pi / k))
          - 2 * k * asn ((sqrt3:ℝ)/2 * Real.sin (Real.pi/k))
          ≤ (b - 1) * (2 * k * (2887 / 10000) * phiA) := by linarith [hinc1, eMb]
      have htot : (0.591:ℝ) - 0.0331 * k + (253 / 130) * (126 / 100 - h)
          + (2:ℝ) * k * asn (p22_bjf_T h * Real.sin (Real.pi / k)) ≤ 6283 / 1000 := by
        linarith [hsplit, hwin, hinc2, h1, hL1, hX2, hB]
      linarith [htot, hπ]

/-- Taylor-5 upper bound for `sin(pi/k)` with `pi ∈ (3.1415, 3.1416)`. -/
private theorem p22_bjf_wtaylor {k : ℕ} (hk4 : 4 ≤ k) :
    Real.sin (Real.pi / k)
      ≤ (31416:ℝ)/10000/k - (((31415:ℝ)/10000/k) ^ 3) / 6
        + (((31416:ℝ)/10000/k) ^ 5) / 120 := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le (by norm_num) hk4
  have hy0 : 0 ≤ Real.pi / k := div_nonneg Real.pi_pos.le hkpos.le
  have hyU : Real.pi / k ≤ (31416:ℝ)/10000/k :=
    p22_div_le_div_nat_right hkpos (by linarith [Real.pi_lt_d4])
  have hyL : (31415:ℝ)/10000/k ≤ Real.pi / k :=
    p22_div_le_div_nat_right hkpos (by linarith [Real.pi_gt_d4])
  have hy4 : Real.pi / k ≤ 4 := by
    have h1 : Real.pi / k ≤ (31416:ℝ)/10000/4 := by
      refine le_trans hyU ?_
      exact p22_div_le_div_nat_left (by norm_num) (by norm_num) hk4
    linarith
  have hsin := p22_sin_le_taylor5 hy0 hy4
  have h30 : (0:ℝ) ≤ (31415:ℝ)/10000/k := div_nonneg (by norm_num) hkpos.le
  have hpi3 : ((31415:ℝ)/10000/k) ^ 3 ≤ (Real.pi / k) ^ 3 := by
    refine pow_le_pow_left₀ h30 ?_ 3
    exact hyL
  have hpi5 : (Real.pi / k) ^ 5 ≤ ((31416:ℝ)/10000/k) ^ 5 := by
    refine pow_le_pow_left₀ hy0 ?_ 5
    exact p22_div_le_div_nat_right hkpos (by linarith [Real.pi_lt_d4])
  linarith


/-- k=3 window (w = 3/4 exactly; septic majorant at `w² = 9/16 ≤ 7/10`). -/
private theorem p22_bjf_w3 :
    (2:ℝ)*3*asn ((sqrt3/2)*Real.sin (Real.pi/3)) ≤ 5.1501 := by
  have hsin : Real.sin (Real.pi/3) = Real.sqrt 3/2 := Real.sin_pi_div_three
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/3) = (3:ℝ)/4 := by
    unfold sqrt3
    rw [hsin]
    have h := Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 3)
    field_simp
    linarith [h]
  have hle : asn ((3:ℝ)/4) ≤ (3:ℝ)/4 + ((3:ℝ)/4)^3/6 + ((3:ℝ)/4)^5/10
      + 3*((3:ℝ)/4)^7/28 :=
    p22_bjf_asn_sept (by norm_num) (by norm_num)
  rw [hv]
  refine le_trans (mul_le_mul_of_nonneg_left hle (by norm_num)) ?_
  norm_num


/-- 5-term polynomial monotonicity for the ser4 window step. -/
private theorem p22_bjf_ser4_mono {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) :
    u + u ^ 3 / 6 + 3 * u ^ 5 / 40 + 5 * u ^ 7 / 112 + 7 * u ^ 9 / 144
      ≤ v + v ^ 3 / 6 + 3 * v ^ 5 / 40 + 5 * v ^ 7 / 112 + 7 * v ^ 9 / 144 := by
  have h3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ h0 huv 3
  have h5 : u ^ 5 ≤ v ^ 5 := pow_le_pow_left₀ h0 huv 5
  have h7 : u ^ 7 ≤ v ^ 7 := pow_le_pow_left₀ h0 huv 7
  have h9 : u ^ 9 ≤ v ^ 9 := pow_le_pow_left₀ h0 huv 9
  have p5 : (3:ℝ) * u ^ 5 ≤ 3 * v ^ 5 := mul_le_mul_of_nonneg_left h5 (by norm_num)
  have p7 : (5:ℝ) * u ^ 7 ≤ 5 * v ^ 7 := mul_le_mul_of_nonneg_left h7 (by norm_num)
  have p9 : (7:ℝ) * u ^ 9 ≤ 7 * v ^ 9 := mul_le_mul_of_nonneg_left h9 (by norm_num)
  refine add_le_add (add_le_add (add_le_add (add_le_add huv
    (p22_div_le_div_right (by norm_num) h3))
    (p22_div_le_div_right (by norm_num) p5))
    (p22_div_le_div_right (by norm_num) p7))
    (p22_div_le_div_right (by norm_num) p9)

/-- k=4 window (w = √6/4; arcsin series bound with 9th-order tail). -/
private theorem p22_bjf_w4 :
    (2:ℝ)*4*asn ((sqrt3/2)*Real.sin (Real.pi/4)) ≤ 5.2734 := by
  have hsin4 : Real.sin (Real.pi/4) = Real.sqrt 2/2 := Real.sin_pi_div_four
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/4) = Real.sqrt 6/4 := by
    unfold sqrt3
    rw [hsin4]
    have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
      norm_num
    calc Real.sqrt 3 / 2 * (Real.sqrt 2 / 2) = Real.sqrt 3 * Real.sqrt 2 / 4 := by ring
      _ = Real.sqrt 6 / 4 := by rw [h6]
  have hvle : Real.sqrt 6/4 ≤ 6124/10000 := by
    have he : (Real.sqrt 6/4)^2 = 3/8 := by
      have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      have e1 : (Real.sqrt 6/4)^2 = Real.sqrt 6 * Real.sqrt 6 / 4 ^ 2 := by ring
      rw [e1, h6]; norm_num
    have hsq : (Real.sqrt 6/4)^2 ≤ (6124/10000)^2 := by rw [he]; norm_num
    have h2' : Real.sqrt 6/4 ≤ Real.sqrt ((6124/10000)^2) := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6124/10000)] at h2'
    exact h2'
  have hw0 : (0:ℝ) ≤ Real.sqrt 6/4 := by positivity
  have hwu : (Real.sqrt 6 / 4) ^ 2 ≤ 3/8 := by
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have he : (Real.sqrt 6 / 4) ^ 2 = Real.sqrt 6 * Real.sqrt 6 / 4 ^ 2 := by ring
    rw [he, h6]
    norm_num
  have hle : asn (Real.sqrt 6/4) ≤ Real.sqrt 6/4 + (Real.sqrt 6/4)^3/6
      + 3*(Real.sqrt 6/4)^5/40 + 5*(Real.sqrt 6/4)^7/112 + 7*(Real.sqrt 6/4)^9/144 :=
    p22_bjf_asn_ser4 hw0 hwu
  have hstep := p22_bjf_ser4_mono (u := Real.sqrt 6/4) (v := (6124:ℝ)/10000) hw0 hvle
  rw [hv]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle hstep) (by norm_num)) ?_
  norm_num


/-- k=5 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w5 :
    (2:ℝ)*5*asn ((sqrt3/2)*Real.sin (Real.pi/5)) ≤ 5.3452 := by
  have hsig : Real.sin (Real.pi/5)
      ≤ (31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
        + (((31416:ℝ)/10000/5) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
      + (((31416:ℝ)/10000/5) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/5)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
        + (((31416:ℝ)/10000/5) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/5)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
          + (((31416:ℝ)/10000/5) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
        + (((31416:ℝ)/10000/5) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
          + (((31416:ℝ)/10000/5) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/5) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/5) ≤ (31416:ℝ)/10000/5 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/5) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/5) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/5)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/5) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/5)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/5) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/5)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/5) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/5) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/5))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/5))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
          + (((31416:ℝ)/10000/5) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
          + (((31416:ℝ)/10000/5) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/5))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
        + (((31416:ℝ)/10000/5) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/5))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
        + (((31416:ℝ)/10000/5) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- k=6 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w6 :
    (2:ℝ)*6*asn ((sqrt3/2)*Real.sin (Real.pi/6)) ≤ 5.3775 := by
  have hsig : Real.sin (Real.pi/6)
      ≤ (31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
        + (((31416:ℝ)/10000/6) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
      + (((31416:ℝ)/10000/6) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/6)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
        + (((31416:ℝ)/10000/6) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/6)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
          + (((31416:ℝ)/10000/6) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
        + (((31416:ℝ)/10000/6) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
          + (((31416:ℝ)/10000/6) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/6) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/6) ≤ (31416:ℝ)/10000/6 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/6) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/6) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/6)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/6) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/6)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/6) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/6)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/6) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/6) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/6))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/6))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
          + (((31416:ℝ)/10000/6) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
          + (((31416:ℝ)/10000/6) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/6))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
        + (((31416:ℝ)/10000/6) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/6))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/6 - (((31415:ℝ)/10000/6) ^ 3) / 6
        + (((31416:ℝ)/10000/6) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- k=7 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w7 :
    (2:ℝ)*7*asn ((sqrt3/2)*Real.sin (Real.pi/7)) ≤ 5.3955 := by
  have hsig : Real.sin (Real.pi/7)
      ≤ (31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
        + (((31416:ℝ)/10000/7) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
      + (((31416:ℝ)/10000/7) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/7)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
        + (((31416:ℝ)/10000/7) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/7)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
          + (((31416:ℝ)/10000/7) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
        + (((31416:ℝ)/10000/7) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
          + (((31416:ℝ)/10000/7) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/7) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/7) ≤ (31416:ℝ)/10000/7 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/7) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/7) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/7)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/7) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/7)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/7) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/7)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/7) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/7) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/7))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/7))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
          + (((31416:ℝ)/10000/7) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
          + (((31416:ℝ)/10000/7) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/7))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
        + (((31416:ℝ)/10000/7) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/7))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
        + (((31416:ℝ)/10000/7) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- k=8 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w8 :
    (2:ℝ)*8*asn ((sqrt3/2)*Real.sin (Real.pi/8)) ≤ 5.4067 := by
  have hsig : Real.sin (Real.pi/8)
      ≤ (31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
        + (((31416:ℝ)/10000/8) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
      + (((31416:ℝ)/10000/8) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/8)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
        + (((31416:ℝ)/10000/8) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/8)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
          + (((31416:ℝ)/10000/8) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
        + (((31416:ℝ)/10000/8) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
          + (((31416:ℝ)/10000/8) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/8) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/8) ≤ (31416:ℝ)/10000/8 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/8) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/8) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/8)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/8) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/8)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/8) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/8)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/8) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/8) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/8))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/8))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
          + (((31416:ℝ)/10000/8) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
          + (((31416:ℝ)/10000/8) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/8))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
        + (((31416:ℝ)/10000/8) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/8))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
        + (((31416:ℝ)/10000/8) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- k=9 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w9 :
    (2:ℝ)*9*asn ((sqrt3/2)*Real.sin (Real.pi/9)) ≤ 5.4143 := by
  have hsig : Real.sin (Real.pi/9)
      ≤ (31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
        + (((31416:ℝ)/10000/9) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
      + (((31416:ℝ)/10000/9) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/9)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
        + (((31416:ℝ)/10000/9) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/9)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
          + (((31416:ℝ)/10000/9) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
        + (((31416:ℝ)/10000/9) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
          + (((31416:ℝ)/10000/9) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/9) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/9) ≤ (31416:ℝ)/10000/9 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/9) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/9) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/9)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/9) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/9)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/9) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/9)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/9) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/9) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/9))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/9))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
          + (((31416:ℝ)/10000/9) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
          + (((31416:ℝ)/10000/9) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/9))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
        + (((31416:ℝ)/10000/9) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/9))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
        + (((31416:ℝ)/10000/9) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- k=10 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w10 :
    (2:ℝ)*10*asn ((sqrt3/2)*Real.sin (Real.pi/10)) ≤ 5.4196 := by
  have hsig : Real.sin (Real.pi/10)
      ≤ (31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
        + (((31416:ℝ)/10000/10) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
      + (((31416:ℝ)/10000/10) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/10)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
        + (((31416:ℝ)/10000/10) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/10)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
          + (((31416:ℝ)/10000/10) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
        + (((31416:ℝ)/10000/10) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
          + (((31416:ℝ)/10000/10) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/10) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/10) ≤ (31416:ℝ)/10000/10 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/10) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/10) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/10)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/10) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/10)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/10) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/10)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/10) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/10) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/10))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/10))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
          + (((31416:ℝ)/10000/10) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
          + (((31416:ℝ)/10000/10) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/10))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
        + (((31416:ℝ)/10000/10) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/10))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
        + (((31416:ℝ)/10000/10) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- k=11 window (Taylor sigma, quadratic majorant). -/
private theorem p22_bjf_w11 :
    (2:ℝ)*11*asn ((sqrt3/2)*Real.sin (Real.pi/11)) ≤ 5.4235 := by
  have hsig : Real.sin (Real.pi/11)
      ≤ (31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
        + (((31416:ℝ)/10000/11) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  have hsqrt : (sqrt3:ℝ)/2 ≤ 8661/10000 := p22_bjf_sqrt3_half2
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hsig0 : (0:ℝ) ≤ (31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
      + (((31416:ℝ)/10000/11) ^ 5) / 120 := by norm_num
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/11)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
        + (((31416:ℝ)/10000/11) ^ 5) / 120) := by
    have hstep1 : (sqrt3:ℝ)/2*Real.sin (Real.pi/11)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
          + (((31416:ℝ)/10000/11) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_left hsig hsqrt0
    have hstep2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
        + (((31416:ℝ)/10000/11) ^ 5) / 120)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
          + (((31416:ℝ)/10000/11) ^ 5) / 120) :=
      mul_le_mul_of_nonneg_right hsqrt hsig0
    exact le_trans hstep1 hstep2
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/11) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos (by norm_num))
  have hB : Real.sin (Real.pi/11) ≤ (31416:ℝ)/10000/11 :=
    le_trans hsig (by
      have hpos5 : (0:ℝ) ≤ (((31416:ℝ)/10000/11) ^ 5) := by positivity
      have hpos3 : (0:ℝ) ≤ (((31415:ℝ)/10000/11) ^ 3) := by positivity
      linarith)
  have h2l : (sqrt3:ℝ)/2*Real.sin (Real.pi/11)
      ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/11) := by
    have hB2 : (sqrt3:ℝ)/2*((31416:ℝ)/10000/11)
        ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/11) :=
      mul_le_mul_of_nonneg_right hsqrt (by positivity)
    calc (sqrt3:ℝ)/2*Real.sin (Real.pi/11)
        ≤ (sqrt3:ℝ)/2*((31416:ℝ)/10000/11) := mul_le_mul_of_nonneg_left hB hsqrt0
      _ ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/11) := hB2
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/11))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/11))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
          + (((31416:ℝ)/10000/11) ^ 5) / 120))^2 := pow_le_pow_left₀ hw0 hv 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
          + (((31416:ℝ)/10000/11) ^ 5) / 120))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/11))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
        + (((31416:ℝ)/10000/11) ^ 5) / 120))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/11))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
        + (((31416:ℝ)/10000/11) ^ 5) / 120))^5 := pow_le_pow_left₀ hw0 hv 5
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num) h3))
      (p22_div_le_div_right (by norm_num) h5))) (by norm_num)) ?_
  norm_num


/-- tail window (`k ≥ 12`): `2k*asn(w0) ≤ 5.5367` via the quadratic majorant
and `w0 ≤ 8661/10^4*31416/10^4/k`, the k-terms maximized at `k = 12`. -/
private theorem p22_bjf_wtail {k : ℕ} (hk : 12 ≤ k) :
    (2:ℝ)*k*asn ((sqrt3/2)*Real.sin (Real.pi/k)) ≤ 5.5367 := by
  have hsqrt0 : (0:ℝ) ≤ sqrt3 / 2 := by unfold sqrt3; positivity
  have hw0 : (0:ℝ) ≤ (sqrt3:ℝ)/2*Real.sin (Real.pi/k) :=
    mul_nonneg hsqrt0 (p22_bjf_sinpos
      (by exact_mod_cast lt_of_lt_of_le (by norm_num) hk))
  have hk0 : ((k:ℝ)) ≠ 0 := by positivity
  have hk1 : ((k:ℝ)) ≥ 12 := by exact_mod_cast hk
  have hk2 : ((k:ℝ))^2 ≥ 144 := by nlinarith [hk1]
  have hk4 : ((k:ℝ))^4 ≥ 20736 := by nlinarith [hk2]
  have hsig : Real.sin (Real.pi/k) ≤ (31416:ℝ)/10000/k := by
    have hslt : Real.sin (Real.pi / k) < Real.pi / (k:ℝ) := Real.sin_lt (by positivity)
    have hpi : Real.pi / (k:ℝ) ≤ (31416:ℝ)/10000/k :=
      p22_div_le_div_nat_right (by positivity) (by linarith [Real.pi_lt_d4])
    linarith
  have hgd : (0:ℝ) ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/k) := by positivity
  have hv : (sqrt3:ℝ)/2*Real.sin (Real.pi/k) ≤ (8661:ℝ)/10000*((31416:ℝ)/10000/k) :=
    le_trans (mul_le_mul_of_nonneg_left hsig hsqrt0)
      (mul_le_mul_of_nonneg_right p22_bjf_sqrt3_half2 (by positivity))
  have hwu : ((sqrt3:ℝ)/2*Real.sin (Real.pi/k))^2 ≤ 17/64 := by
    have h1 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/k))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^2 := pow_le_pow_left₀ hw0 hv 2
    have h2 : ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^2
        ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/12))^2 :=
      pow_le_pow_left₀ hgd (mul_le_mul_of_nonneg_left
        (p22_div_le_div_real_left (by norm_num) (by norm_num) hk1)
        (by norm_num)) 2
    have h3' : ((8661:ℝ)/10000*((31416:ℝ)/10000/12))^2 ≤ 17/64 := by norm_num
    linarith
  have hle := p22_bjf_asn_quad hw0 hwu
  have h3 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/k))^3
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^3 := pow_le_pow_left₀ hw0 hv 3
  have h5 : ((sqrt3:ℝ)/2*Real.sin (Real.pi/k))^5
      ≤ ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^5 := pow_le_pow_left₀ hw0 hv 5
  -- k-cancelled window bounds (maximized at k = 12)
  have hkV1 : (2:ℝ)*k*((8661:ℝ)/10000*((31416:ℝ)/10000/k))
      = (8661:ℝ)/10000*(31416:ℝ)/10000*2 := by
    field_simp
  have hV3 : (2:ℝ)*k*(((8661:ℝ)/10000*((31416:ℝ)/10000/k))^3/6)
      ≤ (8661:ℝ)/10000*(31416:ℝ)/10000*(8661:ℝ)/10000*(31416:ℝ)/10000
        *(8661:ℝ)/10000*(31416:ℝ)/10000/3/144 := by
    have hk0 : ((k:ℝ)) ≠ 0 := by positivity
    have hVk : ((8661:ℝ)/10000*((31416:ℝ)/10000/k)) * (k:ℝ)
        = (8661:ℝ)/10000*(31416:ℝ)/10000 := by
      rw [mul_assoc, div_mul_cancel₀ ((31416:ℝ)/10000) hk0]
      ring
    have hVk3 : ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^3 * ((k:ℝ))^3
        = ((8661:ℝ)/10000*(31416:ℝ)/10000)^3 := by
      rw [← mul_pow, hVk]
    have hV3k : ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^3 * (k:ℝ)
        = ((8661:ℝ)/10000*(31416:ℝ)/10000)^3 / ((k:ℝ)^2) := by
      rw [eq_div_iff (by positivity : (k:ℝ)^2 ≠ 0), mul_assoc, ← pow_succ', hVk3]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 144)]
    have hY : (2:ℝ)*k*(((8661:ℝ)/10000*((31416:ℝ)/10000/k))^3/6)*144
        = 48*(((8661:ℝ)/10000*((31416:ℝ)/10000/k))^3*(k:ℝ)) := by ring
    rw [hY, hV3k]
    refine le_trans (mul_le_mul_of_nonneg_left
      (p22_div_le_div_real_left (by positivity) (by norm_num) hk2) (by norm_num)) ?_
    norm_num
  have hV5 : (2:ℝ)*k*(((8661:ℝ)/10000*((31416:ℝ)/10000/k))^5/10)
      ≤ (8661:ℝ)/10000*(31416:ℝ)/10000*(8661:ℝ)/10000*(31416:ℝ)/10000
        *((8661:ℝ)/10000*(31416:ℝ)/10000)*(8661:ℝ)/10000*(31416:ℝ)/10000
        *((8661:ℝ)/10000*(31416:ℝ)/10000)*(8661:ℝ)/10000*(31416:ℝ)/10000
        *(1/5)/20736 := by
    have hk0 : ((k:ℝ)) ≠ 0 := by positivity
    have hVk : ((8661:ℝ)/10000*((31416:ℝ)/10000/k)) * (k:ℝ)
        = (8661:ℝ)/10000*(31416:ℝ)/10000 := by
      rw [mul_assoc, div_mul_cancel₀ ((31416:ℝ)/10000) hk0]
      ring
    have hVk5 : ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^5 * ((k:ℝ))^5
        = ((8661:ℝ)/10000*(31416:ℝ)/10000)^5 := by
      rw [← mul_pow, hVk]
    have hV5k : ((8661:ℝ)/10000*((31416:ℝ)/10000/k))^5 * (k:ℝ)
        = ((8661:ℝ)/10000*(31416:ℝ)/10000)^5 / ((k:ℝ)^4) := by
      rw [eq_div_iff (by positivity : (k:ℝ)^4 ≠ 0), mul_assoc, ← pow_succ', hVk5]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20736)]
    have hY : (2:ℝ)*k*(((8661:ℝ)/10000*((31416:ℝ)/10000/k))^5/10)*20736
        = (20736/5)*(((8661:ℝ)/10000*((31416:ℝ)/10000/k))^5*(k:ℝ)) := by ring
    rw [hY, hV5k]
    refine le_trans (mul_le_mul_of_nonneg_left
      (p22_div_le_div_real_left (by positivity) (by norm_num) hk4) (by norm_num)) ?_
    norm_num
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans hle
    (add_le_add (add_le_add hv (p22_div_le_div_right (by norm_num : (0:ℝ) < 6) h3))
      (p22_div_le_div_right (by norm_num : (0:ℝ) < 10) h5)))
    (by norm_num : (0:ℝ) ≤ 2*(k:ℝ))) ?_
  linarith [hkV1, hV3, hV5]


/-- k=3 pack: route2 with split `b = 23/20`; sigma, Phi-windows and slide
budgets are the exact-rational-verified certificates. -/
private theorem p22_bjf_pack3 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 3 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (3:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 3)) := by
  have hs4 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := p22_bjf_sqrt3_quarter
  have hrc : Real.sqrt (1 - ((23/20:ℝ) / 2) ^ 2) ≤ 10227/12500 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (10227/12500:ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcle : sqrt3 / 4 - (23/20:ℝ) / (8 * (10227/12500:ℝ)) ≤ 25741/100000 := by
    have hnum : (4331:ℝ)/10000 - (23/20:ℝ)/(8*10227/12500) ≤ 25741/100000 := by norm_num
    linarith [hs4, hnum]
  have hwin : (2:ℝ) * 3 * asn ((sqrt3/2)*Real.sin (Real.pi/3)) ≤ 5.1501 := by
    refine le_trans (p22_bjf_w3) ?_
    norm_num
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hT0bnn : 0 ≤ p22_bjf_T (23/20:ℝ) := by unfold p22_bjf_T sqrt3; positivity
  have hTa : ∀ x : ℝ, 1 ≤ x → x ≤ (23/20:ℝ) → p22_bjf_T x ≤ 181867/200000 := by
    intro x hx1 hxb
    have hch := p22_bjf_chord (a := 1) (b := x) (le_refl 1) hx1
      (le_trans hxb (by norm_num [h0] : (23/20:ℝ) ≤ h0))
    have hT1 : p22_bjf_T 1 = sqrt3 / 2 := p22_bjf_T1
    have hs := p22_bjf_sqrt3_half
    have hxC : ((x:ℝ) - 1) * 2887 / 10000 ≤ ((23/20:ℝ) - 1) * 2887 / 10000 := by
      linarith
    calc p22_bjf_T x ≤ sqrt3 / 2 + ((x:ℝ) - 1) * 2887 / 10000 := by linarith [hch, hT1]
      _ ≤ 86603 / 100000 + ((23/20:ℝ) - 1) * 2887 / 10000 := by linarith [hs, hxC]
      _ ≤ 181867/200000 := by norm_num
  have hTb : ∀ x : ℝ, 1 ≤ x → x ≤ h0 → p22_bjf_T x ≤ 9376501/10000000 := by
    intro x hx1 hx2
    rcases le_or_gt x (23/20:ℝ) with hxb | hxb
    · have hxa := hTa x hx1 hxb
      linarith
    · have hha1 : (1:ℝ) ≤ (23/20:ℝ) := by norm_num
      have hhr0 : (0:ℝ) < (10227/12500:ℝ) := by norm_num
      have hchb := p22_bjf_chord_b (a := (23/20:ℝ)) (b := x) (r := (10227/12500:ℝ))
        (kappa := (25741/100000:ℝ)) hha1 (le_of_lt hxb) hx2 hrc hhr0 hcle
      have hTbub : p22_bjf_T (23/20:ℝ) ≤ (23/20:ℝ) * 4331 / 10000 + 10227/12500 / 2 := by
        unfold p22_bjf_T
        have h1 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := hs4
        have h2 : Real.sqrt (1 - ((23/20:ℝ) / 2) ^ 2) / 2 ≤ 10227/12500 / 2 :=
          p22_div_le_div_right (by norm_num) hrc
        linarith [h1, h2]
      have hTbnum : (23/20:ℝ) * 4331 / 10000 + 10227/12500 / 2 + ((h0:ℝ) - 23/20) * 25741/100000 ≤ 9376501/10000000 := by
        norm_num [h0]
      have hxC : ((x:ℝ) - 23/20) * 25741/100000 ≤ ((h0:ℝ) - 23/20) * 25741/100000 := by
        linarith
      have hst1 : p22_bjf_T x ≤ p22_bjf_T (23/20:ℝ) + ((x:ℝ) - 23/20) * (25741/100000:ℝ) := by
        linarith [hchb]
      have hst2 : p22_bjf_T (23/20:ℝ) + ((x:ℝ) - 23/20) * (25741/100000:ℝ) ≤ 9376501/10000000 := by
        linarith [hTbub, hTbnum, hxC]
      linarith [hst1, hst2]
  have hchorda : ∀ x : ℝ, (23/20:ℝ) ≤ x → x ≤ h0 →
      p22_bjf_T x - p22_bjf_T (23/20:ℝ) ≤ (x - (23/20:ℝ)) * (25741/100000:ℝ) := by
    intro x hxb hx2
    have hha1 : (1:ℝ) ≤ (23/20:ℝ) := by norm_num
    have hhr0 : (0:ℝ) < (10227/12500:ℝ) := by norm_num
    exact p22_bjf_chord_b (a := (23/20:ℝ)) (b := x) (r := (10227/12500:ℝ))
      (kappa := (25741/100000:ℝ)) hha1 hxb hx2 hrc hhr0 hcle
  have hsig : Real.sin (Real.pi/3) ≤ (8661:ℝ)/10000 := by
    rw [Real.sin_pi_div_three]
    exact p22_bjf_sqrt3_half2
  exact p22_bjf_route2 (k := 3) (h := h) (b := (23/20:ℝ)) (sig := ((8661:ℝ)/10000))
    (ta := (181867/200000:ℝ)) (tb := (9376501/10000000:ℝ)) (kappa := (25741/100000:ℝ)) (phiA := (351377/250000:ℝ))
    (phiB := (371067/250000:ℝ)) (A := 5.1501) (B := 0.6412)
    hh1 hh0 (by norm_num) (by norm_num [h0] : (23/20:ℝ) ≤ h0) hwin
      (p22_bjf_sinpos (by norm_num)) hsig (by norm_num) (by norm_num)
    hT0nn hT0bnn hTa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hTb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hchorda (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- k=4 pack: route2 with split `b = 11/10`; sigma, Phi-windows and slide
budgets are the exact-rational-verified certificates. -/
private theorem p22_bjf_pack4 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 4 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (4:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 4)) := by
  have hs4 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := p22_bjf_sqrt3_quarter
  have hrc : Real.sqrt (1 - ((11/10:ℝ) / 2) ^ 2) ≤ 83517/100000 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (83517/100000:ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcle : sqrt3 / 4 - (11/10:ℝ) / (8 * (83517/100000:ℝ)) ≤ 26847/100000 := by
    have hnum : (4331:ℝ)/10000 - (11/10:ℝ)/(8*83517/100000) ≤ 26847/100000 := by norm_num
    linarith [hs4, hnum]
  have hwin : (2:ℝ) * 4 * asn ((sqrt3/2)*Real.sin (Real.pi/4)) ≤ 5.2734 := by
    refine le_trans (p22_bjf_w4) ?_
    norm_num
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hT0bnn : 0 ≤ p22_bjf_T (11/10:ℝ) := by unfold p22_bjf_T sqrt3; positivity
  have hTa : ∀ x : ℝ, 1 ≤ x → x ≤ (11/10:ℝ) → p22_bjf_T x ≤ 8949/10000 := by
    intro x hx1 hxb
    have hch := p22_bjf_chord (a := 1) (b := x) (le_refl 1) hx1
      (le_trans hxb (by norm_num [h0] : (11/10:ℝ) ≤ h0))
    have hT1 : p22_bjf_T 1 = sqrt3 / 2 := p22_bjf_T1
    have hs := p22_bjf_sqrt3_half
    have hxC : ((x:ℝ) - 1) * 2887 / 10000 ≤ ((11/10:ℝ) - 1) * 2887 / 10000 := by
      linarith
    calc p22_bjf_T x ≤ sqrt3 / 2 + ((x:ℝ) - 1) * 2887 / 10000 := by linarith [hch, hT1]
      _ ≤ 86603 / 100000 + ((11/10:ℝ) - 1) * 2887 / 10000 := by linarith [hs, hxC]
      _ ≤ 8949/10000 := by norm_num
  have hTb : ∀ x : ℝ, 1 ≤ x → x ≤ h0 → p22_bjf_T x ≤ 1172319/1250000 := by
    intro x hx1 hx2
    rcases le_or_gt x (11/10:ℝ) with hxb | hxb
    · have hxa := hTa x hx1 hxb
      linarith
    · have hha1 : (1:ℝ) ≤ (11/10:ℝ) := by norm_num
      have hhr0 : (0:ℝ) < (83517/100000:ℝ) := by norm_num
      have hchb := p22_bjf_chord_b (a := (11/10:ℝ)) (b := x) (r := (83517/100000:ℝ))
        (kappa := (26847/100000:ℝ)) hha1 (le_of_lt hxb) hx2 hrc hhr0 hcle
      have hTbub : p22_bjf_T (11/10:ℝ) ≤ (11/10:ℝ) * 4331 / 10000 + 83517/100000 / 2 := by
        unfold p22_bjf_T
        have h1 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := hs4
        have h2 : Real.sqrt (1 - ((11/10:ℝ) / 2) ^ 2) / 2 ≤ 83517/100000 / 2 :=
          p22_div_le_div_right (by norm_num) hrc
        linarith [h1, h2]
      have hTbnum : (11/10:ℝ) * 4331 / 10000 + 83517/100000 / 2 + ((h0:ℝ) - 11/10) * 26847/100000 ≤ 1172319/1250000 := by
        norm_num [h0]
      have hxC : ((x:ℝ) - 11/10) * 26847/100000 ≤ ((h0:ℝ) - 11/10) * 26847/100000 := by
        linarith
      have hst1 : p22_bjf_T x ≤ p22_bjf_T (11/10:ℝ) + ((x:ℝ) - 11/10) * (26847/100000:ℝ) := by
        linarith [hchb]
      have hst2 : p22_bjf_T (11/10:ℝ) + ((x:ℝ) - 11/10) * (26847/100000:ℝ) ≤ 1172319/1250000 := by
        linarith [hTbub, hTbnum, hxC]
      linarith [hst1, hst2]
  have hchorda : ∀ x : ℝ, (11/10:ℝ) ≤ x → x ≤ h0 →
      p22_bjf_T x - p22_bjf_T (11/10:ℝ) ≤ (x - (11/10:ℝ)) * (26847/100000:ℝ) := by
    intro x hxb hx2
    have hha1 : (1:ℝ) ≤ (11/10:ℝ) := by norm_num
    have hhr0 : (0:ℝ) < (83517/100000:ℝ) := by norm_num
    exact p22_bjf_chord_b (a := (11/10:ℝ)) (b := x) (r := (83517/100000:ℝ))
      (kappa := (26847/100000:ℝ)) hha1 hxb hx2 hrc hhr0 hcle
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsig : Real.sin (Real.pi/4) ≤ (7072:ℝ)/10000 := by
    rw [Real.sin_pi_div_four]
    refine le_trans (Real.le_sqrt_of_sq_le
      (show (Real.sqrt 2 / 2)^2 ≤ ((7072:ℝ)/10000)^2 by
        have he : (Real.sqrt 2 / 2)^2 = 1/2 := by
          have e1 : (Real.sqrt 2 / 2)^2 = Real.sqrt 2 * Real.sqrt 2 / 4 := by ring
          rw [e1, hsq2]; norm_num
        rw [he]; norm_num)) ?_
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (7072:ℝ)/10000)]
  exact p22_bjf_route2 (k := 4) (h := h) (b := (11/10:ℝ)) (sig := ((7072:ℝ)/10000))
    (ta := (8949/10000:ℝ)) (tb := (1172319/1250000:ℝ)) (kappa := (26847/100000:ℝ)) (phiA := (456697/500000:ℝ))
    (phiB := (472477/500000:ℝ)) (A := 5.2734) (B := 0.5510)
    hh1 hh0 (by norm_num) (by norm_num [h0] : (11/10:ℝ) ≤ h0) hwin
      (p22_bjf_sinpos (by norm_num)) hsig (by norm_num) (by norm_num)
    hT0nn hT0bnn hTa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hTb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hchorda (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- k=5 pack: route2 with split `b = 27/25`; sigma, Phi-windows and slide
budgets are the exact-rational-verified certificates. -/
private theorem p22_bjf_pack5 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 5 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (5:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 5)) := by
  have hs4 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := p22_bjf_sqrt3_quarter
  have hrc : Real.sqrt (1 - ((27/25:ℝ) / 2) ^ 2) ≤ 84167/100000 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (84167/100000:ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcle : sqrt3 / 4 - (27/25:ℝ) / (8 * (84167/100000:ℝ)) ≤ 27271/100000 := by
    have hnum : (4331:ℝ)/10000 - (27/25:ℝ)/(8*84167/100000) ≤ 27271/100000 := by norm_num
    linarith [hs4, hnum]
  have hwin : (2:ℝ) * 5 * asn ((sqrt3/2)*Real.sin (Real.pi/5)) ≤ 5.3452 := by
    refine le_trans (p22_bjf_w5) ?_
    norm_num
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hT0bnn : 0 ≤ p22_bjf_T (27/25:ℝ) := by unfold p22_bjf_T sqrt3; positivity
  have hTa : ∀ x : ℝ, 1 ≤ x → x ≤ (27/25:ℝ) → p22_bjf_T x ≤ 444563/500000 := by
    intro x hx1 hxb
    have hch := p22_bjf_chord (a := 1) (b := x) (le_refl 1) hx1
      (le_trans hxb (by norm_num [h0] : (27/25:ℝ) ≤ h0))
    have hT1 : p22_bjf_T 1 = sqrt3 / 2 := p22_bjf_T1
    have hs := p22_bjf_sqrt3_half
    have hxC : ((x:ℝ) - 1) * 2887 / 10000 ≤ ((27/25:ℝ) - 1) * 2887 / 10000 := by
      linarith
    calc p22_bjf_T x ≤ sqrt3 / 2 + ((x:ℝ) - 1) * 2887 / 10000 := by linarith [hch, hT1]
      _ ≤ 86603 / 100000 + ((27/25:ℝ) - 1) * 2887 / 10000 := by linarith [hs, hxC]
      _ ≤ 444563/500000 := by norm_num
  have hTb : ∀ x : ℝ, 1 ≤ x → x ≤ h0 → p22_bjf_T x ≤ 4691069/5000000 := by
    intro x hx1 hx2
    rcases le_or_gt x (27/25:ℝ) with hxb | hxb
    · have hxa := hTa x hx1 hxb
      linarith
    · have hha1 : (1:ℝ) ≤ (27/25:ℝ) := by norm_num
      have hhr0 : (0:ℝ) < (84167/100000:ℝ) := by norm_num
      have hchb := p22_bjf_chord_b (a := (27/25:ℝ)) (b := x) (r := (84167/100000:ℝ))
        (kappa := (27271/100000:ℝ)) hha1 (le_of_lt hxb) hx2 hrc hhr0 hcle
      have hTbub : p22_bjf_T (27/25:ℝ) ≤ (27/25:ℝ) * 4331 / 10000 + 84167/100000 / 2 := by
        unfold p22_bjf_T
        have h1 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := hs4
        have h2 : Real.sqrt (1 - ((27/25:ℝ) / 2) ^ 2) / 2 ≤ 84167/100000 / 2 :=
          p22_div_le_div_right (by norm_num) hrc
        linarith [h1, h2]
      have hTbnum : (27/25:ℝ) * 4331 / 10000 + 84167/100000 / 2 + ((h0:ℝ) - 27/25) * 27271/100000 ≤ 4691069/5000000 := by
        norm_num [h0]
      have hxC : ((x:ℝ) - 27/25) * 27271/100000 ≤ ((h0:ℝ) - 27/25) * 27271/100000 := by
        linarith
      have hst1 : p22_bjf_T x ≤ p22_bjf_T (27/25:ℝ) + ((x:ℝ) - 27/25) * (27271/100000:ℝ) := by
        linarith [hchb]
      have hst2 : p22_bjf_T (27/25:ℝ) + ((x:ℝ) - 27/25) * (27271/100000:ℝ) ≤ 4691069/5000000 := by
        linarith [hTbub, hTbnum, hxC]
      linarith [hst1, hst2]
  have hchorda : ∀ x : ℝ, (27/25:ℝ) ≤ x → x ≤ h0 →
      p22_bjf_T x - p22_bjf_T (27/25:ℝ) ≤ (x - (27/25:ℝ)) * (27271/100000:ℝ) := by
    intro x hxb hx2
    have hha1 : (1:ℝ) ≤ (27/25:ℝ) := by norm_num
    have hhr0 : (0:ℝ) < (84167/100000:ℝ) := by norm_num
    exact p22_bjf_chord_b (a := (27/25:ℝ)) (b := x) (r := (84167/100000:ℝ))
      (kappa := (27271/100000:ℝ)) hha1 hxb hx2 hrc hhr0 hcle
  have hsig : Real.sin (Real.pi/5)
      ≤ (31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6
        + (((31416:ℝ)/10000/5) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  exact p22_bjf_route2 (k := 5) (h := h) (b := (27/25:ℝ)) (sig := ((31416:ℝ)/10000/5 - (((31415:ℝ)/10000/5) ^ 3) / 6 + (((31416:ℝ)/10000/5) ^ 5) / 120))
    (ta := (444563/500000:ℝ)) (tb := (4691069/5000000:ℝ)) (kappa := (27271/100000:ℝ)) (phiA := (13789/20000:ℝ))
    (phiB := (140927/200000:ℝ)) (A := 5.3452) (B := 0.5123)
    hh1 hh0 (by norm_num) (by norm_num [h0] : (27/25:ℝ) ≤ h0) hwin
      (p22_bjf_sinpos (by norm_num)) hsig (by norm_num) (by norm_num)
    hT0nn hT0bnn hTa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hTb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hchorda (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- k=6 pack: route2 with split `b = 6/5`; sigma, Phi-windows and slide
budgets are the exact-rational-verified certificates. -/
private theorem p22_bjf_pack6 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 6 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (6:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 6)) := by
  have hs4 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := p22_bjf_sqrt3_quarter
  have hrc : Real.sqrt (1 - ((6/5:ℝ) / 2) ^ 2) ≤ 4/5 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (4/5:ℝ))]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcle : sqrt3 / 4 - (6/5:ℝ) / (8 * (4/5:ℝ)) ≤ 307/1250 := by
    have hnum : (4331:ℝ)/10000 - (6/5:ℝ)/(8*4/5) ≤ 307/1250 := by norm_num
    linarith [hs4, hnum]
  have hwin : (2:ℝ) * 6 * asn ((sqrt3/2)*Real.sin (Real.pi/6)) ≤ 5.3775 := by
    refine le_trans (p22_bjf_w6) ?_
    norm_num
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hT0bnn : 0 ≤ p22_bjf_T (6/5:ℝ) := by unfold p22_bjf_T sqrt3; positivity
  have hTa : ∀ x : ℝ, 1 ≤ x → x ≤ (6/5:ℝ) → p22_bjf_T x ≤ 92377/100000 := by
    intro x hx1 hxb
    have hch := p22_bjf_chord (a := 1) (b := x) (le_refl 1) hx1
      (le_trans hxb (by norm_num [h0] : (6/5:ℝ) ≤ h0))
    have hT1 : p22_bjf_T 1 = sqrt3 / 2 := p22_bjf_T1
    have hs := p22_bjf_sqrt3_half
    have hxC : ((x:ℝ) - 1) * 2887 / 10000 ≤ ((6/5:ℝ) - 1) * 2887 / 10000 := by
      linarith
    calc p22_bjf_T x ≤ sqrt3 / 2 + ((x:ℝ) - 1) * 2887 / 10000 := by linarith [hch, hT1]
      _ ≤ 86603 / 100000 + ((6/5:ℝ) - 1) * 2887 / 10000 := by linarith [hs, hxC]
      _ ≤ 92377/100000 := by norm_num
  have hTb : ∀ x : ℝ, 1 ≤ x → x ≤ h0 → p22_bjf_T x ≤ 469253/500000 := by
    intro x hx1 hx2
    rcases le_or_gt x (6/5:ℝ) with hxb | hxb
    · have hxa := hTa x hx1 hxb
      linarith
    · have hha1 : (1:ℝ) ≤ (6/5:ℝ) := by norm_num
      have hhr0 : (0:ℝ) < (4/5:ℝ) := by norm_num
      have hchb := p22_bjf_chord_b (a := (6/5:ℝ)) (b := x) (r := (4/5:ℝ))
        (kappa := (307/1250:ℝ)) hha1 (le_of_lt hxb) hx2 hrc hhr0 hcle
      have hTbub : p22_bjf_T (6/5:ℝ) ≤ (6/5:ℝ) * 4331 / 10000 + 4/5 / 2 := by
        unfold p22_bjf_T
        have h1 : (sqrt3:ℝ)/4 ≤ 4331 / 10000 := hs4
        have h2 : Real.sqrt (1 - ((6/5:ℝ) / 2) ^ 2) / 2 ≤ 4/5 / 2 :=
          p22_div_le_div_right (by norm_num) hrc
        linarith [h1, h2]
      have hTbnum : (6/5:ℝ) * 4331 / 10000 + 4/5 / 2 + ((h0:ℝ) - 6/5) * 307/1250 ≤ 469253/500000 := by
        norm_num [h0]
      have hxC : ((x:ℝ) - 6/5) * 307/1250 ≤ ((h0:ℝ) - 6/5) * 307/1250 := by
        linarith
      have hst1 : p22_bjf_T x ≤ p22_bjf_T (6/5:ℝ) + ((x:ℝ) - 6/5) * (307/1250:ℝ) := by
        linarith [hchb]
      have hst2 : p22_bjf_T (6/5:ℝ) + ((x:ℝ) - 6/5) * (307/1250:ℝ) ≤ 469253/500000 := by
        linarith [hTbub, hTbnum, hxC]
      linarith [hst1, hst2]
  have hchorda : ∀ x : ℝ, (6/5:ℝ) ≤ x → x ≤ h0 →
      p22_bjf_T x - p22_bjf_T (6/5:ℝ) ≤ (x - (6/5:ℝ)) * (307/1250:ℝ) := by
    intro x hxb hx2
    have hha1 : (1:ℝ) ≤ (6/5:ℝ) := by norm_num
    have hhr0 : (0:ℝ) < (4/5:ℝ) := by norm_num
    exact p22_bjf_chord_b (a := (6/5:ℝ)) (b := x) (r := (4/5:ℝ))
      (kappa := (307/1250:ℝ)) hha1 hxb hx2 hrc hhr0 hcle
  have hsig : Real.sin (Real.pi/6) ≤ (1:ℝ)/2 := by
    rw [Real.sin_pi_div_six]
  exact p22_bjf_route2 (k := 6) (h := h) (b := (6/5:ℝ)) (sig := ((1:ℝ)/2))
    (ta := (92377/100000:ℝ)) (tb := (469253/500000:ℝ)) (kappa := (307/1250:ℝ)) (phiA := (563737/1000000:ℝ))
    (phiB := (566211/1000000:ℝ)) (A := 5.3775) (B := 0.5131)
    hh1 hh0 (by norm_num) (by norm_num [h0] : (6/5:ℝ) ≤ h0) hwin
      (p22_bjf_sinpos (by norm_num)) hsig (by norm_num) (by norm_num)
    hT0nn hT0bnn hTa (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hTb (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hchorda (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- k=7 pack: route1 with the Taylor sigma window and exact Phi budget. -/
private theorem p22_bjf_pack7 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 7 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (7:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 7)) := by
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hsig : Real.sin (Real.pi/7)
      ≤ (31416:ℝ)/10000/7 - (((31415:ℝ)/10000/7) ^ 3) / 6
        + (((31416:ℝ)/10000/7) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  refine p22_bjf_route1 (k := 7) (h := h) (sig := (31416:ℝ)/10000/7
    - (((31415:ℝ)/10000/7) ^ 3) / 6 + (((31416:ℝ)/10000/7) ^ 5) / 120)
    (phi := (237659:ℝ)/500000) hh1 hh0 ?_ (p22_bjf_sinpos (by norm_num)) hsig
    (p22_bjf_hTbound hh1 hh0) (by unfold p22_bjf_T sqrt3; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · refine le_trans (p22_bjf_w7) ?_
    norm_num
  · have h1 : ((126:ℝ)/100 - 1) * (2 * (7:ℝ) * (2887 / 10000) * (237659:ℝ)/500000) ≤ 506 / 1000 := by
      norm_num
    have hpi : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by linarith [Real.pi_gt_d4]
    linarith

/-- k=8 pack: route1 with the Taylor sigma window and exact Phi budget. -/
private theorem p22_bjf_pack8 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 8 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (8:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 8)) := by
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hsig : Real.sin (Real.pi/8)
      ≤ (31416:ℝ)/10000/8 - (((31415:ℝ)/10000/8) ^ 3) / 6
        + (((31416:ℝ)/10000/8) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  refine p22_bjf_route1 (k := 8) (h := h) (sig := (31416:ℝ)/10000/8
    - (((31415:ℝ)/10000/8) ^ 3) / 6 + (((31416:ℝ)/10000/8) ^ 5) / 120)
    (phi := (102553:ℝ)/250000) hh1 hh0 ?_ (p22_bjf_sinpos (by norm_num)) hsig
    (p22_bjf_hTbound hh1 hh0) (by unfold p22_bjf_T sqrt3; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · refine le_trans (p22_bjf_w8) ?_
    norm_num
  · have h1 : ((126:ℝ)/100 - 1) * (2 * (8:ℝ) * (2887 / 10000) * (102553:ℝ)/250000) ≤ 506 / 1000 := by
      norm_num
    have hpi : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by linarith [Real.pi_gt_d4]
    linarith

/-- k=9 pack: route1 with the Taylor sigma window and exact Phi budget. -/
private theorem p22_bjf_pack9 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 9 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (9:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 9)) := by
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hsig : Real.sin (Real.pi/9)
      ≤ (31416:ℝ)/10000/9 - (((31415:ℝ)/10000/9) ^ 3) / 6
        + (((31416:ℝ)/10000/9) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  refine p22_bjf_route1 (k := 9) (h := h) (sig := (31416:ℝ)/10000/9
    - (((31415:ℝ)/10000/9) ^ 3) / 6 + (((31416:ℝ)/10000/9) ^ 5) / 120)
    (phi := (361247:ℝ)/1000000) hh1 hh0 ?_ (p22_bjf_sinpos (by norm_num)) hsig
    (p22_bjf_hTbound hh1 hh0) (by unfold p22_bjf_T sqrt3; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · refine le_trans (p22_bjf_w9) ?_
    norm_num
  · have h1 : ((126:ℝ)/100 - 1) * (2 * (9:ℝ) * (2887 / 10000) * (361247:ℝ)/1000000) ≤ 506 / 1000 := by
      norm_num
    have hpi : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by linarith [Real.pi_gt_d4]
    linarith

/-- k=10 pack: route1 with the Taylor sigma window and exact Phi budget. -/
private theorem p22_bjf_pack10 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 10 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (10:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 10)) := by
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hsig : Real.sin (Real.pi/10)
      ≤ (31416:ℝ)/10000/10 - (((31415:ℝ)/10000/10) ^ 3) / 6
        + (((31416:ℝ)/10000/10) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  refine p22_bjf_route1 (k := 10) (h := h) (sig := (31416:ℝ)/10000/10
    - (((31415:ℝ)/10000/10) ^ 3) / 6 + (((31416:ℝ)/10000/10) ^ 5) / 120)
    (phi := (161489:ℝ)/500000) hh1 hh0 ?_ (p22_bjf_sinpos (by norm_num)) hsig
    (p22_bjf_hTbound hh1 hh0) (by unfold p22_bjf_T sqrt3; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · refine le_trans (p22_bjf_w10) ?_
    norm_num
  · have h1 : ((126:ℝ)/100 - 1) * (2 * (10:ℝ) * (2887 / 10000) * (161489:ℝ)/500000) ≤ 506 / 1000 := by
      norm_num
    have hpi : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by linarith [Real.pi_gt_d4]
    linarith

/-- k=11 pack: route1 with the Taylor sigma window and exact Phi budget. -/
private theorem p22_bjf_pack11 (h : ℝ) (hh1 : 1 ≤ h) (hh0 : h ≤ h0) :
    (0.591 - 0.0331 * 11 + 0.506 * lfun h)
      ≤ 2 * Real.pi - 2 * (11:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / 11)) := by
  have hT0nn : 0 ≤ p22_bjf_T h := by unfold p22_bjf_T sqrt3; positivity
  have hsig : Real.sin (Real.pi/11)
      ≤ (31416:ℝ)/10000/11 - (((31415:ℝ)/10000/11) ^ 3) / 6
        + (((31416:ℝ)/10000/11) ^ 5) / 120 :=
    p22_bjf_wtaylor (by norm_num)
  refine p22_bjf_route1 (k := 11) (h := h) (sig := (31416:ℝ)/10000/11
    - (((31415:ℝ)/10000/11) ^ 3) / 6 + (((31416:ℝ)/10000/11) ^ 5) / 120)
    (phi := (292191:ℝ)/1000000) hh1 hh0 ?_ (p22_bjf_sinpos (by norm_num)) hsig
    (p22_bjf_hTbound hh1 hh0) (by unfold p22_bjf_T sqrt3; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  · refine le_trans (p22_bjf_w11) ?_
    norm_num
  · have h1 : ((126:ℝ)/100 - 1) * (2 * (11:ℝ) * (2887 / 10000) * (292191:ℝ)/1000000) ≤ 506 / 1000 := by
      norm_num
    have hpi : (2:ℝ) * Real.pi ≥ 6283 / 1000 := by linarith [Real.pi_gt_d4]
    linarith

/-- HOL `BIEFJHU_explicit` (counting_spheres.hl:965).  Filled (PA22g wave) via
the corrected interior-worst-point route: piecewise chord/Phi-window slide on
`[1, h0]` (`p22_bjf_route2`, `k ∈ {3,4,5,6}`), single-piece slide
(`p22_bjf_route1`, `k ≥ 7`), polynomial `k`-windows (`w3..w11`, `wtail`), tail
by k-cancellation (`tail_phi`/`tail_mono`). -/
theorem BIEFJHU_explicit (h : ℝ) (k : ℕ) (hpa : packIneqDefAP22)
    (hh : 1 ≤ h ∧ h ≤ h0) (hk : 3 ≤ k) :
    (0.591 - 0.0331 * k + 0.506 * lfun h) ≤
      max 0 (regularSphericalPolygonAreaP22
        (h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2) k) := by
  show (0.591 - 0.0331 * k + 0.506 * lfun h) ≤
      max 0 (2 * Real.pi - 2 * (k:ℝ) * asn (p22_bjf_T h * Real.sin (Real.pi / k)))
  rcases Nat.lt_or_ge k 7 with hk7 | hk7
  · interval_cases k
    · exact le_trans (p22_bjf_pack3 h hh.1 hh.2) (le_max_right _ _)
    · exact le_trans (p22_bjf_pack4 h hh.1 hh.2) (le_max_right _ _)
    · exact le_trans (p22_bjf_pack5 h hh.1 hh.2) (le_max_right _ _)
    · exact le_trans (p22_bjf_pack6 h hh.1 hh.2) (le_max_right _ _)
  · rcases Nat.lt_or_ge k 12 with hk11 | hk12
    · interval_cases k
      · exact le_trans (p22_bjf_pack7 h hh.1 hh.2) (le_max_right _ _)
      · exact le_trans (p22_bjf_pack8 h hh.1 hh.2) (le_max_right _ _)
      · exact le_trans (p22_bjf_pack9 h hh.1 hh.2) (le_max_right _ _)
      · exact le_trans (p22_bjf_pack10 h hh.1 hh.2) (le_max_right _ _)
      · exact le_trans (p22_bjf_pack11 h hh.1 hh.2) (le_max_right _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hsig : Real.sin (Real.pi / k)
          ≤ (31416:ℝ)/10000/k := by
        have hslt : Real.sin (Real.pi / k) < Real.pi / (k:ℝ) :=
          Real.sin_lt (by positivity)
        have hpi : Real.pi / (k:ℝ) ≤ (31416:ℝ)/10000/k :=
          p22_div_le_div_nat_right (by positivity) (by linarith [Real.pi_lt_d4])
        linarith
      refine p22_bjf_route1 (k := k) (h := h) (sig := (31416:ℝ)/10000/k)
        (phi := (270126977:ℝ)/1000000000 * 12 / (k:ℝ))
        (hh1 := hh.1) (hh0 := hh.2) (hwin := ?hwin)
        (hsin0 := p22_bjf_sinpos (by omega)) (hsig := hsig)
        (hTb := p22_bjf_hTbound hh.1 hh.2) (hT0 := ?hT0)
        (hQ1 := ?hQ1) (hQ0p := ?hQ0p) (hphi := ?hphi)
        (hphiP := ?hphiP) (hmono := p22_bjf_tail_mono k hk12)
      · -- hwin (loose form, from the tail window)
        have hk1 : ((k:ℝ)) ≥ 12 := by exact_mod_cast hk12
        have h536 : (5.5367:ℝ) ≤ 5.186 + 0.0331 * 12 := by norm_num
        have hmul : (0.0331:ℝ) * 12 ≤ 0.0331 * (k:ℝ) :=
          mul_le_mul_of_nonneg_left hk1 (by norm_num)
        exact le_trans (p22_bjf_wtail hk12) (by linarith)
      · -- hT0 : 0 ≤ T h (positivity cannot use `1 ≤ h`; do it by parts)
        unfold p22_bjf_T
        refine add_nonneg ?_ ?_
        · exact div_nonneg
            (mul_nonneg (by linarith : (0:ℝ) ≤ h) (by unfold sqrt3; positivity))
            (by positivity)
        · exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
      · -- hQ1 : 235273/250000 * sig < 1
        have hk1 : ((k:ℝ)) ≥ 12 := by exact_mod_cast hk12
        have h1 : (235273:ℝ)/250000*(31416/10000/k)
            ≤ (235273:ℝ)/250000*(31416/10000/12) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact p22_div_le_div_real_left
            (by norm_num : (0:ℝ) ≤ (31416:ℝ)/10000) (by norm_num : (0:ℝ) < 12) hk1
        linarith [h1]
      · -- hQ0p : 0 < 1 - (235273/250000 * sig)^2, from 0 ≤ x < 1
        have hk1 : ((k:ℝ)) ≥ 12 := by exact_mod_cast hk12
        have h1 : (235273:ℝ)/250000*(31416/10000/k)
            ≤ (235273:ℝ)/250000*(31416/10000/12) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact p22_div_le_div_real_left
            (by norm_num : (0:ℝ) ≤ (31416:ℝ)/10000) (by norm_num : (0:ℝ) < 12) hk1
        have h2 : (235273:ℝ)/250000*(31416/10000/k) < 1 :=
          lt_of_le_of_lt h1 (by norm_num)
        have h3 : (0:ℝ) ≤ (235273:ℝ)/250000*(31416/10000/k) := by positivity
        nlinarith [h2, h3]
      · -- hphi: the k-cancelled Phi window, reduced to `tail_phi` at `k = 12`
        have hk1 : ((k:ℝ)) ≥ 12 := by exact_mod_cast hk12
        have hτk : ((235273:ℝ)/250000*(31416/10000/k))^2
            ≤ ((235273:ℝ)/250000*(31416/10000/12))^2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          exact mul_le_mul_of_nonneg_left
            (p22_div_le_div_real_left
              (by norm_num : (0:ℝ) ≤ (31416:ℝ)/10000)
              (by norm_num : (0:ℝ) < 12) hk1)
            (by norm_num)
        have htp := p22_bjf_tail_phi 12 (by norm_num)
        have hPhi : ((270126977:ℝ)/1000000000 * 12 / (k:ℝ))^2
            = ((270126977:ℝ)/1000000000)^2 * (((12:ℝ)/(k:ℝ))^2) := by
          rw [div_pow, div_pow]; ring
        have hSeq : ((31416:ℝ)/10000/k)^2
            = ((31416:ℝ)/10000/12)^2 * (((12:ℝ)/(k:ℝ))^2) := by
          rw [div_pow, div_pow, div_pow]; ring
        rw [hPhi, hSeq, ge_iff_le]
        have hP2 : (0:ℝ) ≤ ((12:ℝ)/(k:ℝ))^2 := by positivity
        have h1 : ((31416:ℝ)/10000/12)^2 * (((12:ℝ)/(k:ℝ))^2)
            ≤ (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
              * (((270126977:ℝ)/1000000000)^2 * (((12:ℝ)/(k:ℝ))^2)) := by
          have hstep := mul_le_mul_of_nonneg_right htp hP2
          have hassoc : (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
              * (((270126977:ℝ)/1000000000)^2 * (((12:ℝ)/(k:ℝ))^2))
              = (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
                * ((270126977:ℝ)/1000000000)^2 * (((12:ℝ)/(k:ℝ))^2) := by ring
          rw [hassoc]; exact hstep
        have h2 : (1 - ((235273:ℝ)/250000*(31416/10000/12))^2)
            * (((270126977:ℝ)/1000000000)^2 * (((12:ℝ)/(k:ℝ))^2))
            ≤ (1 - ((235273:ℝ)/250000*(31416/10000/k))^2)
              * (((270126977:ℝ)/1000000000)^2 * (((12:ℝ)/(k:ℝ))^2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [hτk]
        linarith [h1, h2]
      · -- hphiP : 0 < phi
        have hk1 : (0:ℝ) < (k:ℝ) := Nat.cast_pos.2 (by omega)
        have hA : (0:ℝ) < (270126977:ℝ)/1000000000 * 12 := by norm_num
        exact div_pos hA hk1


/-- HOL `UKBRPFE_explicit` (counting_spheres.hl:999). Filled (PA22d wave).
Erratum record (kept for the log): the gap function
`g x := 2π - 2x·asn(cos 0.797·sin(π/x)) - 2.097 + 0.0331x` is NOT monotone on
`[3,∞)` (it dips until x ≈ 9.3; min gap ≈ 0.137 at k = 9) - the PA22b plan
"k ≥ 7 monotone extension" was wrong.  Route taken: (a) `k ∈ {4..11}` finite
cases by the base3 template, one rational window per `k`
(`p22_ukb_base4..p22_ukb_base11`); (b) `k ≥ 12` closed directly without the
planned derivative machinery: `sin y ≤ y` + `p22_asn_le_add` with
`v ≤ 2.205/k ≤ 2.205/12` and window `s = 0.98` (`p22_ukb_hi`; margin ≈ 0.145
at k = 12, growing in `k`). -/
theorem UKBRPFE_explicit (k : ℕ) (hpa : packIneqDefAP22) (hk : 3 ≤ k) :
    (0.591 - 0.0331 * k + 0.506 * lfun 1 + 1) ≤
      max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) k) := by
  have hlf : (0.506 * lfun 1 : ℝ) = 0.506 := by
    have h1 : lfun (1:ℝ) = 1 := by norm_num [lfun, h0]
    rw [h1]; norm_num
  rcases Nat.lt_or_ge k 12 with h12 | hge
  · interval_cases k
    · exact p22_ukb3
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 4
          = 2 * Real.pi - 2 * 4 * asn (Real.cos 0.797 * Real.sin (Real.pi / 4)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((4:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 4 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base4 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 5
          = 2 * Real.pi - 2 * 5 * asn (Real.cos 0.797 * Real.sin (Real.pi / 5)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((5:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 5 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base5 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 6
          = 2 * Real.pi - 2 * 6 * asn (Real.cos 0.797 * Real.sin (Real.pi / 6)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((6:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 6 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base6 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 7
          = 2 * Real.pi - 2 * 7 * asn (Real.cos 0.797 * Real.sin (Real.pi / 7)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((7:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 7 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base7 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 8
          = 2 * Real.pi - 2 * 8 * asn (Real.cos 0.797 * Real.sin (Real.pi / 8)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((8:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 8 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base8 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 9
          = 2 * Real.pi - 2 * 9 * asn (Real.cos 0.797 * Real.sin (Real.pi / 9)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((9:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 9 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base9 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 10
          = 2 * Real.pi - 2 * 10 * asn (Real.cos 0.797 * Real.sin (Real.pi / 10)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((10:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 10 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base10 (le_max_right _ _)
    · rw [hlf,
        show regularSphericalPolygonAreaP22 (Real.cos 0.797) 11
          = 2 * Real.pi - 2 * 11 * asn (Real.cos 0.797 * Real.sin (Real.pi / 11)) from rfl]
      have hnum : (0.591:ℝ) - 0.0331 * ((11:ℕ):ℝ) + 0.506 + 1 = 2.097 - 0.0331 * 11 := by
        norm_num
      rw [hnum]
      exact le_trans p22_ukb_base11 (le_max_right _ _)
  · rw [hlf,
      show (0.591:ℝ) - 0.0331 * k + 0.506 + 1 = 2.097 - 0.0331 * k from by linarith,
      show regularSphericalPolygonAreaP22 (Real.cos 0.797) k
        = 2 * Real.pi - 2 * k * asn (Real.cos 0.797 * Real.sin (Real.pi / k)) from rfl]
    exact le_trans (p22_ukb_hi k hge) (le_max_right _ _)


/-- HOL `DLWCHEM_sum` (counting_spheres.hl:1020). Filled (PA22e wave).
Per-term `BIEFJHU_explicit` + `Finset.sum_le_sum`, linear decomposition
`∑ (0.591 - 0.0331·k i + 0.506·lfun (h i)) = 0.591·n - 0.0331·∑k + 0.506·∑lfun`,
then the counting window `0.3924·n + 6.4692 ≤ 4π` fails at `n ≥ 16` (exact
rational margin `453/2500 = 0.1812` over `4·3.1416`; `Real.pi_lt_d4`).
NEEDS: the proof consumes `BIEFJHU_explicit`, which is still `sorry` - the
`sorryAx` dependency is upstream (per-item numerical wave), not in this sum
layer; closing BIEFJHU closes this theorem for free. -/
theorem DLWCHEM_sum (h : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) (hpa : packIneqDefAP22)
    (hn : 12 < n)
    (hik : ∀ i : ℕ, i < n → 3 ≤ k i ∧ 1 ≤ h i ∧ h i ≤ h0)
    (hksum : ∑ i ∈ Finset.range n, k i ≤ 6 * n - 12)
    (hasum : ∑ i ∈ Finset.range n,
        max 0 (regularSphericalPolygonAreaP22
          (h i * sqrt3 / 4 + Real.sqrt (1 - (h i / 2) ^ 2) / 2) (k i)) ≤ 4 * Real.pi)
    (hlsum : 12 < ∑ i ∈ Finset.range n, lfun (h i)) : n < 16 := by
  by_contra hge
  have hn16 : 16 ≤ n := by omega
  have hnc : ((16:ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn16
  -- per-term BIEFJHU
  have hterm : ∀ i ∈ Finset.range n, (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i)) ≤
      max 0 (regularSphericalPolygonAreaP22
        (h i * sqrt3 / 4 + Real.sqrt (1 - (h i / 2) ^ 2) / 2) (k i)) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    exact BIEFJHU_explicit (h i) (k i) hpa ⟨(hik i hin).2.1, (hik i hin).2.2⟩ (hik i hin).1
  have hsumle := Finset.sum_le_sum hterm
  -- decompose the linear-in-(k, lfun) sum
  have hsplit : ∑ i ∈ Finset.range n, (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i))
      = (0.591:ℝ) * n - 0.0331 * ((∑ i ∈ Finset.range n, k i : ℕ) : ℝ)
        + 0.506 * (∑ i ∈ Finset.range n, lfun (h i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum (s := Finset.range n) (f := fun i => (k i : ℝ)) (a := (0.0331:ℝ)),
      ← Finset.mul_sum (s := Finset.range n) (f := fun i => lfun (h i)) (a := (0.506:ℝ)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum]
    ring
  have hka : ((∑ i ∈ Finset.range n, k i : ℕ) : ℝ) ≤ (6:ℝ) * n - 12 := by
    have h12 : (12:ℕ) ≤ 6 * n := by omega
    have h2 : ((∑ i ∈ Finset.range n, k i : ℕ) : ℝ) ≤ ((6 * n - 12 : ℕ) : ℝ) := by
      exact_mod_cast hksum
    rw [Nat.cast_sub h12, Nat.cast_mul] at h2
    simpa only [Nat.cast_ofNat] using h2
  have hkey : (0.591:ℝ) * n - 0.0331 * (6 * n - 12) + 0.506 * 12 ≤ 4 * Real.pi := by
    linarith
  have hmono : (0.591:ℝ) * 16 - 0.0331 * (6 * 16 - 12)
      ≤ 0.591 * n - 0.0331 * (6 * n - 12) := by linarith
  have hnum : (0.591:ℝ) * 16 - 0.0331 * (6 * 16 - 12) + 0.506 * 12 = 12.7476 := by norm_num
  have hpi : (4:ℝ) * Real.pi < 12.5664 := by
    have h := Real.pi_lt_d4
    linarith
  linarith

/-- HOL `XULJEPR_sum` (counting_spheres.hl:1052). Filled (PA22e wave).  Same
route as `DLWCHEM_sum` with the range split `range n = {0} ∪ Icc 1 (n-1)`
(`Finset.sum_range_add` + `Finset.sum_Ico_eq_sum_range`), `UKBRPFE_explicit`
at `i = 0` (the `+1` flat-sphere credit) and `BIEFJHU_explicit` on
`[1, n-1]`; the counting window `1 + 0.3924·n + 6.4692 ≤ 4π` already fails at
`n ≥ 13` (exact rational margin `1/250 = 0.004` over `4·3.1416`).
NEEDS: `sorryAx` dependency is the upstream `BIEFJHU_explicit` only
(`UKBRPFE_explicit` is closed); closing BIEFJHU closes this theorem for
free. -/
theorem XULJEPR_sum (h : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) (hpa : packIneqDefAP22)
    (hn : 12 < n) (h0eq : h 0 = 1)
    (hik : ∀ i : ℕ, i < n → 3 ≤ k i ∧ 1 ≤ h i ∧ h i ≤ h0)
    (hksum : ∑ i ∈ Finset.range n, k i ≤ 6 * n - 12)
    (hasum : max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) (k 0)) +
        ∑ i ∈ Finset.Icc 1 (n - 1),
          max 0 (regularSphericalPolygonAreaP22
            (h i * sqrt3 / 4 + Real.sqrt (1 - (h i / 2) ^ 2) / 2) (k i)) ≤
        4 * Real.pi)
    (hlsum : 12 < ∑ i ∈ Finset.range n, lfun (h i)) : False := by
  have hn0 : 0 < n := by omega
  -- (a) the linear decomposition of the range-n sum (same as DLWCHEM)
  have hsplit : ∑ i ∈ Finset.range n, (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i))
      = (0.591:ℝ) * n - 0.0331 * ((∑ i ∈ Finset.range n, k i : ℕ) : ℝ)
        + 0.506 * (∑ i ∈ Finset.range n, lfun (h i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum (s := Finset.range n) (f := fun i => (k i : ℝ)) (a := (0.0331:ℝ)),
      ← Finset.mul_sum (s := Finset.range n) (f := fun i => lfun (h i)) (a := (0.506:ℝ)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum]
    ring
  -- (b) split the range-n sum at 0: {0} ∪ [1, n-1]
  have hsplit2 : ∑ i ∈ Finset.range n, (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i))
      = (0.591 - 0.0331 * (k 0 : ℝ) + 0.506 * lfun (h 0)) +
        ∑ i ∈ Finset.Icc 1 (n - 1), (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i)) := by
    have hIcc : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hrw : Finset.range n = Finset.range (1 + (n - 1)) := by congr 1; omega
    rw [hrw, Finset.sum_range_add, Finset.sum_range_one,
      ← Finset.sum_Ico_eq_sum_range
        (f := fun i => (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i))) 1 n, hIcc]
  -- (c) i = 0 term via UKBRPFE (flat radius, + 1 credit)
  have hk0 : 3 ≤ k 0 := (hik 0 hn0).1
  have hgt0 : (1:ℝ) + (0.591 - 0.0331 * (k 0 : ℝ) + 0.506 * lfun (h 0))
      ≤ max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) (k 0)) := by
    rw [h0eq]; linarith [UKBRPFE_explicit (k 0) hpa hk0]
  -- (d) i in [1, n-1] terms via BIEFJHU
  have htermI : ∀ i ∈ Finset.Icc 1 (n - 1), (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i))
      ≤ max 0 (regularSphericalPolygonAreaP22
        (h i * sqrt3 / 4 + Real.sqrt (1 - (h i / 2) ^ 2) / 2) (k i)) := by
    intro i hi
    obtain ⟨_, hi2⟩ := Finset.mem_Icc.mp hi
    have hin : i < n := by omega
    exact BIEFJHU_explicit (h i) (k i) hpa ⟨(hik i hin).2.1, (hik i hin).2.2⟩ (hik i hin).1
  have hsumI := Finset.sum_le_sum htermI
  -- (e) combine
  have hcomb : (1:ℝ) + ∑ i ∈ Finset.range n, (0.591 - 0.0331 * (k i : ℝ) + 0.506 * lfun (h i))
      ≤ max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) (k 0))
        + ∑ i ∈ Finset.Icc 1 (n - 1), max 0 (regularSphericalPolygonAreaP22
          (h i * sqrt3 / 4 + Real.sqrt (1 - (h i / 2) ^ 2) / 2) (k i)) := by
    rw [hsplit2]; linarith
  -- (f) counting arithmetic: n >= 13 forces 1 + 0.3924n + 6.4692 <= 4pi, false
  have hka : ((∑ i ∈ Finset.range n, k i : ℕ) : ℝ) ≤ (6:ℝ) * n - 12 := by
    have h12 : (12:ℕ) ≤ 6 * n := by omega
    have h2 : ((∑ i ∈ Finset.range n, k i : ℕ) : ℝ) ≤ ((6 * n - 12 : ℕ) : ℝ) := by
      exact_mod_cast hksum
    rw [Nat.cast_sub h12, Nat.cast_mul] at h2
    simpa only [Nat.cast_ofNat] using h2
  have hkey : (1:ℝ) + 0.591 * n - 0.0331 * (6 * n - 12) + 0.506 * 12 ≤ 4 * Real.pi := by
    linarith
  have hn13 : ((13:ℝ)) ≤ (n : ℝ) := by
    exact_mod_cast (show ((13:ℕ)) ≤ n by omega)
  have hmono : (0.591:ℝ) * 13 - 0.0331 * (6 * 13 - 12)
      ≤ 0.591 * n - 0.0331 * (6 * n - 12) := by linarith
  have hnum : (1:ℝ) + 0.591 * 13 - 0.0331 * (6 * 13 - 12) + 0.506 * 12 = 12.5704 := by
    norm_num
  have hpi : (4:ℝ) * Real.pi < 12.5664 := by
    have h := Real.pi_lt_d4
    linarith
  linarith

/-- HOL `REAL_CONVEX_ON_SECOND_SECANT` (counting_spheres.hl:1099). Filled via
Lagrange MVT twice: `f'' ≥ 0` makes `f'` monotone on the interval (MVT on
`f'`), and MVT on `f` itself turns the secant slope into `f' c` at an
intermediate point `c`, which the monotonicity compares with `f' y`. -/
theorem REAL_CONVEX_ON_SECOND_SECANT (f f' f'' : ℝ → ℝ) (s : Set ℝ)
    (hi : isRealIntervalP22 s) (hs : ¬ ∃ a : ℝ, s = {a})
    (hd1 : ∀ x : ℝ, x ∈ s → HasDerivWithinAt f (f' x) s x)
    (hd2 : ∀ x : ℝ, x ∈ s → HasDerivWithinAt f' (f'' x) s x)
    (hnn : ∀ x : ℝ, x ∈ s → 0 ≤ f'' x) :
    ∀ x y : ℝ, x ∈ s → y ∈ s → f y - f x ≤ f' y * (y - x) := by
  obtain ⟨a, b, hseq⟩ := hi
  rcases lt_trichotomy a b with hab | hab | hab
  · -- the non-degenerate interval case
    have hdiff : ∀ z : ℝ, z ∈ Set.Ioo a b → HasDerivAt f (f' z) z := by
      intro z hz
      refine (hd1 z (by rw [hseq]; exact Set.mem_Icc.mpr ⟨hz.1.le, hz.2.le⟩)).hasDerivAt ?_
      rw [hseq, mem_nhds_iff]
      exact ⟨Set.Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
    have hdiff' : ∀ z : ℝ, z ∈ Set.Ioo a b → HasDerivAt f' (f'' z) z := by
      intro z hz
      refine (hd2 z (by rw [hseq]; exact Set.mem_Icc.mpr ⟨hz.1.le, hz.2.le⟩)).hasDerivAt ?_
      rw [hseq, mem_nhds_iff]
      exact ⟨Set.Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
    have hsubmem : ∀ {u v : ℝ}, u ∈ s → v ∈ s → Set.Icc u v ⊆ s := by
      intro u v hu hv z hz
      have hu' : u ∈ Set.Icc a b := by rw [← hseq]; exact hu
      have hv' : v ∈ Set.Icc a b := by rw [← hseq]; exact hv
      rw [hseq]
      exact Icc_subset_Icc hu'.1 hv'.2 hz
    have hcont : ∀ u v : ℝ, u ∈ s → v ∈ s → ContinuousOn f (Set.Icc u v) := by
      intro u v hu hv w hw
      exact ((hd1 w (hsubmem hu hv hw)).mono (hsubmem hu hv)).continuousWithinAt
    have hcont' : ∀ u v : ℝ, u ∈ s → v ∈ s → ContinuousOn f' (Set.Icc u v) := by
      intro u v hu hv w hw
      exact ((hd2 w (hsubmem hu hv hw)).mono (hsubmem hu hv)).continuousWithinAt
    have hdOn : ∀ u v : ℝ, u ∈ s → v ∈ s → DifferentiableOn ℝ f (Set.Ioo u v) := by
      intro u v hu hv z hz
      have hu' : u ∈ Set.Icc a b := by rw [← hseq]; exact hu
      have hv' : v ∈ Set.Icc a b := by rw [← hseq]; exact hv
      have hz' : z ∈ Set.Ioo a b :=
        Set.mem_Ioo.mpr ⟨by linarith [hu'.1, hz.1], by linarith [hz.2, hv'.2]⟩
      exact ((hdiff z hz').differentiableAt).differentiableWithinAt
    have hdOn' : ∀ u v : ℝ, u ∈ s → v ∈ s → DifferentiableOn ℝ f' (Set.Ioo u v) := by
      intro u v hu hv z hz
      have hu' : u ∈ Set.Icc a b := by rw [← hseq]; exact hu
      have hv' : v ∈ Set.Icc a b := by rw [← hseq]; exact hv
      have hz' : z ∈ Set.Ioo a b :=
        Set.mem_Ioo.mpr ⟨by linarith [hu'.1, hz.1], by linarith [hz.2, hv'.2]⟩
      exact ((hdiff' z hz').differentiableAt).differentiableWithinAt
    have hmono : ∀ u v : ℝ, u ∈ s → v ∈ s → u ≤ v → f' u ≤ f' v := by
      intro u v hu hv huv
      rcases lt_or_eq_of_le huv with hlt | heq
      · obtain ⟨c, hcmem, hc⟩ := exists_deriv_eq_slope f' hlt (hcont' u v hu hv)
          (hdOn' u v hu hv)
        have hu' : u ∈ Set.Icc a b := by rw [← hseq]; exact hu
        have hv' : v ∈ Set.Icc a b := by rw [← hseq]; exact hv
        have hcs : c ∈ s := hsubmem hu hv (Set.mem_Icc.mpr ⟨hcmem.1.le, hcmem.2.le⟩)
        have hcab : c ∈ Set.Ioo a b :=
          Set.mem_Ioo.mpr ⟨by linarith [hu'.1, hcmem.1], by linarith [hcmem.2, hv'.2]⟩
        have hdeq : f'' c = (f' v - f' u) / (v - u) := by
          rw [← HasDerivAt.deriv (hdiff' c hcab)]
          exact hc
        have h2 : 0 ≤ f'' c * (v - u) := mul_nonneg (hnn c hcs) (by linarith)
        rw [hdeq, div_mul_cancel₀ (f' v - f' u) (by linarith)] at h2
        linarith
      · exact heq ▸ le_refl _
    intro x y hx hy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · obtain ⟨c, hcmem, hc⟩ := exists_deriv_eq_slope f hlt (hcont x y hx hy)
        (hdOn x y hx hy)
      have hx' : x ∈ Set.Icc a b := by rw [← hseq]; exact hx
      have hy' : y ∈ Set.Icc a b := by rw [← hseq]; exact hy
      have hcab : c ∈ Set.Ioo a b :=
        Set.mem_Ioo.mpr ⟨by linarith [hx'.1, hcmem.1], by linarith [hcmem.2, hy'.2]⟩
      have hdeq : f' c = (f y - f x) / (y - x) := by
        rw [← HasDerivAt.deriv (hdiff c hcab)]
        exact hc
      have hle : f' c ≤ f' y :=
        hmono c y (hsubmem hx hy (Set.mem_Icc.mpr ⟨hcmem.1.le, hcmem.2.le⟩)) hy
          (le_of_lt (by linarith [hcmem.2]))
      rw [hdeq, div_le_iff₀ (by linarith)] at hle
      exact hle
    · rw [heq]; simp
    · obtain ⟨c, hcmem, hc⟩ := exists_deriv_eq_slope f hgt (hcont y x hy hx)
        (hdOn y x hy hx)
      have hy' : y ∈ Set.Icc a b := by rw [← hseq]; exact hy
      have hx' : x ∈ Set.Icc a b := by rw [← hseq]; exact hx
      have hcab : c ∈ Set.Ioo a b :=
        Set.mem_Ioo.mpr ⟨by linarith [hy'.1, hcmem.1], by linarith [hcmem.2, hx'.2]⟩
      have hdeq : f' c = (f x - f y) / (x - y) := by
        rw [← HasDerivAt.deriv (hdiff c hcab)]
        exact hc
      have hge : f' y ≤ f' c :=
        hmono y c hy (hsubmem hy hx (Set.mem_Icc.mpr ⟨hcmem.1.le, hcmem.2.le⟩))
          (le_of_lt (by linarith [hcmem.1]))
      rw [hdeq, le_div_iff₀ (by linarith)] at hge
      linarith [show f' y * (y - x) = -(f' y * (x - y)) from by ring]
  · -- `a = b` makes `s` a singleton
    exact absurd ⟨a, by rw [hseq, ← hab, Set.Icc_self]⟩ hs
  · -- `b < a` makes `s` empty
    intro x y hx hy
    rw [hseq] at hx
    have hempty : Set.Icc a b = ∅ := by
      refine Set.ext (fun z => ⟨fun h => ?_, fun h => absurd h (Set.notMem_empty z)⟩)
      exact absurd (le_trans h.1 h.2) (by linarith)
    rw [hempty] at hx
    exact absurd hx (by simp)

/-- Derivative of `sin y * t` (chain-rule helper for the `g`-function kit). -/
private theorem p22_g_sin_mul (t : ℝ) (x : ℝ) :
    HasDerivAt (fun y => Real.sin y * t) (Real.cos x * t) x :=
  (Real.hasDerivAt_sin x).mul_const t

/-- First derivative of `x - asn(sin x · t)`. -/
private theorem p22_g_deriv1 (t : ℝ) (x : ℝ) (h1 : Real.sin x * t ≠ -1)
    (h2 : Real.sin x * t ≠ 1) :
    HasDerivAt (fun y => y - asn (Real.sin y * t))
      (1 - t * Real.cos x / Real.sqrt (1 - (Real.sin x * t) ^ 2)) x := by
  have harc := (Real.hasDerivAt_arcsin h1 h2).comp x (p22_g_sin_mul t x)
  refine (hasDerivAt_id x).sub (harc.congr_deriv ?_)
  ring

/-- Second derivative of `x - asn(sin x · t)`, in normalized form. -/
private theorem p22_g_deriv2 (t : ℝ) (x : ℝ) (hx : |Real.sin x * t| < 1) :
    HasDerivAt (fun y => 1 - t * Real.cos y / Real.sqrt (1 - (Real.sin y * t) ^ 2))
      (t * (1 - t ^ 2) * Real.sin x *
        ((Real.sqrt (1 - (Real.sin x * t) ^ 2)) ^ 3)⁻¹) x := by
  have hApos : 0 < 1 - (Real.sin x * t) ^ 2 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
    nlinarith [hlo, hhi]
  have hAnz : (1:ℝ) - (Real.sin x * t) ^ 2 ≠ 0 := ne_of_gt hApos
  have hA : HasDerivAt (fun y => 1 - (Real.sin y * t) ^ 2)
      (0 - 2 * (Real.sin x * t) ^ (2 - 1) * (Real.cos x * t)) x :=
    (hasDerivAt_const (c := (1:ℝ)) (x := x)).sub ((p22_g_sin_mul t x).pow 2)
  have hS : HasDerivAt (fun y => (Real.sqrt (1 - (Real.sin y * t) ^ 2))⁻¹)
      (-(1 / (2 * Real.sqrt (1 - (Real.sin x * t) ^ 2)) *
          (0 - 2 * (Real.sin x * t) ^ (2 - 1) * (Real.cos x * t))) /
        ((Real.sqrt (1 - (Real.sin x * t) ^ 2)) ^ 2)) x :=
    HasDerivAt.inv ((Real.hasDerivAt_sqrt hAnz).comp x hA)
      (ne_of_gt (Real.sqrt_pos.mpr hApos))
  have hc : HasDerivAt (fun y => t * Real.cos y)
      (0 * Real.cos x + t * (-Real.sin x)) x :=
    (hasDerivAt_const (c := t) (x := x)).mul (Real.hasDerivAt_cos x)
  have hmul := hc.mul hS
  exact ((hasDerivAt_const (c := (1:ℝ)) (x := x)).sub hmul).congr_deriv (by
    have hSin2 : t ^ 2 * Real.sin x ^ 2 = (Real.sin x * t) ^ 2 := by ring
    have hApos' : 0 < 1 - t ^ 2 * Real.sin x ^ 2 := by rw [hSin2]; exact hApos
    have hSq : (Real.sqrt (1 - t ^ 2 * Real.sin x ^ 2)) ^ 2 = 1 - t ^ 2 * Real.sin x ^ 2 :=
      Real.sq_sqrt (le_of_lt hApos')
    have hS0 : Real.sqrt (1 - t ^ 2 * Real.sin x ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hApos')
    have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    field_simp [hSq, hS0]
    rw [hSq]
    ring_nf
    rw [hc2]
    ring)

/-- HOL `asn_sin_t''_alt` (counting_spheres.hl:1122, Calc_derivative form).
GIANT. -/
theorem asn_sin_t_sec_alt (x t alpha : ℝ) (h1 : |Real.sin x * t| < 1)
    (h2 : Real.cos alpha = Real.sin x * t) :
    derivedFormP22 (fun x => 1 - (Real.cos x * t) * (Real.sqrt (1 - (Real.sin x * t) ^ 2))⁻¹)
      (fun x => t * (1 - t ^ 2) * Real.sin x * (|Real.sin alpha| ^ 3)⁻¹) x
      (Set.Icc 0 Real.pi) := by
  unfold derivedFormP22
  have habs : |Real.sin alpha| = Real.sqrt (1 - (Real.sin x * t) ^ 2) := by
    have hsq : (|Real.sin alpha|) ^ 2 = 1 - (Real.sin x * t) ^ 2 := by
      rw [sq_abs (Real.sin alpha), ← h2]
      linarith [Real.sin_sq_add_cos_sq alpha]
    rw [← hsq]
    exact (Real.sqrt_sq (abs_nonneg (Real.sin alpha))).symm
  rw [habs]
  refine (p22_g_deriv2 t x h1).hasDerivWithinAt.congr (fun y _ => by ring) (by ring)
/-- HOL `real_interval_not_sing` (counting_spheres.hl:1159). -/
theorem real_interval_not_sing (a b : ℝ) (h : a < b) :
    ¬ ∃ c : ℝ, Set.Icc a b = {c} := by
  rintro ⟨c, hc⟩
  have ha : a = c := by
    have : a ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨le_refl a, le_of_lt h⟩
    rw [hc] at this
    exact Set.mem_singleton_iff.mp this
  have hb : b = c := by
    have : b ∈ Set.Icc a b := Set.mem_Icc.mpr ⟨le_of_lt h, le_refl b⟩
    rw [hc] at this
    exact Set.mem_singleton_iff.mp this
  exact absurd (ha.trans hb.symm) (ne_of_lt h)

/-- HOL `g_convex` (counting_spheres.hl:1173). Filled via the explicit derivative
pair `(f', f'')` with `f'' x = t(1-t²) sin x (1-t²sin²x)^{-3/2} ≥ 0` on `[0,π]`. -/
theorem g_convex (t : ℝ) (ht : 0 < t ∧ t < 1) :
    ∃ s : Set ℝ, ∃ f' f'' : ℝ → ℝ,
      s = Set.Icc 0 Real.pi ∧ isRealIntervalP22 s ∧ ¬ ∃ a : ℝ, s = {a} ∧
      (∀ x : ℝ, x ∈ s → HasDerivWithinAt (fun x => x - asn (Real.sin x * t)) (f' x) s x) ∧
      (∀ x : ℝ, x ∈ s → HasDerivWithinAt f' (f'' x) s x) ∧
      (∀ x : ℝ, x ∈ s → 0 ≤ f'' x) := by
  refine ⟨Set.Icc 0 Real.pi,
    fun x => 1 - t * Real.cos x / Real.sqrt (1 - (Real.sin x * t) ^ 2),
    fun x => t * (1 - t ^ 2) * Real.sin x *
      ((Real.sqrt (1 - (Real.sin x * t) ^ 2)) ^ 3)⁻¹,
    rfl, ⟨0, Real.pi, rfl⟩, ?_⟩
  -- the ¬-conjunct absorbs the three HasDerivWithinAt/≤ clauses by precedence
  rintro ⟨a, ha⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_refl _, Real.pi_pos.le⟩
  have hpi : (Real.pi:ℝ) ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_refl _⟩
  rw [ha.1, Set.mem_singleton_iff] at h0 hpi
  exact Real.pi_ne_zero (hpi.trans h0.symm)

/-- HOL `GOTCJAH_convex_sum` (counting_spheres.hl:1230). Filled: Jensen for
`g = x - asn(sin x · t)` on `[0,π]` (convex by `f'' ≥ 0`). -/
theorem GOTCJAH_convex_sum (n : ℕ) (t : ℝ) (bet : ℕ → ℝ) (u : ℝ) (hn : 0 < n)
    (hu1 : u ≤ n * Real.pi) (hu2 : 0 ≤ u) (ht : 0 < t ∧ t < 1)
    (hsum : ∑ i ∈ Finset.range n, bet i = u)
    (hb : ∀ i : ℕ, i < n → 0 ≤ bet i ∧ bet i ≤ Real.pi) :
    u - n * asn (Real.sin (u / n) * t) ≤
      ∑ i ∈ Finset.range n, (bet i - asn (Real.sin (bet i) * t)) := by
  classical
  have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  -- `g` is convex on [0,π]: second derivative `t(1-t²) sin x · (1-t²sin²x)^{-3/2} ≥ 0`
  have habs : ∀ y : ℝ, |Real.sin y * t| < 1 := fun y => by
    rw [abs_mul, abs_of_pos ht.1]
    calc |Real.sin y| * t ≤ 1 * t :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one y) (le_of_lt ht.1)
      _ < 1 := by linarith
  have hqne : ∀ y : ℝ, Real.sin y * t ≠ -1 ∧ Real.sin y * t ≠ 1 := fun y => by
    have hb := habs y
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rw [hc] at hb; simp at hb
    · rw [hc] at hb; simp at hb
  have hD : Convex ℝ (Set.Icc 0 Real.pi) := convex_Icc 0 Real.pi
  have hcont1 : Continuous (fun x => asn (Real.sin x * t)) :=
    Real.continuous_arcsin.comp ((Real.continuous_sin).mul continuous_const)
  have hf : ContinuousOn (fun x => x - asn (Real.sin x * t)) (Set.Icc 0 Real.pi) :=
    (Continuous.sub continuous_id hcont1).continuousOn
  have hcv : ConvexOn ℝ (Set.Icc 0 Real.pi) (fun x => x - asn (Real.sin x * t)) :=
    convexOn_of_hasDerivWithinAt2_nonneg hD hf
      (fun _ _ => (p22_g_deriv1 t _ (hqne _).1 (hqne _).2).hasDerivWithinAt)
      (fun _ _ => (p22_g_deriv2 t _ (habs _)).hasDerivWithinAt)
      (fun x hx => by
        have hxI : x ∈ Set.Icc (0:ℝ) Real.pi := interior_subset hx
        have h1 : 0 ≤ t := le_of_lt ht.1
        have h2 : 0 ≤ 1 - t ^ 2 := by
          have hte : t ^ 2 ≤ t := by nlinarith [ht.1, ht.2]
          nlinarith
        have h3 : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc hxI
        have h4 : 0 < 1 - (Real.sin x * t) ^ 2 := by
          obtain ⟨hlo, hhi⟩ := abs_lt.mp (habs x)
          nlinarith [hlo, hhi]
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3)
          (inv_nonneg.mpr (le_of_lt (pow_pos (Real.sqrt_pos.mpr h4) 3))))
  have hun : u / n ∈ Set.Icc 0 Real.pi := by
    rw [Set.mem_Icc]
    constructor
    · exact div_nonneg hu2 (le_of_lt (by positivity))
    · rw [div_le_iff₀ (by positivity), mul_comm Real.pi (n:ℝ)]
      exact hu1
  have hw0 : ∀ i ∈ Finset.range n, (0:ℝ) ≤ 1 / n := fun i _ =>
    div_nonneg zero_le_one (le_of_lt (by positivity))
  have hw1 : ∑ i ∈ Finset.range n, ((1:ℝ) / n) = 1 := by
    rw [← Finset.sum_div, Finset.sum_const, Finset.card_range, Nat.smul_one_eq_cast,
      div_self (by positivity)]
  have hmem : ∀ i ∈ Finset.range n, bet i ∈ Set.Icc 0 Real.pi := fun i hi =>
    Set.mem_Icc.mpr (hb i (Finset.mem_range.mp hi))
  have key := hcv.map_sum_le hw0 hw1 hmem
  have hL : ∑ i ∈ Finset.range n, ((1:ℝ)/n) • bet i = u / n := by
    have h1 : ∀ i ∈ Finset.range n, ((1:ℝ)/n) • bet i = (1:ℝ)/n * bet i := fun i _ => rfl
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum]
    field_simp
  rw [hL] at key
  have key' : (fun x => x - asn (Real.sin x * t)) (u / n)
      ≤ (1:ℝ)/n * ∑ i ∈ Finset.range n, (bet i - asn (Real.sin (bet i) * t)) := by
    have h2 : ∀ i ∈ Finset.range n, ((1:ℝ)/n) • (bet i - asn (Real.sin (bet i) * t))
        = (1:ℝ)/n * (bet i - asn (Real.sin (bet i) * t)) := fun i _ => rfl
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at key
    exact key
  have hfinal := mul_le_mul_of_nonneg_left key'
      (le_of_lt (show (0:ℝ) < n from by positivity))
  rw [← mul_assoc, mul_one_div_cancel hn0, one_mul] at hfinal
  have e1 : (n:ℝ) * ((fun x => x - asn (Real.sin x * t)) (u / n))
      = u - n * asn (Real.sin (u / n) * t) := by
    rw [mul_sub, mul_div_cancel₀ _ hn0]
  rw [← e1]
  exact hfinal

/-- Linearity of `⬝ᵥ` in the left argument. -/
theorem dotV_smul_left (t : ℝ) (a b : V3) : (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) := by
  show ((t • a : V3).ofLp) ⬝ᵥ b.ofLp = t * (a.ofLp ⬝ᵥ b.ofLp)
  rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]

/-- Linearity of `⬝ᵥ` in the right argument. -/
theorem dotV_smul_right (a : V3) (t : ℝ) (b : V3) : a ⬝ᵥ (t • b) = t * (a ⬝ᵥ b) := by
  show a.ofLp ⬝ᵥ ((t • b : V3).ofLp) = t * (a.ofLp ⬝ᵥ b.ofLp)
  rw [WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]

/-- Additivity of `⬝ᵥ` in the left argument. -/
theorem dotV_add_left (a b c : V3) : (a + b) ⬝ᵥ c = a ⬝ᵥ c + b ⬝ᵥ c := by
  show ((a + b : V3).ofLp) ⬝ᵥ c.ofLp = a.ofLp ⬝ᵥ c.ofLp + b.ofLp ⬝ᵥ c.ofLp
  rw [WithLp.ofLp_add, add_dotProduct]

/-- Additivity of `⬝ᵥ` in the right argument. -/
theorem dotV_add_right (a b c : V3) : a ⬝ᵥ (b + c) = a ⬝ᵥ b + a ⬝ᵥ c := by
  show a.ofLp ⬝ᵥ ((b + c : V3).ofLp) = a.ofLp ⬝ᵥ b.ofLp + a.ofLp ⬝ᵥ c.ofLp
  rw [WithLp.ofLp_add, dotProduct_add]

/-- Subtraction in the left argument of `⬝ᵥ`. -/
theorem dotV_sub_left (a b c : V3) : (a - b) ⬝ᵥ c = a ⬝ᵥ c - b ⬝ᵥ c := by
  show ((a - b : V3).ofLp) ⬝ᵥ c.ofLp = a.ofLp ⬝ᵥ c.ofLp - b.ofLp ⬝ᵥ c.ofLp
  rw [WithLp.ofLp_sub, sub_dotProduct]

/-- Subtraction in the right argument of `⬝ᵥ`. -/
theorem dotV_sub_right (a b c : V3) : a ⬝ᵥ (b - c) = a ⬝ᵥ b - a ⬝ᵥ c := by
  show a.ofLp ⬝ᵥ ((b - c : V3).ofLp) = a.ofLp ⬝ᵥ b.ofLp - a.ofLp ⬝ᵥ c.ofLp
  rw [WithLp.ofLp_sub, dotProduct_sub]

/-- Commutativity of `⬝ᵥ`. -/
theorem dotV_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a := by
  show a.ofLp ⬝ᵥ b.ofLp = b.ofLp ⬝ᵥ a.ofLp
  exact dotProduct_comm a.ofLp b.ofLp

/-- The `V3`-to-`Fin 3 → ℝ` coercion of the zero vector is the zero function. -/
theorem coeV_zero : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

/-- HOL `dih_dot` (counting_spheres.hl:1272). Filled: the projected edge vectors
are orthogonal, so the dihedral is `arccos 0 = π/2`. -/
theorem dih_dot (u v w : V3) (hu : u ≠ 0) (h1 : (w - u) ⬝ᵥ v = 0)
    (h2 : (w - u) ⬝ᵥ u = 0) : dihV 0 u v w = Real.pi / 2 := by
  have hwu : w ⬝ᵥ u = u ⬝ᵥ u := by
    rw [dotV_sub_left] at h2
    linarith
  have hvw : v ⬝ᵥ w = v ⬝ᵥ u := by
    have h3 : v ⬝ᵥ (w - u) = 0 := by rw [dotV_comm]; exact h1
    rw [dotV_sub_right] at h3
    linarith
  have hnum : ((u.ofLp ⬝ᵥ u.ofLp) • v.ofLp - (v.ofLp ⬝ᵥ u.ofLp) • u.ofLp) ⬝ᵥ
      ((u.ofLp ⬝ᵥ u.ofLp) • w.ofLp - (w.ofLp ⬝ᵥ u.ofLp) • u.ofLp) = 0 := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hwu, hvw, dotProduct_comm u.ofLp w.ofLp, hwu]
    ring
  simp only [dihV, arcV, WithLp.ofLp_sub, WithLp.ofLp_smul, sub_zero,
    WithLp.ofLp_zero, hnum, zero_div]
  exact Real.arccos_zero

/-- HOL `abs_1_prod` (counting_spheres.hl:1295). -/
theorem abs_1_prod (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact le_trans (mul_le_mul hx hy (by norm_num) (by norm_num)) (by norm_num)

private theorem dlinP {p1 p2 q1 q2 : Fin 3 → ℝ} (a1 a2 b1 b2 : ℝ) :
    (a1 • p1 - a2 • p2) ⬝ᵥ (b1 • q1 - b2 • q2)
      = a1 * b1 * (p1 ⬝ᵥ q1) - a1 * b2 * (p1 ⬝ᵥ q2)
        - a2 * b1 * (p2 ⬝ᵥ q1) + a2 * b2 * (p2 ⬝ᵥ q2) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul]
  ring

private theorem sqdist (w : V3) : (dist w 0) ^ 2 = w ⬝ᵥ w := by
  rw [dist_eq_norm, norm_sq_eq_dot]
  simp

private theorem sqeq (w : V3) (t : ℝ) (ht : 0 ≤ t) (h : (dist w 0) ^ 2 = t ^ 2) :
    dist w 0 = t := by
  by_contra hne
  have hdn : 0 ≤ dist w 0 := dist_nonneg
  have h1 : (dist w 0 - t) * (dist w 0 + t) = 0 := by
    have h2 : dist w 0 ^ 2 - t ^ 2 = 0 := by rw [h, sub_self]
    nlinarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hne (by linarith)
  · have h3 : dist w 0 = 0 := by linarith
    have h4 : t = 0 := by linarith
    exact hne (h3.trans h4.symm)

private theorem collinear3_132 {x y z : V3} (h : Collinear3 x y z) : Collinear3 x z y := by
  simp only [Collinear3] at h ⊢
  rw [show ({x, z, y} : Set V3) = ({x, y, z} : Set V3) from by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  exact h

private theorem mem_line_of_col {v w : V3} (hv : v ≠ 0) (hcol : Collinear3 0 v w) :
    w ∈ (affineSpan ℝ ({0, v} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := v) (w1 := w) hv).mp hcol
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨c, ?_⟩
  rw [AffineMap.lineMap_apply]
  simp only [vadd_eq_add, vsub_eq_sub, sub_zero, add_zero]
  simp only [sub_zero] at hc
  rw [hc]

/-- HOL `sloc2_ortho` (counting_spheres.hl:1306). GIANT. Filled: right
spherical-triangle identity `cos alp = sin bet * t`.  With Gram scalars
`A := va⬝ᵥva`, `B := vb⬝ᵥvb`, `C := vc⬝ᵥvc`, `x := vb⬝ᵥvc`, `y := va⬝ᵥvc`,
`z := va⬝ᵥvb` and the projections onto axis-orthogonal complements
(`X := A•vb - z•va` etc.), the right angle `dihV 0 vc va vb = π/2` gives
`C*z = x*y`; the six dot/norm expansions and positivity of `A*C - y²`,
`B*C - x²`, `A*B*C² - x²*y²` (scaled norms of nonzero projections,
nonzeroness from `¬ Coplanar` via `coplanar_triple`/`collinear3_iff_smul`)
yield the values of `cos alp`, `sin bet`, `t`; the endgame assembles through
the squared route `(cos alp)² = x²*(A*C - y²)/(A*B*C² - x²*y²)
= (1 - q_b²) * t²` with explicit `div_mul_div_comm` / cross-multiplication
chains (`field_simp` on the sqrt-heavy assembly goals mis-clears
denominators and is avoided) plus the sign `0 ≤ cos alp * (sin bet * t)`
(both factors carry the sign of `x`).  Statements frozen; do not restate. -/
theorem sloc2_ortho (va vb vc : V3)
    (hcp : ¬ Coplanar ({0, va, vb, vc} : Set V3))
    (h : dihV 0 vc va vb = Real.pi / 2) :
    let bet := dihV 0 vb vc va
    let alp := dihV 0 va vb vc
    let t := Real.cos (arcV 0 vb vc)
    Real.cos alp = Real.sin bet * t := by
  show Real.cos (dihV 0 va vb vc)
      = Real.sin (dihV 0 vb vc va) * Real.cos (arcV 0 vb vc)
  -- ## nondegeneracy
  have hv0 : va ≠ 0 := by
    intro he
    apply hcp
    rw [show ({0, va, vb, vc} : Set V3) = {0, vb, vc} from by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [he]; tauto]
    exact coplanar_triple 0 vb vc
  have hw0 : vb ≠ 0 := by
    intro he
    apply hcp
    rw [show ({0, va, vb, vc} : Set V3) = {0, va, vc} from by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [he]; tauto]
    exact coplanar_triple 0 va vc
  have hu0 : vc ≠ 0 := by
    intro he
    apply hcp
    rw [show ({0, va, vb, vc} : Set V3) = {0, va, vb} from by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [he]; tauto]
    exact coplanar_triple 0 va vb
  have n1 : ¬ Collinear3 0 va vb := by
    intro hcol
    apply hcp
    refine ⟨(0:V3), va, vc, ?_⟩
    have hmem := mem_line_of_col hv0 hcol
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact (affineSpan_mono ℝ (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)) hmem
    · exact mem_affineSpan ℝ (by simp)
  have n2 : ¬ Collinear3 0 va vc := by
    intro hcol
    apply hcp
    refine ⟨(0:V3), va, vb, ?_⟩
    have hmem := mem_line_of_col hv0 hcol
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact (affineSpan_mono ℝ (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)) hmem
  have n1' : ¬ Collinear3 0 vb va := fun hcol => n1 (collinear3_132 hcol)
  have n2' : ¬ Collinear3 0 vc va := fun hcol => n2 (collinear3_132 hcol)
  have n3 : ¬ Collinear3 0 vb vc := by
    intro hcol
    apply hcp
    refine ⟨(0:V3), va, vb, ?_⟩
    have hmem := mem_line_of_col hw0 hcol
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact (affineSpan_mono ℝ (by
        intro q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)) hmem
  have n3' : ¬ Collinear3 0 vc vb := fun hcol => n3 (collinear3_132 hcol)
  -- ## Cauchy-Schwarz
  have qbnd : ∀ u v : V3, u ≠ 0 → v ≠ 0 →
      -1 ≤ (u ⬝ᵥ v) / (dist u 0 * dist v 0) ∧
        (u ⬝ᵥ v) / (dist u 0 * dist v 0) ≤ 1 := by
    intro u v hu hv
    have hd1 : dist u 0 = ‖u‖ := by rw [dist_eq_norm, sub_zero]
    have hd2 : dist v 0 = ‖v‖ := by rw [dist_eq_norm, sub_zero]
    have hle : |u ⬝ᵥ v| ≤ ‖u‖ * ‖v‖ := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact abs_real_inner_le_norm u v
    have h1 : |(u ⬝ᵥ v) / (dist u 0 * dist v 0)| ≤ 1 := by
      rw [abs_div, hd1, hd2, abs_mul, abs_of_nonneg (norm_nonneg u),
        abs_of_nonneg (norm_nonneg v)]
      exact div_le_one (by positivity) |>.mpr hle
    exact abs_le.mp h1
  -- ## dihedral unfolding
  have keyd : ∀ w1 w2 w3 : V3, dihV 0 w1 w2 w3 =
      Real.arccos ((((w1 ⬝ᵥ w1) • w2 - (w2 ⬝ᵥ w1) • w1 : V3) ⬝ᵥ
          ((w1 ⬝ᵥ w1) • w3 - (w3 ⬝ᵥ w1) • w1 : V3)) /
        (dist ((w1 ⬝ᵥ w1) • w2 - (w2 ⬝ᵥ w1) • w1) 0 *
          dist ((w1 ⬝ᵥ w1) • w3 - (w3 ⬝ᵥ w1) • w1) 0)) := by
    intro w1 w2 w3
    simp only [dihV, arcV, sub_zero, WithLp.ofLp_zero]
  -- ## Gram scalars
  set A := va ⬝ᵥ va with hAdef
  set B := vb ⬝ᵥ vb with hBdef
  set C := vc ⬝ᵥ vc with hCdef
  set x := vb ⬝ᵥ vc with hxdef
  set y := va ⬝ᵥ vc with hydef
  set z := va ⬝ᵥ vb with hzdef
  have hApos : 0 < A := by
    rw [hAdef]
    have h1 : ‖va‖ ^ 2 = va ⬝ᵥ va := norm_sq_eq_dot va
    have h3 : ‖va‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    rw [← h1]; exact sq_pos_of_ne_zero h3
  have hBpos : 0 < B := by
    rw [hBdef]
    have h1 : ‖vb‖ ^ 2 = vb ⬝ᵥ vb := norm_sq_eq_dot vb
    have h3 : ‖vb‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    rw [← h1]; exact sq_pos_of_ne_zero h3
  have hCpos : 0 < C := by
    rw [hCdef]
    have h1 : ‖vc‖ ^ 2 = vc ⬝ᵥ vc := norm_sq_eq_dot vc
    have h3 : ‖vc‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    rw [← h1]; exact sq_pos_of_ne_zero h3
  -- ## projections
  set X := A • vb - z • va with hXdef
  set Y := A • vc - y • va with hYdef
  set U := B • vc - x • vb with hUdef
  set V := B • va - z • vb with hVdef
  have hXne : X ≠ 0 := by
    intro hXz
    apply n1
    rw [hXdef, sub_eq_zero] at hXz
    refine (collinear3_iff_smul (v := (0:V3)) (w := va) (w1 := vb) hv0).mpr ⟨z / A, ?_⟩
    simp only [sub_zero]
    rw [← inv_smul_smul₀ (a := A) hApos.ne' vb, hXz, smul_smul, inv_mul_eq_div]
  have hYne : Y ≠ 0 := by
    intro hYz
    apply n2
    rw [hYdef, sub_eq_zero] at hYz
    refine (collinear3_iff_smul (v := (0:V3)) (w := va) (w1 := vc) hv0).mpr ⟨y / A, ?_⟩
    simp only [sub_zero]
    rw [← inv_smul_smul₀ (a := A) hApos.ne' vc, hYz, smul_smul, inv_mul_eq_div]
  have hUne : U ≠ 0 := by
    intro hUz
    apply n3
    rw [hUdef, sub_eq_zero] at hUz
    refine (collinear3_iff_smul (v := (0:V3)) (w := vb) (w1 := vc) hw0).mpr ⟨x / B, ?_⟩
    simp only [sub_zero]
    rw [← inv_smul_smul₀ (a := B) hBpos.ne' vc, hUz, smul_smul, inv_mul_eq_div]
  have hVne : V ≠ 0 := by
    intro hVz
    apply n1'
    rw [hVdef, sub_eq_zero] at hVz
    refine (collinear3_iff_smul (v := (0:V3)) (w := vb) (w1 := va) hw0).mpr ⟨z / B, ?_⟩
    simp only [sub_zero]
    rw [← inv_smul_smul₀ (a := B) hBpos.ne' va, hVz, smul_smul, inv_mul_eq_div]
  -- ## dot/norm expansions
  have eXY : X ⬝ᵥ Y = A ^ 2 * x - A * y * z := by
    rw [hXdef, hYdef]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [dlinP, ← hxdef, dotV_comm vb va, ← hzdef, ← hydef, ← hAdef]
    ring
  have eX2 : ‖X‖ ^ 2 = A ^ 2 * B - A * z ^ 2 := by
    rw [norm_sq_eq_dot, hXdef]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [dlinP, dotV_comm vb va, ← hzdef, ← hBdef, ← hAdef]
    ring
  have eY2 : ‖Y‖ ^ 2 = A ^ 2 * C - A * y ^ 2 := by
    rw [norm_sq_eq_dot, hYdef]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [dlinP, dotV_comm vc va, ← hydef, ← hCdef, ← hAdef]
    ring
  have eUV : U ⬝ᵥ V = B ^ 2 * y - B * x * z := by
    rw [hUdef, hVdef]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [dlinP, dotV_comm vc va, ← hydef, dotV_comm vc vb, ← hxdef, dotV_comm vb va,
      ← hzdef, ← hBdef]
    ring
  have eU2 : ‖U‖ ^ 2 = B ^ 2 * C - B * x ^ 2 := by
    rw [norm_sq_eq_dot, hUdef]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [dlinP, dotV_comm vc vb, ← hxdef, ← hCdef, ← hBdef]
    ring
  have eV2 : ‖V‖ ^ 2 = B ^ 2 * A - B * z ^ 2 := by
    rw [norm_sq_eq_dot, hVdef]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
    rw [dlinP, ← hzdef, dotV_comm vb va, ← hzdef, ← hBdef, ← hAdef]
    ring
  -- ## right angle: C * z = x * y
  have hR : C * z = x * y := by
    have hvap : (C • va - y • vc : V3) ≠ 0 := by
      intro hzero
      apply n2'
      refine (collinear3_iff_smul (v := (0:V3)) (w := vc) (w1 := va) hu0).mpr ⟨y / C, ?_⟩
      have h1 : C • va = y • vc := sub_eq_zero.mp hzero
      simp only [sub_zero]
      rw [← inv_smul_smul₀ (a := C) hCpos.ne' va, h1, smul_smul, inv_mul_eq_div]
    have hvbp : (C • vb - x • vc : V3) ≠ 0 := by
      intro hzero
      apply n3'
      refine (collinear3_iff_smul (v := (0:V3)) (w := vc) (w1 := vb) hu0).mpr ⟨x / C, ?_⟩
      have h1 : C • vb = x • vc := sub_eq_zero.mp hzero
      simp only [sub_zero]
      rw [← inv_smul_smul₀ (a := C) hCpos.ne' vb, h1, smul_smul, inv_mul_eq_div]
    have hk := keyd vc va vb
    rw [h, ← hCdef, ← hydef, ← hxdef] at hk
    have hq := qbnd (C • va - y • vc) (C • vb - x • vc) hvap hvbp
    have h1 := Real.cos_arccos hq.1 hq.2
    rw [← hk, Real.cos_pi_div_two] at h1
    -- h1 : 0 = quotient
    have hdd : dist (C • va - y • vc) 0 * dist (C • vb - x • vc) 0 ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact dist_ne_zero.mpr hvap
      · exact dist_ne_zero.mpr hvbp
    have h2 : ((C • va - y • vc : V3) ⬝ᵥ (C • vb - x • vc : V3)) = 0 := by
      have h2' := (div_eq_iff hdd).mp h1.symm
      simpa using h2'
    have h3 : ((C • va - y • vc : V3) ⬝ᵥ (C • vb - x • vc : V3))
        = C ^ 2 * z - C * x * y := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul]
      rw [dlinP, dotV_comm vc vb, ← hxdef, ← hydef, ← hzdef, ← hCdef]
      ring
    rw [h3] at h2
    simp only [pow_two] at h2
    have h5 : C * (C * z - x * y) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]
      exact h2
    rcases mul_eq_zero.mp h5 with h0 | h0
    · exact absurd h0 hCpos.ne'
    · linarith
  -- ## derived positivity
  have hz' : z = x * y / C := (eq_div_iff hCpos.ne').mpr (by rw [mul_comm]; exact hR)
  have hP0 : 0 < A * C - y ^ 2 := by
    have h1 : ‖Y‖ ^ 2 = A * (A * C - y ^ 2) := by rw [eY2]; ring
    have h3 : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr hYne
    have h2 : 0 < ‖Y‖ ^ 2 := sq_pos_of_ne_zero h3
    rw [h1] at h2
    by_contra hcon
    push_neg at hcon
    have h8 : A * (A * C - y ^ 2) ≤ 0 :=
      calc A * (A * C - y ^ 2) ≤ A * 0 := mul_le_mul_of_nonneg_left hcon hApos.le
        _ = 0 := by ring
    linarith
  have hQ0 : 0 < B * C - x ^ 2 := by
    have h1 : ‖U‖ ^ 2 = B * (B * C - x ^ 2) := by rw [eU2]; ring
    have h3 : ‖U‖ ≠ 0 := norm_ne_zero_iff.mpr hUne
    have h2 : 0 < ‖U‖ ^ 2 := sq_pos_of_ne_zero h3
    rw [h1] at h2
    by_contra hcon
    push_neg at hcon
    have h8 : B * (B * C - x ^ 2) ≤ 0 :=
      calc B * (B * C - x ^ 2) ≤ B * 0 := mul_le_mul_of_nonneg_left hcon hBpos.le
        _ = 0 := by ring
    linarith
  have hD0 : 0 < A * B * C ^ 2 - x ^ 2 * y ^ 2 := by
    have h1 : ‖V‖ ^ 2 = B * (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C ^ 2 := by
      rw [eV2, hz', div_pow, mul_pow]
      field_simp
    have h3 : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hVne
    have h2 : 0 < ‖V‖ ^ 2 := sq_pos_of_ne_zero h3
    rw [h1] at h2
    have h4 : (0:ℝ) < C ^ 2 := by positivity
    have h5 : 0 < B * (A * B * C ^ 2 - x ^ 2 * y ^ 2) := by
      have h6 := mul_pos h2 h4
      rwa [div_mul_cancel₀ _ h4.ne'] at h6
    by_contra hcon
    push_neg at hcon
    have h7 : B * (A * B * C ^ 2 - x ^ 2 * y ^ 2) ≤ 0 :=
      calc B * (A * B * C ^ 2 - x ^ 2 * y ^ 2)
          ≤ B * 0 := mul_le_mul_of_nonneg_left hcon hBpos.le
        _ = 0 := by ring
    linarith
  -- ## endgame (explicit sqrt terms)
  have hsqP : (Real.sqrt (A * C - y ^ 2)) ^ 2 = A * C - y ^ 2 := Real.sq_sqrt hP0.le
  have hsqD : (Real.sqrt (A * B * C ^ 2 - x ^ 2 * y ^ 2)) ^ 2 =
      A * B * C ^ 2 - x ^ 2 * y ^ 2 := Real.sq_sqrt hD0.le
  have hsqQ : (Real.sqrt (B * C - x ^ 2)) ^ 2 = B * C - x ^ 2 := Real.sq_sqrt hQ0.le
  -- key values
  have k1 : X ⬝ᵥ Y = A * x * (A * C - y ^ 2) / C := by
    rw [eXY, hz']; field_simp
  have k2 : dist X 0 = Real.sqrt A * Real.sqrt (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C := by
    have hnn : 0 ≤ Real.sqrt A * Real.sqrt (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg A)
        (Real.sqrt_nonneg _)) hCpos.le
    apply sqeq _ _ hnn
    rw [sqdist X, ← norm_sq_eq_dot, eX2, hz']
    simp only [div_pow, mul_pow, Real.sq_sqrt hApos.le, hsqD]
    field_simp
  have k3 : dist Y 0 = Real.sqrt A * Real.sqrt (A * C - y ^ 2) := by
    have hnn : 0 ≤ Real.sqrt A * Real.sqrt (A * C - y ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg _)
    apply sqeq _ _ hnn
    rw [sqdist Y, ← norm_sq_eq_dot, eY2]
    simp only [mul_pow, Real.sq_sqrt hApos.le, hsqP]
    ring
  have k4 : U ⬝ᵥ V = B * y * (B * C - x ^ 2) / C := by
    rw [eUV, hz']; field_simp
  have k5 : dist U 0 = Real.sqrt B * Real.sqrt (B * C - x ^ 2) := by
    have hnn : 0 ≤ Real.sqrt B * Real.sqrt (B * C - x ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg _)
    apply sqeq _ _ hnn
    rw [sqdist U, ← norm_sq_eq_dot, eU2]
    simp only [mul_pow, Real.sq_sqrt hBpos.le, hsqQ]
    ring
  have k6 : dist V 0 = Real.sqrt B * Real.sqrt (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C := by
    have hnn : 0 ≤ Real.sqrt B * Real.sqrt (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg _)) hCpos.le
    apply sqeq _ _ hnn
    rw [sqdist V, ← norm_sq_eq_dot, eV2, hz']
    simp only [div_pow, mul_pow, Real.sq_sqrt hBpos.le, hsqD]
    field_simp
  have k7 : dist vb 0 = Real.sqrt B := by
    have hnn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
    apply sqeq _ _ hnn
    rw [sqdist vb, ← hBdef, Real.sq_sqrt hBpos.le]
  have k8 : dist vc 0 = Real.sqrt C := by
    have hnn : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    apply sqeq _ _ hnn
    rw [sqdist vc, ← hCdef, Real.sq_sqrt hCpos.le]
  -- the three angle values
  have hca : Real.cos (dihV 0 va vb vc) = (X ⬝ᵥ Y)/(dist X 0 * dist Y 0) := by
    rw [keyd va vb vc, ← hAdef, dotV_comm vb va, ← hzdef, dotV_comm vc va, ← hydef]
    exact Real.cos_arccos (qbnd X Y hXne hYne).1 (qbnd X Y hXne hYne).2
  have hcb : Real.sin (dihV 0 vb vc va) =
      Real.sqrt (1 - ((U ⬝ᵥ V)/(dist U 0 * dist V 0)) ^ 2) := by
    rw [keyd vb vc va, ← hBdef, dotV_comm vc vb, ← hxdef, ← hzdef]
    exact Real.sin_arccos _
  have hct : Real.cos (arcV 0 vb vc) = (vb ⬝ᵥ vc)/(dist vb 0 * dist vc 0) := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero]
    exact Real.cos_arccos (qbnd vb vc hw0 hu0).1 (qbnd vb vc hw0 hu0).2
  -- ## algebra: squared identity + sign
  have hDne : 0 < B * C ^ 2 * A - y ^ 2 * x ^ 2 := by nlinarith [hD0]
  have hDne' : (B * C ^ 2 * A - y ^ 2 * x ^ 2) ≠ 0 := hDne.ne'
  have hqbr : ((U ⬝ᵥ V)/(dist U 0 * dist V 0)) ^ 2
      = y ^ 2 * (B * C - x ^ 2) / (A * B * C ^ 2 - x ^ 2 * y ^ 2) := by
    rw [k4, k5, k6]
    have h2 : (Real.sqrt (A * B * C ^ 2 - x ^ 2 * y ^ 2)) ^ 2
        = A * B * C ^ 2 - x ^ 2 * y ^ 2 := hsqD
    have h3 : (Real.sqrt (B * C - x ^ 2)) ^ 2 = B * C - x ^ 2 := hsqQ
    have hB4 : (Real.sqrt B) ^ 4 = B ^ 2 := by
      rw [show (Real.sqrt B) ^ 4 = (Real.sqrt B) ^ (2 + 2) from by norm_num,
        pow_add, Real.sq_sqrt hBpos.le]
      ring
    simp only [div_pow, mul_pow, h2, h3]
    field_simp [hD0.ne']
    rw [hB4]
    ring
  have htv : Real.cos (arcV 0 vb vc) = x / (Real.sqrt B * Real.sqrt C) := by
    rw [hct, k7, k8, ← hxdef]
  have hX : dist X 0 ^ 2 = A * (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C ^ 2 := by
    rw [sqdist X, ← norm_sq_eq_dot, eX2, hz', div_pow, mul_pow]
    field_simp [hCpos.ne']
  have hY : dist Y 0 ^ 2 = A * (A * C - y ^ 2) := by
    rw [sqdist Y, ← norm_sq_eq_dot, eY2]
    ring
  have hdXY : (dist X 0 * dist Y 0) ^ 2
      = (A * (A * B * C ^ 2 - x ^ 2 * y ^ 2) / C ^ 2) * (A * (A * C - y ^ 2)) := by
    rw [mul_pow, hX, hY]
  have hsg : 0 ≤ Real.cos (dihV 0 va vb vc) * (x / (Real.sqrt B * Real.sqrt C)) := by
    have heq : Real.cos (dihV 0 va vb vc) * (x / (Real.sqrt B * Real.sqrt C))
        = x * x * (A * (A * C - y ^ 2))
          / (C * (dist X 0 * dist Y 0) * (Real.sqrt B * Real.sqrt C)) := by
      rw [hca, k1, k2, k3]
      field_simp [hsqD, hsqP]
    rw [heq]
    exact div_nonneg (mul_nonneg (mul_self_nonneg x)
      (mul_nonneg hApos.le hP0.le)) (by positivity)
  -- ## algebra: squared identity + sign (explicit division chains, no field_simp
  -- on the assembly goals)
  -- 1 − q_b² = B * C * (A * C − y²) / D
  have hqbr2 : 1 - ((U ⬝ᵥ V)/(dist U 0 * dist V 0)) ^ 2
      = B * C * (A * C - y ^ 2) / (A * B * C ^ 2 - x ^ 2 * y ^ 2) := by
    rw [hqbr, one_sub_div hD0.ne']
    ring
  have hnneg : 0 ≤ 1 - ((U ⬝ᵥ V)/(dist U 0 * dist V 0)) ^ 2 := by
    rw [hqbr2]
    exact div_nonneg (mul_nonneg (mul_nonneg hBpos.le hCpos.le) hP0.le) hD0.le
  have hsinSq : (Real.sin (dihV 0 vb vc va)) ^ 2
      = 1 - ((U ⬝ᵥ V)/(dist U 0 * dist V 0)) ^ 2 := by
    rw [hcb, Real.sq_sqrt hnneg]
  have ht2 : (x / (Real.sqrt B * Real.sqrt C)) ^ 2 = x ^ 2 / (B * C) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hBpos.le, Real.sq_sqrt hCpos.le]
  -- cross-multiplication for ℝ (the CommGroup `div_eq_div_iff_mul_eq_mul` does
  -- not unify with ℝ's DivisionRing `Div` instance)
  have divcross : ∀ {a b c d : ℝ}, b ≠ 0 → d ≠ 0 → a * d = c * b → a / b = c / d := by
    intro a b c d hb hd h
    refine mul_right_cancel₀ (mul_ne_zero hb hd) ?_
    rw [div_mul_eq_mul_div, mul_comm b d, ← mul_assoc, mul_div_cancel_right₀ _ hb,
      ← mul_assoc, div_mul_cancel₀ _ hd, h]
  have hR2 : (1 - ((U ⬝ᵥ V)/(dist U 0 * dist V 0)) ^ 2)
      * (x / (Real.sqrt B * Real.sqrt C)) ^ 2
      = x ^ 2 * (A * C - y ^ 2) / (A * B * C ^ 2 - x ^ 2 * y ^ 2) := by
    rw [hqbr2, ht2, div_mul_div_comm]
    exact divcross (by positivity) hD0.ne' (by ring)
  have hCcancel : ∀ w : ℝ, C ^ 2 * (w / C ^ 2) = w := by
    intro w
    rw [mul_comm]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hCpos.ne')
  have hcosval : (Real.cos (dihV 0 va vb vc)) ^ 2
      = x ^ 2 * (A * C - y ^ 2) / (A * B * C ^ 2 - x ^ 2 * y ^ 2) := by
    rw [hca, div_pow, k1, div_pow, hdXY, div_div, ← mul_assoc, hCcancel]
    exact divcross (by positivity) hD0.ne' (by ring)
  -- sign: sin ≥ 0, then squared equality + sign ⟹ equality
  have hsinpos : 0 ≤ Real.sin (dihV 0 vb vc va) := by
    rw [hcb]; exact Real.sqrt_nonneg _
  have eqOfSq : ∀ a b : ℝ, 0 ≤ a * b → a ^ 2 = b ^ 2 → a = b := by
    intro a b hprod hs
    have h1 : (a - b) * (a + b) = 0 := by
      have h2 : a ^ 2 - b ^ 2 = 0 := by rw [hs, sub_self]
      nlinarith
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · have hab : a = -b := by linarith
      have hab2 : a * b = -(a * a) := by rw [hab]; ring
      have ha2 : 0 ≤ a * a := mul_self_nonneg a
      have haa : a * a = 0 := by linarith
      have ha0 : a = 0 := mul_self_eq_zero.mp haa
      linarith
  have hb : Real.sin (dihV 0 vb vc va) * Real.cos (arcV 0 vb vc)
      = Real.sin (dihV 0 vb vc va) * (x / (Real.sqrt B * Real.sqrt C)) := by
    rw [htv]
  have hprod : 0 ≤ Real.cos (dihV 0 va vb vc)
      * (Real.sin (dihV 0 vb vc va) * (x / (Real.sqrt B * Real.sqrt C))) := by
    rw [mul_comm (Real.sin (dihV 0 vb vc va)), ← mul_assoc]
    exact mul_nonneg hsg hsinpos
  have hprod2 : 0 ≤ Real.cos (dihV 0 va vb vc)
      * (Real.sin (dihV 0 vb vc va) * Real.cos (arcV 0 vb vc)) := by
    rw [hb]
    exact hprod
  refine eqOfSq (Real.cos (dihV 0 va vb vc))
    (Real.sin (dihV 0 vb vc va) * Real.cos (arcV 0 vb vc)) hprod2 ?_
  rw [mul_pow, htv, hsinSq, hR2]
  exact hcosval

/-- HOL `vol_solid_triangle_ortho` (counting_spheres.hl:1335). GIANT. -/
theorem vol_solid_triangle_ortho (u v w : V3)
    (hcp : ¬ Coplanar ({0, u, v, w} : Set V3))
    (h1 : (w - u) ⬝ᵥ v = 0) (h2 : (w - u) ⬝ᵥ u = 0) :
    let bet := dihV 0 v u w
    let t := Real.cos (arcV 0 v u)
    3 * volSolidTriangleP22 0 u v w 1 = bet - asn (Real.sin bet * t) := by
  sorry

/-- HOL `INJ_IMAGE` (counting_spheres.hl:1386). -/
theorem INJ_IMAGE {α β : Type*} {f : α → β} {a : Set α} {b : Set β}
    (h : Set.InjOn f a ∧ f '' a ⊆ b) : f '' a ⊆ b := h.2

/-- HOL `INJ_CARD` (counting_spheres.hl:1395). -/
theorem INJ_CARD {α β : Type*} [DecidableEq α] [DecidableEq β] {a : Set α}
    {b : Set β} {f : α → β} (hb : b.Finite)
    (h : Set.InjOn f a ∧ f '' a ⊆ b) : a.Finite ∧ a.ncard ≤ b.ncard := by
  have him : (f '' a).Finite := hb.subset h.2
  have hfa : a.Finite := (Set.finite_image_iff h.1).mp him
  exact ⟨hfa, by
    rw [← Set.InjOn.ncard_image h.1]
    exact Set.ncard_le_ncard h.2 hb⟩

/-- HOL `card_packing_ball` (counting_spheres.hl:1418). Filled: take
`n := Nat.ceil ((r + 1) ^ 3)`; finiteness is `Packing.finite_inter_ball` and
the bound volume-counts the unit balls `Metric.ball v 1` over a finset `T`
with `↑T = S` (`Set.Finite.exists_finset_coe`): they are pairwise disjoint
(`Packing.dist_ge_two` + triangle inequality) and all inside
`Metric.ball 0 (r + 1)`, so `MeasureTheory.measure_biUnion_finset` +
`EuclideanSpace.volume_ball_fin_three` give `T.card * (4π/3) ≤ (r+1)³ * (4π/3)`,
and `S.ncard = T.card` (`Set.ncard_coe_finset`). -/
theorem card_packing_ball (r : ℝ) (hr : 0 ≤ r) :
    ∃ n : ℕ, ∀ S : Set V3, Packing S → S ⊆ Metric.ball 0 r →
      S.Finite ∧ S.ncard ≤ n := by
  refine ⟨Nat.ceil ((r + 1) ^ 3), fun S hP hsub => ?_⟩
  have hfin : S.Finite := (hP.finite_inter_ball r).subset (fun v hv => ⟨hv, hsub hv⟩)
  refine ⟨hfin, ?_⟩
  obtain ⟨T, hT⟩ := hfin.exists_finset_coe
  have hmem : ∀ v ∈ T, dist v 0 < r := by
    intro v hv
    have hvS : v ∈ S := by rw [← hT]; exact hv
    exact Metric.mem_ball.mp (hsub hvS)
  have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    have hdist := hP.dist_ge_two (by rw [← hT]; exact hu) (by rw [← hT]; exact hv) hne
    simp only [Function.onFun]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    have : dist u v ≤ dist u w + dist w v := dist_triangle u w v
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_comm u w ▸ hwu]
  have hsub : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball 0 (r + 1) := by
    intro w hw
    simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨v, hvT, hwv⟩ := hw
    have hvr := hmem v hvT
    rw [Metric.mem_ball] at hwv ⊢
    calc dist w 0 ≤ dist w v + dist v 0 := dist_triangle w v 0
      _ < 1 + r := by linarith
      _ = r + 1 := by ring
  have hmeas : ∀ v ∈ T, MeasurableSet (Metric.ball v 1) :=
    fun v _ => measurableSet_ball
  have hsum := MeasureTheory.measure_biUnion_finset hdisj hmeas (μ := MeasureTheory.volume)
  have hle := MeasureTheory.measure_mono hsub (μ := MeasureTheory.volume)
  rw [hsum] at hle
  simp only [EuclideanSpace.volume_ball_fin_three] at hle
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at hle
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
  rw [← ENNReal.ofReal_pow hr1, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hcard : (T.card : ℝ) ≤ (r + 1) ^ 3 := by nlinarith [Real.pi_pos]
  have hncard : S.ncard = T.card := by
    rw [← hT]
    exact Set.ncard_coe_finset T
  rw [hncard]
  have h2 : (T.card : ℝ) ≤ (Nat.ceil ((r + 1) ^ 3) : ℝ) := le_trans hcard (Nat.le_ceil _)
  exact_mod_cast h2

/-- HOL `card_packing_annulus` (counting_spheres.hl:1454). Filled: immediate
corollary of `card_packing_ball` at radius `2*h0 + 1`
(`ballAnnulus = closedBall 0 (2*h0) \ ball 0 2 ⊆ Metric.ball 0 (2*h0+1)`,
`h0 = 1.26`). -/
theorem card_packing_annulus :
    ∃ n : ℕ, ∀ S : Set V3, Packing S → S ⊆ ballAnnulus →
      S.Finite ∧ S.ncard ≤ n := by
  obtain ⟨n, hn⟩ := card_packing_ball (2 * h0 + 1) (by norm_num [h0])
  refine ⟨n, fun S hP hsub => hn S hP ?_⟩
  intro v hv
  exact Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hsub hv).1)

/-- HOL `FINITE_MAX_EXISTS` (counting_spheres.hl:1479). -/
theorem FINITE_MAX_EXISTS (s : Set ℕ) (hne : s ≠ ∅) (hf : s.Finite) :
    ∃ a : ℕ, a ∈ s ∧ ∀ b : ℕ, b ∈ s → b ≤ a := by
  exact Set.exists_max_image s (fun b => b) hf (Set.nonempty_iff_ne_empty.mpr hne)

/-- HOL `PACKING_INSERT` (counting_spheres.hl:1518). -/
theorem PACKING_INSERT (v : V3) (S : Set V3) (hP : Packing S) (hv : v ∉ S)
    (hd : ∀ w ∈ S, 2 ≤ dist v w) : Packing (insert v S) := by
  intro u hu w hw hdist
  simp only [Set.mem_insert_iff] at hu hw
  rcases hu with hueq | huS
  · rw [hueq] at hdist ⊢
    rcases hw with hweq | hwS
    · rw [hweq] at hdist ⊢
    · exact absurd hdist (not_lt.mpr (hd w hwS))
  · rcases hw with hweq | hwS
    · rw [hweq] at hdist ⊢
      rw [dist_comm u v] at hdist
      exact absurd hdist (not_lt.mpr (hd u huS))
    · exact hP u huS w hwS hdist

/-- HOL `weak_saturation` (counting_spheres.hl:1527). GIANT. -/
theorem weak_saturation (W S : Set V3) (r : ℝ) (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (hSW : S ⊆ W) (hP : Packing W) (hW : W ⊆ ballAnnulus)
    (hsep : ∀ v w : V3, S v → W w → dist v w < r → v = w) :
    ∃ V : Set V3, V ⊆ ballAnnulus ∧ Packing V ∧ weaklySaturatedP22 V r (2 * h0) ∧
      V.Finite ∧ W ⊆ V ∧
      (∀ v w : V3, S v → V w → dist v w < r → v = w) := by
  classical
  -- cardinal maximality (HOL counting_spheres.hl:1527-1663): every admissible
  -- `V` is finite with `ncard ≤ n`; take one of maximal cardinality `a`.
  obtain ⟨n, hn⟩ := card_packing_annulus
  set WW : Set (Set V3) :=
    {V | W ⊆ V ∧ Packing V ∧ V ⊆ ballAnnulus ∧
      (∀ v w : V3, S v → V w → dist v w < r → v = w)} with hWW
  have hWmem : W ∈ WW := by
    simp only [hWW, Set.mem_setOf_eq]
    exact ⟨fun w hw => hw, hP, hW, hsep⟩
  have hbound : ∀ V ∈ WW, V.Finite ∧ V.ncard ≤ n := by
    intro V hV
    simp only [hWW, Set.mem_setOf_eq] at hV
    exact hn V hV.2.1 hV.2.2.1
  have hImgFin : (Set.ncard '' WW).Finite := by
    refine Set.Finite.subset (Set.finite_Iic n) ?_
    rintro k ⟨V, hV, rfl⟩
    exact (hbound V hV).2
  have hImgNe : (Set.ncard '' WW) ≠ ∅ := by
    intro h
    have hmem : W.ncard ∈ (Set.ncard '' WW) := ⟨W, hWmem, rfl⟩
    rw [h] at hmem
    simp at hmem
  obtain ⟨a, ha, hamax⟩ := FINITE_MAX_EXISTS (Set.ncard '' WW) hImgNe hImgFin
  obtain ⟨x, hxWW, hxa⟩ := ha
  obtain ⟨hWx, hxP, hxann, hxsep⟩ :
      W ⊆ x ∧ Packing x ∧ x ⊆ ballAnnulus ∧
        (∀ v w : V3, S v → x w → dist v w < r → v = w) := by
    simpa only [hWW, Set.mem_setOf_eq] using hxWW
  have hxfin : x.Finite := (hbound x hxWW).1
  refine ⟨x, hxann, hxP, ?_, hxfin, hWx, hxsep⟩
  -- weak saturation of `x`: any annulus point `v` is covered
  intro v hv2 hvc
  by_contra hcon
  have hxne0 : ∀ u ∈ x, u ≠ 0 := fun u hu =>
    ((ckq_in_ball_annulus u).mp (hxann hu)).2.2
  -- `v` itself is not in `x` (otherwise it is its own witness)
  have hvx : v ∉ x := by
    intro hv
    exact hcon ⟨v, hv, by intro h; rw [h] at hv2; norm_num at hv2, by
      rw [dist_self]; linarith [hr.1]⟩
  -- nothing in `x` is closer than `r` to `v`
  have hno : ∀ u ∈ x, ¬ dist u v < r := fun u hu hlt =>
    hcon ⟨u, hu, hxne0 u hu, hlt⟩
  have hge : ∀ u ∈ x, 2 ≤ dist v u := by
    intro u hu
    rw [dist_comm]
    linarith [le_of_not_gt (hno u hu), hr.1]
  -- `v` lies in the annulus
  have hvann : v ∈ ballAnnulus := by
    rw [ckq_in_ball_annulus]
    exact ⟨by simpa only [dist_zero_left] using hv2,
      by simpa only [dist_zero_left] using hvc,
      by intro h; rw [h] at hv2; norm_num at hv2⟩
  -- `insert v x` is admissible ...
  have hyW : W ⊆ insert v x := Subset.trans hWx (Set.subset_insert v x)
  have hyP : Packing (insert v x) := PACKING_INSERT v x hxP hvx hge
  have hyann : insert v x ⊆ ballAnnulus := by
    intro u hu
    rcases hu with rfl | hu
    · exact hvann
    · exact hxann hu
  have hysep : ∀ p q : V3, S p → (insert v x) q → dist p q < r → p = q := by
    intro p q hp hq hd
    rcases hq with rfl | hqx
    · exact absurd hd (hno p (hWx (hSW hp)))
    · exact hxsep p q hp hqx hd
  have hyWW : insert v x ∈ WW := by
    simp only [hWW, Set.mem_setOf_eq]
    exact ⟨hyW, hyP, hyann, hysep⟩
  -- ... and one point bigger, contradicting maximality
  have hcard : (insert v x).ncard ≤ a :=
    hamax _ ⟨insert v x, hyWW, rfl⟩
  rw [Set.ncard_insert_of_notMem hvx hxfin, hxa] at hcard
  omega

/-- HOL `dropout_pad2d3d` (counting_spheres.hl:1664). -/
theorem dropout_pad2d3d (x : ℂ) : dropout3P22 (pad2d3dP22 x) = x := by
  unfold dropout3P22 pad2d3dP22
  rw [coe_toLp]

/-- HOL `pad2d3d_dropout` (counting_spheres.hl:1680). -/
theorem pad2d3d_dropout (v : V3) (h : (v : Fin 3 → ℝ) 2 = 0) :
    pad2d3dP22 (dropout3P22 v) = v := by
  have hcoe : ∀ w : V3, WithLp.toLp 2 w.ofLp = w := fun w => WithLp.toLp_ofLp 2 w
  refine (hcoe (pad2d3dP22 (dropout3P22 v))).symm.trans ?_
  have hcoe2 : (pad2d3dP22 (dropout3P22 v)).ofLp = v.ofLp := by
    funext i
    fin_cases i <;>
      simp [pad2d3dP22, dropout3P22, WithLp.ofLp_toLp, h]
  rw [hcoe2]

/-- HOL `pad2d3d_dropout_lemma` (counting_spheres.hl:1710). -/
theorem pad2d3d_dropout_lemma {α : Type*} (A : Set α) (P : α → Prop) (h : α → α)
    (h1 : ∀ x ∈ A, P x) (h2 : ∀ x : α, P x → h x = x) : h '' A = A := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [h2 x (h1 x hx)]
  · intro hy
    exact ⟨y, hy, h2 y (h1 y hy)⟩

/-- HOL `pad2d3d_dot_v` (counting_spheres.hl:1719). -/
theorem pad2d3d_dot_v (x y : ℂ) :
    (pad2d3dP22 x) ⬝ᵥ (pad2d3dP22 y) = dot2 x y := by
  rw [← inner_eq_dot, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, dot2, Complex.mul_re, Fin.sum_univ_three, WithLp.ofLp_toLp, pad2d3dP22]
  ring_nf

/-- HOL `pad_in` (counting_spheres.hl:1727). -/
theorem pad_in (x : ℂ) (A : Set V3) (hA : ∀ u ∈ A, (u : Fin 3 → ℝ) 2 = 0) :
    pad2d3dP22 x ∈ A ↔ x ∈ dropout3P22 '' A := by
  constructor
  · intro hx
    exact ⟨pad2d3dP22 x, hx, (dropout_pad2d3d x).symm⟩
  · rintro ⟨u, hu, hxu⟩
    rw [← hxu]
    rwa [pad2d3d_dropout u (hA u hu)]

/-! ## `pad2d3d_facet` support kit: the linear-image facet transfer
(V3-side mirror + `FACET_OF_LINEAR_IMAGE` ℂ-versions).  The plane `z = 0` is
linearly isomorphic to `ℂ` via `pad2d3dP22`/`dropout3P22`; faces, facet
dimensions and facet counts transport along it.  All items private, consumed
by `pad2d3d_facet`. -/

/-- Equality of `V3` points reduces to component equality. -/
private theorem p22_v3_eq {a b : V3} (h : (a : Fin 3 → ℝ) = (b : Fin 3 → ℝ)) : a = b := by
  rw [← WithLp.toLp_ofLp 2 a, ← WithLp.toLp_ofLp 2 b, h]

/-- `pad2d3dP22` as a linear map `ℂ →ₗ[ℝ] V3`. -/
private def padLin : ℂ →ₗ[ℝ] V3 where
  toFun := pad2d3dP22
  map_add' := by
    intro z w
    refine p22_v3_eq ?_
    funext i
    fin_cases i <;> simp [pad2d3dP22]
  map_smul' := by
    intro t z
    refine p22_v3_eq ?_
    funext i
    fin_cases i <;> simp [pad2d3dP22, Complex.real_smul, Complex.mul_re]

/-- `dropout3P22` as a linear map `V3 →ₗ[ℝ] ℂ`. -/
private def dropLin : V3 →ₗ[ℝ] ℂ where
  toFun := dropout3P22
  map_add' := by
    intro u v
    refine Complex.ext ?_ ?_ <;> simp [dropout3P22]
  map_smul' := by
    intro t u
    refine Complex.ext ?_ ?_ <;> simp [dropout3P22, Complex.real_smul, Complex.mul_re]

private theorem padLin_apply (z : ℂ) : padLin z = pad2d3dP22 z := rfl

private theorem dropLin_apply (v : V3) : dropLin v = dropout3P22 v := rfl

/-- `pad2d3dP22` is injective (left inverse `dropout3P22`). -/
private theorem padLin_inj : Function.Injective padLin := by
  intro u v h
  have h2 : dropout3P22 (padLin u) = dropout3P22 (padLin v) := congrArg dropout3P22 h
  rw [padLin_apply, padLin_apply, dropout_pad2d3d, dropout_pad2d3d] at h2
  exact h2

/-- The `z = 0` plane as a submodule of `V3`. -/
private def planeP22 : Submodule ℝ V3 where
  carrier := {v : V3 | (v : Fin 3 → ℝ) 2 = 0}
  add_mem' := by
    intro u v hu hv
    have h2 : ((u + v : V3) : Fin 3 → ℝ) 2 = (u : Fin 3 → ℝ) 2 + (v : Fin 3 → ℝ) 2 := rfl
    show ((u + v : V3) : Fin 3 → ℝ) 2 = 0
    rw [h2, Set.mem_setOf_eq.mp hu, Set.mem_setOf_eq.mp hv]
    ring
  zero_mem' := rfl
  smul_mem' := by
    intro t v hv
    have h2 : ((t • v : V3) : Fin 3 → ℝ) 2 = t * ((v : Fin 3 → ℝ) 2) := rfl
    show ((t • v : V3) : Fin 3 → ℝ) 2 = 0
    rw [h2, Set.mem_setOf_eq.mp hv]
    ring

private theorem mem_planeP22 {v : V3} : v ∈ planeP22 ↔ (v : Fin 3 → ℝ) 2 = 0 := Iff.rfl

private theorem planeP22_convex : Convex ℝ (planeP22 : Set V3) := Submodule.convex _

/-- `dropout3P22` is injective on the `z = 0` plane. -/
private theorem dropLin_injOn_plane :
    ∀ u ∈ planeP22, ∀ v ∈ planeP22, dropLin u = dropLin v → u = v := by
  intro u hu v hv h
  have h1 : pad2d3dP22 (dropLin u) = pad2d3dP22 (dropLin v) := congrArg _ h
  rw [dropLin_apply, dropLin_apply,
    pad2d3d_dropout u (mem_planeP22.1 hu), pad2d3d_dropout v (mem_planeP22.1 hv)] at h1
  exact h1

/-- Segment images under a linear map. -/
private theorem p22_image_openSegment {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (g : E →ₗ[ℝ] F) (a b : E) :
    g '' openSegment ℝ a b = openSegment ℝ (g a) (g b) := by
  ext x
  simp only [Set.mem_image, openSegment, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨c, d, hc, hd, hcd, rfl⟩, rfl⟩
    exact ⟨c, d, hc, hd, hcd, by rw [map_add, map_smul, map_smul]⟩
  · rintro ⟨c, d, hc, hd, hcd, rfl⟩
    exact ⟨c • a + d • b, ⟨c, d, hc, hd, hcd, rfl⟩, by rw [map_add, map_smul, map_smul]⟩

/-- Face-of bodies transport along a linear map injective on a convex superset. -/
private theorem p22_faceBody_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (g : E →ₗ[ℝ] F) (p : Submodule ℝ E) {s t : Set E}
    (hsub : t ⊆ s) (hs : s ⊆ ↑p) (hinj : ∀ u ∈ p, ∀ v ∈ p, g u = g v → u = v)
    (hconv : Convex ℝ t)
    (hseg : ∀ a b x : E, a ∈ s → b ∈ s → x ∈ t → x ∈ openSegment ℝ a b → a ∈ t ∧ b ∈ t) :
    g '' t ⊆ g '' s ∧ Convex ℝ (g '' t) ∧
      ∀ a b x : F, a ∈ g '' s → b ∈ g '' s → x ∈ g '' t →
        x ∈ openSegment ℝ a b → a ∈ g '' t ∧ b ∈ g '' t := by
  have hinjp : Function.Injective (LinearMap.comp g p.subtype) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact Subtype.ext (hinj u hu v hv huv)
  refine ⟨Set.image_mono hsub, ?_, ?_⟩
  · -- convexity of the image
    rw [convex_iff_segment_subset] at hconv ⊢
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    intro x hx
    obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hx
    exact ⟨c • a' + d • b',
      hconv ha' hb' ⟨c, d, hc, hd, hcd, rfl⟩,
      by rw [map_add, map_smul, map_smul]⟩
  · -- the segment condition
    intro a b x ha hb hx hopen
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨x', hx', rfl⟩ := hx
    rw [← p22_image_openSegment] at hopen
    obtain ⟨x'', hx''seg, hx''eq⟩ := hopen
    -- place `x''` in `p` via convexity
    have hx''p : (x'' : E) ∈ p := by
      have h3 : (x'' : E) ∈ segment ℝ (a' : E) (b' : E) :=
        (openSegment_subset_segment (𝕜 := ℝ) a' b') hx''seg
      exact convex_iff_segment_subset.mp (Submodule.convex p) (hs ha') (hs hb') h3
    have hx'p : (x' : E) ∈ p := hs (hsub hx')
    have hxeq : x' = x'' := hinj x' hx'p x'' hx''p hx''eq.symm
    obtain ⟨ha't, hb't⟩ :=
      hseg a' b' x' ha' hb' hx' (by rw [hxeq]; exact hx''seg)
    exact ⟨⟨a', ha't, rfl⟩, ⟨b', hb't, rfl⟩⟩

/-- finrank of the vector span is preserved by a linear map injective on a
superset submodule. -/
private theorem p22_finrank_vectorSpan_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (g : E →ₗ[ℝ] F) (p : Submodule ℝ E)
    (hinj : ∀ u ∈ p, ∀ v ∈ p, g u = g v → u = v) {s : Set E} (hs : s ⊆ ↑p) :
    Module.finrank ℝ (vectorSpan ℝ (g '' s)) = Module.finrank ℝ (vectorSpan ℝ s) := by
  have hvseq : vectorSpan ℝ (g '' s) = Submodule.map g (vectorSpan ℝ s) := by
    have h := AffineMap.map_vectorSpan (f := g.toAffineMap) (s := s)
    simp only [LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear] at h
    exact h.symm
  have hvp : vectorSpan ℝ (p : Set E) ≤ p := by
    rw [vectorSpan_def, Submodule.span_le]
    intro d hd
    obtain ⟨x, hx, y, hy, rfl⟩ := hd
    exact p.sub_mem hx hy
  have hqle : (vectorSpan ℝ s : Submodule ℝ E) ≤ p := (vectorSpan_mono ℝ hs).trans hvp
  have hinjq : Function.Injective (LinearMap.comp g (vectorSpan ℝ s).subtype) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact Subtype.ext (hinj u (hqle hu) v (hqle hv) huv)
  have hrange : Submodule.map g (vectorSpan ℝ s)
      = LinearMap.range (LinearMap.comp g (vectorSpan ℝ s).subtype) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.coe_comp,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨y, hy⟩; exact ⟨y, y.2, hy⟩
  rw [hvseq, hrange, LinearMap.finrank_range_of_inj hinjq]

/-- `affDim` is preserved by `pad2d3dP22`. -/
private theorem p22_affDim_image_pad (s : Set ℂ) :
    affDim (pad2d3dP22 '' s) = affDimC s := by
  simp only [affDim, affDimC]
  by_cases hse : s = ∅
  · subst hse
    simp
  · have hne : pad2d3dP22 '' s ≠ ∅ := fun hc => hse (Set.image_eq_empty.mp hc)
    simp only [if_neg hne, if_neg hse]
    exact congrArg ((↑) : ℕ → ℤ) (p22_finrank_vectorSpan_image padLin ⊤
      (fun u _hu v _hv h => padLin_inj h) (fun _u _ => Submodule.mem_top))

/-- `affDimC` is preserved by `dropout3P22` on the plane. -/
private theorem p22_affDim_image_drop {s : Set V3} (hs : ∀ u ∈ s, (u : Fin 3 → ℝ) 2 = 0) :
    affDimC (dropout3P22 '' s) = affDim s := by
  simp only [affDim, affDimC]
  by_cases hse : s = ∅
  · subst hse
    simp
  · have hne : dropout3P22 '' s ≠ ∅ := fun hc => hse (Set.image_eq_empty.mp hc)
    simp only [if_neg hne, if_neg hse]
    exact congrArg ((↑) : ℕ → ℤ) (p22_finrank_vectorSpan_image dropLin planeP22
      dropLin_injOn_plane (fun u hu => mem_planeP22.2 (hs u hu)))

/-- `pad2d3dP22 (dropout3P22 '' t) = t` for plane subsets. -/
private theorem p22_pad_drop_image {t : Set V3} (ht : ∀ u ∈ t, (u : Fin 3 → ℝ) 2 = 0) :
    pad2d3dP22 '' (dropout3P22 '' t) = t := by
  ext u
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, ⟨u', hu', rfl⟩, rfl⟩
    rwa [pad2d3d_dropout u' (ht u' hu')]
  · intro hu
    exact ⟨dropout3P22 u, ⟨u, hu, rfl⟩, pad2d3d_dropout u (ht u hu)⟩

/-- Forward transfer: a `V3` facet of `P` maps to a `ℂ` facet of the dropout
image (`FACET_OF_LINEAR_IMAGE`, V3 → ℂ direction). -/
private theorem p22_facetOfC_of_FacetOf {P c : Set V3}
    (hz : ∀ u ∈ P, (u : Fin 3 → ℝ) 2 = 0) (hfc : FacetOf c P) :
    facetOfC (dropout3P22 '' c) (dropout3P22 '' P) := by
  have hcsub : c ⊆ P := hfc.1.1
  obtain ⟨bsub, bconv, bseg⟩ :=
    p22_faceBody_image dropLin planeP22 hcsub
      (fun u hu => mem_planeP22.2 (hz u hu)) dropLin_injOn_plane hfc.1.2.1 hfc.1.2.2
  refine ⟨⟨bsub, bconv, bseg⟩, ?_, ?_⟩
  · intro hc0
    exact hfc.2.1 (Set.image_eq_empty.mp hc0)
  · rw [p22_affDim_image_drop (fun u hu => hz u (hcsub hu)), p22_affDim_image_drop hz]
    exact hfc.2.2

/-- Backward transfer: a `ℂ` facet of the dropout image lifts to a `V3` facet
of `P` (`FACET_OF_LINEAR_IMAGE`, ℂ → V3 direction). -/
private theorem p22_FacetOf_of_facetOfC {P : Set V3} (hz : ∀ u ∈ P, (u : Fin 3 → ℝ) 2 = 0)
    {d : Set ℂ} (hdf : facetOfC d (dropout3P22 '' P)) :
    FacetOf (pad2d3dP22 '' d) P := by
  have hQpad : pad2d3dP22 '' (dropout3P22 '' P) = P := p22_pad_drop_image hz
  have hdsub : d ⊆ dropout3P22 '' P := hdf.1.1
  obtain ⟨bsub, bconv, bseg⟩ :=
    p22_faceBody_image padLin ⊤ hdsub (fun _ _ => Submodule.mem_top)
      (fun u _hu v _hv h => padLin_inj h) hdf.1.2.1 hdf.1.2.2
  have hpad : (padLin : ℂ → V3) = pad2d3dP22 := rfl
  rw [hpad] at bsub bseg
  rw [hQpad] at bsub bseg
  refine ⟨⟨bsub, bconv, bseg⟩, ?_, ?_⟩
  · have h1 : d.Nonempty := Set.nonempty_iff_ne_empty.mpr hdf.2.1
    have h2 : (pad2d3dP22 '' d).Nonempty := Set.image_nonempty.mpr h1
    exact Set.nonempty_iff_ne_empty.mp h2
  · rw [p22_affDim_image_pad, ← hQpad, p22_affDim_image_pad]
    exact hdf.2.2

/-- HOL `pad2d3d_facet` (counting_spheres.hl:1737). GIANT. -/
theorem pad2d3d_facet (P : Set V3) (n : ℕ) (hP : polyhedron P)
    (hz : ∀ u ∈ P, (u : Fin 3 → ℝ) 2 = 0)
    (hn : ({c : Set V3 | FacetOf c P}).Finite ∧ ({c : Set V3 | FacetOf c P}).ncard = n) :
    ({d : Set ℂ | facetOfC d (dropout3P22 '' P)}).Finite ∧
      ({d : Set ℂ | facetOfC d (dropout3P22 '' P)}).ncard = n := by
  -- The facet family transports along the linear plane-isomorphism
  -- `pad2d3dP22 : ℂ ≃ (z = 0)` / `dropout3P22` (dropout_pad2d3d /
  -- pad2d3d_dropout): the FACET_OF_LINEAR_IMAGE ℂ-versions
  -- `p22_facetOfC_of_FacetOf` / `p22_FacetOf_of_facetOfC` above transfer facets
  -- both ways, so `{d | facetOfC d (dropout3P22 '' P)}` is exactly the image of
  -- the V3 facet family under `c ↦ dropout3P22 '' c` (`BIJECTIONS_HAS_SIZE`
  -- route); injectivity of that map on the plane gives the ncard transport.
  have hseteq : {d : Set ℂ | facetOfC d (dropout3P22 '' P)}
      = (fun c => dropout3P22 '' c) '' {c : Set V3 | FacetOf c P} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hd
      refine ⟨pad2d3dP22 '' d, p22_FacetOf_of_facetOfC hz hd, ?_⟩
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨w, ⟨w₀, hw₀, rfl⟩, rfl⟩
        rw [dropout_pad2d3d]
        exact hw₀
      · intro hz'
        exact ⟨pad2d3dP22 z, ⟨z, hz', rfl⟩, dropout_pad2d3d z⟩
    · rintro ⟨c, hc, rfl⟩
      exact p22_facetOfC_of_FacetOf hz hc
  refine ⟨?_, ?_⟩
  · rw [hseteq]
    exact hn.1.image (fun c => dropout3P22 '' c)
  · rw [hseteq]
    refine (Set.InjOn.ncard_image ?_).trans hn.2
    intro c1 hc1 c2 hc2 heq
    have h1 : pad2d3dP22 '' (dropout3P22 '' c1) = c1 :=
      p22_pad_drop_image (fun u hu => hz u (hc1.1.1 hu))
    have h2 : pad2d3dP22 '' (dropout3P22 '' c2) = c2 :=
      p22_pad_drop_image (fun u hu => hz u (hc2.1.1 hu))
    calc c1 = pad2d3dP22 '' (dropout3P22 '' c1) := h1.symm
      _ = pad2d3dP22 '' (dropout3P22 '' c2) := congrArg (fun S => pad2d3dP22 '' S) heq
      _ = c2 := h2

/-- HOL `complex_frac_cancel` (counting_spheres.hl:1767). -/
theorem complex_frac_cancel (a b c : ℂ) (hb : b ≠ 0) :
    (a / b) / (c / b) = a / c := by
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

/-- HOL `REAL_CX0` (counting_spheres.hl:1781). HOL `real z` ↔ `Complex.im z = 0`. -/
theorem REAL_CX0 (z : ℂ) (h1 : Complex.im z = 0) (h2 : Complex.re z = 0) :
    z = 0 := by
  exact Complex.ext (by simpa using h2) (by simpa using h1)

/-- HOL `ARG_INV_ALT` (counting_spheres.hl:1791), restated over `holArg`
(the faithful HOL `Arg`): for nonzero `u x y` with distinct `holArg (x/u)`,
`holArg (y/u)`, the angle from `y` to `x` complements the angle from `x` to
`y` to `2π`. -/
theorem ARG_INV_ALT (u x y : ℂ) (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : holArg (x / u) ≠ holArg (y / u)) :
    holArg (x / y) = 2 * Real.pi - holArg (y / x) := by
  have hlu : ∀ z : ℂ, holArg z =
      if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi :=
    fun z => rfl
  have hxy : x / y = (y / x)⁻¹ := by field_simp
  -- the hypothesis forces `arg (y/x) ≠ 0`
  have hargne : Complex.arg (y / x) ≠ 0 := by
    intro h0
    have hzx : 0 ≤ (y / x).re ∧ (y / x).im = 0 := Complex.arg_eq_zero_iff.mp h0
    have hre : 0 < (y / x).re := by
      have hzne : (y / x).re ≠ 0 := by
        intro he
        have hzero : y / x = 0 := Complex.ext (by simpa using he) (by simpa using hzx.2)
        exact div_ne_zero hy hx hzero
      exact lt_of_le_of_ne hzx.1 (Ne.symm hzne)
    have hzre : y / x = ((y / x).re : ℂ) := Complex.ext rfl (by simpa using hzx.2)
    have h1 : x / u = (y / x)⁻¹ * (y / u) := by field_simp
    have h2 : (y / x)⁻¹ = (↑(((y / x).re)⁻¹) : ℂ) := by
      rw [congrArg Inv.inv hzre, ← Complex.ofReal_inv]
    have harg2 : Complex.arg (x / u) = Complex.arg (y / u) := by
      rw [h1, h2, Complex.arg_real_mul (y / u) (inv_pos.mpr hre)]
    exfalso
    have hne : holArg (x / u) = holArg (y / u) := by simp only [hlu, harg2]
    exact h hne
  rcases eq_or_lt_of_le (Complex.arg_le_pi (y / x)) with hπ | hlt
  · -- `arg (y/x) = π`: both sides equal `π`
    have hxarg : Complex.arg (x / y) = Real.pi := by
      rw [hxy, Complex.arg_inv, if_pos hπ]
    have hp : (0:ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
    rw [hlu, hlu, hπ, hxarg, if_pos hp]
    ring
  · rw [hlu, hlu, hxy, Complex.arg_inv, if_neg (ne_of_lt hlt)]
    by_cases hge : 0 ≤ Complex.arg (y / x)
    · have hpos : 0 < Complex.arg (y / x) := lt_of_le_of_ne hge (Ne.symm hargne)
      rw [if_pos hge, if_neg (by linarith : ¬ (0:ℝ) ≤ -Complex.arg (y / x))]
      ring
    · have hneg : Complex.arg (y / x) < 0 := not_le.mp hge
      rw [if_pos (by linarith : (0:ℝ) ≤ -Complex.arg (y / x)), if_neg hge]
      ring

private theorem p22w2_cosI_norm (a : ℝ) : ‖Real.cos a + Complex.I * Real.sin a‖ = 1 := by
  have h := Complex.norm_cos_add_sin_mul_I a
  simpa [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm] using h

private theorem p22w2_cosI_ne (a : ℝ) : Real.cos a + Complex.I * Real.sin a ≠ 0 := by
  intro h0
  have hn := p22w2_cosI_norm a
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

private theorem p22w2_cosI_mul (a b : ℝ) :
    (Real.cos (b - a) + Complex.I * Real.sin (b - a)) *
      (Real.cos a + Complex.I * Real.sin a) = Real.cos b + Complex.I * Real.sin b := by
  have hc : Real.cos b = Real.cos (b - a) * Real.cos a - Real.sin (b - a) * Real.sin a := by
    have h := Real.cos_add (b - a) a
    rwa [show b - a + a = b from by ring] at h
  have hs : Real.sin b = Real.sin (b - a) * Real.cos a + Real.cos (b - a) * Real.sin a := by
    have h := Real.sin_add (b - a) a
    rwa [show b - a + a = b from by ring] at h
  refine Complex.ext ?_ ?_
  · rw [Complex.mul_re, p22_cosI_sin_re, p22_cosI_sin_im, p22_cosI_sin_re,
      p22_cosI_sin_im, p22_cosI_sin_re, hc]
  · rw [Complex.mul_im, p22_cosI_sin_re, p22_cosI_sin_im, p22_cosI_sin_re,
      p22_cosI_sin_im, p22_cosI_sin_im, hs]
    ring

private theorem p22w2_cosI_div (a b : ℝ) :
    (Real.cos b + Complex.I * Real.sin b) / (Real.cos a + Complex.I * Real.sin a) =
      Real.cos (b - a) + Complex.I * Real.sin (b - a) := by
  rw [div_eq_iff (p22w2_cosI_ne a)]
  exact (p22w2_cosI_mul a b).symm

private theorem p22w2_holArg_eq_of_repr {q : ℂ} (hq : q ≠ 0) {ψ : ℝ}
    (hψnn : 0 ≤ ψ) (hψlt : ψ < 2 * Real.pi)
    (hrepr : q = (‖q‖ : ℝ) • (Real.cos ψ + Complex.I * Real.sin ψ)) :
    holArg q = ψ := by
  have hrep := p22_holArg_cos_sin q hq
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have heq : Real.cos (holArg q) + Complex.I * Real.sin (holArg q)
      = Real.cos ψ + Complex.I * Real.sin ψ := by
    have h1 : (‖q‖ : ℝ) • (Real.cos (holArg q) + Complex.I * Real.sin (holArg q)) = q :=
      hrep
    have h2 : (‖q‖ : ℝ) • (Real.cos ψ + Complex.I * Real.sin ψ) = q := hrepr.symm
    exact smul_right_injective ℂ hqn (h1.trans h2.symm)
  have hc : Real.cos (holArg q) = Real.cos ψ := by
    have h := congrArg Complex.re heq
    rwa [p22_cosI_sin_re, p22_cosI_sin_re] at h
  have hs : Real.sin (holArg q) = Real.sin ψ := by
    have h := congrArg Complex.im heq
    rwa [p22_cosI_sin_im, p22_cosI_sin_im] at h
  exact p22_cos_sin_eq _ _ (p22_holArg_nonneg q) (p22_holArg_lt_two_pi q)
    hψnn hψlt hc hs

private theorem p22w2_holArg_div {z1 z2 : ℂ} (h1 : z1 ≠ 0) (h2 : z2 ≠ 0) :
    holArg (z2 / z1) =
      if holArg z1 ≤ holArg z2 then holArg z2 - holArg z1
      else holArg z2 - holArg z1 + 2 * Real.pi := by
  classical
  have hq : z2 / z1 ≠ 0 := div_ne_zero h2 h1
  have h1nn := p22_holArg_nonneg z1
  have h1lt := p22_holArg_lt_two_pi z1
  have h2nn := p22_holArg_nonneg z2
  have h2lt := p22_holArg_lt_two_pi z2
  have hz1n : (‖z1‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h1
  have hz2n : (‖z2‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h2
  have hsub : z2 / z1 =
      (↑‖z2‖ * (Real.cos (holArg z2) + Complex.I * Real.sin (holArg z2))) /
        (↑‖z1‖ * (Real.cos (holArg z1) + Complex.I * Real.sin (holArg z1))) := by
    have e1 : z1 = (‖z1‖ : ℝ) • (Real.cos (holArg z1) + Complex.I * Real.sin (holArg z1)) :=
      (p22_holArg_cos_sin z1 h1).symm
    have e2 : z2 = (‖z2‖ : ℝ) • (Real.cos (holArg z2) + Complex.I * Real.sin (holArg z2)) :=
      (p22_holArg_cos_sin z2 h2).symm
    conv_lhs => rw [e2, e1, Complex.real_smul, Complex.real_smul]
  have hqz : z2 / z1 = ((‖z2‖ / ‖z1‖ : ℝ) : ℂ) *
      (Real.cos (holArg z2 - holArg z1) + Complex.I * Real.sin (holArg z2 - holArg z1)) := by
    rw [hsub]
    calc (↑‖z2‖ * (Real.cos (holArg z2) + Complex.I * Real.sin (holArg z2))) /
          (↑‖z1‖ * (Real.cos (holArg z1) + Complex.I * Real.sin (holArg z1)))
        = (↑‖z2‖ / ↑‖z1‖) *
          ((Real.cos (holArg z2) + Complex.I * Real.sin (holArg z2)) /
           (Real.cos (holArg z1) + Complex.I * Real.sin (holArg z1))) := by
            field_simp [hz1n, p22w2_cosI_ne (holArg z1)]
      _ = (↑(‖z2‖ / ‖z1‖)) *
          (Real.cos (holArg z2 - holArg z1) + Complex.I * Real.sin (holArg z2 - holArg z1)) := by
            rw [p22w2_cosI_div, Complex.ofReal_div]
  have hqnorm : ‖z2 / z1‖ = ‖z2‖ / ‖z1‖ := by rw [norm_div]
  have hqrepr : z2 / z1 = (‖z2 / z1‖ : ℝ) •
      (Real.cos (holArg z2 - holArg z1) + Complex.I * Real.sin (holArg z2 - holArg z1)) := by
    rw [hqnorm, hqz, Complex.real_smul]
  by_cases hle : holArg z1 ≤ holArg z2
  · rw [if_pos hle]
    refine p22w2_holArg_eq_of_repr hq ?_ ?_ hqrepr
    · linarith
    · linarith
  · rw [if_neg hle]
    have hlt : holArg z2 < holArg z1 := not_le.mp hle
    refine p22w2_holArg_eq_of_repr hq ?_ ?_ ?_
    · linarith
    · linarith
    · rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      exact hqrepr

/-- HOL `ARG_ORDER` (counting_spheres.hl:1822). GIANT.
SF22 statement-fix (minesweep report §3): the `Complex.arg`s (range
`(-π, π]`) are lifted to `holArg` (range `[0, 2π)`, the Ysskqoy `Arg` kit,
cf. the definition at the top of this file).  The previous `Complex.arg`
version was FALSE — counterexample: `u := 1`, `n := 3`, `h 1 := exp(-I*π/2)`,
`h 2 := exp(I*(π/2-0.1))`, `h 3 := -1`, `h k := h 1` for `k ≥ 4`.  All
hypotheses hold (`arg h1 = -π/2 < arg h2 = π/2 - 0.1 < arg h3 = π`;
`h 4 = h 1`), yet for `(i, j) := (1, 3)`:
`arg (h 2 / h 1) = arg (exp (I*(π-0.1))) = π - 0.1 ≈ 3.0416 >
-π/2 ≈ -1.5708 = arg (exp (I*3π/2)) = arg (h 3 / h 1)`.  Over `holArg` the
hypotheses express the HOL cyclic order and the flyspeck proof applies
(ARG_LE_DIV_SUM: `Arg(z2/z1) = Arg z2 - Arg z1` for `0 ≤ Arg z1 < Arg z2`). -/
theorem ARG_ORDER (u : ℂ) (h : ℕ → ℂ) (n : ℕ) (hu : u ≠ 0)
    (h1 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → h i ≠ 0)
    (h2 : ∀ i j : ℕ, i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n → i < j →
      holArg (h i / u) < holArg (h j / u))
    (h3 : h (n + 1) = h 1) :
    ∀ i j : ℕ, i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n → i ≠ j →
      holArg (h (i + 1) / h i) ≤ holArg (h j / h i) := by
  intro i j hi hj hij
  obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  have hn1 : 1 ≤ n := le_trans hi1 hin
  let θ : ℕ → ℝ := fun k => holArg (h k / u)
  have hmono : ∀ a b : ℕ, a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b →
      θ a < θ b := fun a b ha hb hab => h2 a b ha hb hab
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => p22_holArg_nonneg _
  have hθ2 : ∀ k, θ k < 2 * Real.pi := fun k => p22_holArg_lt_two_pi _
  have hri : h i ≠ 0 := h1 i hi
  have hratio : ∀ a : ℕ, a ∈ Finset.Icc 1 n → (h a / u) / (h i / u) = h a / h i := by
    intro a ha
    field_simp [hu, h1 a ha, hri]
  have hdiv : ∀ a b : ℕ, a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n →
      holArg ((h b / u) / (h a / u)) =
        if θ a ≤ θ b then θ b - θ a else θ b - θ a + 2 * Real.pi := by
    intro a b ha hb
    exact p22w2_holArg_div (div_ne_zero (h1 a ha) hu) (div_ne_zero (h1 b hb) hu)
  by_cases hni : i = n
  · -- i = n: numerator h (n+1) = h 1
    subst i
    have h1mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_refl 1, hn1⟩
    have hlt1n : θ 1 < θ n := by
      apply hmono 1 n h1mem hi
      omega
    have hjn' : j < n := lt_of_le_of_ne hjn (Ne.symm hij)
    have hltjn : θ j < θ n := hmono j n hj hi hjn'
    have hL : holArg (h 1 / h n) = θ 1 - θ n + 2 * Real.pi := by
      rw [← hratio 1 h1mem, hdiv n 1 hi h1mem, if_neg (not_le.mpr hlt1n)]
    have hR : holArg (h j / h n) = θ j - θ n + 2 * Real.pi := by
      rw [← hratio j hj, hdiv n j hi hj, if_neg (not_le.mpr hltjn)]
    have hθ1j : θ 1 ≤ θ j := by
      rcases eq_or_lt_of_le hj1 with h1j | h1j
      · rw [← h1j]
      · exact le_of_lt (hmono 1 j h1mem hj h1j)
    rw [h3, hL, hR]
    linarith
  · -- i < n: numerator h (i+1)
    have hin' : i < n := lt_of_le_of_ne hin hni
    have ha : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hzia : h (i + 1) ≠ 0 := h1 (i + 1) ha
    have hltia : θ i < θ (i + 1) := hmono i (i + 1) hi ha (by omega)
    have hL : holArg (h (i + 1) / h i) = θ (i + 1) - θ i := by
      rw [← hratio (i + 1) ha, hdiv i (i + 1) hi ha, if_pos (le_of_lt hltia)]
    by_cases hji : j < i
    · -- j < i
      have hltji : θ j < θ i := hmono j i hj hi hji
      have hR : holArg (h j / h i) = θ j - θ i + 2 * Real.pi := by
        rw [← hratio j hj, hdiv i j hi hj, if_neg (not_le.mpr hltji)]
      rw [hL, hR]
      linarith [hθ2 (i + 1), hθ0 j]
    · -- j > i
      have hji' : i < j := lt_of_le_of_ne (le_of_not_gt hji) hij
      have hltij : θ i < θ j := hmono i j hi hj hji'
      have hR : holArg (h j / h i) = θ j - θ i := by
        rw [← hratio j hj, hdiv i j hi hj, if_pos (le_of_lt hltij)]
      have hθaj : θ (i + 1) ≤ θ j := by
        rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with heq | hlt
        · rw [heq]
        · exact le_of_lt (hmono (i + 1) j ha hj hlt)
      rw [hL, hR]
      linarith

/-- HOL `POLYSORT_BIJ2` (counting_spheres.hl:1964). GIANT.
SF27 statement-fix (minesweep report §3): the three `Complex.arg` comparisons
are lifted to `holArg` (range `[0, 2π)`, the faithful HOL `Arg`) — same
defect class as `poly_sort_fn` above: the principal-value order is not the
cyclic order, so the flyspeck sorted-bijection conclusion cannot be phrased
over `Complex.arg`. -/
theorem POLYSORT_BIJ2 (P : Set ℂ) (n : ℕ) (s : Set (Set ℂ)) (r : ℝ) (u : ℂ)
    (hs : s = {c : Set ℂ | facetOfC c P}) (hb : Bornology.IsBounded P) (hP : polyhedronC P)
    (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) (hu : u ≠ 0)
    (hsize : s.Finite ∧ s.ncard = n) :
    ∃ f : ℕ → Set ℂ, s = f '' Set.Icc 1 n ∧ Set.BijOn f (Set.Icc 1 n) s ∧
      (∀ i k : ℕ, i ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → i ≠ k →
        holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) ≤
          holArg (facet_rep_a P (f k) / facet_rep_a P (f i))) ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n →
        holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) < Real.pi) ∧
      f (n + 1) = f 1 ∧
      (∀ j k : ℕ, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k →
        holArg (facet_rep_a P (f j) / u) <
          holArg (facet_rep_a P (f k) / u)) := by
  classical
  -- injectivity of the holArg sort key on the facet set
  have hinj : Set.InjOn (fun c : Set ℂ => holArg (facet_rep_a P c / u)) s := by
    intro c1 hc1 c2 hc2 harg
    have hf1 : facetOfC c1 P := by
      have h1 : c1 ∈ s := hc1
      rw [hs] at h1
      exact h1
    have hf2 : facetOfC c2 P := by
      have h1 : c2 ∈ s := hc2
      rw [hs] at h1
      exact h1
    exact poly_sort_antisym P u c1 c2 r hP hr hrad
      ⟨hf1, hf2, le_of_eq harg⟩ ⟨hf2, hf1, le_of_eq harg.symm⟩ hu
  obtain ⟨f0, hf0im, hf0mono⟩ := p22_enum_sorted (α := Set ℂ) hsize.1 hsize.2 hinj
  -- totalize f0 so that f (n+1) = f 1
  set f : ℕ → Set ℂ := fun i => if i ∈ Set.Icc 1 n then f0 i else f0 1 with hf
  have hfI : ∀ i : ℕ, i ∈ Set.Icc 1 n → f i = f0 i := by
    intro i hi
    simp only [hf]
    simp [hi]
  have hfO : ∀ i : ℕ, i ∉ Set.Icc 1 n → f i = f0 1 := by
    intro i hi
    simp only [hf]
    simp [hi]
  have hfim : s = f '' Set.Icc 1 n := by
    rw [hf0im]
    ext c
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, hfI i hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (hfI i hi).symm⟩
  have hfmem : ∀ i : ℕ, i ∈ Set.Icc 1 n → f i ∈ s := by
    intro i hi
    have h1 : f i ∈ f '' Set.Icc 1 n := ⟨i, hi, rfl⟩
    rw [← hfim] at h1
    exact h1
  have hfBij : Set.BijOn f (Set.Icc 1 n) s := by
    refine ⟨hfmem, ?_, ?_⟩
    · intro i hi k hk hik
      have hi' : f i = f0 i := hfI i hi
      have hk' : f k = f0 k := hfI k hk
      rw [hi', hk'] at hik
      rcases lt_trichotomy i k with hlt | heq | hgt
      · have := hf0mono i k hi hk hlt
        rw [hik] at this
        exact absurd this (lt_irrefl _)
      · exact heq
      · have := hf0mono k i hk hi hgt
        rw [← hik] at this
        exact absurd this (lt_irrefl _)
    · intro c hc
      have h1 : c ∈ f0 '' Set.Icc 1 n := by rw [← hf0im]; exact hc
      obtain ⟨i, hi, rfl⟩ := h1
      exact ⟨i, hi, hfI i hi⟩
  -- period
  have hper : f (n + 1) = f 1 := by
    have hnot : n + 1 ∉ Set.Icc 1 n := by
      simp only [Set.mem_Icc]
      omega
    rw [hfO (n + 1) hnot]
    by_cases h1 : (1 : ℕ) ∈ Set.Icc 1 n
    · rw [hfI 1 h1]
    · rw [hfO 1 h1]
  -- the cyclic inequality from ARG_ORDER
  have hcyc : ∀ i k : ℕ, i ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → i ≠ k →
      holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) ≤
        holArg (facet_rep_a P (f k) / facet_rep_a P (f i)) := by
    have hnz : ∀ i : ℕ, i ∈ Finset.Icc 1 n → facet_rep_a P (f i) ≠ 0 := by
      intro i hi
      have hfi : f i ∈ s := hfmem i (by simpa using hi)
      have hfac : facetOfC (f i) P := by
        have h1 : f i ∈ s := hfi
        rw [hs] at h1
        exact h1
      exact facet_rep_nz P (f i) hP hfac
    have hmono : ∀ i j : ℕ, i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n → i < j →
        holArg (facet_rep_a P (f i) / u) < holArg (facet_rep_a P (f j) / u) := by
      intro i j hi hj hij
      rw [hfI i (by simpa using hi), hfI j (by simpa using hj)]
      exact hf0mono i j (by simpa using hi) (by simpa using hj) hij
    have hperh : (fun i => facet_rep_a P (f i)) (n + 1) = (fun i => facet_rep_a P (f i)) 1 := by
      simp only
      rw [hper]
    have harg := ARG_ORDER u (fun i => facet_rep_a P (f i)) n hu hnz hmono hperh
    intro i k hi hk hik
    exact harg i k (by simpa using hi) (by simpa using hk) hik
  -- the < pi conjunct via facet_arg_lt_pi
  have hltpi : ∀ i : ℕ, i ∈ Set.Icc 1 n →
      holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) < Real.pi := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have hfi : f i ∈ s := hfmem i hi
    have hfc : facetOfC (f i) P := by
      have h1 : f i ∈ s := hfi
      rw [hs] at h1
      exact h1
    obtain ⟨c', hc'fac, hc'pos, hc'lt⟩ :=
      facet_arg_lt_pi P (f i) r hP hb hfc hr hrad
    -- convert arg bounds to holArg bounds
    have hc'holpos : 0 < holArg (facet_rep_a P c' / facet_rep_a P (f i)) := by
      simp only [holArg]
      rw [if_pos (le_of_lt hc'pos)]
      exact hc'pos
    have hc'hollt : holArg (facet_rep_a P c' / facet_rep_a P (f i)) < Real.pi := by
      simp only [holArg]
      rw [if_pos (le_of_lt hc'pos)]
      exact hc'lt
    -- c' is in the enumeration
    have hc's : c' ∈ s := by
      rw [hs]
      exact hc'fac
    obtain ⟨j, hj, hjc⟩ := hfBij.2.2 hc's
    by_cases hji : i = j
    · -- c' = f i, so the ratio is 1 and its holArg is 0
      have hz : facet_rep_a P c' / facet_rep_a P (f i) = 1 := by
        rw [← hji] at hjc
        rw [← hjc]
        have hne : facet_rep_a P (f i) ≠ 0 := by
          exact facet_rep_nz P (f i) hP hfc
        exact div_self hne
      rw [hz] at hc'holpos
      have hz0 : holArg (1 : ℂ) = 0 := by simp [holArg, Complex.arg_one]
      rw [hz0] at hc'holpos
      exact lt_irrefl 0 hc'holpos
    · have hle := hcyc i j hi hj hji
      rw [hjc] at hle
      have hlt : holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) < Real.pi :=
        lt_of_le_of_lt hle hc'hollt
      exact absurd hlt (not_lt.mpr hcon)
  -- the final u-order conjunct
  have huord : ∀ j k : ℕ, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k →
      holArg (facet_rep_a P (f j) / u) <
        holArg (facet_rep_a P (f k) / u) := by
    intro j k hj hk hjk
    rw [hfI j hj, hfI k hk]
    exact hf0mono j k hj hk hjk
  exact ⟨f, hfim, hfBij, hcyc, hltpi, hper, huord⟩


/-- HOL `EMPTY_NOT_EXISTS_IN` (counting_spheres.hl:2104). -/
theorem EMPTY_NOT_EXISTS_IN {α : Type*} (a : Set α) :
    a = ∅ ↔ ¬ ∃ x : α, x ∈ a := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- `holArg` is unchanged by multiplication with a positive real. -/
private theorem p22w4_holArg_real_mul (t : ℝ) (ht : 0 < t) (z : ℂ) :
    holArg ((t : ℂ) * z) = holArg z := by
  simp only [holArg, Complex.arg_real_mul z ht]

/-- `holArg` of a real positive scaling on the left. -/
private theorem p22w4_holArg_smul (t : ℝ) (ht : 0 < t) (z : ℂ) :
    holArg (t • z) = holArg z := by
  rw [Complex.real_smul]
  exact p22w4_holArg_real_mul t ht z

/-- Bilinearity of `dot2` for real scalars. -/
private theorem p22w4_dot2_smul_smul (a b : ℝ) (u v : ℂ) :
    dot2 (a • u) (b • v) = a * b * dot2 u v := by
  rw [dot2_smul_right]
  have h : dot2 (a • u) v = a * dot2 u v := by
    rw [dot2_comm, dot2_smul_right, dot2_comm]
  rw [h]
  ring

/-- `dot2` of two unit rays is the cosine of the angle difference. -/
private theorem p22w4_dot2_cosI (θ φ : ℝ) :
    dot2 (Real.cos θ + Complex.I * Real.sin θ)
      (Real.cos φ + Complex.I * Real.sin φ) = Real.cos (φ - θ) := by
  rw [dot2_expand, p22_cosI_sin_re, p22_cosI_sin_im,
    p22_cosI_sin_re, p22_cosI_sin_im, Real.cos_sub]
  ring

/-- The polar form turns `dot2` into `‖g‖‖h‖cos (holArg h - holArg g)`. -/
private theorem p22w4_dot2_polar {g h : ℂ} (hg : g ≠ 0) (hh : h ≠ 0) :
    dot2 g h = ‖g‖ * ‖h‖ * Real.cos (holArg h - holArg g) := by
  conv_lhs => rw [← p22_holArg_cos_sin g hg, ← p22_holArg_cos_sin h hh]
  rw [p22w4_dot2_smul_smul, p22w4_dot2_cosI]

/-- If the angle difference from `g` to `h` has cosine `cos ψ` and `h` has the
bisector norm `‖g‖ / cos ψ`, then `dot2 g h = ‖g‖²`. -/
private theorem p22w4_dot2_eq_norm_sq {g h : ℂ} {ψ : ℝ} (hg : g ≠ 0) (hh : h ≠ 0)
    (hcosd : Real.cos (holArg h - holArg g) = Real.cos ψ)
    (hnorm : ‖h‖ = ‖g‖ / Real.cos ψ) (hcos : 0 < Real.cos ψ) :
    dot2 g h = ‖g‖ ^ 2 := by
  have hg0 : (0 : ℝ) < ‖g‖ := norm_pos_iff.mpr hg
  have hcosne : Real.cos ψ ≠ 0 := ne_of_gt hcos
  rw [p22w4_dot2_polar hg hh, hcosd, hnorm]
  field_simp

/-- A bounded planar polyhedron containing a ball has at least one facet
(facet existence from the minimal halfspace representation). -/

private theorem p22w4_facet_exists_planar (P : Set ℂ) (hP : polyhedronC P)
    (hb : Bornology.IsBounded P) (hr : 0 < r) (hrad : ∀ p : ℂ, ‖p‖ < r → p ∈ P) :
    ∃ c : Set ℂ, facetOfC c P := by
  obtain ⟨F, hF, hs, a, b, hFprop, hmin⟩ := p22_minrep_skolem hP
  have hFne : F.Nonempty := by
    rcases F.eq_empty_or_nonempty with h0 | hne
    · exfalso
      -- with `F = ∅`, `P` is its own affine hull
      have hPaff : P = (affineSpan ℝ P : Set ℂ) := by
        rw [hs, h0]
        simp
      -- the radius ball lies in `P`
      have hball : Metric.ball (0 : ℂ) r ⊆ P := by
        intro p hp
        exact hrad p (by simpa using hp)
      have h0P : (0 : ℂ) ∈ P := hball (Metric.mem_ball_self hr)
      -- the direction of the affine hull is everything
      have hdir : (affineSpan ℝ P).direction = ⊤ := by
        rw [eq_top_iff]
        intro v _
        by_cases hv0 : v = 0
        · subst hv0
          exact Submodule.zero_mem _
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        set c : ℝ := r / (2 * ‖v‖) with hc
        have hcpos : 0 < c := div_pos hr (mul_pos two_pos hvn)
        have hcv : ‖c • v‖ < r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, hc]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          field_simp
          linarith
        have hmem : c • v ∈ (affineSpan ℝ P).direction := by
          have hvP : c • v ∈ P := hball (by simpa using hcv)
          have hvaff : c • v ∈ (affineSpan ℝ P : Set ℂ) := subset_affineSpan ℝ P hvP
          have := AffineSubspace.vsub_mem_direction hvaff (subset_affineSpan ℝ P h0P)
          simpa using this
        have hscale : c⁻¹ • (c • v) = v := by
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hcpos), one_smul]
        rw [← hscale]
        exact Submodule.smul_mem _ _ hmem
      have htop : (affineSpan ℝ P : Set ℂ) = Set.univ := by
        refine Set.eq_univ_of_forall fun x => ?_
        have hxdir : x - (0 : ℂ) ∈ (affineSpan ℝ P).direction := by
          rw [hdir]
          exact Submodule.mem_top
        have hx : (x - 0) +ᵥ (0 : ℂ) ∈ (affineSpan ℝ P : Set ℂ) :=
          AffineSubspace.vadd_mem_of_mem_direction hxdir (subset_affineSpan ℝ P h0P)
        simpa using hx
      have hPuniv : P = Set.univ := hPaff.trans htop
      -- unboundedness contradiction
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hb
      have hCnn : 0 ≤ C := by
        have h1 := hC h0P h0P
        rwa [dist_self] at h1
      have hxP : ((C + 1 : ℝ) : ℂ) ∈ P := by
        rw [hPuniv]
        exact Set.mem_univ _
      have hd := hC hxP h0P
      rw [dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ C + 1)] at hd
      linarith
    · exact hne
  obtain ⟨h, hhF⟩ := hFne
  refine ⟨P ∩ {x : ℂ | dot2 (a h) x = b h}, ?_⟩
  exact (facetOfCPolyhedronExplicit a b hF hs hFprop hmin _).2 ⟨h, hhF, rfl⟩

/-- If `holArg (h/g) = ψ`, then the cosine of the angle difference matches. -/
private theorem p22w4_cos_diff_of_holArg_div {g h : ℂ} (hg : g ≠ 0) (hh : h ≠ 0) {ψ : ℝ}
    (harg : holArg (h / g) = ψ) : Real.cos (holArg h - holArg g) = Real.cos ψ := by
  have hd := p22w2_holArg_div hg hh
  rw [harg] at hd
  rw [hd]
  by_cases hle : holArg g ≤ holArg h
  · rw [if_pos hle]
  · rw [if_neg hle, Real.cos_add_two_pi]

/-- Symmetric version: if `holArg (g/h) = ψ`, the cosine of `holArg h - holArg g`
still matches. -/
private theorem p22w4_cos_diff_of_holArg_div_symm {g h : ℂ} (hg : g ≠ 0) (hh : h ≠ 0) {ψ : ℝ}
    (harg : holArg (g / h) = ψ) : Real.cos (holArg h - holArg g) = Real.cos ψ := by
  have h1 : Real.cos (holArg g - holArg h) = Real.cos ψ :=
    p22w4_cos_diff_of_holArg_div hh hg harg
  rw [show holArg h - holArg g = -(holArg g - holArg h) by ring, Real.cos_neg]
  exact h1


/-- Set.Icc-indexed core of `EUSOTYP_simple` (scratch). -/
private theorem p22w4_EUSOTYP_simple_set (P : Set ℂ) (s : Set (Set ℂ)) (r n : ℕ) (u2 : ℂ)
    (hP : polyhedronC P) (hb : Bornology.IsBounded P) (hs : s = {c : Set ℂ | facetOfC c P})
    (hsize : s.Finite ∧ s.ncard = n) (hr : 0 < r) (hu : u2 ≠ 0)
    (hrad : ∀ p2 : ℂ, ‖p2‖ < r → p2 ∈ P) :
    ∃ g h : ℕ → ℂ,
      (∀ i : ℕ, i ∈ Set.Icc 1 n → g i ∈ P ∧ ‖g i‖ = r) ∧
      g (n + 1) = g 1 ∧
      (∀ j k : ℕ, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k →
        holArg (g j / u2) < holArg (g k / u2)) ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n → h i ∈ P ∧
        ‖h i‖ = r / Real.cos (holArg (g (i + 1) / g i) / 2)) ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n →
        holArg (h i / g i) = holArg (g (i + 1) / g i) / 2 ∧
        holArg (g (i + 1) / h i) = holArg (g (i + 1) / g i) / 2) ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n →
        dot2 (g i) (h i - g i) = 0 ∧ dot2 (g (i + 1)) (h i - g (i + 1)) = 0) ∧
      1 < n ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n → g i ≠ 0) ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n → h i ≠ 0) ∧
      (∀ i : ℕ, i ∈ Set.Icc 1 n → holArg (g (i + 1) / g i) < Real.pi) := by
  classical
  obtain ⟨f, hfim, hfBij, hfcyc, hfltpi, hfper, hfuord⟩ :=
    POLYSORT_BIJ2 P n s (r : ℝ) u2 hs hb hP (by exact_mod_cast hr) hrad hu hsize
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hrR)
  have hfac : ∀ i : ℕ, i ∈ Set.Icc 1 n → facetOfC (f i) P := by
    intro i hi
    have h1 : f i ∈ s := hfBij.1 hi
    rw [hs] at h1
    exact h1
  have hfac_next : ∀ i : ℕ, i ∈ Set.Icc 1 n → facetOfC (f (i + 1)) P := by
    intro i hi
    have hi' := Set.mem_Icc.mp hi
    rcases lt_or_eq_of_le hi'.2 with hlt | heq
    · exact hfac (i + 1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rw [heq, hfper]
      exact hfac 1 (Set.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  -- ## 1 < n
  obtain ⟨c0, hc0⟩ := p22w4_facet_exists_planar P hP hb hrR hrad
  have hn1 : 1 < n := by
    by_contra hcon
    have hnle : n ≤ 1 := not_lt.mp hcon
    have hc0s : c0 ∈ s := by rw [hs]; exact hc0
    obtain ⟨j, hj, hjc⟩ := hfBij.2.2 hc0s
    obtain ⟨c', hc'fac, hc'pos, hc'lt⟩ := facet_arg_lt_pi P c0 (r : ℝ) hP hb hc0 hrR hrad
    have hc's : c' ∈ s := by rw [hs]; exact hc'fac
    obtain ⟨k, hk, hkc⟩ := hfBij.2.2 hc's
    have hj1 : j = 1 := by
      have := Set.mem_Icc.mp hj
      omega
    have hk1 : k = 1 := by
      have := Set.mem_Icc.mp hk
      omega
    have hc'eq : c' = c0 := by
      rw [← hkc, hk1, ← hj1, hjc]
    have hrat : facet_rep_a P c' / facet_rep_a P c0 = 1 := by
      rw [hc'eq]
      exact div_self (facet_rep_nz P c0 hP hc0)
    rw [hrat, Complex.arg_one] at hc'pos
    norm_num at hc'pos
  -- ## the `g` walk
  set g : ℕ → ℂ := fun i => ((r : ℝ) : ℂ) * facet_rep_a P (f i) with hgdef
  have hgnorm : ∀ i : ℕ, i ∈ Set.Icc 1 n → ‖g i‖ = (r : ℝ) := by
    intro i hi
    simp only [hgdef]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrR,
      (facet_rep_props P (f i) hP (hfac i hi)).1, mul_one]
  have hgne : ∀ i : ℕ, i ∈ Set.Icc 1 n → g i ≠ 0 := by
    intro i hi
    simp only [hgdef]
    exact mul_ne_zero hrne (facet_rep_nz P (f i) hP (hfac i hi))
  have hgP : ∀ i : ℕ, i ∈ Set.Icc 1 n → g i ∈ P := by
    intro i hi
    simp only [hgdef]
    simpa only [Complex.real_smul] using
      facet_rep_in_poly P (f i) (r : ℝ) hP (hfac i hi) hrR hrad
  have hgper : g (n + 1) = g 1 := by
    simp only [hgdef, hfper]
  have hgr : ∀ i : ℕ, g (i + 1) / g i =
      facet_rep_a P (f (i + 1)) / facet_rep_a P (f i) := by
    intro i
    simp only [hgdef]
    field_simp [hrne]
  -- `holArg (g j / u2)` only depends on the facet normal
  have hguord : ∀ j k : ℕ, j ∈ Set.Icc 1 n → k ∈ Set.Icc 1 n → j < k →
      holArg (g j / u2) < holArg (g k / u2) := by
    intro j k hj hk hjk
    have e1 : ((r : ℝ) : ℂ) * facet_rep_a P (f j) / u2 =
        ((r : ℝ) : ℂ) * (facet_rep_a P (f j) / u2) := by ring
    have e2 : ((r : ℝ) : ℂ) * facet_rep_a P (f k) / u2 =
        ((r : ℝ) : ℂ) * (facet_rep_a P (f k) / u2) := by ring
    show holArg (((r : ℝ) : ℂ) * facet_rep_a P (f j) / u2) <
      holArg (((r : ℝ) : ℂ) * facet_rep_a P (f k) / u2)
    rw [e1, e2, p22w4_holArg_real_mul (r : ℝ) hrR, p22w4_holArg_real_mul (r : ℝ) hrR]
    exact hfuord j k hj hk hjk
  -- ## the `h` bisector walk
  set h : ℕ → ℂ := fun i => bisector_point P (f i) (f (i + 1)) r with hhdef
  have hprop : ∀ i : ℕ, i ∈ Set.Icc 1 n →
      h i ∈ P ∧ ‖h i‖ = r / Real.cos (holArg (g (i + 1) / g i) / 2) ∧
      holArg (h i / g i) = holArg (g (i + 1) / g i) / 2 ∧
      holArg (g (i + 1) / h i) = holArg (g (i + 1) / g i) / 2 := by
    intro i hi
    set ψ : ℝ := holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) / 2 with hψdef
    have hmin : ∀ c'' : Set ℂ, facetOfC c'' P →
        holArg (facet_rep_a P c'' / facet_rep_a P (f i)) < 2 * ψ → c'' = f i := by
      intro c'' hc'' hlt
      by_contra hne
      have hc''s : c'' ∈ s := by rw [hs]; exact hc''
      obtain ⟨k, hk, hkc⟩ := hfBij.2.2 hc''s
      have hki : i ≠ k := by
        intro hik
        apply hne
        rw [← hkc, hik]
      have hle := hfcyc i k hi hk hki
      rw [hkc] at hle
      have h2psi : 2 * ψ = holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) := by
        rw [hψdef]; ring
      rw [h2psi] at hlt
      linarith
    have hlt : ψ < Real.pi / 2 := by
      rw [hψdef]
      linarith [hfltpi i hi]
    have hne_c : f (i + 1) ≠ f i := by
      intro heq
      rcases lt_or_eq_of_le (Set.mem_Icc.mp hi).2 with hltin | hin
      · -- i + 1 and i are both in the index range
        have h1 : i + 1 = i := hfBij.2.1
          (Set.mem_Icc.mpr ⟨by omega, by omega⟩) hi heq
        omega
      · -- i = n: use the wrap-around and injectivity at 1 < n
        have h2 : f (n + 1) = f n := by
          rw [← hin]
          exact heq
        have h1 : f n = f 1 := by
          rw [← h2, hfper]
        have h2 : n = 1 := hfBij.2.1
          (Set.mem_Icc.mpr ⟨by omega, le_refl n⟩)
          (Set.mem_Icc.mpr ⟨le_refl 1, by omega⟩) h1
        omega
    have hbp := bisector_point_props P (f i) (f (i + 1)) (r : ℝ) ψ hP (hfac i hi)
      (hfac_next i hi) hrR hrad hψdef hmin hlt hne_c
    obtain ⟨hbpP, hbpnorm, hbparg1, hbparg2⟩ := hbp
    have hbn : ‖h i‖ = (r : ℝ) / Real.cos ψ := by
      rw [hhdef]
      exact hbpnorm
    have hbpne : h i ≠ 0 := by
      intro h0
      have hpos : 0 < (r : ℝ) / Real.cos ψ := div_pos hrR (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [p22_holArg_nonneg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)), Real.pi_pos],
         hlt⟩)
      rw [h0, norm_zero] at hbn
      linarith
    have hcne : facet_rep_a P (f i) ≠ 0 := facet_rep_nz P (f i) hP (hfac i hi)
    -- ratios against `g`
    have e1 : h i / g i =
        ((1 / (r : ℝ) : ℝ) : ℂ) * (bisector_point P (f i) (f (i + 1)) (r : ℝ) /
          facet_rep_a P (f i)) := by
      simp only [hgdef, hhdef]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, one_mul, ← Complex.ofReal_inv]
      ring
    have e2 : g (i + 1) / h i =
        ((r : ℝ) : ℂ) * (facet_rep_a P (f (i + 1)) /
          bisector_point P (f i) (f (i + 1)) (r : ℝ)) := by
      simp only [hgdef, hhdef]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hratio : holArg (g (i + 1) / g i) =
        holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) := by
      rw [hgr i]
    have h1r : 0 < (1 / (r : ℝ) : ℝ) := one_div_pos.mpr hrR
    refine ⟨hbpP, ?_, ?_, ?_⟩
    · rw [hbpnorm, hratio]
    · rw [e1, p22w4_holArg_real_mul (1 / (r : ℝ)) h1r, hbparg1, hratio]
    · rw [e2, p22w4_holArg_real_mul (r : ℝ) hrR, hbparg2, hratio]
  -- ## assemble
  refine ⟨g, h, ?_, hgper, hguord, ?_, ?_, ?_, hn1, hgne, ?_, ?_⟩
  · intro i hi
    exact ⟨hgP i hi, hgnorm i hi⟩
  · intro i hi
    exact ⟨(hprop i hi).1, (hprop i hi).2.1⟩
  · intro i hi
    exact ⟨(hprop i hi).2.2.1, (hprop i hi).2.2.2⟩
  · intro i hi
    -- orthogonality of the bisector foot
    set ψ : ℝ := holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) / 2 with hψdef
    have hψeq : ψ = holArg (g (i + 1) / g i) / 2 := by
      rw [hψdef, hgr i]
    have hcospos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [p22_holArg_nonneg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)), Real.pi_pos],
       by rw [hψdef]; linarith [hfltpi i hi]⟩
    have hψlt : ψ < Real.pi / 2 := by
      rw [hψdef]; linarith [hfltpi i hi]
    have hgic : g i ≠ 0 := hgne i hi
    have hginc : g (i + 1) ≠ 0 := by
      rcases lt_or_eq_of_le (Set.mem_Icc.mp hi).2 with hltin | hin
      · exact hgne (i + 1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rw [hin, hgper]
        exact hgne 1 (Set.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    have hhi : h i ≠ 0 := by
      intro h0
      have hpos : 0 < (r : ℝ) / Real.cos ψ := div_pos hrR hcospos
      have hn := (hprop i hi).2.1
      rw [h0, norm_zero, ← hψeq] at hn
      linarith
    have harg1 : holArg (h i / g i) = ψ := by
      rw [hψeq]
      exact (hprop i hi).2.2.1
    have harg2 : holArg (g (i + 1) / h i) = ψ := by
      rw [hψeq]
      exact (hprop i hi).2.2.2
    have hcosd1 : Real.cos (holArg (h i) - holArg (g i)) = Real.cos ψ :=
      p22w4_cos_diff_of_holArg_div hgic hhi harg1
    have hnorm1 : ‖h i‖ = ‖g i‖ / Real.cos ψ := by
      rw [(hprop i hi).2.1, ← hψeq, hgnorm i hi]
    have hdot1 : dot2 (g i) (h i) = ‖g i‖ ^ 2 :=
      p22w4_dot2_eq_norm_sq hgic hhi hcosd1 hnorm1 hcospos
    have hgn : ‖g (i + 1)‖ = (r : ℝ) := by
      rcases lt_or_eq_of_le (Set.mem_Icc.mp hi).2 with hltin | hin
      · exact hgnorm (i + 1) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      · rw [hin, hgper]
        exact hgnorm 1 (Set.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    have hnorm2 : ‖h i‖ = ‖g (i + 1)‖ / Real.cos ψ := by
      rw [(hprop i hi).2.1, ← hψeq, hgn]
    have hcosd2 : Real.cos (holArg (h i) - holArg (g (i + 1))) = Real.cos ψ :=
      p22w4_cos_diff_of_holArg_div_symm hginc hhi harg2
    have hdot2 : dot2 (g (i + 1)) (h i) = ‖g (i + 1)‖ ^ 2 :=
      p22w4_dot2_eq_norm_sq hginc hhi hcosd2 hnorm2 hcospos
    refine ⟨?_, ?_⟩
    · rw [dot2_sub_r, hdot1, p22_dot2_self]
      ring
    · rw [dot2_sub_r, hdot2, p22_dot2_self]
      ring
  · intro i hi
    -- `h` is nonzero
    set ψ : ℝ := holArg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)) / 2 with hψdef
    have hcospos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [p22_holArg_nonneg (facet_rep_a P (f (i + 1)) / facet_rep_a P (f i)), Real.pi_pos],
       by rw [hψdef]; linarith [hfltpi i hi]⟩
    have hψeq : ψ = holArg (g (i + 1) / g i) / 2 := by
      rw [hψdef, hgr i]
    intro h0
    have hpos : 0 < (r : ℝ) / Real.cos ψ := div_pos hrR hcospos
    have hn := (hprop i hi).2.1
    rw [h0, norm_zero, ← hψeq] at hn
    linarith
  · intro i hi
    rw [hgr i]
    exact hfltpi i hi


/-- HOL `EUSOTYP_simple` (counting_spheres.hl:2112). GIANT.
SF27 statement-fix (minesweep report §3): all `Complex.arg`s are lifted to
`holArg` (range `[0, 2π)`, the faithful HOL `Arg`) — the sorted `g`-walk and
the half-angle hypotheses around the facet cycle need the cyclic `[0, 2π)`
order (`Real.cos` of a half principal arg would not match the HOL `Arg`
values, and the `g`-sort over `(-π, π]` is not the walk order). -/
theorem EUSOTYP_simple (P : Set ℂ) (s : Set (Set ℂ)) (r n : ℕ) (u2 : ℂ)
    (hP : polyhedronC P) (hb : Bornology.IsBounded P) (hs : s = {c : Set ℂ | facetOfC c P})
    (hsize : s.Finite ∧ s.ncard = n) (hr : 0 < r) (hu : u2 ≠ 0)
    (hrad : ∀ p2 : ℂ, ‖p2‖ < r → p2 ∈ P) :
    ∃ g h : ℕ → ℂ,
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → g i ∈ P ∧ ‖g i‖ = r) ∧
      g (n + 1) = g 1 ∧
      (∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
        holArg (g j / u2) < holArg (g k / u2)) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → h i ∈ P ∧
        ‖h i‖ = r / Real.cos (holArg (g (i + 1) / g i) / 2)) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n →
        holArg (h i / g i) = holArg (g (i + 1) / g i) / 2 ∧
        holArg (g (i + 1) / h i) = holArg (g (i + 1) / g i) / 2) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n →
        dot2 (g i) (h i - g i) = 0 ∧ dot2 (g (i + 1)) (h i - g (i + 1)) = 0) ∧
      1 < n ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → g i ≠ 0) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → h i ≠ 0) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → holArg (g (i + 1) / g i) < Real.pi) := by
  have hmain := p22w4_EUSOTYP_simple_set P s r n u2 hP hb hs hsize hr hu hrad
  simpa only [Finset.mem_Icc, Set.mem_Icc] using hmain


/-- HOL `pad2d3d_SUB` (counting_spheres.hl:2325). -/
theorem pad2d3d_SUB (x y : ℂ) :
    pad2d3dP22 x - pad2d3dP22 y = pad2d3dP22 (x - y) := by
  have hcoe : ∀ w : V3, WithLp.toLp 2 w.ofLp = w := fun w => WithLp.toLp_ofLp 2 w
  have h1 : (pad2d3dP22 x - pad2d3dP22 y).ofLp = (pad2d3dP22 (x - y)).ofLp := by
    funext i
    fin_cases i <;>
      simp [pad2d3dP22, WithLp.ofLp_toLp]
  rw [← hcoe (pad2d3dP22 x - pad2d3dP22 y), h1, hcoe (pad2d3dP22 (x - y))]

/-! ### PA22 w5 affine-transfer kit: orthonormal frame coordinate isometry,
`polyhedron`/`FacetOf`/`affDim`/`ncard`/`convexHull` transfer, planar (`ℂ`)
drop of a plane polyhedron, the `azim` ↔ `holArg` bridge, radial/ball transfer,
and the positive-real scaling (radius-normalization) layer for `ℂ`
polyhedra.  All items are `private` with the `p22w5_` prefix; consumed by the
`EUSOTYP_general` reduction. -/

/-- Helper: the frame columns are orthonormal. -/
private theorem p22w5_fin3_dotA {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) :
    ∀ i j : Fin 3, (![e1, e2, e3] : Fin 3 → V3) i ⬝ᵥ (![e1, e2, e3] : Fin 3 → V3) j
      = if i = j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp [h.1]
  · simp [h.2.2.2.1]
  · simp [h.2.2.2.2.1]
  · simp [dotProduct_comm (e2 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ), h.2.2.2.1]
  · simp [h.2.1]
  · simp [h.2.2.2.2.2.1]
  · simp [dotProduct_comm (e3 : Fin 3 → ℝ) (e1 : Fin 3 → ℝ), h.2.2.2.2.1]
  · simp [dotProduct_comm (e3 : Fin 3 → ℝ) (e2 : Fin 3 → ℝ), h.2.2.2.2.2.1]
  · simp [h.2.2.1]

/-- The orthonormal basis attached to a right-handed frame. -/
private noncomputable def p22w5_on3OB {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) :
    OrthonormalBasis (Fin 3) ℝ V3 :=
  OrthonormalBasis.mk (v := ![e1, e2, e3]) (by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_dot]
    exact p22w5_fin3_dotA h i j) (by
    intro x _
    rw [on3_expand h x]
    exact Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp⟩)))

private theorem p22w5_on3OB_apply {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (i : Fin 3) :
    p22w5_on3OB h i = ![e1, e2, e3] i := by
  simp [p22w5_on3OB]

/-- The coordinate isometry of the frame `e1, e2, e3`. -/
private noncomputable def p22w5_F {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) :
    V3 ≃ₗᵢ[ℝ] V3 :=
  (p22w5_on3OB h).repr

/-- Equality of `V3` points reduces to component equality. -/
private theorem p22w5_v3_eq {a b : V3} (h : (a : Fin 3 → ℝ) = (b : Fin 3 → ℝ)) : a = b := by
  rw [← WithLp.toLp_ofLp 2 a, ← WithLp.toLp_ofLp 2 b, h]

private theorem p22w5_F_apply_apply {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x : V3)
    (i : Fin 3) : p22w5_F h x i = x ⬝ᵥ ![e1, e2, e3] i := by
  have h1 := OrthonormalBasis.repr_apply_apply (p22w5_on3OB h) x i
  rw [inner_eq_dot] at h1
  rw [p22w5_on3OB_apply] at h1
  rw [dotProduct_comm] at h1
  simpa [p22w5_F] using h1

private theorem p22w5_F_apply {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x : V3) :
    p22w5_F h x = WithLp.toLp 2 ![x ⬝ᵥ e1, x ⬝ᵥ e2, x ⬝ᵥ e3] := by
  refine p22w5_v3_eq ?_
  funext i
  rw [show (p22w5_F h x : Fin 3 → ℝ) i = p22w5_F h x i from rfl]
  rw [p22w5_F_apply_apply]
  fin_cases i <;> simp


/-! ### 2. Frame lemmas -/

/-- The standard `i`-th unit vector in `V3`. -/
private noncomputable def p22w5_ez (i : Fin 3) : V3 := EuclideanSpace.single i 1

private theorem p22w5_F_e {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (i : Fin 3) :
    p22w5_F h (![e1, e2, e3] i) = p22w5_ez i := by
  have h1 := OrthonormalBasis.repr_self (p22w5_on3OB h) i
  rw [p22w5_on3OB_apply] at h1
  simpa [p22w5_F, p22w5_ez] using h1

private theorem p22w5_ez_apply (i j : Fin 3) :
    (p22w5_ez i : Fin 3 → ℝ) j = if i = j then 1 else 0 := by
  simp [p22w5_ez, eq_comm]

private theorem p22w5_F_axis {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (c : ℝ) :
    p22w5_F h (c • e3) = c • p22w5_ez 2 := by
  have he3 : p22w5_F h e3 = p22w5_ez 2 := by simpa using p22w5_F_e h 2
  rw [show (p22w5_F h) (c • e3) = c • p22w5_F h e3 from map_smul (p22w5_F h) c e3, he3]

private theorem p22w5_F_inner {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x y : V3) :
    (p22w5_F h x) ⬝ᵥ (p22w5_F h y) = x ⬝ᵥ y := by
  rw [← inner_eq_dot, ← inner_eq_dot]
  exact LinearIsometryEquiv.inner_map_map _ x y

private theorem p22w5_F_norm {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖p22w5_F h x‖ = ‖x‖ := (p22w5_F h).norm_map x

private theorem p22w5_F_dist {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x y : V3) :
    dist (p22w5_F h x) (p22w5_F h y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, p22w5_F_norm]

private theorem p22w5_dropout_F {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x : V3) :
    dropout3P22 (p22w5_F h x) = zOf e1 e2 x := by
  refine Complex.ext ?_ ?_
  · simp [dropout3P22, zOf, p22w5_F_apply, WithLp.ofLp_toLp]
  · simp [dropout3P22, zOf, p22w5_F_apply, WithLp.ofLp_toLp]


/-! ### 3. Affine image transfer (orthonormal frame + translation) -/

/-- The affine frame map `x ↦ F x + t`. -/
private noncomputable def p22w5_aff (F : V3 ≃ₗᵢ[ℝ] V3) (t x : V3) : V3 := F x + t

private theorem p22w5_aff_injective (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) :
    Function.Injective (p22w5_aff F t) := by
  intro x y hxy
  have h1 : F x = F y := by
    have h2 := congrArg (fun z => z - t) hxy
    simpa [p22w5_aff] using h2
  exact F.injective h1

private theorem p22w5_aff_surjective (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) :
    Function.Surjective (p22w5_aff F t) := by
  intro y
  exact ⟨F.symm (y - t), by simp [p22w5_aff]⟩

private noncomputable def p22w5_affMap (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) : V3 →ᵃ[ℝ] V3 where
  toFun := p22w5_aff F t
  linear := F.toLinearMap
  map_vadd' := by
    intro p v
    show p22w5_aff F t (v +ᵥ p) = F v +ᵥ p22w5_aff F t p
    simp only [p22w5_aff, vadd_eq_add, map_add]
    abel

private theorem p22w5_aff_dot (F : V3 ≃ₗᵢ[ℝ] V3) (a x : V3) :
    (F a) ⬝ᵥ (F x) = a ⬝ᵥ x := by
  rw [← inner_eq_dot, ← inner_eq_dot]
  exact LinearIsometryEquiv.inner_map_map F a x

private theorem p22w5_dot_symm (F : V3 ≃ₗᵢ[ℝ] V3) (a z : V3) :
    a ⬝ᵥ (F.symm z) = (F a) ⬝ᵥ z := by
  have h := p22w5_aff_dot F a (F.symm z)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

private theorem p22w5_dot_add (a x y : V3) : a ⬝ᵥ (x + y) = a ⬝ᵥ x + a ⬝ᵥ y := by
  show a.ofLp ⬝ᵥ (x.ofLp + y.ofLp) = a.ofLp ⬝ᵥ x.ofLp + a.ofLp ⬝ᵥ y.ofLp
  rw [dotProduct_add]

private theorem p22w5_dot_sub (a x y : V3) : a ⬝ᵥ (x - y) = a ⬝ᵥ x - a ⬝ᵥ y := by
  show a.ofLp ⬝ᵥ (x.ofLp - y.ofLp) = a.ofLp ⬝ᵥ x.ofLp - a.ofLp ⬝ᵥ y.ofLp
  rw [dotProduct_sub]

private theorem p22w5_image_openSegment (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) (a b : V3) :
    p22w5_aff F t '' openSegment ℝ a b
      = openSegment ℝ (p22w5_aff F t a) (p22w5_aff F t b) :=
  image_openSegment ℝ (p22w5_affMap F t) a b

private theorem p22w5_convex_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {s : Set V3}
    (hs : Convex ℝ s) : Convex ℝ (p22w5_aff F t '' s) := by
  simpa [p22w5_affMap, p22w5_aff] using Convex.affine_image (p22w5_affMap F t) hs

private theorem p22w5_faceOf_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {c P : Set V3}
    (hface : FaceOf c P) : FaceOf (p22w5_aff F t '' c) (p22w5_aff F t '' P) := by
  refine ⟨Set.image_mono hface.1, p22w5_convex_image F t hface.2.1, ?_⟩
  intro a b x ha hb hx hseg
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨x', hx', rfl⟩ := hx
  rw [← p22w5_image_openSegment] at hseg
  obtain ⟨y, hy, hxy⟩ := hseg
  have hyx : y = x' := p22w5_aff_injective F t hxy
  rw [hyx] at hy
  obtain ⟨ha'c, hb'c⟩ := hface.2.2 a' b' x' ha' hb' hx' hy
  exact ⟨⟨a', ha'c, rfl⟩, ⟨b', hb'c, rfl⟩⟩

private theorem p22w5_affDim_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) (s : Set V3) :
    affDim (p22w5_aff F t '' s) = affDim s := by
  simp only [affDim]
  by_cases hse : s = ∅
  · subst hse; simp
  · have hne : p22w5_aff F t '' s ≠ ∅ := fun hc => hse (Set.image_eq_empty.mp hc)
    rw [if_neg hne, if_neg hse]
    have hmap := AffineMap.map_vectorSpan (f := p22w5_affMap F t) (s := s)
    have himg : (⇑(p22w5_affMap F t) : V3 → V3) = p22w5_aff F t := rfl
    rw [himg] at hmap
    rw [← hmap]
    exact congrArg ((↑) : ℕ → ℤ)
      (LinearEquiv.finrank_map_eq F.toLinearEquiv (vectorSpan ℝ s))

private theorem p22w5_image_halfspace (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {a : V3} {b : ℝ} :
    p22w5_aff F t '' {x : V3 | a ⬝ᵥ x ≤ b}
      = {y : V3 | (F a) ⬝ᵥ y ≤ b + (F a) ⬝ᵥ t} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    show (F a).ofLp ⬝ᵥ (F x + t).ofLp ≤ b + (F a).ofLp ⬝ᵥ t.ofLp
    rw [WithLp.ofLp_add, dotProduct_add]
    have h1 : (F a).ofLp ⬝ᵥ (F x).ofLp = a.ofLp ⬝ᵥ x.ofLp := p22w5_aff_dot F a x
    rw [h1]
    have hxb : a.ofLp ⬝ᵥ x.ofLp ≤ b := hx
    linarith
  · intro hy
    refine ⟨F.symm (y - t), ?_, ?_⟩
    · show a.ofLp ⬝ᵥ (F.symm (y - t)).ofLp ≤ b
      rw [p22w5_dot_symm F a (y - t), WithLp.ofLp_sub, dotProduct_sub]
      have hyb : (F a).ofLp ⬝ᵥ y.ofLp ≤ b + (F a).ofLp ⬝ᵥ t.ofLp := hy
      linarith
    · show p22w5_aff F t (F.symm (y - t)) = y
      rw [p22w5_aff, LinearIsometryEquiv.apply_symm_apply]
      abel

private theorem p22w5_image_sInter (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) (S : Set (Set V3)) :
    p22w5_aff F t '' (⋂₀ S) = ⋂₀ ((fun h => p22w5_aff F t '' h) '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Set.mem_sInter.2 (fun g hg => by
      obtain ⟨h, hh, rfl⟩ := hg
      exact ⟨x, Set.mem_sInter.1 hx h hh, rfl⟩)
  · intro hy
    have hmem : ∀ h ∈ S, ∃ x, x ∈ h ∧ p22w5_aff F t x = y := by
      intro h hh
      have h1 := Set.mem_sInter.1 hy (p22w5_aff F t '' h) ⟨h, hh, rfl⟩
      obtain ⟨x, hx, hxy⟩ := h1
      exact ⟨x, hx, hxy⟩
    by_cases hS : S = ∅
    · subst hS
      rw [Set.sInter_empty]
      obtain ⟨x, hx⟩ := p22w5_aff_surjective F t y
      exact ⟨x, Set.mem_univ x, hx⟩
    · obtain ⟨h0, hh0⟩ := Set.nonempty_iff_ne_empty.mpr hS
      obtain ⟨x0, -, hx0y⟩ := hmem h0 hh0
      refine ⟨x0, ?_, hx0y⟩
      refine Set.mem_sInter.2 (fun h hh => ?_)
      obtain ⟨x, hx, hxy⟩ := hmem h hh
      have hxeq : x = x0 := p22w5_aff_injective F t (hxy.trans hx0y.symm)
      rwa [hxeq] at hx

private theorem p22w5_polyhedron_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {P : Set V3}
    (hP : polyhedron P) : polyhedron (p22w5_aff F t '' P) := by
  obtain ⟨Fam, hfin, hPeq, hhalf⟩ := hP
  refine ⟨(fun h => p22w5_aff F t '' h) '' Fam, hfin.image _, ?_, ?_⟩
  · rw [hPeq, p22w5_image_sInter]
  · rintro g ⟨h, hh, rfl⟩
    obtain ⟨a, b, ha, hh_eq⟩ := hhalf h hh
    refine ⟨F a, b + (F a) ⬝ᵥ t, ?_, ?_⟩
    · intro h0
      exact ha (F.injective (by rw [h0, map_zero]))
    · rw [hh_eq]
      exact p22w5_image_halfspace F t

private theorem p22w5_isBounded_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {s : Set V3}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (p22w5_aff F t '' s) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V3)).1 hs
  refine (Metric.isBounded_iff_subset_closedBall t).2 ⟨r, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hxr : x ∈ Metric.closedBall (0 : V3) r := hr hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxr
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : p22w5_aff F t x - t = F x := by rw [p22w5_aff]; abel
  rw [hsub, LinearIsometryEquiv.norm_map]
  exact hxr

private theorem p22w5_aff_inv_comp (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) :
    p22w5_aff F.symm (-(F.symm t)) ∘ p22w5_aff F t = id := by
  funext x
  show p22w5_aff F.symm (-(F.symm t)) (F x + t) = x
  rw [p22w5_aff, map_add, LinearIsometryEquiv.symm_apply_apply]
  abel

private theorem p22w5_aff_comp_inv (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) :
    p22w5_aff F t ∘ p22w5_aff F.symm (-(F.symm t)) = id := by
  funext x
  show p22w5_aff F t (F.symm x + (-(F.symm t))) = x
  rw [p22w5_aff, map_add, map_neg, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  abel

private theorem p22w5_image_aff_inv (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) (s : Set V3) :
    p22w5_aff F.symm (-(F.symm t)) '' (p22w5_aff F t '' s) = s := by
  rw [← Set.image_comp, p22w5_aff_inv_comp, Set.image_id]

private theorem p22w5_image_aff_fwd (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) (s : Set V3) :
    p22w5_aff F t '' (p22w5_aff F.symm (-(F.symm t)) '' s) = s := by
  rw [← Set.image_comp, p22w5_aff_comp_inv, Set.image_id]

private theorem p22w5_facetOf_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {c P : Set V3} :
    FacetOf (p22w5_aff F t '' c) (p22w5_aff F t '' P) ↔ FacetOf c P := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h1 := p22w5_faceOf_image F.symm (-(F.symm t)) h.1
      rwa [p22w5_image_aff_inv, p22w5_image_aff_inv] at h1
    · intro hc
      exact h.2.1 (by rw [hc, Set.image_empty])
    · rw [← p22w5_affDim_image F t c, ← p22w5_affDim_image F t P]
      exact h.2.2
  · intro h
    refine ⟨p22w5_faceOf_image F t h.1, ?_, ?_⟩
    · intro hc
      exact h.2.1 (Set.image_eq_empty.mp hc)
    · rw [p22w5_affDim_image, p22w5_affDim_image]
      exact h.2.2

private theorem p22w5_facet_ncard (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) {P : Set V3} {n : ℕ}
    (hn : ({c : Set V3 | FacetOf c P}).Finite ∧ ({c : Set V3 | FacetOf c P}).ncard = n) :
    ({c : Set V3 | FacetOf c (p22w5_aff F t '' P)}).Finite ∧
      ({c : Set V3 | FacetOf c (p22w5_aff F t '' P)}).ncard = n := by
  have hseteq : {d : Set V3 | FacetOf d (p22w5_aff F t '' P)}
      = (fun c => p22w5_aff F t '' c) '' {c : Set V3 | FacetOf c P} := by
    ext d
    constructor
    · intro hd
      refine ⟨p22w5_aff F.symm (-(F.symm t)) '' d, ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]
        rw [← p22w5_facetOf_image F t, p22w5_image_aff_fwd]
        simpa only [Set.mem_setOf_eq] using hd
      · show p22w5_aff F t '' (p22w5_aff F.symm (-(F.symm t)) '' d) = d
        rw [p22w5_image_aff_fwd]
    · rintro ⟨c, hc, rfl⟩
      exact (p22w5_facetOf_image F t).2 hc
  refine ⟨?_, ?_⟩
  · rw [hseteq]
    exact hn.1.image _
  · rw [hseteq]
    refine (Set.InjOn.ncard_image ?_).trans hn.2
    intro c1 hc1 c2 hc2 heq
    have h1 := congrArg (fun s => p22w5_aff F.symm (-(F.symm t)) '' s) heq
    rwa [p22w5_image_aff_inv, p22w5_image_aff_inv] at h1

private theorem p22w5_convexHull_image (F : V3 ≃ₗᵢ[ℝ] V3) (t : V3) (s : Set V3) :
    p22w5_aff F t '' (convexHull ℝ s) = convexHull ℝ (p22w5_aff F t '' s) := by
  refine Set.Subset.antisymm ?_ ?_
  · have hconv : Convex ℝ (convexHull ℝ (p22w5_aff F t '' s)) := convex_convexHull ℝ _
    have hpre : Convex ℝ (p22w5_aff F t ⁻¹' (convexHull ℝ (p22w5_aff F t '' s))) :=
      Convex.affine_preimage (p22w5_affMap F t) hconv
    have hsub : s ⊆ p22w5_aff F t ⁻¹' (convexHull ℝ (p22w5_aff F t '' s)) := by
      intro x hx
      exact subset_convexHull ℝ _ ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact convexHull_min hsub hpre hx
  · refine convexHull_min ?_ (p22w5_convex_image F t (convex_convexHull ℝ s))
    exact Set.image_mono (subset_convexHull ℝ s)


/-! ### 4. Planar (`ℂ`) drop of a plane polyhedron -/

private theorem p22w5_dot2_one (z : ℂ) : dot2 1 z = z.re := by simp [dot2]

private theorem p22w5_dot2_neg_one (z : ℂ) : dot2 (-1) z = -z.re := by simp [dot2]

/-- First two coordinates of a `V3` vector (a planar normal). -/
private def p22w5_rho (a : V3) : ℂ :=
  Complex.mk ((a : Fin 3 → ℝ) 0) ((a : Fin 3 → ℝ) 1)

private theorem p22w5_dot_pad (a : V3) (z : ℂ) :
    a ⬝ᵥ pad2d3dP22 z = dot2 (p22w5_rho a) z := by
  simp only [dot2, p22w5_rho, pad2d3dP22, WithLp.ofLp_toLp, dotProduct, Fin.sum_univ_three,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Complex.add_re, Complex.add_im, zero_mul, add_zero,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero]
  ring

private theorem p22w5_rho_zero_iff (a : V3) :
    p22w5_rho a = 0 ↔ (a : Fin 3 → ℝ) 0 = 0 ∧ (a : Fin 3 → ℝ) 1 = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simpa [p22w5_rho] using ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact Complex.ext (by simpa [p22w5_rho] using h1) (by simpa [p22w5_rho] using h2)

private theorem p22w5_dropout_inj_plane :
    ∀ u v : V3, (u : Fin 3 → ℝ) 2 = 0 → (v : Fin 3 → ℝ) 2 = 0 →
      dropout3P22 u = dropout3P22 v → u = v := by
  intro u v hu hv h
  rw [← pad2d3d_dropout u hu, ← pad2d3d_dropout v hv, h]

/-- `dropout3P22` commutes with `sInter` on the `z = 0` plane. -/
private theorem p22w5_dropout_sInter (Fam : Set (Set V3)) :
    dropout3P22 '' (⋂₀ Fam ∩ {u : V3 | (u : Fin 3 → ℝ) 2 = 0})
      = ⋂₀ ((fun h => dropout3P22 '' (h ∩ {u : V3 | (u : Fin 3 → ℝ) 2 = 0})) '' Fam) := by
  ext z
  constructor
  · rintro ⟨u, ⟨hu, hu2⟩, rfl⟩
    exact Set.mem_sInter.2 (fun g hg => by
      obtain ⟨h, hh, rfl⟩ := hg
      exact ⟨u, ⟨Set.mem_sInter.1 hu h hh, hu2⟩, rfl⟩)
  · intro hz
    have hmem : ∀ h ∈ Fam, ∃ u, u ∈ h ∧ (u : Fin 3 → ℝ) 2 = 0 ∧ dropout3P22 u = z := by
      intro h hh
      have h1 := Set.mem_sInter.1 hz _ ⟨h, hh, rfl⟩
      obtain ⟨u, ⟨hu, hu2⟩, huz⟩ := h1
      exact ⟨u, hu, hu2, huz⟩
    by_cases hF : Fam = ∅
    · subst hF
      simp only [Set.image_empty, Set.sInter_empty, Set.univ_inter, Set.mem_univ, iff_true]
      refine ⟨pad2d3dP22 z, ?_, dropout_pad2d3d z⟩
      simp [pad2d3dP22, WithLp.ofLp_toLp]
    · obtain ⟨h0, hh0⟩ := Set.nonempty_iff_ne_empty.mpr hF
      obtain ⟨u0, -, hu0_2, hu0z⟩ := hmem h0 hh0
      refine ⟨u0, ⟨?_, hu0_2⟩, hu0z⟩
      refine Set.mem_sInter.2 (fun h hh => ?_)
      obtain ⟨u, hu, hu2, huz⟩ := hmem h hh
      have huu : u = u0 := p22w5_dropout_inj_plane u u0 hu2 hu0_2 (huz.trans hu0z.symm)
      rwa [huu] at hu

/-- A `V3` polyhedron lying in the `z = 0` plane projects to a `ℂ` polyhedron. -/
private theorem p22w5_polyhedronC_of_polyhedron_plane {P : Set V3}
    (hz : ∀ u ∈ P, (u : Fin 3 → ℝ) 2 = 0) (hP : polyhedron P) :
    polyhedronC (dropout3P22 '' P) := by
  classical
  obtain ⟨Fam, hfin, hPeq, hhalf⟩ := hP
  have hex : ∀ h ∈ Fam, ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b} := hhalf
  set aF : Set V3 → V3 := fun h =>
    if hh : ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}
    then Classical.choose hh else 0 with haF
  set bF : Set V3 → ℝ := fun h =>
    if hh : ∃ a : V3, ∃ b : ℝ, a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}
    then Classical.choose (Classical.choose_spec hh) else 0 with hbF
  have hspec : ∀ h ∈ Fam, aF h ≠ 0 ∧ h = {x : V3 | aF h ⬝ᵥ x ≤ bF h} := by
    intro h hh
    have h1 : aF h = Classical.choose (hex h hh) := by rw [haF]; exact dif_pos (hex h hh)
    have h2 : bF h = Classical.choose (Classical.choose_spec (hex h hh)) := by
      rw [hbF]; exact dif_pos (hex h hh)
    have h3 := Classical.choose_spec (Classical.choose_spec (hex h hh))
    rw [h1, h2]
    exact h3
  -- the projected halfspaces
  have hhalfproj : ∀ h ∈ Fam, dropout3P22 '' (h ∩ {u : V3 | (u : Fin 3 → ℝ) 2 = 0})
      = {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h} := by
    intro h hh
    obtain ⟨-, hheq⟩ := hspec h hh
    have key : ∀ S : Set V3, S = {x : V3 | aF h ⬝ᵥ x ≤ bF h} →
        dropout3P22 '' (S ∩ {u : V3 | (u : Fin 3 → ℝ) 2 = 0})
          = {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h} := by
      intro S hS
      rw [hS]
      ext z
      constructor
      · rintro ⟨u, ⟨hu, hu2⟩, rfl⟩
        show dot2 (p22w5_rho (aF h)) (dropout3P22 u) ≤ bF h
        rw [← p22w5_dot_pad (aF h) (dropout3P22 u), pad2d3d_dropout u hu2]
        exact hu
      · intro hzz
        refine ⟨pad2d3dP22 z, ⟨?_, ?_⟩, dropout_pad2d3d z⟩
        · show (aF h).ofLp ⬝ᵥ (pad2d3dP22 z).ofLp ≤ bF h
          rw [p22w5_dot_pad]
          exact hzz
        · simp [pad2d3dP22, WithLp.ofLp_toLp]
    exact key h hheq
  have hdrop : dropout3P22 '' P
      = ⋂₀ ((fun h => {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h}) '' Fam) := by
    have hsub : (⋂₀ Fam) ⊆ {u : V3 | (u : Fin 3 → ℝ) 2 = 0} := by
      intro u hu
      exact hz u (by rw [hPeq]; exact hu)
    have h1 : dropout3P22 '' P = dropout3P22 '' (⋂₀ Fam ∩ {u : V3 | (u : Fin 3 → ℝ) 2 = 0}) := by
      rw [hPeq, Set.inter_eq_left.2 hsub]
    rw [h1, p22w5_dropout_sInter]
    have himg : (fun h => dropout3P22 '' (h ∩ {u : V3 | (u : Fin 3 → ℝ) 2 = 0})) '' Fam
        = (fun h => {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h}) '' Fam := by
      ext g
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, (hhalfproj h hh).symm⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, hhalfproj h hh⟩
    rw [himg]
  set A : Set ℂ := {z : ℂ | dot2 1 z ≤ 0} with hA
  set B : Set ℂ := {z : ℂ | dot2 (-1) z ≤ -1} with hB
  have hAB : ⋂₀ ({A, B} : Set (Set ℂ)) = ∅ := by
    rw [Set.sInter_pair, hA, hB]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.notMem_empty, iff_false, not_and]
    intro h1 h2
    rw [p22w5_dot2_one] at h1
    rw [p22w5_dot2_neg_one] at h2
    linarith
  set D : Set (Set V3) := {h ∈ Fam | p22w5_rho (aF h) = 0} with hD
  set E : Set (Set V3) := Fam \ D with hE
  have hEfam : E ⊆ Fam := Set.sdiff_subset
  by_cases hemp : ∃ h ∈ D, bF h < 0
  · obtain ⟨h0, hh0D, hb0⟩ := hemp
    have hh0Fam : h0 ∈ Fam := hh0D.1
    have hsub : dropout3P22 '' P ⊆ {z : ℂ | dot2 (p22w5_rho (aF h0)) z ≤ bF h0} := by
      rw [hdrop]
      exact Set.sInter_subset_of_mem ⟨h0, hh0Fam, rfl⟩
    have hemp' : {z : ℂ | dot2 (p22w5_rho (aF h0)) z ≤ bF h0} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      have hdeg : p22w5_rho (aF h0) = 0 := hh0D.2
      rw [hdeg]
      simp only [dot2, zero_mul, Complex.zero_re]
      linarith
    have hPemp : dropout3P22 '' P = ∅ := by
      rw [hemp'] at hsub
      exact Set.subset_empty_iff.mp hsub
    refine ⟨({A, B} : Set (Set ℂ)), Set.toFinite _, ?_, ?_⟩
    · rw [hPemp, hAB]
    · intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact ⟨1, 0, one_ne_zero, rfl⟩
      · exact ⟨-1, -1, neg_ne_zero.mpr one_ne_zero, rfl⟩
  · push Not at hemp
    have hDuniv : ∀ h ∈ D, {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h} = univ := by
      intro h hhD
      have hdeg : p22w5_rho (aF h) = 0 := hhD.2
      have hb : 0 ≤ bF h := hemp h hhD
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, hdeg, dot2, zero_mul,
        Complex.zero_re]
      exact hb
    have hfam : Fam = D ∪ E := by
      rw [hE]
      ext h
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_setOf_eq]
      constructor
      · intro hh
        by_cases hD : h ∈ Fam ∧ p22w5_rho (aF h) = 0
        · exact Or.inl hD
        · exact Or.inr ⟨hh, hD⟩
      · rintro (hD | hE')
        · exact hD.1
        · exact hE'.1
    have hsplit : ⋂₀ ((fun h => {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h}) '' Fam)
        = ⋂₀ ((fun h => {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h}) '' E) := by
      conv_lhs => rw [hfam, Set.image_union]
      rw [Set.sInter_union]
      have huniv : ⋂₀ ((fun h => {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h}) '' D) = univ := by
        refine Set.sInter_eq_univ.2 ?_
        rintro g ⟨h, hhD, rfl⟩
        exact hDuniv h hhD
      rw [huniv, Set.univ_inter]
    refine ⟨(fun h => {z : ℂ | dot2 (p22w5_rho (aF h)) z ≤ bF h}) '' E,
      hfin.subset hEfam |>.image _, ?_, ?_⟩
    · rw [hdrop, hsplit]
    · rintro g ⟨h, hhE, rfl⟩
      refine ⟨p22w5_rho (aF h), bF h, ?_, rfl⟩
      intro hzero
      exact hhE.2 ⟨hEfam hhE, hzero⟩


/-! ### 5. `azim` ↔ `holArg` bridge -/

/-- The value of `holArg` on a positive multiple of a unit ray. -/
private theorem p22w5_holArg_pos_mul_exp (r θ : ℝ) (hr : 0 < r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 2 * Real.pi) :
    holArg ((r : ℂ) * Complex.exp (θ * Complex.I)) = θ := by
  set z : ℂ := (r : ℂ) * Complex.exp (↑θ * Complex.I) with hzdef
  have hzne : z ≠ 0 := by
    rw [hzdef]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hnorm : ‖z‖ = r := by
    rw [hzdef, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    have h0 : (↑θ * Complex.I).re = 0 := by simp
    rw [h0, Real.exp_zero, mul_one]
  have hzrep : z = (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
    rw [hzdef, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcs := p22_holArg_cos_sin z hzne
  rw [hnorm, Complex.real_smul] at hcs
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have key : (Real.cos (holArg z) + Complex.I * Real.sin (holArg z))
      = (Real.cos θ + Real.sin θ * Complex.I) := by
    refine mul_left_cancel₀ hrc ?_
    rw [hcs, hzrep]
  have hcos : Real.cos (holArg z) = Real.cos θ := by
    have h := congrArg Complex.re key
    simpa [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      Complex.cos_ofReal_re] using h
  have hsin : Real.sin (holArg z) = Real.sin θ := by
    have h := congrArg Complex.im key
    simpa [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, mul_one, zero_add, add_zero,
      Complex.sin_ofReal_re] using h
  exact p22_cos_sin_eq (holArg z) θ (p22_holArg_nonneg z) (p22_holArg_lt_two_pi z)
    hθ0 hθ1 hcos hsin

/-- `azim` equals the `holArg` of the planar ratio in a frame aligned with the axis. -/
private theorem p22w5_azim_eq_holArg {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3)
    {v w y1 y2 : V3} (hax : w - v = dist w v • e3) (hwv : w ≠ v)
    (h1 : zOf e1 e2 (y1 - v) ≠ 0) (h2 : zOf e1 e2 (y2 - v) ≠ 0) :
    azim v w y1 y2 = holArg (zOf e1 e2 (y2 - v) / zOf e1 e2 (y1 - v)) := by
  have hnc1 : ¬ Collinear3 v w y1 := (zOf_ne_zero_iff h hax hwv y1).mp h1
  have hnc2 : ¬ Collinear3 v w y2 := (zOf_ne_zero_iff h hax hwv y2).mp h2
  obtain ⟨haz0, haz1, h1c, h2c, hspec⟩ := azim_master v w y1 y2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hspec e1 e2 e3 h hax hwv
  have hpos1 : 0 < r1 := hr1 hnc1
  have hpos2 : 0 < r2 := hr2 hnc2
  have hz1 : zOf e1 e2 (y1 - v) = (r1 : ℂ) * Complex.exp (↑ψ * Complex.I) :=
    zOf_of_rep h hax rep1
  have hz2 : zOf e1 e2 (y2 - v)
      = (r2 : ℂ) * Complex.exp (↑(ψ + azim v w y1 y2) * Complex.I) :=
    zOf_of_rep h hax rep2
  have hratio : zOf e1 e2 (y2 - v) / zOf e1 e2 (y1 - v)
      = (r2 / r1 : ℝ) * Complex.exp (↑(azim v w y1 y2) * Complex.I) := by
    have hE : Complex.exp (↑(ψ + azim v w y1 y2) * Complex.I)
        = Complex.exp (↑ψ * Complex.I) * Complex.exp (↑(azim v w y1 y2) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hr1c : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos1.ne'
    have hEc : Complex.exp (↑ψ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hcast : (r2 : ℂ) = (r1 : ℂ) * ((r2 / r1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ r2 hpos1.ne']
    rw [hz2, hz1, hE, div_eq_iff (mul_ne_zero hr1c hEc), hcast]
    ring
  rw [hratio]
  exact (p22w5_holArg_pos_mul_exp (r2 / r1) (azim v w y1 y2) (div_pos hpos2 hpos1)
    haz0 haz1).symm

/-- `azim` ↔ `holArg` on the frame's planar projection `dropout (G ·)`. -/
private theorem p22w5_azim_eq_holArg_dropout {e1 e2 e3 : V3}
    (h : Orthonormal3 e1 e2 e3) {u0 u1 : V3}
    (hax : u1 - u0 = dist u1 u0 • e3) (hu : u1 ≠ u0) {y1 y2 : V3}
    (h1 : dropout3P22 (p22w5_aff (p22w5_F h) (-(p22w5_F h u0)) y1) ≠ 0)
    (h2 : dropout3P22 (p22w5_aff (p22w5_F h) (-(p22w5_F h u0)) y2) ≠ 0) :
    azim u0 u1 y1 y2
      = holArg (dropout3P22 (p22w5_aff (p22w5_F h) (-(p22w5_F h u0)) y2)
          / dropout3P22 (p22w5_aff (p22w5_F h) (-(p22w5_F h u0)) y1)) := by
  have hdrop : ∀ y : V3, p22w5_aff (p22w5_F h) (-(p22w5_F h u0)) y
      = p22w5_F h (y - u0) := by
    intro y
    rw [p22w5_aff, map_sub]
    abel
  have hz : ∀ y : V3, dropout3P22 (p22w5_aff (p22w5_F h) (-(p22w5_F h u0)) y)
      = zOf e1 e2 (y - u0) := by
    intro y
    rw [hdrop y, p22w5_dropout_F]
  rw [hz y1] at h1
  rw [hz y2] at h2
  rw [hz y1, hz y2]
  exact p22w5_azim_eq_holArg h hax hu h1 h2


/-! ### 6. Radial transfer lemmas (ball / norm) -/

private theorem p22w5_aff_dist (F : V3 ≃ₗᵢ[ℝ] V3) (t x y : V3) :
    dist (p22w5_aff F t x) (p22w5_aff F t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : p22w5_aff F t x - p22w5_aff F t y = F (x - y) := by
    simp only [p22w5_aff, map_sub]; abel
  rw [h, LinearIsometryEquiv.norm_map]

private theorem p22w5_aff_anchor (F : V3 ≃ₗᵢ[ℝ] V3) (u0 : V3) :
    p22w5_aff F (-(F u0)) u0 = 0 := by
  rw [p22w5_aff]; abel

private theorem p22w5_dot2_selfC (w : ℂ) : dot2 w w = ‖w‖ ^ 2 := by
  rw [dot2_expand, Complex.sq_norm, Complex.normSq_apply]

private theorem p22w5_norm_pad (z : ℂ) : ‖pad2d3dP22 z‖ = ‖z‖ := by
  have h1 : ‖pad2d3dP22 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Kepler.Geom.norm_sq_eq_dot, pad2d3d_dot_v, p22w5_dot2_selfC]
  nlinarith [norm_nonneg (pad2d3dP22 z), norm_nonneg z]

/-- A non-apex point of the plane has nonzero planar coordinate. -/
private theorem p22w5_zOf_ne_zero_of_plane {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3)
    {u0 u1 u2 : V3} (hax : u1 - u0 = dist u1 u0 • e3) (hu : u1 ≠ u0)
    (hu2 : u2 ≠ u0) (hA : (u2 - u0) ⬝ᵥ (u1 - u0) = 0) :
    zOf e1 e2 (u2 - u0) ≠ 0 := by
  have hd : dist u1 u0 ≠ 0 := dist_ne_zero.mpr hu
  have h3 : (u2 - u0) ⬝ᵥ e3 = 0 := by
    have h1 : (u2 - u0).ofLp ⬝ᵥ (dist u1 u0 • e3).ofLp = 0 := by
      rw [show (dist u1 u0 • e3 : V3) = (u1 - u0) from hax.symm]
      exact hA
    rw [WithLp.ofLp_smul, dotProduct_smul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hd
  intro hz
  have hre : (u2 - u0) ⬝ᵥ e1 = 0 := by
    have h1 := congrArg Complex.re hz
    simpa [zOf] using h1
  have him : (u2 - u0) ⬝ᵥ e2 = 0 := by
    have h1 := congrArg Complex.im hz
    simpa [zOf] using h1
  have hexp := on3_expand h (u2 - u0)
  rw [hre, him, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hexp
  exact hu2 (sub_eq_zero.mp hexp)

/-! ### 7. Radius normalization: positive real scaling of a `ℂ` set

`EUSOTYP_simple` is stated with `r n : ℕ` (HOL has `&0 < r` with `r` real), while
`EUSOTYP_general` uses `r : ℝ`; the reduction therefore needs a scaling layer
normalising the planar radius.  The transfer lemmas are stated for a complex
multiplier `d` (the real case is the instantiation `d = (c : ℂ)` with `c > 0`,
where the halfspace normal is preserved). -/

private noncomputable def p22w5_scaleLin (d : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := d * z
  map_add' x y := by simp [mul_add]
  map_smul' r x := by
    show d * ((r : ℂ) * x) = (r : ℂ) * (d * x)
    ring

private noncomputable def p22w5_scaleEquiv (d : ℂ) (hd : d ≠ 0) : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := d * z
  invFun z := d⁻¹ * z
  left_inv z := by
    show d⁻¹ * (d * z) = z
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  right_inv z := by
    show d * (d⁻¹ * z) = z
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  map_add' x y := by simp [mul_add]
  map_smul' r x := by
    show d * ((r : ℂ) * x) = (r : ℂ) * (d * x)
    ring

private theorem p22w5_mul_dot2C (a z : ℂ) (c : ℝ) :
    dot2 a ((c : ℂ) * z) = c * dot2 a z := by
  rw [dot2_expand, dot2_expand]
  have h1 : ((c : ℂ) * z).re = c * z.re := by simp
  have h2 : ((c : ℂ) * z).im = c * z.im := by simp
  rw [h1, h2]
  ring

private theorem p22w5_image_sInter_inj {g : ℂ → ℂ} (hinj : Function.Injective g)
    (hsurj : Function.Surjective g) (S : Set (Set ℂ)) :
    g '' (⋂₀ S) = ⋂₀ ((fun h => g '' h) '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Set.mem_sInter.2 (fun t ht => by
      obtain ⟨h, hh, rfl⟩ := ht
      exact ⟨x, Set.mem_sInter.1 hx h hh, rfl⟩)
  · intro hy
    have hmem : ∀ h ∈ S, ∃ x, x ∈ h ∧ g x = y := by
      intro h hh
      have h1 := Set.mem_sInter.1 hy (g '' h) ⟨h, hh, rfl⟩
      obtain ⟨x, hx, hxy⟩ := h1
      exact ⟨x, hx, hxy⟩
    by_cases hS : S = ∅
    · subst hS
      simp only [Set.image_empty, Set.sInter_empty, Set.mem_univ, iff_true]
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, Set.mem_univ x, hx⟩
    · obtain ⟨h0, hh0⟩ := Set.nonempty_iff_ne_empty.mpr hS
      obtain ⟨x0, -, hx0y⟩ := hmem h0 hh0
      refine ⟨x0, ?_, hx0y⟩
      refine Set.mem_sInter.2 (fun h hh => ?_)
      obtain ⟨x, hx, hxy⟩ := hmem h hh
      have hxeq : x = x0 := hinj (hxy.trans hx0y.symm)
      rwa [hxeq] at hx

private theorem p22w5_convex_mul_imageC (d : ℂ) {s : Set ℂ} (hs : Convex ℝ s) :
    Convex ℝ ((fun z => d * z) '' s) := by
  have h1 : Convex ℝ ((p22w5_scaleLin d) '' s) := hs.linear_image (p22w5_scaleLin d)
  simpa [p22w5_scaleLin] using h1

private theorem p22w5_image_openSegment_mulC (d : ℂ) (a b : ℂ) :
    (fun z => d * z) '' openSegment ℝ a b = openSegment ℝ (d * a) (d * b) :=
  image_openSegment ℝ ((p22w5_scaleLin d).toAffineMap) a b

private theorem p22w5_faceOfC_mulC (d : ℂ) (hd : d ≠ 0) {t s : Set ℂ} (h : faceOfC t s) :
    faceOfC ((fun z => d * z) '' t) ((fun z => d * z) '' s) := by
  refine ⟨Set.image_mono h.1, p22w5_convex_mul_imageC d h.2.1, ?_⟩
  intro a b x ha hb hx hseg
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨x', hx', rfl⟩ := hx
  rw [← p22w5_image_openSegment_mulC] at hseg
  obtain ⟨y, hy, hxy⟩ := hseg
  have hyx : y = x' := by
    have h1 := congrArg (fun w => d⁻¹ * w) hxy
    simp only [← mul_assoc, inv_mul_cancel₀ hd, one_mul] at h1
    exact h1
  rw [hyx] at hy
  obtain ⟨ha'c, hb'c⟩ := h.2.2 a' b' x' ha' hb' hx' hy
  exact ⟨⟨a', ha'c, rfl⟩, ⟨b', hb'c, rfl⟩⟩

private theorem p22w5_affDimC_mulC (d : ℂ) (hd : d ≠ 0) (s : Set ℂ) :
    affDimC ((fun z => d * z) '' s) = affDimC s := by
  simp only [affDimC]
  by_cases hse : s = ∅
  · subst hse; simp
  · have hne : (fun z => d * z) '' s ≠ ∅ := fun hcc => hse (Set.image_eq_empty.mp hcc)
    rw [if_neg hne, if_neg hse]
    have hmap := AffineMap.map_vectorSpan (f := (p22w5_scaleLin d).toAffineMap) (s := s)
    have himg : (⇑((p22w5_scaleLin d).toAffineMap) : ℂ → ℂ) = fun z => d * z := rfl
    rw [himg] at hmap
    rw [← hmap]
    exact congrArg ((↑) : ℕ → ℤ)
      (LinearEquiv.finrank_map_eq (p22w5_scaleEquiv d hd) (vectorSpan ℝ s))

private theorem p22w5_mulC_inv_comp (d e : ℂ) (hde : e * d = 1) :
    (fun z => e * z) ∘ (fun z => d * z) = id := by
  funext z
  rw [Function.comp_apply]
  show e * (d * z) = z
  rw [← mul_assoc, hde, one_mul]

private theorem p22w5_mulC_comp_inv (d e : ℂ) (hde : d * e = 1) :
    (fun z => d * z) ∘ (fun z => e * z) = id := by
  funext z
  rw [Function.comp_apply]
  show d * (e * z) = z
  rw [← mul_assoc, hde, one_mul]

private theorem p22w5_image_mulC_inv (d e : ℂ) (hde : e * d = 1) (s : Set ℂ) :
    (fun z => e * z) '' ((fun z => d * z) '' s) = s := by
  rw [← Set.image_comp, p22w5_mulC_inv_comp d e hde, Set.image_id]

private theorem p22w5_image_mulC_fwd (d e : ℂ) (hde : d * e = 1) (s : Set ℂ) :
    (fun z => d * z) '' ((fun z => e * z) '' s) = s := by
  rw [← Set.image_comp, p22w5_mulC_comp_inv d e hde, Set.image_id]

private theorem p22w5_facetOfC_mulC (d e : ℂ) (hd : d ≠ 0) (hde : e * d = 1) {f P : Set ℂ} :
    facetOfC ((fun z => d * z) '' f) ((fun z => d * z) '' P) ↔ facetOfC f P := by
  have he : e ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hde
    exact zero_ne_one hde
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h1 := p22w5_faceOfC_mulC e he h.1
      rwa [p22w5_image_mulC_inv d e hde, p22w5_image_mulC_inv d e hde] at h1
    · intro hf
      exact h.2.1 (by rw [hf, Set.image_empty])
    · rw [← p22w5_affDimC_mulC d hd f, ← p22w5_affDimC_mulC d hd P]
      exact h.2.2
  · intro h
    refine ⟨p22w5_faceOfC_mulC d hd h.1, ?_, ?_⟩
    · intro hf
      exact h.2.1 (Set.image_eq_empty.mp hf)
    · rw [p22w5_affDimC_mulC d hd, p22w5_affDimC_mulC d hd]
      exact h.2.2

private theorem p22w5_mulC_injective (d : ℂ) (hd : d ≠ 0) :
    Function.Injective (fun z : ℂ => d * z) := by
  intro a b hab
  have h1 := congrArg (fun w => d⁻¹ * w) hab
  simp only [← mul_assoc, inv_mul_cancel₀ hd, one_mul] at h1
  exact h1

private theorem p22w5_mulC_surjective (d : ℂ) (hd : d ≠ 0) :
    Function.Surjective (fun z : ℂ => d * z) := by
  intro y
  refine ⟨d⁻¹ * y, ?_⟩
  show d * (d⁻¹ * y) = y
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

private theorem p22w5_polyhedronC_scale (c : ℝ) (hc : 0 < c) {P : Set ℂ}
    (hP : polyhedronC P) : polyhedronC ((fun z => (c : ℂ) * z) '' P) := by
  obtain ⟨Fam, hfin, hPeq, hhalf⟩ := hP
  have hcne : c ≠ 0 := hc.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
  refine ⟨(fun h => (fun z => (c : ℂ) * z) '' h) '' Fam, hfin.image _, ?_, ?_⟩
  · rw [hPeq]
    exact p22w5_image_sInter_inj (p22w5_mulC_injective (c : ℂ) hcC)
      (p22w5_mulC_surjective (c : ℂ) hcC) Fam
  · rintro g ⟨h, hh, rfl⟩
    obtain ⟨a, b, ha, hheq⟩ := hhalf h hh
    refine ⟨a, c * b, ha, ?_⟩
    rw [hheq]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show dot2 a ((c : ℂ) * z) ≤ c * b
      rw [p22w5_mul_dot2C]
      exact mul_le_mul_of_nonneg_left hz hc.le
    · intro hw
      refine ⟨(c : ℂ)⁻¹ * w, ?_, ?_⟩
      · show dot2 a ((c : ℂ)⁻¹ * w) ≤ b
        rw [show (c : ℂ)⁻¹ = ((c⁻¹ : ℝ) : ℂ) from (Complex.ofReal_inv c).symm]
        rw [p22w5_mul_dot2C]
        have h1 : c⁻¹ * (c * b) = b := by
          rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
        rw [← h1]
        exact mul_le_mul_of_nonneg_left hw (le_of_lt (inv_pos.mpr hc))
      · show (c : ℂ) * ((c : ℂ)⁻¹ * w) = w
        rw [← mul_assoc, mul_inv_cancel₀ hcC, one_mul]

private theorem p22w5_facet_ncardC_scale (c : ℝ) (hc : 0 < c) {P : Set ℂ} {n : ℕ}
    (hn : ({f : Set ℂ | facetOfC f P}).Finite ∧ ({f : Set ℂ | facetOfC f P}).ncard = n) :
    ({f : Set ℂ | facetOfC f ((fun z => (c : ℂ) * z) '' P)}).Finite ∧
      ({f : Set ℂ | facetOfC f ((fun z => (c : ℂ) * z) '' P)}).ncard = n := by
  have hcne : c ≠ 0 := hc.ne'
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcne
  have hde : (c : ℂ)⁻¹ * (c : ℂ) = 1 := inv_mul_cancel₀ hcC
  have hseteq : {g : Set ℂ | facetOfC g ((fun z => (c : ℂ) * z) '' P)}
      = (fun f => (fun z => (c : ℂ) * z) '' f) '' {f : Set ℂ | facetOfC f P} := by
    ext g
    constructor
    · intro hg
      refine ⟨(fun z => (c : ℂ)⁻¹ * z) '' g, ?_, ?_⟩
      · simp only [Set.mem_setOf_eq]
        refine (p22w5_facetOfC_mulC (c : ℂ) ((c : ℂ)⁻¹) hcC hde
          (f := (fun z => (c : ℂ)⁻¹ * z) '' g) (P := P)).1 ?_
        rwa [p22w5_image_mulC_fwd (c : ℂ) ((c : ℂ)⁻¹) (mul_inv_cancel₀ hcC)]
      · show (fun z => (c : ℂ) * z) '' ((fun z => (c : ℂ)⁻¹ * z) '' g) = g
        exact p22w5_image_mulC_fwd (c : ℂ) ((c : ℂ)⁻¹) (mul_inv_cancel₀ hcC) g
    · rintro ⟨f, hf, rfl⟩
      exact (p22w5_facetOfC_mulC (c : ℂ) ((c : ℂ)⁻¹) hcC hde).2 hf
  refine ⟨?_, ?_⟩
  · rw [hseteq]
    exact hn.1.image _
  · rw [hseteq]
    refine (Set.InjOn.ncard_image ?_).trans hn.2
    intro f1 hf1 f2 hf2 heq
    have h1 := congrArg (fun s => (fun z => (c : ℂ)⁻¹ * z) '' s) heq
    rwa [p22w5_image_mulC_inv (c : ℂ) ((c : ℂ)⁻¹) hde,
      p22w5_image_mulC_inv (c : ℂ) ((c : ℂ)⁻¹) hde] at h1

private theorem p22w5_isBoundedC_scale (c : ℝ) (hc : 0 ≤ c) {P : Set ℂ}
    (hP : Bornology.IsBounded P) : Bornology.IsBounded ((fun z => (c : ℂ) * z) '' P) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hP
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨c * R, ?_⟩
  rintro w ⟨z, hz, rfl⟩
  have hz' : ‖z‖ ≤ R := by
    have h := hR hz
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hz' hc

/-! ### PA22 w6 assembly kit: bookkeeping for the `EUSOTYP_general` reduction

Glue between the w5 affine-transfer kit and the planar `ℂ` statement
`EUSOTYP_simple` (as consumed by `EUSOTYP_general`): the centred frame map
`x ↦ F x - F u0`, its planar inverse `H z = F⁻¹ (pad z) + u0`, injectivity of
`zOf e1 e2` on the plane orthogonal to `e3`, and the real-scaling identity for
the first `dot2` argument.  All items are `private`, `p22w6_` prefix. -/

/-- The centred frame map as a difference: `p22w5_aff F (-(F u0)) x = F (x - u0)`. -/
private theorem p22w6_aff_apply (F : V3 ≃ₗᵢ[ℝ] V3) (u0 x : V3) :
    p22w5_aff F (-(F u0)) x = F (x - u0) := by
  rw [p22w5_aff, map_sub]
  abel

/-- The second frame coordinate is the `e3` dot product. -/
private theorem p22w6_second_eq_dot {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (x : V3) :
    (p22w5_F h x : Fin 3 → ℝ) 2 = x ⬝ᵥ e3 := by
  rw [p22w5_F_apply_apply]
  simp

/-- `zOf e1 e2` of the inverse plane embedding of `z` is `z`. -/
private theorem p22w6_zOf_F_symm_pad {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (z : ℂ) :
    zOf e1 e2 ((p22w5_F h).symm (pad2d3dP22 z)) = z := by
  have h1 : p22w5_F h ((p22w5_F h).symm (pad2d3dP22 z)) = pad2d3dP22 z :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have h2 : dropout3P22 (p22w5_F h ((p22w5_F h).symm (pad2d3dP22 z))) = z := by
    rw [h1, dropout_pad2d3d]
  rwa [p22w5_dropout_F] at h2

/-- The inverse plane embedding lands in the plane orthogonal to `e3`. -/
private theorem p22w6_dot_F_symm_pad_e3 {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) (z : ℂ) :
    ((p22w5_F h).symm (pad2d3dP22 z)) ⬝ᵥ e3 = 0 := by
  have hFe3 : p22w5_F h e3 = p22w5_ez 2 := by simpa using p22w5_F_e h 2
  have hrho : p22w5_rho (p22w5_ez 2) = 0 := by
    refine Complex.ext ?_ ?_
    · simp [p22w5_rho, p22w5_ez]
    · simp [p22w5_rho, p22w5_ez]
  have hz : (pad2d3dP22 z) ⬝ᵥ p22w5_ez 2 = 0 := by
    rw [dotProduct_comm, p22w5_dot_pad, hrho]
    simp [dot2]
  calc ((p22w5_F h).symm (pad2d3dP22 z)) ⬝ᵥ e3
      = e3 ⬝ᵥ ((p22w5_F h).symm (pad2d3dP22 z)) := dotProduct_comm _ _
    _ = (p22w5_F h e3) ⬝ᵥ (pad2d3dP22 z) := p22w5_dot_symm (p22w5_F h) e3 (pad2d3dP22 z)
    _ = (pad2d3dP22 z) ⬝ᵥ p22w5_ez 2 := by rw [hFe3, dotProduct_comm]
    _ = 0 := hz

/-- `zOf e1 e2` is injective on the plane orthogonal to `e3`. -/
private theorem p22w6_zOf_inj {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) {x y : V3}
    (hx : x ⬝ᵥ e3 = 0) (hy : y ⬝ᵥ e3 = 0) (hxy : zOf e1 e2 x = zOf e1 e2 y) : x = y := by
  have h1 : x ⬝ᵥ e1 = y ⬝ᵥ e1 := by
    have hc := congrArg Complex.re hxy
    simpa [zOf] using hc
  have h2 : x ⬝ᵥ e2 = y ⬝ᵥ e2 := by
    have hc := congrArg Complex.im hxy
    simpa [zOf] using hc
  have h3 : (x - y) ⬝ᵥ e1 = 0 := by
    rw [WithLp.ofLp_sub, sub_dotProduct, h1, sub_self]
  have h4 : (x - y) ⬝ᵥ e2 = 0 := by
    rw [WithLp.ofLp_sub, sub_dotProduct, h2, sub_self]
  have h5 : (x - y) ⬝ᵥ e3 = 0 := by
    rw [WithLp.ofLp_sub, sub_dotProduct, hx, hy]
    simp
  have hexp := on3_expand h (x - y)
  rw [h3, h4, h5, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hexp
  exact sub_eq_zero.mp hexp

/-- `F⁻¹ (pad (zOf e1 e2 x)) = x` for `x` in the plane orthogonal to `e3`. -/
private theorem p22w6_F_symm_pad_zOf {e1 e2 e3 : V3} (h : Orthonormal3 e1 e2 e3) {x : V3}
    (hx : x ⬝ᵥ e3 = 0) : (p22w5_F h).symm (pad2d3dP22 (zOf e1 e2 x)) = x := by
  refine p22w6_zOf_inj h (p22w6_dot_F_symm_pad_e3 h (zOf e1 e2 x)) hx ?_
  exact p22w6_zOf_F_symm_pad h (zOf e1 e2 x)

/-- Real scaling of the first argument of the planar dot product `dot2`. -/
private theorem p22w6_dot2_smul_left (a z : ℂ) (c : ℝ) :
    dot2 ((c : ℂ) * a) z = c * dot2 a z := by
  rw [dot2_expand, dot2_expand]
  have h1 : ((c : ℂ) * a).re = c * a.re := by simp
  have h2 : ((c : ℂ) * a).im = c * a.im := by simp
  rw [h1, h2]
  ring

/-- HOL `EUSOTYP_general` (counting_spheres.hl:2336). GIANT. -/
theorem EUSOTYP_general (P A : Set V3) (n : ℕ) (s : Set (Set V3)) (r : ℝ)
    (u0 u1 u2 : V3) (hP : polyhedron P) (hb : Bornology.IsBounded P) (hPA : P ⊆ A)
    (hs : s = {c : Set V3 | FacetOf c P})
    (hsize : s.Finite ∧ s.ncard = n) (hr : 0 < r) (hu2 : u2 ≠ u0) (hu1 : u1 ≠ u0)
    (hu0 : u0 ∈ P) (hu2A : u2 ∈ A)
    (hA : ∀ v : V3, v ∈ A ↔ (v - u0) ⬝ᵥ (u1 - u0) = 0)
    (hrad : ∀ p : V3, dist p u0 < r → p ∈ A → p ∈ P) :
    ∃ g h : ℕ → V3,
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → g i ∈ P ∧ dist (g i) u0 = r) ∧
      g (n + 1) = g 1 ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → h i ∈ P ∧
        ‖h i - u0‖ = r / Real.cos (azim u0 u1 (g i) (g (i + 1)) / 2)) ∧
      (∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
        azim u0 u1 u2 (g j) < azim u0 u1 u2 (g k)) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n →
        azim u0 u1 (g i) (h i) = azim u0 u1 (g i) (g (i + 1)) / 2 ∧
        azim u0 u1 (h i) (g (i + 1)) = azim u0 u1 (g i) (g (i + 1)) / 2) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n →
        (g i - u0) ⬝ᵥ (h i - g i) = 0 ∧ (g (i + 1) - u0) ⬝ᵥ (h i - g (i + 1)) = 0) ∧
      1 < n ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → g i ≠ u0) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → h i ≠ u0) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → azim u0 u1 (g i) (g (i + 1)) < Real.pi) := by
  classical
  -- ## 1. Orthonormal frame with third axis along `u1 - u0`
  obtain ⟨e1, e2, e3, hON, hax0⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hu1)
  have hax : u1 - u0 = dist u1 u0 • e3 := by rw [dist_eq_norm]; exact hax0
  have hdpos : 0 < dist u1 u0 := dist_pos.mpr hu1
  have hdne : dist u1 u0 ≠ 0 := ne_of_gt hdpos
  -- ## 2. `A` is the plane orthogonal to `e3`
  have hax' : (u1 : Fin 3 → ℝ) - (u0 : Fin 3 → ℝ) = dist u1 u0 • (e3 : Fin 3 → ℝ) := by
    have h := congrArg (fun x : V3 => (x : Fin 3 → ℝ)) hax
    simpa using h
  have hdot_e3 : ∀ v : V3, v ∈ A → (v - u0) ⬝ᵥ e3 = 0 := by
    intro v hv
    have h1 : (v - u0) ⬝ᵥ (u1 - u0) = 0 := (hA v).mp hv
    rw [hax', dotProduct_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hdne
  have hP_plane : ∀ v : V3, v ∈ P → (v - u0) ⬝ᵥ e3 = 0 :=
    fun v hv => hdot_e3 v (hPA hv)
  -- ## 3. The centred frame map `G x = F x - F u0`
  set F : V3 ≃ₗᵢ[ℝ] V3 := p22w5_F hON with hF
  set t : V3 := -(F u0) with ht
  set G : V3 → V3 := p22w5_aff F t with hG
  have hG_apply : ∀ x : V3, G x = F x - F u0 := by
    intro x
    rw [hG, ht, p22w5_aff]
    abel
  have hdrop_G : ∀ x : V3, dropout3P22 (G x) = zOf e1 e2 (x - u0) := by
    intro x
    have h1 : G x = F (x - u0) := by rw [hG_apply]; exact (map_sub F x u0).symm
    rw [h1, hF]
    exact p22w5_dropout_F hON (x - u0)
  have hG_second : ∀ v : V3, v ∈ A → (G v : Fin 3 → ℝ) 2 = 0 := by
    intro v hv
    have h1 : G v = F (v - u0) := by rw [hG_apply]; exact (map_sub F v u0).symm
    rw [h1, hF, p22w6_second_eq_dot hON (v - u0)]
    exact hdot_e3 v hv
  have hGplane : ∀ u ∈ G '' P, (u : Fin 3 → ℝ) 2 = 0 := by
    rintro u ⟨v, hv, rfl⟩
    exact hG_second v (hPA hv)
  -- ## 4. Plane projections `P'` (dropped) and `P''` (radius normalised)
  set c : ℝ := r⁻¹ with hcdef
  have hcpos : 0 < c := inv_pos.mpr hr
  have hrc : (r : ℂ) * (c : ℂ) = 1 := by
    rw [hcdef, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hr), Complex.ofReal_one]
  set P' : Set ℂ := dropout3P22 '' (G '' P) with hP'def
  set P'' : Set ℂ := (fun z => (c : ℂ) * z) '' P' with hP''def
  have hpolyG : polyhedron (G '' P) := by
    rw [hG]
    exact p22w5_polyhedron_image F t hP
  have hpolyC' : polyhedronC P' := by
    rw [hP'def]
    exact p22w5_polyhedronC_of_polyhedron_plane hGplane hpolyG
  have hpolyC'' : polyhedronC P'' := by
    rw [hP''def]
    exact p22w5_polyhedronC_scale c hcpos hpolyC'
  -- ## 5. Boundedness
  have hbG : Bornology.IsBounded (G '' P) := by
    rw [hG]
    exact p22w5_isBounded_image F t hb
  have hbP' : Bornology.IsBounded P' := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V3)).1 hbG
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨R, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    have hzu : ‖dropout3P22 u‖ = ‖u‖ := by
      rw [← p22w5_norm_pad (dropout3P22 u), pad2d3d_dropout u (hGplane u hu)]
    have huR : ‖u‖ ≤ R := by
      have h := hR hu
      rwa [Metric.mem_closedBall, dist_zero_right] at h
    rw [Metric.mem_closedBall, dist_zero_right, hzu]
    exact huR
  have hbP'' : Bornology.IsBounded P'' := by
    rw [hP''def]
    exact p22w5_isBoundedC_scale c hcpos.le hbP'
  -- ## 6. Facet families have the same cardinality
  have hsizeP : ({f : Set V3 | FacetOf f P}).Finite ∧
      ({f : Set V3 | FacetOf f P}).ncard = n := by
    rw [hs] at hsize
    exact hsize
  have hnG : ({f : Set V3 | FacetOf f (G '' P)}).Finite ∧
      ({f : Set V3 | FacetOf f (G '' P)}).ncard = n := by
    rw [hG]
    exact p22w5_facet_ncard F t hsizeP
  have hn' : ({f : Set ℂ | facetOfC f P'}).Finite ∧
      ({f : Set ℂ | facetOfC f P'}).ncard = n := by
    rw [hP'def]
    exact pad2d3d_facet (G '' P) n hpolyG hGplane hnG
  have hn'' : ({f : Set ℂ | facetOfC f P''}).Finite ∧
      ({f : Set ℂ | facetOfC f P''}).ncard = n := by
    rw [hP''def]
    exact p22w5_facet_ncardC_scale c hcpos hn'
  -- ## 7. The reference ray `u2` in planar coordinates
  set u2' : ℂ := dropout3P22 (G u2) with hu2'def
  have hu2'_ne : u2' ≠ 0 := by
    rw [hu2'def, hdrop_G]
    exact p22w5_zOf_ne_zero_of_plane hON hax hu1 hu2 ((hA u2).mp hu2A)
  set u2'' : ℂ := (c : ℂ) * u2' with hu2''def
  have hu2''_ne : u2'' ≠ 0 := by
    rw [hu2''def]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hcpos)) hu2'_ne
  have hru2'' : (r : ℂ) * u2'' = u2' := by
    rw [hu2''def, hcdef, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hr),
      Complex.ofReal_one, one_mul]
  -- ## 8. Radius hypothesis after normalisation
  have hH_axis : ∀ z : ℂ, (F.symm (pad2d3dP22 z)) ⬝ᵥ (u1 - u0) = 0 := by
    intro z
    rw [hax', dotProduct_smul, smul_eq_mul, hF, p22w6_dot_F_symm_pad_e3 hON z, mul_zero]
  have hA_H : ∀ z : ℂ, (F.symm (pad2d3dP22 z) + u0) ∈ A := by
    intro z
    rw [hA]
    have h1 : (F.symm (pad2d3dP22 z) + u0) - u0 = F.symm (pad2d3dP22 z) := by abel
    rw [h1]
    exact hH_axis z
  have hrad'' : ∀ p2 : ℂ, ‖p2‖ < 1 → p2 ∈ P'' := by
    intro p2 hp2
    have hwlt : ‖(r : ℂ) * p2‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    have hmemP : (F.symm (pad2d3dP22 ((r : ℂ) * p2)) + u0) ∈ P := by
      refine hrad _ ?_ (hA_H _)
      rw [dist_eq_norm]
      have hsub : (F.symm (pad2d3dP22 ((r : ℂ) * p2)) + u0) - u0
          = F.symm (pad2d3dP22 ((r : ℂ) * p2)) := by abel
      rw [hsub, hF, LinearIsometryEquiv.norm_map, p22w5_norm_pad]
      exact hwlt
    have hmem' : (r : ℂ) * p2 ∈ P' := by
      rw [hP'def]
      refine ⟨pad2d3dP22 ((r : ℂ) * p2), ?_, dropout_pad2d3d _⟩
      refine ⟨F.symm (pad2d3dP22 ((r : ℂ) * p2)) + u0, hmemP, ?_⟩
      rw [hG_apply, map_add, LinearIsometryEquiv.apply_symm_apply]
      module
    rw [hP''def]
    refine ⟨(r : ℂ) * p2, hmem', ?_⟩
    change (c : ℂ) * ((r : ℂ) * p2) = p2
    rw [hcdef, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hr),
      Complex.ofReal_one, one_mul]
  -- ## 9. Apply `EUSOTYP_simple` at radius `1`
  obtain ⟨g', h', hg'P, hg'cyc, hg'ord, hh'P, hh'ang, hh'dot, hn1, hg'nz, hh'nz, hg'lt⟩ :=
    EUSOTYP_simple P'' {f : Set ℂ | facetOfC f P''} 1 n u2'' hpolyC'' hbP'' rfl hn''
      (by norm_num) hu2''_ne (by simpa using hrad'')
  -- ## 10. The planar inverse `H` and the round trip identities
  set H : ℂ → V3 := fun z => F.symm (pad2d3dP22 z) + u0 with hHdef
  have hGH : ∀ z : ℂ, G (H z) = pad2d3dP22 z := by
    intro z
    rw [hHdef, hG_apply, map_add, LinearIsometryEquiv.apply_symm_apply]
    module
  have hHG : ∀ v : V3, v ∈ A → H (dropout3P22 (G v)) = v := by
    intro v hv
    rw [hHdef, hF, hdrop_G v]
    simp only []
    rw [p22w6_F_symm_pad_zOf hON (hdot_e3 v hv)]
    module
  have hH_sub : ∀ z : ℂ, H z - u0 = F.symm (pad2d3dP22 z) := by
    intro z
    rw [hHdef]
    module
  have hHP : ∀ z : ℂ, z ∈ P' → H z ∈ P := by
    intro z hz
    rw [hP'def] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨v, hv, rfl⟩ := hu
    rw [hHG v (hPA hv)]
    exact hv
  have hscale_mem : ∀ z : ℂ, z ∈ P'' → (r : ℂ) * z ∈ P' := by
    intro z hz
    rw [hP''def] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [← mul_assoc, hrc, one_mul]
  have hu2_H : H ((r : ℂ) * u2'') = u2 := by
    rw [hru2'', hu2'def]
    exact hHG u2 hu2A
  -- ## 11. The `azim` ↔ `holArg` bridge on the scaled points
  have haz : ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      azim u0 u1 (H ((r : ℂ) * a)) (H ((r : ℂ) * b)) = holArg (b / a) := by
    intro a b ha hb
    have h1 : dropout3P22 (p22w5_aff F t (H ((r : ℂ) * a))) ≠ 0 := by
      rw [← hG, hGH, dropout_pad2d3d]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) ha
    have h2 : dropout3P22 (p22w5_aff F t (H ((r : ℂ) * b))) ≠ 0 := by
      rw [← hG, hGH, dropout_pad2d3d]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) hb
    have hbr := p22w5_azim_eq_holArg_dropout hON hax hu1 h1 h2
    rw [← hF, ← ht, ← hG] at hbr
    simp only [hGH, dropout_pad2d3d] at hbr
    rw [hbr, mul_div_mul_left b a (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))]
  -- ## 12. Index bookkeeping at the wrap-around point `n + 1`
  have hg'_succ_nz : ∀ i : ℕ, i ∈ Finset.Icc 1 n → g' (i + 1) ≠ 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hlt : i + 1 ≤ n
    · exact hg'nz (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hlt⟩)
    · have hin : i = n := by omega
      rw [hin, hg'cyc]
      exact hg'nz 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
  have hcos_ne : ∀ i : ℕ, i ∈ Finset.Icc 1 n →
      Real.cos (holArg (g' (i + 1) / g' i) / 2) ≠ 0 := by
    intro i hi hc
    have hn := (hh'P i hi).2
    rw [hc] at hn
    simp only [div_zero] at hn
    exact hh'nz i hi (norm_eq_zero.mp hn)
  -- ## 13. Norm/dot/nonzero bookkeeping for the scaled points
  have hdist_g : ∀ i : ℕ, i ∈ Finset.Icc 1 n → dist (H ((r : ℂ) * g' i)) u0 = r := by
    intro i hi
    rw [dist_eq_norm, hH_sub, hF, LinearIsometryEquiv.norm_map, p22w5_norm_pad, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, (hg'P i hi).2]
    norm_num
  have hnorm_h : ∀ i : ℕ, i ∈ Finset.Icc 1 n →
      ‖H ((r : ℂ) * h' i) - u0‖
        = r / Real.cos (azim u0 u1 (H ((r : ℂ) * g' i)) (H ((r : ℂ) * g' (i + 1))) / 2) := by
    intro i hi
    have hgg := haz (g' i) (g' (i + 1)) (hg'nz i hi) (hg'_succ_nz i hi)
    rw [hH_sub, hF, LinearIsometryEquiv.norm_map, p22w5_norm_pad, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, (hh'P i hi).2, hgg]
    simp only [Nat.cast_one, one_div, div_eq_mul_inv]
    ring
  have hdot_g : ∀ i : ℕ, i ∈ Finset.Icc 1 n →
      (H ((r : ℂ) * g' i) - u0) ⬝ᵥ (H ((r : ℂ) * h' i) - H ((r : ℂ) * g' i)) = 0 := by
    intro i hi
    have hdiff : H ((r : ℂ) * h' i) - H ((r : ℂ) * g' i)
        = F.symm (pad2d3dP22 ((r : ℂ) * h' i))
          - F.symm (pad2d3dP22 ((r : ℂ) * g' i)) := by
      rw [← hH_sub, ← hH_sub]
      module
    rw [hH_sub, ← WithLp.ofLp_sub, hdiff, ← map_sub, pad2d3d_SUB, hF, p22w5_aff_dot,
      pad2d3d_dot_v, ← mul_sub, p22w5_mul_dot2C, p22w6_dot2_smul_left, (hh'dot i hi).1]
    ring
  have hdot_g' : ∀ i : ℕ, i ∈ Finset.Icc 1 n →
      (H ((r : ℂ) * g' (i + 1)) - u0)
        ⬝ᵥ (H ((r : ℂ) * h' i) - H ((r : ℂ) * g' (i + 1))) = 0 := by
    intro i hi
    have hdiff : H ((r : ℂ) * h' i) - H ((r : ℂ) * g' (i + 1))
        = F.symm (pad2d3dP22 ((r : ℂ) * h' i))
          - F.symm (pad2d3dP22 ((r : ℂ) * g' (i + 1))) := by
      rw [← hH_sub, ← hH_sub]
      module
    rw [hH_sub, ← WithLp.ofLp_sub, hdiff, ← map_sub, pad2d3d_SUB, hF, p22w5_aff_dot,
      pad2d3d_dot_v, ← mul_sub, p22w5_mul_dot2C, p22w6_dot2_smul_left, (hh'dot i hi).2]
    ring
  have hg_ne : ∀ i : ℕ, i ∈ Finset.Icc 1 n → H ((r : ℂ) * g' i) ≠ u0 := by
    intro i hi h0
    have h1 := hdist_g i hi
    rw [h0, dist_self] at h1
    linarith
  have hh_ne : ∀ i : ℕ, i ∈ Finset.Icc 1 n → H ((r : ℂ) * h' i) ≠ u0 := by
    intro i hi h0
    have h1 := hnorm_h i hi
    rw [h0, sub_self, norm_zero] at h1
    rw [haz (g' i) (g' (i + 1)) (hg'nz i hi) (hg'_succ_nz i hi)] at h1
    exact (div_ne_zero (ne_of_gt hr) (hcos_ne i hi)) h1.symm
  -- ## 14. Assembly of the ten conclusions
  refine ⟨fun i => H ((r : ℂ) * g' i), fun i => H ((r : ℂ) * h' i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨hHP _ (hscale_mem (g' i) (hg'P i hi).1), hdist_g i hi⟩
  · show H ((r : ℂ) * g' (n + 1)) = H ((r : ℂ) * g' 1)
    rw [hg'cyc]
  · intro i hi
    exact ⟨hHP _ (hscale_mem (h' i) (hh'P i hi).1), hnorm_h i hi⟩
  · intro j k hj hk hjk
    have h1 := haz u2'' (g' j) hu2''_ne (hg'nz j hj)
    have h2 := haz u2'' (g' k) hu2''_ne (hg'nz k hk)
    rw [hu2_H] at h1 h2
    rw [h1, h2]
    exact hg'ord j k hj hk hjk
  · intro i hi
    have hgg := haz (g' i) (g' (i + 1)) (hg'nz i hi) (hg'_succ_nz i hi)
    have hgh := haz (g' i) (h' i) (hg'nz i hi) (hh'nz i hi)
    have hhg := haz (h' i) (g' (i + 1)) (hh'nz i hi) (hg'_succ_nz i hi)
    exact ⟨by rw [hgh, hgg]; exact (hh'ang i hi).1,
      by rw [hhg, hgg]; exact (hh'ang i hi).2⟩
  · intro i hi
    exact ⟨hdot_g i hi, hdot_g' i hi⟩
  · exact hn1
  · exact hg_ne
  · exact hh_ne
  · intro i hi
    rw [haz (g' i) (g' (i + 1)) (hg'nz i hi) (hg'_succ_nz i hi)]
    exact hg'lt i hi

/-! ### azim-order toolkit (local helpers for the wedge/sum block below)

`sum4_azim_fan`/`sum5_azim_fan` (TopologyFan) give the three-point addition
formula `azim x v u w2 = azim x v u w1 + azim x v w1 w2` under an order
hypothesis; `azim_compl` (Geom.AzimLemmas) is the complement
`azim z w w2 w1 = 2π - azim z w w1 w2` off the degenerate zero. -/

/-- `¬ Collinear3 x y z` separates the two axis points. -/
private theorem p22_y_ne_x {x y z : V3} (h : ¬ Collinear3 x y z) : y ≠ x := by
  intro hxy
  exact h (by rw [hxy]; exact collinear3_of_eq rfl)

/-- Wedge membership pins `p` between `u` and `u'` in the `azim x y z ·`
order: `p ∈ wedge x y u u'` and the cycle order `azim x y z u ≤ azim x y z u'`
give `azim x y z u < azim x y z p < azim x y z u'`. -/
private theorem p22_wedge_bounds {x y z p u u' : V3} (hxy : y ≠ x)
    (hz : ¬ Collinear3 x y z) (hp : ¬ Collinear3 x y p) (hu : ¬ Collinear3 x y u)
    (hu' : ¬ Collinear3 x y u')
    (hpw : p ∈ wedge x y u u') (hord : azim x y z u ≤ azim x y z u') :
    azim x y z u < azim x y z p ∧ azim x y z p < azim x y z u' := by
  have hdec : azim x y z u' = azim x y z u + azim x y u u' :=
    sum4_azim_fan hxy hz hu hu' hord
  rw [wedge, Set.mem_setOf_eq] at hpw
  obtain ⟨-, hpa, hpb⟩ := hpw
  rcases le_total (azim x y z u) (azim x y z p) with hc | hc
  · have hcp : azim x y z p = azim x y z u + azim x y u p :=
      sum4_azim_fan hxy hz hu hp hc
    exact ⟨by linarith, by linarith⟩
  · exfalso
    have hcp : azim x y z u = azim x y z p + azim x y p u :=
      sum4_azim_fan hxy hz hp hu hc
    have hcu : azim x y p u ≠ 0 := by
      intro h0
      have h := azim_compl hp hu
      rw [if_pos h0] at h
      linarith
    have hcomp : azim x y u p = 2 * Real.pi - azim x y p u := by
      have h := azim_compl hp hu
      rwa [if_neg hcu] at h
    have hlt := azim_lt_two_pi x y z u'
    have hnn := azim_nonneg x y z p
    linarith

/-- Telescope over `Icc 1 m`: the sum of forward differences is the last
value minus the first. -/
private theorem p22_telescope (A : ℕ → ℝ) :
    ∀ m : ℕ, 1 ≤ m → ∑ i ∈ Finset.Icc 1 m, (A (i + 1) - A i) = A (m + 1) - A 1 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ k ih =>
    intro hm
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have h1 : Finset.Icc 1 1 = {1} := by simp
      rw [h1, Finset.sum_singleton]
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega : (1:ℕ) ≤ k + 1)
        (fun i => A (i + 1) - A i), ih hk1]
      ring

/-- HOL `AZIM_SUM_LE` (counting_spheres.hl:2430). GIANT. -/
theorem AZIM_SUM_LE (x y z w1 w2 w3 : V3)
    (h1 : ¬ Collinear3 x y z) (h2 : ¬ Collinear3 x y w1) (h3 : ¬ Collinear3 x y w2)
    (h4 : ¬ Collinear3 x y w3)
    (h5 : azim x y z w1 ≤ azim x y z w2) (h6 : azim x y z w2 ≤ azim x y z w3) :
    azim x y w1 w3 = azim x y w1 w2 + azim x y w2 w3 := by
  have hxy : y ≠ x := p22_y_ne_x h1
  have e12 := sum4_azim_fan hxy h1 h2 h3 h5
  have e23 := sum4_azim_fan hxy h1 h3 h4 h6
  have e13 := sum4_azim_fan hxy h1 h2 h4 (h5.trans h6)
  linarith

/-- HOL `AZIM_NN` (counting_spheres.hl:2454). -/
theorem AZIM_NN (x y z u : V3) : 0 ≤ azim x y z u := azim_nonneg x y z u

/-- HOL `AZIM_BASE_SHIFT_LT` (counting_spheres.hl:2463). GIANT. -/
theorem AZIM_BASE_SHIFT_LT (x y z z' w1 w2 w3 : V3)
    (h1 : ¬ Collinear3 x y z) (h2 : ¬ Collinear3 x y z') (h3 : ¬ Collinear3 x y w1)
    (h4 : ¬ Collinear3 x y w2) (h5 : ¬ Collinear3 x y w3)
    (h6 : azim x y z w1 < azim x y z w2) (h7 : azim x y z w2 < azim x y z w3)
    (h8 : azim x y z' w1 < azim x y z' w3) :
    azim x y z' w1 < azim x y z' w2 ∧ azim x y z' w2 < azim x y z' w3 := by
  have hxy : y ≠ x := p22_y_ne_x h1
  have e12 := sum4_azim_fan hxy h1 h3 h4 h6.le
  have e23 := sum4_azim_fan hxy h1 h4 h5 h7.le
  have e13 := sum4_azim_fan hxy h1 h3 h5 (h6.le.trans h7.le)
  have e8 := sum4_azim_fan hxy h2 h3 h5 h8.le
  have hw12 : 0 < azim x y w1 w2 := by linarith
  have hw23 : 0 < azim x y w2 w3 := by linarith
  rcases le_total (azim x y z' w1) (azim x y z' w2) with hc | hc
  · have e' := sum4_azim_fan hxy h2 h3 h4 hc
    refine ⟨by linarith, by linarith⟩
  · exfalso
    have e' := sum4_azim_fan hxy h2 h4 h3 hc
    have hcomp : azim x y w2 w1 = 2 * Real.pi - azim x y w1 w2 := by
      have h := azim_compl h3 h4
      rwa [if_neg (ne_of_gt hw12)] at h
    have hlt := azim_lt_two_pi x y z' w3
    have hnn := azim_nonneg x y z' w2
    linarith

/-- HOL `AZIM_COMP_LT` (counting_spheres.hl:2513). Filled as in HOL:
complement both sides (`azim_compl`, i.e. `AZIM_COMPL_EXT`, proved locally to
avoid the PackingAuto6/PackingAuto7 name clash) and finish by order
arithmetic with `azim_nonneg`/`azim_lt_two_pi`. -/
theorem AZIM_COMP_LT (x y z u v : V3) (h1 : 0 < azim x y z u)
    (h2 : azim x y z u < azim x y z v) : azim x y v z < azim x y u z := by
  have hzu : azim x y z u ≠ 0 := ne_of_gt h1
  have e1 : azim x y v z =
      if azim x y z v = 0 then (0:ℝ) else 2 * Real.pi - azim x y z v := by
    by_cases hc1 : Collinear3 x y z
    · simp [azim, hc1]
    · by_cases hc2 : Collinear3 x y v
      · simp [azim, hc2]
      · exact azim_compl hc1 hc2
  have e2 : azim x y u z =
      if azim x y z u = 0 then (0:ℝ) else 2 * Real.pi - azim x y z u := by
    by_cases hc1 : Collinear3 x y z
    · simp [azim, hc1]
    · by_cases hc2 : Collinear3 x y u
      · simp [azim, hc2]
      · exact azim_compl hc1 hc2
  rw [e1, e2, if_neg hzu]
  by_cases hv0 : azim x y z v = 0
  · rw [if_pos hv0]
    have hnn := azim_nonneg x y z u
    have hlt := azim_lt_two_pi x y z u
    linarith
  · rw [if_neg hv0]
    linarith

/-- HOL `AZIM_COMP_LE` (counting_spheres.hl:2524). Filled as `AZIM_COMP_LT`. -/
theorem AZIM_COMP_LE (x y z u v : V3) (h1 : 0 < azim x y z u)
    (h2 : azim x y z u ≤ azim x y z v) : azim x y v z ≤ azim x y u z := by
  have hzu : azim x y z u ≠ 0 := ne_of_gt h1
  have e1 : azim x y v z =
      if azim x y z v = 0 then (0:ℝ) else 2 * Real.pi - azim x y z v := by
    by_cases hc1 : Collinear3 x y z
    · simp [azim, hc1]
    · by_cases hc2 : Collinear3 x y v
      · simp [azim, hc2]
      · exact azim_compl hc1 hc2
  have e2 : azim x y u z =
      if azim x y z u = 0 then (0:ℝ) else 2 * Real.pi - azim x y z u := by
    by_cases hc1 : Collinear3 x y z
    · simp [azim, hc1]
    · by_cases hc2 : Collinear3 x y u
      · simp [azim, hc2]
      · exact azim_compl hc1 hc2
  rw [e1, e2, if_neg hzu]
  by_cases hv0 : azim x y z v = 0
  · rw [if_pos hv0]
    have hnn := azim_nonneg x y z u
    have hlt := azim_lt_two_pi x y z u
    linarith
  · rw [if_neg hv0]
    linarith

/-- Core of `WEDGE_ORDER_DISJOINT`: for `j < k` the two cyclic wedges are
disjoint.  Interval wedges `[g j, g (j+1))`, `[g k, g (k+1))` are disjoint by
the strict cyclic order; the wrap wedge `wedge (g n) (g 1)` is disjoint from
every interval wedge because its `azim` range is the complement arc. -/
private theorem p22_wedge_disjoint_aux (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z)
    (h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 x y (g i))
    (h3 : g (n + 1) = g 1)
    (h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim x y z (g j) < azim x y z (g k))
    {j k : ℕ} (hjk : j < k) (hjn : j ∈ Finset.Icc 1 n) (hkn : k ∈ Finset.Icc 1 n) :
    (wedge x y (g j) (g (j + 1)) ∩ wedge x y (g k) (g (k + 1))) = ∅ := by
  have hxy : y ≠ x := p22_y_ne_x h1
  have hn1 : 1 ≤ n := by
    have hk := Finset.mem_Icc.mp hkn
    omega
  have hjn' := Finset.mem_Icc.mp hjn
  have hkn' := Finset.mem_Icc.mp hkn
  have h1I : (1 : ℕ) ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ?_
    omega
  have hnI : n ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ?_
    omega
  have hmem_j1 : (j + 1 : ℕ) ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ?_
    omega
  have hgj1 : ¬ Collinear3 x y (g (j + 1)) := h2 (j + 1) hmem_j1
  have hgk1 : ¬ Collinear3 x y (g (k + 1)) := by
    rcases Nat.lt_or_ge k n with hk | hk
    · have hmem : (k + 1 : ℕ) ∈ Finset.Icc 1 n := by
        refine Finset.mem_Icc.mpr ?_
        omega
      exact h2 (k + 1) hmem
    · have hkeq : k = n := by omega
      rw [hkeq, h3]
      exact h2 1 h1I
  have hordj : azim x y z (g j) ≤ azim x y z (g (j + 1)) :=
    le_of_lt (h4 j (j + 1) hjn hmem_j1 (by omega))
  have hA1j : azim x y z (g 1) ≤ azim x y z (g j) := by
    rcases lt_trichotomy 1 j with h | h | h
    · exact le_of_lt (h4 1 j h1I hjn h)
    · rw [h]
    · omega
  have hAn : azim x y z (g 1) < azim x y z (g n) := h4 1 n h1I hnI (by omega)
  have hstepAn : azim x y z (g n) = azim x y z (g 1) + azim x y (g 1) (g n) :=
    sum4_azim_fan hxy h1 (h2 1 h1I) (h2 n hnI) hAn.le
  have hgn : azim x y (g 1) (g n) ≠ 0 := by
    have hnn := azim_nonneg x y (g 1) (g n)
    intro h0; rw [h0] at hstepAn; linarith
  have hcomp1 : azim x y (g n) (g 1)
      = 2 * Real.pi - (azim x y z (g n) - azim x y z (g 1)) := by
    have h := azim_compl (h2 1 h1I) (h2 n hnI)
    rw [if_neg hgn] at h
    linarith
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hp1, hp2⟩ := hp
  have hpnc1 : ¬ Collinear3 x y p := hp1.1
  rcases Nat.lt_or_ge k n with hklt | hkeq
  · -- both wedges are interval wedges: the order intervals are disjoint
    have hmem_k1 : (k + 1 : ℕ) ∈ Finset.Icc 1 n := by
      refine Finset.mem_Icc.mpr ?_
      omega
    have hordk : azim x y z (g k) ≤ azim x y z (g (k + 1)) :=
      le_of_lt (h4 k (k + 1) hkn hmem_k1 (by omega))
    have hb1 := p22_wedge_bounds hxy h1 hpnc1 (h2 j hjn) hgj1 hp1 hordj
    have hb2 := p22_wedge_bounds hxy h1 hpnc1 (h2 k hkn) hgk1 hp2 hordk
    obtain ⟨hb11, hb12⟩ := hb1
    obtain ⟨hb21, hb22⟩ := hb2
    have hmid : azim x y z (g (j + 1)) ≤ azim x y z (g k) := by
      rcases lt_trichotomy (j + 1) k with hlt' | heq' | hgt'
      · exact le_of_lt (h4 (j + 1) k hmem_j1 hkn hlt')
      · rw [heq']
      · exact absurd hgt' (by omega)
    exfalso
    linarith
  · -- wrap case k = n: the wrap wedge is the complementary arc
    have hkeq : k = n := by omega
    rw [hkeq, h3] at hp2
    rw [wedge, Set.mem_setOf_eq] at hp2
    obtain ⟨-, hlow2, hhigh2⟩ := hp2
    have hb1 := p22_wedge_bounds hxy h1 hpnc1 (h2 j hjn) hgj1 hp1 hordj
    obtain ⟨hb11, hb12⟩ := hb1
    have hmid : azim x y z (g (j + 1)) ≤ azim x y z (g n) := by
      rcases lt_trichotomy (j + 1) n with h | h | h
      · exact le_of_lt (h4 (j + 1) n hmem_j1 hnI h)
      · rw [h]
      · exact absurd h (by omega)
    rcases lt_trichotomy (azim x y z (g n)) (azim x y z p) with hcase | hcase | hcase
    · exfalso
      linarith
    · have hstepP : azim x y z (g n) = azim x y z p + azim x y p (g n) :=
        sum4_azim_fan hxy h1 hpnc1 (h2 n hnI) (le_of_eq hcase.symm)
      have hcomp2 : azim x y (g n) p = 0 := by
        have h := azim_compl hpnc1 (h2 n hnI)
        rw [if_pos (by linarith : azim x y p (g n) = 0)] at h
        exact h
      exfalso
      linarith
    · have hstepP : azim x y z (g n) = azim x y z p + azim x y p (g n) :=
        sum4_azim_fan hxy h1 hpnc1 (h2 n hnI) (le_of_lt hcase)
      have hzpos : 0 < azim x y p (g n) := by linarith
      have hcomp2 : azim x y (g n) p = 2 * Real.pi - azim x y p (g n) := by
        have h := azim_compl hpnc1 (h2 n hnI)
        rwa [if_neg (ne_of_gt hzpos)] at h
      exfalso
      linarith

/-- HOL `WEDGE_ORDER_DISJOINT` (counting_spheres.hl:2535). GIANT. -/
theorem WEDGE_ORDER_DISJOINT (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z)
    (h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 x y (g i))
    (h3 : g (n + 1) = g 1)
    (h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim x y z (g j) < azim x y z (g k)) :
    ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j ≠ k →
      (wedge x y (g j) (g (j + 1)) ∩ wedge x y (g k) (g (k + 1))) = ∅ := by
  intro j k hj hk hjk
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact p22_wedge_disjoint_aux x y z n g h1 h2 h3 h4 hlt hj hk
  · exact absurd heq hjk
  · rw [Set.inter_comm]
    exact p22_wedge_disjoint_aux x y z n g h1 h2 h3 h4 hgt hk hj

/-- HOL `ORDER_AZIM_SUM2Pi` (counting_spheres.hl:2633). GIANT. -/
theorem ORDER_AZIM_SUM2Pi (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z)
    (h2 : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 x y (g i))
    (h3 : g (n + 1) = g 1) (hn : 1 < n)
    (h4 : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
      azim x y z (g j) < azim x y z (g k)) :
    ∑ i ∈ Finset.Icc 1 n, azim x y (g i) (g (i + 1)) = 2 * Real.pi := by
  have hxy : y ≠ x := p22_y_ne_x h1
  have hn1 : 1 ≤ n := le_of_lt hn
  have h1I : (1 : ℕ) ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have hnI : n ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
  have hAn : azim x y z (g 1) < azim x y z (g n) := h4 1 n h1I hnI (by omega)
  have hstepAn : azim x y z (g n) = azim x y z (g 1) + azim x y (g 1) (g n) :=
    sum4_azim_fan hxy h1 (h2 1 h1I) (h2 n hnI) hAn.le
  have hgn : azim x y (g 1) (g n) ≠ 0 := by
    have hnn := azim_nonneg x y (g 1) (g n)
    intro h0; rw [h0] at hstepAn; linarith
  -- each cyclic step is the azim-decrement, plus a 2π correction at the wrap
  have hterm : ∀ i : ℕ, i ∈ Finset.Icc 1 n →
      azim x y (g i) (g (i + 1))
        = (azim x y z (g (i + 1)) - azim x y z (g i))
          + (if i = n then (2 * Real.pi) else (0 : ℝ)) := by
    intro i hi
    rcases Nat.lt_or_ge i n with hlt | heq
    · have hi' : (i + 1 : ℕ) ∈ Finset.Icc 1 n := by
        have hi2 := Finset.mem_Icc.mp hi
        refine Finset.mem_Icc.mpr ?_
        omega
      have hsum := sum4_azim_fan hxy h1 (h2 i hi) (h2 (i + 1) hi')
        (le_of_lt (h4 i (i + 1) hi hi' (by omega)))
      rw [if_neg (by omega : ¬ (i = n))]
      linarith
    · have hin : i = n := by
        have hi2 := Finset.mem_Icc.mp hi
        omega
      rw [hin, if_pos rfl, h3]
      have hcomp := azim_compl (h2 1 h1I) (h2 n hnI)
      rw [if_neg hgn] at hcomp
      linarith
  have hcorr : ∑ i ∈ Finset.Icc 1 n,
      (if i = n then (2 * Real.pi) else (0 : ℝ)) = 2 * Real.pi := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      rw [if_neg hi]
    · intro hcontra
      exact absurd (Finset.mem_Icc.mpr ⟨le_of_lt hn, le_refl n⟩) hcontra
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have htele : ∑ i ∈ Finset.Icc 1 n, (azim x y z (g (i + 1)) - azim x y z (g i))
      = azim x y z (g (n + 1)) - azim x y z (g 1) :=
    p22_telescope (fun i => azim x y z (g i)) n hn1
  rw [htele, h3, sub_self, hcorr]
  ring

/-- HOL `AFFINE_VEC0` (counting_spheres.hl:2680). Filled: `0` is the affine
combination `u + (1/(1-t)) • (t•u - u)`. -/
theorem AFFINE_VEC0 (u : V3) (t : ℝ) (ht : t ≠ 1) :
    (0 : V3) ∈ affineSpan ℝ ({u, t • u} : Set V3) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨1 / (1 - t), ?_⟩
  have h1 : t • u -ᵥ u = (t - 1) • u := by
    show t • u - u = (t - 1) • u
    rw [sub_smul, one_smul]
  have h2 : 1 / (1 - t) * (t - 1) = -1 := by
    field_simp
    ring
  rw [AffineMap.lineMap_apply, h1, smul_smul, h2]
  show (-1 : ℝ) • u + u = 0
  simp

/-- HOL `RELATIVE_INTERIOR_AFFINE_FACE` (counting_spheres.hl:2702). GIANT. -/
theorem RELATIVE_INTERIOR_AFFINE_FACE (C : Set V3) (p : V3) (f : Set V3)
    (hc : Convex ℝ C) (hf : FaceOf f C) (hap : p ∈ (affineSpan ℝ f : Set V3))
    (hip : p ∈ intrinsicInterior ℝ C) : f = C := by
  -- Filled per docs/statement-fix-proposals.md item 7: `f = ∅` makes `hap`
  -- unsatisfiable (`affineSpan ℝ ∅ = ⊥` has empty carrier); otherwise the
  -- argument of `p22_face_of_affine_rint` (defined below in this file, hence
  -- inlined here) closes the goal.
  have hfne : f.Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.mp h0, AffineSubspace.span_empty,
      AffineSubspace.bot_coe] at hap
    exact hap
  by_contra hne2
  have hdisj := faceOf_disjoint_rinterior hf hne2
  have hsub := faceOf_eq_affineInter hc hf
  exact (Set.disjoint_left.mp hdisj (hsub ⟨hap, (mem_rint_iff.mp hip).1⟩)) hip

/-- HOL `SUBSET_P_HULL` (counting_spheres.hl:2720). -/
theorem SUBSET_P_HULL (P S : Set V3) : S ⊆ hullP22 P S := by
  show S ⊆ convexHull ℝ (P ∪ S)
  exact subset_trans (Set.subset_union_right) (subset_convexHull ℝ (P ∪ S))

/-- A face containing a point `q` of `affineSpan f ∩ relativeInterior C` in its
affine hull equals `C` (nonempty-face form of the HOL
`RELATIVE_INTERIOR_AFFINE_FACE`; the empty-face form is false as stated). -/
private theorem p22_face_of_affine_rint {C f : Set V3} {q : V3}
    (hface : FaceOf f C) (hne : f.Nonempty) (hc : Convex ℝ C)
    (hq1 : q ∈ (affineSpan ℝ f : Set V3)) (hq2 : q ∈ intrinsicInterior ℝ C) : f = C := by
  by_contra hne2
  have hdisj := faceOf_disjoint_rinterior hface hne2
  have hsub := faceOf_eq_affineInter hc hface
  exact (Set.disjoint_left.mp hdisj (hsub ⟨hq1, (mem_rint_iff.mp hq2).1⟩)) hq2

/-- HOL `FCHANGED_AFFINE` (counting_spheres.hl:2724).  Filled: the ⊇ half is
`t = 1` of the cone definition; the ⊆ half forces `t = 1` because `f` is a
facet while `0` lies in the interior of `p` (any `t ≠ 1` scaling of a relative
interior point of `f` puts `0` in `affineSpan f`, hence `f = p` by the face
lemma, contradicting `FacetOf`). -/
theorem FCHANGED_AFFINE (p f : Set V3) (hp : polyhedron p) (hb : Bornology.IsBounded p)
    (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p) :
    fchanged f ∩ (affineSpan ℝ f : Set V3) = intrinsicInterior ℝ f := by
  have h0rp : (0:V3) ∈ intrinsicInterior ℝ p := by
    rw [mem_rint_iff]
    obtain ⟨t0, ht0sub, ht0open, ht0mem⟩ := mem_interior.mp hi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ht0open 0 ht0mem
    exact ⟨interior_subset hi, ε, hε, fun y hy => ht0sub (hball hy.1)⟩
  have hfpne : f ≠ p := by
    intro hcon
    have hdim := hf.2.2
    rw [hcon] at hdim
    omega
  refine Set.ext fun x => ?_
  constructor
  · rintro ⟨⟨v1, t1, hv1eq, hv1ri, ht1pos⟩, hxaff⟩
    by_cases hxt : x = v1
    · rwa [hxt]
    · have ht1ne : t1 ≠ 1 := by
        intro hcon
        rw [hcon, one_smul] at hv1eq
        exact hxt hv1eq
      have h0aff : (0:V3) ∈ (affineSpan ℝ f : Set V3) := by
        have h1 := AFFINE_VEC0 v1 t1 ht1ne
        have hsub : ((affineSpan ℝ ({v1, t1 • v1} : Set V3) : AffineSubspace ℝ V3) ≤
            affineSpan ℝ f) := by
          rw [affineSpan_le]
          intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with hz | hz
          · rw [hz]
            exact subset_affineSpan ℝ f (mem_rint_iff.mp hv1ri).1
          · rw [hz, ← hv1eq]
            exact hxaff
        exact hsub h1
      have hfp : f = p :=
        p22_face_of_affine_rint hf.1 (nonempty_iff_ne_empty.mpr hf.2.1)
          (POLYHEDRON_IMP_CONVEX hp) h0aff h0rp
      exact absurd hfp hfpne
  · intro hx
    have hx' : x = (1:ℝ) • x := (one_smul ℝ x).symm
    have hf' : x ∈ fchanged f := ⟨x, (1:ℝ), hx', hx, one_pos⟩
    exact ⟨hf', subset_affineSpan ℝ f (mem_rint_iff.mp hx).1⟩

/-- HOL `RCONE_PREP` (counting_spheres.hl:2765). Filled: direct inner-product
algebra with the `dotV_*` helpers (all ofLp bookkeeping is confined to those
lemmas). -/
theorem RCONE_PREP (p v u0 : V3) (b t : ℝ) (hb : 0 < b) (hv : v ≠ 0)
    (hvv : 0 < v ⬝ᵥ v) (hu0 : u0 = (b / (v ⬝ᵥ v)) • v) (ht1 : 0 < t) (ht2 : t < 1)
    (hpv : p ⬝ᵥ v = b) :
    u0 ⬝ᵥ u0 = b * b / (v ⬝ᵥ v) ∧
      p ⬝ᵥ u0 = b * b / (v ⬝ᵥ v) ∧
      dist p u0 ^ 2 = p ⬝ᵥ p - b * b / (v ⬝ᵥ v) := by
  have hvne : v ⬝ᵥ v ≠ 0 := ne_of_gt hvv
  have hu0u0 : u0 ⬝ᵥ u0 = b * b / (v ⬝ᵥ v) := by
    rw [hu0, dotV_smul_left, WithLp.ofLp_smul, dotV_smul_right]
    field_simp
  have hpu0 : p ⬝ᵥ u0 = b * b / (v ⬝ᵥ v) := by
    rw [hu0, WithLp.ofLp_smul, dotV_smul_right, hpv]
    field_simp
  refine ⟨hu0u0, hpu0, ?_⟩
  have hdn : dist p u0 ^ 2 = ((p - u0 : V3).ofLp) ⬝ᵥ ((p - u0 : V3).ofLp) := by
    rw [dist_eq_norm, norm_sq_eq_dot]
  rw [hdn, dotV_sub_left, WithLp.ofLp_sub, dotV_sub_right, dotV_sub_right,
    dotV_comm u0 p, hpu0, hu0u0]
  ring

/-- Membership in `rconeGt 0 v t`, rewritten (local copy of `rcone_def_alt`,
which is proved later in this chapter). -/
theorem rconeGt_zero_mem (v : V3) (t : ℝ) (p : V3) :
    p ∈ rconeGt 0 v t ↔ ‖p‖ * ‖v‖ * t < p ⬝ᵥ v := by
  simp [rconeGt, dist_zero_right, sub_zero]

/-- HOL `RCONE_DISK` (counting_spheres.hl:2802). Filled: the disk `dist p u0 < r`
in the facet plane lands inside the cone `‖p‖·‖v‖·t < p·v`. -/
theorem RCONE_DISK (p v u0 : V3) (b r t : ℝ) (hb : 0 < b) (hv : v ≠ 0)
    (hvv : 0 < v ⬝ᵥ v) (hd : dist p u0 < r)
    (hu0 : u0 = (b / (v ⬝ᵥ v)) • v) (ht1 : 0 < t) (ht2 : t < 1)
    (hpv : p ⬝ᵥ v = b)
    (hr : r = b * Real.sqrt (1 - t ^ 2) / (t * ‖v‖)) :
    p ∈ rconeGt 0 v t := by
  have hvv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsqlt : 0 < 1 - t ^ 2 := sub_pos.mpr (by nlinarith [sq_pos_of_pos ht1, ht2])
  have hrpos : 0 < r := by
    rw [hr]
    exact div_pos (mul_pos hb (Real.sqrt_pos.mpr hsqlt)) (mul_pos ht1 hvv')
  have hprep := RCONE_PREP p v u0 b t hb hv hvv hu0 ht1 ht2 hpv
  rw [rconeGt_zero_mem, hpv]
  have hr2 : r ^ 2 = b ^ 2 / (v ⬝ᵥ v) * (1 - t ^ 2) / t ^ 2 := by
    rw [hr, ← norm_sq_eq_dot v, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hsqlt)]
    field_simp [ne_of_gt hvv]
  have hsq : (dist p u0) ^ 2 < r ^ 2 := by
    have hneg : -r < dist p u0 := by
      calc -r < 0 := by linarith
        _ ≤ dist p u0 := dist_nonneg
    exact sq_lt_sq' hneg hd
  have h1 : ‖p‖ ^ 2 < b ^ 2 / (v ⬝ᵥ v) / t ^ 2 := by
    have h2 := hprep.2.2
    rw [dist_eq_norm, norm_sq_eq_dot] at h2
    rw [dist_eq_norm, norm_sq_eq_dot] at hsq
    rw [hr2] at hsq
    have hZY : b ^ 2 / (v ⬝ᵥ v) * (1 - t ^ 2) / t ^ 2 + b * b / (v ⬝ᵥ v)
        = b ^ 2 / (v ⬝ᵥ v) / t ^ 2 := by
      field_simp [ne_of_gt hvv]
      ring
    rw [norm_sq_eq_dot]
    linarith
  have hgoal : (‖p‖ * ‖v‖ * t) ^ 2 < b ^ 2 := by
    rw [mul_pow, mul_pow]
    have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (sq_pos_of_pos hvv') (sq_pos_of_pos ht1))
    have h5 : b ^ 2 / (v ⬝ᵥ v) / t ^ 2 * (‖v‖ ^ 2 * t ^ 2) = b ^ 2 := by
      rw [← norm_sq_eq_dot v]
      field_simp [ne_of_gt hvv']
    rw [h5] at h4
    calc ‖p‖ ^ 2 * ‖v‖ ^ 2 * t ^ 2
        = ‖p‖ ^ 2 * (‖v‖ ^ 2 * t ^ 2) := by ring
      _ < b ^ 2 := h4
  have hfin : ‖p‖ * ‖v‖ * t < b := by
    have hab := (sq_lt_sq).mp hgoal
    rwa [abs_of_nonneg (show 0 ≤ ‖p‖ * ‖v‖ * t from by positivity), abs_of_pos hb] at hab
  exact hfin

/-- HOL `RDISK_R` (counting_spheres.hl:2859). Filled: the radius
`b·√(1-t²)/(t·‖v‖)` works; on the boundary circle `‖w‖ = c/t` gives
`cos (arcV 0 u0 w) = t` by direct inner-product algebra. -/
theorem RDISK_R (v u0 : V3) (b t : ℝ) (hb : 0 < b) (hv : v ≠ 0) (hvv : 0 < v ⬝ᵥ v)
    (ht1 : 0 < t) (ht2 : t < 1) (hu0 : u0 = (b / (v ⬝ᵥ v)) • v) :
    ∃ r : ℝ, 0 < r ∧
      (∀ p : V3, dist p u0 < r → p ⬝ᵥ v = b → p ∈ rconeGt 0 v t) ∧
      (∀ w : V3, dist w u0 = r → w ⬝ᵥ v = b → Real.cos (arcV 0 u0 w) = t) := by
  have hvv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsqlt : 0 < 1 - t ^ 2 := sub_pos.mpr (by nlinarith [sq_pos_of_pos ht1, ht2])
  refine ⟨b * Real.sqrt (1 - t ^ 2) / (t * ‖v‖),
    div_pos (mul_pos hb (Real.sqrt_pos.mpr hsqlt)) (mul_pos ht1 hvv'), ?_, ?_⟩
  · exact fun p hp hpb => RCONE_DISK p v u0 b _ t hb hv hvv hp hu0 ht1 ht2 hpb rfl
  · intro w hw hwb
    have hprep := RCONE_PREP w v u0 b t hb hv hvv hu0 ht1 ht2 hwb
    have hu00 : u0 ⬝ᵥ u0 = b * b / (v ⬝ᵥ v) := hprep.1
    have hwu0 : w ⬝ᵥ u0 = b * b / (v ⬝ᵥ v) := hprep.2.1
    have hu0n : ‖u0‖ = b / ‖v‖ := by
      have h2 : ‖u0‖ ^ 2 = (b / ‖v‖) ^ 2 := by
        rw [norm_sq_eq_dot, hu00, ← norm_sq_eq_dot v]
        field_simp [ne_of_gt hvv]
      have hpos : 0 ≤ b / ‖v‖ := by positivity
      calc ‖u0‖ = Real.sqrt (‖u0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u0)).symm
        _ = Real.sqrt ((b / ‖v‖) ^ 2) := by rw [h2]
        _ = b / ‖v‖ := Real.sqrt_sq hpos
    have hwn0 : ‖w - u0‖ = b * Real.sqrt (1 - t ^ 2) / (t * ‖v‖) := by
      rw [← dist_eq_norm]; exact hw
    have hr2 : (b * Real.sqrt (1 - t ^ 2) / (t * ‖v‖)) ^ 2
        = b ^ 2 / (v ⬝ᵥ v) * (1 - t ^ 2) / t ^ 2 := by
      rw [← norm_sq_eq_dot v, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (le_of_lt hsqlt)]
      field_simp [ne_of_gt hvv]
    have hwn : ‖w‖ = b / ‖v‖ / t := by
      have h1 : ‖w‖ ^ 2 = (b / ‖v‖ / t) ^ 2 := by
        have hexp : ‖w‖ ^ 2
            = ‖w - u0‖ ^ 2 + 2 * (b * b / (v ⬝ᵥ v)) - ‖u0‖ ^ 2 := by
          have hsplit : w = (w - u0) + u0 := by abel
          rw [norm_sq_eq_dot, norm_sq_eq_dot, norm_sq_eq_dot]
          conv_lhs => rw [hsplit]
          simp only [WithLp.ofLp_add, dotProduct_add, add_dotProduct,
            WithLp.ofLp_sub, dotProduct_sub, sub_dotProduct,
            dotProduct_smul, smul_dotProduct, dotProduct_comm]
          have hwu0' : u0.ofLp ⬝ᵥ w.ofLp = b * b / (v ⬝ᵥ v) := by
            rw [dotProduct_comm]; exact hwu0
          rw [hwu0', hu00]
          ring
        rw [hexp, hwn0, hr2, norm_sq_eq_dot u0, hu00, ← norm_sq_eq_dot v]
        field_simp [Real.sq_sqrt (le_of_lt hsqlt), ne_of_gt hvv']
        ring
      have hpos : 0 ≤ b / ‖v‖ / t := by positivity
      calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
        _ = Real.sqrt ((b / ‖v‖ / t) ^ 2) := by rw [h1]
        _ = b / ‖v‖ / t := Real.sqrt_sq hpos
    -- cos (arcV 0 u0 w) = t
    have hzs : (w - (0:V3)) ⬝ᵥ u0 = w ⬝ᵥ u0 := by
      rw [dotV_sub_left, coeV_zero, zero_dotProduct, sub_zero]
    have hz : ((u0 - (0:V3)) ⬝ᵥ (w - (0:V3))) / (dist u0 (0:V3) * dist w (0:V3)) = t := by
      rw [WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub, coeV_zero,
        zero_dotProduct, dotProduct_zero, sub_zero, sub_zero,
        dotProduct_comm, hwu0,
        show dist u0 (0:V3) = ‖u0‖ from by rw [dist_eq_norm]; simp,
        show dist w (0:V3) = ‖w‖ from by rw [dist_eq_norm]; simp, hu0n, hwn,
        ← norm_sq_eq_dot v]
      field_simp [ne_of_gt hvv']
    rw [arcV, Real.cos_arccos (by rw [hz]; linarith) (by rw [hz]; linarith), hz]

/-- `affDim f = 2` for a facet of a polyhedron through the origin (local copy
of `FACET_AFF_DIM_2`, which is declared later in the file; needed by
`FCHANGED_MEASURABLE`). -/
private theorem p22w1_facet_affDim_2 (p f : Set V3) (hp : polyhedron p)
    (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p) : affDim f = 2 := by
  have hap : affineSpan ℝ p = ⊤ := by
    have h1 : affineSpan ℝ (interior p) = ⊤ :=
      isOpen_interior.affineSpan_eq_top ⟨(0 : V3), hi⟩
    rw [eq_top_iff, ← h1]
    exact affineSpan_mono ℝ interior_subset
  have hvtop : vectorSpan ℝ p = ⊤ := by
    rw [← direction_affineSpan ℝ p, hap, AffineSubspace.direction_top]
  have hpne : p ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(0 : V3), interior_subset hi⟩
  have hpd : affDim p = 3 := by
    rw [affDim, if_neg hpne, hvtop, finrank_top]
    exact_mod_cast finrank_euclideanSpace_fin
  rw [hf.2.2, hpd]
  norm_num

/-- HOL `FCHANGED_MEASURABLE` (counting_spheres.hl:2940). GIANT. -/
theorem FCHANGED_MEASURABLE (p f : Set V3) (r : ℝ) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p) :
    MeasurableSet (fchanged f ∩ normballP22 0 r) := by
  obtain ⟨a, b, ha, hple, hfeq⟩ := FACET_OF_POLYHEDRON hp hf
  have hdotcont : Continuous (fun x : V3 => a ⬝ᵥ x) := by
    have h : (fun x : V3 => a ⬝ᵥ x) = fun x : V3 => inner ℝ a x := by
      funext x; exact (inner_eq_dot a x).symm
    rw [h]
    exact continuous_const.inner continuous_id
  have hnorma : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have haa : 0 < a ⬝ᵥ a := by
    rw [← norm_sq_eq_dot]; exact pow_pos hnorma 2
  -- b > 0
  have hbpos : 0 < b := by
    have hbnonneg : 0 ≤ b := by
      have h := hple (interior_subset hi)
      simpa using h
    rcases lt_or_eq_of_le hbnonneg with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hi
      have hyball : (ε / (2 * ‖a‖)) • a ∈ Metric.ball (0 : V3) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖(ε / (2 * ‖a‖)) • a‖ = ε / 2 := by
          have hA : (0:ℝ) ≤ ε / (2 * ‖a‖) := div_nonneg hε.le (by positivity)
          rw [norm_smul, Real.norm_of_nonneg hA]
          field_simp
        rw [h1]; linarith
      have hple_y := hple (interior_subset (hball hyball))
      rw [← heq] at hple_y
      have hle0 : a ⬝ᵥ ((ε / (2 * ‖a‖)) • a) ≤ 0 := hple_y
      have hdoty : 0 < a ⬝ᵥ ((ε / (2 * ‖a‖)) • a) := by
        rw [dotV_smul_right, ← norm_sq_eq_dot]
        have hpos : (0:ℝ) < ε / (2 * ‖a‖) := div_pos hε (by positivity)
        nlinarith [sq_pos_of_pos hnorma]
      linarith
  -- facet points lie on the hyperplane a·x = b
  have hfH : f ⊆ {y : V3 | a ⬝ᵥ y = b} := by
    intro y hy
    rw [hfeq] at hy
    exact hy.2
  -- affineSpan f equals affineSpan of the hyperplane set
  have hHne : ({y : V3 | a ⬝ᵥ y = b} : Set V3).Nonempty := by
    refine ⟨(b / (a ⬝ᵥ a)) • a, ?_⟩
    show a ⬝ᵥ ((b / (a ⬝ᵥ a)) • a) = b
    rw [dotV_smul_right]
    field_simp
  have hdimH : Module.finrank ℝ (vectorSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3)) = 2 := by
    have hne : ({y : V3 | a ⬝ᵥ y = b} : Set V3) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp hHne
    have h := affDim_hyperplane ha b
    rw [affDim, if_neg hne] at h
    exact_mod_cast h
  have hdimf : Module.finrank ℝ (vectorSpan ℝ f) = 2 := by
    have h := p22w1_facet_affDim_2 p f hp hi hf
    rw [affDim, if_neg hf.2.1] at h
    exact_mod_cast h
  have hdirl : vectorSpan ℝ f ≤ vectorSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3) :=
    vectorSpan_mono ℝ hfH
  have hdireq : vectorSpan ℝ f = vectorSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3) :=
    Submodule.eq_of_le_of_finrank_eq hdirl (by rw [hdimf, hdimH])
  have hAHeq : (affineSpan ℝ f : AffineSubspace ℝ V3) =
      affineSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3) := by
    have hle : (affineSpan ℝ f : AffineSubspace ℝ V3) ≤ affineSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3) :=
      affineSpan_mono ℝ hfH
    obtain ⟨y0, hy0f⟩ := Set.nonempty_iff_ne_empty.mpr hf.2.1
    have hy0A : y0 ∈ affineSpan ℝ f := subset_affineSpan ℝ f hy0f
    have hy0B : y0 ∈ affineSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3) := hle hy0A
    rw [AffineSubspace.eq_iff_direction_eq_of_mem hy0A hy0B,
      direction_affineSpan, direction_affineSpan]
    exact hdireq
  have hAHeq' : (affineSpan ℝ f : Set V3) =
      (affineSpan ℝ ({y : V3 | a ⬝ᵥ y = b} : Set V3) : Set V3) :=
    congrArg (fun A : AffineSubspace ℝ V3 => (A : Set V3)) hAHeq
  -- relative interior of f as an open subset of the hyperplane
  obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp
    (show IsOpen (interior ((↑) ⁻¹' f : Set (affineSpan ℝ f))) from isOpen_interior)
  have hrintO : intrinsicInterior ℝ f = (affineSpan ℝ f : Set V3) ∩ O := by
    rw [intrinsicInterior, ← hOeq, Set.image_preimage_eq_inter_range,
      Subtype.range_coe, Set.inter_comm]
  -- the cone parametrisation x ↦ (b / (a·x)) • x
  set U : Set V3 := {x : V3 | 0 < a ⬝ᵥ x} with hUdef
  have hUopen : IsOpen U := isOpen_lt continuous_const hdotcont
  set g : V3 → V3 := fun x => (b / (a ⬝ᵥ x)) • x with hgdef
  have hgcont : ContinuousOn g U := by
    have h1 : ContinuousOn (fun x : V3 => b / (a ⬝ᵥ x)) U :=
      ContinuousOn.div continuous_const.continuousOn hdotcont.continuousOn
        (fun x hx => ne_of_gt hx)
    have h2 : ContinuousOn (fun x : V3 => x) U := continuous_id.continuousOn
    have h3 : ContinuousOn ((fun x : V3 => b / (a ⬝ᵥ x)) • (fun x : V3 => x)) U :=
      h1.smul h2
    convert h3 using 1
  have hSopen : IsOpen (U ∩ g ⁻¹' O) := hgcont.isOpen_inter_preimage hUopen hOopen
  have hSeq : fchanged f = U ∩ g ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨v1, t, rfl, hv1, ht⟩
      have hv1f : v1 ∈ f := (mem_rint_iff.mp hv1).1
      have hav : a ⬝ᵥ v1 = b := hfH hv1f
      have hax : a ⬝ᵥ (t • v1) = t * b := by
        rw [dotV_smul_right, hav]
      refine ⟨?_, ?_⟩
      · show 0 < a ⬝ᵥ (t • v1)
        rw [hax]; exact mul_pos ht hbpos
      · show g (t • v1) ∈ O
        have hgv : g (t • v1) = v1 := by
          show (b / (a ⬝ᵥ (t • v1))) • (t • v1) = v1
          rw [hax]
          field_simp
          rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
        rw [hgv]
        have hv1O : v1 ∈ intrinsicInterior ℝ f := hv1
        rw [hrintO] at hv1O
        exact hv1O.2
    · rintro ⟨hxU, hxO⟩
      have haxne : a ⬝ᵥ x ≠ 0 := ne_of_gt hxU
      have hgH : g x ∈ (affineSpan ℝ f : Set V3) := by
        rw [hAHeq']
        refine subset_affineSpan ℝ _ ?_
        show a ⬝ᵥ ((b / (a ⬝ᵥ x)) • x) = b
        rw [dotV_smul_right]
        field_simp
      have hgO : g x ∈ intrinsicInterior ℝ f := by
        rw [hrintO]
        exact ⟨hgH, hxO⟩
      refine ⟨g x, a ⬝ᵥ x / b, ?_, hgO, div_pos hxU hbpos⟩
      show x = (a ⬝ᵥ x / b) • g x
      show x = (a ⬝ᵥ x / b) • ((b / (a ⬝ᵥ x)) • x)
      rw [smul_smul]
      have hcancel : (a ⬝ᵥ x / b) * (b / (a ⬝ᵥ x)) = 1 := by
        field_simp
      rw [hcancel, one_smul]
  rw [hSeq]
  exact hSopen.measurableSet.inter Metric.isOpen_ball.measurableSet

/-- HOL `RADIAL_NORMBALL` (counting_spheres.hl:2968). -/
theorem RADIAL_NORMBALL (p : V3) (r : ℝ) : radialNorm r p (normballP22 p r) := by
  refine ⟨fun y hy => hy, ?_⟩
  intro u hu t ht1 ht2
  have hu' : ‖u‖ < r := by
    have h1 : dist (p + u) p < r := Metric.mem_ball.mp hu
    rwa [dist_eq_norm, add_sub_cancel_left] at h1
  have htn : ‖t • u‖ = t * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht1]
  have h2 : dist (p + t • u) p < r := by
    rw [dist_eq_norm, add_sub_cancel_left, htn]
    linarith
  exact h2

/-- HOL `FCHANGED_RADIAL` (counting_spheres.hl:2986).  Filled directly from
the definitions: `fchanged f` is a positive cone over the relative interior
(scale-invariant), so its intersection with the centered ball is radial. -/
theorem FCHANGED_RADIAL (p f : Set V3) (r : ℝ) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p) :
    radialNorm r 0 (fchanged f ∩ normballP22 0 r) := by
  refine ⟨fun x hx => hx.2, ?_⟩
  intro u hu t ht htr
  obtain ⟨v1, t1, hv1, hv1ri, ht1⟩ := hu.1
  refine ⟨?_, ?_⟩
  · refine ⟨v1, t1 * t, ?_, hv1ri, by positivity⟩
    rw [← smul_smul, smul_comm t1 t v1, ← hv1]
    simp only [zero_add]
  · simp only [normballP22, Metric.mem_ball, dist_zero_right, zero_add, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htr

/-- HOL `WEDGE_SPLIT` (counting_spheres.hl:3025). GIANT. -/
theorem WEDGE_SPLIT (u0 u1 u2 u3 w : V3) (h1 : ¬ Collinear3 u0 u1 u2)
    (h2 : ¬ Collinear3 u0 u1 u3) (hw : w ∈ wedge u0 u1 u2 u3) :
    ¬ Collinear3 u0 u1 w ∧
      wedge u0 u1 u2 w ∩ wedge u0 u1 w u3 = ∅ ∧
      wedge u0 u1 u2 w ⊆ wedge u0 u1 u2 u3 ∧
      wedge u0 u1 w u3 ⊆ wedge u0 u1 u2 u3 := by
  rw [wedge, Set.mem_setOf_eq] at hw
  obtain ⟨hw3, hw0, hwlt⟩ := hw
  have hxy : u1 ≠ u0 := p22_y_ne_x h1
  refine ⟨hw3, ?_, ?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have ex1 : y ∈ wedge u0 u1 u2 w := hy.1
    have ex2 : y ∈ wedge u0 u1 w u3 := hy.2
    rw [wedge, Set.mem_setOf_eq] at ex1 ex2
    obtain ⟨hync, hy1, hy2⟩ := ex1
    obtain ⟨-, hy3, hy4⟩ := ex2
    have hge : azim u0 u1 u2 y ≤ azim u0 u1 u2 w := le_of_lt hy2
    have e1 : azim u0 u1 u2 w = azim u0 u1 u2 y + azim u0 u1 y w :=
      sum4_azim_fan hxy h1 hync hw3 hge
    have e2 : azim u0 u1 u2 u3 = azim u0 u1 u2 w + azim u0 u1 w u3 :=
      sum4_azim_fan hxy h1 hw3 h2 hwlt.le
    have hywp : 0 < azim u0 u1 y w := by linarith
    have hyw0 : azim u0 u1 y w ≠ 0 := ne_of_gt hywp
    have hcomp : azim u0 u1 w y = 2 * Real.pi - azim u0 u1 y w := by
      have h := azim_compl hync hw3
      rwa [if_neg hyw0] at h
    have hlt := azim_lt_two_pi u0 u1 u2 u3
    linarith
  · intro y hy
    rw [wedge, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨hync, hy1, hy2⟩ := hy
    exact ⟨hync, hy1, lt_trans hy2 hwlt⟩
  · intro y hy
    rw [wedge, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨hync, hy1, hy2⟩ := hy
    have hyw0 : azim u0 u1 y w ≠ 0 := by
      intro h0
      exact absurd (azim_compl_eq_zero hync hw3 h0) (ne_of_gt hy1)
    rcases le_total (azim u0 u1 u2 w) (azim u0 u1 u2 y) with hc | hc
    · have e1 : azim u0 u1 u2 y = azim u0 u1 u2 w + azim u0 u1 w y :=
        sum4_azim_fan hxy h1 hw3 hync hc
      have e2 : azim u0 u1 u2 u3 = azim u0 u1 u2 w + azim u0 u1 w u3 :=
        sum4_azim_fan hxy h1 hw3 h2 hwlt.le
      exact ⟨hync, by linarith, by linarith⟩
    · -- `y` before `w` while `azim w y > 0` is impossible on one revolution
      exfalso
      have e1 : azim u0 u1 u2 w = azim u0 u1 u2 y + azim u0 u1 y w :=
        sum4_azim_fan hxy h1 hync hw3 hc
      have hywp : 0 < azim u0 u1 y w := lt_of_le_of_ne' (azim_nonneg u0 u1 y w) hyw0
      have hcomp : azim u0 u1 w y = 2 * Real.pi - azim u0 u1 y w := by
        have h := azim_compl hync hw3
        rwa [if_neg hyw0] at h
      have e2 : azim u0 u1 u2 u3 = azim u0 u1 u2 w + azim u0 u1 w u3 :=
        sum4_azim_fan hxy h1 hw3 h2 hwlt.le
      have hlt := azim_lt_two_pi u0 u1 u2 u3
      have hnn := azim_nonneg u0 u1 u2 y
      linarith

/-- Coefficient-witness transfer between `Affsign` instances with the same
union `s ∪ t = s' ∪ t'` and shrinking sign side `t' ⊆ t` (planar CONE0 kit;
HOL `affsign` def-expansion, counting_spheres.hl:3058 proof core). -/
private theorem p22_affsign_transfer {sgn : ℝ → Prop} {s s' t t' : Set V3} {v : V3}
    (hu : s ∪ t = s' ∪ t') (ht : t' ⊆ t)
    (h : Affsign sgn s t v) : Affsign sgn s' t' v := by
  obtain ⟨f, hK, hvsum, hsign, hone⟩ := h
  have hK' : (s' ∪ t').Finite := by rw [← hu]; exact hK
  have hTeq : hK'.toFinset = hK.toFinset := by
    ext w
    simp only [Set.Finite.mem_toFinset, ← hu]
  refine ⟨f, hK', ?_, fun w hw => hsign w (ht hw), ?_⟩
  · rw [hTeq]; exact hvsum
  · rw [hTeq]; exact hone

/-- HOL `cone0_subset_lune` (counting_spheres.hl:3058). GIANT. -/
theorem cone0_subset_lune (u0 u1 u2 u3 : V3) :
    cone0P22 u0 {u1, u2, u3} ⊆ affGt {u0, u1} {u2, u3} := by
  -- Both `Affsign` instances range over the same point set `{u0,u1,u2,u3}`;
  -- the coefficient function transfers verbatim and the strict sign condition
  -- is only restricted to the smaller set `{u2,u3}` (strict → strict).
  intro v hv
  have hv' : Affsign (fun x : ℝ => 0 < x) ({u0} : Set V3) ({u1, u2, u3} : Set V3) v := hv
  have hu : ({u0} : Set V3) ∪ {u1, u2, u3} = ({u0, u1} : Set V3) ∪ {u2, u3} := by
    ext w
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    tauto
  have ht : ({u2, u3} : Set V3) ⊆ ({u1, u2, u3} : Set V3) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    tauto
  exact p22_affsign_transfer hu ht hv'

/-- HOL `COLLINEAR_UNEQUAL` (counting_spheres.hl:3075). -/
theorem COLLINEAR_UNEQUAL {a : Type*} [AddCommGroup a] [Module ℝ a] (u0 u1 u2 : a)
    (h : ¬ Collinear ℝ ({u0, u1, u2} : Set a)) :
    u2 ∉ ({u0, u1} : Set a) ∧ u1 ≠ u0 := by
  refine ⟨?_, ?_⟩
  · intro hu
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with hu2 | hu2
    · have hset : ({u0, u1, u2} : Set a) = {u0, u1} := by
        rw [hu2]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset] at h
      exact h (collinear_pair ℝ u0 u1)
    · have hset : ({u0, u1, u2} : Set a) = {u0, u1} := by
        rw [hu2]
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset] at h
      exact h (collinear_pair ℝ u0 u1)
  · intro hu
    rw [hu] at h
    have hset : ({u0, u0, u2} : Set a) = {u0, u2} := by
      ext z
      simp
    rw [hset] at h
    exact h (collinear_pair ℝ u0 u2)

/-- HOL `HAS_SIZE_GE_2` (counting_spheres.hl:3089). -/
theorem HAS_SIZE_GE_2 {α : Type*} [DecidableEq α] (s : Set α) (hf : s.Finite)
    (h : 1 < s.ncard) : ∀ x ∈ s, ∃ y ∈ s, y ≠ x := by
  intro x hx
  by_contra hno
  push_neg at hno
  have hset : s = {x} := by
    ext y
    simp only [Set.mem_singleton_iff]
    constructor
    · exact fun hy => hno y hy
    · intro hy
      rw [hy]
      exact hx
  rw [hset] at h
  simp at h

/-- HOL `TWO_IMP_HAS_SIZE_GE_2` (counting_spheres.hl:3106). -/
theorem TWO_IMP_HAS_SIZE_GE_2 {α : Type*} [DecidableEq α] (s : Set α) (x y : α)
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hf : s.Finite) : 1 < s.ncard := by
  have hsub : ({x, y} : Set α) ⊆ s := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have h2 : ({x, y} : Set α).ncard = 2 := by
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, hxy]
  have hle := Set.ncard_le_ncard hsub hf
  rw [h2] at hle
  exact hle

/-- HOL `AFF_GT_RELATIVE_INTERIOR` (counting_spheres.hl:3120). GIANT. -/
theorem AFF_GT_RELATIVE_INTERIOR (s : Set V3) (hf : s.Finite) (h : 1 < s.ncard) :
    affGt (∅ : Set V3) s ⊆ intrinsicInterior ℝ (convexHull ℝ s) := by
  -- Filled (kit wave): basis of `D := vectorSpan ℝ s` extracted inside the
  -- difference family `(w₀ -ᵥ ·) '' s` (`exists_linearIndependent` + `Basis.mk`),
  -- coordinates bounded via `Basis.coord` + `ContinuousLinearMap.le_opNorm`,
  -- zero-sum representation `z - y = ∑ g w • w`, coefficients `f w + g w ≥ 0`
  -- for `‖z - y‖ < f wδ / (2 * (Csum + 1))`, assembled by
  -- `Finset.centerMass_mem_convexHull` + `mem_rint_iff`.

  -- Coefficient family of the aff_gt witness.
  rintro y ⟨f, hfinU, hy, hpos, hone⟩
  set T := hfinU.toFinset with hTdef
  have hTsub : ∀ w ∈ T, w ∈ s := by
    intro w hw
    have hw2 : w ∈ ((∅ : Set V3) ∪ s) := (Set.Finite.mem_toFinset hfinU).mp hw
    simpa using hw2
  have hsT : ∀ w ∈ s, w ∈ T := by
    intro w hw
    exact (Set.Finite.mem_toFinset hfinU).mpr (by simpa using hw)
  have hfT : ∀ w ∈ T, 0 < f w := fun w hw => hpos w (hTsub w hw)
  have hTne : T.Nonempty := by
    by_contra hc
    have hce : T = ∅ := not_not.mp ((Finset.nonempty_iff_ne_empty.not).mp hc)
    rw [hce] at hone
    simp at hone
  obtain ⟨w₀, hw₀T⟩ := id hTne
  have hw₀s : w₀ ∈ s := hTsub w₀ hw₀T
  -- y ∈ hull via strict center of mass.
  have hymm : T.centerMass f id = ∑ w ∈ T, f w • w := by
    simp [Finset.centerMass, hone]
  have hymem : y ∈ convexHull ℝ s := by
    rw [hy, ← hymm]
    refine Finset.centerMass_mem_convexHull _ (fun w hw => le_of_lt (hfT w hw)) ?_
      (fun w hw => hTsub w hw)
    rw [hone]; norm_num
  -- Basis of the direction inside the difference family.
  have hmemfam : ∀ x ∈ s, (w₀ -ᵥ x : V3) ∈ vectorSpan ℝ s := by
    intro x hx
    rw [vectorSpan_eq_span_vsub_set_left ℝ hw₀s]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  set D := vectorSpan ℝ s with hDdef
  haveI : Finite ↥s := hf
  set fam : Set D := (fun (u : {x // x ∈ s}) =>
    (⟨w₀ -ᵥ (u : V3), hmemfam _ u.2⟩ : D)) '' Set.univ with hfamdef
  have hfamfin : fam.Finite := by
    rw [hfamdef]
    exact Set.finite_univ.image _
  have hfamspan : Submodule.span ℝ ((fun x => w₀ -ᵥ x) '' s) = D := by
    rw [hDdef, vectorSpan_eq_span_vsub_set_left ℝ hw₀s]
  have h'im : (fun (u : {x // x ∈ s}) => (w₀ -ᵥ (u : V3) : V3)) '' (Set.univ : Set ↥s)
      = (fun x => w₀ -ᵥ x) '' s := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(u : V3), u.2, hu⟩
    · rintro ⟨x, hx, hx2⟩
      exact ⟨⟨x, hx⟩, hx2⟩
  have hfamD : (Submodule.span ℝ fam).map (Submodule.subtype D) = D := by
    rw [Submodule.map_span, hfamdef, ← Set.image_comp]
    have hcomp : (Submodule.subtype D ∘ fun (u : {x // x ∈ s}) =>
        (⟨w₀ -ᵥ (u : V3), hmemfam _ u.2⟩ : D))
        = fun (u : {x // x ∈ s}) => (w₀ -ᵥ (u : V3) : V3) := by
      funext u
      rfl
    rw [hcomp, h'im, hfamspan]
  have hinj : Function.Injective (Submodule.subtype D : D → V3) := fun a b hab => Subtype.ext hab
  have hfamtop : Submodule.span ℝ fam = ⊤ := by
    have h2 : (Submodule.span ℝ fam).map (Submodule.subtype D)
        = (⊤ : Submodule ℝ D).map (Submodule.subtype D) := by
      rw [Submodule.map_top, Submodule.range_subtype]
      exact hfamD
    exact Submodule.map_injective_of_injective hinj h2
  obtain ⟨b, hbsub, hbsp, hbli⟩ := exists_linearIndependent ℝ fam
  rw [hfamtop] at hbsp
  have hbfin : b.Finite := hfamfin.subset hbsub
  haveI : Fintype ↥b := Finite.fintype hbfin
  have hbsp' : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : ↥b → D)) := by
    rw [Subtype.range_coe]
    exact hbsp.ge
  set hbasis : Module.Basis ↥b ℝ D := Module.Basis.mk hbli hbsp' with hbk
  choose u hu using fun (i : ↥b) => hbsub i.2
  simp only [Set.mem_univ, true_and] at hu
  have hui : ∀ i : ↥b, (u i : V3) ∈ s := fun i => (u i).2
  have huc : ∀ i : ↥b, (⟨w₀ -ᵥ (u i : V3), hmemfam _ (u i).2⟩ : D) = (i : D) := fun i => hu i
  have hcoec : ∀ i : ↥b, ((i : D) : V3) = w₀ -ᵥ (u i : V3) := by
    intro i
    have hcc := congrArg (Submodule.subtype D) (huc i)
    simpa [Submodule.coe_subtype] using hcc.symm
  -- coordinate bound constants
  obtain ⟨Csum, hCdef⟩ : ∃ C : ℝ, C = ∑ i ∈ (Finset.univ : Finset ↥b),
    ‖(LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ)‖ := ⟨_, rfl⟩
  have hCpos : 0 ≤ Csum := by
    rw [hCdef]
    exact Finset.sum_nonneg (fun i _ => by positivity)
  obtain ⟨wδ, hwδT, hwδmin⟩ := Finset.exists_min_image T f hTne
  have hfδ : 0 < f wδ := hfT wδ hwδT
  -- the rint criterion
  refine mem_rint_iff.2 ⟨hymem, ?_⟩
  rw [affineSpan_convexHull]
  refine ⟨f wδ / (2 * (Csum + 1)), div_pos hfδ (by linarith), ?_⟩
  rintro z ⟨hzball, hzaff⟩
  have hzdist : dist z y < f wδ / (2 * (Csum + 1)) := Metric.mem_ball.1 hzball
  -- direction membership
  have hyspan : y ∈ (affineSpan ℝ s : Set V3) := by
    rw [← affineSpan_convexHull]
    exact subset_affineSpan ℝ _ hymem
  have hzdir : (z -ᵥ y) ∈ D := by
    rw [hDdef, ← direction_affineSpan ℝ s]
    exact AffineSubspace.vsub_mem_direction hzaff hyspan
  obtain ⟨eD, heDcoe⟩ : ∃ eD : D, ((eD : D) : V3) = z -ᵥ y :=
    ⟨⟨z -ᵥ y, hzdir⟩, rfl⟩
  have heDdist : ‖((eD : D) : V3)‖ < f wδ / (2 * (Csum + 1)) := by
    rw [heDcoe, vsub_eq_sub]
    rwa [dist_eq_norm] at hzdist
  obtain ⟨t, htdef⟩ : ∃ t : ↥b → ℝ, ∀ i, t i = hbasis.coord i eD := ⟨_, fun _ => rfl⟩
  have hcoord : ∀ i : ↥b, |t i| ≤
      ‖(LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ)‖ * ‖((eD : D) : V3)‖ := by
    intro i
    have h1 := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ) eD
    rw [Real.norm_eq_abs] at h1
    rw [htdef]
    calc |hbasis.coord i eD| = ‖(LinearMap.toContinuousLinearMap
          (hbasis.coord i) : D →L[ℝ] ℝ) eD‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖(LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ)‖ * ‖(eD : D)‖ := h1
      _ = ‖(LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ)‖ * ‖((eD : D) : V3)‖ := by
          simp
  have hcoordsum : ∑ i ∈ (Finset.univ : Finset ↥b), |t i| ≤ Csum * ‖((eD : D) : V3)‖ := by
    calc ∑ i ∈ (Finset.univ : Finset ↥b), |t i| ≤ ∑ i ∈ (Finset.univ : Finset ↥b),
          (‖(LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ)‖ * ‖((eD : D) : V3)‖) :=
          Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (∑ i ∈ (Finset.univ : Finset ↥b),
            ‖(LinearMap.toContinuousLinearMap (hbasis.coord i) : D →L[ℝ] ℝ)‖) * ‖((eD : D) : V3)‖ :=
          (Finset.sum_mul _ _ _).symm
      _ = Csum * ‖((eD : D) : V3)‖ := by rw [hCdef]
  obtain ⟨g, hgdef⟩ : ∃ g : V3 → ℝ, ∀ w, g w = (∑ i ∈ (Finset.univ : Finset ↥b),
      if (u i : V3) = w then -(t i) else 0)
      + (if w = w₀ then ∑ i ∈ (Finset.univ : Finset ↥b), t i else 0) := ⟨_, fun _ => rfl⟩
  -- the zero-sum representation of z - y
  have hrepr : ((eD : D) : V3) = ∑ i ∈ (Finset.univ : Finset ↥b), t i • ((i : D) : V3) := by
    have h4 := congrArg (Submodule.subtype D) (hbasis.sum_repr (eD : D))
    rw [map_sum, hbk] at h4
    simp only [map_smul, Submodule.coe_subtype, Module.Basis.mk_apply] at h4
    rw [h4.symm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hbr : ((Module.Basis.mk hbli hbsp').repr eD) i = t i := by
      rw [← hbk]
      exact (htdef i).symm
    rw [hbr]
  have hsplit : ∑ i ∈ (Finset.univ : Finset ↥b), t i • ((i : D) : V3)
      = (∑ i ∈ (Finset.univ : Finset ↥b), t i) • w₀
        + ∑ i ∈ (Finset.univ : Finset ↥b), (-(t i)) • (u i : V3) := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [hcoec i, vsub_eq_sub, smul_sub])]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul,
      Finset.sum_congr rfl (fun i _ => neg_smul (t i) ((u i : V3))), Finset.sum_neg_distrib,
      sub_eq_add_neg]
  have hA2' : ∀ i : ↥b, ∑ w ∈ T, (if (u i : V3) = w then -(t i) • w else 0)
      = -(t i) • ((u i : V3)) := by
    intro i
    rw [Finset.sum_ite_eq T (u i : V3) (fun w => -(t i) • w), if_pos (hsT (u i : V3) (hui i))]
  have hgvec : ∑ w ∈ T, g w • w = ((eD : D) : V3) := by
    have hgw' : ∀ w ∈ T, g w • w = (∑ i ∈ (Finset.univ : Finset ↥b),
        if (u i : V3) = w then -(t i) • w else 0)
        + (if w = w₀ then (∑ i ∈ (Finset.univ : Finset ↥b), t i) • w else 0) := by
      intro w _
      rw [hgdef w, add_smul, Finset.sum_smul]
      simp only [ite_smul, zero_smul]
    rw [Finset.sum_congr rfl (fun w hw => hgw' w hw),
      Finset.sum_add_distrib, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hA2' i)]
    rw [Finset.sum_ite_eq' T w₀ (fun w => (∑ i ∈ (Finset.univ : Finset ↥b), t i) • w),
      if_pos hw₀T]
    rw [add_comm, ← hsplit, ← hrepr]
  have hsumg : ∑ w ∈ T, g w = 0 := by
    have hA' : ∀ i : ↥b, ∑ w ∈ T, (if (u i : V3) = w then -(t i) else 0) = -(t i) := by
      intro i
      rw [Finset.sum_ite_eq T (u i : V3) (fun _ => -(t i)), if_pos (hsT (u i : V3) (hui i))]
    have hA : ∑ w ∈ T, (∑ i ∈ (Finset.univ : Finset ↥b), if (u i : V3) = w then -(t i) else 0)
        = ∑ i ∈ (Finset.univ : Finset ↥b), -(t i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hA' i)
    have hB : ∑ w ∈ T, (if w = w₀ then ∑ i ∈ (Finset.univ : Finset ↥b), t i else 0)
        = ∑ i ∈ (Finset.univ : Finset ↥b), t i := by
      rw [Finset.sum_ite_eq' T w₀ (fun _ => ∑ i ∈ (Finset.univ : Finset ↥b), t i),
        if_pos hw₀T]
    rw [Finset.sum_congr rfl (fun w (_ : w ∈ T) => by rw [hgdef w])]
    rw [Finset.sum_add_distrib, hA, hB, Finset.sum_neg_distrib]
    ring
  -- nonnegativity of the combined coefficients
  have hgw : ∀ w : V3, |g w| ≤ 2 * Csum * ‖((eD : D) : V3)‖ := by
    intro w
    have h1 : |g w| ≤ |∑ i ∈ (Finset.univ : Finset ↥b), if (u i : V3) = w then -(t i) else 0|
        + |if w = w₀ then ∑ i ∈ (Finset.univ : Finset ↥b), t i else 0| := by
      rw [hgdef w]
      exact abs_add_le _ _
    have h2 : |∑ i ∈ (Finset.univ : Finset ↥b), if (u i : V3) = w then -(t i) else 0|
        ≤ ∑ i ∈ (Finset.univ : Finset ↥b), |t i| := by
      refine le_trans (Finset.abs_sum_le_sum_abs
        (fun i => if (u i : V3) = w then -(t i) else 0) Finset.univ) ?_
      have hpi : ∀ i : ↥b, |if (u i : V3) = w then -(t i) else 0| ≤ |t i| := by
        intro i
        by_cases hic : (u i : V3) = w
        · rw [if_pos hic, abs_neg]
        · rw [if_neg hic, abs_zero]
          exact abs_nonneg (t i)
      exact Finset.sum_le_sum (fun i _ => hpi i)
    have h4 : |if w = w₀ then ∑ i ∈ (Finset.univ : Finset ↥b), t i else 0|
        ≤ |∑ i ∈ (Finset.univ : Finset ↥b), t i| := by
      by_cases hc : w = w₀
      · rw [if_pos hc]
      · rw [if_neg hc]
        norm_num
    have h5 : |∑ i ∈ (Finset.univ : Finset ↥b), t i|
        ≤ ∑ i ∈ (Finset.univ : Finset ↥b), |t i| :=
      Finset.abs_sum_le_sum_abs (fun i => t i) Finset.univ
    calc |g w| ≤ ∑ i ∈ (Finset.univ : Finset ↥b), |t i|
          + ∑ i ∈ (Finset.univ : Finset ↥b), |t i| := by linarith
      _ ≤ Csum * ‖((eD : D) : V3)‖ + Csum * ‖((eD : D) : V3)‖ := by linarith
      _ = 2 * Csum * ‖((eD : D) : V3)‖ := by ring
  have hcoeffpos : ∀ w ∈ T, 0 ≤ f w + g w := by
    intro w hw
    have hkey : |g w| < f w := by
      have hm : 0 < 2 * (Csum + 1) := by linarith
      have hbridge : 2 * Csum * ‖((eD : D) : V3)‖
          ≤ 2 * (Csum + 1) * ‖((eD : D) : V3)‖ := by
        nlinarith [hCpos, norm_nonneg ((eD : D) : V3)]
      have hlt : 2 * (Csum + 1) * ‖((eD : D) : V3)‖
          < 2 * (Csum + 1) * (f wδ / (2 * (Csum + 1))) :=
        mul_lt_mul_of_pos_left heDdist hm
      have hle : 2 * (Csum + 1) * (f wδ / (2 * (Csum + 1))) ≤ f wδ := by
        rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ hm]
      calc |g w| ≤ 2 * Csum * ‖((eD : D) : V3)‖ := hgw w
        _ ≤ 2 * (Csum + 1) * ‖((eD : D) : V3)‖ := hbridge
        _ < 2 * (Csum + 1) * (f wδ / (2 * (Csum + 1))) := hlt
        _ ≤ f wδ := hle
        _ ≤ f w := hwδmin w hw
    have habs := abs_lt.1 hkey
    linarith
  have hcoeffsum : ∑ w ∈ T, (f w + g w) = 1 := by
    rw [Finset.sum_add_distrib, hone, hsumg]
    ring
  -- final assembly
  have hjoin : ∑ w ∈ T, g w • w + ∑ w ∈ T, f w • w = ∑ w ∈ T, (f w + g w) • w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w (_ : w ∈ T) =>
      (add_smul (g w) (f w) w).symm.trans (congrArg (fun r => r • w) (add_comm (g w) (f w))))
  have hzexp : z = ∑ w ∈ T, (f w + g w) • w := by
    have h1 : z = (z -ᵥ y) + y := by rw [vsub_eq_sub]; exact (sub_add_cancel z y).symm
    have h2 : (z -ᵥ y) = ((eD : D) : V3) := heDcoe.symm
    rw [h1, h2, ← hgvec, hy]
    rw [hjoin]
  have hzcm : T.centerMass (fun w => f w + g w) id = ∑ w ∈ T, (f w + g w) • w := by
    simp [Finset.centerMass, hcoeffsum]
  rw [hzexp, ← hzcm]
  exact Finset.centerMass_mem_convexHull T (fun w hw => hcoeffpos w hw)
    (by rw [hcoeffsum]; norm_num) (fun w hw => hTsub w hw)

/-- HOL `NOT_COLLINEAR_AFF_DIM_2` (counting_spheres.hl:3160). GIANT. -/
theorem NOT_COLLINEAR_AFF_DIM_2 (u0 u1 u2 : V3) (h : ¬ Collinear3 u0 u1 u2) :
    affDim ({u0, u1, u2} : Set V3) = 2 := by
  have hne : ({u0, u1, u2} : Set V3) ≠ ∅ := by
    intro hc
    have hm : u0 ∈ ({u0, u1, u2} : Set V3) := Set.mem_insert u0 ({u1, u2} : Set V3)
    rw [hc] at hm
    exact hm
  have hsub : vectorSpan ℝ ({u0, u1, u2} : Set V3) ≤
      Submodule.span ℝ ({u0 - u1, u0 - u2} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert u0 ({u1, u2} : Set V3)),
      Submodule.span_le]
    rintro d ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · show x -ᵥ x ∈ Submodule.span ℝ ({x - u1, x - u2} : Set V3)
      rw [vsub_self]
      exact Submodule.zero_mem _
    · show u0 -ᵥ x ∈ Submodule.span ℝ ({u0 - x, u0 - u2} : Set V3)
      exact Submodule.subset_span (Set.mem_insert (u0 - x) {u0 - u2})
    · show u0 -ᵥ x ∈ Submodule.span ℝ ({u0 - u1, u0 - x} : Set V3)
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton (u0 - x)))
  have hle2 : (Module.finrank ℝ (vectorSpan ℝ ({u0, u1, u2} : Set V3)) : ℕ) ≤ 2 := by
    calc Module.finrank ℝ (vectorSpan ℝ ({u0, u1, u2} : Set V3))
        ≤ Module.finrank ℝ (Submodule.span ℝ ({u0 - u1, u0 - u2} : Set V3)) :=
          Submodule.finrank_mono hsub
      _ ≤ 2 := by
          refine le_trans (finrank_span_le_card (R := ℝ) (M := V3)
            (s := ({u0 - u1, u0 - u2} : Set V3))) ?_
          have hncard : ({u0 - u1, u0 - u2} : Set V3).toFinset.card
              ≤ ({u0 - u2} : Set V3).ncard + 1 := by
            have h1 : ({u0 - u1, u0 - u2} : Set V3).ncard
                ≤ ({u0 - u2} : Set V3).ncard + 1 :=
              Set.ncard_insert_le (u0 - u1) ({u0 - u2} : Set V3)
            have h3 : ({u0 - u1, u0 - u2} : Set V3).ncard
                = ({u0 - u1, u0 - u2} : Set V3).toFinset.card :=
              Set.ncard_eq_toFinset_card' _
            omega
          have h4 : ({u0 - u2} : Set V3).ncard = 1 := Set.ncard_singleton _
          omega
  rw [affDim, if_neg hne]
  have hge : ¬ (Module.finrank ℝ (vectorSpan ℝ ({u0, u1, u2} : Set V3)) ≤ 1) := fun h1 =>
    h (show Collinear ℝ ({u0, u1, u2} : Set V3) from
      (collinear_iff_finrank_le_one (s := ({u0, u1, u2} : Set V3))).2 h1)
  push_neg at hge
  have h2 : (2:ℤ) ≤ (Module.finrank ℝ (vectorSpan ℝ ({u0, u1, u2} : Set V3)) : ℤ) :=
    by exact_mod_cast hge
  have hle : (Module.finrank ℝ (vectorSpan ℝ ({u0, u1, u2} : Set V3)) : ℤ) ≤ 2 :=
    by exact_mod_cast hle2
  omega

/-- HOL `FACET_AFF_DIM_2` (counting_spheres.hl:3171). GIANT. -/
theorem FACET_AFF_DIM_2 (p f : Set V3) (hp : polyhedron p)
    (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p) : affDim f = 2 := by
  -- `0 ∈ interior p` forces `p` full-dimensional, hence `affDim p = 3`; the
  -- facet equation `affDim f = affDim p - 1` finishes.
  have hap : affineSpan ℝ p = ⊤ := by
    have h1 : affineSpan ℝ (interior p) = ⊤ :=
      isOpen_interior.affineSpan_eq_top ⟨(0 : V3), hi⟩
    rw [eq_top_iff, ← h1]
    exact affineSpan_mono ℝ interior_subset
  have hvtop : vectorSpan ℝ p = ⊤ := by
    first
      | rw [← direction_affineSpan ℝ p, hap, AffineSubspace.direction_top]
      | rw [← direction_affineSpan ℝ p, hap, direction_top]
      | rw [← AffineSubspace.direction_affineSpan ℝ p, hap,
          AffineSubspace.direction_top]
  have hpne : p ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨(0 : V3), interior_subset hi⟩
  have hpd : affDim p = 3 := by
    rw [affDim, if_neg hpne, hvtop, finrank_top]
    exact_mod_cast finrank_euclideanSpace_fin
  rw [hf.2.2, hpd]
  norm_num

/-- HOL `CONE0_FCHANGED_AFF_GT` (counting_spheres.hl:3185). GIANT. -/
theorem CONE0_FCHANGED_AFF_GT (s : Set V3) (hf : s.Finite) (h : 1 < s.ncard)
    (h0 : (0 : V3) ∉ s) : cone0P22 0 s ⊆ fchanged (convexHull ℝ s) := by
  -- Filled (kit wave): transport `v = (1 - f 0) • v₁` with `1 - f 0 > 0`
  -- (nonapex point `x'` via `h : 1 < s.ncard`), rescaled coefficients
  -- `g w = f w / (1 - f 0)` give `v₁ ∈ affGt ∅ s`, closed by
  -- AFF_GT_RELATIVE_INTERIOR + the `fchanged` anon.

  rintro v ⟨f, hfin, hv, hpos, hone⟩
  set T := hfin.toFinset with hTdef
  have hfinmem : ∀ w ∈ T, w ∈ ({0} ∪ s) := fun w hw => (Set.Finite.mem_toFinset hfin).mp hw
  have h0T : (0:V3) ∈ T := (Set.Finite.mem_toFinset hfin).mpr (Set.mem_union_left _ (Set.mem_singleton 0))
  have h0' : (0:V3) ∉ hf.toFinset := fun hmem =>
    h0 (by have := (Set.Finite.mem_toFinset hf).mp hmem; simpa using this)
  have hsT : ∀ w ∈ s, w ∈ T := fun w hw =>
    (Set.Finite.mem_toFinset hfin).mpr (Set.mem_union_right _ hw)
  have hTs : ∀ w ∈ T, w ≠ 0 → w ∈ s := by
    intro w hw hw0
    rcases hfinmem w hw with hw0' | hws
    · exact absurd hw0' hw0
    · exact hws
  have hTeq : T = insert 0 hf.toFinset := by
    refine Finset.ext fun w => ?_
    constructor
    · intro hw
      have hw' := hfinmem w hw
      rcases hw' with hw0 | hws
      · exact Finset.mem_insert.2 (Or.inl hw0)
      · exact Finset.mem_insert.2 (Or.inr ((Set.Finite.mem_toFinset hf).mpr hws))
    · intro hw
      have hw' := Finset.mem_insert.1 hw
      rcases hw' with hw0 | hw
      · exact (Set.Finite.mem_toFinset hfin).mpr (Or.inl hw0)
      · exact (Set.Finite.mem_toFinset hfin).mpr (Or.inr ((Set.Finite.mem_toFinset hf).mp hw))
  -- a nonapex point of s
  have hsne : s ≠ ∅ := by
    intro hc
    rw [hc] at h
    simp at h
  obtain ⟨x', hx'⟩ := Set.nonempty_iff_ne_empty.mpr hsne
  have hx'T : x' ∈ hf.toFinset := by
    refine (Set.Finite.mem_toFinset hf).mpr ?_
    simpa using hx'
  -- 1 - f 0 > 0
  have honeE : ∑ w ∈ hf.toFinset, f w = 1 - f 0 := by
    have h1 := hone
    rw [hTeq, Finset.sum_insert h0'] at h1
    linarith
  have hEx' : f x' ≤ ∑ w ∈ hf.toFinset, f w :=
    Finset.single_le_sum
      (fun w hw => le_of_lt (hpos w (by
        simpa using (Set.Finite.mem_toFinset hf).mp hw)))
      hx'T
  have hfx' : 0 < f x' := hpos x' hx'
  have h1a : 0 < 1 - f 0 := by
    rw [← honeE]
    exact lt_of_lt_of_le hfx' hEx'
  -- the rescaled coefficients give a relative-interior point
  have hvenz : (1 - f 0) ≠ 0 := ne_of_gt h1a
  set g : V3 → ℝ := fun w => f w / (1 - f 0) with hgdef
  have hgpos : ∀ w ∈ s, 0 < g w := fun w hw => div_pos (hpos w hw) h1a
  have hgsum : ∑ w ∈ hf.toFinset, g w = 1 := by
    rw [hgdef, ← Finset.sum_div, honeE]
    exact div_self hvenz
  have hfinU : ((∅ : Set V3) ∪ s).Finite := by simpa using hf
  have hUeq : hfinU.toFinset = hf.toFinset := by
    refine Finset.ext fun w => ?_
    rw [Set.Finite.mem_toFinset hfinU, Set.Finite.mem_toFinset hf]
    simp
  -- v = (1 - f 0) • v1 where v1 is the relative-interior point
  have hveq : v = (1 - f 0) • ∑ w ∈ hfinU.toFinset, g w • w := by
    rw [hUeq, hgdef, Finset.smul_sum]
    have h2' : ∑ w ∈ hf.toFinset, (1 - f 0) • (g w • w)
        = ∑ w ∈ hf.toFinset, ((1 - f 0) * (f w / (1 - f 0))) • w := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      rw [hgdef, smul_smul]
    have h2 : ∑ w ∈ hf.toFinset, ((1 - f 0) * (f w / (1 - f 0))) • w
        = ∑ w ∈ hf.toFinset, f w • w :=
      Finset.sum_congr rfl (fun w hw => by
        rw [mul_div_cancel₀ (f w) hvenz])
    have h3 : ∑ w ∈ T, f w • w = ∑ w ∈ hf.toFinset, f w • w := by
      rw [hTeq, Finset.sum_insert h0', smul_zero, zero_add]
    rw [h2', h2, ← h3]
    exact hv
  have hgsumU : ∑ w ∈ hfinU.toFinset, g w = 1 := by rw [hUeq]; exact hgsum
  have v1mem : (∑ w ∈ hfinU.toFinset, g w • w) ∈ intrinsicInterior ℝ (convexHull ℝ s) :=
    AFF_GT_RELATIVE_INTERIOR s hf h ⟨g, hfinU, rfl, hgpos, hgsumU⟩
  refine ⟨∑ w ∈ hfinU.toFinset, g w • w, 1 - f 0, hveq, v1mem, h1a⟩

/-- HOL `CONE0_FCHANGED` (counting_spheres.hl:3288). GIANT. -/
theorem CONE0_FCHANGED (p f : Set V3) (u0 u1 u2 : V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p)
    (hc : ¬ Collinear3 u0 u1 u2) (hsub : {u0, u1, u2} ⊆ f) :
    cone0P22 0 {u0, u1, u2} ⊆ fchanged f := by
  have hfne : f ≠ p := by
    intro hcon
    have hdim := hf.2.2
    rw [hcon] at hdim
    omega
  have h0f : (0 : V3) ∉ f := by
    have hdisj := faceOf_disjoint_interior hf.1 hfne
    exact fun hmem => Set.disjoint_left.1 hdisj hmem hi
  have h0s : (0 : V3) ∉ ({u0, u1, u2} : Set V3) := fun hmem => h0f (hsub hmem)
  have hu01 : u0 ≠ u1 := fun he => hc (collinear3_of_eq he.symm)
  have hfin : ({u0, u1, u2} : Set V3).Finite := by
    exact (Set.finite_singleton u2).insert u1 |>.insert u0
  have hcard : 1 < ({u0, u1, u2} : Set V3).ncard := by
    have h2 : ({u0, u1} : Set V3).ncard ≤ ({u0, u1, u2} : Set V3).ncard :=
      Set.ncard_le_ncard (by intro x hx; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx ⊢; tauto) hfin
    have hp2 : ({u0, u1} : Set V3).ncard = 2 := Set.ncard_pair hu01
    omega
  -- convex hull subset, affine span equality, relative interior inclusion
  have hconvsub : convexHull ℝ ({u0, u1, u2} : Set V3) ⊆ f :=
    convexHull_min hsub hf.1.2.1
  have hfne' : f ≠ ∅ := hf.2.1
  have hfdim : affDim f = 2 := FACET_AFF_DIM_2 p f hp hi hf
  have hsd : affDim ({u0, u1, u2} : Set V3) = 2 := NOT_COLLINEAR_AFF_DIM_2 u0 u1 u2 hc
  have hfr : Module.finrank ℝ (vectorSpan ℝ f) = 2 := by
    rw [affDim, if_neg hfne'] at hfdim
    exact_mod_cast hfdim
  have hsne : ({u0, u1, u2} : Set V3) ≠ ∅ := by
    intro h0
    have hm : u0 ∈ ({u0, u1, u2} : Set V3) := by simp
    rw [h0] at hm
    exact hm
  have hsr : Module.finrank ℝ (vectorSpan ℝ ({u0, u1, u2} : Set V3)) = 2 := by
    rw [affDim, if_neg hsne] at hsd
    exact_mod_cast hsd
  have hdirle : vectorSpan ℝ ({u0, u1, u2} : Set V3) ≤ vectorSpan ℝ f :=
    vectorSpan_mono ℝ hsub
  have hdireq : vectorSpan ℝ ({u0, u1, u2} : Set V3) = vectorSpan ℝ f :=
    Submodule.eq_of_le_of_finrank_eq hdirle (by rw [hsr, hfr])
  have haffeq : affineSpan ℝ ({u0, u1, u2} : Set V3) = affineSpan ℝ f := by
    have hle : affineSpan ℝ ({u0, u1, u2} : Set V3) ≤ affineSpan ℝ f :=
      affineSpan_mono ℝ hsub
    have hmem : u0 ∈ affineSpan ℝ ({u0, u1, u2} : Set V3) :=
      subset_affineSpan ℝ _ (by simp)
    have hmemf : u0 ∈ affineSpan ℝ f := hle hmem
    rw [AffineSubspace.eq_iff_direction_eq_of_mem hmem hmemf]
    rw [direction_affineSpan, direction_affineSpan]
    exact hdireq
  have haffeqCH : affineSpan ℝ (convexHull ℝ ({u0, u1, u2} : Set V3)) = affineSpan ℝ f := by
    rw [affineSpan_convexHull, haffeq]
  have hrint : intrinsicInterior ℝ (convexHull ℝ ({u0, u1, u2} : Set V3)) ⊆
      intrinsicInterior ℝ f := by
    intro x hx
    rw [mem_rint_iff] at hx ⊢
    obtain ⟨hxconv, ε, hε, hball⟩ := hx
    refine ⟨hconvsub hxconv, ε, hε, ?_⟩
    rw [← haffeqCH]
    exact fun y hy => hconvsub (hball hy)
  refine subset_trans (CONE0_FCHANGED_AFF_GT _ hfin hcard h0s) ?_
  rintro x ⟨v1, t, hv, hv1, ht⟩
  exact ⟨v1, t, hv, hrint hv1, ht⟩

/-! ### Azim axis bridge (private helpers for `collinear_translate_axis`/`azim_axis`)

The azimuth `azim v w w1 w2` is stable along its axis line: translating the
base to the origin (`p22_azim_trans`, flyspeck AZIM_TRANSLATION) and shifting
the measured points by a multiple of the axis vector (`p22_azim_axis_shift`)
both preserve it, the latter because the `AzimSpec` witnesses only change by
adding the shift to the axis components `h1`/`h2`. -/

/-- flyspeck `AZIM_TRANSLATION` (azim is translation invariant), rebuilt from
`Kepler.Geom.WedgeVolume`'s private route. -/
private theorem p22_azim_trans (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  have hcol : ∀ y z : V3, Collinear3 x a y ↔ Collinear3 0 (a - x) (y - x) := by
    intro y z
    by_cases h : a = x
    · rw [h]
      simp only [sub_self]
      constructor <;> intro _ <;> exact collinear3_of_eq rfl
    · have h' : a - x ≠ 0 := sub_ne_zero.mpr h
      rw [collinear3_iff_smul h, collinear3_iff_smul h']
      simp only [sub_zero]
  unfold azim
  rw [hcol b c, hcol c c]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) :=
    funext fun _ => by
      unfold AzimSpec
      simp only [sub_zero, sub_ne_zero]
      have hd : dist a x = dist (a - x) 0 := by rw [dist_eq_norm, dist_eq_norm, sub_zero]
      rw [hd]
  rw [hpred]

/-- `Collinear3 0 a p` is stable under shifting `p` along the axis `a`. -/
private theorem p22_collinear3_axis_shift {a p : V3} (s : ℝ) :
    Collinear3 0 a p ↔ Collinear3 0 a (p + s • a) := by
  by_cases ha : a = 0
  · subst ha
    constructor <;> intro _ <;> exact collinear3_of_eq rfl
  · rw [collinear3_iff_smul ha, collinear3_iff_smul ha]
    simp only [sub_zero]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c + s, by rw [hc]; module⟩
    · rintro ⟨c, hc⟩
      exact ⟨c - s, by rw [sub_smul, ← hc]; module⟩

/-- The `AzimSpec` witnesses only change their axis components under an
axis-parallel shift of the measured points. -/
private theorem p22_azimSpec_axis_shift {a p q : V3} {θ : ℝ} (s : ℝ) :
    AzimSpec 0 a p q θ ↔ AzimSpec 0 a (p + s • a) (q + s • a) θ := by
  unfold AzimSpec
  constructor
  · rintro ⟨hle, hlt, h1, h2, hframe⟩
    refine ⟨hle, hlt, h1 + s, h2 + s, ?_⟩
    intro e1 e2 e3 hon hax hw
    obtain ⟨psi, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframe e1 e2 e3 hon hax hw
    have rep1 : (p + s • a) - 0 =
        (r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 + (h1 + s) • (a - 0) := by
      rw [sub_zero, sub_zero] at hrep1
      rw [sub_zero, sub_zero, hrep1, add_assoc, ← add_smul]
    have rep2 : (q + s • a) - 0 =
        (r2 * Real.cos (psi + θ)) • e1 + (r2 * Real.sin (psi + θ)) • e2 + (h2 + s) • (a - 0) := by
      rw [sub_zero, sub_zero] at hrep2
      rw [sub_zero, sub_zero, hrep2, add_assoc, ← add_smul]
    exact ⟨psi, r1, r2, rep1, rep2, hr1, hr2⟩
  · rintro ⟨hle, hlt, h1, h2, hframe⟩
    refine ⟨hle, hlt, h1 - s, h2 - s, ?_⟩
    intro e1 e2 e3 hon hax hw
    obtain ⟨psi, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframe e1 e2 e3 hon hax hw
    have rep1 : p - 0 =
        (r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 + (h1 - s) • (a - 0) := by
      rw [sub_zero, sub_zero] at hrep1
      rw [sub_zero, sub_zero, sub_smul, ← add_sub_assoc, ← hrep1, add_sub_cancel_right]
    have rep2 : q - 0 =
        (r2 * Real.cos (psi + θ)) • e1 + (r2 * Real.sin (psi + θ)) • e2 + (h2 - s) • (a - 0) := by
      rw [sub_zero, sub_zero] at hrep2
      rw [sub_zero, sub_zero, sub_smul, ← add_sub_assoc, ← hrep2, add_sub_cancel_right]
    exact ⟨psi, r1, r2, rep1, rep2, hr1, hr2⟩

/-- `azim 0 a p q` is invariant under shifting the measured points along the
axis `a` (degenerate and nondegenerate branches agree). -/
private theorem p22_azim_axis_shift (a p q : V3) (s : ℝ) :
    azim 0 a p q = azim 0 a (p + s • a) (q + s • a) := by
  have hc : (Collinear3 0 a p ∨ Collinear3 0 a q) ↔
      (Collinear3 0 a (p + s • a) ∨ Collinear3 0 a (q + s • a)) :=
    or_congr (p22_collinear3_axis_shift s) (p22_collinear3_axis_shift s)
  have hpred : AzimSpec 0 a p q = AzimSpec 0 a (p + s • a) (q + s • a) :=
    funext fun _ => propext (p22_azimSpec_axis_shift s)
  by_cases hdeg : Collinear3 0 a p ∨ Collinear3 0 a q
  · unfold azim
    rw [if_pos hdeg, if_pos (hc.mp hdeg)]
  · unfold azim
    rw [if_neg hdeg, if_neg (hc.not.mp hdeg), hpred]

/-- HOL `collinear_translate_axis` (counting_spheres.hl:3332). Filled: both
sides reduce, via `collinear3_iff_smul`, to `u2 ∈ span ℝ (u1 - t•u1)`; the
degenerate case `u1 = t•u1` is trivial and the scalar-fraction bookkeeping
`t•u1 = (t/(1-t)) • (u1 - t•u1)` is done once as `haxis`. -/
theorem collinear_translate_axis (t : ℝ) (u1 u2 : V3) :
    Collinear3 (t • u1) u1 u2 ↔ Collinear3 0 (u1 - t • u1) u2 := by
  by_cases ha : u1 - t • u1 = 0
  · constructor
    · intro _
      exact collinear3_of_eq ha
    · intro _
      exact collinear3_of_eq (sub_eq_zero.mp ha)
  · have hne : u1 ≠ t • u1 := fun he => ha (by rw [← he]; exact sub_self u1)
    rw [collinear3_iff_smul hne, collinear3_iff_smul ha]
    simp only [sub_zero]
    have h1v : u1 - t • u1 = (1 - t) • u1 := by module
    have ht : (1:ℝ) - t ≠ 0 := by
      intro hcon
      rw [h1v, hcon, zero_smul] at ha
      exact ha rfl
    have haxis : t • u1 = (t / (1 - t)) • (u1 - t • u1) := by
      rw [h1v, smul_smul]
      congr 1
      field_simp
    have haxis' : (t / (1 - t)) • (u1 - t • u1) = t • u1 := haxis.symm
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c + t / (1 - t), ?_⟩
      rw [add_smul, haxis', ← hc, sub_add_cancel]
    · rintro ⟨c, hc⟩
      refine ⟨c - t / (1 - t), ?_⟩
      rw [sub_smul, haxis', hc]

/-- HOL `azim_axis` (counting_spheres.hl:3347). Filled: translate the base
`t•u1` to the origin (`p22_azim_trans`), then shift the measured points `u`,
`w` back along the axis `u1 - t•u1` by `-t/(1-t)` (`p22_azim_axis_shift`),
using `t•u1 = (t/(1-t)) • (u1 - t•u1)`.  The non-collinearity hypotheses
guarantee only nondegeneracy; the identity itself is unconditional. -/
theorem azim_axis (t : ℝ) (u1 u w : V3)
    (h1 : ¬ Collinear3 (t • u1) u1 u) (h2 : ¬ Collinear3 (t • u1) u1 w) :
    azim (t • u1) u1 u w = azim 0 (u1 - t • u1) u w := by
  have hne : u1 - t • u1 ≠ 0 := by
    intro he
    apply h1
    rw [← sub_eq_zero.mp he]
    exact collinear3_of_eq rfl
  have h1v : u1 - t • u1 = (1 - t) • u1 := by module
  have ht : (1:ℝ) - t ≠ 0 := by
    intro hcon
    rw [h1v, hcon, zero_smul] at hne
    exact hne rfl
  have haxis : t • u1 = (t / (1 - t)) • (u1 - t • u1) := by
    rw [h1v, smul_smul]
    congr 1
    field_simp
  have haxis' : (t / (1 - t)) • (u1 - t • u1) = t • u1 := haxis.symm
  have e1 : u - t • u1 = u + (-(t / (1 - t))) • (u1 - t • u1) := by
    rw [neg_smul, haxis']; abel
  have e2 : w - t • u1 = w + (-(t / (1 - t))) • (u1 - t • u1) := by
    rw [neg_smul, haxis']; abel
  calc azim (t • u1) u1 u w
      = azim 0 (u1 - t • u1) (u - t • u1) (w - t • u1) := p22_azim_trans _ _ _ _
    _ = azim 0 (u1 - t • u1)
          (u + (-(t / (1 - t))) • (u1 - t • u1))
          (w + (-(t / (1 - t))) • (u1 - t • u1)) := by rw [e1, e2]
    _ = azim 0 (u1 - t • u1) u w :=
          (p22_azim_axis_shift (u1 - t • u1) u w (-(t / (1 - t)))).symm


/-- HOL `rcone_def_alt` (counting_spheres.hl:4561), local copy: the original is
declared later in the file than `EUSOTYP2_general`. -/
private theorem p22w7_rcone_def_alt (v : V3) (t : ℝ) (p : V3) :
    p ∈ rconeGt 0 v t ↔ ‖p‖ * ‖v‖ * t < p ⬝ᵥ v := by
  simp [rconeGt, dist_zero_right]

/-- `arcV 0 p v` is Mathlib's vector angle, local copy (the original
`p22_arcV_eq_angle` is declared later in the file). -/
private theorem p22w7_arcV_eq_angle (p v : V3) :
    arcV 0 p v = InnerProductGeometry.angle p v := by
  rw [arcV, InnerProductGeometry.angle, dist_zero_right, dist_zero_right]
  congr 1
  rw [← inner_eq_dot]
  simp

/-- `V3` affine-hull transfer for a facet contained in a hyperplane: every point
of the hyperplane lies in the affine hull of the facet. -/
private theorem p22w7_mem_affineSpan_of_mem_hyperplane {P c : Set V3} {v : V3} {b : ℝ}
    (hp : polyhedron P) (hi : (0 : V3) ∈ interior P) (hf : FacetOf c P)
    (hcA : c ⊆ {p : V3 | p ⬝ᵥ v = b}) (hv : v ≠ 0) {u0 : V3}
    (hu0 : u0 ∈ {p : V3 | p ⬝ᵥ v = b}) : u0 ∈ (affineSpan ℝ c : Set V3) := by
  classical
  have hHne : ({p : V3 | p ⬝ᵥ v = b} : Set V3) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨u0, hu0⟩
  have hdimc : Module.finrank ℝ (vectorSpan ℝ c) = 2 := by
    have h := FACET_AFF_DIM_2 P c hp hi hf
    rw [affDim, if_neg hf.2.1] at h
    exact_mod_cast h
  have hdimH : Module.finrank ℝ (vectorSpan ℝ ({p : V3 | p ⬝ᵥ v = b})) = 2 := by
    have hset : ({p : V3 | p ⬝ᵥ v = b} : Set V3) = {x : V3 | v ⬝ᵥ x = b} := by
      ext p
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, dotProduct_comm]
    have hne : ({x : V3 | v ⬝ᵥ x = b} : Set V3) ≠ ∅ := by
      rw [← hset]
      exact hHne
    have h := affDim_hyperplane hv b
    rw [affDim, if_neg hne] at h
    rw [hset]
    exact_mod_cast h
  have hdir : (affineSpan ℝ c).direction
      = (affineSpan ℝ ({p : V3 | p ⬝ᵥ v = b})).direction := by
    rw [direction_affineSpan, direction_affineSpan]
    exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hcA) (by rw [hdimc, hdimH])
  have hST : (affineSpan ℝ c : AffineSubspace ℝ V3) ≤
      affineSpan ℝ ({p : V3 | p ⬝ᵥ v = b}) :=
    affineSpan_mono ℝ hcA
  have hsub : (affineSpan ℝ ({p : V3 | p ⬝ᵥ v = b}) : Set V3) ⊆
      (affineSpan ℝ c : Set V3) := by
    intro t ht
    obtain ⟨c0, hc0⟩ := Set.nonempty_iff_ne_empty.mpr hf.2.1
    have hc0S : c0 ∈ (affineSpan ℝ c : AffineSubspace ℝ V3) := subset_affineSpan ℝ c hc0
    have hd : t -ᵥ c0 ∈ (affineSpan ℝ c).direction := by
      rw [hdir]
      exact AffineSubspace.vsub_mem_direction ht (hST hc0S)
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hd hc0S
    simpa using hvadd
  exact hsub (subset_affineSpan ℝ _ hu0)

/-- `AzimSpec` is unchanged by shifting the first measured point along the axis
(`h1` absorbs the shift). -/
private theorem p22w7_azimSpec_base_shift {a p q : V3} {θ : ℝ} (s : ℝ) :
    AzimSpec 0 a (p + s • a) q θ ↔ AzimSpec 0 a p q θ := by
  unfold AzimSpec
  constructor
  · rintro ⟨hθ0, hθ1, hA, hB, hsp⟩
    refine ⟨hθ0, hθ1, hA - s, hB, ?_⟩
    intro e1 e2 e3 hON hax hne
    obtain ⟨psi, r1, r2, hp, hq, hr1, hr2⟩ := hsp e1 e2 e3 hON hax hne
    refine ⟨psi, r1, r2, ?_, hq, hr1, hr2⟩
    simp only [sub_zero] at hp hq ⊢
    calc p = (p + s • a) - s • a := by abel
      _ = ((r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 + hA • a) - s • a := by
            rw [hp]
      _ = (r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 + (hA - s) • a := by
            rw [sub_smul]; abel
  · rintro ⟨hθ0, hθ1, hA, hB, hsp⟩
    refine ⟨hθ0, hθ1, hA + s, hB, ?_⟩
    intro e1 e2 e3 hON hax hne
    obtain ⟨psi, r1, r2, hp, hq, hr1, hr2⟩ := hsp e1 e2 e3 hON hax hne
    refine ⟨psi, r1, r2, ?_, hq, hr1, hr2⟩
    simp only [sub_zero] at hp hq ⊢
    calc p + s • a
        = ((r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 + hA • a) + s • a := by
            rw [hp]
      _ = (r1 * Real.cos psi) • e1 + (r1 * Real.sin psi) • e2 + (hA + s) • a := by
            rw [add_smul]; abel

set_option maxHeartbeats 12000000 in
/-- `azim` is unchanged by shifting the first measured point along the axis. -/
private theorem p22w7_azim_base_shift (a p q : V3) (s : ℝ) :
    azim 0 a (p + s • a) q = azim 0 a p q := by
  have hc : (Collinear3 0 a (p + s • a) ∨ Collinear3 0 a q) ↔
      (Collinear3 0 a p ∨ Collinear3 0 a q) :=
    or_congr (p22_collinear3_axis_shift s).symm Iff.rfl
  have hpred : AzimSpec 0 a (p + s • a) q = AzimSpec 0 a p q :=
    funext fun θ => propext (p22w7_azimSpec_base_shift (a := a) (p := p) (q := q) (θ := θ) s)
  by_cases hdeg : Collinear3 0 a (p + s • a) ∨ Collinear3 0 a q
  · unfold azim
    rw [if_pos hdeg, if_pos (hc.mp hdeg)]
  · unfold azim
    rw [if_neg hdeg, if_neg (hc.not.mp hdeg), hpred]

/-- HOL `EUSOTYP2_general` (counting_spheres.hl:3411). GIANT. -/
theorem EUSOTYP2_general (P : Set V3) (c3 : Set V3) (A : Set V3) (n : ℕ) (t : ℝ)
    (u v : V3) (b : ℝ) (hp : polyhedron P) (hb : Bornology.IsBounded P)
    (hi : (0 : V3) ∈ interior P) (hfac : FacetOf c3 P) (hc3A : c3 ⊆ A)
    (hPA : P ∩ A = c3) (hAeq : A = {p : V3 | p ⬝ᵥ v = b})
    (hsize : ({c : Set V3 | FacetOf c c3}).Finite ∧
      ({c : Set V3 | FacetOf c c3}).ncard = n)
    (hbpos : 0 < b) (ht1 : 0 < t) (ht2 : t < 1) (hcv : ¬ Collinear3 0 v u)
    (hsub1 : rconeGt 0 v t ⊆ fchanged c3)
    (hsub2 : rconeGt 0 v t ∩ A ⊆ c3) :
    ∃ g h : ℕ → V3,
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → g i ∈ c3 ∧ Real.cos (arcV 0 v (g i)) = t) ∧
      g (n + 1) = g 1 ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → h i ∈ c3) ∧
      (∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j < k →
        azim 0 v u (g j) < azim 0 v u (g k)) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n →
        azim 0 v (g i) (h i) = azim 0 v (g i) (g (i + 1)) / 2 ∧
        azim 0 v (h i) (g (i + 1)) = azim 0 v (g i) (g (i + 1)) / 2) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n →
        (h i - g i) ⬝ᵥ v = 0 ∧ (h i - g (i + 1)) ⬝ᵥ v = 0 ∧
        (h i - g i) ⬝ᵥ g i = 0 ∧ (h i - g (i + 1)) ⬝ᵥ g (i + 1) = 0) ∧
      1 < n ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 0 v (g i)) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 0 v (h i)) ∧
      (∀ i : ℕ, i ∈ Finset.Icc 1 n → azim 0 v (g i) (g (i + 1)) < Real.pi) := by
  classical
  -- ## 1. The axis vector is nonzero
  have hv : v ≠ 0 := by
    intro h0
    exact hcv (by rw [h0]; exact collinear3_of_eq rfl)
  have hvv : 0 < v ⬝ᵥ v := by
    rw [← norm_sq_eq_dot]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  have hvvne : v ⬝ᵥ v ≠ 0 := ne_of_gt hvv
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnvne : ‖v‖ ≠ 0 := ne_of_gt hnv
  -- ## 2. The three axis points of the reduction
  set u0 : V3 := (b / (v ⬝ᵥ v)) • v with hu0def
  set u1 : V3 := u0 + v with hu1def
  set cc : ℝ := (b - u ⬝ᵥ v) / (v ⬝ᵥ v) with hccdef
  set u2 : V3 := u + cc • v with hu2def
  have hu0dot : u0 ⬝ᵥ v = b := by
    have h1 : (b / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = b := div_mul_cancel₀ b hvvne
    rw [hu0def]
    show ((b / (v ⬝ᵥ v)) • v) ⬝ᵥ v = b
    rw [dotV_smul_left, h1]
  have hu0norm : ‖u0‖ = b / ‖v‖ := by
    have h1 : b / (v ⬝ᵥ v) * ‖v‖ = b / ‖v‖ := by
      rw [← norm_sq_eq_dot v, pow_two]
      field_simp
    rw [hu0def, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hvv), h1]
  have hu2dot : u2 ⬝ᵥ v = b := by
    have h1 : ((b - u ⬝ᵥ v) / (v ⬝ᵥ v)) * (v ⬝ᵥ v) = b - u ⬝ᵥ v :=
      div_mul_cancel₀ _ hvvne
    rw [hu2def]
    show (u + cc • v) ⬝ᵥ v = b
    rw [dotV_add_left, dotV_smul_left, hccdef, h1]
    ring
  have hu1_sub : u1 - u0 = v := by rw [hu1def]; abel
  -- ## 3. Distinctness of the axis points
  have hu1ne : u1 ≠ u0 := by
    rw [hu1def]
    intro hcon
    have h0 : v = 0 := by
      have h' := congrArg (fun x : V3 => x - u0) hcon
      simpa using h'
    exact hv h0
  have hu2ne : u2 ≠ u0 := by
    intro hcon
    apply hcv
    rw [collinear3_iff_smul hv]
    refine ⟨b / (v ⬝ᵥ v) - cc, ?_⟩
    rw [hu2def, hu0def] at hcon
    simp only [sub_zero]
    rw [sub_smul, ← hcon]
    abel
  -- ## 4. The foot `u0` lies on the facet
  have hc3H : c3 ⊆ {p : V3 | p ⬝ᵥ v = b} := by
    intro p hpc
    rw [← hAeq]
    exact hc3A hpc
  have hu0rcone : u0 ∈ rconeGt 0 v t := by
    rw [p22w7_rcone_def_alt, hu0norm, hu0dot, div_mul_cancel₀ b hnvne]
    nlinarith
  have hu0c3 : u0 ∈ c3 := by
    have h1 : u0 ∈ fchanged c3 := hsub1 hu0rcone
    have h2 : u0 ∈ (affineSpan ℝ c3 : Set V3) :=
      p22w7_mem_affineSpan_of_mem_hyperplane hp hi hfac hc3H hv
        (by show u0 ⬝ᵥ v = b; exact hu0dot)
    have h3 : u0 ∈ intrinsicInterior ℝ c3 := by
      rw [← FCHANGED_AFFINE P c3 hp hb hi hfac]
      exact ⟨h1, h2⟩
    exact intrinsicInterior_subset h3
  -- ## 5. The radius disk of `RDISK_R`
  obtain ⟨r, hrpos, hrdisk1, hrdisk2⟩ := RDISK_R v u0 b t hbpos hv hvv ht1 ht2 hu0def
  have hrad' : ∀ p : V3, dist p u0 < r → p ∈ A → p ∈ c3 := by
    intro p hpdist hpA
    have hpA' : p ∈ A := hpA
    have hpb : p ⬝ᵥ v = b := by
      rw [hAeq] at hpA'
      exact hpA'
    exact hsub2 ⟨hrdisk1 p hpdist hpb, hpA⟩
  -- ## 6. The plane equation in EUSOTYP_general's form
  have hAfn : ∀ p : V3, p ∈ A ↔ (p - u0) ⬝ᵥ (u1 - u0) = 0 := by
    intro p
    have h1 : (p - u0) ⬝ᵥ (u1 - u0) = p ⬝ᵥ v - b := by
      have hsub : (p - u0) ⬝ᵥ (u1 - u0) = (p - u0) ⬝ᵥ v := by
        congr 1
        simpa using congrArg (fun x : V3 => (x : Fin 3 → ℝ)) hu1_sub
      rw [hsub]
      show (p - u0) ⬝ᵥ v = p ⬝ᵥ v - b
      rw [dotV_sub_left, hu0dot]
    rw [hAeq, Set.mem_setOf_eq, h1, sub_eq_zero]
  -- ## 7. Apply `EUSOTYP_general` to the facet
  obtain ⟨g, h, hgP, hgc, hhP, hord, hang, hdot, hn1, hgne, hhne, hlt⟩ :=
    EUSOTYP_general c3 A n {c : Set V3 | FacetOf c c3} r u0 u1 u2
      (FACE_OF_POLYHEDRON_POLYHEDRON hp hfac.1) (hb.subset hfac.1.1) hc3A rfl hsize
      hrpos hu2ne hu1ne hu0c3 (by rw [hAeq]; exact hu2dot) hAfn hrad'
  -- ## 8. Transfer `azim` from `(u0, u1)` to `(0, v)`
  have haz : ∀ a c : V3, azim u0 u1 a c = azim 0 v a c := by
    intro a c
    have ha : a - u0 = a + (-(b / (v ⬝ᵥ v))) • v := by
      rw [hu0def, neg_smul]; abel
    have hc : c - u0 = c + (-(b / (v ⬝ᵥ v))) • v := by
      rw [hu0def, neg_smul]; abel
    rw [p22_azim_trans u0 u1 a c, hu1_sub, ha, hc]
    exact (p22_azim_axis_shift v a c (-(b / (v ⬝ᵥ v)))).symm
  -- ## 9. `g` wraps around, so `g (i+1) ∈ c3` for every `i ∈ Icc 1 n`
  have hg_succ : ∀ i : ℕ, i ∈ Finset.Icc 1 n → g (i + 1) ∈ c3 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hlt' : i + 1 ≤ n
    · exact (hgP (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hlt'⟩)).1
    · have hin : i = n := by omega
      rw [hin, hgc]
      exact (hgP 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)).1
  -- ## 10. The ten conclusions
  refine ⟨g, h, ?_, hgc, ?_, ?_, ?_, ?_, hn1, ?_, ?_, ?_⟩
  · -- `cos (arcV 0 v (g i)) = t` from `RDISK_R` at `u0`
    intro i hi
    refine ⟨(hgP i hi).1, ?_⟩
    have hgb : g i ⬝ᵥ v = b := by
      have h' : g i ∈ ({p : V3 | p ⬝ᵥ v = b} : Set V3) := by
        rw [← hAeq]
        exact hc3A (hgP i hi).1
      exact h'
    have hact : arcV 0 u0 (g i) = arcV 0 v (g i) := by
      rw [p22w7_arcV_eq_angle, p22w7_arcV_eq_angle, hu0def]
      exact InnerProductGeometry.angle_smul_left_of_pos v (g i) (div_pos hbpos hvv)
    rw [← hact]
    exact hrdisk2 (g i) (hgP i hi).2 hgb
  · intro i hi
    exact (hhP i hi).1
  · -- the `azim` order is measured from `u` on the plane `A`
    intro j k hj hk hjk
    have h1 : azim u0 u1 u2 (g j) = azim 0 v u (g j) := by
      rw [haz u2 (g j), hu2def]
      exact p22w7_azim_base_shift v u (g j) cc
    have h2 : azim u0 u1 u2 (g k) = azim 0 v u (g k) := by
      rw [haz u2 (g k), hu2def]
      exact p22w7_azim_base_shift v u (g k) cc
    rw [← h1, ← h2]
    exact hord j k hj hk hjk
  · intro i hi
    have h1 : azim u0 u1 (g i) (h i) = azim 0 v (g i) (h i) := haz (g i) (h i)
    have h2 : azim u0 u1 (h i) (g (i + 1)) = azim 0 v (h i) (g (i + 1)) :=
      haz (h i) (g (i + 1))
    have h3 : azim u0 u1 (g i) (g (i + 1)) = azim 0 v (g i) (g (i + 1)) :=
      haz (g i) (g (i + 1))
    rw [← h1, ← h2, ← h3]
    exact hang i hi
  · -- dot conditions: the plane direction and the foot `u0 ∥ v`
    intro i hi
    have hgiv : g i ⬝ᵥ v = b := by
      have h' : g i ∈ ({p : V3 | p ⬝ᵥ v = b} : Set V3) := by
        rw [← hAeq]
        exact hc3A (hgP i hi).1
      exact h'
    have hgi1v : g (i + 1) ⬝ᵥ v = b := by
      have h' : g (i + 1) ∈ ({p : V3 | p ⬝ᵥ v = b} : Set V3) := by
        rw [← hAeq]
        exact hc3A (hg_succ i hi)
      exact h'
    have hhiv : h i ⬝ᵥ v = b := by
      have h' : h i ∈ ({p : V3 | p ⬝ᵥ v = b} : Set V3) := by
        rw [← hAeq]
        exact hc3A (hhP i hi).1
      exact h'
    have hdv1 : (h i - g i) ⬝ᵥ v = 0 := by rw [dotV_sub_left, hhiv, hgiv, sub_self]
    have hdv2 : (h i - g (i + 1)) ⬝ᵥ v = 0 := by
      rw [dotV_sub_left, hhiv, hgi1v, sub_self]
    refine ⟨hdv1, hdv2, ?_, ?_⟩
    · have h1 : (h i - g i) ⬝ᵥ (g i - u0) = 0 := by
        rw [dotProduct_comm]
        exact (hdot i hi).1
      have h2 : (h i - g i) ⬝ᵥ u0 = 0 := by
        rw [hu0def, WithLp.ofLp_smul, dotV_smul_right, hdv1, mul_zero]
      have hsum : (h i - g i) ⬝ᵥ g i
          = (h i - g i) ⬝ᵥ (g i - u0) + (h i - g i) ⬝ᵥ u0 := by
        rw [← dotV_add_right]
        congr 1
        module
      rw [hsum, h1, h2, add_zero]
    · have h1 : (h i - g (i + 1)) ⬝ᵥ (g (i + 1) - u0) = 0 := by
        rw [dotProduct_comm]
        exact (hdot i hi).2
      have h2 : (h i - g (i + 1)) ⬝ᵥ u0 = 0 := by
        rw [hu0def, WithLp.ofLp_smul, dotV_smul_right, hdv2, mul_zero]
      have hsum : (h i - g (i + 1)) ⬝ᵥ g (i + 1)
          = (h i - g (i + 1)) ⬝ᵥ (g (i + 1) - u0) + (h i - g (i + 1)) ⬝ᵥ u0 := by
        rw [← dotV_add_right]
        congr 1
        module
      rw [hsum, h1, h2, add_zero]
  · -- non-collinearity of `g i`: its plane coordinate pins it to `u0`
    intro i hi hcol
    have hgiv : g i ⬝ᵥ v = b := by
      have h' : g i ∈ ({p : V3 | p ⬝ᵥ v = b} : Set V3) := by
        rw [← hAeq]
        exact hc3A (hgP i hi).1
      exact h'
    rw [collinear3_iff_smul hv] at hcol
    obtain ⟨c, hc⟩ := hcol
    have hc' : g i = c • v := by simpa using hc
    have h1 : c * (v ⬝ᵥ v) = b := by
      have h2 : g i ⬝ᵥ v = b := hgiv
      rw [hc'] at h2
      rw [dotV_smul_left] at h2
      exact h2
    have hc_eq : c = b / (v ⬝ᵥ v) := by
      rw [eq_div_iff hvvne]
      exact h1
    have hge : g i = u0 := by rw [hc', hc_eq, hu0def]
    have hd := (hgP i hi).2
    rw [hge, dist_self] at hd
    linarith
  · -- non-collinearity of `h i` (using `h i ≠ u0` from the reduction)
    intro i hi hcol
    have hhiv : h i ⬝ᵥ v = b := by
      have h' : h i ∈ ({p : V3 | p ⬝ᵥ v = b} : Set V3) := by
        rw [← hAeq]
        exact hc3A (hhP i hi).1
      exact h'
    rw [collinear3_iff_smul hv] at hcol
    obtain ⟨c, hc⟩ := hcol
    have hc' : h i = c • v := by simpa using hc
    have h1 : c * (v ⬝ᵥ v) = b := by
      have h2 : h i ⬝ᵥ v = b := hhiv
      rw [hc'] at h2
      rw [dotV_smul_left] at h2
      exact h2
    have hc_eq : c = b / (v ⬝ᵥ v) := by
      rw [eq_div_iff hvvne]
      exact h1
    exact hhne i hi (by rw [hc', hc_eq, hu0def])
  · intro i hi
    rw [← haz (g i) (g (i + 1))]
    exact hlt i hi

/-- `affGt` monotonicity for the `cone0 ⊆ wedge` landing: with a common
underlying finite set, strengthening the free part and weakening the positive
part preserves membership. -/
private theorem p22w1_affGt_subset_union {s t s' t' : Set V3}
    (h : s ∪ t = s' ∪ t') (ht : t' ⊆ t) (hs : s ⊆ s' ∪ t') :
    affGt s t ⊆ affGt s' t' := by
  rintro x ⟨f, hfin, hx, hpos, hsum⟩
  have hfin' : (s' ∪ t').Finite := by rw [← h]; exact hfin
  have hts : hfin'.toFinset = hfin.toFinset := by
    apply Finset.coe_inj.mp
    rw [hfin'.coe_toFinset, hfin.coe_toFinset, ← h]
  refine ⟨f, hfin', ?_, ?_, ?_⟩
  · rw [hts]; exact hx
  · intro w hw; exact hpos w (ht hw)
  · rw [hts]; exact hsum

/-- HOL `CONE0_SUBSET_WEDGE` (counting_spheres.hl:3752). GIANT. -/
theorem CONE0_SUBSET_WEDGE (v u w : V3) (h1 : ¬ Collinear3 0 v u)
    (h2 : ¬ Collinear3 0 v w) (h3 : 0 < azim 0 v u w) (h4 : azim 0 v u w < Real.pi) :
    cone0P22 0 {v, u, w} ⊆ wedge 0 v u w := by
  show cone0P22 0 {v, u, w} ⊆ Kepler.Geom.wedge 0 v u w
  rw [wedge_eq_affGt h1 h2 h3 h4]
  show affGt ({0} : Set V3) {v, u, w} ⊆ affGt ({0, v} : Set V3) {u, w}
  refine p22w1_affGt_subset_union ?_ (by simp) (by simp)
  ext y; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- HOL `CONE0_AFF_GT` (counting_spheres.hl:3770). -/
theorem CONE0_AFF_GT (x : V3) (U : Set V3) : cone0P22 x U = affGt {x} U := rfl

/-- HOL `DISJOINT0_SCALE` (counting_spheres.hl:3778). -/
theorem DISJOINT0_SCALE (t : ℝ) (u0 u1 u2 : V3)
    (hd : Disjoint ({0} : Set V3) {u0, u1, u2}) (ht : t ≠ 0) :
    Disjoint ({0} : Set V3) {t • u0, u1, u2} := by
  have h0 : (0 : V3) ∉ ({u0, u1, u2} : Set V3) := Set.disjoint_singleton_left.mp hd
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl hx
  rcases hx with hx | hx | hx
  · rcases smul_eq_zero.mp hx.symm with hx' | hx'
    · exact ht hx'
    · rw [hx'] at h0
      exact h0 (Set.mem_insert_iff.mpr (Or.inl rfl))
  · exact h0 (by rw [hx]; exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl rfl))))
  · exact h0 (by rw [hx]; exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr rfl))))

/-- HOL `CONE0_SCALE` (counting_spheres.hl:3792). GIANT. -/
theorem CONE0_SCALE (t : ℝ) (u0 u1 u2 : V3)
    (hd : Disjoint ({0} : Set V3) {u0, u1, u2}) (ht : 0 < t) :
    cone0P22 0 {u0, u1, u2} = cone0P22 0 {t • u0, u1, u2} := by
  -- Both sides unfold, via `AFF_GT_1_3`, to the explicit 4-coefficient form;
  -- the `u0`-coefficient rescales by `t` (`f u0 ↦ f u0 / t`), the `vec 0`
  -- apex coefficient absorbs the change in the scalar sum.
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hdis' : Disjoint ({0} : Set V3) {t • u0, u1, u2} := DISJOINT0_SCALE t u0 u1 u2 hd ht0
  show affGt ({0} : Set V3) {u0, u1, u2} = affGt ({0} : Set V3) {t • u0, u1, u2}
  rw [AFF_GT_1_3 (0 : V3) u0 u1 u2 hd, AFF_GT_1_3 (0 : V3) (t • u0) u1 u2 hdis']
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b, c, d, hb, hc, hdd, hsum, hyeq⟩
    refine ⟨1 - b / t - c - d, b / t, c, d, div_pos hb ht, hc, hdd, ?_, ?_⟩
    · linarith
    · rw [hyeq]
      have hbb : b / t * t = b := by field_simp
      have hbc : (b / t) • (t • u0) = b • u0 := by
        rw [smul_smul, hbb]
      simp only [smul_zero, hbc]
  · rintro ⟨a, b, c, d, hb, hc, hdd, hsum, hyeq⟩
    refine ⟨1 - b * t - c - d, b * t, c, d, mul_pos hb ht, hc, hdd, ?_, ?_⟩
    · linarith
    · rw [hyeq]
      have hbc : (b * t) • u0 = b • (t • u0) := (smul_smul b t u0).symm
      simp only [smul_zero, hbc]

/-- `¬ Coplanar {0,u0,u1,u2}` separates each `uᵢ` from the origin (HOL
`Planarity.notcoplanar_disjoint`, counting_spheres.hl:3837 proof step). -/
private theorem p22_notCoplanar_ne0 {u0 u1 u2 : V3}
    (hcp : ¬ Coplanar ({0, u0, u1, u2} : Set V3)) : u0 ≠ 0 ∧ u1 ≠ 0 ∧ u2 ≠ 0 := by
  refine ⟨fun h => hcp ?_, fun h => hcp ?_, fun h => hcp ?_⟩
  · have hset : ({0, u0, u1, u2} : Set V3) = ({u0, u1, u2} : Set V3) := by
      rw [h]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact coplanar_triple u0 u1 u2
  · have hset : ({0, u0, u1, u2} : Set V3) = ({0, u0, u2} : Set V3) := by
      rw [h]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact coplanar_triple 0 u0 u2
  · have hset : ({0, u0, u1, u2} : Set V3) = ({0, u0, u1} : Set V3) := by
      rw [h]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact coplanar_triple 0 u0 u1

/-- Scaling one point by `t ≠ 0` preserves non-coplanarity with the origin
(HOL `COPLANAR_SPECIAL_SCALE`, counting_spheres.hl:3837 proof step). -/
private theorem p22_coplanar_scale {u0 u1 u2 : V3}
    (hcp : ¬ Coplanar ({0, u0, u1, u2} : Set V3)) {t : ℝ} (ht : t ≠ 0) :
    ¬ Coplanar ({0, t • u0, u1, u2} : Set V3) := by
  intro hc
  obtain ⟨a, b, c, hsub⟩ := hc
  have h0 : (0 : V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
  have hx : t • u0 ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
  refine hcp ⟨a, b, c, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp0 | hpt | hpu1 | hpu2
  · rw [hp0]; exact h0
  · -- the plane through `a,b,c` contains `0`, hence is closed under scalars
    have hlm : AffineMap.lineMap (0 : V3) (t • u0) t⁻¹ ∈
        (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) :=
      AffineMap.lineMap_mem (t⁻¹ : ℝ) h0 hx
    have hid : u0 = AffineMap.lineMap (0 : V3) (t • u0) t⁻¹ := by
      rw [AffineMap.lineMap_apply]
      have hvsub : (t • u0) -ᵥ (0 : V3) = t • u0 := by simp only [vsub_eq_sub, sub_zero]
      rw [hvsub, vadd_eq_add, add_zero, smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [hpt, hid]
    exact hlm
  · rw [hpu1]; exact hsub (by simp)
  · rw [hpu2]; exact hsub (by simp)

/-- HOL `NOT_COPLANAR_NOT_COLLINEAR` (counting_spheres.hl:3837 proof step):
`¬ Coplanar {0,u0,u1,u2}` forces the last three points off a common line. -/
private theorem p22_notCollinear3_of_notCoplanar {u0 u1 u2 : V3}
    (hcp : ¬ Coplanar ({0, u0, u1, u2} : Set V3)) : ¬ Collinear3 u0 u1 u2 := by
  intro hc
  apply hcp
  rw [Collinear3, collinear_iff_exists_forall_eq_smul_vadd] at hc
  obtain ⟨p₀, v, hv⟩ := hc
  have hsub3 : ({p₀, p₀ + v} : Set V3) ⊆ ({p₀, p₀ + v, 0} : Set V3) := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
    tauto
  have hmono : ∀ q : V3, q ∈ (affineSpan ℝ ({p₀, p₀ + v} : Set V3) : Set V3) →
      q ∈ (affineSpan ℝ ({p₀, p₀ + v, 0} : Set V3) : Set V3) := by
    intro q hq
    exact affineSpan_mono ℝ hsub3 hq
  have hid (w : V3) (hw : w ∈ ({u0, u1, u2} : Set V3)) :
      ∃ r : ℝ, w = AffineMap.lineMap (p₀ : V3) (p₀ + v) r ∧
        AffineMap.lineMap (p₀ : V3) (p₀ + v) r ∈
          (affineSpan ℝ ({p₀, p₀ + v} : Set V3) : Set V3) := by
    obtain ⟨r, hr⟩ := hv w hw
    refine ⟨r, ?_, AffineMap.lineMap_mem_affineSpan_pair r p₀ (p₀ + v)⟩
    rw [AffineMap.lineMap_apply]
    have hvsub : (p₀ + v) -ᵥ p₀ = v := by simp only [vsub_eq_sub]; abel
    rw [hvsub]
    exact hr
  refine ⟨p₀, p₀ + v, (0 : V3), fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp0 | hpu0 | hpu1 | hpu2
  · rw [hp0]
    exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (by simp))
  · obtain ⟨r, hid0, hlm⟩ := hid u0 (by simp)
    rw [hpu0, hid0]
    exact hmono _ hlm
  · obtain ⟨r, hid1, hlm⟩ := hid u1 (by simp)
    rw [hpu1, hid1]
    exact hmono _ hlm
  · obtain ⟨r, hid2, hlm⟩ := hid u2 (by simp)
    rw [hpu2, hid2]
    exact hmono _ hlm

/-- HOL `CONE0_FCHANGED_SCALE` (counting_spheres.hl:3837). GIANT. -/
theorem CONE0_FCHANGED_SCALE (p f : Set V3) (u0 u1 u2 : V3) (t : ℝ)
    (hp : polyhedron p) (hb : Bornology.IsBounded p) (hi : (0 : V3) ∈ interior p)
    (hf : FacetOf f p) (hcp : ¬ Coplanar ({0, u0, u1, u2} : Set V3))
    (hsub : {t • u0, u1, u2} ⊆ f) (ht : 0 < t) :
    cone0P22 0 {u0, u1, u2} ⊆ fchanged f := by
  -- CONE0_SCALE rescales the cone to `{t•u0, u1, u2}`; the coplanarity kit
  -- feeds the scaled triple to `CONE0_FCHANGED` (HOL proof assembly).
  have ht0 : t ≠ 0 := ne_of_gt ht
  obtain ⟨hu0, hu1, hu2⟩ := p22_notCoplanar_ne0 hcp
  have hd : Disjoint ({0} : Set V3) ({u0, u1, u2} : Set V3) := by
    rw [Set.disjoint_singleton_left]
    intro h0in
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0in
    rcases h0in with h | h | h
    · exact hu0 h.symm
    · exact hu1 h.symm
    · exact hu2 h.symm
  have hcp' : ¬ Coplanar ({0, t • u0, u1, u2} : Set V3) := p22_coplanar_scale hcp ht0
  have hnc : ¬ Collinear3 (t • u0) u1 u2 := p22_notCollinear3_of_notCoplanar hcp'
  rw [CONE0_SCALE t u0 u1 u2 hd ht]
  exact CONE0_FCHANGED p f (t • u0) u1 u2 hp hb hi hf hnc hsub

open Complex MeasureTheory

private theorem p22w4_cexp_sin_im (r : ℝ) : (Complex.exp ((r : ℂ) * Complex.I)).im = Real.sin r :=
  Complex.exp_ofReal_mul_I_im r
private theorem p22w4_exists_combo_of_mem_affineSpan3 {a b c z : V3}
    (hz : z ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ d1 d2 : ℝ, z = a + d1 • (b - a) + d2 • (c - a) := by
  have h1 : z -ᵥ a ∈ vectorSpan ℝ ({a, b, c} : Set V3) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (SetLike.mem_coe.mp hz)
      (mem_affineSpan ℝ (by simp))
  rw [vectorSpan_eq_span_vsub_set_right ℝ
    (by simp : a ∈ ({a, b, c} : Set V3))] at h1
  have hle : Submodule.span ℝ ((· -ᵥ a) '' ({a, b, c} : Set V3)) ≤
      Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    refine Submodule.span_le.mpr ?_
    rintro p ⟨z', hz'set, hp⟩
    dsimp only at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'set
    rcases hz'set with hz' | hz' | hz'
    · rw [← hp, hz', vsub_self]
      exact Submodule.zero_mem _
    · rw [← hp, hz', vsub_eq_sub]
      exact Submodule.subset_span (by simp)
    · rw [← hp, hz', vsub_eq_sub]
      exact Submodule.subset_span (by simp)
  obtain ⟨d1, d2, hd⟩ := Submodule.mem_span_pair.mp (hle h1)
  have hd' : d1 • (b - a) + d2 • (c - a) = z - a := by
    rw [hd, vsub_eq_sub]
  refine ⟨d1, d2, ?_⟩
  calc z = a + (z - a) := by abel
    _ = a + (d1 • (b - a) + d2 • (c - a)) := by rw [hd']
    _ = a + d1 • (b - a) + d2 • (c - a) := by abel

/-- 共面提取的抽象 ℂ 核心：两组实系数组合共用一对复数 P、Q，且轴向组合
为零、w 侧组合非零时，v 侧组合是 w 侧组合的实倍数。 -/
private theorem p22w4_complex_mul_of_span_two {P Q zv zw : ℂ}
    {β1 β2 α1 α2 γ1 γ2 : ℝ}
    (hzu : ((β1 : ℝ) : ℂ) * P + ((β2 : ℝ) : ℂ) * Q = 0)
    (hzv : zv = ((α1 : ℝ) : ℂ) * P + ((α2 : ℝ) : ℂ) * Q)
    (hzw : zw = ((γ1 : ℝ) : ℂ) * P + ((γ2 : ℝ) : ℂ) * Q)
    (hβ : β1 ≠ 0 ∨ β2 ≠ 0) (hzw0 : zw ≠ 0) :
    ∃ μ : ℝ, zv = ((μ : ℝ) : ℂ) * zw := by
  by_cases hβ1 : β1 = 0
  · have hβ2 : β2 ≠ 0 := by
      rcases hβ with h | h
      · exact absurd hβ1 h
      · exact h
    have hβ2' : ((β2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ2
    have h1 : ((β2 : ℝ) : ℂ) * Q = 0 := by
      have h1' := hzu
      rw [hβ1, Complex.ofReal_zero, zero_mul, zero_add] at h1'
      exact h1'
    have hQ : Q = 0 := by
      have h2 : Q = (((β2 : ℝ) : ℂ)⁻¹ * ((β2 : ℝ) : ℂ)) * Q := by
        rw [inv_mul_cancel₀ hβ2', one_mul]
      calc Q = (((β2 : ℝ) : ℂ)⁻¹ * ((β2 : ℝ) : ℂ)) * Q := h2
        _ = ((β2 : ℝ) : ℂ)⁻¹ * (((β2 : ℝ) : ℂ) * Q) := by ring
        _ = ((β2 : ℝ) : ℂ)⁻¹ * 0 := by rw [h1]
        _ = 0 := by rw [mul_zero]
    have hγ1 : γ1 ≠ 0 := by
      intro h0
      rw [hzw, h0, hQ] at hzw0
      simp at hzw0
    have hd1 : ((α1 / γ1 : ℝ) : ℂ) * ((γ1 : ℝ) : ℂ) = ((α1 : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ α1 hγ1
    refine ⟨α1 / γ1, ?_⟩
    rw [hzv, hzw, hQ, mul_add, ← mul_assoc, hd1]
    simp [mul_zero]
  · have hβ1' : ((β1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ1
    have hP : P = ((-(β2 / β1) : ℝ) : ℂ) * Q := by
      have h1 : ((β1 : ℝ) : ℂ) * P = -((β2 : ℝ) : ℂ) * Q := by
        linear_combination hzu
      have h2 : P = (((β1 : ℝ) : ℂ)⁻¹ * ((β1 : ℝ) : ℂ)) * P := by
        rw [inv_mul_cancel₀ hβ1', one_mul]
      calc P = (((β1 : ℝ) : ℂ)⁻¹ * ((β1 : ℝ) : ℂ)) * P := h2
        _ = ((β1 : ℝ) : ℂ)⁻¹ * (((β1 : ℝ) : ℂ) * P) := by ring
        _ = ((β1 : ℝ) : ℂ)⁻¹ * (-((β2 : ℝ) : ℂ) * Q) := by rw [h1]
        _ = ((-(β2 / β1) : ℝ) : ℂ) * Q := by
            push_cast
            field_simp [hβ1']
    have hzvQ : zv = ((α2 - α1 * β2 / β1 : ℝ) : ℂ) * Q := by
      rw [hzv, hP]; push_cast; ring
    have hzwQ : zw = ((γ2 - γ1 * β2 / β1 : ℝ) : ℂ) * Q := by
      rw [hzw, hP]; push_cast; ring
    have hκ : γ2 - γ1 * β2 / β1 ≠ 0 := by
      intro h0
      rw [hzwQ, h0] at hzw0
      simp at hzw0
    have hd2 : (((α2 - α1 * β2 / β1 : ℝ) / (γ2 - γ1 * β2 / β1 : ℝ) : ℝ) : ℂ)
        * ((γ2 - γ1 * β2 / β1 : ℝ) : ℂ) = ((α2 - α1 * β2 / β1 : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ _ hκ
    refine ⟨(α2 - α1 * β2 / β1) / (γ2 - γ1 * β2 / β1), ?_⟩
    rw [hzvQ, hzwQ, ← mul_assoc, hd2]

/-- HOL `AZIM_EQ_0_PI_EQ_COPLANAR`（Multivariate-flyspeck.ml:3161）的解析
替代：四点 {x,u,v,w} 共面且 v、w 都不在轴 xu 上时，v-x 与 w-x 在轴向
正交标架下的 ℂ 平面坐标成实倍数，故 θ = azim x u w v 的相位 e^{iθ} 为
实数，即 sin θ = 0，结合 0 ≤ θ < 2π 得 θ ∈ {0, π}。 -/
private theorem p22w4_azim_eq_0_or_pi_of_coplanar {x u v w : V3}
    (hncv : ¬ Collinear3 x u v) (hncw : ¬ Collinear3 x u w)
    (hcop : Coplanar ({x, u, v, w} : Set V3)) :
    azim x u w v = 0 ∨ azim x u w v = Real.pi := by
  have hux : u ≠ x := fun he => hncw (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u - x) (sub_ne_zero.mpr hux)
  have hax : (u - x : V3) = dist u x • f3 := by rw [dist_eq_norm]; exact halign
  have hzwne : zOf f1 f2 (w - x) ≠ 0 := (zOf_ne_zero_iff hon hax hux w).mpr hncw
  obtain ⟨ψ, rb, ra, hrb, hra, hzwrep, hzvrep⟩ := azim_frame_spec hncw hncv hon hax hux
  -- 共面性 → 公共平面表示 → ℂ 坐标实相关
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, zOf f1 f2 (v - x) = ((μ : ℝ) : ℂ) * zOf f1 f2 (w - x) := by
    obtain ⟨a, b, c, hsub⟩ := hcop
    have hxS : x ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have huS : u ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have hvS : v ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have hwS : w ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    obtain ⟨ξ1, ξ2, hξ⟩ := p22w4_exists_combo_of_mem_affineSpan3 hxS
    obtain ⟨β1, β2, hβ⟩ := p22w4_exists_combo_of_mem_affineSpan3 huS
    obtain ⟨α1, α2, hα⟩ := p22w4_exists_combo_of_mem_affineSpan3 hvS
    obtain ⟨γ1, γ2, hγ⟩ := p22w4_exists_combo_of_mem_affineSpan3 hwS
    have hvx : v - x = (α1 - ξ1) • (b - a) + (α2 - ξ2) • (c - a) := by
      rw [hα, hξ]; module
    have hwx : w - x = (γ1 - ξ1) • (b - a) + (γ2 - ξ2) • (c - a) := by
      rw [hγ, hξ]; module
    have huxc : u - x = (β1 - ξ1) • (b - a) + (β2 - ξ2) • (c - a) := by
      rw [hβ, hξ]; module
    have hzlin : ∀ p q : V3, ∀ d1 d2 : ℝ, p - q = d1 • (b - a) + d2 • (c - a) →
        zOf f1 f2 (p - q) = ((d1 : ℝ) : ℂ) * zOf f1 f2 (b - a)
          + ((d2 : ℝ) : ℂ) * zOf f1 f2 (c - a) := by
      intro p q d1 d2 hd
      rw [hd, zOf_add, zOf_smul, zOf_smul]
    have hzc := hzlin v x (α1 - ξ1) (α2 - ξ2) hvx
    have hzd := hzlin w x (γ1 - ξ1) (γ2 - ξ2) hwx
    have hzu0 := hzlin u x (β1 - ξ1) (β2 - ξ2) huxc
    have hf3z : zOf f1 f2 f3 = 0 := by
      obtain ⟨-, -, -, -, h13, h23, -⟩ := hon
      unfold zOf
      rw [dotProduct_comm f3 f1, dotProduct_comm f3 f2, h13, h23]
      norm_num
    rw [hax, zOf_smul, hf3z, mul_zero] at hzu0
    have hne2 : β1 - ξ1 ≠ 0 ∨ β2 - ξ2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hux
      have hzero : u - x = 0 := by
        rw [huxc, hcon.1, hcon.2]
        module
      exact sub_eq_zero.mp hzero
    exact p22w4_complex_mul_of_span_two hzu0.symm hzc hzd hne2 hzwne
  -- 相位：ra • e^{i(ψ+θ)} = μ • rb • e^{iψ} ⟹ ra • e^{iθ} = μ • rb ∈ ℝ
  have hkey : ((ra : ℝ) : ℂ) * Complex.exp (((azim x u w v : ℝ) : ℂ) * I)
      = ((μ * rb : ℝ) : ℂ) := by
    have h1 : ((ra : ℝ) : ℂ)
          * Complex.exp ((((ψ + azim x u w v : ℝ) : ℂ)) * I)
        = ((μ : ℝ) : ℂ) * (((rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * I)) := by
      rw [← hzvrep, ← hzwrep]
      exact hμ
    have hexp : Complex.exp ((((ψ + azim x u w v : ℝ) : ℂ)) * I)
        = Complex.exp (((ψ : ℝ) : ℂ) * I)
          * Complex.exp (((azim x u w v : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp] at h1
    have h2 : ((ra : ℝ) : ℂ) * Complex.exp (((azim x u w v : ℝ) : ℂ) * I)
          * Complex.exp (((ψ : ℝ) : ℂ) * I)
        = ((μ * rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * I) := by
      push_cast
      linear_combination h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h2
  have hsin : Real.sin (azim x u w v) = 0 := by
    have h := congrArg Complex.im hkey
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, p22w4_cexp_sin_im,
      mul_zero, add_zero, zero_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (by exact_mod_cast (ne_of_gt hra))
    · exact h'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hn0 : (0:ℤ) ≤ n := by
    by_contra hcon
    push_neg at hcon
    have hnle : ((n:ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega)
    have hθn : azim x u w v < 0 := by rw [← hn]; nlinarith [hnle, hpi]
    exact absurd (azim_nonneg x u w v) (not_le.mpr hθn)
  have hn2 : n < 2 := by
    by_contra hcon
    push_neg at hcon
    have hnge : (2:ℝ) ≤ ((n:ℤ) : ℝ) := by exact_mod_cast (by omega)
    have hθbig : 2 * Real.pi ≤ azim x u w v := by rw [← hn]; nlinarith [hnge, hpi]
    exact absurd hθbig (not_le.mpr (azim_lt_two_pi x u w v))
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact Or.inl (by rw [← hn]; push_cast; norm_num)
  · exact Or.inr (by rw [← hn]; push_cast; norm_num)

/-- `dihV` takes values in `[0, π]`. -/
private theorem p22w4_dihV_mem_Icc (a b c d : V3) :
    0 ≤ dihV a b c d ∧ dihV a b c d ≤ Real.pi := by
  unfold dihV arcV
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The nondegenerate dihedral hypotheses exclude coplanarity. -/
private theorem p22w4_notCoplanar_of_orth {v w0 w1 : V3}
    (hnc : ¬ Collinear3 0 v w0) (hnc1 : ¬ Collinear3 0 v w1)
    (hpos : 0 < dihV 0 v w0 w1) (hlt : dihV 0 v w0 w1 < Real.pi) :
    ¬ Coplanar ({0, v, w0, w1} : Set V3) := by
  intro hcop
  have haz := p22w4_azim_eq_0_or_pi_of_coplanar (x := 0) (u := v) (v := w0) (w := w1)
    hnc hnc1 hcop
  rcases haz with h0 | hpi
  · have hltpi : azim 0 v w1 w0 < Real.pi := by rw [h0]; exact Real.pi_pos
    have hd : dihV 0 v w1 w0 = 0 := by
      rw [← azim_dihv_same hnc1 hnc hltpi, h0]
    rw [DIHV_SYM_2, hd] at hpos
    exact lt_irrefl 0 hpos
  · have hge : Real.pi ≤ azim 0 v w1 w0 := by rw [hpi]
    have hd : dihV 0 v w1 w0 = Real.pi := by
      have h := azim_dihv_compl hnc1 hnc hge
      rw [hpi] at h
      linarith
    rw [DIHV_SYM_2, hd] at hlt
    exact absurd hlt (by linarith)


/-- HOL `gotcjah_sol_half` (counting_spheres.hl:3879). GIANT. -/
theorem gotcjah_sol_half (c3 : Set V3) (v : V3) (b : ℝ) (P W : Set V3) (t rho : ℝ)
    (bet : ℝ) (w0 w1 : V3) (s : ℝ)
    (hP : polyhedron P) (hbP : Bornology.IsBounded P) (hb : 0 < b)
    (hi : (0 : V3) ∈ interior P) (hf : FacetOf c3 P) (hfc : fchanged c3 = W)
    (ht : 0 < t ∧ t < 1) (hrho : 0 < rho) (hs : 0 < s)
    (hPA : P ∩ {p : V3 | p ⬝ᵥ v = b} = c3) (hsub : rconeGt 0 v t ⊆ W)
    (hv : v ≠ 0) (hvv : 0 < v ⬝ᵥ v) (hcos : Real.cos (arcV 0 v w0) = t)
    (hsv : s • v ∈ c3) (hw0 : w0 ∈ c3) (hw1 : w1 ∈ c3)
    (hnc : ¬ Collinear3 0 v w0) (hnc1 : ¬ Collinear3 0 v w1)
    (hpos : 0 < dihV 0 v w0 w1) (hlt : dihV 0 v w0 w1 < Real.pi)
    (hbet : dihV 0 v w0 w1 = bet) (h1 : (w1 - w0) ⬝ᵥ v = 0)
    (h2 : (w1 - w0) ⬝ᵥ w0 = 0) :
    ∃ X : Set V3, X = cone0P22 0 {v, w0, w1} ∧
      X ⊆ affGt {0, v} {w0, w1} ∩ W ∧
      MeasurableSet (X ∩ normballP22 0 rho) ∧
      radialNorm rho 0 (X ∩ normballP22 0 rho) ∧
      bet - asn (Real.sin bet * t) = sol 0 X := by
  classical
  have hcp : ¬ Coplanar ({0, v, w0, w1} : Set V3) :=
    p22w4_notCoplanar_of_orth hnc hnc1 hpos hlt
  have hne := p22_notCoplanar_ne0 hcp
  have hdis : Disjoint ({0} : Set V3) ({v, w0, w1} : Set V3) := by
    rw [Set.disjoint_singleton_left]
    intro h0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h | h
    · exact hne.1 h.symm
    · exact hne.2.1 h.symm
    · exact hne.2.2 h.symm
  -- the positive cone is closed under positive rescalings
  have hcone : ∀ y : V3, y ∈ cone0P22 0 {v, w0, w1} → ∀ c : ℝ, 0 < c →
      c • y ∈ cone0P22 0 {v, w0, w1} := by
    intro y hy c hc
    have hy' : y ∈ affGt ({0} : Set V3) ({v, w0, w1} : Set V3) := hy
    have hy'' : ∃ t1 t2 t3 t4 : ℝ, 0 < t2 ∧ 0 < t3 ∧ 0 < t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ y = t1 • (0 : V3) + t2 • v + t3 • w0 + t4 • w1 :=
      (Set.ext_iff.mp (AFF_GT_1_3 (0 : V3) v w0 w1 hdis) y).mp hy'
    obtain ⟨t1, t2, t3, t4, h2', h3', h4', hsum, hyeq⟩ := hy''
    have hgoal : c • y ∈ affGt ({0} : Set V3) ({v, w0, w1} : Set V3) := by
      rw [AFF_GT_1_3 (0 : V3) v w0 w1 hdis]
      refine ⟨c * t1 + (1 - c), c * t2, c * t3, c * t4,
        mul_pos hc h2', mul_pos hc h3', mul_pos hc h4', ?_, ?_⟩
      · have e : c * t1 + (1 - c) + c * t2 + c * t3 + c * t4
            = c * (t1 + t2 + t3 + t4) + (1 - c) := by ring
        rw [e, hsum]
        ring
      · rw [hyeq]
        module
    exact hgoal
  -- membership in `W` through the scaled cone
  have hsubc : ({s • v, w0, w1} : Set V3) ⊆ c3 := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hsv
    · exact hw0
    · exact hw1
  have hXW : cone0P22 0 {v, w0, w1} ⊆ W := by
    rw [← hfc]
    exact CONE0_FCHANGED_SCALE P c3 v w0 w1 s hP hbP hi hf hcp hsubc hs
  -- openness, measurability and radiality of the ball trace
  have hXopen : IsOpen (cone0P22 0 {v, w0, w1}) := by
    show IsOpen (affGt ({0} : Set V3) {v, w0, w1})
    exact OPEN_AFF_GT_1_3 0 v w0 w1 hcp
  have hmeas : MeasurableSet (cone0P22 0 {v, w0, w1} ∩ normballP22 0 rho) := by
    show MeasurableSet (cone0P22 0 {v, w0, w1} ∩ Metric.ball (0 : V3) rho)
    exact hXopen.measurableSet.inter measurableSet_ball
  have hrad : radialNorm rho 0 (cone0P22 0 {v, w0, w1} ∩ normballP22 0 rho) := by
    refine ⟨fun x hx => hx.2, ?_⟩
    intro u hu c hc hcrho
    have hu1 : u ∈ cone0P22 0 {v, w0, w1} := by
      have h := hu
      simp only [normballP22, zero_add, Set.mem_inter_iff, Metric.mem_ball,
        dist_eq_norm, sub_zero] at h
      exact h.1
    have hmem1 : c • u ∈ cone0P22 0 {v, w0, w1} := hcone u hu1 c hc
    have hmem2 : c • u ∈ normballP22 0 rho := by
      rw [normballP22, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos hc]
      exact hcrho
    have hpair : c • u ∈ cone0P22 0 {v, w0, w1} ∩ normballP22 0 rho :=
      ⟨hmem1, hmem2⟩
    simpa using hpair
  -- an interior point, giving positive volume
  have hvolpos : 0 < volume (cone0P22 0 {v, w0, w1} ∩ Metric.ball (0 : V3) rho) := by
    set eps : ℝ := rho / (2 * (‖v + w0 + w1‖ + 1)) with heps
    have hposden : 0 < 2 * (‖v + w0 + w1‖ + 1) := by positivity
    have hepspos : 0 < eps := div_pos hrho hposden
    have hptX : eps • (v + w0 + w1) ∈ cone0P22 0 {v, w0, w1} := by
      have hy' : eps • (v + w0 + w1) ∈
          affGt ({0} : Set V3) ({v, w0, w1} : Set V3) := by
        rw [AFF_GT_1_3 (0 : V3) v w0 w1 hdis]
        refine ⟨1 - 3 * eps, eps, eps, eps, hepspos, hepspos, hepspos, ?_, ?_⟩
        · ring
        · module
      exact hy'
    have hptball : eps • (v + w0 + w1) ∈ Metric.ball (0 : V3) rho := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos hepspos]
      have h1 : eps * ‖v + w0 + w1‖ = rho / 2 * (‖v + w0 + w1‖ /
          (‖v + w0 + w1‖ + 1)) := by
        rw [heps]
        field_simp
      have h2 : ‖v + w0 + w1‖ / (‖v + w0 + w1‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have h3 : rho / 2 * (‖v + w0 + w1‖ / (‖v + w0 + w1‖ + 1)) < rho / 2 := by
        have := mul_lt_mul_of_pos_left h2 (by linarith : (0:ℝ) < rho / 2)
        simpa using this
      linarith
    have hne : (cone0P22 0 {v, w0, w1} ∩ Metric.ball (0 : V3) rho).Nonempty :=
      ⟨_, hptX, hptball⟩
    exact (hXopen.inter Metric.isOpen_ball).measure_pos volume hne
  -- the solid-angle volume formula
  have hvol := volume_solid_triangle (v0 := (0 : V3)) (v1 := v) (v2 := w0) (v3 := w1)
    (r := rho) hrho hcp
  have hvol' : volume (cone0P22 0 {v, w0, w1} ∩ Metric.ball (0 : V3) rho) =
      ENNReal.ofReal ((dihV 0 v w0 w1 + dihV 0 w0 w1 v + dihV 0 w1 v w0 - Real.pi)
        * rho ^ 3 / 3) := by
    show volume (affGt ({0} : Set V3) {v, w0, w1} ∩ Metric.ball (0 : V3) rho) = _
    rw [Set.inter_comm]
    exact hvol
  have hVpos : 0 < (dihV 0 v w0 w1 + dihV 0 w0 w1 v + dihV 0 w1 v w0 - Real.pi)
      * rho ^ 3 / 3 := by
    have h := hvolpos
    rw [hvol'] at h
    rwa [ENNReal.ofReal_pos] at h
  -- the three dihedral terms
  have hB : dihV 0 w0 w1 v = Real.pi / 2 := by
    rw [DIHV_SYM_2]
    exact dih_dot w0 v w1 hne.2.1 h1 h2
  have hcpw : ¬ Coplanar ({0, w1, v, w0} : Set V3) := by
    rw [show ({0, w1, v, w0} : Set V3) = ({0, v, w0, w1} : Set V3) from by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
    exact hcp
  have hsloc := sloc2_ortho w1 v w0 hcpw hB
  rw [hbet, hcos] at hsloc
  have hCmem := p22w4_dihV_mem_Icc 0 w1 v w0
  have hC : dihV 0 w1 v w0 = acs (Real.sin bet * t) := by
    have h1' := Real.arccos_eq_of_eq_cos hCmem.1 hCmem.2 hsloc.symm
    simpa only [acs] using h1'.symm
  have hVsum : dihV 0 v w0 w1 + dihV 0 w0 w1 v + dihV 0 w1 v w0 - Real.pi
      = bet - asn (Real.sin bet * t) := by
    rw [hbet, hB, hC]
    have hars : asn (Real.sin bet * t) =
        Real.pi / 2 - acs (Real.sin bet * t) := by
      simp only [asn, acs]
      exact Real.arcsin_eq_pi_div_two_sub_arccos _
    rw [hars]
    ring
  -- assemble
  refine ⟨cone0P22 0 {v, w0, w1}, rfl, ?_, hmeas, hrad, ?_⟩
  · intro x hx
    exact ⟨cone0_subset_lune 0 v w0 w1 hx, hXW hx⟩
  · have hreal : volume.real (cone0P22 0 {v, w0, w1} ∩ Metric.ball (0 : V3) rho) =
        (dihV 0 v w0 w1 + dihV 0 w0 w1 v + dihV 0 w1 v w0 - Real.pi) * rho ^ 3 / 3 := by
      rw [Measure.real_def, hvol', ENNReal.toReal_ofReal (le_of_lt hVpos)]
    rw [sol_spec hrho hmeas hrad, hreal, hVsum]
    field_simp


/-- `radialNorm` is stable under finite unions. -/
private theorem p22w4_radial_union (r : ℝ) (v0 : V3) (A B : Set V3)
    (hA : radialNorm r v0 A) (hB : radialNorm r v0 B) :
    radialNorm r v0 (A ∪ B) := by
  refine ⟨Set.union_subset hA.1 hB.1, ?_⟩
  intro u hu t ht htu
  rcases hu with hu | hu
  · exact Or.inl (hA.2 u hu t ht htu)
  · exact Or.inr (hB.2 u hu t ht htu)

/-- `sol` vanishes on the empty set. -/
private theorem p22w4_sol_empty (x : V3) : sol x (∅ : Set V3) = 0 := by
  have hr : (0 : ℝ) < 1 := by norm_num
  have hm : MeasurableSet ((∅ : Set V3) ∩ Metric.ball x 1) := by
    rw [Set.empty_inter]
    exact MeasurableSet.empty
  have hrad : radialNorm 1 x ((∅ : Set V3) ∩ Metric.ball x 1) := by
    rw [Set.empty_inter]
    refine ⟨Set.empty_subset _, ?_⟩
    intro u hu
    exact (Set.notMem_empty (x := x + u) hu).elim
  rw [sol_spec hr hm hrad, Set.empty_inter, Measure.real_def, measure_empty]
  norm_num

/-- `sol` is additive on disjoint sets. -/
private theorem p22w4_sol_disjoint_union (x : V3) (s t : Set V3) (r : ℝ)
    (hr : r > 0)
    (hms : MeasurableSet (s ∩ Metric.ball x r))
    (hmt : MeasurableSet (t ∩ Metric.ball x r))
    (hdisj : Disjoint s t)
    (hrs : radialNorm r x (s ∩ Metric.ball x r))
    (hrt : radialNorm r x (t ∩ Metric.ball x r)) :
    sol x (s ∪ t) = sol x s + sol x t := by
  have hunion : (s ∪ t) ∩ Metric.ball x r =
      (s ∩ Metric.ball x r) ∪ (t ∩ Metric.ball x r) :=
    Set.union_inter_distrib_right s t (Metric.ball x r)
  have hmunion : MeasurableSet ((s ∪ t) ∩ Metric.ball x r) := by
    rw [hunion]
    exact hms.union hmt
  have hrunion : radialNorm r x ((s ∪ t) ∩ Metric.ball x r) := by
    rw [hunion]
    refine ⟨Set.union_subset hrs.1 hrt.1, ?_⟩
    intro u hu t' ht' htu
    rcases hu with hu | hu
    · exact Or.inl (hrs.2 u hu t' ht' htu)
    · exact Or.inr (hrt.2 u hu t' ht' htu)
  have hdisj_ball : Disjoint (s ∩ Metric.ball x r) (t ∩ Metric.ball x r) :=
    hdisj.mono Set.inter_subset_left Set.inter_subset_left
  rw [sol_spec hr hmunion hrunion, sol_spec hr hms hrs, sol_spec hr hmt hrt,
    hunion, measureReal_union hdisj_ball hmt]
  ring


/-- HOL `gotcjah_sol_lemma` (counting_spheres.hl:3985). GIANT. -/
theorem gotcjah_sol_lemma (c3 : Set V3) (v : V3) (b : ℝ) (P W : Set V3) (t rho : ℝ)
    (bet : ℝ) (w0 w1 w2 : V3) (s : ℝ)
    (hP : polyhedron P) (hbP : Bornology.IsBounded P) (hb : 0 < b)
    (hi : (0 : V3) ∈ interior P) (hf : FacetOf c3 P) (hfc : fchanged c3 = W)
    (ht : 0 < t ∧ t < 1) (hrho : 0 < rho) (hs : 0 < s)
    (hPA : P ∩ {p : V3 | p ⬝ᵥ v = b} = c3) (hsub : rconeGt 0 v t ⊆ W)
    (hv : v ≠ 0) (hvv : 0 < v ⬝ᵥ v) (hcos0 : Real.cos (arcV 0 v w0) = t)
    (hcos2 : Real.cos (arcV 0 v w2) = t)
    (hsv : s • v ∈ c3) (hw0 : w0 ∈ c3) (hw1 : w1 ∈ c3) (hw2 : w2 ∈ c3)
    (hnc0 : ¬ Collinear3 0 v w0) (hnc1 : ¬ Collinear3 0 v w1)
    (hnc2 : ¬ Collinear3 0 v w2)
    (hbet : azim 0 v w0 w2 / 2 = bet) (hlt : azim 0 v w0 w2 < Real.pi)
    (h01 : azim 0 v w0 w1 = bet) (h12 : azim 0 v w1 w2 = bet)
    (h1 : (w1 - w0) ⬝ᵥ v = 0) (h2 : (w1 - w0) ⬝ᵥ w0 = 0)
    (h3 : (w1 - w2) ⬝ᵥ v = 0) (h4 : (w1 - w2) ⬝ᵥ w2 = 0) :
    ∃ X : Set V3, X ⊆ wedge 0 v w0 w2 ∩ W ∧
      MeasurableSet (X ∩ normballP22 0 rho) ∧
      radialNorm rho 0 (X ∩ normballP22 0 rho) ∧
      2 * (bet - asn (Real.sin bet * t)) = sol 0 X := by
  classical
  -- the two dihedral values, and the degenerate case split
  have hdih1 : dihV 0 v w0 w1 = bet := by
    have hπ : azim 0 v w0 w1 < Real.pi := by rw [h01]; linarith [Real.pi_pos]
    rw [← azim_dihv_same hnc0 hnc1 hπ, h01]
  have hdih2 : dihV 0 v w1 w2 = bet := by
    have hπ : azim 0 v w1 w2 < Real.pi := by rw [h12]; linarith [Real.pi_pos]
    rw [← azim_dihv_same hnc1 hnc2 hπ, h12]
  rcases eq_or_lt_of_le (azim_nonneg 0 v w0 w2) with haz0 | hazpos
  · -- degenerate: empty set
    have hbet0 : bet = 0 := by rw [← hbet, ← haz0]; norm_num
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · exact Set.empty_subset _
    · simp only [Set.empty_inter]
      exact MeasurableSet.empty
    · rw [Set.empty_inter]
      refine ⟨Set.empty_subset _, ?_⟩
      intro u hu
      exact (Set.notMem_empty (x := (0 : V3) + u) hu).elim
    · rw [p22w4_sol_empty, hbet0]
      have hsin : Real.sin (0 : ℝ) * t = 0 := by rw [Real.sin_zero, zero_mul]
      rw [hsin, show asn 0 = 0 from by simp [asn]]
      ring
  · -- nondegenerate: glue the two half wedges
    have hbetpos : 0 < bet := by rw [← hbet]; linarith
    have hbetlt : bet < Real.pi / 2 := by rw [← hbet]; linarith
    have hbetltpi : bet < Real.pi := by linarith [Real.pi_pos]
    have hpos1 : 0 < dihV 0 v w0 w1 := by rw [hdih1]; exact hbetpos
    have hlt1 : dihV 0 v w0 w1 < Real.pi := by rw [hdih1]; exact hbetltpi
    have hdih2' : dihV 0 v w2 w1 = bet := by
      rw [DIHV_SYM_2]
      exact hdih2
    have hpos2 : 0 < dihV 0 v w2 w1 := by rw [hdih2']; exact hbetpos
    have hlt2 : dihV 0 v w2 w1 < Real.pi := by rw [hdih2']; exact hbetltpi
    obtain ⟨X1, hX1eq, hX1sub, hX1meas, hX1rad, hX1sol⟩ :=
      gotcjah_sol_half c3 v b P W t rho bet w0 w1 s hP hbP hb hi hf hfc
        ht hrho hs hPA hsub hv hvv hcos0 hsv hw0 hw1 hnc0 hnc1 hpos1 hlt1
        hdih1 h1 h2
    obtain ⟨X2, hX2eq, hX2sub, hX2meas, hX2rad, hX2sol⟩ :=
      gotcjah_sol_half c3 v b P W t rho bet w2 w1 s hP hbP hb hi hf hfc
        ht hrho hs hPA hsub hv hvv hcos2 hsv hw2 hw1 hnc2 hnc1 hpos2 hlt2
        hdih2' h3 h4
    -- `w1` lies in the big wedge
    have hw1wedge : w1 ∈ wedge 0 v w0 w2 := by
      refine ⟨hnc1, ?_, ?_⟩
      · rw [h01]; exact hbetpos
      · rw [h01]
        linarith
    -- both half cones land in the big wedge
    have hwedge1 : wedge 0 v w0 w1 = affGt ({0, v} : Set V3) {w0, w1} :=
      wedge_eq_affGt hnc0 hnc1 (by rw [h01]; exact hbetpos) (by rw [h01]; exact hbetltpi)
    have hwedge2 : wedge 0 v w1 w2 = affGt ({0, v} : Set V3) {w1, w2} :=
      wedge_eq_affGt hnc1 hnc2 (by rw [h12]; exact hbetpos) (by rw [h12]; exact hbetltpi)
    have hsplit := WEDGE_SPLIT 0 v w0 w2 w1 hnc0 hnc2 hw1wedge
    have hX1aff : X1 ⊆ affGt ({0, v} : Set V3) {w0, w1} :=
      fun x hx => (hX1sub hx).1
    have hX1W : X1 ⊆ wedge 0 v w0 w1 := by
      rw [hwedge1]
      exact hX1aff
    have hX2aff : X2 ⊆ affGt ({0, v} : Set V3) {w2, w1} :=
      fun x hx => (hX2sub hx).1
    have hX2W : X2 ⊆ wedge 0 v w1 w2 := by
      rw [hwedge2]
      simpa only [Set.pair_comm] using hX2aff
    have hX1big : X1 ⊆ wedge 0 v w0 w2 := fun x hx => hsplit.2.2.1 (hX1W hx)
    have hX2big : X2 ⊆ wedge 0 v w0 w2 := fun x hx => hsplit.2.2.2 (hX2W hx)
    have hdisj_wedges : Disjoint (wedge 0 v w0 w1) (wedge 0 v w1 w2) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      exact hsplit.2.1
    have hdisj : Disjoint X1 X2 := Disjoint.mono hX1W hX2W hdisj_wedges
    refine ⟨X1 ∪ X2, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · exact ⟨hX1big hx, (hX1sub hx).2⟩
      · exact ⟨hX2big hx, (hX2sub hx).2⟩
    · have hunion : (X1 ∪ X2) ∩ normballP22 0 rho =
          (X1 ∩ normballP22 0 rho) ∪ (X2 ∩ normballP22 0 rho) :=
        Set.union_inter_distrib_right X1 X2 (normballP22 0 rho)
      rw [hunion]
      exact hX1meas.union hX2meas
    · have hunion : (X1 ∪ X2) ∩ normballP22 0 rho =
          (X1 ∩ normballP22 0 rho) ∪ (X2 ∩ normballP22 0 rho) :=
        Set.union_inter_distrib_right X1 X2 (normballP22 0 rho)
      rw [hunion]
      exact p22w4_radial_union rho 0 _ _ hX1rad hX2rad
    · rw [p22w4_sol_disjoint_union 0 X1 X2 rho hrho hX1meas hX2meas hdisj
        hX1rad hX2rad, ← hX1sol, ← hX2sol]
      ring


/-- HOL `c3_lemma` (counting_spheres.hl:4128). -/
theorem c3_lemma (c3 : Set V3) (v : V3) (b : ℝ) (hsub : c3 ⊆ {p : V3 | p ⬝ᵥ v = b})
    (hb : 0 < b) : {p : V3 | p ⬝ᵥ v = b} ∩ fchanged c3 ⊆ c3 := by
  intro p hp
  obtain ⟨v1, t, hpt, hv1c, ht⟩ := hp.2
  have h1 : v1 ∈ c3 := intrinsicInterior_subset hv1c
  have hv1b : v1 ⬝ᵥ v = b := hsub h1
  have h2 : p ⬝ᵥ v = t * b := by
    have e1 : p ⬝ᵥ v = (t • v1) ⬝ᵥ v := by rw [← hpt]
    rw [e1, ← inner_eq_dot, inner_smul_left]
    simp only [show (starRingEnd ℝ) t = t from rfl]
    rw [inner_eq_dot v1 v, hv1b]
  have h4 : t = 1 := mul_right_cancel₀ (ne_of_gt hb) (by
    rw [← h2, hp.1, one_mul])
  rw [hpt, h4, one_smul]
  exact h1

/-- HOL `NOT_COLLINEAR` (counting_spheres.hl:4150). Filled: some coordinate
`v i` is nonzero; shearing a basis vector gives `u ≠ 0` with `v ⬝ᵥ u = 0`,
which cannot be a real multiple of `v`. -/
theorem NOT_COLLINEAR (v : V3) (hv : v ≠ 0) : ∃ u : V3, ¬ Collinear3 0 v u := by
  classical
  have hcoord : ∃ i : Fin 3, (v : Fin 3 → ℝ) i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv (PiLp.ext fun i => by simp [hcon i])
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨j, hji⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> simp⟩
  set u : V3 := EuclideanSpace.single j (1:ℝ)
    - ((v : Fin 3 → ℝ) j / (v : Fin 3 → ℝ) i) • EuclideanSpace.single i (1:ℝ) with hu
  refine ⟨u, ?_⟩
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0:V3)) (w := v) (w1 := u) hv).mp hcol
  rw [sub_zero, sub_zero] at hc
  have hvs : ∀ k : Fin 3,
      v ⬝ᵥ (EuclideanSpace.single k (1:ℝ)) = (v : Fin 3 → ℝ) k := by
    intro k
    rw [← inner_eq_dot, EuclideanSpace.inner_single_right]
    simp
  have hdot0 : v ⬝ᵥ u = 0 := by
    rw [hu, WithLp.ofLp_sub, WithLp.ofLp_smul, dotV_sub_right, dotV_smul_right, hvs j, hvs i]
    field_simp
    ring
  rw [hc, WithLp.ofLp_smul] at hdot0
  have hvv : 0 < v ⬝ᵥ v := by
    rw [show v ⬝ᵥ v = ‖v‖ ^ 2 from (norm_sq_eq_dot v).symm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hc0 : c = 0 := by
    have h1 : c * (v ⬝ᵥ v) = 0 := by
      rw [← dotV_smul_right v c v]
      exact hdot0
    exact mul_right_cancel₀ (ne_of_gt hvv) (by rw [h1, zero_mul])
  have huj : (u : Fin 3 → ℝ) j = 1 := by
    rw [hu]
    simp [WithLp.ofLp_sub, WithLp.ofLp_smul, PiLp.single_apply, hji]
  rw [hc, hc0, WithLp.ofLp_smul, zero_smul] at huj
  exact absurd huj (by simp)

/-- HOL `gotcjah_prep` (counting_spheres.hl:4174). Filled: all conjuncts are
elementary — the perpendicular foot `u0` enters the sharp cone, hence
`fchanged c`, and dotting with `v` pins the cone scaling to `1`. -/
theorem gotcjah_prep (c : Set V3) (v : V3) (b : ℝ) (P : Set V3) (WF : Set V3)
    (t : ℝ) (n : ℕ) (u0 : V3) (A : Set V3)
    (hP : polyhedron P) (hbP : Bornology.IsBounded P) (hb : 0 < b)
    (hi : (0 : V3) ∈ interior P) (hf : FacetOf c P) (hA : A = {p : V3 | p ⬝ᵥ v = b})
    (hu0 : u0 = (b / (v ⬝ᵥ v)) • v) (hfc : fchanged c = WF) (ht : 0 < t ∧ t < 1)
    (hPA : P ∩ {p : V3 | p ⬝ᵥ v = b} = c) (hsub : rconeGt 0 v t ⊆ WF)
    (hsize : ({u : Set V3 | FacetOf u c}).Finite ∧ ({u : Set V3 | FacetOf u c}).ncard = n) :
    c ⊆ A ∧ v ≠ 0 ∧ 0 < v ⬝ᵥ v ∧ u0 ∈ rconeGt 0 v t ∧ u0 ∈ c ∧
      rconeGt 0 v t ∩ A ⊆ c ∧ ∃ u : V3, ¬ Collinear3 0 v u := by
  have hcA : c ⊆ A := by
    intro p hp
    have hp2 : p ∈ P ∩ {q : V3 | q ⬝ᵥ v = b} := by rw [hPA]; exact hp
    have hpb : p ⬝ᵥ v = b := hp2.2
    rw [hA]
    exact hpb
  have hv0 : v ≠ 0 := by
    intro h0
    subst h0
    have hd0 : ∀ q : V3, q ⬝ᵥ (0:V3) = 0 := by
      intro q; rw [← inner_eq_dot]; simp
    refine hf.2.1 ?_
    rw [← hPA]
    refine Set.ext (fun q => ⟨fun hq => ?_, fun hq => absurd hq (Set.notMem_empty q)⟩)
    have hq3 : q ⬝ᵥ (0:V3) = b := Set.mem_setOf.mp hq.2
    rw [hd0 q] at hq3
    exact absurd hq3.symm (ne_of_gt hb)
  have hvv : 0 < v ⬝ᵥ v := by
    rw [← norm_sq_eq_dot]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hu0v : u0 ⬝ᵥ v = b := by
    rw [hu0, dotV_smul_left]
    field_simp
  have hnorm : ‖u0‖ * ‖v‖ = b := by
    rw [hu0, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hb hvv)]
    have hsq : ‖v‖ * ‖v‖ = v ⬝ᵥ v := by
      rw [← pow_two]; exact norm_sq_eq_dot v
    calc (b / (v ⬝ᵥ v)) * ‖v‖ * ‖v‖ = b / (v ⬝ᵥ v) * (‖v‖ * ‖v‖) := by ring
      _ = b / (v ⬝ᵥ v) * (v ⬝ᵥ v) := by rw [hsq]
      _ = b := div_mul_cancel₀ b (ne_of_gt hvv)
  have hrc : u0 ∈ rconeGt 0 v t := by
    have h2 : b * t < b := by
      have := mul_lt_mul_of_pos_left ht.2 hb
      rwa [mul_one] at this
    rw [rconeGt_zero_mem, hnorm, hu0v]
    exact h2
  -- the cone lies in `fchanged c`; dotting with `v` pins the scaling to 1
  have hpin : ∀ x ∈ rconeGt 0 v t, x ⬝ᵥ v = b → ∃ v1 : V3, v1 ∈ c ∧ x = v1 := by
    intro x hx hxb
    have hmem : x ∈ fchanged c := by rw [hfc]; exact hsub hx
    obtain ⟨v1, s, hxeq, hv1ri, hs⟩ := Set.mem_setOf.mp hmem
    have hv1c : v1 ∈ c := intrinsicInterior_subset hv1ri
    have hv1A : v1 ⬝ᵥ v = b := by
      have hmem' : v1 ∈ A := hcA hv1c
      rw [hA] at hmem'
      exact Set.mem_setOf.mp hmem'
    have hscal : x ⬝ᵥ v = s * (v1 ⬝ᵥ v) := by
      rw [hxeq, dotV_smul_left]
    have hs1 : s = 1 := by
      have h2 : s * (v1 ⬝ᵥ v) = b := by rw [← hscal]; exact hxb
      have h3 : s * b = b := by rwa [hv1A] at h2
      exact mul_right_cancel₀ (ne_of_gt hb) (by rw [h3, one_mul])
    exact ⟨v1, hv1c, by rw [hxeq, hs1, one_smul]⟩
  refine ⟨hcA, hv0, hvv, hrc, ?_, ?_, NOT_COLLINEAR v hv0⟩
  · obtain ⟨v1, hv1c, heq⟩ := hpin u0 hrc hu0v
    rw [heq]
    exact hv1c
  · intro x hx
    have hxb : x ⬝ᵥ v = b := by
      rw [hA] at hx
      exact hx.2
    obtain ⟨v1, hv1c, heq⟩ := hpin x hx.1 hxb
    rw [heq]
    exact hv1c

/-- HOL `convex_sum_corollary` supporting lemma: `u ↦ asn (sin u * t)` is
concave on `[0, π]` for `0 < t < 1`.  Its derivative `t cos u / B(u)` with
`B(u)² = 1 - t² sin²u` is antitone on `(0, π)` — after cross-multiplying by
the positive factor `t/(B(u)B(v))` the core identity is
`cos²u·B(v)² − cos²v·B(u)² = (1−t²)(sin²v − sin²u)`. -/
private theorem p22_arcsin_sin_concave {t : ℝ} (ht1 : 0 < t) (ht2 : t < 1) :
    ConcaveOn ℝ (Set.Icc 0 Real.pi) (fun u => asn (Real.sin u * t)) := by
  have hsinb : ∀ u : ℝ, -1 ≤ Real.sin u ∧ Real.sin u ≤ 1 :=
    fun u => abs_le.mp (Real.abs_sin_le_one u)
  have hne1 : ∀ u : ℝ, Real.sin u * t ≠ 1 := by
    intro u hcon
    have hsu : Real.sin u = 1 / t := by
      rw [eq_comm, div_eq_iff ht1.ne']
      exact hcon.symm
    have h3 : Real.sin u ≤ 1 := (hsinb u).2
    rw [hsu, div_le_iff₀ ht1] at h3
    linarith
  have hne2 : ∀ u : ℝ, Real.sin u * t ≠ -1 := by
    intro u hcon
    have hsu : Real.sin u = -1 / t := by
      rw [eq_comm, div_eq_iff ht1.ne']
      exact hcon.symm
    have h3 : -1 ≤ Real.sin u := (hsinb u).1
    rw [hsu, le_div_iff₀ ht1] at h3
    linarith
  have hBpos : ∀ u : ℝ, 0 < Real.sqrt (1 - (Real.sin u * t) ^ 2) := by
    intro u
    have h1 : |Real.sin u * t| ≤ t := by
      have h2 : |Real.sin u * t| = |Real.sin u| * |t| := by rw [abs_mul]
      rw [h2, abs_of_pos ht1]
      exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one u) (le_of_lt ht1)).trans
        (by rw [one_mul])
    have h2 : (Real.sin u * t) ^ 2 < 1 := by
      rw [← sq_abs (Real.sin u * t)]
      calc |Real.sin u * t| ^ 2 ≤ t ^ 2 := by
            nlinarith [h1, abs_nonneg (Real.sin u * t), ht2]
        _ < 1 := by nlinarith [h1, ht2]
    exact Real.sqrt_pos.mpr (by linarith)
  have hFderiv : ∀ u : ℝ, HasDerivAt (fun w => asn (Real.sin w * t))
      (t * Real.cos u / Real.sqrt (1 - (Real.sin u * t) ^ 2)) u := by
    intro u
    have hcomp : HasDerivAt (fun w => Real.sin w * t) (Real.cos u * t) u :=
      (Real.hasDerivAt_sin u).mul_const t
    have h2 := (Real.hasDerivAt_arcsin (hne2 u) (hne1 u)).comp u hcomp
    have hrw : (1 / Real.sqrt (1 - (Real.sin u * t) ^ 2)) * (Real.cos u * t)
        = t * Real.cos u / Real.sqrt (1 - (Real.sin u * t) ^ 2) := by
      field_simp
    rw [hrw] at h2
    exact h2
  have hsinnonneg : ∀ u : ℝ, 0 < u → u < Real.pi → 0 ≤ Real.sin u :=
    fun u h1 h2 => Real.sin_nonneg_of_nonneg_of_le_pi h1.le h2.le
  have hcosnonneg : ∀ u : ℝ, 0 < u → u ≤ Real.pi / 2 → 0 ≤ Real.cos u := by
    intro u hu1 hu2
    rcases lt_or_eq_of_le hu2 with h | h
    · have hb := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hu1.le, le_trans hu2
        (by linarith [Real.pi_pos])⟩)
        (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos.le], by linarith [Real.pi_pos]⟩) h
      rw [Real.cos_pi_div_two] at hb
      exact hb.le
    · rw [h, Real.cos_pi_div_two]
  have hcosnonpos : ∀ u : ℝ, Real.pi / 2 ≤ u → u < Real.pi → Real.cos u ≤ 0 := by
    intro u hu1 hu2
    rcases lt_or_eq_of_le hu1 with h | h
    · have hb := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos.le],
        le_trans hu1 hu2.le⟩)
        (Set.mem_Icc.mpr ⟨by linarith [hu1], hu2.le⟩) h
      rw [Real.cos_pi_div_two] at hb
      exact le_of_lt hb
    · rw [← h, Real.cos_pi_div_two]
  have hsqle : ∀ w : ℝ, (Real.sin w * t) ^ 2 < 1 := by
    intro w
    have h1 : |Real.sin w * t| ≤ t := by
      have h2 : |Real.sin w * t| = |Real.sin w| * |t| := by rw [abs_mul]
      rw [h2, abs_of_pos ht1]
      exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one w) (le_of_lt ht1)).trans (by rw [one_mul])
    rw [← sq_abs (Real.sin w * t)]
    nlinarith [h1, ht2, abs_nonneg (Real.sin w * t)]
  have hanti : AntitoneOn (deriv (fun w => asn (Real.sin w * t))) (Set.Ioo 0 Real.pi) := by
    intro u hu v hv huv
    rw [HasDerivAt.deriv (hFderiv u), HasDerivAt.deriv (hFderiv v)]
    have hBu : 0 < Real.sqrt (1 - (Real.sin u * t) ^ 2) := hBpos u
    have hBv : 0 < Real.sqrt (1 - (Real.sin v * t) ^ 2) := hBpos v
    rw [div_le_div_iff₀ hBv hBu, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht1.le
    -- goal : cos v * Bu ≤ cos u * Bv
    have hsu0 : 0 ≤ Real.sin u := hsinnonneg u hu.1 hu.2
    have hsv0 : 0 ≤ Real.sin v := hsinnonneg v hv.1 hv.2
    have hsq1 : Real.sqrt (1 - (Real.sin v * t) ^ 2) ^ 2 = 1 - (Real.sin v * t) ^ 2 :=
      Real.sq_sqrt (by linarith [hsqle v])
    have hsq2 : Real.sqrt (1 - (Real.sin u * t) ^ 2) ^ 2 = 1 - (Real.sin u * t) ^ 2 :=
      Real.sq_sqrt (by linarith [hsqle u])
    have ecu : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u]
    have ecv : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq v]
    have h2 : (0:ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht2]
    have hX2 : (Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2)) ^ 2
        = Real.cos u ^ 2 * (1 - (Real.sin v * t) ^ 2) := by
      rw [mul_pow, hsq1]
    have hY2 : (Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2)) ^ 2
        = Real.cos v ^ 2 * (1 - (Real.sin u * t) ^ 2) := by
      rw [mul_pow, hsq2]
    rcases le_or_gt v (Real.pi / 2) with hvle | hvgt
    · -- both arguments in (0, π/2]
      have hcu0 : 0 ≤ Real.cos u := hcosnonneg u hu.1 (le_trans huv hvle)
      have hcv0 : 0 ≤ Real.cos v := hcosnonneg v hv.1 hvle
      have hsineq : Real.sin u ≤ Real.sin v := by
        rcases lt_or_eq_of_le huv with h | h
        · exact le_of_lt (Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := u)
            (by linarith [hu.1, Real.pi_pos]) hvle h)
        · exact h ▸ le_refl _
      have hsq' : (Real.sin u) ^ 2 ≤ (Real.sin v) ^ 2 := by
        nlinarith [hsu0, hsv0, hsineq, sq_nonneg (Real.sin u), sq_nonneg (Real.sin v)]
      have hY2X2 : (Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2)) ^ 2
          ≤ (Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2)) ^ 2 := by
        rw [hX2, hY2, ecu, ecv, ← sub_nonneg]
        have hexp : (1 - Real.sin u ^ 2) * (1 - (Real.sin v * t) ^ 2)
            - (1 - Real.sin v ^ 2) * (1 - (Real.sin u * t) ^ 2)
            = (1 - t ^ 2) * ((Real.sin v) ^ 2 - (Real.sin u) ^ 2) := by
          ring
        rw [hexp]
        exact mul_nonneg h2 (sub_nonneg.mpr hsq')
      exact le_of_sq_le_sq hY2X2 (mul_nonneg hcu0 hBv.le)
    · -- v > π/2
      rcases le_or_gt u (Real.pi / 2) with hucase | hucase
      · -- mixed: cos u ≥ 0 ≥ cos v
        have hcu0 : 0 ≤ Real.cos u := hcosnonneg u hu.1 hucase
        have hcv0 : Real.cos v ≤ 0 := hcosnonpos v hvgt.le hv.2
        have hX0 : 0 ≤ Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2) :=
          mul_nonneg hcu0 hBv.le
        have hY0 : Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcv0 hBu.le
        linarith
      · -- both in [π/2, π): mirror of the first case
        have hcu0 : Real.cos u ≤ 0 := hcosnonpos u hucase.le hu.2
        have hcv0 : Real.cos v ≤ 0 := hcosnonpos v (hucase.le.trans huv) hv.2
        have hsineq : Real.sin v ≤ Real.sin u := by
          rcases lt_or_eq_of_le huv with h | h
          · have h1 : Real.sin (Real.pi - v) ≤ Real.sin (Real.pi - u) :=
              le_of_lt (Real.sin_lt_sin_of_lt_of_le_pi_div_two
                (le_trans (by linarith [Real.pi_pos])
                  (sub_nonneg.mpr (by linarith [hv.2])))
                (by linarith [hucase.le]) (by linarith [h]))
            rwa [Real.sin_pi_sub, Real.sin_pi_sub] at h1
          · exact h ▸ le_refl _
        have hsq' : (Real.sin v) ^ 2 ≤ (Real.sin u) ^ 2 := by
          nlinarith [hsu0, hsv0, hsineq, sq_nonneg (Real.sin u), sq_nonneg (Real.sin v)]
        have hX2Y2 : (Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2)) ^ 2
            ≤ (Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2)) ^ 2 := by
          rw [hX2, hY2, ecu, ecv, ← sub_nonneg]
          have hexp : (1 - Real.sin v ^ 2) * (1 - (Real.sin u * t) ^ 2)
              - (1 - Real.sin u ^ 2) * (1 - (Real.sin v * t) ^ 2)
              = (1 - t ^ 2) * ((Real.sin u) ^ 2 - (Real.sin v) ^ 2) := by
            ring
          rw [hexp]
          nlinarith [h2, hsq', hsu0, hsv0]
        have hYneg : 0 ≤ -(Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2)) := by
          rw [neg_nonneg]
          nlinarith [hcv0, hBu.le]
        have hXneg : 0 ≤ -(Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2)) := by
          rw [neg_nonneg]
          nlinarith [hcu0, hBv.le]
        have hfin := le_of_sq_le_sq
          (a := -(Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2)))
          (b := -(Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2)))
          (by have h1 : (-(Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2))) ^ 2
                = (Real.cos u * Real.sqrt (1 - (Real.sin v * t) ^ 2)) ^ 2 := neg_sq _
              have h2 : (-(Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2))) ^ 2
                = (Real.cos v * Real.sqrt (1 - (Real.sin u * t) ^ 2)) ^ 2 := neg_sq _
              rw [h1, h2]; exact hX2Y2) hYneg
        linarith
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 Real.pi) ?_ ?_
    (by rw [interior_Icc]; exact hanti)
  · exact (Real.continuous_arcsin.comp (Real.continuous_sin.mul_const t)).continuousOn
  · intro z hz
    rw [interior_Icc] at hz
    exact (hFderiv z).differentiableAt.differentiableWithinAt

/-- HOL `convex_sum_corollary` (counting_spheres.hl:4276). Filled via the
concavity of `u ↦ asn (sin u * t)` and Jensen's inequality with uniform
weights `1/n`. -/
theorem convex_sum_corollary (n : ℕ) (t : ℝ) (bet : ℕ → ℝ) (hn : 0 < n)
    (ht : 0 < t ∧ t < 1) (hsum : ∑ i ∈ Finset.Icc 1 n, bet i = Real.pi)
    (hb : ∀ i : ℕ, i ∈ Finset.Icc 1 n → 0 ≤ bet i ∧ bet i ≤ Real.pi) :
    Real.pi - n * asn (Real.sin (Real.pi / n) * t) ≤
      ∑ i ∈ Finset.Icc 1 n, (bet i - asn (Real.sin (bet i) * t)) := by
  have hcc := p22_arcsin_sin_concave ht.1 ht.2
  have hw1 : ∑ i ∈ Finset.Icc 1 n, (1 / n : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    field_simp
  have hmem : ∀ i ∈ Finset.Icc 1 n, bet i ∈ Set.Icc 0 Real.pi := fun i hi =>
    Set.mem_Icc.mpr ⟨(hb i hi).1, (hb i hi).2⟩
  have hj := ConcaveOn.le_map_sum (𝕜 := ℝ) (β := ℝ) (s := Set.Icc 0 Real.pi)
    (f := fun u => asn (Real.sin u * t)) (t := Finset.Icc 1 n) (w := fun _ => 1 / n)
    (p := bet) hcc (fun i _ => by positivity) hw1 hmem
  simp only [smul_eq_mul] at hj
  have hsumw : ∑ i ∈ Finset.Icc 1 n, (1 / n : ℝ) * bet i = Real.pi / n := by
    rw [← Finset.mul_sum, hsum]
    field_simp
  rw [hsumw] at hj
  have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn.le
  have hlhs : ∑ i ∈ Finset.Icc 1 n, asn (Real.sin (bet i) * t)
      ≤ n * asn (Real.sin (Real.pi / n) * t) := by
    have h1 := mul_le_mul_of_nonneg_left hj hn'
    rw [Finset.mul_sum] at h1
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans h1
    have hni : ((n:ℝ) * ((1:ℝ) / n)) = 1 := by field_simp
    rw [← mul_assoc, hni, one_mul]
  have hrhs : ∑ i ∈ Finset.Icc 1 n, (bet i - asn (Real.sin (bet i) * t))
      = Real.pi - ∑ i ∈ Finset.Icc 1 n, asn (Real.sin (bet i) * t) := by
    rw [Finset.sum_sub_distrib, hsum]
  rw [hrhs]
  linarith [hlhs]

/-- HOL `SOL_SUBSET` (counting_spheres.hl:4305). Filled from `sol_spec` and
monotonicity of real-valued measure. -/
theorem SOL_SUBSET (x : V3) (s t : Set V3) (r : ℝ) (hr : 0 < r)
    (hms : MeasurableSet (s ∩ normballP22 x r)) (hmt : MeasurableSet (t ∩ normballP22 x r))
    (hsub : s ⊆ t) (hrs : radialNorm r x (s ∩ normballP22 x r))
    (hrt : radialNorm r x (t ∩ normballP22 x r)) : sol x s ≤ sol x t := by
  rw [sol_spec hr hms hrs, sol_spec hr hmt hrt]
  refine (div_le_div_iff₀ (b := r ^ 3) (d := r ^ 3) (by positivity) (by positivity)).mpr ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)
  exact MeasureTheory.measureReal_mono (Set.inter_subset_inter hsub Subset.rfl)
    (ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right)
      (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x) (r := r))))

private theorem p22g_sum_Icc_eq_range (n : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ Finset.Icc 1 n, F i) = ∑ i ∈ Finset.range n, F (i + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_range_succ]
    ring

/-- HOL `GOTCJAH` (counting_spheres.hl:4366, via GOTCJAH_concl). GIANT. -/
theorem GOTCJAH (c : Set V3) (v : V3) (b : ℝ) (P : Set V3) (WF : Set V3) (t : ℝ)
    (n : ℕ) (hP : polyhedron P) (hbP : Bornology.IsBounded P) (hb : 0 < b)
    (hi : (0 : V3) ∈ interior P) (hf : FacetOf c P) (hfc : fchanged c = WF)
    (ht : 0 < t ∧ t < 1)
    (hc : c = P ∩ {p : V3 | p ⬝ᵥ v = b} ∧ rconeGt 0 v t ⊆ WF)
    (hsize : ({u : Set V3 | FacetOf u c}).Finite ∧ ({u : Set V3 | FacetOf u c}).ncard = n) :
    2 * Real.pi - 2 * n * asn (t * Real.sin (Real.pi / n)) ≤ sol 0 WF := by
  classical
  -- ## 1. preparation
  set A : Set V3 := {p : V3 | p ⬝ᵥ v = b} with hAdef
  set u0 : V3 := (b / (v ⬝ᵥ v)) • v with hu0def
  obtain ⟨hcPA, hsub⟩ := hc
  have hPA : P ∩ A = c := by rw [← hcPA]
  obtain ⟨hcA, hv0, hvv, _hu0cone, hu0c, hconeA, u, hncv⟩ :=
    gotcjah_prep c v b P WF t n u0 A hP hbP hb hi hf hAdef hu0def hfc ht hPA hsub hsize
  -- ## 2. enumerate the facet's edges
  have hsub1 : rconeGt 0 v t ⊆ fchanged c := by rw [hfc]; exact hsub
  obtain ⟨g, h, hg, hgcyc, hh, hord, hhalf, hperp, hn1, hgnc, hhnc, hazimlt⟩ :=
    EUSOTYP2_general P c A n t u v b hP hbP hi hf hcA hPA hAdef hsize hb ht.1 ht.2 hncv hsub1 hconeA
  -- ## 3. per-index wedge piece from `gotcjah_sol_lemma`
  have hnext : ∀ i : ℕ, i ∈ Finset.Icc 1 n → i + 1 ∈ Finset.Icc 1 n ∨ i = n := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases h : i + 1 ≤ n
    · left; rw [Finset.mem_Icc]; omega
    · right; omega
  have hg_next : ∀ i : ℕ, i ∈ Finset.Icc 1 n → g (i + 1) ∈ c ∧ Real.cos (arcV 0 v (g (i + 1))) = t := by
    intro i hi
    rcases hnext i hi with hin | hieq
    · exact hg (i + 1) hin
    · have : i + 1 = n + 1 := by omega
      rw [this, hgcyc]
      exact hg 1 (by rw [Finset.mem_Icc]; omega)
  have hnc_next : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ¬ Collinear3 0 v (g (i + 1)) := by
    intro i hi
    rcases hnext i hi with hin | hieq
    · exact hgnc (i + 1) hin
    · have : i + 1 = n + 1 := by omega
      rw [this, hgcyc]
      exact hgnc 1 (by rw [Finset.mem_Icc]; omega)
  have hiP : (0 : V3) ∈ interior P := hi
  have hex : ∀ i : ℕ, i ∈ Finset.Icc 1 n → ∃ X : Set V3,
      X ⊆ wedge 0 v (g i) (g (i + 1)) ∩ WF ∧
      MeasurableSet (X ∩ normballP22 0 1) ∧
      radialNorm 1 0 (X ∩ normballP22 0 1) ∧
      2 * (azim 0 v (g i) (g (i + 1)) / 2 - asn (Real.sin (azim 0 v (g i) (g (i + 1)) / 2) * t))
        = sol 0 X := by
    intro i hi
    have hlt := hazimlt i hi
    have hp := hperp i hi
    obtain ⟨X, hXsub, hXmeas, hXrad, hXsol⟩ :=
      gotcjah_sol_lemma c v b P WF t 1 (azim 0 v (g i) (g (i + 1)) / 2) (g i) (h i) (g (i + 1))
        (b / (v ⬝ᵥ v)) hP hbP hb hiP hf hfc ht (by norm_num) (div_pos hb hvv)
        hPA hsub hv0 hvv (hg i hi).2 (hg_next i hi).2
        (by rw [← hu0def]; exact hu0c) (hg i hi).1 (hh i hi) (hg_next i hi).1
        (hgnc i hi) (hhnc i hi) (hnc_next i hi) rfl hlt (hhalf i hi).1 (hhalf i hi).2
        hp.1 hp.2.2.1 hp.2.1 hp.2.2.2
    exact ⟨X, hXsub, hXmeas, hXrad, hXsol⟩
  let X : ℕ → Set V3 := fun i =>
    if hi : i ∈ Finset.Icc 1 n then Classical.choose (hex i hi) else ∅
  have hX : ∀ i (hi : i ∈ Finset.Icc 1 n),
      X i ⊆ wedge 0 v (g i) (g (i + 1)) ∩ WF ∧
      MeasurableSet (X i ∩ normballP22 0 1) ∧
      radialNorm 1 0 (X i ∩ normballP22 0 1) ∧
      2 * (azim 0 v (g i) (g (i + 1)) / 2 - asn (Real.sin (azim 0 v (g i) (g (i + 1)) / 2) * t))
        = sol 0 (X i) := by
    intro i hi
    have hspec := Classical.choose_spec (hex i hi)
    have hXi : X i = Classical.choose (hex i hi) := by
      unfold X
      exact dif_pos hi
    rw [hXi]
    exact hspec
  -- ## 4. pairwise disjointness
  have hdisj : ∀ j k : ℕ, j ∈ Finset.Icc 1 n → k ∈ Finset.Icc 1 n → j ≠ k → Disjoint (X j) (X k) := by
    intro j k hj hk hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    have h1 : z ∈ wedge 0 v (g j) (g (j + 1)) := ((hX j hj).1 hzj).1
    have h2 : z ∈ wedge 0 v (g k) (g (k + 1)) := ((hX k hk).1 hzk).1
    have hwd := WEDGE_ORDER_DISJOINT 0 v u n g hncv hgnc hgcyc hord j k hj hk hjk
    have hmem : z ∈ wedge 0 v (g j) (g (j + 1)) ∩ wedge 0 v (g k) (g (k + 1)) := ⟨h1, h2⟩
    rw [hwd] at hmem
    exact hmem
  -- ## 5. sum of half-azimuths is pi
  have hazsum := ORDER_AZIM_SUM2Pi 0 v u n g hncv hgnc hgcyc hn1 hord
  have hsum_pi : ∑ i ∈ Finset.Icc 1 n, azim 0 v (g i) (g (i + 1)) / 2 = Real.pi := by
    calc ∑ i ∈ Finset.Icc 1 n, azim 0 v (g i) (g (i + 1)) / 2
        = ∑ i ∈ Finset.Icc 1 n, (1 / 2) * azim 0 v (g i) (g (i + 1)) := by
          refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = (1 / 2) * ∑ i ∈ Finset.Icc 1 n, azim 0 v (g i) (g (i + 1)) := by
          rw [Finset.mul_sum]
      _ = Real.pi := by rw [hazsum]; ring
  -- ## 6. Jensen bound
  have hsum_range : ∑ i ∈ Finset.range n, azim 0 v (g (i + 1)) (g (i + 2)) / 2 = Real.pi := by
    rw [← p22g_sum_Icc_eq_range n (fun i => azim 0 v (g i) (g (i + 1)) / 2)]
    exact hsum_pi
  have hbet_bounds : ∀ i : ℕ, i < n →
      0 ≤ azim 0 v (g (i + 1)) (g (i + 2)) / 2 ∧ azim 0 v (g (i + 1)) (g (i + 2)) / 2 ≤ Real.pi := by
    intro i hi
    have hiI : i + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    have hlt := hazimlt (i + 1) hiI
    have hnn := azim_nonneg 0 v (g (i + 1)) (g (i + 2))
    constructor <;> linarith
  have hconv := GOTCJAH_convex_sum n t (fun i => azim 0 v (g (i + 1)) (g (i + 2)) / 2) Real.pi
    (by omega) (by
      have hn1' : (1:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt hn1
      nlinarith [Real.pi_pos]) Real.pi_pos.le ht hsum_range hbet_bounds
  -- ## 7. termwise identity
  have hterm : ∀ i ∈ Finset.range n,
      2 * (azim 0 v (g (i + 1)) (g (i + 2)) / 2
        - asn (Real.sin (azim 0 v (g (i + 1)) (g (i + 2)) / 2) * t)) = sol 0 (X (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hiI : i + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    exact (hX (i + 1) hiI).2.2.2
  have h2sum : 2 * (∑ i ∈ Finset.range n,
      (azim 0 v (g (i + 1)) (g (i + 2)) / 2
        - asn (Real.sin (azim 0 v (g (i + 1)) (g (i + 2)) / 2) * t)))
      = ∑ i ∈ Finset.range n, sol 0 (X (i + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  -- ## 8. sol additivity on the partial unions
  have hstep : ∀ m : ℕ, (⋃ i ∈ Finset.range (m + 1), X (i + 1))
      = (⋃ i ∈ Finset.range m, X (i + 1)) ∪ X (m + 1) := by
    intro m
    ext z
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
    constructor
    · rintro ⟨i, hi, hz⟩
      by_cases h : i < m
      · exact Or.inl ⟨i, h, hz⟩
      · right
        rwa [show i = m from by omega] at hz
    · rintro (⟨i, hi, hz⟩ | hz)
      · exact ⟨i, by omega, hz⟩
      · exact ⟨m, by omega, hz⟩
  have hPmeas : ∀ m : ℕ, m ≤ n →
      MeasurableSet ((⋃ i ∈ Finset.range m, X (i + 1)) ∩ normballP22 0 1) ∧
      radialNorm 1 0 ((⋃ i ∈ Finset.range m, X (i + 1)) ∩ normballP22 0 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hempty : (⋃ i ∈ Finset.range 0, X (i + 1)) = (∅ : Set V3) := by simp
      rw [hempty, Set.empty_inter]
      exact ⟨MeasurableSet.empty, ⟨Set.empty_subset _, fun u hu => absurd hu (Set.notMem_empty u)⟩⟩
    | succ m ih =>
      intro hm
      have hle : m ≤ n := by omega
      have hmI : m + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
      have hprev := ih hle
      have hXm : MeasurableSet (X (m + 1) ∩ normballP22 0 1) ∧
          radialNorm 1 0 (X (m + 1) ∩ normballP22 0 1) :=
        ⟨(hX (m + 1) hmI).2.1, (hX (m + 1) hmI).2.2.1⟩
      rw [hstep m, Set.union_inter_distrib_right]
      exact ⟨hprev.1.union hXm.1, p22w4_radial_union 1 0 _ _ hprev.2 hXm.2⟩
  have hdisjU : ∀ m : ℕ, m + 1 ≤ n →
      Disjoint (⋃ i ∈ Finset.range m, X (i + 1)) (X (m + 1)) := by
    intro m hm
    rw [Set.disjoint_left]
    intro z hz hz2
    simp only [Set.mem_iUnion, Finset.mem_range] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    have hiI : i + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    have hmI : m + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    have hne : i + 1 ≠ m + 1 := by omega
    have hd := hdisj (i + 1) (m + 1) hiI hmI hne
    rw [Set.disjoint_left] at hd
    exact hd hzi hz2
  have hsolU : ∀ m : ℕ, m ≤ n →
      sol 0 (⋃ i ∈ Finset.range m, X (i + 1)) = ∑ i ∈ Finset.range m, sol 0 (X (i + 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hempty : (⋃ i ∈ Finset.range 0, X (i + 1)) = (∅ : Set V3) := by simp
      rw [hempty, p22w4_sol_empty, Finset.range_zero, Finset.sum_empty]
    | succ m ih =>
      intro hm
      have hle : m ≤ n := by omega
      have hmI : m + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
      have hprev := hPmeas m hle
      have hXm := (hX (m + 1) hmI)
      rw [hstep m, p22w4_sol_disjoint_union 0 _ _ 1 (by norm_num) hprev.1 hXm.2.1
        (hdisjU m hm) hprev.2 hXm.2.2.1, ih hle, Finset.sum_range_succ]
  -- ## 9. the union sits in WF
  have hUsub : (⋃ i ∈ Finset.range n, X (i + 1)) ⊆ WF := by
    intro z hz
    simp only [Set.mem_iUnion, Finset.mem_range] at hz
    obtain ⟨i, hi, hzi⟩ := hz
    have hiI : i + 1 ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc]; omega
    exact ((hX (i + 1) hiI).1 hzi).2
  have hWFmeas : MeasurableSet (WF ∩ normballP22 0 1) := by
    rw [← hfc]
    exact FCHANGED_MEASURABLE P c 1 hbP hP hi hf
  have hWFrad : radialNorm 1 0 (WF ∩ normballP22 0 1) := by
    rw [← hfc]
    exact FCHANGED_RADIAL P c 1 hbP hP hi hf
  have hle : sol 0 (⋃ i ∈ Finset.range n, X (i + 1)) ≤ sol 0 WF :=
    SOL_SUBSET 0 _ WF 1 (by norm_num) (hPmeas n le_rfl).1 hWFmeas hUsub (hPmeas n le_rfl).2 hWFrad
  -- ## 10. assemble
  have hsolU_n := hsolU n le_rfl
  have hconv' : Real.pi - (n : ℝ) * asn (t * Real.sin (Real.pi / n))
      ≤ ∑ i ∈ Finset.range n,
        (azim 0 v (g (i + 1)) (g (i + 2)) / 2
          - asn (Real.sin (azim 0 v (g (i + 1)) (g (i + 2)) / 2) * t)) := by
    simpa only [mul_comm (t : ℝ) (Real.sin _)] using hconv
  linarith


/-- HOL `rcone_def_alt` (counting_spheres.hl:4561). -/
theorem rcone_def_alt (v : V3) (t : ℝ) (p : V3) :
    p ∈ rconeGt 0 v t ↔ ‖p‖ * ‖v‖ * t < p ⬝ᵥ v := by
  simp [rconeGt, dist_zero_right]

/-- HOL `rcone_refl` (counting_spheres.hl:4570). -/
theorem rcone_refl (v : V3) (t : ℝ) (ht : t < 1) (hv : v ≠ 0) : v ∈ rconeGt 0 v t := by
  rw [rcone_def_alt]
  have hnn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [← norm_sq_eq_dot v, pow_two ‖v‖]
  nlinarith [sq_pos_of_pos (mul_pos hnn (sub_pos.mpr ht))]

/-- HOL `rcone_nz` (counting_spheres.hl:4586). -/
theorem rcone_nz (v p : V3) (t : ℝ) (ht : 0 < t) (hp : p ∈ rconeGt 0 v t) :
    p ≠ 0 ∧ v ≠ 0 := by
  rw [rcone_def_alt] at hp
  exact ⟨fun h0 => by subst h0; simp at hp, fun h0 => by subst h0; simp at hp⟩

/-- HOL `rcone_dot_pos` (counting_spheres.hl:4596). -/
theorem rcone_dot_pos (v : V3) (t : ℝ) (p : V3) (ht : 0 < t)
    (hp : p ∈ rconeGt 0 v t) : 0 < p ⬝ᵥ v := by
  have h := (rcone_def_alt v t p).mp hp
  have hnn : 0 ≤ ‖p‖ * ‖v‖ * t := by
    positivity
  linarith

/-- HOL `cos_bounds_0_Pi2` (counting_spheres.hl:4643). -/
theorem cos_bounds_0_Pi2 (x : ℝ) (h1 : 0 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x ∧ Real.cos x < 1 := by
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, ?_⟩
  have h := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, Real.pi_pos.le⟩)
    (Set.mem_Icc.mpr ⟨h1.le, le_trans h2.le (by linarith [Real.pi_pos])⟩) h1
  simpa using h

/-- `arcV 0 p v` is Mathlib's vector angle `InnerProductGeometry.angle p v`. -/
private theorem p22_arcV_eq_angle (p v : V3) :
    arcV 0 p v = InnerProductGeometry.angle p v := by
  rw [arcV, InnerProductGeometry.angle, dist_zero_right, dist_zero_right]
  congr 1
  rw [← inner_eq_dot]
  simp

/-- Cosine of `arcV 0 p v` is the normalized dot product. -/
private theorem p22_cos_arcV (p v : V3) (hp : p ≠ 0) (hv : v ≠ 0) :
    Real.cos (arcV 0 p v) = (p ⬝ᵥ v) / (‖p‖ * ‖v‖) := by
  rw [p22_arcV_eq_angle, InnerProductGeometry.cos_angle, inner_eq_dot]

/-- Members of `[0, π]` for `arcV 0 p v` (any `p v`, degenerate included). -/
private theorem p22_arcV_mem_Icc (p v : V3) : arcV 0 p v ∈ Set.Icc (0:ℝ) Real.pi :=
  Set.mem_Icc.mpr ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- HOL `rcone_gt_arcV` (counting_spheres.hl:4618). Filled: the rcone
inequality is `cos g < cos (arcV 0 p v)` after Cauchy–Schwarz normalization,
and `cos` is strictly antitone on `[0, π]`. -/
theorem rcone_gt_arcV (v p : V3) (g : ℝ) (hg1 : 0 < g) (hg2 : g < Real.pi / 2)
    (hp : p ∈ rconeGt 0 v (Real.cos g)) : arcV 0 p v < g := by
  have hc : 0 < Real.cos g := (cos_bounds_0_Pi2 g hg1 hg2).1
  obtain ⟨hp0, hv0⟩ := rcone_nz v p (Real.cos g) hc hp
  rw [rcone_def_alt] at hp
  have hnn : (0:ℝ) < ‖p‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hp0) (norm_pos_iff.mpr hv0)
  have hp' : Real.cos g < Real.cos (arcV 0 p v) := by
    rw [p22_cos_arcV p v hp0 hv0, lt_div_iff₀ hnn, mul_comm]
    exact hp
  have hgle : g ∈ Set.Icc (0:ℝ) Real.pi :=
    Set.mem_Icc.mpr ⟨hg1.le, by linarith [Real.pi_pos]⟩
  refine lt_of_le_of_ne
    ((Real.strictAntiOn_cos.le_iff_ge hgle (p22_arcV_mem_Icc p v)).mp (le_of_lt hp')) ?_
  intro hcon
  rw [hcon] at hp'
  exact lt_irrefl (Real.cos g) hp'

/-- HOL `rcone_gt_arc_triangle` (counting_spheres.hl:4685). Filled: the
angle triangle inequality (`InnerProductGeometry.angle_le_angle_add_angle`)
plus `rcone_gt_arcV` give `arcV 0 v w < gv + gw`, contradicting `h3`. -/
theorem rcone_gt_arc_triangle (p v w : V3) (gv gw : ℝ) (hw : w ≠ 0)
    (h1 : 0 < gv) (h2 : gv < Real.pi / 2) (hp : p ∈ rconeGt 0 v (Real.cos gv))
    (h3 : gv + gw ≤ arcV 0 v w) : gw < arcV 0 p w := by
  by_contra hcon
  push_neg at hcon
  have hc : arcV 0 p v < gv := rcone_gt_arcV v p gv h1 h2 hp
  have hvp : arcV 0 v p = arcV 0 p v := by
    rw [p22_arcV_eq_angle v p, p22_arcV_eq_angle p v, InnerProductGeometry.angle_comm]
  have htri : arcV 0 v w ≤ arcV 0 v p + arcV 0 p w := by
    rw [p22_arcV_eq_angle v w, p22_arcV_eq_angle v p, p22_arcV_eq_angle p w]
    exact InnerProductGeometry.angle_le_angle_add_angle v p w
  have hlt : arcV 0 v p < gv := by rw [hvp]; exact hc
  have h6 : arcV 0 v p + arcV 0 p w < arcV 0 v p + gw := by linarith
  have h7 : arcV 0 v p + gw < gv + gw := by linarith
  have hfinal : arcV 0 v w < arcV 0 v w := by linarith
  exact absurd hfinal (lt_irrefl _)

/-- HOL `rcone_gt_facet` (counting_spheres.hl:4710). Filled: `q` is the
positive multiple of `p` of norm `cos gv / cos (arcV 0 p v) < 1`; combining
`rcone_gt_arc_triangle` (angle) with the strict antitonicity of `cos` on
`[0, π]` bounds `p ⬝ᵥ w`, and rescaling gives the claim. -/
theorem rcone_gt_facet (gv gw : ℝ) (v w q p : V3) (h1 : 0 < gv ∧ gv < Real.pi / 2)
    (h2 : 0 < gw ∧ gw < Real.pi / 2) (hw : w ≠ 0)
    (hp : p ∈ rconeGt 0 v (Real.cos gv))
    (hq : q = ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) • p)
    (h4 : gv + gw ≤ arcV 0 v w) : q ⬝ᵥ w < ‖w‖ * Real.cos gw := by
  have hcgv : 0 < Real.cos gv := (cos_bounds_0_Pi2 gv h1.1 h1.2).1
  have hcgw : 0 < Real.cos gw := (cos_bounds_0_Pi2 gw h2.1 h2.2).1
  have hpp : 0 < p ⬝ᵥ v := rcone_dot_pos v (Real.cos gv) p hcgv hp
  obtain ⟨hp0, hv0⟩ := rcone_nz v p (Real.cos gv) hcgv hp
  have hnp : (0:ℝ) < ‖p‖ := norm_pos_iff.mpr hp0
  have hnv : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  have hnn : (0:ℝ) < ‖p‖ * ‖v‖ := mul_pos hnp hnv
  have hcosarc : Real.cos (arcV 0 p v) = (p ⬝ᵥ v) / (‖p‖ * ‖v‖) :=
    p22_cos_arcV p v hp0 hv0
  have hpv : p ⬝ᵥ v = ‖p‖ * ‖v‖ * Real.cos (arcV 0 p v) := by rw [hcosarc]; field_simp
  have harcv : arcV 0 p v < gv := rcone_gt_arcV v p gv h1.1 h1.2 hp
  have hmem_gv : gv ∈ Set.Icc (0:ℝ) Real.pi :=
    Set.mem_Icc.mpr ⟨h1.1.le, by linarith [Real.pi_pos]⟩
  have hcoslt : Real.cos gv < Real.cos (arcV 0 p v) :=
    Real.strictAntiOn_cos (p22_arcV_mem_Icc p v) hmem_gv harcv
  have hqlt : ‖q‖ < 1 := by
    have hcp : 0 < (‖v‖ * Real.cos gv) / (p ⬝ᵥ v) :=
      div_pos (mul_pos hnv hcgv) hpp
    rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hcp, div_mul_eq_mul_div,
      div_lt_iff₀ hpp, one_mul, hpv]
    calc ‖v‖ * Real.cos gv * ‖p‖ = ‖p‖ * ‖v‖ * Real.cos gv := by ring
      _ < ‖p‖ * ‖v‖ * Real.cos (arcV 0 p v) :=
          mul_lt_mul_of_pos_left hcoslt hnn
  -- the angle to w is > gw, so the normalized dot with w is < cos gw
  have harc : gw < arcV 0 p w := rcone_gt_arc_triangle p v w gv gw hw h1.1 h1.2 hp h4
  have hmem_gw : gw ∈ Set.Icc (0:ℝ) Real.pi :=
    Set.mem_Icc.mpr ⟨h2.1.le, by linarith [Real.pi_pos]⟩
  have hcosltw : Real.cos (arcV 0 p w) < Real.cos gw :=
    Real.strictAntiOn_cos hmem_gw (p22_arcV_mem_Icc p w) harc
  have hnpw : (0:ℝ) < ‖p‖ * ‖w‖ := mul_pos hnp (norm_pos_iff.mpr hw)
  have hpw : p ⬝ᵥ w < ‖p‖ * ‖w‖ * Real.cos gw := by
    rw [p22_cos_arcV p w hp0 hw, div_lt_iff₀ hnpw] at hcosltw
    linarith [show Real.cos gw * (‖p‖ * ‖w‖) = ‖p‖ * ‖w‖ * Real.cos gw from by ring]
  have hfin : q ⬝ᵥ w < ‖q‖ * (‖w‖ * Real.cos gw) := by
    have hcp : 0 < (‖v‖ * Real.cos gv) / (p ⬝ᵥ v) := div_pos (mul_pos hnv hcgv) hpp
    have hqn : ‖q‖ = ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * ‖p‖ := by
      rw [hq, norm_smul, Real.norm_eq_abs, abs_of_pos hcp]
    have hsub : ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * (p ⬝ᵥ w)
        < ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * (‖p‖ * ‖w‖ * Real.cos gw) :=
      mul_lt_mul_of_pos_left hpw hcp
    have hstep : ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * (‖p‖ * ‖w‖ * Real.cos gw)
        = ‖q‖ * (‖w‖ * Real.cos gw) := by
      rw [hqn]; ring
    have hqvw : q ⬝ᵥ w = ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * (p ⬝ᵥ w) := by
      rw [hq, dotV_smul_left]
    calc q ⬝ᵥ w = ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * (p ⬝ᵥ w) := hqvw
      _ < ((‖v‖ * Real.cos gv) / (p ⬝ᵥ v)) * (‖p‖ * ‖w‖ * Real.cos gw) := hsub
      _ = ‖q‖ * (‖w‖ * Real.cos gw) := hstep
  calc q ⬝ᵥ w < ‖q‖ * (‖w‖ * Real.cos gw) := hfin
    _ ≤ 1 * (‖w‖ * Real.cos gw) :=
        mul_le_mul_of_nonneg_right (le_of_lt hqlt)
          (le_of_lt (mul_pos (norm_pos_iff.mpr hw) hcgw))
    _ = ‖w‖ * Real.cos gw := one_mul _

/-- HOL `BIJ_SYM` (counting_spheres.hl:4784), restated with `[Nonempty a]`:
in HOL every type is inhabited so a function `b → a` always exists; in Lean it
does not when `a` is empty (e.g. `a = Empty`, `b = Unit`, `A = ∅`, `B = univ`
satisfies the hypothesis), so the side condition is required.  Filled via the
`invFunOn` inverse bijection. -/
theorem BIJ_SYM {a : Type*} {b : Type*} [Nonempty a] (A : Set a) (B : Set b)
    (h : ∃ f : a → b, Set.BijOn f A B) : ∃ g : b → a, Set.BijOn g B A := by
  obtain ⟨f, hf⟩ := h
  exact ⟨Function.invFunOn f A, hf.symm hf.invOn_invFunOn.symm⟩

/-- HOL `BIJ_TRANS` (counting_spheres.hl:4793). -/
theorem BIJ_TRANS {a b c : Type*} (A : Set a) (B : Set b) (C : Set c)
    (h1 : ∃ f : a → b, Set.BijOn f A B) (h2 : ∃ g : b → c, Set.BijOn g B C) :
    ∃ h : a → c, Set.BijOn h A C := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  exact ⟨g ∘ f, Set.BijOn.comp hg hf⟩

/-- HOL `PREIMAGE_BIJ` (counting_spheres.hl:4802), restated faithfully with
`[Nonempty b]`: HOL's `preimage A f {c}` is `{x ∈ A | f x = c}`, whereas the
original port dropped the `A`/`B` restrictions in `h3`, which breaks the
theorem (take `a = Unit`, `b = c = ℕ`, `A = ∅`, `B = C = {0}`,
`f = g = const 0`: the hypotheses hold but no bijection `∅ → {0}` is onto).
The `Nonempty b` side condition is needed because the total map `a → b` of the
conclusion need not exist otherwise (`a = Unit`, `b = Empty`, `A = B = C = ∅`).
Filled by the HOL choice argument `q a := p_{f a} a`. -/
theorem PREIMAGE_BIJ {a b c : Type*} [Nonempty b] (A : Set a) (B : Set b) (C : Set c)
    (f : a → c) (g : b → c)
    (h1 : ∀ x : a, x ∈ A → f x ∈ C) (h2 : ∀ y : b, y ∈ B → g y ∈ C)
    (h3 : ∀ z : c, z ∈ C → ∃ p, Set.BijOn p {x : a | x ∈ A ∧ f x = z}
      {y : b | y ∈ B ∧ g y = z}) :
    ∃ q, Set.BijOn q A B := by
  classical
  -- totalize the choice: for `z ∉ C` take an arbitrary map (never used below)
  have ht : ∀ z : c, ∃ p : a → b,
      (z ∈ C → Set.BijOn p {x : a | x ∈ A ∧ f x = z} {y : b | y ∈ B ∧ g y = z}) := by
    intro z
    by_cases hz : z ∈ C
    · obtain ⟨p, hp⟩ := h3 z hz
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => Classical.choice ‹Nonempty b›, fun hz' => absurd hz' hz⟩
  choose pp hpp using ht
  refine ⟨fun x => pp (f x) x, ?_⟩
  have hmem : ∀ x : a, x ∈ A → pp (f x) x ∈ B ∧ g (pp (f x) x) = f x := by
    intro x hx
    show pp (f x) x ∈ {y : b | y ∈ B ∧ g y = f x}
    exact (hpp (f x) (h1 x hx)).mapsTo ⟨hx, rfl⟩
  refine ⟨fun x hx => (hmem x hx).1, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [] at heq
    have hg₁ := (hmem x₁ hx₁).2
    have hg₂ := (hmem x₂ hx₂).2
    have hf12 : f x₁ = f x₂ := by rw [← hg₁, ← hg₂, heq]
    have hp12 : pp (f x₁) = pp (f x₂) := by rw [hf12]
    rw [← hp12] at heq
    exact (hpp (f x₁) (h1 x₁ hx₁)).injOn ⟨hx₁, rfl⟩ ⟨hx₂, hf12.symm⟩ heq
  · intro y hy
    obtain ⟨x, hxmem, hex⟩ := (hpp (g y) (h2 y hy)).surjOn ⟨hy, rfl⟩
    refine ⟨x, hxmem.1, ?_⟩
    show pp (f x) x = y
    rw [hxmem.2]
    exact hex

/-- `setOfEdgeP22` agrees with `Fan.setOfEdge` under `FAN` (the extra
`w ∈ V` conjunct is implied by `⋃₀ E ⊆ V`). -/
private theorem setOfEdgeP22_eq_fan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) (v : V3) :
    setOfEdgeP22 v V E = Fan.setOfEdge v V E := by
  ext w
  simp only [setOfEdgeP22, Fan.setOfEdge, Set.mem_setOf_eq]
  exact ⟨fun hw => ⟨hw, hfan.1 (Set.mem_sUnion.mpr ⟨{v, w}, hw, by simp⟩)⟩,
    fun hw => hw.1⟩

/-- Two distinct vertices of an edge of a `FAN` (edges have cardinality two,
`Fan.Graph`). -/
private theorem p22_pair_ne {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) {a b : V3} (hab : ({a, b} : Set V3) ∈ E) : a ≠ b := by
  have h2 : ({a, b} : Set V3).ncard = 2 := by
    obtain ⟨hf, hc⟩ := hfan.2.1 _ hab
    rw [← hc, Set.ncard_eq_toFinset_card _ hf]
  intro heq
  have hsingle : ({a, b} : Set V3) = {b} := by ext z; simp [heq]
  rw [hsingle, Set.ncard_singleton] at h2
  norm_num at h2

/-- `conforming_fan` of a bounded polyhedron (counting_spheres.hl:4842):
`POLYHEDRON_FAN` + `POLYTOPE_FAN80` + `CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON`
into `PIIJBJK`. -/
theorem conformingFanOfPolyhedronP22 (p : Set V3) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) :
    conformingFan 0 (verticesP22 p) (edgesP22 p) (fanOfPolyhedronP22 p hb hp hi) := by
  have hfan := fanOfPolyhedronP22 p hb hp hi
  refine PIIJBJK 0 (verticesP22 p) (edgesP22 p) hfan ⟨hfan, ?_, ?_⟩
  · intro v hv
    have h := CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON hb hp hi v hv
    rwa [← edgesP22_eq_edgesP7 p] at h
  · have h := POLYTOPE_FAN80 hb hp hi
    rwa [← edgesP22_eq_edgesP7 p] at h

/-- HOL `WBLARHH_BIJ` (polyhedron.hl:3180): `dartset_leads_into_fan` is a
bijection from the face set onto the topological components — the ~12-line
corollary of `WBLARHH` (:3158) + `PIIJBJK`.  (Left unported by PolyAuto7;
added here because #4/#7 consume it.) -/
theorem WBLARHH_BIJ (p : Set V3) (hb : Bornology.IsBounded p) (hp : polyhedron p)
    (hi : (0 : V3) ∈ interior p) :
    Set.BijOn (dartsetLeadsIntoFanP22 0 (verticesP22 p) (edgesP22 p))
      ((hypermapOfPolyhedronP22 p hb hp hi).faceSet : Set (Set Dart3))
      (Fan.topologicalComponentYfan 0 (verticesP22 p) (edgesP22 p)) := by
  let hfan : Fan.FAN 0 (verticesP22 p) (edgesP22 p) := fanOfPolyhedronP22 p hb hp hi
  have hcard : ∀ v ∈ verticesP22 p,
      1 < (Fan.setOfEdge v (verticesP22 p) (edgesP22 p)).ncard := by
    intro v hv
    have h := CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON hb hp hi v hv
    rwa [← edgesP22_eq_edgesP7 p] at h
  have h80 : fan80 0 (verticesP22 p) (edgesP22 p) := by
    have h := POLYTOPE_FAN80 hb hp hi
    rwa [← edgesP22_eq_edgesP7 p] at h
  have hbij := (conformingFanOfPolyhedronP22 p hb hp hi).2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    exact dartset_leads_into_is_topological_component_yfan hfan hcard h80 hf
  · intro f1 hf1 f2 hf2 heq
    have hs := dartset_leads_into_is_topological_component_yfan hfan hcard h80 hf1
    obtain ⟨g, -, huniq⟩ := hbij _ hs
    exact (huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, heq⟩).symm
  · intro s hs
    obtain ⟨f, ⟨hf, hsf⟩, -⟩ := hbij s hs
    exact ⟨f, hf, hsf.symm⟩

/-- HOL `BIJ_FACET_HYPERFACE` (counting_spheres.hl:4821): `BIJ_TRANS`
through `topological_component_yfan` — `AMHFNXP_BIJ` (facets → components)
composed with `WBLARHH_BIJ` (faces → components). -/
theorem BIJ_FACET_HYPERFACE (p : Set V3) (hp : polyhedron p) (hb : Bornology.IsBounded p)
    (hi : (0 : V3) ∈ interior p) :
    ∃ b : Set V3 → Set Dart3, Set.BijOn b
      {f : Set V3 | FacetOf f p}
      ((hypermapOfPolyhedronP22 p hb hp hi).faceSet : Set (Set Dart3)) := by
  have h1 : Set.BijOn fchanged_p7 {f : Set V3 | FacetOf_p7 f p}
      (Fan.topologicalComponentYfan 0 (verticesP22 p) (edgesP22 p)) := by
    rw [edgesP22_eq_edgesP7]
    exact AMHFNXP_BIJ hb hp hi
  haveI : Nonempty (Set Dart3) := ⟨∅⟩
  obtain ⟨g, hg⟩ := BIJ_SYM
    ((hypermapOfPolyhedronP22 p hb hp hi).faceSet : Set (Set Dart3))
    (Fan.topologicalComponentYfan 0 (verticesP22 p) (edgesP22 p))
    ⟨_, WBLARHH_BIJ p hb hp hi⟩
  exact BIJ_TRANS _ _ _ ⟨_, h1⟩ ⟨g, hg⟩

/-- HOL `POLYHEDRON_CONFORMING_FAN` (counting_spheres.hl:4842). -/
theorem POLYHEDRON_CONFORMING_FAN (p : Set V3) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) :
    ∃ h : Fan.FAN 0 (verticesP22 p) (edgesP22 p),
      conformingFan 0 (verticesP22 p) (edgesP22 p) h :=
  ⟨fanOfPolyhedronP22 p hb hp hi, conformingFanOfPolyhedronP22 p hb hp hi⟩

/-- HOL `POLYHEDRON_D1_D` (counting_spheres.hl:4855): `d_fan = d1_fan`
(both are the contracted `dart1OfFan` under the `hypermapOfFan` encoding). -/
theorem POLYHEDRON_D1_D (p : Set V3) (hb : Bornology.IsBounded p) (hp : polyhedron p)
    (hi : (0 : V3) ∈ interior p) :
    dFanP22 0 (verticesP22 p) (edgesP22 p) (fanOfPolyhedronP22 p hb hp hi)
      = d1FanP22 0 (verticesP22 p) (edgesP22 p) :=
  dFanP22_eq_dart1 0 (verticesP22 p) (edgesP22 p) (fanOfPolyhedronP22 p hb hp hi)

/-- `hypermapOfFan` 的 `edgeMap` 在 dart 上就是 `eFanPair`（HOL
`hypermap_of_fan_rep` 的 e-分量；同 ConformingAuto23 的私有版本）。 -/
private theorem p22_edgeMap_eq (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) {d : Dart3} (hd : d ∈ Fan.dart1OfFan V E) :
    (Fan.hypermapOfFan x V E hfan).edgeMap d = Fan.eFanPair V E d := by
  unfold Fan.hypermapOfFan Fan.extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Fan.res
  rw [if_pos (by simpa [(Fan.finite_dart1_fan hfan).coe_toFinset] using hd)]

/-- dart 集外 `edgeMap` 恒等。 -/
private theorem p22_edgeMap_fix (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) {d : Dart3} (hd : d ∉ Fan.dart1OfFan V E) :
    (Fan.hypermapOfFan x V E hfan).edgeMap d = d := by
  unfold Fan.hypermapOfFan Fan.extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Fan.res
  rw [if_neg (by simpa [(Fan.finite_dart1_fan hfan).coe_toFinset] using hd)]

/-- `edge_fan` 是换位对合，故 hypermap 是 plain。 -/
private theorem p22_plain_edgeMap (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) :
    (Fan.hypermapOfFan x V E hfan).edgeMap * (Fan.hypermapOfFan x V E hfan).edgeMap = 1 := by
  refine Equiv.Perm.ext fun d => ?_
  by_cases hd : d ∈ Fan.dart1OfFan V E
  · have h1 := p22_edgeMap_eq x V E hfan hd
    have h2 := p22_edgeMap_eq x V E hfan (Fan.eFanPair_mem_dart1 hd)
    simp only [Equiv.Perm.mul_apply, h1, h2, Fan.eFanPair_sq d hd, Equiv.Perm.one_apply]
  · simp only [Equiv.Perm.mul_apply, p22_edgeMap_fix x V E hfan hd, Equiv.Perm.one_apply]

/-- `e_fan` 无不动点（HOL `e_fan_no_fix_point` 的打包形态）。 -/
private theorem p22_edgeMap_ne (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : Fan.FAN x V E) :
    ∀ d ∈ (Fan.hypermapOfFan x V E hfan).darts,
      (Fan.hypermapOfFan x V E hfan).edgeMap d ≠ d := by
  intro d hd
  have hd1 : d ∈ Fan.dart1OfFan V E := by
    rw [← (Fan.finite_dart1_fan hfan).coe_toFinset]
    exact hd
  rw [p22_edgeMap_eq x V E hfan hd1]
  exact Fan.e_fan_no_fix hfan d hd1

/-- HOL `POLYHEDRON_PLAIN` (counting_spheres.hl:4866): the `hypermapOfFan`
edge map is `e_fan (v,w) = (w,v)`, an involution. -/
theorem POLYHEDRON_PLAIN (p : Set V3) (hb : Bornology.IsBounded p) (hp : polyhedron p)
    (hi : (0 : V3) ∈ interior p) :
    (hypermapOfPolyhedronP22 p hb hp hi).Plain :=
  p22_plain_edgeMap 0 (verticesP22 p) (edgesP22 p) (fanOfPolyhedronP22 p hb hp hi)

/-- HOL `POLYHEDRON_NODE_3` (counting_spheres.hl:4905): the node of a dart
has ≥ 3 darts (`SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN` gives sum `2π`, `BSXAQBQ`
bounds every azimuth strictly below `π`). -/
theorem POLYHEDRON_NODE_3 (p : Set V3) (x : Dart3) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p)
    (hx : x ∈ dFanP22 0 (verticesP22 p) (edgesP22 p) (fanOfPolyhedronP22 p hb hp hi)) :
    3 ≤ ((hypermapOfPolyhedronP22 p hb hp hi).node x).ncard := by
  let hfan : Fan.FAN 0 (verticesP22 p) (edgesP22 p) := fanOfPolyhedronP22 p hb hp hi
  let H : Hypermap Dart3 := hypermapOfPolyhedronP22 p hb hp hi
  have hdarts : (↑H.darts : Set Dart3) = Fan.dart1OfFan (verticesP22 p) (edgesP22 p) :=
    dFanP22_eq_dart1 0 (verticesP22 p) (edgesP22 p) hfan
  have hxD : x ∈ H.darts := hx
  have hcard : ∀ v ∈ verticesP22 p,
      1 < (Fan.setOfEdge v (verticesP22 p) (edgesP22 p)).ncard := by
    intro v hv
    have h := CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON hb hp hi v hv
    rwa [← edgesP22_eq_edgesP7 p] at h
  have hnode : H.node x ∈ H.nodeSet := ⟨x, hxD, rfl⟩
  have hsum : (∑ᶠ y ∈ H.node x,
      azimFan 0 (verticesP22 p) (edgesP22 p) y.1 y.2) = 2 * Real.pi :=
    SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN hfan hnode hcard
  have hazim : ∀ y ∈ H.node x,
      azimFan 0 (verticesP22 p) (edgesP22 p) y.1 y.2 < Real.pi := by
    intro y hy
    have hyD : y ∈ (↑H.darts : Set Dart3) := Hypermap.node_subset_darts H hxD hy
    have hy1 : y ∈ Fan.dart1OfFan (verticesP22 p) (edgesP22 p) := by rwa [hdarts] at hyD
    have hy2 : y ∈ Fan.dartOfFan (verticesP22 p) (edgesP22 p) := Set.subset_union_right hy1
    have hy3 : y ∈ Fan.dartOfFan (Set.extremePoints ℝ p) (edges_p7 p) := by
      rw [edgesP22_eq_edgesP7 p] at hy2
      exact hy2
    have hres := BSXAQBQ hb hp hi hy3
    rwa [edgesP22_eq_edgesP7 p]
  have hfin : (H.node x).Finite := Hypermap.node_finite H x
  have hsum_lt : (∑ᶠ y ∈ H.node x,
        azimFan 0 (verticesP22 p) (edgesP22 p) y.1 y.2) <
      (∑ᶠ y ∈ H.node x, Real.pi) := by
    have hle : ∀ y ∈ hfin.toFinset,
        azimFan 0 (verticesP22 p) (edgesP22 p) y.1 y.2 ≤ Real.pi :=
      fun y hy => le_of_lt (hazim y ((Set.Finite.mem_toFinset hfin).mp hy))
    have hlt : ∃ y ∈ hfin.toFinset,
        azimFan 0 (verticesP22 p) (edgesP22 p) y.1 y.2 < Real.pi :=
      ⟨x, (Set.Finite.mem_toFinset hfin).mpr (Hypermap.mem_node_self H x),
        hazim x (Hypermap.mem_node_self H x)⟩
    rw [finsum_mem_eq_finite_toFinset_sum
      (fun y => azimFan 0 (verticesP22 p) (edgesP22 p) y.1 y.2) hfin,
      finsum_mem_eq_finite_toFinset_sum (fun _ => Real.pi) hfin]
    exact Finset.sum_lt_sum hle hlt
  have hconst : (∑ᶠ _ ∈ H.node x, Real.pi) = ((H.node x).ncard : ℝ) * Real.pi := by
    rw [finsum_mem_eq_finite_toFinset_sum (fun _ : Dart3 => Real.pi) hfin,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card (H.node x) hfin]
  have h2 : (2 : ℝ) < ((H.node x).ncard : ℝ) := by
    have h : 2 * Real.pi < ((H.node x).ncard : ℝ) * Real.pi := by
      rw [← hsum, ← hconst]
      exact hsum_lt
    nlinarith [Real.pi_pos]
  have h2' : 2 < (H.node x).ncard := by exact_mod_cast h2
  show 3 ≤ (H.node x).ncard
  omega

/-- HOL `POLYHEDRON_TGJISOK` (counting_spheres.hl:4955): `darts_card_le`
(`lemmaTGJISOK`, Hypermap.lean:1637) fed by `Connected` (`WGVWSKE`), `Plain`
(`POLYHEDRON_PLAIN`), `Planar` (`GGRLKHP`) and node-3/edge-no-fix
nondegeneracy. -/
theorem POLYHEDRON_TGJISOK (p : Set V3) (hb : Bornology.IsBounded p)
    (hp : polyhedron p) (hi : (0 : V3) ∈ interior p) :
    (hypermapOfPolyhedronP22 p hb hp hi).darts.card ≤
      6 * (hypermapOfPolyhedronP22 p hb hp hi).numberOfFaces - 12 := by
  let H : Hypermap Dart3 := hypermapOfPolyhedronP22 p hb hp hi
  have hfan : Fan.FAN 0 (verticesP22 p) (edgesP22 p) := fanOfPolyhedronP22 p hb hp hi
  have hconf : conformingFan 0 (verticesP22 p) (edgesP22 p) hfan :=
    conformingFanOfPolyhedronP22 p hb hp hi
  have hconn : H.Connected := WGVWSKE 0 (verticesP22 p) (edgesP22 p) hfan hconf
  have hplain : H.Plain := POLYHEDRON_PLAIN p hb hp hi
  have hplanar : H.Planar := GGRLKHP 0 (verticesP22 p) (edgesP22 p) hfan hconf
  have hnondeg : ∀ x ∈ H.darts, H.edgeMap x ≠ x ∧ 3 ≤ (H.node x).ncard := by
    intro x hx
    have hx' : x ∈ dFanP22 0 (verticesP22 p) (edgesP22 p) hfan := hx
    exact ⟨p22_edgeMap_ne 0 (verticesP22 p) (edgesP22 p) hfan x hx,
      POLYHEDRON_NODE_3 p x hb hp hi hx'⟩
  exact Hypermap.darts_card_le H hconn hplain hplanar hnondeg

/-- HOL `EDGE_PAIR_pr23` (counting_spheres.hl:5003): `e_fan (v,w) = (w,v)`
immediately gives the crossed projections. -/
theorem EDGE_PAIR_pr23 (x : V3) (V : Set V3) (E : Set (Set V3)) (d d' : Dart3)
    (h : eFanP22 x V E d = d') : pr2 d = pr3 d' ∧ pr3 d = pr2 d' := by
  have h' : d' = (d.2, d.1) := by simpa [eFanP22, Fan.eFanPair] using h.symm
  subst h'
  simp [pr2, pr3]

/-- HOL `EDGE_pr23` (counting_spheres.hl:5020): two distinct darts on the
same underlying edge are the two orientations of it. -/
theorem EDGE_pr23 (x : V3) (V : Set V3) (E : Set (Set V3)) (y y1 : Dart3)
    (hfan : Fan.FAN x V E)
    (hcard : ∀ v ∈ V, (setOfEdgeP22 v V E).ncard > 1)
    (hy : y ∈ d1FanP22 x V E) (hy1 : y1 ∈ d1FanP22 x V E)
    (hpr : ({pr2 y, pr3 y} : Set V3) = {pr2 y1, pr3 y1}) (hne : y ≠ y1) :
    (hypermap1OfFanxP22 x V E hfan).edgeMap y1 = y := by
  have hy1' : y1 ∈ Fan.dart1OfFan V E := hy1
  have hedge : (hypermap1OfFanxP22 x V E hfan).edgeMap y1 = Fan.eFanPair V E y1 :=
    p22_edgeMap_eq x V E hfan hy1'
  rw [hedge]
  have hy1ne : y1.1 ≠ y1.2 :=
    p22_pair_ne hfan hy1'
  have hpr' : ({y.1, y.2} : Set V3) = {y1.1, y1.2} := hpr
  have h1 : y.1 ∈ ({y1.1, y1.2} : Set V3) := by
    rw [← hpr']; exact Set.mem_insert _ _
  have h2 : y.2 ∈ ({y1.1, y1.2} : Set V3) := by
    rw [← hpr']; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with h1 | h1
  all_goals rcases h2 with h2 | h2
  · exfalso
    have hpair : ({y.1, y.2} : Set V3) = {y1.1} := by ext z; simp [h1, h2]
    have hy12mem : y1.2 ∈ ({y.1, y.2} : Set V3) := by
      rw [hpr']; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rw [hpair, Set.mem_singleton_iff] at hy12mem
    exact hy1ne hy12mem.symm
  · exfalso; exact hne (Prod.ext h1 h2)
  · have hy : y = (y1.2, y1.1) := Prod.ext h1 h2
    rw [hy]
    simp [Fan.eFanPair]
  · exfalso
    have hpair : ({y.1, y.2} : Set V3) = {y1.2} := by ext z; simp [h1, h2]
    have hy11mem : y1.1 ∈ ({y.1, y.2} : Set V3) := by
      rw [hpr']; exact Set.mem_insert _ _
    rw [hpair, Set.mem_singleton_iff] at hy11mem
    exact hy1ne hy11mem

/-- HOL `SIMPLE_FACE_EDGE_INJ` (counting_spheres.hl:5066). GIANT. -/
theorem SIMPLE_FACE_EDGE_INJ {α : Type*} [DecidableEq α] (H : Hypermap α) (y y1 : α)
    (hs : H.Simple) (hnode : 1 < (H.node (H.faceMap y)).ncard)
    (hy : y ∈ H.darts) (hfy : y ∈ H.face y1) : y ≠ H.edgeMap y1 := by
  intro h
  have hNF : H.nodeMap (H.faceMap y) = y1 := by
    rw [h]
    have h1 := H.nodeMap_mul_faceMap
    have key := congrArg (fun p : Equiv.Perm α => p (H.edgeMap y1)) h1
    rw [Equiv.Perm.mul_apply] at key
    simp at key
    exact key
  have hface1 : H.face (H.faceMap y) = H.face y :=
    orbitMap_eq_of_mem H.faceMap_permutes
      (pow_apply_mem_orbitMap H.faceMap 1 y)
  have hface2 : H.face y = H.face y1 :=
    orbitMap_eq_of_mem H.faceMap_permutes hfy
  have h2 : y1 ∈ H.node (H.faceMap y) ∩ H.face (H.faceMap y) := by
    refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [pow_one]; exact hNF
    · rw [hface1, hface2]; exact H.mem_face_self y1
  rw [Hypermap.Simple.apply H hs (H.faceMap y)] at h2
  have hy1F : y1 = H.faceMap y := Set.mem_singleton_iff.mp h2
  have hfix : H.nodeMap (H.faceMap y) = H.faceMap y := by rw [hNF, hy1F]
  have hsingle : H.node (H.faceMap y) = {H.faceMap y} :=
    orbitMap_eq_singleton hfix
  rw [hsingle, Set.ncard_singleton] at hnode
  norm_num at hnode

/-- HOL `INJ_EDGES_FACE_pr23` (counting_spheres.hl:5119): inside one face of
the fan the underlying edge determines the dart.  HOL proof: `SIMPLE_FACE_EDGE_INJ`
(with `SRPRNPL`/`POLYHEDRON_NODE_3`) rules out the opposite orientation, and
`EDGE_pr23` identifies the only remaining dart. -/
theorem INJ_EDGES_FACE_pr23 (p : Set V3) (f : Set Dart3) (y1 y : Dart3)
    (hb : Bornology.IsBounded p) (hp : polyhedron p) (hi : (0 : V3) ∈ interior p)
    (hf : f ∈ (hypermapOfPolyhedronP22 p hb hp hi).faceSet)
    (hy : y ∈ f) (hy1 : y1 ∈ f)
    (hpr : ({pr2 y, pr3 y} : Set V3) = {pr2 y1, pr3 y1}) : y = y1 := by
  let hfan : Fan.FAN 0 (verticesP22 p) (edgesP22 p) := fanOfPolyhedronP22 p hb hp hi
  let H : Hypermap Dart3 := hypermapOfPolyhedronP22 p hb hp hi
  have hconf : conformingFan 0 (verticesP22 p) (edgesP22 p) hfan :=
    conformingFanOfPolyhedronP22 p hb hp hi
  have hdarts : (↑H.darts : Set Dart3) = Fan.dart1OfFan (verticesP22 p) (edgesP22 p) :=
    dFanP22_eq_dart1 0 (verticesP22 p) (edgesP22 p) hfan
  obtain ⟨z, hz, hzf⟩ := hf
  have hzf' : H.face z = f := hzf
  have hyz : y ∈ H.face z := hzf' ▸ hy
  have hy1z : y1 ∈ H.face z := hzf' ▸ hy1
  have hfy : y ∈ H.face y1 := by
    rw [← Hypermap.face_eq_of_mem H hy1z]
    exact hyz
  have hyD : y ∈ H.darts := Hypermap.face_subset_darts H hz hyz
  by_contra hne
  have hnode : 1 < (H.node (H.faceMap y)).ncard := by
    have hfaceD : H.faceMap y ∈ H.darts := H.faceMap_permutes.apply_mem hyD
    have h3 : 3 ≤ (H.node (H.faceMap y)).ncard :=
      POLYHEDRON_NODE_3 p (H.faceMap y) hb hp hi hfaceD
    omega
  have hnot : y ≠ H.edgeMap y1 :=
    SIMPLE_FACE_EDGE_INJ H y y1 (SRPRNPL hfan hconf) hnode hyD hfy
  have hy1D : y1 ∈ Fan.dart1OfFan (verticesP22 p) (edgesP22 p) := by
    have h := Hypermap.face_subset_darts H hz hy1z
    rwa [hdarts] at h
  have hyD1 : y ∈ Fan.dart1OfFan (verticesP22 p) (edgesP22 p) := by
    have hyD' : y ∈ (↑H.darts : Set Dart3) := hyD
    rwa [hdarts] at hyD'
  have hcard : ∀ v ∈ verticesP22 p, (setOfEdgeP22 v (verticesP22 p) (edgesP22 p)).ncard > 1 := by
    intro v hv
    rw [setOfEdgeP22_eq_fan hfan v]
    have h := CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON hb hp hi v hv
    rwa [← edgesP22_eq_edgesP7 p] at h
  exact hnot (EDGE_pr23 0 (verticesP22 p) (edgesP22 p) y y1 hfan hcard hyD1 hy1D hpr hne).symm

/-! ## W3 partial: `CFYXFTY1` forward half (dart edges are facet edges)

The HOL `Cfyxfty.CFYXFTY0/1` chain is not ported.  The lemmas below prove the
`SUBSET_EDGES0_FAN` inclusion `{{pr2 e, pr3 e} | e ∈ f} ⊆ edges f1` directly
(from the spherical-coordinate chart of `rwDartFan` plus the face property;
no `CONVEX_OPEN_AFF_GT_FACE` chain needed).  The converse inclusion
(`edges f1 ⊆ {{pr2 e, pr3 e} | e ∈ f}`) is still missing, so
`BIJ_EDGES_DART_FACE` remains unproved. -/

section P22W3
open Filter
open scoped Topology

/-- Scaling a point of a convex set by `c ∈ (0,1)` lands in the interior when
the origin is an interior point. -/
private theorem p22_scale_mem_interior {p : Set V3} (hp : Convex ℝ p)
    (h0 : (0 : V3) ∈ interior p) {y : V3} (hy : y ∈ p) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) : c • y ∈ interior p := by
  have ht : (1 - c) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := hp.add_smul_sub_mem_interior (x := y) (y := (0 : V3)) hy h0 ht
  have heq : y + (1 - c) • ((0 : V3) - y) = c • y := by module
  rwa [heq] at h

/-- An interior point is not an extreme point. -/
private theorem p22_extreme_not_interior {p : Set V3} {v : V3}
    (hv : v ∈ Set.extremePoints ℝ p) (hint : v ∈ interior p) : False := by
  obtain ⟨r, hr0, hrball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨u0, hu0⟩ : ∃ u0 : V3, u0 ≠ 0 := exists_ne 0
  have hu0n : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  set u : V3 := (r / (2 * ‖u0‖)) • u0 with hu
  have hunorm : ‖u‖ = r / 2 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hune : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunorm
    linarith
  have hx1 : v + u ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hunorm]
    linarith
  have hx2 : v - u ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show v - u - v = -u by abel, norm_neg, hunorm]
    linarith
  have h1p : v + u ∈ p := hrball hx1
  have h2p : v - u ∈ p := hrball hx2
  have hmem : v ∈ openSegment ℝ (v + u) (v - u) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have hEq := ((mem_extremePoints.mp hv).2 (v + u) h1p (v - u) h2p hmem).1
  have hzero : u = 0 := by
    have h' : v + u = v + 0 := by simpa using hEq
    exact add_left_cancel h'
  exact hune hzero

/-- A facet of a bounded polyhedron with `0` in the interior does not contain `0`. -/
private theorem p22_facet_zero_not_mem (p f1 : Set V3) (hp : polyhedron p)
    (hi : (0 : V3) ∈ interior p) (hf1 : FacetOf f1 p) : (0 : V3) ∉ f1 := by
  have hne : f1 ≠ p := by
    intro h
    rw [h] at hf1
    have h2 := hf1.2.2
    linarith
  exact fun h0 => (Set.disjoint_left.1 (faceOf_disjoint_interior hf1.1 hne) h0) hi

/-- **Forward half of `CFYXFTY1`**: if `d` is a dart of a face `f` whose chamber
is `fchanged f1`, then the first endpoint of `d` lies in the facet `f1`.

The proof uses the explicit spherical-coordinate chart of `rwDartFan`
(`rw_dart_is_image_set_spherical_coordinate`): points of the chamber with fixed
radius `‖d.1‖` and shrinking polar angle `ψ` converge to `d.1`, so `d.1` lies in
the closed cone over `f1`.  Comparing the cone parameter of `d.1 = t • y`
(`y ∈ f1`) against `1` either puts `0` in `f1` (using the face property) or puts
`d.1` in the interior of `p` (contradicting extremality). -/
theorem p22_dart_fst_mem_facet (p : Set V3) (f : Set Dart3) (f1 : Set V3)
    (hb : Bornology.IsBounded p) (hp : polyhedron p) (hi : (0 : V3) ∈ interior p)
    (hf : f ∈ (hypermapOfPolyhedronP22 p hb hp hi).faceSet)
    (hf1 : FacetOf f1 p)
    (hlead : fchanged f1 = dartsetLeadsIntoFanP22 0 (verticesP22 p) (edgesP22 p) f)
    {d : Dart3} (hd : d ∈ f) : d.1 ∈ f1 := by
  classical
  let V : Set V3 := verticesP22 p
  let E : Set (Set V3) := edgesP22 p
  let hfan : Fan.FAN 0 V E := fanOfPolyhedronP22 p hb hp hi
  have hcard : ∀ v ∈ V, 1 < (Fan.setOfEdge v V E).ncard := by
    intro v hv
    have h := CARD_SET_OF_EDGE_INEQ_1_POLYHEDRON hb hp hi v hv
    rwa [← edgesP22_eq_edgesP7 p] at h
  have h80 : Kepler.Text.Fan.fan80 0 V E := by
    have h := POLYTOPE_FAN80 hb hp hi
    rwa [← edgesP22_eq_edgesP7 p] at h
  -- `d` is a dart of the fan
  have hfkeep := hf
  obtain ⟨x, hx, hfx⟩ := hf
  have hdD : d ∈ ((hypermapOfPolyhedronP22 p hb hp hi).darts : Set Dart3) := by
    refine Hypermap.face_subset_darts (hypermapOfPolyhedronP22 p hb hp hi) hx ?_
    show d ∈ orbitMap (hypermapOfPolyhedronP22 p hb hp hi).faceMap x
    rwa [hfx]
  have hd1 : d ∈ Fan.dart1OfFan V E := by
    rw [← dFanP22_eq_dart1 0 V E hfan]
    exact hdD
  have hEW : ({d.1, d.2} : Set V3) ∈ E := by
    simpa only [Fan.dart1OfFan, Set.mem_setOf_eq] using hd1
  obtain ⟨hd1V, _⟩ := Fan.fan_mem_of_edge hfan hEW
  have hv0 : d.1 ≠ 0 := by
    intro h
    exact hfan.2.2.2.1 (h ▸ hd1V)
  -- the chamber of `d` is `fchanged f1`
  have hleads : dartsetLeadsIntoFanP22 0 V E f = dartLeadsInto 0 V E d.1 d.2 :=
    DARTSET_LEADS_INTO_FAN hfan hcard h80 hfkeep d hd
  have hU : fchanged f1 = dartLeadsInto 0 V E d.1 d.2 := hlead.trans hleads
  obtain ⟨h0, h0pos, hspec⟩ :=
    dartLeadsInto_spec (x := (0 : V3)) (v := d.1) (u := d.2) hfan hEW
  -- thresholds
  set s : ℝ := min (h0 / 2) (Real.pi / 4) with hsdef
  have hs0 : 0 < s := lt_min (by linarith) (by positivity)
  have hsh : s < h0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hspi : s < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  -- azimuth aperture is positive
  have hazf : 0 < azimFan 0 V E d.1 d.2 := by
    have h1 : 1 < (Fan.setOfEdge d.1 V E).ncard := hcard d.1 hd1V
    have h2 := h80 d.1 d.2 hEW
    rw [azimFan, if_pos (show (Fan.setOfEdge d.1 V E).ncard > 1 from h1)]
    exact h2.1
  set θ0 : ℝ := azimFan 0 V E d.1 d.2 / 2 with hθ0def
  -- explicit spherical-coordinate points
  set tvec : ℝ → V3 := fun ψ => (WithLp.toLp 2 ![‖d.1‖, θ0, ψ] : V3) with htvecdef
  have ht0 : ∀ ψ : ℝ, (tvec ψ) 0 = ‖d.1‖ := by intro ψ; simp [tvec]
  have ht1 : ∀ ψ : ℝ, (tvec ψ) 1 = θ0 := by intro ψ; simp [tvec]
  have ht2 : ∀ ψ : ℝ, (tvec ψ) 2 = ψ := by intro ψ; simp [tvec]
  have hmem_rfan : ∀ ψ : ℝ, 0 < ψ → ψ < s →
      tvec ψ ∈ rFan (azim 0 d.1 d.2 d.2) (azimFan 0 V E d.1 d.2) s := by
    intro ψ hψ0 hψs
    simp only [rFan, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ht0]
      exact norm_pos_iff.mpr hv0
    · rw [ht1, azim_self, hθ0def]
      linarith
    · rw [ht1, hθ0def]
      linarith
    · rw [ht2]
      exact hψ0
    · rw [ht2]
      exact hψs
  have hmem_rw : ∀ ψ : ℝ, 0 < ψ → ψ < s →
      changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) ∈
        rwDartFan 0 V E (0, d.1, d.2, Fan.sigmaFan 0 V E d.1 d.2) (Real.cos s) := by
    intro ψ hψ0 hψs
    rw [← rw_dart_is_image_set_spherical_coordinate (x := (0 : V3)) (v := d.1) (u := d.2)
      (h := s) hfan hEW hs0 hspi]
    exact ⟨tvec ψ, hmem_rfan ψ hψ0 hψs, rfl⟩
  have hmemU : ∀ ψ : ℝ, 0 < ψ → ψ < s →
      changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) ∈ fchanged f1 := by
    intro ψ hψ0 hψs
    rw [hU]
    exact (hspec s (changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)) hs0 hsh
      (hmem_rw ψ hψ0 hψs)).1 (hmem_rw ψ hψ0 hψs)
  -- closed form of the curve
  let qfun : ℝ → V3 :=
    (fun ψ => (‖d.1‖ * Real.cos θ0 * Real.sin ψ) • e1Fan 0 d.1 d.2) +
    (fun ψ => (‖d.1‖ * Real.sin θ0 * Real.sin ψ) • e2Fan 0 d.1 d.2) +
    (fun ψ => (‖d.1‖ * Real.cos ψ) • e3Fan 0 d.1 d.2)
  have hq_form : ∀ ψ : ℝ, changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) = qfun ψ := by
    intro ψ
    simp only [changeSphericalCoordinateFan, qfun, Pi.add_apply, zero_add]
    rw [ht0 ψ, ht1 ψ, ht2 ψ]
  have hq0 : qfun 0 = d.1 := by
    simp only [qfun, Pi.add_apply, Real.sin_zero, Real.cos_zero, mul_zero, zero_mul,
      zero_smul, add_zero, one_mul, mul_one, zero_add]
    rw [e3Fan, sub_zero, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
  have hq_cont : Continuous qfun := by
    have h1 : Continuous fun ψ : ℝ =>
        (‖d.1‖ * Real.cos θ0 * Real.sin ψ) • e1Fan 0 d.1 d.2 :=
      (continuous_const.mul Real.continuous_sin).smul continuous_const
    have h2 : Continuous fun ψ : ℝ =>
        (‖d.1‖ * Real.sin θ0 * Real.sin ψ) • e2Fan 0 d.1 d.2 :=
      (continuous_const.mul Real.continuous_sin).smul continuous_const
    have h3 : Continuous fun ψ : ℝ =>
        (‖d.1‖ * Real.cos ψ) • e3Fan 0 d.1 d.2 :=
      (continuous_const.mul Real.continuous_cos).smul continuous_const
    exact (h1.add h2).add h3
  have hq_tend : Tendsto (fun ψ : ℝ => changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ))
      (𝓝[>] (0 : ℝ)) (𝓝 d.1) := by
    have hcont' : Continuous fun ψ : ℝ => changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) := by
      rw [show (fun ψ : ℝ => changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)) = qfun
        from funext hq_form]
      exact hq_cont
    have h2 : Tendsto (fun ψ : ℝ => changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ))
        (𝓝 (0 : ℝ)) (𝓝 d.1) := by
      have h4 : (fun ψ : ℝ => changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)) 0 = d.1 := by
        simpa only [hq_form 0] using hq0
      simpa only [h4] using hcont'.tendsto 0
    exact h2.mono_left nhdsWithin_le_nhds
  -- `f1` is compact and avoids the origin
  have hf1ne : f1.Nonempty := Set.nonempty_iff_ne_empty.mpr hf1.2.1
  have hf1closed : IsClosed f1 := POLYHEDRON_IMP_CLOSED (FACE_OF_POLYHEDRON_POLYHEDRON hp hf1.1)
  have hf1bdd : Bornology.IsBounded f1 := hb.subset hf1.1.1
  have hf1compact : IsCompact f1 := Metric.isCompact_of_isClosed_isBounded hf1closed hf1bdd
  have h0f1 : (0 : V3) ∉ f1 := p22_facet_zero_not_mem p f1 hp hi hf1
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ f1, δ ≤ ‖y‖ := by
    obtain ⟨x0, hx0, hmin⟩ := hf1compact.exists_isMinOn hf1ne (f := fun y => ‖y‖)
      continuous_norm.continuousOn
    exact ⟨‖x0‖, norm_pos_iff.mpr (fun h => h0f1 (h ▸ hx0)), fun y hy => hmin hy⟩
  -- the truncation cone `K = [0,T] • f1`
  set T : ℝ := (‖d.1‖ + 1) / δ with hTdef
  set K : Set V3 := {x : V3 | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ y ∈ f1, x = t • y} with hKdef
  have hKcompact : IsCompact K := by
    have hcont : Continuous fun q : ℝ × V3 => q.1 • q.2 := continuous_fst.smul continuous_snd
    have h : IsCompact ((fun q : ℝ × V3 => q.1 • q.2) '' (Set.Icc (0 : ℝ) T ×ˢ f1)) :=
      (isCompact_Icc.prod hf1compact).image hcont
    convert h using 2
    ext z
    constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact ⟨t, ht, y, hy, rfl⟩
  -- eventually `q ψ ∈ K`
  have hq_mem_K : ∀ᶠ ψ in 𝓝[>] (0 : ℝ),
      changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) ∈ K := by
    have hlt_s : ∀ᶠ ψ in 𝓝[>] (0 : ℝ), ψ < s :=
      (eventually_lt_nhds hs0).filter_mono nhdsWithin_le_nhds
    have hnorm : ∀ᶠ ψ in 𝓝[>] (0 : ℝ),
        ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)‖ < ‖d.1‖ + 1 := by
      have hdist : ∀ᶠ ψ in 𝓝[>] (0 : ℝ),
          dist (changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)) d.1 < 1 :=
        hq_tend.eventually (Metric.ball_mem_nhds d.1 one_pos)
      filter_upwards [hdist] with ψ hψ
      have h1 : ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) - d.1‖ < 1 := by
        rwa [dist_eq_norm] at hψ
      have h2 : ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)‖
          ≤ ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ) - d.1‖ + ‖d.1‖ := by
        conv_lhs => rw [← sub_add_cancel
          (changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)) d.1]
        exact norm_add_le _ _
      linarith
    filter_upwards [self_mem_nhdsWithin, hlt_s, hnorm] with ψ hψpos hψs hψnorm
    obtain ⟨y, t, hxy, hy, ht⟩ := hmemU ψ hψpos hψs
    refine ⟨t, ⟨le_of_lt ht, ?_⟩, y, intrinsicInterior_subset hy, hxy⟩
    have htnorm : t * ‖y‖ = ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)‖ := by
      rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hyδ : δ ≤ ‖y‖ := hδle y (intrinsicInterior_subset hy)
    have hyn : (0 : ℝ) < ‖y‖ := lt_of_lt_of_le hδpos hyδ
    calc t = t * ‖y‖ / ‖y‖ := by field_simp
      _ = ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)‖ / ‖y‖ := by rw [htnorm]
      _ ≤ (‖d.1‖ + 1) / δ := by
          rw [div_le_div_iff₀ (by positivity) hδpos]
          calc ‖changeSphericalCoordinateFan 0 d.1 d.2 (tvec ψ)‖ * δ
              ≤ (‖d.1‖ + 1) * δ :=
                mul_le_mul_of_nonneg_right hψnorm.le hδpos.le
            _ ≤ (‖d.1‖ + 1) * ‖y‖ :=
                mul_le_mul_of_nonneg_left hyδ (by positivity)
      _ = T := rfl
  have hd1K : d.1 ∈ K :=
    hKcompact.isClosed.mem_of_tendsto hq_tend hq_mem_K
  obtain ⟨t, htIcc, y, hyf1, hxy⟩ := hd1K
  obtain ⟨ht0, _⟩ := htIcc
  -- three-way case analysis on the cone parameter
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · exfalso
      apply hv0
      rw [hxy, ← h, zero_smul]
  rcases lt_trichotomy t 1 with ht1 | ht1 | ht1
  · -- `t < 1`: `d.1 = t • y` lies in `interior p`, contradicting extremality
    have hyint : d.1 ∈ interior p := by
      rw [hxy]
      exact p22_scale_mem_interior (POLYHEDRON_IMP_CONVEX hp) hi (hf1.1.1 hyf1) htpos ht1
    exact (p22_extreme_not_interior
      (show d.1 ∈ Set.extremePoints ℝ p from hd1V) hyint).elim
  · -- `t = 1`: done
    rw [hxy, ht1, one_smul]
    exact hyf1
  · -- `t > 1`: `y = t⁻¹ • d.1` is in the open segment `(0, d.1)`, forcing `0 ∈ f1`
    have hyseg : y ∈ openSegment ℝ (0 : V3) d.1 := by
      have ht1' : 0 < 1 / t := one_div_pos.mpr htpos
      refine ⟨1 - 1 / t, 1 / t, ?_, ht1', ?_, ?_⟩
      · have hlt : 1 / t < 1 := by
          rw [div_lt_one htpos]
          exact ht1
        linarith
      · ring
      · rw [smul_zero, zero_add, hxy, smul_smul]
        have h1 : (1 / t) * t = 1 := by
          rw [one_div, inv_mul_cancel₀ (ne_of_gt htpos)]
        rw [h1, one_smul]
    have h0p : (0 : V3) ∈ p := interior_subset hi
    have hdp : d.1 ∈ p := extremePoints_subset hd1V
    exact (h0f1 (hf1.1.2.2 (0 : V3) d.1 y h0p hdp hyf1 hyseg).1).elim


/-- The underlying edge of a dart of `f` is an edge of the facet `f1`
(the `SUBSET_EDGES0_FAN` inclusion `{{pr2 e, pr3 e} | e ∈ f} ⊆ edges f1`). -/
theorem p22_dart_edge_mem_edges (p : Set V3) (f : Set Dart3) (f1 : Set V3)
    (hb : Bornology.IsBounded p) (hp : polyhedron p) (hi : (0 : V3) ∈ interior p)
    (hf : f ∈ (hypermapOfPolyhedronP22 p hb hp hi).faceSet)
    (hf1 : FacetOf f1 p)
    (hlead : fchanged f1 = dartsetLeadsIntoFanP22 0 (verticesP22 p) (edgesP22 p) f)
    {d : Dart3} (hd : d ∈ f) : ({d.1, d.2} : Set V3) ∈ edges f1 := by
  classical
  let V : Set V3 := verticesP22 p
  let E : Set (Set V3) := edgesP22 p
  let hfan : Fan.FAN 0 V E := fanOfPolyhedronP22 p hb hp hi
  have hfkeep := hf
  -- `d ∈ dart1OfFan`
  obtain ⟨x, hx, hfx⟩ := hf
  have hdD : d ∈ ((hypermapOfPolyhedronP22 p hb hp hi).darts : Set Dart3) := by
    refine Hypermap.face_subset_darts (hypermapOfPolyhedronP22 p hb hp hi) hx ?_
    show d ∈ orbitMap (hypermapOfPolyhedronP22 p hb hp hi).faceMap x
    rwa [hfx]
  have hd1 : d ∈ Fan.dart1OfFan V E := by
    rw [← dFanP22_eq_dart1 0 V E hfan]
    exact hdD
  have hEW : ({d.1, d.2} : Set V3) ∈ E := by
    simpa only [Fan.dart1OfFan, Set.mem_setOf_eq] using hd1
  -- the next dart of the face is the swapped-pair face map
  have hdface : (Fan.hypermapOfFan 0 V E hfan).faceMap d ∈ f := by
    have hd' : d ∈ orbitMap (hypermapOfPolyhedronP22 p hb hp hi).faceMap x := by
      rwa [← hfx] at hd
    have hmem : (Fan.hypermapOfFan 0 V E hfan).faceMap d
        ∈ orbitMap (Fan.hypermapOfFan 0 V E hfan).faceMap d := by
      simpa using pow_apply_mem_orbitMap (Fan.hypermapOfFan 0 V E hfan).faceMap 1 d
    have heq : orbitMap (Fan.hypermapOfFan 0 V E hfan).faceMap d
        = orbitMap (hypermapOfPolyhedronP22 p hb hp hi).faceMap x :=
      orbitMap_eq_of_mem (Fan.hypermapOfFan 0 V E hfan).faceMap_permutes hd'
    rw [heq] at hmem
    rwa [hfx] at hmem
  have hfaceMap : (Fan.hypermapOfFan 0 V E hfan).faceMap d = Fan.fFanPair 0 V E d := by
    unfold Fan.hypermapOfFan Fan.extendPerm
    simp only [Equiv.ofBijective_apply]
    unfold Fan.res
    rw [if_pos (by simpa [(Fan.finite_dart1_fan hfan).coe_toFinset] using hd1)]
  -- both endpoints lie in the facet
  have hv1 : d.1 ∈ f1 :=
    p22_dart_fst_mem_facet p f f1 hb hp hi hfkeep hf1 hlead hd
  have hv2 : d.2 ∈ f1 := by
    have h := p22_dart_fst_mem_facet p f f1 hb hp hi hfkeep hf1 hlead hdface
    rwa [hfaceMap] at h
    -- `(fFanPair d).1 = d.2 = d.2` definitionally
  -- `{d.1, d.2}` is an edge of `p`
  have hedgep : edgeOf (segment ℝ d.1 d.2) p := by
    have hEdges : ({d.1, d.2} : Set V3) ∈ edges p := by
      simpa only [V, E, verticesP22, edgesP22] using hEW
    rw [edges, Set.mem_setOf_eq] at hEdges
    obtain ⟨v, w, hvw, hedge⟩ := hEdges
    have hseg : segment ℝ d.1 d.2 = segment ℝ v w := by
      rcases Set.pair_eq_pair_iff.mp hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact segment_symm ℝ _ _
    rwa [hseg]
  -- hence it is an edge of the facet
  have hface1 : FaceOf (segment ℝ d.1 d.2) f1 := by
    rw [faceOf_face hf1.1]
    exact ⟨hedgep.1, hf1.1.2.1.segment_subset hv1 hv2⟩
  rw [edges, Set.mem_setOf_eq]
  exact ⟨d.1, d.2, rfl, hface1, hedgep.2⟩

end P22W3

/-- HOL `BIJ_EDGES_DART_FACE` (counting_spheres.hl:5178): `edges f1` is in
bijection with the face orbit `f`.  HOL's proof rewrites
`edges f1 = {{pr2 e, pr3 e} | e ∈ f}` via `Cfyxfty.CFYXFTY0/1` (NOT ported in
this tree) and then uses `BIJ_SYM` + `INJ_EDGES_FACE_pr23`; the missing
`CFYXFTY` half is the remaining gap — kept `sorry` (real statement after the
DEF-FIX wiring, no statement change). -/
theorem BIJ_EDGES_DART_FACE (p : Set V3) (f : Set Dart3) (f1 : Set V3)
    (hb : Bornology.IsBounded p) (hp : polyhedron p) (hi : (0 : V3) ∈ interior p)
    (hf : f ∈ (hypermapOfPolyhedronP22 p hb hp hi).faceSet)
    (hf1 : FacetOf f1 p)
    (hlead : fchanged f1 =
      dartsetLeadsIntoFanP22 0 (verticesP22 p) (edgesP22 p) f) :
    ∃ b, Set.BijOn b (edges f1) f := by
  sorry

/-- HOL `SEGMENT_EDGE_ONTO` (counting_spheres.hl:5206). GIANT. -/
theorem SEGMENT_EDGE_ONTO (p : Set V3) (e : Set V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (he : edgeOf e p) :
    ∃ v w : V3, e = segment ℝ v w := by
  have hdim1 : affDim e = 1 := he.2
  have hene : e.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, affDim_empty] at hdim1
    norm_num at hdim1
  have hb_e : Bornology.IsBounded e := hb.subset he.1.1
  have hcl_e : IsClosed e :=
    POLYHEDRON_IMP_CLOSED (FACE_OF_POLYHEDRON_POLYHEDRON hp he.1)
  -- two distinct points of e
  obtain ⟨v, w, hvw, hv, hw⟩ : ∃ v w : V3, v ≠ w ∧ v ∈ e ∧ w ∈ e := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨v0, hv0⟩ := hene
    have hsingle : e = {v0} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hv0, fun y hy => by
        by_contra hne
        exact hcon v0 y (fun h => hne h.symm) hv0 hy⟩
    rw [hsingle, affDim_singleton] at hdim1
    norm_num at hdim1
  -- e lies on the line through v, w
  have hmem : ∀ z ∈ ({v, w} : Set V3), z ∈ e := by
    intro z hz
    rcases Set.mem_insert_iff.1 hz with rfl | hz
    · exact hv
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hw
  have hvspan : vectorSpan ℝ {v, w} = vectorSpan ℝ e := by
    refine Submodule.eq_of_le_of_finrank_le (vectorSpan_mono ℝ hmem) ?_
    have h1 : vectorSpan ℝ {v, w} = ℝ ∙ (w - v) := by
      rw [vectorSpan_pair_rev, vsub_eq_sub]
    have h2 : Module.finrank ℝ (ℝ ∙ (w - v)) = 1 :=
      finrank_span_singleton (sub_ne_zero.2 (Ne.symm hvw))
    have h3 : (Module.finrank ℝ (vectorSpan ℝ e) : ℤ) = 1 := by
      have h3' : affDim e = (Module.finrank ℝ (vectorSpan ℝ e) : ℤ) := by
        simp only [affDim, if_neg (Set.nonempty_iff_ne_empty.1 hene)]
      rw [h3'] at hdim1
      exact hdim1
    rw [h1, h2]
    exact_mod_cast h3.le
  have hspane : (affineSpan ℝ {v, w} : Set V3) = (affineSpan ℝ e : Set V3) := by
    have hsp' : affineSpan ℝ {v, w} = affineSpan ℝ e :=
      AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
        (by rw [direction_affineSpan, direction_affineSpan, hvspan])
        ⟨v, subset_affineSpan ℝ {v, w} (Set.mem_insert v {w})⟩ (affineSpan_mono ℝ hmem)
    rw [hsp']
  have hes : e ⊆ (affineSpan ℝ {v, w} : Set V3) := by
    rw [hspane]
    exact subset_affineSpan ℝ e
  -- compactness of e
  have hcont : ∀ a : V3, Continuous fun y : V3 => a ⬝ᵥ y := fun a =>
    continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)
  have hecpt : IsCompact e := Metric.isCompact_of_isClosed_isBounded hcl_e hb_e
  -- coordinate on the line, endpoints of e as min/max of the coordinate
  set d : V3 := w - v with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  have hdd : d ⬝ᵥ d ≠ 0 := fun h => hd0 (by simpa using dotProduct_self_eq_zero.1 h)
  have hddpos : 0 < d ⬝ᵥ d := by
    have hnn : 0 ≤ d.ofLp ⬝ᵥ d.ofLp := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hnn (Ne.symm hdd)
  have hcoord : ∀ y ∈ e, ∃ μ : ℝ, y - v = μ • d ∧ (y - v) ⬝ᵥ d = μ * (d ⬝ᵥ d) := by
    intro y hy
    have hy' : y ∈ (affineSpan ℝ {v, w} : Set V3) := hes hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hy'
    have hyr : y = (1 - r) • v + r • w := by
      rw [← hr, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      module
    refine ⟨r, ?_, ?_⟩
    · rw [hyr]
      module
    · rw [show y - v = r • d from by rw [hyr]; module]
      rw [dotV_smul_left]
  have hcc : Continuous fun y : V3 => (y - v) ⬝ᵥ d / (d ⬝ᵥ d) := by
    refine Continuous.div ?_ continuous_const fun _ => hdd
    have hA : Continuous fun y : V3 => y ⬝ᵥ d :=
      Continuous.dotProduct (PiLp.continuous_ofLp 2 _) continuous_const
    have hB : Continuous fun y : V3 => v ⬝ᵥ d := continuous_const
    refine Continuous.congr (hA.sub hB) fun y => (dotV_sub_left y v d).symm
  obtain ⟨ymin, hymin, hmin⟩ := hecpt.exists_isMinOn hene hcc.continuousOn
  obtain ⟨ymax, hymax, hmax⟩ := hecpt.exists_isMaxOn hene hcc.continuousOn
  obtain ⟨α, hα, hcα⟩ := hcoord ymin hymin
  obtain ⟨β, hβ, hcβ⟩ := hcoord ymax hymax
  have hmin' : ∀ y ∈ e, α * (d ⬝ᵥ d) ≤ (y - v) ⬝ᵥ d := fun y hy => by
    have h0 : ((ymin - v) ⬝ᵥ d) / (d ⬝ᵥ d) ≤ ((y - v) ⬝ᵥ d) / (d ⬝ᵥ d) := hmin hy
    rw [hcα] at h0
    rw [le_div_iff₀ hddpos, div_mul_cancel₀ _ (ne_of_gt hddpos)] at h0
    exact h0
  have hmax' : ∀ y ∈ e, (y - v) ⬝ᵥ d ≤ β * (d ⬝ᵥ d) := fun y hy => by
    have h0 : ((ymin - v) ⬝ᵥ d) / (d ⬝ᵥ d) ≤ ((y - v) ⬝ᵥ d) / (d ⬝ᵥ d) := hmin hy
    have h1 : ((y - v) ⬝ᵥ d) / (d ⬝ᵥ d) ≤ ((ymax - v) ⬝ᵥ d) / (d ⬝ᵥ d) := hmax hy
    rw [hcβ, div_le_iff₀ hddpos, div_mul_cancel₀ _ (ne_of_gt hddpos)] at h1
    exact h1
  have hαβ : α < β := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ y ∈ e, y = ymin := by
      intro y hy
      obtain ⟨μ, hμ, hcμ⟩ := hcoord y hy
      have h1 : α * (d ⬝ᵥ d) ≤ μ * (d ⬝ᵥ d) := (hmin' y hy).trans hcμ.le
      have h2 : μ * (d ⬝ᵥ d) ≤ β * (d ⬝ᵥ d) := by rw [← hcμ]; exact hmax' y hy
      have hαle : α ≤ μ := le_of_mul_le_mul_right h1 hddpos
      have hμle : μ ≤ β := le_of_mul_le_mul_right h2 hddpos
      have hcyeq : μ = α := le_antisymm (le_trans hμle hcon) hαle
      have hμeq : y - v = α • d := by rw [← hcyeq]; exact hμ
      have heq2 : ymin - v = y - v := by rw [hα, ← hμeq]
      calc y = v + (y - v) := by module
        _ = v + (ymin - v) := by rw [← heq2]
        _ = ymin := by module
    rw [Set.eq_singleton_iff_unique_mem.2 ⟨hymin, hall⟩, affDim_singleton] at hdim1
    norm_num at hdim1
  have hminmax : ymin ≠ ymax := by
    intro hcon
    have h1 : α = β := by
      rw [hcon] at hα
      have h2' : (α • d) ⬝ᵥ d = (β • d) ⬝ᵥ d := by rw [hα.symm, hβ]
      rw [dotV_smul_left, dotV_smul_left] at h2'
      exact mul_left_injective₀ (ne_of_gt hddpos) h2'
    linarith [hαβ]
  -- e = segment ℝ ymin ymax
  have hseg : e = segment ℝ ymin ymax := by
    refine Set.ext fun y => ?_
    constructor
    · intro hy
      obtain ⟨μ, hμ, hcμ⟩ := hcoord y hy
      have h1 : α ≤ μ := le_of_mul_le_mul_right ((hmin' y hy).trans hcμ.le) hddpos
      have h2 : μ ≤ β := le_of_mul_le_mul_right
        (by rw [← hcμ]; exact hmax' y hy) hddpos
      have hβ0 : β - α ≠ 0 := ne_of_gt (sub_pos.2 hαβ)
      have hβpos : 0 < β - α := sub_pos.2 hαβ
      set t : ℝ := (β - μ) / (β - α) with htdef
      obtain ⟨ht01a, ht01b⟩ : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hβpos.le, (div_le_one hβpos).2 (by linarith)⟩
      have htmul : t * α + (1 - t) * β = μ := by
        rw [htdef]
        field_simp
        linarith
      have hy' : y = v + μ • d := by rw [← hμ]; module
      have hy1 : ymin = v + α • d := by rw [← hα]; module
      have hy2 : ymax = v + β • d := by rw [← hβ]; module
      have hkey : t • ymin + (1 - t) • ymax = v + μ • d := by
        rw [hy1, hy2]
        have e1 : t • (v + α • d) + (1 - t) • (v + β • d)
            = (t + (1 - t)) • v + (t * α + (1 - t) * β) • d := by
          rw [smul_add, smul_add, smul_smul, smul_smul]
          module
        rw [e1, show t + (1 - t) = 1 from by ring, one_smul, htmul]
      rw [hy']
      exact ⟨t, 1 - t, ht01a, by linarith, by ring, hkey⟩
    · intro hy
      exact Convex.segment_subset he.1.2.1 hymin hymax hy
  exact ⟨ymin, ymax, hseg⟩

/-- HOL `EDGE_OF_FACET_OF` (counting_spheres.hl:5217). GIANT. -/
theorem EDGE_OF_FACET_OF (p c e : Set V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (hi : (0 : V3) ∈ interior p) (hc : FacetOf c p) :
    edgeOf e c ↔ FacetOf e c := by
  have hdc : affDim c = 2 := FACET_AFF_DIM_2 p c hp hi hc
  constructor
  · rintro ⟨hface, hdim⟩
    have hne : e ≠ ∅ := by
      intro he
      rw [he, affDim] at hdim
      simpa using hdim
    refine ⟨hface, hne, ?_⟩
    rw [hdc]
    linarith
  · rintro ⟨hface, hne, hdim⟩
    rw [hdc] at hdim
    exact ⟨hface, hdim⟩

/-- HOL `EDGE_OF_FACET_EDGE` (counting_spheres.hl:5238). GIANT. -/
theorem EDGE_OF_FACET_EDGE (p c e : Set V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (hi : (0 : V3) ∈ interior p) (hc : FacetOf c p)
    (he : FacetOf e c) : edgeOf e p := by
  have hdc : affDim c = 2 := FACET_AFF_DIM_2 p c hp hi hc
  refine ⟨FaceOf.trans he.1 hc.1, ?_⟩
  rw [he.2.2, hdc]
  norm_num

private theorem p22w3_segment_coeff {v w : V3} (hvw : v ≠ w) {s t : ℝ}
    (h : v + s • (w - v) = v + t • (w - v)) : s = t := by
  have hd : w - v ≠ 0 := sub_ne_zero.2 (Ne.symm hvw)
  have h1 : (s - t) • (w - v) = 0 := by
    have h2 : s • (w - v) = t • (w - v) := by
      have h3 := congrArg (fun z => z - v) h
      rw [add_sub_cancel_left, add_sub_cancel_left] at h3
      exact h3
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 h1 with h' | h'
  · linarith
  · exact absurd h' hd

private theorem p22w3_pair_of_segment_eq {v w v' w' : V3}
    (hvw : v ≠ w) (h : segment ℝ v w = segment ℝ v' w') :
    ({v, w} : Set V3) = {v', w'} := by
  have hvw' : v' ≠ w' := by
    intro hcon
    have h1 : segment ℝ v' w' = {v'} := by rw [hcon, segment_same]
    rw [h1] at h
    have h2 : v ∈ ({v'} : Set V3) := h ▸ left_mem_segment ℝ v w
    have h3 : w ∈ ({v'} : Set V3) := h ▸ right_mem_segment ℝ v w
    rw [Set.mem_singleton_iff] at h2 h3
    exact hvw (h2.trans h3.symm)
  obtain ⟨θ, hθI, hθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1, v + θ • (w - v) = v' := by
    have hmem : v' ∈ segment ℝ v w := h ▸ left_mem_segment ℝ v' w'
    simpa [segment_eq_image'] using hmem
  obtain ⟨φ, hφI, hφ⟩ : ∃ φ ∈ Set.Icc (0 : ℝ) 1, v + φ • (w - v) = w' := by
    have hmem : w' ∈ segment ℝ v w := h.symm ▸ right_mem_segment ℝ v' w'
    simpa [segment_eq_image'] using hmem
  have hθpos : v' ∉ ({v, w} : Set V3) → 0 < θ := by
    intro hnot
    have hne : θ ≠ 0 := by
      intro h0
      apply hnot
      rw [← hθ, h0, zero_smul, add_zero]
      exact Set.mem_insert v {w}
    exact lt_of_le_of_ne hθI.1 (Ne.symm hne)
  have hθlt : v' ∉ ({v, w} : Set V3) → θ < 1 := by
    intro hnot
    have hne : θ ≠ 1 := by
      intro h1
      apply hnot
      rw [← hθ, h1, one_smul]
      have hw : v + (w - v) = w := by module
      rw [hw]
      exact Set.mem_insert_iff.2 (Or.inr rfl)
    exact lt_of_le_of_ne hθI.2 hne
  have hφpos : w' ∉ ({v, w} : Set V3) → 0 < φ := by
    intro hnot
    have hne : φ ≠ 0 := by
      intro h0
      apply hnot
      rw [← hφ, h0, zero_smul, add_zero]
      exact Set.mem_insert v {w}
    exact lt_of_le_of_ne hφI.1 (Ne.symm hne)
  have hφlt : w' ∉ ({v, w} : Set V3) → φ < 1 := by
    intro hnot
    have hne : φ ≠ 1 := by
      intro h1
      apply hnot
      rw [← hφ, h1, one_smul]
      have hw : v + (w - v) = w := by module
      rw [hw]
      exact Set.mem_insert_iff.2 (Or.inr rfl)
    exact lt_of_le_of_ne hφI.2 hne
  have hboth : ¬ (v' ∉ ({v, w} : Set V3) ∧ w' ∉ ({v, w} : Set V3)) := by
    rintro ⟨hv', hw'⟩
    have hθp := hθpos hv'
    have hθl := hθlt hv'
    have hφp := hφpos hw'
    have hφl := hφlt hw'
    have hvseg : v ∈ segment ℝ v' w' := h ▸ left_mem_segment ℝ v w
    obtain ⟨t, htI, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v' + t • (w' - v') = v := by
      simpa [segment_eq_image'] using hvseg
    have hcalc : v' + t • (w' - v') = v + (θ + t * (φ - θ)) • (w - v) := by
      rw [← hθ, ← hφ]
      rw [show v + φ • (w - v) - (v + θ • (w - v)) = (φ - θ) • (w - v) from by module]
      module
    have hcoef : θ + t * (φ - θ) = 0 := by
      apply p22w3_segment_coeff hvw
      rw [← hcalc, ht]
      simp
    have hspos : 0 < θ + t * (φ - θ) := by
      rcases eq_or_lt_of_le htI.2 with ht1 | ht1
      · rw [ht1]
        nlinarith
      · have h1 : 0 < (1 - t) * θ := mul_pos (sub_pos.2 ht1) hθp
        have h2 : 0 ≤ t * φ := mul_nonneg htI.1 (le_of_lt hφp)
        nlinarith
    linarith
  have hor : v' ∈ ({v, w} : Set V3) ∨ w' ∈ ({v, w} : Set V3) := by
    by_contra hcon
    push_neg at hcon
    exact hboth hcon
  have hv'in : v' ∈ ({v, w} : Set V3) := by
    by_contra hv'
    have hθp := hθpos hv'
    have hθl := hθlt hv'
    have hφin : w' ∈ ({v, w} : Set V3) := hor.resolve_left hv'
    rcases Set.mem_insert_iff.1 hφin with hφe | hφe
    · have hwseg : w ∈ segment ℝ v' w' := h ▸ right_mem_segment ℝ v w
      obtain ⟨t, htI, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v' + t • (w' - v') = w := by
        simpa [segment_eq_image'] using hwseg
      have hcalc : v' + t • (w' - v') = v + (θ * (1 - t)) • (w - v) := by
        rw [← hθ, hφe]
        module
      have hcoef : θ * (1 - t) = 1 := by
        apply p22w3_segment_coeff hvw
        rw [← hcalc, ht]
        have hw1 : v + (1 : ℝ) • (w - v) = w := by module
        rw [hw1]
      have h1 : 0 ≤ 1 - t := by linarith [htI.2]
      have h2 : θ * (1 - t) < 1 := by
        rcases lt_or_eq_of_le h1 with hpos | hzero
        · have h3 : θ * (1 - t) < 1 * (1 - t) :=
            mul_lt_mul_of_pos_right hθl hpos
          have h4 : (1 : ℝ) * (1 - t) ≤ 1 := by nlinarith [htI.1]
          linarith
        · nlinarith [hcoef, hzero]
      linarith
    · have hφw : w' = w := Set.mem_singleton_iff.1 hφe
      have hvseg : v ∈ segment ℝ v' w' := h ▸ left_mem_segment ℝ v w
      obtain ⟨t, htI, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v' + t • (w' - v') = v := by
        simpa [segment_eq_image'] using hvseg
      have hcalc : v' + t • (w' - v') = v + (θ + t * (1 - θ)) • (w - v) := by
        rw [← hθ, hφw]
        module
      have hcoef : θ + t * (1 - θ) = 0 := by
        apply p22w3_segment_coeff hvw
        rw [← hcalc, ht]
        simp
      have h1 : 0 < 1 - θ := by linarith
      have h2 : 0 ≤ t * (1 - θ) := mul_nonneg htI.1 (le_of_lt h1)
      nlinarith
  have hw'in : w' ∈ ({v, w} : Set V3) := by
    by_contra hw'
    have hφp := hφpos hw'
    have hφl := hφlt hw'
    have hθin : v' ∈ ({v, w} : Set V3) := hor.resolve_right hw'
    rcases Set.mem_insert_iff.1 hθin with hθe | hθe
    · have hwseg : w ∈ segment ℝ v' w' := h ▸ right_mem_segment ℝ v w
      obtain ⟨t, htI, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v' + t • (w' - v') = w := by
        simpa [segment_eq_image'] using hwseg
      have hcalc : v' + t • (w' - v') = v + (t * φ) • (w - v) := by
        rw [hθe, ← hφ]
        module
      have hcoef : t * φ = 1 := by
        apply p22w3_segment_coeff hvw
        rw [← hcalc, ht]
        have hw1 : v + (1 : ℝ) • (w - v) = w := by module
        rw [hw1]
      have ht0 : 0 < t := by
        rcases lt_or_eq_of_le htI.1 with h | h
        · exact h
        · nlinarith [hcoef, h]
      have h2 : t * φ < 1 := by
        have h3 : t * φ < t := by simpa using mul_lt_mul_of_pos_left hφl ht0
        linarith [htI.2]
      linarith
    · have hθw : v' = w := Set.mem_singleton_iff.1 hθe
      have hvseg : v ∈ segment ℝ v' w' := h ▸ left_mem_segment ℝ v w
      obtain ⟨t, htI, ht⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, v' + t • (w' - v') = v := by
        simpa [segment_eq_image'] using hvseg
      have hcalc : v' + t • (w' - v') = v + (1 + t * (φ - 1)) • (w - v) := by
        rw [hθw, ← hφ]
        module
      have hcoef : 1 + t * (φ - 1) = 0 := by
        apply p22w3_segment_coeff hvw
        rw [← hcalc, ht]
        simp
      have h1 : 0 < 1 - φ := by linarith
      have h2 : t * (1 - φ) ≤ 1 - φ := by
        simpa using mul_le_mul_of_nonneg_right htI.2 h1.le
      nlinarith
  rcases Set.mem_insert_iff.1 hv'in with hv1 | hv1
  · rcases Set.mem_insert_iff.1 hw'in with hw1 | hw1
    · exact absurd (hv1.trans hw1.symm) hvw'
    · rw [hv1, Set.mem_singleton_iff.1 hw1]
  · rcases Set.mem_insert_iff.1 hw'in with hw1 | hw1
    · rw [hv1, hw1, Set.pair_comm]
    · exact absurd (hv1.trans (Set.mem_singleton_iff.1 hw1).symm) hvw'

/-- HOL `BIJ_FACET2_EDGE` (counting_spheres.hl:5253). GIANT. -/
theorem BIJ_FACET2_EDGE (p c : Set V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (hi : (0 : V3) ∈ interior p) (hc : FacetOf c p) :
    ∃ b, Set.BijOn b (edges c) {u : Set V3 | FacetOf u c} := by
  classical
  refine ⟨fun e => convexHull ℝ e, ?_, ?_, ?_⟩
  · intro e he
    rw [edges, Set.mem_setOf_eq] at he
    obtain ⟨v, w, rfl, hedge⟩ := he
    change convexHull ℝ ({v, w} : Set V3) ∈ {u : Set V3 | FacetOf u c}
    have hseg : convexHull ℝ ({v, w} : Set V3) = segment ℝ v w := convexHull_pair v w
    rw [hseg]
    exact (EDGE_OF_FACET_OF p c (segment ℝ v w) hp hb hi hc).1 hedge
  · intro e he e' he' heq
    rw [edges, Set.mem_setOf_eq] at he he'
    obtain ⟨v, w, rfl, hedge⟩ := he
    obtain ⟨v', w', rfl, hedge'⟩ := he'
    have hvne : v ≠ w := by
      rintro rfl
      have h1 : segment ℝ v v = ({v} : Set V3) := segment_same ℝ v
      rw [h1] at hedge
      simp only [edgeOf, affDim_singleton] at hedge
      norm_num at hedge
    have hseg : segment ℝ v w = segment ℝ v' w' := by
      simpa only [convexHull_pair] using heq
    have hpair := p22w3_pair_of_segment_eq hvne hseg
    exact hpair
  · intro u hu
    have hue : edgeOf u c := (EDGE_OF_FACET_OF p c u hp hb hi hc).2 hu
    have huep : edgeOf u p := EDGE_OF_FACET_EDGE p c u hp hb hi hc hu
    obtain ⟨v, w, hvw⟩ := SEGMENT_EDGE_ONTO p u hp hb huep
    refine ⟨({v, w} : Set V3), ?_, ?_⟩
    · rw [edges, Set.mem_setOf_eq]
      exact ⟨v, w, rfl, hvw ▸ hue⟩
    · show convexHull ℝ ({v, w} : Set V3) = u
      rw [convexHull_pair, ← hvw]

/-- HOL `HYPERFACE_EXISTS` (counting_spheres.hl:5286): the topological
components biject with the faces (`WBLARHH_BIJ`), so each component `U` has a
unique face. -/
theorem HYPERFACE_EXISTS (P : Set V3) (U : Set V3) (hb : Bornology.IsBounded P)
    (hp : polyhedron P) (hi : (0 : V3) ∈ interior P)
    (hU : topologicalComponentYfanP22 0 (verticesP22 P) (edgesP22 P) U) :
    ∃! f : Set Dart3, f ∈ (hypermapOfPolyhedronP22 P hb hp hi).faceSet ∧
      dartsetLeadsIntoFanP22 0 (verticesP22 P) (edgesP22 P) f = U := by
  obtain ⟨-, hinj, hsurj⟩ := WBLARHH_BIJ P hb hp hi
  obtain ⟨f, hfA, hfU⟩ := hsurj hU
  refine ⟨f, ⟨hfA, hfU⟩, ?_⟩
  intro g hg
  exact hinj hg.1 hfA (hg.2.trans hfU.symm)

/-- HOL `BIJ_DART_POLYEDGE` (counting_spheres.hl:5301): the fan darts biject
with the facet-edge pairs.  The statement is now the real HOL one (DEF-FIX);
the HOL proof goes through `PREIMAGE_BIJ` + `BIJ_EDGES_DART_FACE`, whose
`Cfyxfty.CFYXFTY0/1` ingredient is not ported in this tree — kept `sorry`
(UNRESOLVED; no statement change). -/
theorem BIJ_DART_POLYEDGE (P : Set V3) (hb : Bornology.IsBounded P)
    (hp : polyhedron P) (hi : (0 : V3) ∈ interior P) :
    ∃ b : Dart3 → Set V3 × Set V3, Set.BijOn b
      ((hypermapOfPolyhedronP22 P hb hp hi).darts : Set Dart3)
      {fe : Set V3 × Set V3 | FacetOf fe.2 fe.1 ∧ FacetOf fe.1 P} := by
  sorry

/-- HOL `FINITE_EDGE` (counting_spheres.hl:5417). GIANT. -/
theorem FINITE_EDGE (P : Set V3) (hp : polyhedron P) (hb : Bornology.IsBounded P) :
    (∀ f : Set V3, FacetOf f P → ({e : Set V3 | FacetOf e f}).Finite) ∧
      ({f : Set V3 | FacetOf f P}).Finite ∧
      ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).Finite := by
  refine ⟨fun f hf => FINITE_POLYHEDRON_FACETS (FACE_OF_POLYHEDRON_POLYHEDRON hp hf.1),
    FINITE_POLYHEDRON_FACETS hp, ?_⟩
  have hE' : (⋃ f ∈ ({f : Set V3 | FacetOf f P} : Set (Set V3)),
      {e : Set V3 | FacetOf e f}).Finite :=
    (FINITE_POLYHEDRON_FACETS hp).biUnion
      (fun f hf => FINITE_POLYHEDRON_FACETS (FACE_OF_POLYHEDRON_POLYHEDRON hp hf.1))
  refine Set.Finite.subset
    (Set.Finite.prod (FINITE_POLYHEDRON_FACETS hp) hE') ?_
  rintro ⟨a, b⟩ ⟨h1, h2⟩
  exact ⟨h1, Set.mem_biUnion h1 h2⟩

open Classical in
/-- HOL `polyhedron_sum_sum_edge` (counting_spheres.hl:5443). GIANT. -/
theorem polyhedron_sum_sum_edge (P : Set V3) (hb : Bornology.IsBounded P)
    (hp : polyhedron P) (hf : ({f : Set V3 | FacetOf f P}).Finite) :
    (∑ f ∈ hf.toFinset,
        (({e : Set V3 | FacetOf e f}).ncard : ℝ)) =
      (({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard : ℝ) := by
  classical
  have hslice : ∀ f ∈ (hf.toFinset : Set (Set V3)),
      ({e : Set V3 | FacetOf e f}).Finite := by
    intro f hfmem
    exact FINITE_POLYHEDRON_FACETS
      (FACE_OF_POLYHEDRON_POLYHEDRON hp ((Set.Finite.mem_toFinset hf).mp hfmem).1)
  have hdisj : (hf.toFinset : Set (Set V3)).PairwiseDisjoint
      (fun f => ({f} : Set (Set V3)) ×ˢ ({e : Set V3 | FacetOf e f})) := by
    intro f _ g _ hfg
    refine Set.disjoint_left.2 ?_
    rintro ⟨x, y⟩ ⟨hx1, -⟩ ⟨hx2, -⟩
    rw [Set.mem_singleton_iff] at hx1 hx2
    exact hfg (hx1.symm.trans hx2)
  have hdecomp : ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1})
      = ⋃ f ∈ (hf.toFinset : Set (Set V3)),
          ({f} : Set (Set V3)) ×ˢ ({e : Set V3 | FacetOf e f}) := by
    ext fe
    constructor
    · rintro ⟨h1, h2⟩
      exact Set.mem_biUnion ((Set.Finite.mem_toFinset hf).2 h1)
        (Set.mk_mem_prod (Set.mem_singleton _) h2)
    · intro hmem
      obtain ⟨f, hfmem, hFe⟩ := Set.mem_iUnion₂.1 hmem
      obtain ⟨hfe1, hfe2⟩ := Set.mem_prod.1 hFe
      rw [Set.mem_singleton_iff] at hfe1
      subst hfe1
      exact ⟨(Set.Finite.mem_toFinset hf).1 hfmem, hfe2⟩
  have hmain : ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard
      = ∑ᶠ f ∈ (hf.toFinset : Set (Set V3)),
          ((({f} : Set (Set V3)) ×ˢ ({e : Set V3 | FacetOf e f})).ncard) := by
    rw [hdecomp]
    exact Set.Finite.ncard_biUnion hf.toFinset.finite_toSet
      (fun f hft => Set.Finite.prod (Set.finite_singleton f) (hslice f hft)) hdisj
  have hterm : ∀ f ∈ hf.toFinset,
      ((({f} : Set (Set V3)) ×ˢ ({e : Set V3 | FacetOf e f})).ncard)
        = ({e : Set V3 | FacetOf e f}).ncard := by
    intro f _
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul]
  have hsum_eq : ∑ᶠ f ∈ (hf.toFinset : Set (Set V3)),
      ((({f} : Set (Set V3)) ×ˢ ({e : Set V3 | FacetOf e f})).ncard)
      = ∑ f ∈ hf.toFinset, ({e : Set V3 | FacetOf e f}).ncard := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hf.toFinset.finite_toSet]
    have hfin_eq : hf.toFinset.finite_toSet.toFinset = hf.toFinset := by
      apply Finset.coe_inj.1
      rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
    rw [hfin_eq, Finset.sum_congr rfl (fun f hfmem => by rw [hterm f hfmem])]
  rw [hmain, hsum_eq]
  push_cast
  rfl

/-- `#darts = 2 * #edges` for a bounded polyhedron with nonempty interior
(N2/N3 of the face-scout verdict, with `dFanP22_eq_dart1` + the general fan
dart-count from `P22EdgeCount`). -/
theorem p22_darts_card_eq_two_mul_edges (P : Set V3) (hb : Bornology.IsBounded P)
    (hp : polyhedron P) (hi : (0 : V3) ∈ interior P) :
    (hypermapOfPolyhedronP22 P hb hp hi).darts.card = 2 * (edges P).ncard := by
  have hfan : Fan.FAN 0 (verticesP22 P) (edgesP22 P) := fanOfPolyhedronP22 P hb hp hi
  have hset : ((hypermapOfPolyhedronP22 P hb hp hi).darts : Set Dart3)
      = Fan.dart1OfFan (verticesP22 P) (edgesP22 P) := by
    simpa only [dFanP22, hypermapOfPolyhedronP22, verticesP22, edgesP22] using
      dFanP22_eq_dart1 0 (verticesP22 P) (edgesP22 P) hfan
  rw [← Set.ncard_coe_finset, hset]
  exact p22_dart1OfFan_ncard_eq_two_mul 0 (verticesP22 P) (edgesP22 P) hfan

/-- N2: the (facet, edge) incidence count is bounded by the number of darts. -/
theorem p22_incidences_le_darts (P : Set V3) (hb : Bornology.IsBounded P)
    (hp : polyhedron P) (hi : (0 : V3) ∈ interior P) :
    ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard
      ≤ (hypermapOfPolyhedronP22 P hb hp hi).darts.card := by
  have h2 : ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard
      ≤ 2 * (edges P).ncard :=
    p22_incidences_le_two_mul_edges P hp hb hi (fun e he => by
      obtain ⟨v, w, hvw⟩ := SEGMENT_EDGE_ONTO P e hp hb he
      exact ⟨(v, w), hvw⟩)
  have h1 : (hypermapOfPolyhedronP22 P hb hp hi).darts.card = 2 * (edges P).ncard :=
    p22_darts_card_eq_two_mul_edges P hb hp hi
  omega

open Classical in
/-- HOL `polyhedron_edge_sum` (counting_spheres.hl:5476). GIANT. -/
theorem polyhedron_edge_sum (P : Set V3) (n : ℝ) (hb : Bornology.IsBounded P)
    (hp : polyhedron P) (hi : (0 : V3) ∈ interior P)
    (hsize : ({f : Set V3 | FacetOf f P}).Finite ∧
      ({f : Set V3 | FacetOf f P}).ncard = n)
    (hn : 2 ≤ n) :
    (∑ f ∈ hsize.1.toFinset,
        (({e : Set V3 | FacetOf e f}).ncard : ℝ)) ≤ 6 * n - 12 := by
  -- N1: the left-hand side is the (facet, edge) incidence count
  have hN1 := polyhedron_sum_sum_edge P hb hp hsize.1
  -- N2 / N3: incidences ≤ darts = 2 * #edges
  have hM : ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard
      ≤ (hypermapOfPolyhedronP22 P hb hp hi).darts.card :=
    p22_incidences_le_darts P hb hp hi
  -- N4: Euler end
  have hEuler := POLYHEDRON_TGJISOK P hb hp hi
  -- N5: `numberOfFaces = #facets = #hsize.1.toFinset`
  have hFaces : (hypermapOfPolyhedronP22 P hb hp hi).numberOfFaces
      = hsize.1.toFinset.card := by
    obtain ⟨b, hbij⟩ := BIJ_FACET_HYPERFACE P hp hb hi
    have hcard := Set.BijOn.ncard_eq hbij
    have h1 : (hypermapOfPolyhedronP22 P hb hp hi).numberOfFaces
        = ({f : Set V3 | FacetOf f P}).ncard := hcard.symm
    rw [h1]
    exact Set.ncard_eq_toFinset_card ({f : Set V3 | FacetOf f P}) hsize.1
  have hcards : (hsize.1.toFinset.card : ℝ) = n := by
    rw [← Set.ncard_eq_toFinset_card ({f : Set V3 | FacetOf f P}) hsize.1]
    exact hsize.2
  have h12 : 12 ≤ 6 * hsize.1.toFinset.card := by
    have h2 : 2 ≤ hsize.1.toFinset.card := by
      have h2n : (2 : ℝ) ≤ (({f : Set V3 | FacetOf f P}).ncard : ℝ) := by
        rw [hsize.2]
        exact hn
      have h2nat : 2 ≤ ({f : Set V3 | FacetOf f P}).ncard := by exact_mod_cast h2n
      rwa [Set.ncard_eq_toFinset_card ({f : Set V3 | FacetOf f P}) hsize.1] at h2nat
    omega
  have hMnat : ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard
      ≤ 6 * hsize.1.toFinset.card - 12 := by
    refine le_trans hM ?_
    rw [hFaces] at hEuler
    exact hEuler
  have hMnat' : ({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard + 12
      ≤ 6 * hsize.1.toFinset.card := by omega
  have hMreal : (({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard : ℝ) + 12
      ≤ 6 * (hsize.1.toFinset.card : ℝ) := by
    have h : ((({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard + 12 : ℕ) : ℝ)
        ≤ ((6 * hsize.1.toFinset.card : ℕ) : ℝ) := Nat.cast_le.2 hMnat'
    push_cast at h
    linarith
  calc (∑ f ∈ hsize.1.toFinset, (({e : Set V3 | FacetOf e f}).ncard : ℝ))
      = (({fe : Set V3 × Set V3 | FacetOf fe.1 P ∧ FacetOf fe.2 fe.1}).ncard : ℝ) := hN1
    _ ≤ 6 * (hsize.1.toFinset.card : ℝ) - 12 := by linarith
    _ = 6 * n - 12 := by rw [hcards]

/-- HOL `FACET_RELEVANT` (counting_spheres.hl:5624). GIANT. -/
theorem FACET_RELEVANT (V : Set (V3 × ℝ)) (p : V3) (v0 : V3 × ℝ)
    (hV : V.Finite) (hpos : ∀ w ∈ V, 0 < w.2)
    (hv0 : v0.1 ⬝ᵥ p = v0.2) (hv0V : v0 ∈ V)
    (hrest : ∀ w ∈ V, w ≠ v0 → w.1 ⬝ᵥ p < w.2) :
    ∃ t : ℝ, v0.2 < v0.1 ⬝ᵥ (t • p) ∧
      ∀ w ∈ V, w ≠ v0 → w.1 ⬝ᵥ (t • p) < w.2 := by
  classical
  -- the constraints other than `v0` form a finite set; scale `p` by a factor
  -- strictly between 1 and every constraint ratio `w.2 / (w.1 ⬝ p)`.
  have hv02 : 0 < v0.2 := hpos v0 hv0V
  by_cases hQe : (V \ {v0}) = ∅
  · refine ⟨2, ?_, ?_⟩
    · rw [dotV_smul_right, hv0]
      linarith
    · intro w hw hwne
      have hwQ : w ∈ (V \ {v0}) := ⟨hw, hwne⟩
      rw [hQe] at hwQ
      exact absurd hwQ (Set.notMem_empty w)
  · have hQne : ((fun w : V3 × ℝ => (w.1 ⬝ᵥ p) / w.2) '' (V \ {v0})).Nonempty := by
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hQe
      exact ⟨_, Set.mem_image_of_mem _ hw⟩
    have himF : ((fun w : V3 × ℝ => (w.1 ⬝ᵥ p) / w.2) '' (V \ {v0})).Finite :=
      (hV.subset Set.diff_subset).image _
    set M : ℝ := (Finset.max' (himF.toFinset) (by simpa using hQne)) with hM
    have hMmem : M ∈ (fun w : V3 × ℝ => (w.1 ⬝ᵥ p) / w.2) '' (V \ {v0}) := by
      have := Finset.max'_mem (himF.toFinset) (by simpa using hQne)
      simpa [hM] using this
    have hMle : ∀ x ∈ (fun w : V3 × ℝ => (w.1 ⬝ᵥ p) / w.2) '' (V \ {v0}), x ≤ M := by
      intro x hx
      have hx' : x ∈ himF.toFinset := by simpa [hM] using hx
      exact Finset.le_max' _ _ hx'
    obtain ⟨w0, hw0Q, hw0r⟩ := hMmem
    have hw0Q' := (Set.mem_sdiff w0).mp hw0Q
    have hw0ne : w0 ≠ v0 := fun hcon => hw0Q'.2 (by rw [hcon]; simp)
    have hw0V : w0 ∈ V := hw0Q'.1
    have hw0pos : 0 < w0.2 := hpos w0 hw0V
    have hMlt : M < 1 := by
      rw [← hw0r, div_lt_one hw0pos]
      exact hrest w0 hw0V hw0ne
    rcases le_or_gt M 0 with hMneg | hMpos
    · -- every ratio is ≤ 0, hence every other constraint's left side is ≤ 0;
      -- the plain doubling `t := 2` already works
      refine ⟨2, ?_, ?_⟩
      · rw [dotV_smul_right, hv0]
        linarith
      · intro w hw hwne
        have hwQ : w ∈ (V \ {v0}) := ⟨hw, hwne⟩
        have hw2 : 0 < w.2 := hpos w hw
        have hupp : (w.1 ⬝ᵥ p) / w.2 ≤ M :=
          hMle _ (Set.mem_image_of_mem _ hwQ)
        have hle0 : w.1 ⬝ᵥ p ≤ 0 := by
          have h1 : (w.1 ⬝ᵥ p) / w.2 ≤ 0 := le_trans hupp hMneg
          have h2 : w.1 ⬝ᵥ p ≤ 0 * w.2 := (div_le_iff₀ hw2).mp h1
          rwa [zero_mul] at h2
        rw [dotV_smul_right]
        have h3 := hrest w hw hwne
        linarith
    · -- 0 < M < 1: the factor (1 + M⁻¹)/2 lies strictly between 1 and 1/M
      have hMne : M ≠ 0 := ne_of_gt hMpos
      have hMinv : (1:ℝ) < M⁻¹ := (one_lt_inv₀ hMpos).mpr hMlt
      have ht1 : (1:ℝ) < (1 + M⁻¹) / 2 := by linarith
      refine ⟨(1 + M⁻¹) / 2, ?_, ?_⟩
      · rw [dotV_smul_right, hv0]
        calc v0.2 = (1:ℝ) * v0.2 := by ring
          _ < ((1 + M⁻¹) / 2) * v0.2 := mul_lt_mul_of_pos_right ht1 hv02
      · intro w hw hwne
        have hwQ : w ∈ (V \ {v0}) := ⟨hw, hwne⟩
        have hw2 : 0 < w.2 := hpos w hw
        have hupp : (w.1 ⬝ᵥ p) / w.2 ≤ M :=
          hMle _ (Set.mem_image_of_mem _ hwQ)
        rw [dotV_smul_right]
        rcases le_or_gt (w.1 ⬝ᵥ p) 0 with hneg | hpos'
        · have htx : ((1 + M⁻¹) / 2) * (w.1 ⬝ᵥ p) ≤ (1:ℝ) * (w.1 ⬝ᵥ p) :=
            mul_le_mul_of_nonpos_right (le_of_lt ht1) hneg
          have h3 := hrest w hw hwne
          linarith
        · have ha : (w.1 ⬝ᵥ p) ≤ M * w.2 := (div_le_iff₀ hw2).mp hupp
          have hkey : ((1 + M⁻¹) / 2) * (w.1 ⬝ᵥ p)
              ≤ ((1 + M⁻¹) / 2) * (M * w.2) :=
            mul_le_mul_of_nonneg_left ha (by linarith)
          have hassoc : ((1 + M⁻¹) / 2) * (M * w.2)
              = ((1 + M⁻¹) / 2) * M * w.2 := (mul_assoc _ _ _).symm
          have hlt2 : ((1 + M⁻¹) / 2) * M * w.2 < w.2 := by
            have hm : ((1 + M⁻¹) / 2) * M < 1 := by
              have hMne0 : M ≠ 0 := hMne
              field_simp
              linarith
            calc ((1 + M⁻¹) / 2) * M * w.2 < (1:ℝ) * w.2 :=
                mul_lt_mul_of_pos_right hm hw2
              _ = w.2 := by ring
          rw [hassoc] at hkey
          linarith

/-- HOL `FACET_OF_POLYHEDRON_EXPLICIT_ALT` (counting_spheres.hl:5706). GIANT. -/
theorem FACET_OF_POLYHEDRON_EXPLICIT_ALT (V : Set (V3 × ℝ)) (P : Set V3)
    (hV : V.Finite) (hi : (0 : V3) ∈ interior P)
    (hVpos : ∀ v ∈ V, 0 < v.2)
    (hint : (⋂ v ∈ V, {p : V3 | v.1 ⬝ᵥ p ≤ v.2}) = P)
    (hVne : ∀ v ∈ V, v.1 ≠ 0)
    (hstrict : ∀ v ∈ V, ∃ p : V3, v.1 ⬝ᵥ p = v.2 ∧
      ∀ w ∈ V, w ≠ v → w.1 ⬝ᵥ p < w.2) :
    Set.BijOn (fun v : V3 × ℝ => P ∩ {p : V3 | v.1 ⬝ᵥ p = v.2}) V
      {c : Set V3 | FacetOf c P} := by
  classical
  let f : V3 × ℝ → Set V3 := fun v => {p : V3 | v.1 ⬝ᵥ p ≤ v.2}
  let F : Set (Set V3) := f '' V
  let g : V3 × ℝ → Set V3 := fun v => P ∩ {p : V3 | v.1 ⬝ᵥ p = v.2}
  change Set.BijOn g V {c : Set V3 | FacetOf c P}
  let sel : Set V3 → V3 × ℝ := fun h =>
    if hh : h ∈ F then Classical.choose (show ∃ x, x ∈ V ∧ f x = h from hh) else 0
  let a : Set V3 → V3 := fun h => (sel h).1
  let b : Set V3 → ℝ := fun h => (sel h).2
  -- selector facts
  have hsel_spec : ∀ h (hh : h ∈ F), sel h ∈ V ∧ f (sel h) = h := by
    intro h hh
    show (if hh' : h ∈ F then
        Classical.choose (show ∃ x, x ∈ V ∧ f x = h from hh') else 0) ∈ V ∧
      f (if hh' : h ∈ F then
        Classical.choose (show ∃ x, x ∈ V ∧ f x = h from hh') else 0) = h
    rw [dif_pos hh]
    exact Classical.choose_spec (show ∃ x, x ∈ V ∧ f x = h from hh)
  have hsel_mem : ∀ h (hh : h ∈ F), sel h ∈ V := fun h hh => (hsel_spec h hh).1
  have hsel_f : ∀ h (hh : h ∈ F), f (sel h) = h := fun h hh => (hsel_spec h hh).2
  -- injectivity of f on V (from strict separation via FACET_RELEVANT)
  have hinj : Set.InjOn f V := by
    intro v hv w hw heq
    by_contra hne
    obtain ⟨p, hpv, hprest⟩ := hstrict v hv
    obtain ⟨t, ht, htrest⟩ := FACET_RELEVANT V p v hV hVpos hpv hv hprest
    have hmem : t • p ∈ f w := by
      show w.1 ⬝ᵥ (t • p) ≤ w.2
      exact le_of_lt (htrest w hw (fun h => hne h.symm))
    rw [← heq] at hmem
    exact absurd hmem (not_le.mpr ht)
  -- the constraint set representation
  have hFfin : F.Finite := hV.image f
  have hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h} := by
    intro h hh
    have hmem := hsel_mem h hh
    have hfeq := hsel_f h hh
    refine ⟨?_, ?_⟩
    · show (sel h).1 ≠ 0
      exact hVne (sel h) hmem
    · show h = {x : V3 | (sel h).1 ⬝ᵥ x ≤ (sel h).2}
      exact hfeq.symm
  have hsint : (⋂₀ F : Set V3) = P := by
    show (⋂₀ (f '' V) : Set V3) = P
    rw [Set.sInter_image]
    exact hint
  have hsP : P = (affineSpan ℝ P : Set V3) ∩ ⋂₀ F := by
    rw [hsint]
    symm
    rw [Set.inter_eq_right]
    exact subset_affineSpan ℝ P
  -- points satisfying the strict separation lie in P
  have hpP : ∀ v0 ∈ V, ∀ p : V3, v0.1 ⬝ᵥ p = v0.2 →
      (∀ w ∈ V, w ≠ v0 → w.1 ⬝ᵥ p < w.2) → p ∈ P := by
    intro v0 hv0 p hpv hrest
    rw [← hint]
    refine Set.mem_iInter₂.2 ?_
    intro w hw
    show w.1 ⬝ᵥ p ≤ w.2
    by_cases hwv : w = v0
    · subst hwv
      linarith
    · exact le_of_lt (hrest w hw hwv)
  -- scalar multiples of a point of P stay in the affine span
  have hsmem_aff : ∀ p : V3, p ∈ P → ∀ t : ℝ, t • p ∈ (affineSpan ℝ P : Set V3) := by
    intro p hp t
    have h0 : (0 : V3) ∈ (affineSpan ℝ P : Set V3) :=
      subset_affineSpan ℝ P (interior_subset hi)
    have hp' : p ∈ (affineSpan ℝ P : Set V3) := subset_affineSpan ℝ P hp
    have hsub : ({0, p} : Set V3) ⊆ (affineSpan ℝ P : Set V3) := by
      intro z hz
      rcases Set.mem_insert_iff.1 hz with rfl | hz
      · exact h0
      · rw [Set.mem_singleton_iff] at hz
        exact hz ▸ hp'
    have hle : affineSpan ℝ ({0, p} : Set V3) ≤ (affineSpan ℝ P) := affineSpan_le.2 hsub
    have hline : AffineMap.lineMap (0 : V3) p t ∈ affineSpan ℝ ({0, p} : Set V3) :=
      AffineMap.lineMap_mem_affineSpan_pair t (0 : V3) p
    have hmem : AffineMap.lineMap (0 : V3) p t ∈ (affineSpan ℝ P : Set V3) := hle hline
    have hlin : AffineMap.lineMap (0 : V3) p t = t • p := by
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, sub_zero, zero_add, one_smul]
      module
    rwa [hlin] at hmem
  -- irredundancy: every proper subfamily cuts P strictly
  have hmin : ∀ F' : Set (Set V3), F' ⊂ F →
      P ⊂ (affineSpan ℝ P : Set V3) ∩ ⋂₀ F' := by
    intro F' hF'
    obtain ⟨h0, hh0F, hh0F'⟩ := Set.exists_of_ssubset hF'
    have hh0Fimg : h0 ∈ f '' V := hh0F
    obtain ⟨v0, hv0V, hv0eq⟩ := hh0Fimg
    obtain ⟨p, hpv, hprest⟩ := hstrict v0 hv0V
    have hpP' : p ∈ P := hpP v0 hv0V p hpv hprest
    obtain ⟨t, ht, htrest⟩ := FACET_RELEVANT V p v0 hV hVpos hpv hv0V hprest
    have hnotP : t • p ∉ P := by
      rw [← hint]
      intro hmem
      have h0mem := (Set.mem_iInter₂.1 hmem) v0 hv0V
      simp only [Set.mem_setOf_eq, WithLp.ofLp_smul] at h0mem
      linarith
    have htp_rhs : t • p ∈ (affineSpan ℝ P : Set V3) ∩ ⋂₀ F' := by
      refine ⟨hsmem_aff p hpP' t, ?_⟩
      rw [Set.mem_sInter]
      intro h hhF'
      have hhF : h ∈ F := hF'.1 hhF'
      have hne : h ≠ h0 := fun heq => hh0F' (heq ▸ hhF')
      have hhimg : h ∈ f '' V := hhF
      obtain ⟨w, hwV, hweq⟩ := hhimg
      have hwv0 : w ≠ v0 := by
        intro hwv
        apply hne
        rw [← hweq, hwv, hv0eq]
      have hlt := htrest w hwV hwv0
      rw [← hweq]
      show w.1 ⬝ᵥ (t • p) ≤ w.2
      exact le_of_lt hlt
    refine ⟨?_, ?_⟩
    · refine Set.subset_inter (subset_affineSpan ℝ P) ?_
      rw [← hsint]
      exact Set.sInter_subset_sInter hF'.1
    · intro hRsub
      exact hnotP (hRsub htp_rhs)
  -- the explicit facet characterization
  have hchar : ∀ c : Set V3, FacetOf c P ↔
      ∃ h, h ∈ F ∧ c = P ∩ {x : V3 | a h ⬝ᵥ x = b h} :=
    fun c => FACET_OF_POLYHEDRON_EXPLICIT a b hFfin hsP hFprop hmin c
  -- sel inverts f on V
  have hsel_eq : ∀ v ∈ V, sel (f v) = v := by
    intro v hv
    have hm : f v ∈ F := ⟨v, hv, rfl⟩
    exact hinj (hsel_mem (f v) hm) hv (hsel_f (f v) hm)
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro v hv
    refine (hchar (g v)).2 ?_
    refine ⟨f v, ⟨v, hv, rfl⟩, ?_⟩
    show P ∩ {p : V3 | v.1 ⬝ᵥ p = v.2}
      = P ∩ {x : V3 | (sel (f v)).1 ⬝ᵥ x = (sel (f v)).2}
    rw [hsel_eq v hv]
  · -- InjOn
    intro v hv w hw heq
    by_contra hne
    obtain ⟨p, hpv, hprest⟩ := hstrict v hv
    have hpP' : p ∈ P := hpP v hv p hpv hprest
    have hmem : p ∈ g v := ⟨hpP', hpv⟩
    rw [heq] at hmem
    have hlt := hprest w hw (fun h => hne h.symm)
    have hweq2 : w.1 ⬝ᵥ p = w.2 := by simpa using hmem.2
    linarith
  · -- SurjOn
    intro c hc
    obtain ⟨h, hhF, hceq⟩ := (hchar c).1 hc
    refine ⟨sel h, hsel_mem h hhF, ?_⟩
    show P ∩ {p : V3 | (sel h).1 ⬝ᵥ p = (sel h).2} = c
    rw [hceq]

/-- Strict inequality of the `v`-scaled point `(b v / (v·v)) • v` against every
other constraint `w ≠ v` (HOL `EXISTS_M_POLYHEDRON`, `COMMENT "1f"` block:
`rcone_gt_facet` at `p := v`, `q := (b v / (v dot v)) % v`). -/
private theorem p22w10_v_scale_lt {V : Set V3} {theta : V3 → ℝ}
    (hne0 : ∀ v ∈ V, v ≠ 0)
    (hthetapos : ∀ v ∈ V, 0 < theta v ∧ theta v < Real.pi / 2)
    (htheta : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → theta v + theta w ≤ arcV 0 v w)
    {v w : V3} (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w) :
    w ⬝ᵥ (((‖v‖ * Real.cos (theta v)) / (v ⬝ᵥ v)) • v)
      < ‖w‖ * Real.cos (theta w) := by
  have h1 := hthetapos v hv
  have h2 := hthetapos w hw
  have hv0 : v ≠ 0 := hne0 v hv
  have hc1 : Real.cos (theta v) < 1 := (cos_bounds_0_Pi2 _ h1.1 h1.2).2
  have hp : v ∈ rconeGt 0 v (Real.cos (theta v)) := rcone_refl v _ hc1 hv0
  have hgt := rcone_gt_facet (theta v) (theta w) v w
    (((‖v‖ * Real.cos (theta v)) / (v ⬝ᵥ v)) • v) v h1 h2 (hne0 w hw) hp rfl
    (htheta v hv w hw hvw)
  -- `(s • v) ⬝ᵥ w = w ⬝ᵥ (s • v)` (`s = ‖v‖ cos θv / (v·v)`)
  calc w ⬝ᵥ (((‖v‖ * Real.cos (theta v)) / (v ⬝ᵥ v)) • v)
      = (((‖v‖ * Real.cos (theta v)) / (v ⬝ᵥ v)) • v) ⬝ᵥ w := dotV_comm w _
    _ < ‖w‖ * Real.cos (theta w) := hgt

/-- Strict inequality of the rcone point scaled to the hyperplane of `v`
against every other constraint `w ≠ v` (HOL `EXISTS_M_POLYHEDRON`,
`COMMENT "1g"` block: `rcone_gt_facet` at `p := x`, `q := (b v / (x dot v)) % x`). -/
private theorem p22w10_x_scale_lt {V : Set V3} {theta : V3 → ℝ}
    (hne0 : ∀ v ∈ V, v ≠ 0)
    (hthetapos : ∀ v ∈ V, 0 < theta v ∧ theta v < Real.pi / 2)
    (htheta : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → theta v + theta w ≤ arcV 0 v w)
    {v w x : V3} (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hx : x ∈ rconeGt 0 v (Real.cos (theta v))) :
    (((‖v‖ * Real.cos (theta v)) / (x ⬝ᵥ v)) • x) ⬝ᵥ w < ‖w‖ * Real.cos (theta w) := by
  have h1 := hthetapos v hv
  have h2 := hthetapos w hw
  exact rcone_gt_facet (theta v) (theta w) v w _ x h1 h2 (hne0 w hw) hx rfl
    (htheta v hv w hw hvw)

/-- The `v`-scaled point is tight at `v` (same HOL block). -/
private theorem p22w10_v_scale_tight {V : Set V3} {theta : V3 → ℝ}
    (hne0 : ∀ v ∈ V, v ≠ 0) {v : V3} (hv : v ∈ V) :
    v ⬝ᵥ (((‖v‖ * Real.cos (theta v)) / (v ⬝ᵥ v)) • v)
      = ‖v‖ * Real.cos (theta v) := by
  have hv0 : v ≠ 0 := hne0 v hv
  have hvv : v ⬝ᵥ v ≠ 0 := by
    have hpos : 0 < v ⬝ᵥ v := by rw [← norm_sq_eq_dot]; exact pow_pos (norm_pos_iff.mpr hv0) 2
    linarith
  rw [dotV_smul_right]
  exact div_mul_cancel₀ _ hvv

/-- HOL `EXISTS_M_POLYHEDRON` (counting_spheres.hl:5888). GIANT.

Filled 2026-11-06 (lane `pa22-10-chain`) after the `weaklySaturatedP22`
DEF-FIX: `b := ‖v‖ cos θv`, `h v := {p | v·p ≤ b v}`, `P := ⋂ v ∈ V, h v`,
`f v := P ∩ {p | v·p = b v}`; `polyhedron P` by construction, boundedness by
`TARJJUW`, `0 ∈ interior P` by the finite minimum margin `b v / ‖v‖`, the
facet bijection by `FACET_OF_POLYHEDRON_EXPLICIT_ALT`, and
`rconeGt ⊆ fchanged` by `RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT` +
`rcone_gt_facet`. -/
theorem EXISTS_M_POLYHEDRON (V : Set V3) (theta : V3 → ℝ) (r : ℝ) (n : ℝ)
    (hV : V ⊆ ballAnnulus) (hP : Packing V)
    (hws : weaklySaturatedP22 V r (2 * h0))
    (hsize : V.Finite ∧ V.ncard = n) (hne : V ≠ ∅)
    (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (htheta : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → theta v + theta w ≤ arcV 0 v w)
    (hthetapos : ∀ v ∈ V, 0 < theta v ∧ theta v < Real.pi / 2) :
    ∃ b : V3 → ℝ, ∃ f : V3 → Set V3, ∃ h : V3 → Set V3, ∃ P : Set V3,
      (∀ v ∈ V, h v = {p : V3 | v ⬝ᵥ p ≤ b v}) ∧
      (⋂ v ∈ V, h v) = P ∧
      (∀ v ∈ V, 0 < b v) ∧ polyhedron P ∧ Bornology.IsBounded P ∧
      (0 : V3) ∈ interior P ∧
      Set.BijOn f V {c : Set V3 | FacetOf c P} ∧
      (∀ v ∈ V, f v = P ∩ {p : V3 | v ⬝ᵥ p = b v}) ∧
      (∀ v ∈ V, b v = ‖v‖ * Real.cos (theta v)) ∧
      (∀ v ∈ V, rconeGt 0 v (Real.cos (theta v)) ⊆ fchanged (f v)) ∧
      (∀ v ∈ V, 0 < Real.cos (theta v) ∧ Real.cos (theta v) < 1) := by

  classical
  have hfin : V.Finite := hsize.1
  have hVne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hann : ∀ v ∈ V, 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 ∧ v ≠ 0 :=
    fun v hv => (ckq_in_ball_annulus v).mp (hV hv)
  have hne0 : ∀ v ∈ V, v ≠ 0 := fun v hv => (hann v hv).2.2
  have hcos : ∀ v ∈ V, 0 < Real.cos (theta v) ∧ Real.cos (theta v) < 1 :=
    fun v hv => cos_bounds_0_Pi2 _ (hthetapos v hv).1 (hthetapos v hv).2
  -- HOL `COMMENT "0"`: the four witnesses
  let b : V3 → ℝ := fun v => ‖v‖ * Real.cos (theta v)
  let h : V3 → Set V3 := fun v => {p : V3 | v ⬝ᵥ p ≤ b v}
  let P : Set V3 := ⋂ v ∈ V, h v
  let f : V3 → Set V3 := fun v => P ∩ {p : V3 | v ⬝ᵥ p = b v}
  have hbpos : ∀ v ∈ V, 0 < b v := by
    intro v hv
    exact mul_pos (by linarith [(hann v hv).1]) (hcos v hv).1
  -- HOL `COMMENT "1"`: `polyhedron P`
  have hpoly : polyhedron P := by
    refine ⟨h '' V, hfin.image h, ?_, ?_⟩
    · rw [Set.sInter_image]
    · rintro g ⟨v, hv, rfl⟩
      exact ⟨v, b v, hne0 v hv, rfl⟩
  -- HOL `COMMENT "1c"/"1d"`: `0` is interior, with the finite minimum margin
  obtain ⟨v0, hv0V, hv0min⟩ := Set.exists_min_image V (fun v => b v / ‖v‖) hfin hVne
  have hnorm0 : 0 < ‖v0‖ := by linarith [(hann v0 hv0V).1]
  have hεpos : 0 < b v0 / ‖v0‖ := div_pos (hbpos v0 hv0V) hnorm0
  have hball : Metric.ball (0 : V3) (b v0 / ‖v0‖) ⊆ P := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    show p ∈ ⋂ v ∈ V, h v
    refine Set.mem_iInter₂.2 fun w hw => ?_
    show w ⬝ᵥ p ≤ b w
    have hwpos : 0 < ‖w‖ := by linarith [(hann w hw).1]
    have hbw : ‖w‖ * (b v0 / ‖v0‖) ≤ b w := by
      have hkey : b v0 / ‖v0‖ ≤ b w / ‖w‖ := hv0min w hw
      calc ‖w‖ * (b v0 / ‖v0‖) ≤ ‖w‖ * (b w / ‖w‖) :=
            mul_le_mul_of_nonneg_left hkey hwpos.le
        _ = b w := mul_div_cancel₀ _ (ne_of_gt hwpos)
    have hdot : w ⬝ᵥ p ≤ ‖w‖ * ‖p‖ := by
      have hle : |w ⬝ᵥ p| ≤ ‖w‖ * ‖p‖ := by
        rw [← Kepler.Geom.inner_eq_dot]
        exact abs_real_inner_le_norm w p
      exact le_trans (le_abs_self _) hle
    calc w ⬝ᵥ p ≤ ‖w‖ * ‖p‖ := hdot
      _ ≤ ‖w‖ * (b v0 / ‖v0‖) := mul_le_mul_of_nonneg_left hp.le hwpos.le
      _ ≤ b w := hbw
  have h0int : (0 : V3) ∈ interior P := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 hεpos) hball
  -- HOL `COMMENT "1e"`: bounded, via `TARJJUW`
  have hbdd : Bornology.IsBounded P := by
    have hVuniv : V ⊆ univ \ Metric.ball (0 : V3) 2 := by
      intro v hv
      refine ⟨trivial, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      linarith [(hann v hv).1]
    have hPinter : P = ⋂₀ ((fun w => half_spaces w (b w)) '' V) := by
      rw [Set.sInter_image]
      rfl
    obtain ⟨B, hB⟩ := TARJJUW (V := V) (P := P) (g := b) (r := r) (r' := 2 * h0)
      hr.1 hr.2 hVuniv hfin hP hVne hws hPinter
    refine (Metric.isBounded_iff_subset_closedBall (0 : V3)).2 ⟨B, ?_⟩
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB p hp
  -- HOL `COMMENT "1f"`: the facet bijection via `FACET_OF_POLYHEDRON_EXPLICIT_ALT`
  have hbij : Set.BijOn f V {c : Set V3 | FacetOf c P} := by
    set V' : Set (V3 × ℝ) := (fun v : V3 => (v, b v)) '' V with hV'def
    have hV'fin : V'.Finite := hfin.image _
    have hV'pos : ∀ x ∈ V', 0 < x.2 := by
      rintro x ⟨v, hv, rfl⟩
      exact hbpos v hv
    have hV'int : (⋂ x ∈ V', {p : V3 | x.1 ⬝ᵥ p ≤ x.2}) = P := by
      ext p
      constructor
      · intro hp
        rw [Set.mem_iInter₂] at hp ⊢
        intro v hv
        exact hp (v, b v) ⟨v, hv, rfl⟩
      · intro hp
        rw [Set.mem_iInter₂] at hp ⊢
        rintro ⟨v, bv⟩ ⟨w, hw, he⟩
        have h1 : v = w := (congrArg Prod.fst he).symm
        have h2 : bv = b w := (congrArg Prod.snd he).symm
        rw [h1, h2]
        exact hp w hw
    have hV'ne : ∀ x ∈ V', x.1 ≠ 0 := by
      rintro x ⟨v, hv, rfl⟩
      exact hne0 v hv
    have hV'strict : ∀ x ∈ V', ∃ p : V3, x.1 ⬝ᵥ p = x.2 ∧
        ∀ y ∈ V', y ≠ x → y.1 ⬝ᵥ p < y.2 := by
      rintro x ⟨v, hv, rfl⟩
      refine ⟨((‖v‖ * Real.cos (theta v)) / (v ⬝ᵥ v)) • v, ?_, ?_⟩
      · exact p22w10_v_scale_tight hne0 hv
      · rintro y ⟨w, hw, rfl⟩ hyne
        refine p22w10_v_scale_lt hne0 hthetapos htheta hv hw ?_
        intro hvw
        exact hyne (by rw [hvw])
    have hbij' := FACET_OF_POLYHEDRON_EXPLICIT_ALT V' P hV'fin h0int hV'pos hV'int
      hV'ne hV'strict
    have hpair : Set.BijOn (fun v : V3 => (v, b v)) V V' := by
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        exact ⟨v, hv, rfl⟩
      · intro v _ w _ he
        exact congrArg Prod.fst he
      · rintro x ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
    have hcomp := hbij'.comp hpair
    have hfeq : ((fun x : V3 × ℝ => P ∩ {p : V3 | x.1 ⬝ᵥ p = x.2}) ∘
        (fun v : V3 => (v, b v))) = f := by
      funext v
      rfl
    rwa [hfeq] at hcomp
  -- HOL `COMMENT "1g"/"1h"`: `rcone_gt ⊆ fchanged`
  have hrcone : ∀ v ∈ V, rconeGt 0 v (Real.cos (theta v)) ⊆ fchanged (f v) := by
    intro v hv x hx
    have hxv : 0 < x ⬝ᵥ v := rcone_dot_pos v (Real.cos (theta v)) x (hcos v hv).1 hx
    have hnum : 0 < ‖v‖ * Real.cos (theta v) :=
      mul_pos (by linarith [(hann v hv).1]) (hcos v hv).1
    set s : ℝ := (‖v‖ * Real.cos (theta v)) / (x ⬝ᵥ v) with hs
    have hspos : 0 < s := div_pos hnum hxv
    refine ⟨s • x, 1 / s, ?_, ?_, ?_⟩
    · rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hspos), one_smul]
    · -- `s • x` is in the relative interior of `f v`
      show s • x ∈ intrinsicInterior ℝ (P ∩ {p : V3 | v ⬝ᵥ p = b v})
      refine RELATIVE_INTERIOR_POLYHEDRON_EXPLICIT_ALT h id b (s • x) v hfin
        (fun w _ => rfl) rfl hv ?_ ?_
      · -- tightness at `v`
        show v ⬝ᵥ (s • x) = b v
        calc v ⬝ᵥ (s • x) = s * (v ⬝ᵥ x) := dotV_smul_right v s x
          _ = s * (x ⬝ᵥ v) := by rw [dotV_comm]
          _ = b v := by
                rw [hs]
                exact div_mul_cancel₀ _ (ne_of_gt hxv)
      · -- strict at the other `w`
        intro w hw hwv
        have hscale := p22w10_x_scale_lt hne0 hthetapos htheta hv hw hwv.symm hx
        show w ⬝ᵥ (s • x) < b w
        calc w ⬝ᵥ (s • x) = s * (w ⬝ᵥ x) := dotV_smul_right w s x
          _ = (((‖v‖ * Real.cos (theta v)) / (x ⬝ᵥ v)) • x) ⬝ᵥ w := by
                rw [hs, dotV_smul_left, dotV_comm x w]
          _ < ‖w‖ * Real.cos (theta w) := hscale
          _ = b w := rfl
    · exact one_div_pos.mpr hspos
  exact ⟨b, f, h, P, fun v _ => rfl, rfl, hbpos, hpoly, hbdd, h0int, hbij,
    (fun v _ => rfl), (fun v _ => rfl), hrcone, hcos⟩


/-- HOL `LMFUN_LE_1` (counting_spheres.hl:6155). -/
theorem LMFUN_LE_1 (h : ℝ) (hh : 1 ≤ h) : lmfun h ≤ 1 := by
  have h01 : (0 : ℝ) < h0 - 1 := by norm_num [h0]
  unfold lmfun
  split
  · next hle =>
    rw [div_le_iff₀ h01]
    linarith
  · linarith

/-- HOL `FACET_FINITE` (counting_spheres.hl:6294). Filled: a facet of a
polyhedron is itself a polyhedron, whose facets are finite. -/
theorem FACET_FINITE (p f : Set V3) (hp : polyhedron p) (hf : FacetOf f p) :
    ({e : Set V3 | FacetOf e f}).Finite := by
  have hfp : polyhedron f := FACE_OF_POLYHEDRON_POLYHEDRON hp hf.1
  exact FINITE_POLYHEDRON_FACETS hfp

/-- HOL `BIJ_SUM` (counting_spheres.hl:6308). Filled: the image of `A`'s
finset under the `BijOn` map is `B`'s finset (`Finset.sum_image` needs the
`InjOn` in finset form).

Named `_p22` (2026-11-06, lane `pa22-10-chain`): PA22 now imports
`PackingAuto3`, which already declares a (different, `Finset`-based)
non-private `Kepler.Text.BIJ_SUM` (PackingAuto3:476); a same-named `private`
declaration is rejected by Lean.  This helper has no consumers, so the rename
is local to this file. -/
private theorem BIJ_SUM_p22 {a i : Type*} [DecidableEq a] [DecidableEq i] {A : Set a} {B : Set i}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (f : i → ℝ) (ab : a → i) (h : Set.BijOn ab A B) (hA : A.Finite) (hB : B.Finite) :
    (∑ x ∈ hA.toFinset, f (ab x)) = (∑ y ∈ hB.toFinset, f y) := by
  have himg : hA.toFinset.image ab = hB.toFinset := by
    ext y
    simp only [Finset.mem_image, hA.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hB.mem_toFinset.mpr (h.mapsTo hx)
    · intro hy
      obtain ⟨x, hx, hex⟩ := h.surjOn (hB.mem_toFinset.mp hy)
      exact ⟨x, hx, hex⟩
  have hinjfin : Set.InjOn ab (hA.toFinset : Set a) := fun x hx y hy he =>
    h.injOn (hA.mem_toFinset.mp hx) (hA.mem_toFinset.mp hy) he
  rw [← Finset.sum_image hinjfin, himg]

/-- HOL `CARD_AT_LEAST3` (counting_spheres.hl:6318). -/
theorem CARD_AT_LEAST3 {α : Type*} [DecidableEq α] (x y z : α) (A : Set α)
    (hf : A.Finite) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hxy : x ≠ y)
    (hyz : y ≠ z) (hxz : x ≠ z) : 3 ≤ A.ncard := by
  have hsub : ({x, y, z} : Set α) ⊆ A := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have h3 : ({x, y, z} : Set α).ncard = 3 := by
    simp [Set.mem_insert_iff, Set.mem_singleton_iff, hxy, hyz, hxz]
  have hle : ({x, y, z} : Set α).ncard ≤ A.ncard := Set.ncard_le_ncard hsub hf
  rw [h3] at hle
  exact hle

private def p22w3_dot (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun := fun v => a ⬝ᵥ v
  map_add' := fun x y => dotV_add_right a x y
  map_smul' := fun c x => dotV_smul_right a c x

private theorem p22w3_exists_ker_vec (V : Submodule ℝ V3) (a : V3)
    (hV : 2 ≤ Module.finrank ℝ V) :
    ∃ u ∈ V, u ≠ 0 ∧ a ⬝ᵥ u = 0 := by
  classical
  let φ : V →ₗ[ℝ] ℝ := (p22w3_dot a).comp V.subtype
  by_cases hφ : φ = 0
  · have hpos : 0 < Module.finrank ℝ V := by omega
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    refine ⟨(u : V3), (u : V).2, ?_, ?_⟩
    · intro h
      exact hu (Subtype.coe_injective h)
    · have h1 : φ u = 0 := by rw [hφ]; rfl
      exact h1
  · have hker : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hle : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ ℝ :=
              Submodule.finrank_le _
          _ = 1 := Module.finrank_self ℝ
      omega
    obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
    refine ⟨(u : V3), (u : V).2, ?_, ?_⟩
    · intro h
      exact hu (Subtype.coe_injective (Subtype.coe_injective h))
    · have h1 : φ u = 0 := LinearMap.mem_ker.mp u.2
      exact h1

private theorem p22w3_minrep_card_ge_three {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hb : Bornology.IsBounded s) (hdim : 1 < affDim s) :
    3 ≤ F.ncard := by
  classical
  have hsne : s ≠ ∅ := by
    intro h
    rw [h, affDim_empty] at hdim
    norm_num at hdim
  have hV2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ s) := by
    have h1 : (1 : ℤ) < (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) := by
      simpa only [affDim, if_neg hsne] using hdim
    omega
  by_contra hcon
  have hle : F.ncard ≤ 2 := by omega
  have hex : ∃ u ∈ vectorSpan ℝ s, u ≠ 0 ∧ ∀ h ∈ F, a h ⬝ᵥ u ≤ 0 := by
    have hc : F.ncard = 0 ∨ F.ncard = 1 ∨ F.ncard = 2 := by omega
    rcases hc with h0 | hcard1 | hcard2
    · have hF0 : F = ∅ := (Set.ncard_eq_zero hF).1 h0
      have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ s) := by omega
      obtain ⟨u, hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      refine ⟨(u : V3), u.2, ?_, ?_⟩
      · intro hh; exact hu (Subtype.ext hh)
      · intro h hh
        rw [hF0] at hh
        exact absurd hh (Set.notMem_empty h)
    · obtain ⟨hh1, rfl⟩ := Set.ncard_eq_one.1 hcard1
      obtain ⟨u, huV, hune, hk⟩ := p22w3_exists_ker_vec (vectorSpan ℝ s) (a hh1) hV2
      refine ⟨u, huV, hune, ?_⟩
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh, hk]
    · obtain ⟨hh1, hh2, h12, rfl⟩ := Set.ncard_eq_two.1 hcard2
      obtain ⟨u, huV, hune, hk1⟩ := p22w3_exists_ker_vec (vectorSpan ℝ s) (a hh1) hV2
      by_cases hk2 : a hh2 ⬝ᵥ u ≤ 0
      · refine ⟨u, huV, hune, ?_⟩
        intro h hh
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
        rcases hh with heq | heq
        · rw [heq, hk1]
        · rw [heq]
          exact hk2
      · push_neg at hk2
        refine ⟨-u, Submodule.neg_mem _ huV, ?_, ?_⟩
        · intro hh
          exact hune (by simpa using hh)
        · intro h hh
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
          rcases hh with heq | heq
          · rw [heq]
            have hneg : (a hh1).ofLp ⬝ᵥ (-u).ofLp = -((a hh1).ofLp ⬝ᵥ u.ofLp) := by
              change (p22w3_dot (a hh1)) (-u) = -((p22w3_dot (a hh1)) u)
              rw [map_neg]
            rw [hneg, hk1]
            norm_num
          · rw [heq]
            have hneg : (a hh2).ofLp ⬝ᵥ (-u).ofLp = -((a hh2).ofLp ⬝ᵥ u.ofLp) := by
              change (p22w3_dot (a hh2)) (-u) = -((p22w3_dot (a hh2)) u)
              rw [map_neg]
            rw [hneg]
            nlinarith
  obtain ⟨u, huV, hune, hle0⟩ := hex
  obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.2 hsne
  have hx0aff : x0 ∈ (affineSpan ℝ s : Set V3) := subset_affineSpan ℝ s hx0
  have hdir : u ∈ (affineSpan ℝ s).direction := by
    rw [direction_affineSpan]
    exact huV
  have hray : ∀ t : ℝ, 0 ≤ t → x0 + t • u ∈ s := by
    intro t ht
    rw [hs]
    refine ⟨?_, ?_⟩
    · have hv : (t • u) +ᵥ x0 = x0 + t • u := by rw [vadd_eq_add]; module
      rw [← hv]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir) hx0aff
    · refine Set.mem_sInter.2 fun h hh => ?_
      have hx0F : x0 ∈ ⋂₀ F := by
        rw [hs] at hx0; exact hx0.2
      have hx0h : x0 ∈ h := Set.mem_sInter.1 hx0F h hh
      rw [(hFprop h hh).2, Set.mem_setOf_eq] at hx0h ⊢
      have hlin : (a h).ofLp ⬝ᵥ (x0 + t • u).ofLp
          = (a h).ofLp ⬝ᵥ x0.ofLp + t * ((a h).ofLp ⬝ᵥ u.ofLp) := by
        rw [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hlin]
      have h1 : (a h).ofLp ⬝ᵥ u.ofLp ≤ 0 := hle0 h hh
      nlinarith
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hb
  have hnorm : 0 < ‖u‖ := norm_pos_iff.2 hune
  obtain ⟨t, ht⟩ := exists_gt (max (C / ‖u‖) 0)
  have ht0 : 0 ≤ t := le_of_lt (lt_of_le_of_lt (le_max_right _ _) ht)
  have htc : C / ‖u‖ < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hd := hC (hray t ht0) hx0
  rw [dist_eq_norm] at hd
  have hsub : x0 + t • u - x0 = t • u := by rw [add_sub_cancel_left]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hd
  have hkey : C < t * ‖u‖ := by
    have h2 := mul_lt_mul_of_pos_right htc hnorm
    rwa [div_mul_cancel₀ C (ne_of_gt hnorm)] at h2
  linarith

private theorem p22w3_slice_injOn {s : Set V3} {F : Set (Set V3)}
    (a : Set V3 → V3) (b : Set V3 → ℝ) (hF : F.Finite)
    (hs : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ F)
    (hFprop : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h})
    (hmin : ∀ F', F' ⊂ F → s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ F')
    (hsne : s ≠ ∅) :
    ∀ h1 ∈ F, ∀ h2 ∈ F,
      s ∩ {x : V3 | a h1 ⬝ᵥ x = b h1} = s ∩ {x : V3 | a h2 ⬝ᵥ x = b h2} →
      h1 = h2 := by
  classical
  intro h1 hh1 h2 hh2 hslice
  by_contra hne
  set c : Set V3 := s ∩ {x : V3 | a h1 ⬝ᵥ x = b h1} with hcdef
  set c2 : Set V3 := s ∩ {x : V3 | a h2 ⬝ᵥ x = b h2} with hc2def
  have hc2eq : c2 = c := hslice.symm
  have hfac1 : FacetOf c s := by
    rw [hcdef]
    exact (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin _).2 ⟨h1, hh1, rfl⟩
  have hfac2 : FacetOf c2 s := by
    rw [hc2def]
    exact (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop hmin _).2 ⟨h2, hh2, rfl⟩
  have hcsub : c ⊆ s := hfac1.1.1
  have hcne : c ≠ ∅ := hfac1.2.1
  have hcs : c ≠ s := by
    intro heq
    have hdim := hfac1.2.2
    rw [heq] at hdim
    omega
  obtain ⟨x0, hx0c⟩ := Set.nonempty_iff_ne_empty.2 hcne
  have hx0 : x0 ∈ s := hcsub hx0c
  have hx0a1 : a h1 ⬝ᵥ x0 = b h1 := hx0c.2
  have hx0c2 : x0 ∈ c2 := by rw [hc2eq]; exact hx0c
  have hx0a2 : a h2 ⬝ᵥ x0 = b h2 := hx0c2.2
  set V : Submodule ℝ V3 := vectorSpan ℝ s with hVdef
  set C : Submodule ℝ V3 := vectorSpan ℝ c with hCdef
  have hCV : C ≤ V := vectorSpan_mono ℝ hcsub
  set φ1 : V3 →ₗ[ℝ] ℝ := p22w3_dot (a h1) with hφ1def
  set φ2 : V3 →ₗ[ℝ] ℝ := p22w3_dot (a h2) with hφ2def
  have hCker1 : C ≤ LinearMap.ker φ1 := by
    rw [hCdef, vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    change p -ᵥ q ∈ LinearMap.ker φ1
    rw [vsub_eq_sub, LinearMap.mem_ker]
    change a h1 ⬝ᵥ (p - q) = 0
    rw [dotV_sub_right, hp.2, hq.2, sub_self]
  have hCker2 : C ≤ LinearMap.ker φ2 := by
    have hcc2 : C = vectorSpan ℝ c2 := by rw [hCdef, hc2eq]
    rw [hcc2, vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    change p -ᵥ q ∈ LinearMap.ker φ2
    rw [vsub_eq_sub, LinearMap.mem_ker]
    change a h2 ⬝ᵥ (p - q) = 0
    rw [dotV_sub_right, hp.2, hq.2, sub_self]
  have hVker1 : ¬ (V ≤ LinearMap.ker φ1) := by
    intro hVk
    have hssub : s ⊆ {x : V3 | a h1 ⬝ᵥ x = b h1} := by
      intro x hx
      have hdiff : x - x0 ∈ V := by
        rw [hVdef]
        have hxv : x -ᵥ x0 ∈ vectorSpan ℝ s := by
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hx) (subset_affineSpan ℝ s hx0)
        rwa [vsub_eq_sub] at hxv
      have hz : a h1 ⬝ᵥ (x - x0) = 0 := LinearMap.mem_ker.1 (hVk hdiff)
      rw [Set.mem_setOf_eq]
      rw [dotV_sub_right] at hz
      linarith
    have hceq : c = s := by
      rw [hcdef]
      exact Set.inter_eq_left.2 hssub
    exact hcs hceq
  have hVker2 : ¬ (V ≤ LinearMap.ker φ2) := by
    intro hVk
    have hssub : s ⊆ {x : V3 | a h2 ⬝ᵥ x = b h2} := by
      intro x hx
      have hdiff : x - x0 ∈ V := by
        rw [hVdef]
        have hxv : x -ᵥ x0 ∈ vectorSpan ℝ s := by
          rw [← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hx) (subset_affineSpan ℝ s hx0)
        rwa [vsub_eq_sub] at hxv
      have hz : a h2 ⬝ᵥ (x - x0) = 0 := LinearMap.mem_ker.1 (hVk hdiff)
      rw [Set.mem_setOf_eq]
      rw [dotV_sub_right] at hz
      linarith
    have hceq : c2 = s := by
      rw [hc2def]
      exact Set.inter_eq_left.2 hssub
    exact hcs (hc2eq.symm.trans hceq)
  have hfinC : Module.finrank ℝ C = Module.finrank ℝ V - 1 := by
    have hdimc : affDim c = affDim s - 1 := hfac1.2.2
    have h1 : affDim c = (Module.finrank ℝ (vectorSpan ℝ c) : ℤ) := by
      simp only [affDim, if_neg hcne]
    have h2 : affDim s = (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) := by
      simp only [affDim, if_neg hsne]
    rw [h1, h2] at hdimc
    rw [hCdef, hVdef]
    omega
  have hfinVK1 : Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ1) = Module.finrank ℝ V - 1 := by
    have hle : V ⊓ LinearMap.ker φ1 ≤ V := inf_le_left
    have hne' : V ⊓ LinearMap.ker φ1 ≠ V := by
      intro heq
      apply hVker1
      rw [← heq]
      exact inf_le_right
    have hfinle : Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ1) ≤ Module.finrank ℝ V :=
      Submodule.finrank_mono (inf_le_left : V ⊓ LinearMap.ker φ1 ≤ V)
    have hlt : Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ1) < Module.finrank ℝ V := by
      rcases lt_or_eq_of_le hfinle with h | h
      · exact h
      · exfalso
        exact hne' (Submodule.eq_of_le_of_finrank_le hle (le_of_eq h.symm))
    have hge : Module.finrank ℝ V - 1 ≤ Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ1) := by
      rw [← hfinC]
      exact Submodule.finrank_mono (le_inf hCV hCker1)
    omega
  have hfinVK2 : Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ2) = Module.finrank ℝ V - 1 := by
    have hle : V ⊓ LinearMap.ker φ2 ≤ V := inf_le_left
    have hne' : V ⊓ LinearMap.ker φ2 ≠ V := by
      intro heq
      apply hVker2
      rw [← heq]
      exact inf_le_right
    have hfinle : Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ2) ≤ Module.finrank ℝ V :=
      Submodule.finrank_mono (inf_le_left : V ⊓ LinearMap.ker φ2 ≤ V)
    have hlt : Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ2) < Module.finrank ℝ V := by
      rcases lt_or_eq_of_le hfinle with h | h
      · exact h
      · exfalso
        exact hne' (Submodule.eq_of_le_of_finrank_le hle (le_of_eq h.symm))
    have hge : Module.finrank ℝ V - 1 ≤ Module.finrank ℝ ↥(V ⊓ LinearMap.ker φ2) := by
      rw [← hfinC]
      exact Submodule.finrank_mono (le_inf hCV hCker2)
    omega
  have hCeq1 : C = V ⊓ LinearMap.ker φ1 :=
    Submodule.eq_of_le_of_finrank_le (le_inf hCV hCker1) (by rw [hfinVK1, hfinC])
  have hCeq2 : C = V ⊓ LinearMap.ker φ2 :=
    Submodule.eq_of_le_of_finrank_le (le_inf hCV hCker2) (by rw [hfinVK2, hfinC])
  obtain ⟨w, hwV, hwne⟩ : ∃ w ∈ V, φ1 w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hVker1 (fun v hv => LinearMap.mem_ker.2 (hcon v hv))
  have hprop : ∀ v ∈ V, φ2 v = (φ2 w / φ1 w) * φ1 v := by
    intro v hv
    have hmem : v - (φ1 v / φ1 w) • w ∈ LinearMap.ker φ1 := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hwne, sub_self]
    have hmem2 : v - (φ1 v / φ1 w) • w ∈ LinearMap.ker φ2 := by
      have hVmem : v - (φ1 v / φ1 w) • w ∈ V :=
        Submodule.sub_mem (p := V) hv (Submodule.smul_mem (p := V) _ hwV)
      have hmemC : v - (φ1 v / φ1 w) • w ∈ C := by
        rw [hCeq1]
        exact ⟨hVmem, hmem⟩
      rw [hCeq2] at hmemC
      exact hmemC.2
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hmem2
    have h1 : φ2 v = (φ1 v / φ1 w) * φ2 w := by linarith
    rw [h1, div_mul_eq_mul_div, div_mul_eq_mul_div]
    ring_nf
  have hlamne : φ2 w / φ1 w ≠ 0 := by
    intro h0
    have hzw : φ2 w = 0 := by
      rw [← div_mul_cancel₀ (φ2 w) hwne, h0, zero_mul]
    apply hVker2
    intro v hv
    rw [LinearMap.mem_ker, hprop v hv, h0, zero_mul]
  have hy : ∃ y ∈ s, a h1 ⬝ᵥ y < b h1 := by
    have hssub : c ⊂ s := Set.ssubset_iff_subset_ne.2 ⟨hcsub, hcs⟩
    obtain ⟨-, y, hys, hyc⟩ := Set.ssubset_iff_exists.1 hssub
    refine ⟨y, hys, ?_⟩
    have hle : a h1 ⬝ᵥ y ≤ b h1 := by
      have hyF : y ∈ ⋂₀ F := by rw [hs] at hys; exact hys.2
      have hyh : y ∈ h1 := Set.mem_sInter.1 hyF h1 hh1
      rw [(hFprop h1 hh1).2, Set.mem_setOf_eq] at hyh
      exact hyh
    have hne' : a h1 ⬝ᵥ y ≠ b h1 := by
      intro heq
      exact hyc ⟨hys, heq⟩
    exact lt_of_le_of_ne hle hne'
  obtain ⟨y, hys, hylt⟩ := hy
  have hyL1 : φ1 (y - x0) = a h1 ⬝ᵥ y - b h1 := by
    change a h1 ⬝ᵥ (y - x0) = a h1 ⬝ᵥ y - b h1
    rw [dotV_sub_right, hx0a1]
  have hyV : y - x0 ∈ V := by
    rw [hVdef]
    have hyv : y -ᵥ x0 ∈ vectorSpan ℝ s := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ s hys) (subset_affineSpan ℝ s hx0)
    rwa [vsub_eq_sub] at hyv
  have hyL2 : φ2 (y - x0) = a h2 ⬝ᵥ y - b h2 := by
    change a h2 ⬝ᵥ (y - x0) = a h2 ⬝ᵥ y - b h2
    rw [dotV_sub_right, hx0a2]
  have hL2nonpos : φ2 (y - x0) ≤ 0 := by
    have hle : a h2 ⬝ᵥ y ≤ b h2 := by
      have hyF : y ∈ ⋂₀ F := by rw [hs] at hys; exact hys.2
      have hyh : y ∈ h2 := Set.mem_sInter.1 hyF h2 hh2
      rw [(hFprop h2 hh2).2, Set.mem_setOf_eq] at hyh
      exact hyh
    rw [hyL2]
    linarith
  have hlampo : 0 < φ2 w / φ1 w := by
    have hL1neg : φ1 (y - x0) < 0 := by rw [hyL1]; linarith
    have hp := hprop (y - x0) hyV
    rw [hp] at hL2nonpos
    rcases le_or_gt 0 (φ2 w / φ1 w) with h | h
    · exact lt_of_le_of_ne h (Ne.symm hlamne)
    · exfalso
      have h3 : 0 < (φ2 w / φ1 w) * φ1 (y - x0) := mul_pos_of_neg_of_neg h hL1neg
      linarith
  have hAgree : ∀ x ∈ (affineSpan ℝ s : Set V3),
      a h1 ⬝ᵥ x ≤ b h1 ↔ a h2 ⬝ᵥ x ≤ b h2 := by
    intro x hx
    have hxV : x - x0 ∈ V := by
      rw [hVdef]
      have hxv : x -ᵥ x0 ∈ vectorSpan ℝ s := by
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ s hx0)
      rwa [vsub_eq_sub] at hxv
    have hp := hprop (x - x0) hxV
    have e1 : φ1 (x - x0) = a h1 ⬝ᵥ x - b h1 := by
      change a h1 ⬝ᵥ (x - x0) = a h1 ⬝ᵥ x - b h1
      rw [dotV_sub_right, hx0a1]
    have e2 : φ2 (x - x0) = a h2 ⬝ᵥ x - b h2 := by
      change a h2 ⬝ᵥ (x - x0) = a h2 ⬝ᵥ x - b h2
      rw [dotV_sub_right, hx0a2]
    constructor
    · intro hle
      have hL1 : a h1 ⬝ᵥ x - b h1 ≤ 0 := by linarith
      have h2le : φ2 (x - x0) ≤ 0 := by
        rw [hp, e1]
        exact mul_nonpos_of_nonneg_of_nonpos hlampo.le hL1
      have : a h2 ⬝ᵥ x - b h2 ≤ 0 := by rw [← e2]; exact h2le
      linarith
    · intro hle
      have hL2 : a h2 ⬝ᵥ x - b h2 ≤ 0 := by linarith
      have h2le : φ2 (x - x0) ≤ 0 := by rw [e2]; exact hL2
      rw [hp, e1] at h2le
      by_contra hcon
      push_neg at hcon
      have : 0 < (φ2 w / φ1 w) * (a h1 ⬝ᵥ x - b h1) := mul_pos hlampo (by linarith)
      linarith
  have hsd : F \ {h1} ⊂ F := by
    refine Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset, ?_⟩
    intro heq
    have hmem : h1 ∈ F \ {h1} := by rw [heq]; exact hh1
    exact absurd hmem.2 (by simp)
  have hbig := hmin _ hsd
  have heqbig : (affineSpan ℝ s : Set V3) ∩ ⋂₀ (F \ {h1}) = s := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rw [hs]
      refine ⟨hx.1, ?_⟩
      refine Set.mem_sInter.2 fun h hh => ?_
      by_cases hhh : h = h1
      · have h2mem : h2 ∈ F \ {h1} := ⟨hh2, by simpa using fun h : h2 = h1 => hne h.symm⟩
        have hxh2 : x ∈ h2 := Set.mem_sInter.1 hx.2 h2 h2mem
        have h2le : a h2 ⬝ᵥ x ≤ b h2 := by
          rw [(hFprop h2 hh2).2, Set.mem_setOf_eq] at hxh2
          exact hxh2
        have h1le : a h1 ⬝ᵥ x ≤ b h1 := (hAgree x hx.1).2 h2le
        rw [hhh, (hFprop h1 hh1).2, Set.mem_setOf_eq]
        exact h1le
      · exact Set.mem_sInter.1 hx.2 h ⟨hh, by simpa [hhh]⟩
    · intro x hx
      refine ⟨subset_affineSpan ℝ s hx, ?_⟩
      refine Set.mem_sInter.2 fun h hh => ?_
      have hxmem : x ∈ ⋂₀ F := by rw [hs] at hx; exact hx.2
      exact Set.mem_sInter.1 hxmem h hh.1
  exact hbig.2 (le_of_eq heqbig)

/-- HOL `polyhedron_3_facets` (counting_spheres.hl:6345). GIANT. -/
theorem polyhedron_3_facets (p : Set V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (hdim : 1 < affDim p) :
    ({c : Set V3 | FacetOf c p}).Finite ∧ 3 ≤ ({c : Set V3 | FacetOf c p}).ncard := by
  classical
  refine ⟨FINITE_POLYHEDRON_FACETS hp, ?_⟩
  obtain ⟨F, hF, hs, hFprop, hmin⟩ := POLYHEDRON_INTER_AFFINE_MINIMAL.1 hp
  have hex : ∀ h : Set V3, ∃ a : V3, ∃ bb : ℝ,
      h ∈ F → a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ bb} := by
    intro h
    by_cases hh : h ∈ F
    · obtain ⟨a, bb, ha, hb'⟩ := hFprop h hh
      exact ⟨a, bb, fun _ => ⟨ha, hb'⟩⟩
    · exact ⟨0, 0, fun hf => absurd hf hh⟩
  choose a b hab using hex
  have hFprop' : ∀ h ∈ F, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h} :=
    fun h hh => hab h hh
  have hsne : p ≠ ∅ := by
    intro h
    rw [h, affDim_empty] at hdim
    norm_num at hdim
  have hcardF : 3 ≤ F.ncard :=
    p22w3_minrep_card_ge_three a b hF hs hFprop' hb hdim
  set g : Set V3 → Set V3 := fun h => p ∩ {x : V3 | a h ⬝ᵥ x = b h} with hg
  have hmemg : ∀ h ∈ F, g h ∈ {c : Set V3 | FacetOf c p} := by
    intro h hh
    rw [hg]
    exact (FACET_OF_POLYHEDRON_EXPLICIT a b hF hs hFprop' hmin _).2 ⟨h, hh, rfl⟩
  have hinj : Set.InjOn g F := by
    intro h1 hh1 h2 hh2 heq
    exact p22w3_slice_injOn a b hF hs hFprop' hmin hsne h1 hh1 h2 hh2 heq
  have hle : F.ncard ≤ ({c : Set V3 | FacetOf c p}).ncard :=
    Set.ncard_le_ncard_of_injOn g hmemg hinj (FINITE_POLYHEDRON_FACETS hp)
  omega

/-- HOL `facet_3_facets` (counting_spheres.hl:6466). GIANT. -/
theorem facet_3_facets (p f : Set V3) (hp : polyhedron p)
    (hb : Bornology.IsBounded p) (hi : (0 : V3) ∈ interior p) (hf : FacetOf f p) :
    ({e : Set V3 | FacetOf e f}).Finite ∧ 3 ≤ ({e : Set V3 | FacetOf e f}).ncard := by
  refine polyhedron_3_facets f ?_ ?_ ?_
  · exact FACE_OF_POLYHEDRON_POLYHEDRON hp hf.1
  · exact hb.subset hf.1.1
  · rw [FACET_AFF_DIM_2 p f hp hi hf]
    norm_num

/-! ### YSSKQOY_VECTOR 支撑件（ACS + MVT 直接证法）

`YSSKQOY_VECTOR` 的核心是两变量三角不等式
`acs(a/4) + acs(b/4) - π/3 ≤ arccos((a²+b²-4)/(2ab))`（`2 ≤ a,b ≤ 2.52`）。
证法：固定 `b`，令 `F(a,b) = acs(a/4) + acs(b/4) - π/3 - arccos((a²+b²-4)/(2ab))`；
证明 `F` 对 `a` 单调不增（`antitoneOn_of_deriv_nonpos`），且 `F(2,b) = 0`。
导数非正的代数核：`(a²-b²+4)√(16-a²) ≤ a√(4a²b²-(a²+b²-4)²)`，平方后即
`16(b-2)(b+2)(2a²-b²+4) ≥ 0`（在盒上三因子皆非负）。 -/

private noncomputable def yssF (x b : ℝ) : ℝ :=
  acs (x / 4) + (acs (b / 4) - Real.pi / 3) - Real.arccos ((x ^ 2 + b ^ 2 - 4) / (2 * x * b))

private lemma yssF_two {b : ℝ} (hb : 2 ≤ b) : yssF 2 b = 0 := by
  unfold yssF
  have hd : ((2 : ℝ) ^ 2 + b ^ 2 - 4) / (2 * 2 * b) = b / 4 := by
    field_simp
    ring
  have h1 : acs ((2 : ℝ) / 4) = Real.pi / 3 := by
    rw [show (2 : ℝ) / 4 = 1 / 2 from by norm_num, acs, ← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hd, h1, acs]
  ring

private lemma yssF_hasDerivAt {b x : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52) (hx : 2 ≤ x) (hx' : x ≤ 2.52) :
    HasDerivAt (fun x => yssF x b)
      (-(1 / Real.sqrt (16 - x ^ 2)) +
        (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) *
          (1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2))) x := by
  have hx0 : (0:ℝ) < x := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have hxa : HasDerivAt (fun y : ℝ => y / 4) (1/4) x := by
    simpa using (hasDerivAt_id x).div_const 4
  have hne1 : x/4 ≠ -1 := by intro h; nlinarith
  have hne2 : x/4 ≠ 1 := by intro h; nlinarith
  have hacs1 : HasDerivAt (fun y : ℝ => acs (y/4)) (-(1/Real.sqrt (16 - x^2))) x := by
    have hbase : HasDerivAt Real.arccos (-(1/Real.sqrt (1 - (x/4)^2))) (x/4) :=
      Real.hasDerivAt_arccos hne1 hne2
    have hcomp := HasDerivAt.comp x (h := fun y : ℝ => y/4) (h₂ := Real.arccos) hbase hxa
    have hval : -(1 / Real.sqrt (1 - (x/4)^2)) * (1/4) = -(1/Real.sqrt (16 - x^2)) := by
      have hs : Real.sqrt (1 - (x/4)^2) = Real.sqrt (16 - x^2)/4 := by
        rw [show (1:ℝ) - (x/4)^2 = (16 - x^2)/16 by ring]
        rw [Real.sqrt_div (by nlinarith : (0:ℝ) ≤ 16 - x^2) 16]
        norm_num
      rw [hs]
      field_simp
    rw [← hval]
    exact hcomp
  have hden0 : (2 * x * b) ≠ 0 := by positivity
  have hd : HasDerivAt (fun y : ℝ => (y ^ 2 + b ^ 2 - 4) / (2 * y * b))
      ((x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b)) x := by
    have hnum : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2 - 4) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_add (b^2 - 4)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hden : HasDerivAt (fun y : ℝ => 2 * y * b) (2 * b) x := by
      have h := ((hasDerivAt_id x).const_mul (2:ℝ)).mul_const b
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hdiv := hnum.div hden hden0
    have hval : (2 * x * (2 * x * b) - (x ^ 2 + b ^ 2 - 4) * (2 * b)) / (2 * x * b)^2
        = (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) := by
      field_simp
      ring
    rw [← hval]
    exact hdiv
  have hd1 : ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hden0] at h
    nlinarith [sq_nonneg (x - b)]
  have hd1' : ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ≠ -1 := by
    intro h
    rw [div_eq_iff hden0] at h
    nlinarith [sq_nonneg (x + b)]
  have hcompd : HasDerivAt (fun y : ℝ => Real.arccos ((y ^ 2 + b ^ 2 - 4) / (2 * y * b)))
      (-(1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2)) *
        ((x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b))) x := by
    have hbase : HasDerivAt Real.arccos
        (-(1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2)))
        ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) := Real.hasDerivAt_arccos hd1' hd1
    exact HasDerivAt.comp (x := x) (h := fun y : ℝ => (y ^ 2 + b ^ 2 - 4) / (2 * y * b))
      (h₂ := Real.arccos) hbase hd
  have hconst : HasDerivAt (fun _ : ℝ => acs (b/4) - Real.pi/3) 0 x := hasDerivAt_const _ _
  have hcomb := (hacs1.add hconst).sub hcompd
  have hval2 : (-(1/Real.sqrt (16 - x^2)) + 0) - (-(1/Real.sqrt (1 - ((x^2+b^2-4)/(2*x*b))^2)) *
      ((x^2-b^2+4)/(2*x^2*b)))
      = -(1/Real.sqrt (16 - x^2)) + (x^2-b^2+4)/(2*x^2*b) *
          (1/Real.sqrt (1 - ((x^2+b^2-4)/(2*x*b))^2)) := by ring
  rw [hval2] at hcomb
  exact hcomb

private lemma yssF_deriv_nonpos {b x : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52) (hx : 2 < x) (hx' : x < 2.52) :
    -(1 / Real.sqrt (16 - x ^ 2)) +
      (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) *
        (1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2)) ≤ 0 := by
  have hx0 : (0:ℝ) < x := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  set Q : ℝ := x^2 + b^2 - 4 with hQ
  set d : ℝ := Q / (2*x*b) with hd
  have hlt1 : d < 1 := by
    rw [hd, div_lt_one (by positivity)]
    rw [hQ]; nlinarith [sq_nonneg (x - b)]
  have hgt1 : -1 < d := by
    rw [hd, lt_div_iff₀ (by positivity)]
    rw [hQ]; nlinarith [sq_nonneg (x + b)]
  have h1md : 0 < 1 - d^2 := by nlinarith
  have hS1 : 0 < Real.sqrt (16 - x^2) := Real.sqrt_pos.2 (by nlinarith)
  have h22 : 0 < 2*x*b := by positivity
  have hrad : 0 < 4*x^2*b^2 - Q^2 := by
    have hfac : 4*x^2*b^2 - Q^2 = ((x+b)^2 - 4) * (4 - (x-b)^2) := by rw [hQ]; ring
    rw [hfac]
    have h1 : 0 < (x+b)^2 - 4 := by nlinarith
    have h2 : 0 < 4 - (x-b)^2 := by nlinarith [sq_nonneg (x-b)]
    exact mul_pos h1 h2
  have hS2eq : Real.sqrt (1 - d^2) = Real.sqrt (4*x^2*b^2 - Q^2) / (2*x*b) := by
    rw [hd, show 1 - (Q/(2*x*b))^2 = (4*x^2*b^2 - Q^2)/(2*x*b)^2 by field_simp; ring]
    rw [Real.sqrt_div (by linarith : (0:ℝ) ≤ 4*x^2*b^2 - Q^2) ((2*x*b)^2)]
    rw [Real.sqrt_sq (le_of_lt h22)]
  have hkey : (x^2 - b^2 + 4) * Real.sqrt (16 - x^2) ≤ x * Real.sqrt (4*x^2*b^2 - Q^2) := by
    have hL0 : 0 ≤ (x^2 - b^2 + 4) * Real.sqrt (16 - x^2) :=
      mul_nonneg (by nlinarith) (Real.sqrt_nonneg _)
    have hR0 : 0 ≤ x * Real.sqrt (4*x^2*b^2 - Q^2) :=
      mul_nonneg (le_of_lt hx0) (Real.sqrt_nonneg _)
    have hsq : ((x^2 - b^2 + 4) * Real.sqrt (16 - x^2))^2 ≤ (x * Real.sqrt (4*x^2*b^2 - Q^2))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith : (0:ℝ) ≤ 16 - x^2),
          Real.sq_sqrt (le_of_lt hrad)]
      have hD : 16*(b-2)*(b+2)*(2*x^2 - b^2 + 4) = x^2*(4*x^2*b^2 - Q^2) - (x^2-b^2+4)^2*(16-x^2) := by
        rw [hQ]; ring
      have hD0 : 0 ≤ 16*(b-2)*(b+2)*(2*x^2-b^2+4) := by
        have h1 : 0 ≤ b-2 := by linarith
        have h2 : 0 ≤ b+2 := by linarith
        have h3 : 0 ≤ 2*x^2 - b^2 + 4 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (mul_nonneg h1 h2)) h3]
      linarith
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hL0, abs_of_nonneg hR0] at h
  have hB : (x^2 - b^2 + 4) / (2*x^2*b) * (1/Real.sqrt (1-d^2))
      = (x^2 - b^2 + 4)/(x * Real.sqrt (4*x^2*b^2 - Q^2)) := by
    rw [hS2eq]
    field_simp
  rw [hB]
  have hfin : (x^2 - b^2 + 4)/(x * Real.sqrt (4*x^2*b^2 - Q^2)) ≤ 1/Real.sqrt (16 - x^2) := by
    rw [div_le_div_iff₀ (by positivity : 0 < x * Real.sqrt (4*x^2*b^2 - Q^2)) hS1]
    simpa using hkey
  linarith

private lemma yssF_antitone {b : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52) :
    AntitoneOn (fun x => yssF x b) (Set.Icc 2 2.52) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 2 2.52) ?_ ?_ ?_
  · intro x hx
    exact (yssF_hasDerivAt hb hb' hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (2:ℝ) 2.52 := by rwa [interior_Icc] at hx
    exact (yssF_hasDerivAt hb hb' (le_of_lt hx'.1) (le_of_lt hx'.2)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (2:ℝ) 2.52 := by rwa [interior_Icc] at hx
    rw [(yssF_hasDerivAt hb hb' (le_of_lt hx'.1) (le_of_lt hx'.2)).deriv]
    exact yssF_deriv_nonpos hb hb' hx'.1 hx'.2

private theorem yss_scalar {a b : ℝ} (ha : 2 ≤ a) (ha' : a ≤ 2.52) (hb : 2 ≤ b) (hb' : b ≤ 2.52) :
    acs (a/4) + acs (b/4) - Real.pi/3 ≤ Real.arccos ((a^2+b^2-4)/(2*a*b)) := by
  have hle : yssF a b ≤ yssF 2 b :=
    yssF_antitone hb hb' (show (2:ℝ) ∈ Set.Icc 2 2.52 by norm_num) ⟨ha, ha'⟩ ha
  have h2 : yssF 2 b = 0 := yssF_two hb
  have hle' : yssF a b ≤ 0 := by rw [← h2]; exact hle
  unfold yssF at hle'
  linarith

/-- HOL `YSSKQOY_VECTOR` (counting_spheres.hl:6490). GIANT (Ysskqoy bank). -/
theorem YSSKQOY_VECTOR (v w : V3) (theta : V3 → ℝ)
    (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus) (hvw : v ≠ w)
    (hd : 2 ≤ dist v w)
    (htheta : (fun v => acs (‖v‖ / 4) - Real.pi / 6) = theta) :
    theta v + theta w ≤ arcV 0 v w := by
  have hvn := (ckq_in_ball_annulus v).mp hv
  have hwn := (ckq_in_ball_annulus w).mp hw
  have hv2 : 2 ≤ ‖v‖ := hvn.1
  have hw2 : 2 ≤ ‖w‖ := hwn.1
  have hv52 : ‖v‖ ≤ 2.52 := by
    have h := hvn.2.1
    rw [h0] at h
    norm_num at h
    linarith
  have hw52 : ‖w‖ ≤ 2.52 := by
    have h := hwn.2.1
    rw [h0] at h
    norm_num at h
    linarith
  have hsc := yss_scalar hv2 hv52 hw2 hw52
  have harcV : arcV 0 v w = Real.arccos ((v ⬝ᵥ w) / (‖v‖ * ‖w‖)) := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right]
  have hdot : 2 * (v ⬝ᵥ w) = ‖v‖^2 + ‖w‖^2 - dist v w^2 := by
    have h := norm_sub_sq_real v w
    rw [inner_eq_dot] at h
    rw [dist_eq_norm]
    linarith
  have hden : 0 < ‖v‖ * ‖w‖ := by
    have h1 : 0 < ‖v‖ := by linarith
    have h2 : 0 < ‖w‖ := by linarith
    positivity
  have hfrac : (v ⬝ᵥ w) / (‖v‖ * ‖w‖) ≤ (‖v‖^2 + ‖w‖^2 - 4) / (2 * ‖v‖ * ‖w‖) := by
    rw [div_le_div_iff₀ hden (by positivity : 0 < 2 * ‖v‖ * ‖w‖)]
    have hd4 : (4:ℝ) ≤ dist v w ^ 2 := by nlinarith
    nlinarith [hdot]
  rw [← htheta]
  have hstep : Real.arccos ((‖v‖^2+‖w‖^2-4)/(2*‖v‖*‖w‖)) ≤ arcV 0 v w := by
    rw [harcV]
    exact Real.arccos_le_arccos hfrac
  linarith


/-! ### `_797` support kit (ACS_ARCLENGTH / arcVarc bridges)

HOL side: `ACS_ARCLENGTH` (trig1.hl:562) and `arcVarc` (trig1.hl:608).  Both
were absent from the whole tree (`LuneVolume.arcV` is the direct arccos
definition; `arcLengthICD` is the `atn2` form), so the two bridges below are
proved here as private lemmas.  The analytic core is the `atn2 ↔ arccos`
rendering: a verbatim private re-proof of `p38_atn2_arccos`
(LocalAuto38.lean:827 — private and outside the PA22 closure). -/

/-- Analytic core (private re-proof of `p38_atn2_arccos`,
LocalAuto38.lean:827): `π/2 + atn2 s (−t) = arccos (t / √(s²+t²))` on
`0 ≤ s`, `0 < s² + t²`. -/
private theorem p22w5_atn2_arccos {s t : ℝ} (hs : 0 ≤ s) (hr : 0 < s ^ 2 + t ^ 2) :
    Real.pi / 2 + atn2 s (-t) = Real.arccos (t / Real.sqrt (s * s + t * t)) := by
  have hr0 : 0 < s * s + t * t := by
    have h9 : s * s = s ^ 2 := by ring
    have h10 : t * t = t ^ 2 := by ring
    rw [h9, h10]
    exact hr
  have hr' : Real.sqrt (s * s + t * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr0)
  rw [atn2]
  split
  · next h =>
    -- branch `|−t| < s`: atn2 = arctan (−t/s)
    have hs1 : 0 < s := by
      rcases abs_lt.mp h with ⟨h1, h2⟩
      have h9 : -t = -1 * t := by ring
      linarith
    have hden : Real.sqrt (1 + (-(t / s)) ^ 2) = Real.sqrt (s * s + t * t) / s := by
      have he : 1 + (-(t / s)) ^ 2 = (s * s + t * t) / (s * s) := by
        field_simp
      rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
        Real.sqrt_mul_self (le_of_lt hs1)]
    have hcos : t / Real.sqrt (s * s + t * t)
        = Real.cos (Real.pi / 2 + Real.arctan (-(t / s))) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan,
        hden]
      field_simp [show s ≠ 0 from ne_of_gt hs1, hr']
      ring
    rw [hcos, show -t / s = -(t / s) from by ring]
    exact (Real.arccos_cos
      (x := Real.pi / 2 + Real.arctan (-(t / s)))
      (by linarith [Real.neg_pi_div_two_lt_arctan (-(t / s))])
      (by linarith [Real.arctan_lt_pi_div_two (-(t / s))])).symm
  · next h1 =>
    split
    · next h2 =>
      -- branch `0 < −t`: atn2 = π/2 − arctan (s/(−t))
      have hyt : t < 0 := by
        have h9 : -t = -1 * t := by ring
        linarith
      have ht0 : (t : ℝ) ≠ 0 := ne_of_lt hyt
      have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / -t := by
        have he : 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) := by
          rw [div_pow, show (-t) ^ 2 = t ^ 2 from by ring,
            eq_div_iff (mul_ne_zero ht0 ht0)]
          field_simp
          ring
        rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
          show (t * t) = t ^ 2 from by ring, Real.sqrt_sq_eq_abs, abs_of_neg hyt]
      have hcos : t / Real.sqrt (s * s + t * t)
          = Real.cos (Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))) := by
        have eA : Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))
            = Real.pi - Real.arctan (s / -t) := by ring
        rw [eA, Real.cos_pi_sub, Real.cos_arctan, hden]
        field_simp [ht0, hr']
      rw [hcos]
      have hA0 : 0 ≤ s / -t := div_nonneg hs (le_of_lt h2)
      exact (Real.arccos_cos
        (x := Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t)))
        (by linarith [Real.arctan_nonneg.mpr hA0, Real.arctan_lt_pi_div_two (s / -t),
          Real.pi_pos])
        (by linarith [Real.arctan_nonneg.mpr hA0, Real.arctan_lt_pi_div_two (s / -t),
          Real.pi_pos])).symm
    · next h3 =>
      split
      · next h4 =>
        -- branch `−t < 0`: atn2 = −π/2 − arctan (s/(−t))
        have hyt : 0 < t := by
          have h9 : -t = -1 * t := by ring
          linarith
        have ht0 : (t : ℝ) ≠ 0 := ne_of_gt hyt
        have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / t := by
          have he : 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) := by
            rw [div_pow, show (-t) ^ 2 = t ^ 2 from by ring,
              eq_div_iff (mul_ne_zero ht0 ht0)]
            field_simp
            ring
          rw [he, Real.sqrt_div (by positivity : (0:ℝ) ≤ s * s + t * t),
            show (t * t) = t ^ 2 from by ring, Real.sqrt_sq_eq_abs, abs_of_pos hyt]
        have hcos : t / Real.sqrt (s * s + t * t)
            = Real.cos (Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))) := by
          have eA : Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))
              = -(Real.arctan (s / -t)) := by ring
          rw [eA, Real.cos_neg, Real.cos_arctan, hden]
          field_simp [ht0, hr']
        rw [hcos]
        have hA0 : s / -t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hs (le_of_lt h4)
        have hA1 : Real.arctan (s / -t) ≤ 0 := by
          have h2x : 0 ≤ -(s / -t) := by linarith
          have h3x := Real.arctan_nonneg.mpr h2x
          rw [Real.arctan_neg] at h3x
          linarith
        exact (Real.arccos_cos
          (x := Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t)))
          (by linarith)
          (by linarith [Real.neg_pi_div_two_lt_arctan (s / -t), Real.pi_pos])).symm
      · next h5 =>
        -- junk branch: `−t = 0` and `s = 0` contradict `0 < s² + t²`
        exfalso
        have h6 : -t = 0 := le_antisymm (not_lt.mp h3) (not_lt.mp h5)
        have ht0 : t = 0 := by
          have h9 : -t = -1 * t := by ring
          linarith
        have h7 : s = 0 := by
          have h8 : ¬ (0 < s) := fun hc => h1 (by simpa [h6] using hc)
          linarith
        rw [h7, ht0] at hr0
        norm_num at hr0

/-- #11: HOL `ACS_ARCLENGTH` (trig1.hl:562) — the `arclength ↔ acs` bridge:
`arcLengthICD a b c = acs ((a²+b²-c²)/(2ab))` for genuine triangle sides. -/
private theorem p22w5_arcLengthICD_eq_acs {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ a + b)
    (hc2 : a ≤ b + c) (hc3 : b ≤ c + a) :
    arcLengthICD a b c = acs ((a * a + b * b - c * c) / (2 * a * b)) := by
  have hu_eq : upsX (a * a) (b * b) (c * c)
      = (c - (a - b)) * (c + (a - b)) * ((a + b) - c) * ((a + b) + c) := by
    simp only [upsX]; ring
  have h1 : 0 ≤ c - (a - b) := by linarith
  have h2 : 0 ≤ c + (a - b) := by linarith
  have h3 : 0 ≤ (a + b) - c := by linarith
  have h4 : 0 ≤ (a + b) + c := by linarith
  have hu : 0 ≤ upsX (a * a) (b * b) (c * c) := by
    rw [hu_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
  have hs2 : Real.sqrt (upsX (a * a) (b * b) (c * c)) ^ 2
      = upsX (a * a) (b * b) (c * c) := Real.sq_sqrt hu
  have hst : Real.sqrt (upsX (a * a) (b * b) (c * c)) ^ 2
        + (a * a + b * b - c * c) ^ 2 = 4 * a * a * b * b := by
    rw [hs2]; simp only [upsX]; ring
  have hr : 0 < Real.sqrt (upsX (a * a) (b * b) (c * c)) ^ 2
      + (a * a + b * b - c * c) ^ 2 := by
    rw [hst]; positivity
  have hsqrt : Real.sqrt (Real.sqrt (upsX (a * a) (b * b) (c * c))
        * Real.sqrt (upsX (a * a) (b * b) (c * c))
        + (a * a + b * b - c * c) * (a * a + b * b - c * c)) = 2 * a * b := by
    have e1 : Real.sqrt (upsX (a * a) (b * b) (c * c))
          * Real.sqrt (upsX (a * a) (b * b) (c * c))
        = Real.sqrt (upsX (a * a) (b * b) (c * c)) ^ 2 := by ring
    have e2 : (a * a + b * b - c * c) * (a * a + b * b - c * c)
        = (a * a + b * b - c * c) ^ 2 := by ring
    rw [e1, e2, hst, show 4 * a * a * b * b = (2 * a * b) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hkey := p22w5_atn2_arccos (s := Real.sqrt (upsX (a * a) (b * b) (c * c)))
    (t := a * a + b * b - c * c) (Real.sqrt_nonneg _) hr
  rw [hsqrt] at hkey
  unfold arcLengthICD acs
  rw [show c * c - a * a - b * b = -(a * a + b * b - c * c) by ring]
  exact hkey

/-- `arcLengthICD` is symmetric in its first two arguments. -/
private theorem p22w5_arcLengthICD_comm (a b c : ℝ) :
    arcLengthICD a b c = arcLengthICD b a c := by
  unfold arcLengthICD
  rw [show upsX (a * a) (b * b) (c * c) = upsX (b * b) (a * a) (c * c) from by
        simp only [upsX]; ring,
      show c * c - a * a - b * b = c * c - b * b - a * a from by ring]

/-- Planar cosine law (local copy of the `p38_cos_law` pattern). -/
private theorem p22w5_cos_law (x y : V3) :
    2 * (x ⬝ᵥ y) = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖ - dist x y * dist x y := by
  have h := norm_sub_sq_real x y
  rw [inner_eq_dot] at h
  rw [dist_eq_norm]
  linarith

/-- #11b: HOL `arcVarc` (trig1.hl:608) instance at the origin:
`arcV 0 v w = arclength22 ‖v‖ ‖w‖ (dist v w)`. -/
private theorem p22w5_arcV_eq_arclength22 (v w : V3) (hv : v ≠ 0) (hw : w ≠ 0) :
    arcV 0 v w = arclength22 ‖v‖ ‖w‖ (dist v w) := by
  have ha : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hd : 0 ≤ dist v w := dist_nonneg
  have htri1 : dist v w ≤ ‖v‖ + ‖w‖ := by
    have h := norm_sub_le v w
    rwa [dist_eq_norm]
  have htri2 : ‖v‖ ≤ ‖w‖ + dist v w := by
    have h : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
      calc ‖v‖ = ‖(v - w) + w‖ :=
            congrArg (fun x : V3 => ‖x‖) (by abel : v = (v - w) + w)
        _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
    rw [dist_eq_norm]
    linarith
  have htri3 : ‖w‖ ≤ dist v w + ‖v‖ := by
    have h : ‖w‖ ≤ ‖v‖ + ‖v - w‖ := by
      calc ‖w‖ = ‖v - (v - w)‖ :=
            congrArg (fun x : V3 => ‖x‖) (by abel : w = v - (v - w))
        _ ≤ ‖v‖ + ‖v - w‖ := norm_sub_le v (v - w)
    rw [dist_eq_norm]
    linarith
  have hcos := p22w5_cos_law v w
  have harg : (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖ - dist v w * dist v w) / (2 * ‖v‖ * ‖w‖)
      = (v ⬝ᵥ w) / (‖v‖ * ‖w‖) := by
    have e : (v ⬝ᵥ w)
        = (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖ - dist v w * dist v w) / 2 := by
      linarith [hcos]
    rw [e]
    field_simp [ne_of_gt ha, ne_of_gt hb]
  have hbri := p22w5_arcLengthICD_eq_acs ha hb hd htri1 htri2 htri3
  have harcV : arcV 0 v w = Real.arccos ((v ⬝ᵥ w) / (‖v‖ * ‖w‖)) := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right]
  rw [harcV]
  unfold arclength22
  rw [hbri]
  unfold acs
  rw [harg]

/-- `arcV 0` is symmetric in its two arguments (HOL `arcV` symmetry). -/
private theorem p22w5_arcV_comm (a b : V3) (ha : a ≠ 0) (hb : b ≠ 0) :
    arcV 0 a b = arcV 0 b a := by
  rw [p22w5_arcV_eq_arclength22 a b ha hb,
      p22w5_arcV_eq_arclength22 b a hb ha]
  unfold arclength22
  rw [p22w5_arcLengthICD_comm ‖a‖ ‖b‖ (dist a b), dist_comm a b]

/-- HOL `PACK_INEQ_DEF_A_797` (counting_spheres.hl:6540). GIANT. -/
theorem PACK_INEQ_DEF_A_797 (v v0 : V3) (hpa : packIneqDefAP22)
    (hv0 : ‖v0‖ = 2) (hd : 2 * h0 ≤ dist v v0)
    (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    0.797 + acs (‖v‖ / 4) - Real.pi / 6 < arclength22 (‖v‖) 2 (dist v v0) := by
  have h2h0pos : (0:ℝ) < 2 * h0 := by rw [h0]; norm_num
  have hv52 : ‖v‖ ≤ 2.52 := by
    have h := hv.2
    rw [h0] at h
    norm_num at h
    linarith
  have hW := hpa.2.1 (‖v‖ ^ 2) 4 ((2 * h0) ^ 2) 1 1 1
    (by nlinarith [hv.1])
    (pow_le_pow_left₀ (norm_nonneg v) hv52 2)
    (by norm_num) (by norm_num)
    (le_refl _) (le_refl _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by linarith [hv.1]),
      show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (le_of_lt h2h0pos)] at hW
  have hmono : arclength22 ‖v‖ 2 (2 * h0) ≤ arclength22 ‖v‖ 2 (dist v v0) := by
    have ha : 0 < ‖v‖ := by linarith [hv.1]
    have htri1 : dist v v0 ≤ ‖v‖ + 2 := by
      have h := norm_sub_le v v0
      rw [hv0] at h
      rwa [dist_eq_norm]
    have htri2 : ‖v‖ ≤ 2 + dist v v0 := by
      have h : ‖v‖ ≤ ‖v - v0‖ + ‖v0‖ := by
        calc ‖v‖ = ‖(v - v0) + v0‖ :=
              congrArg (fun x : V3 => ‖x‖) (by abel : v = (v - v0) + v0)
          _ ≤ ‖v - v0‖ + ‖v0‖ := norm_add_le _ _
      rw [hv0] at h
      rw [← dist_eq_norm] at h
      linarith
    have htri3 : 2 ≤ dist v v0 + ‖v‖ := by
      have h : ‖v0‖ ≤ ‖v0 - v‖ + ‖v‖ := by
        calc ‖v0‖ = ‖(v0 - v) + v‖ :=
              congrArg (fun x : V3 => ‖x‖) (by abel : v0 = (v0 - v) + v)
          _ ≤ ‖v0 - v‖ + ‖v‖ := norm_add_le _ _
      rw [hv0] at h
      rw [← dist_eq_norm] at h
      rw [dist_comm] at h
      linarith
    have hA : (0:ℝ) ≤ 2 * h0 := le_of_lt h2h0pos
    have hAle : 2 * h0 ≤ ‖v‖ + 2 := by linarith
    have hB : ‖v‖ ≤ 2 + 2 * h0 := by linarith [hv.1, hv.2]
    have hC : (2:ℝ) ≤ 2 * h0 + ‖v‖ := by
      have h : (2:ℝ) ≤ 2 * h0 := by rw [h0]; norm_num
      linarith [hv.1]
    unfold arclength22
    rw [p22w5_arcLengthICD_eq_acs ha (by norm_num) hA hAle hB hC,
        p22w5_arcLengthICD_eq_acs ha (by norm_num) dist_nonneg htri1 htri2 htri3]
    unfold acs
    apply Real.arccos_le_arccos
    have hsq : (2 * h0) ^ 2 ≤ dist v v0 ^ 2 := pow_le_pow_left₀ hA hd 2
    have hden : (0:ℝ) < 2 * ‖v‖ * 2 := by positivity
    rw [div_le_div_iff₀ hden hden]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (le_of_lt hden)
  linarith

/-- HOL `YSSKQOY_VECTOR2` (counting_spheres.hl:6599). GIANT. -/
theorem YSSKQOY_VECTOR2 (v0 w : V3) (hv0 : v0 ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hwv0 : w ≠ v0) (hd : 2 * h0 ≤ dist w v0) (hpa : packIneqDefAP22)
    (hv0n : ‖v0‖ = 2) :
    0.797 + acs (‖w‖ / 4) - Real.pi / 6 ≤ arcV 0 v0 w := by
  have hwn := (ckq_in_ball_annulus w).mp hw
  have h797 := PACK_INEQ_DEF_A_797 w v0 hpa hv0n hd ⟨hwn.1, hwn.2.1⟩
  have h1 : arclength22 ‖w‖ 2 (dist w v0) = arclength22 ‖v0‖ ‖w‖ (dist v0 w) := by
    unfold arclength22
    rw [p22w5_arcLengthICD_comm ‖w‖ 2 (dist w v0), ← hv0n, dist_comm v0 w]
  have hv0ne : v0 ≠ 0 := by
    intro h
    rw [h] at hv0n
    simp at hv0n
  have harc := p22w5_arcV_eq_arclength22 v0 w hv0ne hwn.2.2
  rw [h1] at h797
  rw [← harc] at h797
  exact le_of_lt h797

/-- HOL `YSSKQOY_VECTOR2_ALT` (counting_spheres.hl:6624). GIANT. -/
theorem YSSKQOY_VECTOR2_ALT (V : Set V3) (v w v0 : V3) (theta : V3 → ℝ)
    (hV : V ⊆ ballAnnulus) (hP : Packing V)
    (hv : v ∈ V) (hw : w ∈ V) (hv0 : v0 ∈ V) (hvw : v ≠ w)
    (hfar : ∀ w ∈ V, w ≠ v0 → 2 * h0 ≤ dist w v0)
    (hpa : packIneqDefAP22) (hv0n : ‖v0‖ = 2)
    (htheta : (fun v => if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) = theta) :
    theta v + theta w ≤ arcV 0 v w := by
  have hv0ne : v0 ≠ 0 := by
    intro h
    rw [h] at hv0n
    simp at hv0n
  by_cases hvv : v = v0
  · have htv : theta v = 0.797 := by rw [← htheta]; simp [hvv]
    by_cases hwv : w = v0
    · exact absurd (hvv.trans hwv.symm) hvw
    · have hd' : 2 * h0 ≤ dist w v0 := hfar w hw hwv
      have hY := YSSKQOY_VECTOR2 v0 w (hV hv0) (hV hw) hwv hd' hpa hv0n
      have htw : theta w = acs (‖w‖ / 4) - Real.pi / 6 := by
        rw [← htheta]; simp [hwv]
      rw [htv, htw, hvv]
      linarith
  · have hvv2 : 2 ≤ ‖v‖ := ((ckq_in_ball_annulus v).mp (hV hv)).1
    have hvne : v ≠ 0 := by
      intro h
      rw [h, norm_zero] at hvv2
      norm_num at hvv2
    have htv : theta v = acs (‖v‖ / 4) - Real.pi / 6 := by
      rw [← htheta]; simp [hvv]
    by_cases hwv : w = v0
    · have hd' : 2 * h0 ≤ dist v v0 := hfar v hv hvv
      have hY := YSSKQOY_VECTOR2 v0 v (hV hv0) (hV hv) hvv hd' hpa hv0n
      have htw : theta w = 0.797 := by rw [← htheta]; simp [hwv]
      rw [htv, htw, hwv, p22w5_arcV_comm v v0 hvne hv0ne]
      linarith
    · have hd' : 2 ≤ dist v w := hP.dist_ge_two hv hw hvw
      have hY := YSSKQOY_VECTOR v w (fun x => acs (‖x‖ / 4) - Real.pi / 6)
        (hV hv) (hV hw) hvw hd' rfl
      have htw : theta w = acs (‖w‖ / 4) - Real.pi / 6 := by
        rw [← htheta]; simp [hwv]
      rw [htv, htw]
      exact hY

/-- HOL `ACS_ROOT32` (counting_spheres.hl:6657). -/
theorem ACS_ROOT32 : acs (Real.sqrt 3 / 2) = Real.pi / 6 := by
  have h1 : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
  have hpi : (0:Real) < Real.pi := Real.pi_pos
  rw [acs, ← h1]
  rw [Real.arccos_cos (by linarith) (by linarith)]

/-- HOL `ASN_HALF` (counting_spheres.hl:6668). -/
theorem ASN_HALF : asn (1 / 2) = Real.pi / 6 := by
  rw [asn]
  rw [show (1:Real) / 2 = Real.sin (Real.pi / 6) from Real.sin_pi_div_six.symm]
  rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- HOL `THETA_BOUNDS` (counting_spheres.hl:6679). Filled via `H0_LT_SQRT2`
(PackingAuto15) and antitonicity of `arccos`. -/
theorem THETA_BOUNDS (v : V3) (theta : V3 → ℝ) (hv : v ∈ ballAnnulus)
    (htheta : (fun v => acs (‖v‖ / 4) - Real.pi / 6) = theta) :
    0 < theta v ∧ theta v < Real.pi / 2 := by
  have hnorm2 := (ckq_in_ball_annulus v).mp hv
  have hnorm : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := ⟨hnorm2.1, hnorm2.2.1⟩
  have hsq2 : (Real.sqrt 2 : ℝ) < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq3 : (Real.sqrt 3 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), sq_nonneg (Real.sqrt 3)]
  have hlt : ‖v‖ < 2 * Real.sqrt 3 := by
    have h03 : h0 < Real.sqrt 3 := lt_of_lt_of_le H0_LT_SQRT2 hsq2.le
    linarith
  have hx1 : (-1 : ℝ) ≤ ‖v‖ / 4 := by linarith
  have hy1 : ‖v‖ / 4 ≤ 1 := by linarith
  have hge : (Real.sqrt 3 : ℝ) / 2 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact le_of_lt (by linarith)
  have hlt1 : ‖v‖ / 4 < Real.sqrt 3 / 2 := by linarith
  have h1 : Real.pi / 6 < acs (‖v‖ / 4) := by
    rw [← ACS_ROOT32]
    exact Real.arccos_lt_arccos hx1 hlt1 hge
  have h23 : acs (-1 / 2) = 2 * Real.pi / 3 := by
    have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 from by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    show Real.arccos (-1 / 2) = 2 * Real.pi / 3
    rw [← hcos]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hx2 : (-1 : ℝ) ≤ -1 / 2 := by norm_num
  have hlt2 : -1 / 2 < ‖v‖ / 4 := by linarith
  have hacs : acs (‖v‖ / 4) < 2 * Real.pi / 3 := by
    rw [← h23]
    exact Real.arccos_lt_arccos hx2 hlt2 hy1
  subst htheta
  exact ⟨by linarith, by linarith [hacs]⟩

/-- HOL `INJ_FINITE_EXISTS` (counting_spheres.hl:6704), restated with
`[Nonempty b]`: the conclusion asserts a total map `a → b`, which need not
exist for an empty `b` (e.g. `a = Unit`, `b = Empty`, `A = B = ∅`, `n = 0`).
Filled from `Set.Finite.exists_injOn_of_encard_le` (HOL's proof is induction
on `n`, available here as the encard pigeonhole). -/
theorem INJ_FINITE_EXISTS {a b : Type*} [DecidableEq a] [DecidableEq b] [Nonempty b] (n : ℝ)
    (A : Set a) (B : Set b) (hA : A.Finite ∧ A.ncard = n) (hB : B.Finite)
    (hn : n ≤ B.ncard) : ∃ j : a → b, (∀ x ∈ A, j x ∈ B) ∧ Set.InjOn j A := by
  have hcard : (A.ncard : ℝ) ≤ (B.ncard : ℝ) := by rw [hA.2]; exact hn
  have hcard' : A.ncard ≤ B.ncard := Nat.cast_le.mp hcard
  have henc : A.encard ≤ B.encard := by
    rw [← hA.1.cast_ncard_eq, ← hB.cast_ncard_eq]
    exact_mod_cast hcard'
  obtain ⟨j, hjB, hjinj⟩ := hA.1.exists_injOn_of_encard_le henc
  exact ⟨j, fun x hx => hjB hx, hjinj⟩

/-- HOL `INJ_EXTENSION` (counting_spheres.hl:6759), restated with
`[Nonempty β]` (the total map `α → β` need not exist for empty `β`).
Filled as in HOL: inject `A \ A'` into `B \ j' '' A'` by the cardinal gap
`ncard A - ncard A' ≤ ncard B - ncard (j' '' A')`, then paste. -/
theorem INJ_EXTENSION {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β] (A A' : Set α)
    (B : Set β) (j' : α → β) (hA : A.Finite) (hB : B.Finite) (hsub : A' ⊆ A)
    (hinj : Set.InjOn j' A' ∧ ∀ x ∈ A', j' x ∈ B) (hcard : A.ncard ≤ B.ncard) :
    ∃ j : α → β, Set.InjOn j A ∧ (∀ x ∈ A', j x = j' x) ∧ (∀ x ∈ A, j x ∈ B) := by
  classical
  have hA' : A'.Finite := hA.subset hsub
  have himg : (j' '' A').Finite := hA'.image j'
  have himgsub : j' '' A' ⊆ B := fun y hy => by
    obtain ⟨x, hx, hy'⟩ := hy
    exact hy' ▸ hinj.2 x hx
  have himgcard : (j' '' A').ncard = A'.ncard := hinj.1.ncard_image
  have e1 : A'.ncard + (A \ A').ncard = A.ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard A A' hA
    rwa [Set.inter_eq_right.mpr hsub] at h
  have e2 : (j' '' A').ncard + (B \ j' '' A').ncard = B.ncard := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard B (j' '' A') hB
    rwa [Set.inter_eq_right.mpr himgsub] at h
  have hd : (A \ A').ncard ≤ (B \ j' '' A').ncard := by omega
  have hf1 : (A \ A').Finite := hA.sdiff
  have hf2 : (B \ j' '' A').Finite := hB.sdiff
  have henc : (A \ A').encard ≤ (B \ j' '' A').encard := by
    rw [← hf1.cast_ncard_eq, ← hf2.cast_ncard_eq]
    exact_mod_cast hd
  obtain ⟨k, hkB, hkinj⟩ := hf1.exists_injOn_of_encard_le henc
  refine ⟨fun x => if hx : x ∈ A' then j' x else k x, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    by_cases h1 : x₁ ∈ A'
    · simp only [dif_pos h1] at heq
      by_cases h2 : x₂ ∈ A'
      · simp only [dif_pos h2] at heq
        exact hinj.1 h1 h2 heq
      · simp only [dif_neg h2] at heq
        exfalso
        have hb1 : j' x₁ ∈ j' '' A' := ⟨x₁, h1, rfl⟩
        have hb2 : k x₂ ∈ B \ j' '' A' := hkB ⟨hx₂, h2⟩
        rw [← heq] at hb2
        exact hb2.2 hb1
    · simp only [dif_neg h1] at heq
      by_cases h2 : x₂ ∈ A'
      · simp only [dif_pos h2] at heq
        exfalso
        have hb2 : k x₁ ∈ B \ j' '' A' := hkB ⟨hx₁, h1⟩
        have hb1 : j' x₂ ∈ j' '' A' := ⟨x₂, h2, rfl⟩
        rw [heq] at hb2
        exact hb2.2 hb1
      · simp only [dif_neg h2] at heq
        exact hkinj ⟨hx₁, h1⟩ ⟨hx₂, h2⟩ heq
  · intro x hx
    simp only [dif_pos hx]
  · intro x hx
    by_cases h1 : x ∈ A'
    · simp only [dif_pos h1]
      exact hinj.2 x h1
    · simp only [dif_neg h1]
      exact (hkB ⟨hx, h1⟩).1

/-- HOL `BIJ_EXTENDS_INJ` (counting_spheres.hl:6794), restated with
`[Nonempty β]` (as `INJ_EXTENSION`, the total map needs it).  Filled: extend
by `INJ_EXTENSION`, then surjectivity from the equal cardinalities. -/
theorem BIJ_EXTENDS_INJ {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β] (A : Set α)
    (B : Set β) (A' : Set α) (j' : α → β) (hA : A.Finite) (hB : B.Finite)
    (hsub : A' ⊆ A) (hinj : Set.InjOn j' A' ∧ ∀ x ∈ A', j' x ∈ B)
    (hcard : A.ncard = B.ncard) :
    ∃ j : α → β, Set.BijOn j A B ∧ (∀ x ∈ A', j' x = j x) := by
  obtain ⟨j, hinjA, hext, hmap⟩ :=
    INJ_EXTENSION A A' B j' hA hB hsub hinj (le_of_eq hcard)
  refine ⟨j, ⟨fun x hx => hmap x hx, hinjA, ?_⟩, fun x hx => (hext x hx).symm⟩
  have himgcard : (j '' A).ncard = A.ncard := hinjA.ncard_image
  have himgB : j '' A = B :=
    Set.eq_of_subset_of_ncard_le (fun y hy => by
      obtain ⟨x, hx, hy'⟩ := hy
      rw [← hy']
      exact hmap x hx) (by rw [himgcard, hcard]) hB
  show B ⊆ j '' A
  rw [himgB]

/-- HOL `SOL_NN` (counting_spheres.hl:7026). Filled from `sol_spec` and
nonnegativity of real-valued measure. -/
theorem SOL_NN (x : V3) (U : Set V3)
    (h : ∃ r : ℝ, 0 < r ∧ MeasurableSet (U ∩ normballP22 x r) ∧
      radialNorm r x (U ∩ normballP22 x r)) : 0 ≤ sol x U := by
  obtain ⟨r, hr, hm, hrad⟩ := h
  rw [sol_spec hr hm hrad]
  positivity

/-- HOL `FACET_SOL_NN` (counting_spheres.hl:7049). Filled from `SOL_NN` with
measurability and radiality of the facet cone (FCHANGED_MEASURABLE /
FCHANGED_RADIAL). -/
theorem FACET_SOL_NN (p c : Set V3) (hp : polyhedron p) (hb : Bornology.IsBounded p)
    (hi : (0 : V3) ∈ interior p) (hc : FacetOf c p) : 0 ≤ sol 0 (fchanged c) := by
  exact SOL_NN 0 (fchanged c)
    ⟨1, by norm_num, FCHANGED_MEASURABLE p c 1 hb hp hi hc,
      FCHANGED_RADIAL p c 1 hb hp hi hc⟩

/-! ## A6③ wave (2026-10-19): the DLWCHEM / XULJEPR counting chain — 骨架章

HOL counting_spheres.hl:7063 `DLWCHEM` / :7191 `XULJEPR` 的计数装配链，全部对照
**真定义** `localAnnulusInequality`（PackingAuto2:541 = pack_defs.hl:202
`sum V (λ v. lmfun (hl [vec 0; v])) ≤ 12`）搭建。文件头部 :302 的
`localAnnulusInequalityP22` 目前是 `True` 桩（NEEDS pack1.hl），这正是
:10053/:10065/:10095/:10101 四件既有占位能 `absurd trivial hloc`/`trivial`
空转的根源：`¬ True` 即荒谬。本波零改动既有语句（换桩属 SF 辖区），只新增：

  A. `setSum` 辅助三件（PackingAuto2 的同名件是 private）。
  B. `lmfun` 基本式 + `hl [0, v] = ‖v‖ / 2`（经 PackingAuto15:553 公开 `HL_2`，
     即 marchal3.hl:1034）。
  C. `cosg_p22` = HOL `COSG`（counting_spheres.hl:6289）：theta 的余弦恒等式。
  D. `LMFUN_INEQ_CENTER_IMP_13` / `LMFUN_INEQ_CENTER_SUBSET`
     （counting_spheres.hl:6175/:6194）真证。
  E. `SATURATE_BALL_ANNULUS`（counting_spheres.hl:6221）真证（消费 :6783
     `weak_saturation`；其 `weaklySaturatedP22` 部分维持桩依赖记账）。
  F. `POLYHEDRON_FACET_SUM_4Pi`（counting_spheres.hl:6252）NEEDS 脚手架
     （Conforming lane；in-tree 桥件 ConformingAuto6.lean:735）。
  G. `DLWCHEM_VECTOR_sumReal` / `XULJEPR_VECTOR_sumReal`
     （counting_spheres.hl:6814/:6905）：求和层全量搬运（经 :5716/:5769
     已真证的算术端 `DLWCHEM_sum`/`XULJEPR_sum`——BIEFJHU/UKBRPFE 已于
     PA22g/PA22d 清偿，本组零新增债）。
  H. `DLWCHEM_full` / `XULJEPR_full`（counting_spheres.hl:7063/:7191）：真定义
     版装配，逐条对应 HOL 的 LMFUN→SATURATE→YSSKQOY→EXISTS_M_POLYHEDRON→
     facet 计数→6n-12→4π→VECTOR_sum 链。
  I. SF 换桩桥 `DLWCHEM_of_stub_bridge` / `XULJEPR_of_stub_bridge`：给定
     `∀ U, localAnnulusInequalityP22 U ↔ localAnnulusInequality U` 即得
     :10095/:10101 既有语句的真证明——SF 把 :302 桩换成
     `localAnnulusInequality V` 后，两件既有占位即可零成本闭合。

公理债分层（`#print axioms` 实测见交付报告）：
  - A/B/C/D/E 组本体（含全部辅助件）仅标准三公理（propext/choice/Quot.sound），
    零 `sorryAx`。
  - F/G/H 组经既有 sorry-GIANT 继承 `sorryAx`：GOTCJAH(:9248)、
    polyhedron_edge_sum(:9675)、EXISTS_M_POLYHEDRON(:9781)、facet_3_facets(:9867)、
    YSSKQOY_VECTOR(:9875)、YSSKQOY_VECTOR2_ALT(:9902)、FCHANGED_MEASURABLE(:7864，
    经 FACET_SOL_NN)，外加 F 组脚手架一处。无新增数学 sorry（F 组一处记账见其注释）。
-/

/-! ### A. `setSum` helpers（PackingAuto2 同名件为 private，此处独立微件） -/

private theorem setSum_le_p22 {α : Type*} {s : Set α} (hf : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  rw [setSum, dif_pos hf, setSum, dif_pos hf]
  exact Finset.sum_le_sum fun x hx => h x (hf.mem_toFinset.mp hx)

private theorem setSum_const_p22 {α : Type*} {s : Set α} (hf : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = c * s.ncard := by
  rw [setSum, dif_pos hf, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card s hf]
  ring

/-- Sum transport along a bijection `ab : A → B`（HOL `BIJ_SUM` 的 setSum
对照；`setSum` 本体 ℝ 特化，故此处亦取 ℝ）。-/
private theorem setSumBijOn_p22 {α ι : Type*}
    {A : Set α} {B : Set ι} (hA : A.Finite) (hB : B.Finite) (ab : α → ι) (g : ι → ℝ)
    (h : Set.BijOn ab A B) :
    (∑ x ∈ hA.toFinset, g (ab x)) = setSum B g := by
  classical
  rw [setSum, dif_pos hB]
  have hab : ∀ x ∈ hA.toFinset, ∀ y ∈ hA.toFinset, ab x = ab y → x = y := fun x hx y hy he =>
    h.injOn (hA.mem_toFinset.mp hx) (hA.mem_toFinset.mp hy) he
  have himg : hA.toFinset.image ab = hB.toFinset := by
    ext y
    simp only [Finset.mem_image, hA.mem_toFinset, hB.mem_toFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact h.mapsTo hx
    · intro hy
      obtain ⟨x, hx, hex⟩ := h.surjOn hy
      exact ⟨x, hx, hex⟩
  rw [← Finset.sum_image hab, himg]

/-- ℕ 枚举域特例：`range n` 经 `j` 双射搬运到 `V` 上的 setSum。 -/
private theorem setSumRangeBijOn_p22 (g : V3 → ℝ)
    {V : Set V3} {n : ℕ} (hV : V.Finite) (j : ℕ → V3)
    (hj : Set.BijOn j ((Finset.range n : Finset ℕ) : Set ℕ) V) :
    (∑ i ∈ Finset.range n, g (j i)) = setSum V g := by
  have hA : ((Finset.range n : Finset ℕ) : Set ℕ).Finite := Finset.finite_toSet _
  have hEq : Finset.range n = hA.toFinset := by
    ext i
    simp [Set.Finite.mem_toFinset, Finset.mem_coe]
  rw [hEq]
  exact setSumBijOn_p22 hA hV j g hj

/-! ### B. `lmfun` basics and the center-pair `hl` identity -/

private theorem lmfun_nonneg_p22 (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun
  split
  · next hle => exact div_nonneg (by linarith) (by norm_num [h0])
  · next => rfl

private theorem lmfun_eq_lfun_p22 {h : ℝ} (hle : h ≤ h0) : lmfun h = lfun h := by
  simp only [lmfun, lfun, if_pos hle]

/-- marchal3.hl:1034 `HL_2` 的中心化特例（经 PackingAuto15:553 公开 `HL_2`）。 -/
private theorem hl_center_p22 (v : V3) : hl [0, v] = ‖v‖ / 2 := by
  rw [HL_2, dist_zero_left]

/-! ### C. HOL `COSG`（counting_spheres.hl:6289）：theta 的余弦恒等式 -/

private theorem cosg_p22 (h : ℝ) (hb : -2 ≤ h ∧ h ≤ 2) :
    Real.cos (acs (h / 2) - Real.pi / 6) =
      h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2 := by
  have h1 : -1 ≤ h / 2 ∧ h / 2 ≤ 1 := ⟨by linarith, by linarith⟩
  have hac : Real.cos (acs (h / 2)) = h / 2 := by
    rw [acs, Real.cos_arccos h1.1 h1.2]
  have hasin : Real.sin (acs (h / 2)) = Real.sqrt (1 - (h / 2) ^ 2) := by
    rw [acs, Real.sin_arccos (h / 2)]
  rw [Real.cos_sub, hac, hasin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  unfold sqrt3
  field_simp
  ring

/-! ### D. HOL `LMFUN_INEQ_CENTER_IMP_13` / `LMFUN_INEQ_CENTER_SUBSET`
（counting_spheres.hl:6175/:6194），对照真定义 `localAnnulusInequality` -/

theorem LMFUN_INEQ_CENTER_IMP_13 (V : Set V3) (hf : V.Finite) (hV : V ⊆ ballAnnulus)
    (hloc : ¬ localAnnulusInequality V) : 13 ≤ V.ncard := by
  unfold localAnnulusInequality at hloc
  have hterm : ∀ v ∈ V, lmfun (hl [0, v]) ≤ (1 : ℝ) := by
    intro v hv
    have h2 : (2 : ℝ) ≤ ‖v‖ := ((ckq_in_ball_annulus v).mp (hV hv)).1
    rw [hl_center_p22]
    exact LMFUN_LE_1 (‖v‖ / 2) (by linarith [norm_nonneg v])
  have hsum : setSum V (fun v => lmfun (hl [0, v])) ≤ setSum V (fun _ => (1 : ℝ)) :=
    setSum_le_p22 hf hterm
  rw [setSum_const_p22 hf 1, one_mul] at hsum
  by_contra hge
  have h12 : V.ncard ≤ 12 := by omega
  exact hloc (le_trans hsum (by exact_mod_cast h12))

theorem LMFUN_INEQ_CENTER_SUBSET (V W : Set V3) (hfV : V.Finite) (hfW : W.Finite)
    (hWV : W ⊆ V) (h : localAnnulusInequality V) : localAnnulusInequality W := by
  unfold localAnnulusInequality at h ⊢
  refine le_trans ?_ h
  rw [setSum, dif_pos hfW, setSum, dif_pos hfV]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => hfV.mem_toFinset.mpr (hWV (hfW.mem_toFinset.mp hx)))
    (fun i _ _ => lmfun_nonneg_p22 _)

/-! ### E. HOL `SATURATE_BALL_ANNULUS`（counting_spheres.hl:6221）
真证：经 :6783 `weak_saturation`（其 `weaklySaturatedP22` 合取自 2026-11-06 DEF-FIX 起
是真语义，其余合取全部实装）+ D 组两件。-/

theorem SATURATE_BALL_ANNULUS (W S : Set V3) (r : ℝ) (hP : Packing W)
    (hW : W ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality W) (hSW : S ⊆ W)
    (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (hsep : ∀ v w : V3, S v → W w → dist v w < r → v = w) :
    ∃ V : Set V3, V ⊆ ballAnnulus ∧ Packing V ∧ weaklySaturatedP22 V r (2 * h0) ∧
      V.Finite ∧ W ⊆ V ∧ (∀ v w : V3, S v → V w → dist v w < r → v = w) ∧
      ¬ localAnnulusInequality V ∧ 13 ≤ V.ncard := by
  obtain ⟨V, hVa, hVp, hVws, hVfin, hWV, hVsep⟩ :=
    weak_saturation W S r hr hSW hP hW hsep
  have hnot : ¬ localAnnulusInequality V := fun hlocV =>
    hloc (LMFUN_INEQ_CENTER_SUBSET V W hVfin (fat_lemma1 W hP hW) hWV hlocV)
  exact ⟨V, hVa, hVp, hVws, hVfin, hWV, hVsep, hnot,
    LMFUN_INEQ_CENTER_IMP_13 V hVfin hVa hnot⟩

/-! ### F. HOL `POLYHEDRON_FACET_SUM_4Pi`（counting_spheres.hl:6252）
装配（HOL 证路）：`fanOfPolyhedronP22`（`POLYHEDRON_FAN`）+
`conformingFanOfPolyhedronP22`（#5 `POLYHEDRON_CONFORMING_FAN`）喂
`SUM_SOL_IN_FACE_SET_EQ_4PI`；`AMHFNXP_BIJ`（facet ↔ 拓扑分量双射）把
facet 上的 `sol ∘ fchanged` 和搬到拓扑分量上，再用 `setSum ↔ finsum` 桥
（`FINITE_POLYHEDRON_FACETS`）对齐 `setSum`。不吃 #8 反向。 -/

theorem POLYHEDRON_FACET_SUM_4Pi (P : Set V3) (hp : polyhedron P)
    (hb : Bornology.IsBounded P) (hi : (0 : V3) ∈ interior P) :
    setSum {c : Set V3 | FacetOf c P} (fun c => sol 0 (fchanged c)) = 4 * Real.pi := by
  classical
  have hfan : Fan.FAN 0 (verticesP22 P) (edgesP22 P) := fanOfPolyhedronP22 P hb hp hi
  have hconf : conformingFan 0 (verticesP22 P) (edgesP22 P) hfan :=
    conformingFanOfPolyhedronP22 P hb hp hi
  -- `AMHFNXP_BIJ`：`fchanged` 是 facet 集到 yfan 拓扑分量的双射。
  have hbij : Set.BijOn (fun c : Set V3 => fchanged c) {c : Set V3 | FacetOf c P}
      (Fan.topologicalComponentYfan 0 (verticesP22 P) (edgesP22 P)) := by
    rw [edgesP22_eq_edgesP7]
    simpa [verticesP22, fchanged_p7, fchanged, FacetOf_p7, FacetOf, FaceOf_p7, FaceOf,
      affDim_p7, affDim] using AMHFNXP_BIJ hb (show polyhedron_p7 P from hp) hi
  -- 拓扑分量上的 `sol` 和 = 面集上的 `sol` 和 = 4π。
  have hcomp : (∑ᶠ U ∈ Fan.topologicalComponentYfan 0 (verticesP22 P) (edgesP22 P),
      sol 0 U) = 4 * Real.pi := by
    rw [SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET hfan hconf]
    exact SUM_SOL_IN_FACE_SET_EQ_4PI hfan hconf
  -- 按 `fchanged` 把 facet 上的和重指标到拓扑分量上。
  have hbijsum : (∑ᶠ c ∈ {c : Set V3 | FacetOf c P}, sol 0 (fchanged c))
      = ∑ᶠ U ∈ Fan.topologicalComponentYfan 0 (verticesP22 P) (edgesP22 P), sol 0 U :=
    finsum_mem_eq_of_bijOn (fun c : Set V3 => fchanged c) hbij (fun c _ => rfl)
  -- facet 集有限，`setSum` 与 `finsum` 一致。
  have hfin : {c : Set V3 | FacetOf c P}.Finite := FINITE_POLYHEDRON_FACETS hp
  have hset : setSum {c : Set V3 | FacetOf c P} (fun c => sol 0 (fchanged c))
      = ∑ᶠ c ∈ {c : Set V3 | FacetOf c P}, sol 0 (fchanged c) := by
    rw [setSum, dif_pos hfin]
    exact (finsum_mem_eq_finite_toFinset_sum (fun c => sol 0 (fchanged c)) hfin).symm
  rw [hset, hbijsum, hcomp]

/-! ### G. HOL `DLWCHEM_VECTOR_sum` / `XULJEPR_VECTOR_sum`
（counting_spheres.hl:6814/:6905），对照真定义 `localAnnulusInequality` 的
全量搬运：枚举双射（`BIJ_EXTENDS_INJ`，∅/单点种子两型）+ `cosg_p22` 逐项
恒等 + setSum 搬运 + `hl`/`lmfun` 化归，喂给已真证的算术端
`DLWCHEM_sum`（:5716）/`XULJEPR_sum`（:5769）。零新增债。 -/

open Classical in
/-- HOL `DLWCHEM_VECTOR_sum`（counting_spheres.hl:6814）。 -/
theorem DLWCHEM_VECTOR_sumReal (k : V3 → ℕ) (V : Set V3) (n : ℕ) (theta : V3 → ℝ)
    (hpa : packIneqDefAP22)
    (htheta : (fun v => acs (‖v‖ / 4) - Real.pi / 6) = theta)
    (hk : ∀ v ∈ V, 3 ≤ k v)
    (hn : 12 < n) (hsize : V.Finite ∧ V.ncard = n) (hV : V ⊆ ballAnnulus)
    (hksum : setSum V (fun v => (k v : ℝ)) ≤ ((6 * n - 12 : ℕ) : ℝ))
    (hasum : setSum V (fun v => max 0 (regularSphericalPolygonAreaP22
      (Real.cos (theta v)) (k v))) ≤ 4 * Real.pi)
    (hloc : ¬ localAnnulusInequality V) : n < 16 := by
  classical
  -- 枚举双射 (0..n-1) ↔ V（HOL: BIJ_EXTENDS_INJ 以 ∅ 为种子）
  have hrangeF : (((Finset.range n : Finset ℕ) : Set ℕ)).Finite := Finset.finite_toSet _
  have hcard : (((Finset.range n : Finset ℕ) : Set ℕ)).ncard = n := by
    rw [Set.ncard_coe_finset, Finset.card_range]
  obtain ⟨j, hj, -⟩ := BIJ_EXTENDS_INJ ((Finset.range n : Finset ℕ) : Set ℕ) V ∅
    (fun _ => (0 : V3)) hrangeF hsize.1 (Set.empty_subset _)
    ⟨fun a ha => absurd ha (Set.notMem_empty a), fun x hx => absurd hx (Set.notMem_empty x)⟩
    (by rw [hcard, hsize.2])
  have hmem : ∀ i ∈ Finset.range n, j i ∈ V := fun i hi =>
    hj.mapsTo (Finset.mem_coe.mpr hi)
  refine DLWCHEM_sum (fun i => ‖j i‖ / 2) (fun i => k (j i)) n hpa hn ?_ ?_ ?_ ?_
  · -- hik：3 ≤ k，1 ≤ h ≤ h0（annulus 坐标）
    intro i hi
    have hin : i ∈ Finset.range n := Finset.mem_range.mpr hi
    have hb : j i ∈ ballAnnulus := hV (hmem i hin)
    have h2 : (2 : ℝ) ≤ ‖j i‖ := ((ckq_in_ball_annulus (j i)).mp hb).1
    have h2b : ‖j i‖ ≤ 2 * h0 := ((ckq_in_ball_annulus (j i)).mp hb).2.1
    refine ⟨hk (j i) (hmem i hin), ?_, ?_⟩
    · exact one_le_div_iff.mpr (Or.inl ⟨by norm_num, h2⟩)
    · linarith
  · -- hksum（ℕ）：经 setSum 搬运 + Nat.cast
    have htr : (∑ i ∈ Finset.range n, ((k (j i) : ℕ) : ℝ))
        = setSum V (fun v => (k v : ℝ)) :=
      setSumRangeBijOn_p22 (fun v => (k v : ℝ)) hsize.1 j hj
    have h12n : (12 : ℕ) ≤ 6 * n := by omega
    have hcast : (((6 * n - 12 : ℕ) : ℝ)) = (6 : ℝ) * n - 12 := by
      rw [Nat.cast_sub h12n]; push_cast; ring
    have hk' : setSum V (fun v => (k v : ℝ)) ≤ (6 : ℝ) * n - 12 := by
      rwa [hcast] at hksum
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_sum, htr, hcast]
    exact hk'
  · -- hasum：逐项 cosg_p22 恒等 + setSum 搬运
    have hcos : ∀ i ∈ Finset.range n, max 0 (regularSphericalPolygonAreaP22
        (Real.cos (theta (j i))) (k (j i)))
        = max 0 (regularSphericalPolygonAreaP22
          (‖j i‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖j i‖ / 2 / 2) ^ 2) / 2) (k (j i))) := by
      intro i hi
      have hb : j i ∈ ballAnnulus := hV (hmem i hi)
      have h2b : ‖j i‖ ≤ 2 * h0 := ((ckq_in_ball_annulus (j i)).mp hb).2.1
      have htv : theta (j i) = acs (‖j i‖ / 4) - Real.pi / 6 := by
        have hb0 := congrFun htheta (j i)
        simpa using hb0.symm
      rw [htv, show (‖j i‖ : ℝ) / 4 = ‖j i‖ / 2 / 2 by ring,
        cosg_p22 (‖j i‖ / 2) ⟨by linarith [norm_nonneg (j i)], by
          linarith [h2b, show (2 : ℝ) * h0 < 4 from by norm_num [h0]]⟩]
    rw [Finset.sum_congr rfl fun i hi => (hcos i hi).symm,
      setSumRangeBijOn_p22 (fun v => max 0 (regularSphericalPolygonAreaP22
        (Real.cos (theta v)) (k v))) hsize.1 j hj]
    exact hasum
  · -- hlsum：¬localAnnulusInequality 展开 + lmfun=lfun + setSum 搬运
    have hun : ∀ v ∈ V, lmfun (hl [0, v]) = lfun (‖v‖ / 2) := by
      intro v hv
      have hb : v ∈ ballAnnulus := hV hv
      have h2b : ‖v‖ ≤ 2 * h0 := ((ckq_in_ball_annulus v).mp hb).2.1
      rw [hl_center_p22, lmfun_eq_lfun_p22 (by linarith)]
    have e1 : (∑ i ∈ Finset.range n, lmfun (hl [0, j i]))
        = setSum V (fun v => lmfun (hl [0, v])) :=
      setSumRangeBijOn_p22 (fun v => lmfun (hl [0, v])) hsize.1 j hj
    have e2 : (∑ i ∈ Finset.range n, lmfun (hl [0, j i]))
        = ∑ i ∈ Finset.range n, lfun (‖j i‖ / 2) :=
      Finset.sum_congr rfl fun i hi => hun (j i) (hmem i hi)
    rw [← e2, e1]
    exact not_le.mp hloc

open Classical in
/-- HOL `XULJEPR_VECTOR_sum`（counting_spheres.hl:6905）。单点 `v0` 钉住型：
枚举双射满足 `j 0 = v0`，`range n` 分裂为 `{0} ∪ Icc 1 (n-1)`（同 :5769
`XULJEPR_sum` 自身的分裂编排）。 -/
theorem XULJEPR_VECTOR_sumReal (k : V3 → ℕ) (V : Set V3) (n : ℕ) (theta : V3 → ℝ)
    (v0 : V3) (hpa : packIneqDefAP22) (hv0 : v0 ∈ V)
    (htheta : (fun v => if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) = theta)
    (hn : 12 < n) (hv0n : ‖v0‖ = 2) (hk : ∀ v ∈ V, 3 ≤ k v)
    (hsize : V.Finite ∧ V.ncard = n) (hV : V ⊆ ballAnnulus)
    (hksum : setSum V (fun v => (k v : ℝ)) ≤ ((6 * n - 12 : ℕ) : ℝ))
    (hasum : setSum V (fun v => max 0 (regularSphericalPolygonAreaP22
      (Real.cos (theta v)) (k v))) ≤ 4 * Real.pi)
    (hloc : ¬ localAnnulusInequality V) : False := by
  classical
  -- 钉住 v0 的枚举双射（HOL: BIJ_EXTENDS_INJ 以 {0}/常值 v0 为种子）
  have hrangeF : (((Finset.range n : Finset ℕ) : Set ℕ)).Finite := Finset.finite_toSet _
  have hcard : (((Finset.range n : Finset ℕ) : Set ℕ)).ncard = n := by
    rw [Set.ncard_coe_finset, Finset.card_range]
  obtain ⟨j, hj, hj0⟩ := BIJ_EXTENDS_INJ ((Finset.range n : Finset ℕ) : Set ℕ) V {0}
    (fun _ => v0) hrangeF hsize.1 (Set.singleton_subset_iff.mpr
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))))
    ⟨fun a ha b hb _ => by
      have ha0 : a = 0 := Set.mem_singleton_iff.mp ha
      have hb0 : b = 0 := Set.mem_singleton_iff.mp hb
      simp only [ha0, hb0], fun x hx => by
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
      subst hx0
      exact hv0⟩ (by rw [hcard, hsize.2])
  have hj0v : j 0 = v0 := by
    have h0 := hj0 0 rfl
    simpa using h0.symm
  have hmem : ∀ i ∈ Finset.range n, j i ∈ V := fun i hi =>
    hj.mapsTo (Finset.mem_coe.mpr hi)
  -- j i ≠ v0 对 i ≥ 1（单射回传）
  have hne : ∀ i ∈ Finset.range n, 1 ≤ i → j i ≠ v0 := by
    intro i hi h1i he
    have h0in : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have := hj.injOn (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr h0in)
      (by rw [he, hj0v])
    omega
  refine XULJEPR_sum (fun i => ‖j i‖ / 2) (fun i => k (j i)) n hpa hn ?_ ?_ ?_ ?_ ?_
  · -- h0eq：v0 的平坦球信用 ‖v0‖/2 = 1
    rw [hj0v, hv0n]; norm_num
  · -- hik
    intro i hi
    have hin : i ∈ Finset.range n := Finset.mem_range.mpr hi
    have hb : j i ∈ ballAnnulus := hV (hmem i hin)
    have h2 : (2 : ℝ) ≤ ‖j i‖ := ((ckq_in_ball_annulus (j i)).mp hb).1
    have h2b : ‖j i‖ ≤ 2 * h0 := ((ckq_in_ball_annulus (j i)).mp hb).2.1
    refine ⟨hk (j i) (hmem i hin), ?_, ?_⟩
    · exact one_le_div_iff.mpr (Or.inl ⟨by norm_num, h2⟩)
    · linarith
  · -- hksum（ℕ）
    have htr : (∑ i ∈ Finset.range n, ((k (j i) : ℕ) : ℝ))
        = setSum V (fun v => (k v : ℝ)) :=
      setSumRangeBijOn_p22 (fun v => (k v : ℝ)) hsize.1 j hj
    have h12n : (12 : ℕ) ≤ 6 * n := by omega
    have hcast : (((6 * n - 12 : ℕ) : ℝ)) = (6 : ℝ) * n - 12 := by
      rw [Nat.cast_sub h12n]; push_cast; ring
    have hk' : setSum V (fun v => (k v : ℝ)) ≤ (6 : ℝ) * n - 12 := by
      rwa [hcast] at hksum
    refine (Nat.cast_le (α := ℝ)).mp ?_
    rw [Nat.cast_sum, htr, hcast]
    exact hk'
  · -- hasum：i = 0 项经 theta v0 = 0.797，i ≥ 1 项经 cosg_p22；range 分裂
    -- htheta 的逐点形式（htheta 本体是 λ-等式，逐项改写需先取值）
    have hthpt : ∀ v : V3, theta v =
        (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) := by
      intro v
      have hlam : theta v =
          (fun v => if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) v := by
        rw [htheta]
      simpa using hlam
    have hth0 : theta (j 0) = (0.797 : ℝ) := by
      rw [hj0v]; simpa using hthpt v0
    have hthne : ∀ i ∈ Finset.range n, 1 ≤ i →
        theta (j i) = acs (‖j i‖ / 4) - Real.pi / 6 := by
      intro i hi h1i
      rw [hthpt (j i), if_neg (hne i hi h1i)]
    -- range n = {0} ∪ Icc 1 (n-1) 分裂（同 XULJEPR_sum hsplit2 编排）
    have hIcc : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hrw : Finset.range n = Finset.range (1 + (n - 1)) := by congr 1; omega
    have hsplit : (∑ i ∈ Finset.range n, max 0 (regularSphericalPolygonAreaP22
        (Real.cos (theta (j i))) (k (j i))))
        = max 0 (regularSphericalPolygonAreaP22 (Real.cos (theta (j 0))) (k (j 0)))
          + ∑ i ∈ Finset.Icc 1 (n - 1), max 0 (regularSphericalPolygonAreaP22
            (Real.cos (theta (j i))) (k (j i))) := by
      rw [hrw, Finset.sum_range_add, Finset.sum_range_one, ←
        Finset.sum_Ico_eq_sum_range (f := fun i => max 0 (regularSphericalPolygonAreaP22
          (Real.cos (theta (j i))) (k (j i)))) 1 n, hIcc]
    -- setSum 搬运 + 分裂 + 逐项 cosg_p22 恒等，恰好拼出 hasum 的左端
    have hEq : max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) (k (j 0)))
        + ∑ i ∈ Finset.Icc 1 (n - 1), max 0 (regularSphericalPolygonAreaP22
          (‖j i‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖j i‖ / 2 / 2) ^ 2) / 2) (k (j i)))
        = setSum V (fun v => max 0 (regularSphericalPolygonAreaP22
            (Real.cos (theta v)) (k v))) := by
      rw [← setSumRangeBijOn_p22 (fun v => max 0 (regularSphericalPolygonAreaP22
        (Real.cos (theta v)) (k v))) hsize.1 j hj, hsplit, hth0]
      refine congrArg (fun s => max 0 (regularSphericalPolygonAreaP22
        (Real.cos 0.797) (k (j 0))) + s) ?_
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : 1 ≤ i ∧ i ≤ n - 1 := Finset.mem_Icc.mp hi
      have hin : i < n := by have := hn; omega
      have hb : j i ∈ ballAnnulus := hV (hmem i (Finset.mem_range.mpr hin))
      rw [hthne i (Finset.mem_range.mpr hin) hi1.1,
        show (‖j i‖ : ℝ) / 4 = ‖j i‖ / 2 / 2 by ring,
        cosg_p22 (‖j i‖ / 2)
          ⟨by linarith [norm_nonneg (j i)], by
            linarith [((ckq_in_ball_annulus (j i)).mp hb).2.1,
              show (2 : ℝ) * h0 < 4 from by norm_num [h0]]⟩]
    rw [hEq]
    exact hasum
  · -- hlsum
    have hun : ∀ v ∈ V, lmfun (hl [0, v]) = lfun (‖v‖ / 2) := by
      intro v hv
      have hb : v ∈ ballAnnulus := hV hv
      have h2b : ‖v‖ ≤ 2 * h0 := ((ckq_in_ball_annulus v).mp hb).2.1
      rw [hl_center_p22, lmfun_eq_lfun_p22 (by linarith)]
    have e1 : (∑ i ∈ Finset.range n, lmfun (hl [0, j i]))
        = setSum V (fun v => lmfun (hl [0, v])) :=
      setSumRangeBijOn_p22 (fun v => lmfun (hl [0, v])) hsize.1 j hj
    have e2 : (∑ i ∈ Finset.range n, lmfun (hl [0, j i]))
        = ∑ i ∈ Finset.range n, lfun (‖j i‖ / 2) :=
      Finset.sum_congr rfl fun i hi => hun (j i) (hmem i hi)
    rw [← e2, e1]
    exact not_le.mp hloc

/-! ### H. `DLWCHEM_full` / `XULJEPR_full`（counting_spheres.hl:7063/:7191）
真定义装配：EXISTS_M_POLYHEDRON（:9784）→ facet 计数（facet_3_facets :9864）
→ polyhedron_edge_sum（:9668）→ 6n-12；POLYHEDRON_FACET_SUM_4Pi（F 组脚手架）
+ FACET_SOL_NN + GOTCJAH（:9241）→ 4π；喂 G 组 `DLWCHEM_VECTOR_sumReal` /
`XULJEPR_VECTOR_sumReal`。继承的 sorryAx 上游即 F 组一处 +
EXISTS_M_POLYHEDRON/polyhedron_edge_sum/GOTCJAH/facet_3_facets 既有记账。 -/

/-- DLWCHEM/XULJEPR 的公共装配层：饱和集 `V'` 与 theta 交给
`EXISTS_M_POLYHEDRON` 造多面体 `P` 与 facet 双射 `f`，再以 `k v = |facets (f v)|`
落实两条和式界（6n-12 与 4π）。 -/
private theorem existsM_polyhedron_sums (V' : Set V3) (theta : V3 → ℝ) (r : ℝ)
    (hV' : V' ⊆ ballAnnulus) (hP' : Packing V')
    (hws : weaklySaturatedP22 V' r (2 * h0))
    (hfin : V'.Finite) (hne : V' ≠ ∅)
    (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (htheta : ∀ v ∈ V', ∀ w ∈ V', v ≠ w → theta v + theta w ≤ arcV 0 v w)
    (hthetapos : ∀ v ∈ V', 0 < theta v ∧ theta v < Real.pi / 2)
    (hn2 : 2 ≤ V'.ncard) :
    ∃ f : V3 → Set V3, ∃ P : Set V3, ∃ b : V3 → ℝ,
      Set.BijOn f V' {c : Set V3 | FacetOf c P} ∧
      polyhedron P ∧ Bornology.IsBounded P ∧ (0 : V3) ∈ interior P ∧
      (∀ v ∈ V', f v = P ∩ {p : V3 | v ⬝ᵥ p = b v}) ∧
      (∀ v ∈ V', rconeGt 0 v (Real.cos (theta v)) ⊆ fchanged (f v)) ∧
      (∀ v ∈ V', 0 < Real.cos (theta v) ∧ Real.cos (theta v) < 1) ∧
      setSum V' (fun v => ((({e : Set V3 | FacetOf e (f v)}).ncard : ℕ) : ℝ)) ≤
        ((6 * V'.ncard - 12 : ℕ) : ℝ) ∧
      setSum V' (fun v => max 0 (regularSphericalPolygonAreaP22
        (Real.cos (theta v)) (({e : Set V3 | FacetOf e (f v)}).ncard))) ≤ 4 * Real.pi := by
  classical
  obtain ⟨b, f, h, P, -, -, hbpos, hpoly, hbdd, hint0, hfbij, hfdef, -, hrc, hcospos⟩ :=
    EXISTS_M_POLYHEDRON V' theta r ((V'.ncard : ℝ)) hV' hP' hws ⟨hfin, rfl⟩ hne hr
      htheta hthetapos
  have hFfin : ({c : Set V3 | FacetOf c P}).Finite :=
    Set.Finite.subset (hfin.image f) fun c hc => hfbij.surjOn hc
  have hFncard : ({c : Set V3 | FacetOf c P}).ncard = V'.ncard := hfbij.ncard_eq.symm
  -- 6n-12 端：polyhedron_edge_sum + cast 处理
  have hps := polyhedron_edge_sum P ((V'.ncard : ℝ)) hbdd hpoly hint0 ⟨hFfin, by rw [hFncard]⟩
    (by exact_mod_cast hn2)
  have hcast : (((6 * V'.ncard - 12 : ℕ) : ℝ)) = (6 : ℝ) * (V'.ncard : ℝ) - 12 := by
    have h12 : (12 : ℕ) ≤ 6 * V'.ncard := by omega
    rw [Nat.cast_sub h12]; push_cast; ring
  -- 逐点：max 0 (rspa (cos θ v) k) ≤ sol 0 (fchanged (f v))（FACET_SOL_NN + GOTCJAH）
  have hver : ∀ v ∈ V', max 0 (regularSphericalPolygonAreaP22 (Real.cos (theta v))
      (({e : Set V3 | FacetOf e (f v)}).ncard)) ≤ sol 0 (fchanged (f v)) := by
    intro v hv
    have hfm : FacetOf (f v) P := hfbij.mapsTo hv
    have hff := facet_3_facets P (f v) hpoly hbdd hint0 hfm
    -- 点积方向归一（HOL 侧 MESON_TAC[DOT_SYM]）
    have hcd : f v = P ∩ {p : V3 | p ⬝ᵥ v = b v} := by
      rw [hfdef v hv]
      congr 1
      exact Set.ext fun p => by simp only [Set.mem_setOf_eq, dotV_comm]
    exact max_le (FACET_SOL_NN P (f v) hpoly hbdd hint0 hfm)
      (GOTCJAH (f v) v (b v) P (fchanged (f v)) (Real.cos (theta v))
        (({e : Set V3 | FacetOf e (f v)}).ncard) hpoly hbdd (hbpos v hv) hint0 hfm rfl
        (hcospos v hv) ⟨hcd, hrc v hv⟩ ⟨hff.1, rfl⟩)
  refine ⟨f, P, b, hfbij, hpoly, hbdd, hint0, hfdef, hrc, hcospos, ?_, ?_⟩
  · -- 6n-12
    have hsum6 : setSum V' (fun v => ((({e : Set V3 | FacetOf e (f v)}).ncard : ℕ) : ℝ))
        = setSum {c : Set V3 | FacetOf c P}
          (fun c => ((({e : Set V3 | FacetOf e c}).ncard : ℕ) : ℝ)) := by
      rw [setSum, dif_pos hfin,
        setSumBijOn_p22 hfin hFfin f (fun c => ((({e : Set V3 | FacetOf e c}).ncard : ℕ) : ℝ))
          hfbij]
    refine le_trans (le_of_eq hsum6) (le_trans ?_ hcast.symm.le)
    simp only [setSum, dif_pos hFfin]
    exact hps
  · -- 4π
    have h4pi : setSum {c : Set V3 | FacetOf c P} (fun c => sol 0 (fchanged c))
        = 4 * Real.pi := POLYHEDRON_FACET_SUM_4Pi P hpoly hbdd hint0
    have hsumle : setSum V' (fun v => max 0 (regularSphericalPolygonAreaP22
        (Real.cos (theta v)) (({e : Set V3 | FacetOf e (f v)}).ncard)))
        ≤ setSum V' (fun v => sol 0 (fchanged (f v))) := setSum_le_p22 hfin hver
    have heq : setSum V' (fun v => sol 0 (fchanged (f v)))
        = setSum {c : Set V3 | FacetOf c P} (fun c => sol 0 (fchanged c)) := by
      rw [setSum, dif_pos hfin,
        setSumBijOn_p22 hfin hFfin f (fun c => sol 0 (fchanged c)) hfbij]
    refine le_trans hsumle ?_
    rw [heq, h4pi]

/-- HOL `DLWCHEM`（counting_spheres.hl:7063）真定义版装配：LMFUN 13 ≤、
SATURATE 饱和扩张 V'（¬local V' 继承）、theta 角条件（YSSKQOY_VECTOR）与
正性（THETA_BOUNDS）→ 装配层 → n' < 16 → 回传 W 三分。 -/
theorem DLWCHEM_full (V : Set V3) (hP : Packing V) (hpa : packIneqDefAP22)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := by
  classical
  have hfin : V.Finite := fat_lemma1 V hP hV
  have h13 : 13 ≤ V.ncard := LMFUN_INEQ_CENTER_IMP_13 V hfin hV hloc
  -- 饱和扩张：种子 ∅，r = 2
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, -, hV'loc, hV'13⟩ :=
    SATURATE_BALL_ANNULUS V ∅ 2 hP hV hloc (Set.empty_subset _)
      ⟨le_refl 2, show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0]⟩
      fun a w ha _ _ => absurd ha (Set.notMem_empty a)
  -- theta 角条件 + 正性
  have hangle : ∀ v ∈ V', ∀ w ∈ V', v ≠ w →
      (acs (‖v‖ / 4) - Real.pi / 6) + (acs (‖w‖ / 4) - Real.pi / 6) ≤ arcV 0 v w := by
    intro v hv w hw hvw
    exact YSSKQOY_VECTOR v w (fun z => acs (‖z‖ / 4) - Real.pi / 6) (hV'a hv) (hV'a hw)
      hvw (le_of_not_gt fun h => hvw (hV'p v hv w hw h)) rfl
  have htpos : ∀ v ∈ V', 0 < (acs (‖v‖ / 4) - Real.pi / 6) ∧
      (acs (‖v‖ / 4) - Real.pi / 6) < Real.pi / 2 := fun v hv =>
    THETA_BOUNDS v (fun z => acs (‖z‖ / 4) - Real.pi / 6) (hV'a hv) rfl
  obtain ⟨f, P, b, hfbij, hpoly, hbdd, hint0, hfdef, hrc, hcospos, hksum, hasum⟩ :=
    existsM_polyhedron_sums V' (fun v => acs (‖v‖ / 4) - Real.pi / 6) 2 hV'a hV'p hV'ws
      hV'fin (fun he => by rw [he] at hV'13; simp at hV'13)
      ⟨le_refl 2, show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0]⟩ hangle htpos (by omega)
  -- 计数收尾：n' < 16 → n ≤ n' < 16 与 13 ≤ n
  have hn16 : V'.ncard < 16 :=
    DLWCHEM_VECTOR_sumReal (fun v => ({e : Set V3 | FacetOf e (f v)}).ncard) V' V'.ncard
      (fun v => acs (‖v‖ / 4) - Real.pi / 6) hpa rfl
      (fun v hv => (facet_3_facets P (f v) hpoly hbdd hint0 (hfbij.mapsTo hv)).2)
      (by omega) ⟨hV'fin, rfl⟩ hV'a hksum hasum hV'loc
  have hV16 : V.ncard < 16 := lt_of_le_of_lt (Set.ncard_le_ncard hWV hV'fin) hn16
  omega

/-- HOL `XULJEPR`（counting_spheres.hl:7191）真定义版装配：种子 {v0}、
r = 2·h0 的饱和扩张；隔离条件回传 far，theta 在 v0 取 0.797
（YSSKQOY_VECTOR2_ALT），喂 XULJEPR_VECTOR_sumReal 得 False。 -/
theorem XULJEPR_full (V : Set V3) (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hpa : packIneqDefAP22)
    (hv : ∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v) :
    localAnnulusInequality V := by
  classical
  by_contra hloc
  obtain ⟨v0, hv0V, hv0n, hfar⟩ := hv
  have hfin : V.Finite := fat_lemma1 V hP hV
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, hV'sep, hV'loc, hV'13⟩ :=
    SATURATE_BALL_ANNULUS V {v0} (2 * h0) hP hV hloc
      (fun a ha => by rw [Set.mem_singleton_iff.mp ha]; exact hv0V)
      ⟨show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0], le_refl _⟩
      (by
        intro a w ha hw hlt
        have ha0 : a = v0 := Set.mem_singleton_iff.mp ha
        subst ha0
        by_contra hne
        have hle : 2 * h0 ≤ dist w a := hfar w hw fun he => hne he.symm
        rw [dist_comm a w] at hlt
        exact absurd hlt (not_lt.mpr hle))
  -- 隔离条件 → far（新点近于 2·h0 必为 v0 自身）
  have hfarV' : ∀ w ∈ V', w ≠ v0 → 2 * h0 ≤ dist w v0 := by
    intro w hw' hne
    by_contra hlt
    exact hne (hV'sep v0 w (Set.mem_singleton v0) hw'
      (show dist v0 w < 2 * h0 from by rw [dist_comm]; exact not_le.mp hlt)).symm
  have hangle : ∀ v ∈ V', ∀ w ∈ V', v ≠ w →
      ((if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) +
        (if w = v0 then (0.797 : ℝ) else acs (‖w‖ / 4) - Real.pi / 6) ≤ arcV 0 v w) := by
    intro v hv w hw hvw
    exact YSSKQOY_VECTOR2_ALT V' v w v0
      (fun z => if z = v0 then (0.797 : ℝ) else acs (‖z‖ / 4) - Real.pi / 6)
      hV'a hV'p hv hw (hWV hv0V) hvw hfarV' hpa hv0n rfl
  have htpos : ∀ v ∈ V', 0 < (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) ∧
      (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) < Real.pi / 2 := by
    intro v hv
    show 0 < (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) ∧
      (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) < Real.pi / 2
    by_cases hv0 : v = v0
    · rw [if_pos hv0]
      exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    · rw [if_neg hv0]
      exact THETA_BOUNDS v (fun z => acs (‖z‖ / 4) - Real.pi / 6) (hV'a hv) rfl
  obtain ⟨f, P, b, hfbij, hpoly, hbdd, hint0, hfdef, hrc, hcospos, hksum, hasum⟩ :=
    existsM_polyhedron_sums V'
      (fun z => if z = v0 then (0.797 : ℝ) else acs (‖z‖ / 4) - Real.pi / 6) (2 * h0)
      hV'a hV'p hV'ws hV'fin (fun he => by rw [he] at hV'13; simp at hV'13)
      ⟨show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0], le_refl _⟩ hangle htpos (by omega)
  exact (XULJEPR_VECTOR_sumReal (fun v => ({e : Set V3 | FacetOf e (f v)}).ncard) V' V'.ncard
      (fun z => if z = v0 then (0.797 : ℝ) else acs (‖z‖ / 4) - Real.pi / 6) v0 hpa
      (hWV hv0V) rfl (by omega) hv0n
      (fun v hv => (facet_3_facets P (f v) hpoly hbdd hint0 (hfbij.mapsTo hv)).2)
      ⟨hV'fin, rfl⟩ hV'a hksum hasum hV'loc).elim

/-! ### I. SF 换桩桥：给定 `∀ U, localAnnulusInequalityP22 U ↔ localAnnulusInequality U`，
:10095/:10101 既有语句即得真证明——SF 把 :302 桩换成本体后零成本闭合。 -/

/-- DLWCHEM 的 SF 换桩桥（stub → 真定义）。 -/
theorem DLWCHEM_of_stub_bridge (V : Set V3) (hP : Packing V) (hpa : packIneqDefAP22)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequalityP22 V)
    (hiff : ∀ U : Set V3, localAnnulusInequalityP22 U ↔ localAnnulusInequality U) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 :=
  DLWCHEM_full V hP hpa hV fun h => hloc ((hiff V).2 h)

/-- XULJEPR 的 SF 换桩桥（真定义 → stub）。 -/
theorem XULJEPR_of_stub_bridge (V : Set V3) (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hpa : packIneqDefAP22)
    (hv : ∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v)
    (hiff : ∀ U : Set V3, localAnnulusInequalityP22 U ↔ localAnnulusInequality U) :
    localAnnulusInequalityP22 V :=
  (hiff V).2 (XULJEPR_full V hP hV hpa hv)


open Classical in
/-- HOL `DLWCHEM_VECTOR_sum` (counting_spheres.hl:6814). GIANT. -/
theorem DLWCHEM_VECTOR_sum (k : V3 → ℕ) (theta : V3 → ℝ)
    (hpa : packIneqDefAP22)
    (htheta : (fun v => acs (‖v‖ / 4) - Real.pi / 6) = theta)
    (hk : ∀ v ∈ V, 3 ≤ k v) (hn : 12 < n)
    (hsize : V.Finite ∧ V.ncard = n) (hV : V ⊆ ballAnnulus)
    (hksum : ∑ v ∈ hsize.1.toFinset, (k v : ℝ) ≤ 6 * n - 12)
    (hasum : ∑ v ∈ hsize.1.toFinset,
        max 0 (regularSphericalPolygonAreaP22 (Real.cos (theta v)) (k v)) ≤ 4 * Real.pi)
    (hloc : ¬ localAnnulusInequalityP22 V) : n < 16 := by
  have hncard : (V.ncard : ℝ) = n := hsize.2
  have hnN : 12 < V.ncard := by
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    rw [hncard]; exact hn
  have hcast : ((6 * V.ncard - 12 : ℕ) : ℝ) = 6 * n - 12 := by
    have h12 : (12 : ℕ) ≤ 6 * V.ncard := by omega
    rw [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, hncard]; ring
  have hksum' : setSum V (fun v => (k v : ℝ)) ≤ ((6 * V.ncard - 12 : ℕ) : ℝ) := by
    rw [setSum, dif_pos hsize.1, hcast]; exact hksum
  have hasum' : setSum V (fun v => max 0 (regularSphericalPolygonAreaP22
      (Real.cos (theta v)) (k v))) ≤ 4 * Real.pi := by
    rw [setSum, dif_pos hsize.1]; exact hasum
  have hres : V.ncard < 16 := DLWCHEM_VECTOR_sumReal k V V.ncard theta hpa htheta hk
    hnN ⟨hsize.1, rfl⟩ hV hksum' hasum' (fun h => hloc h)
  rw [← hncard]
  exact Nat.cast_lt (α := ℝ).mpr hres


open Classical in
/-- HOL `XULJEPR_VECTOR_sum` (counting_spheres.hl:6905). GIANT. -/
theorem XULJEPR_VECTOR_sum (k : V3 → ℕ) (V : Set V3) (n : ℝ) (theta : V3 → ℝ)
    (v0 : V3) (hpa : packIneqDefAP22) (hv0 : v0 ∈ V)
    (htheta : (fun v => if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) = theta)
    (hn : 12 < n) (hv0n : ‖v0‖ = 2) (hk : ∀ v ∈ V, 3 ≤ k v)
    (hsize : V.Finite ∧ V.ncard = n) (hV : V ⊆ ballAnnulus)
    (hksum : ∑ v ∈ hsize.1.toFinset, (k v : ℝ) ≤ 6 * n - 12)
    (hasum : ∑ v ∈ hsize.1.toFinset,
        max 0 (regularSphericalPolygonAreaP22 (Real.cos (theta v)) (k v)) ≤ 4 * Real.pi)
    (hloc : ¬ localAnnulusInequalityP22 V) : False := by
  have hncard : (V.ncard : ℝ) = n := hsize.2
  have hnN : 12 < V.ncard := by
    refine (Nat.cast_lt (α := ℝ)).mp ?_
    rw [hncard]; exact hn
  have hcast : ((6 * V.ncard - 12 : ℕ) : ℝ) = 6 * n - 12 := by
    have h12 : (12 : ℕ) ≤ 6 * V.ncard := by omega
    rw [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, hncard]; ring
  have hksum' : setSum V (fun v => (k v : ℝ)) ≤ ((6 * V.ncard - 12 : ℕ) : ℝ) := by
    rw [setSum, dif_pos hsize.1, hcast]; exact hksum
  have hasum' : setSum V (fun v => max 0 (regularSphericalPolygonAreaP22
      (Real.cos (theta v)) (k v))) ≤ 4 * Real.pi := by
    rw [setSum, dif_pos hsize.1]; exact hasum
  exact XULJEPR_VECTOR_sumReal k V V.ncard theta v0 hpa hv0 htheta hnN hv0n hk
    ⟨hsize.1, rfl⟩ hV hksum' hasum' (fun h => hloc h)


/-- HOL `DLWCHEM` (counting_spheres.hl:7063): the saturated annulus packing has
13, 14 or 15 points. GIANT (the counting endgame). SF-43: 迁至桥/Real 版之后（原 :10099 带）。 -/
theorem DLWCHEM (V : Set V3) (hP : Packing V) (hpa : packIneqDefAP22)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequalityP22 V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 :=
  DLWCHEM_of_stub_bridge V hP hpa hV hloc fun U => ⟨fun h => h, fun h => h⟩


/-- HOL `XULJEPR` (counting_spheres.hl:7191): a unit-diameter center forces the
local annulus inequality. GIANT. SF-43: 迁至桥/Real 版之后（原 :10105 带）。 -/
theorem XULJEPR (V : Set V3) (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hpa : packIneqDefAP22)
    (hv : ∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v) :
    localAnnulusInequalityP22 V :=
  XULJEPR_of_stub_bridge V hP hV hpa hv fun U => ⟨fun h => h, fun h => h⟩


end Kepler.Text
