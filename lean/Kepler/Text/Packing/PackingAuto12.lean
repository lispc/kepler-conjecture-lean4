/-
Kepler/Text/PackingAuto12.lean — port of flyspeck `scripts/packing/marchal2.hl`
(6603 lines; the mcell4 / flat-sheet support machinery: radial annotations,
closedness/measurability of cells and cones, omega_list/mxi explicit forms,
convex-hull splitting, projections, affine-hull algebra, left_action_list).

HOL source file map (marchal2.hl line numbers):
  AFF_GE_2_2:57  MEASURABLE_ROGERS:68  CONVEX_RCONE_GE:90
  FINITE_PERMUTE_3:163  FINITE_PERMUTE_4:166  DIHV_SYM:194
  RCONE_GT_SUBSET_RCONE_GE:255  MCELL_EXPLICIT:262
  EVENTUALLY_RADIAL_EMPTY:291  EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET:306
  CLOSED_CONVEX_HULL_FINITE:349  CLOSED_ROGERS:355
  CLOSED_SET_OF_LIST_KY_LEMMA_1:376  CLOSED_SET_OF_LIST_KY_LEMMA_2:396
  CLOSED_RCONE_GE:413  BARV_IMP_HL_1_POS_LT:487  CLOSED_MCELL:541
  BARV_IMP_u0_IN_V:609  ROGERS_INTER_V_LEMMA:626  CONVEX_HULL_4:669
  REAL_LE_DIV_SIMPLIFY_KY_LEMMA:681
  EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1:697
  U0_NOT_IN_CONVEX_HULL_FROM_ROGERS:1014  RADIAL_VS_RADIAL_NORM:1151
  EVENTUALLY_RADIAL_INTER:1161  SET_EQ_LEMMA:1242  SET_OF_0_TO_3:1245
  SET_OF_0_TO_2:1260  ZERO_LT_SQRT_2:1273  RCONE_GE_TRANS:1284
  RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA:1302
  RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE:1440
  OMEGA_LIST_1_EXPLICIT_NEW:1693  IN_SET_IMP_IN_CONVEX_HULL_SET:1724
  CONVEX_HULL_BREAK_KY_LEMMA:1737  CONVEX_HULL_4_SUBSET_AFF_GE_2_2:2002
  AFF_INDEPENDENT_SET_OF_LIST_BARV:2117
  VORONOI_LIST_3_SINGLETON_EXPLICIT:2231  SIMPLEX_FURTHEST_LT_2:2393
  DIST_BETWEEN_FURTHEST_LT:2424  ROGERS_EXPLICIT:2445
  SEGMENT_INTER_CBALL_LEMMA:2481  CLOSEST_POINT_SING:2502  MXI_EXPLICIT:2516
  CONVEX_HULL_4_IMP_2_2:2864  MXI_EXPLICIT_OLD:2932  proj_point:2942 (def)
  projection_proj_point:2945  PRO_EXP:2949  BETWEEN_PROJ_POINT:2955
  PARALLEL_PROJECTION:2971  OMEGA_LIST_TRUNCATE_1_NEW1:3027
  OMEGA_LIST_TRUNCATE_1_NEW2:3037  OMEGA_LIST_TRUNCATE_2_NEW1:3045
  IN_AFFINE_KY_LEMMA1:3055  AFFINE_SUBSET_KY_LEMMA:3065
  TRANSLATE_AFFINE_KY_LEMMA1:3076  IN_AFFINE_HULL_KY_LEMMA3:3097
  IN_AFFINE_HULL_KY_LEMMA3_alt:3130  IN_AFFINE_HULL_3_KY_LEMMA2:3142
  SUM_CLAUSES_alt:3163  SUM_DIS4:3168  CARD4_IMP_DISTINCT:3225
  VSUM_CLAUSES_alt:3233  VSUM_DIS4:3237  AFFINE_DEPENDENT_KY_LEMMA1:3294
  IN_2_2_IMP_CONVEX_HULL_4:3410  BETWEEN_TRANS_3_CASES:3425
  OMEGA_LIST_UP_TO_2:3520  CONVEX_HULL_KY_LEMMA_5:3536
  KY_PERMUTES_2_PERMUTES_3:3665  TABLE_4:3673  MEM_LEFT_ACTION_LIST_2:3684
  SET_OF_LIST_LEFT_ACTION_LIST_2:3780  OMEGA_LIST_2_EXPLICIT_NEW:3788
  INTER_RCONE_GE_IMP_BETWEEN_PROJ_POINT:3819
  INTER_RCONE_GE_LT_lemma:3863  INTER_RCONE_GE_LE_lemma:4162
  LEFT_ACTION_LIST_PROPERTIES:4460  MEM_LEFT_ACTION_LIST_3:5557
  SET_OF_LIST_LEFT_ACTION_LIST_3:5653  LEFT_ACTION_LIST_1_EXPLICIT:5663
  LEFT_ACTION_LIST_1_PROPERTIES:5848  NUMSEG_012:6444
  SET_OF_LIST_TRUN2_LEFT_ACTION_LIST2:6452  SQRT2_LT_2:6594
  (also the alias `INTER_RCONE_GE_dist_lemma1:4156 := INTER_RCONE_GE_LT_lemma`,
  stated below as a derived lemma, and the proof-tactic bundles
  TRUONG_SET_TAC:172 / PRESET_TAC:177 / allthms:175, which are HOL tactic
  scaffolding and intentionally not ported.)

Encoding notes:
  - HOL `real^3` ↔ `V3` (Kepler.Geom), `real^N` statements restricted to `V3`
    where the Kepler API fixes the type (noted per-theorem).
  - `measurable S` ↔ `MeasurableSet S` (PackingAuto10.MEASURABLE_MCELL style).
  - `between x (a,b)` ↔ `x ∈ segment ℝ a b` (closed segment; Polytope.lean).
  - HOL `projection e x` (project x onto span e) does not exist in Kepler;
    Kepler.Text.PackingAuto5.projection v d = v - ((v⬝ᵥd)/(d⬝ᵥd)) • d.
    We reconstruct BOTH HOL notions privately:
      projHL e x      = x - projection x e           (HOL `projection e x`)
      proj_point e x  = x - projHL e x               (HOL `proj_point`, the
        one new_definition of marchal2.hl:2942; the component of x along e).
    PRO_EXP confirms the explicit form.
  - `sum`/`vsum` over sets ↔ Finset sums; SUM_DIS4/VSUM_DIS4 are stated over
    Finsets (HOL `CARD {x,y,z,t} = 4` hypothesis kept).
  - `p permutes s` ↔ `Kepler.Text.permutes` (PackingAuto2), the POINTWISE
    encoding `∀ x, x ∈ s ↔ p x ∈ s`. Caveat documented in PackingAuto10: this
    weak encoding does not force `p` to fix the complement of `s`, so
    statements that (as in HOL, with the complement-fixing `permutes`) count
    permutations of `s`, or consume values of `p`/`inverse p` outside `s`,
    are FALSE as encoded; they are stated faithfully and sorried with a
    caveat note.
  - RECONSTRUCTED DEFS: the radial annotation kit of marchal2
    (`radial`, `radial_norm`, `eventually_radial`) is defined in a flyspeck
    file ABSENT from this export. Reconstructed here as private `_p12` defs
    from their five usage sites below, matching the standard flyspeck shapes:
      radial r x C          := 0 ≤ r ∧ ∀ ε > 0, ∃ u, r ≤ dist u x ∧
                               dist u x ≤ r + ε ∧ u ∉ C
      radial_norm r x C     := 0 ≤ r ∧ ∀ ε > 0, ∃ u, dist u x ∈ [r, r+ε] ∧
                               u ∉ C   (so RADIAL_VS_RADIAL_NORM is
                               essentially definitional)
      eventually_radial x C := ∃ r, radial r x C
    The "u ∉ C" orientation is forced by EVENTUALLY_RADIAL_EMPTY:291 and
    EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET:306 (both proved honestly below).
  - `mcell_set`: NOT USED anywhere in this export of marchal2.hl (checked by
    grep); the dispatch constants mcell0..mcell4/mcell it would collect are
    public in PackingAuto2 (:316-:359) and `mcellSet` itself is public at
    PackingAuto2:363. No private reconstruction was therefore necessary;
    MCELL_EXPLICIT below is proved from `Kepler.Text.mcell` directly.
-/

module

public import Kepler.Text.Packing.PackingAuto2
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.PackingAuto6
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Reconstructed radial annotations (defining file absent from export) -/

/-- HOL `radial r x C` (reconstruction; see file header). -/
def radial_p12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, r ≤ dist u x ∧ dist u x ≤ r + ε ∧ u ∉ C

/-- HOL `radial_norm r x C` (reconstruction; see file header). -/
def radialNorm_p12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, dist u x ∈ Icc r (r + ε) ∧ u ∉ C

/-- HOL `eventually_radial x C` (reconstruction; see file header). -/
def eventuallyRadial_p12 (x : V3) (C : Set V3) : Prop := ∃ r, radial_p12 r x C

/-! ## Private helper kit -/

/-- HOL `projection e x` reconstruction (see file header). -/
def projHL (e x : V3) : V3 := projection x e

/-- `convex hull {a, b} = segment ℝ a b`. -/
private theorem p12_hull_pair (a b : V3) : convexHull ℝ {a, b} = segment ℝ a b := by
  refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · refine convexHull_min (fun w hw => ?_) (convex_segment (𝕜 := ℝ) a b) hz
    rcases hw with rfl | hw'
    · exact left_mem_segment ℝ _ _
    · rw [hw']
      exact right_mem_segment ℝ _ _
  · rcases hz with ⟨u, w, hu, hw, huw, rfl⟩
    have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b} : Set V3))
    exact hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      hu hw huw

/-- A finite set's `toFinset` is determined by its elements. -/
private theorem p12_finite_toFinset_eq {S : Set V3} {hS : S.Finite} {T : Finset V3}
    (h : S = (T : Set V3)) : hS.toFinset = T := by
  refine Finset.coe_inj.1 ?_
  rw [hS.coe_toFinset, h]

/-- A vertex of `s` lies in `affGe s t` (finite `s ∪ t`). -/
private theorem p12_mem_affGe_vertex {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := by
    simpa [Set.Finite.mem_toFinset] using Set.mem_union_left _ hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_, ?_, ?_⟩
  · show v = ∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0) • p
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) • p = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp
  · intro p hp
    by_cases hpv : p = v <;> simp [hpv]
  · show (∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0)) = 1
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp

/-- A vertex of `t` lies in `affGe s t` (finite `s ∪ t`). -/
private theorem p12_mem_affGe_vertex_t {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ t) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := by
    simpa [Set.Finite.mem_toFinset] using Set.mem_union_right _ hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_, ?_, ?_⟩
  · show v = ∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0) • p
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) • p = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp
  · intro p hp
    by_cases hpv : p = v <;> simp [hpv]
  · show (∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0)) = 1
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v →
        (if p = v then (1:ℝ) else 0) = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp

/-- `affGe s t` is convex for finite `s ∪ t` (blends of admissible weight
functions are admissible). -/
private theorem p12_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  simp only [affGe, Affsign, Set.mem_setOf_eq] at hx hy
  obtain ⟨f1, _, hx1, hx2, hx3⟩ := hx
  obtain ⟨f2, _, hy1, hy2, hy3⟩ := hy
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_, ?_, ?_⟩
  · have key : ∀ (g : V3 → ℝ) (c : ℝ), ∑ q ∈ hfin.toFinset, (c * g q) • q
        = c • ∑ q ∈ hfin.toFinset, g q • q := by
      intro g c
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [smul_smul]
    have hsum1 : ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q) • q
        = ∑ q ∈ hfin.toFinset, ((a * f1 q) • q + (b * f2 q) • q) := by
      exact Finset.sum_congr rfl fun q _ => by rw [add_smul]
    rw [hsum1, Finset.sum_add_distrib, key, key, hx1, hy1]
  · intro p hp
    have h1 : 0 ≤ f1 p := hx2 p hp
    have h2 : 0 ≤ f2 p := hy2 p hp
    show 0 ≤ a * f1 p + b * f2 p
    exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  · show (∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)) = 1
    have h3' : ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)
        = a * ∑ q ∈ hfin.toFinset, f1 q + b * ∑ q ∈ hfin.toFinset, f2 q := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h3', hx3, hy3]
    simp
    linarith

/-! ## marchal2.hl:57 AFF_GE_2_2 -/

/-- HOL `AFF_GE_2_2` (marchal2.hl:57): explicit weight characterization of
`aff_ge {x,v} {w,z}` under disjointness of the two pairs. -/
theorem AFF_GE_2_2 (x v w z : V3) (hdis : Disjoint ({x, v} : Set V3) ({w, z} : Set V3)) :
    affGe {x, v} {w, z} =
      {y : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • w + t4 • z} := by
  have hxd : x ≠ w := by
    intro e
    have h1 : (x : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (x : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hxz : x ≠ z := by
    intro e
    have h1 : (x : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (x : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hvd : v ≠ w := by
    intro e
    have h1 : (v : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (v : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hvz : v ≠ z := by
    intro e
    have h1 : (v : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (v : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hf1 : ({x, v} : Set V3).Finite := by simp
  have hf2 : ({w, z} : Set V3).Finite := by simp
  have hfinUV : (({x, v} : Set V3) ∪ {w, z}).Finite := hf1.union hf2
  ext y
  simp only [affGe, Affsign, Set.mem_setOf_eq, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hfin, hy, hneg, hsum⟩
    rcases eq_or_ne x v with rfl | hxv
    · rcases eq_or_ne w z with rfl | hwz
      · -- x = v, w = z : F = {x, w}
        have hF' : hfin.toFinset = insert x (insert w (∅ : Finset V3)) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw : x ∉ (insert w (∅ : Finset V3)) := by simp [hxz]
        rw [hy, hF', Finset.sum_insert hxw,
          Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
        refine ⟨f x, 0, f w, 0, hneg w (by simp), by simp, ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxw,
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp
        · simp [add_assoc]
      · -- x = v, w ≠ z : F = {x, w, z}
        have hF' : hfin.toFinset = insert x (insert w (insert z (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw' : x ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hxd, hxz, hwz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        rw [hy, hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
          Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
        refine ⟨f x, 0, f w, f z, hneg w (by simp), hneg z (by simp), ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
            Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp
          linarith
        · simp [add_assoc]
    · rcases eq_or_ne w z with rfl | hwz
      · -- x ≠ v, w = z : F = {x, v, z}
        have hF' : hfin.toFinset = insert x (insert v (insert w (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (∅ : Finset V3))) := by
          simp [hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (∅ : Finset V3)) := by simp [hvd]
        rw [hy, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
          Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
        refine ⟨f x, f v, f w, 0, hneg w (by simp), by simp, ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp
          linarith
        · simp [add_assoc]
      · -- all four distinct : F = {x, v, w, z}
        have hF' : hfin.toFinset =
            insert x (insert v (insert w (insert z (∅ : Finset V3)))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (insert z (∅ : Finset V3)))) := by
          simp [hxd, hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hvd, hvz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        rw [hy, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
          Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
        refine ⟨f x, f v, f w, f z, hneg w (by simp), hneg z (by simp), ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp
          linarith
        · simp [add_assoc]
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, htsum, hty⟩
    rcases eq_or_ne x v with rfl | hxv
    · rcases eq_or_ne w z with rfl | hwz
      · -- x = v, w = z : F = {x, w}
        have hF' : hfinUV.toFinset = insert x (insert w (∅ : Finset V3)) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw : x ∉ (insert w (∅ : Finset V3)) := by simp [hxz]
        refine ⟨fun p => if p = x then t1 + t2 else if p = w then t3 + t4 else 0,
          hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxw,
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm]
        · intro p hp
          have hpw : p = w := by simpa using hp
          rw [hpw]
          simp [hxd.symm]
          exact add_nonneg ht3 ht4
        · rw [hF', Finset.sum_insert hxw,
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [hxd.symm]
          linarith
      · -- x = v, w ≠ z : F = {x, w, z}
        have hF' : hfinUV.toFinset = insert x (insert w (insert z (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw' : x ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hxd, hxz, hwz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        refine ⟨fun p => if p = x then t1 + t2 else if p = w then t3 else
          if p = z then t4 else 0, hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
            Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm, hxz.symm, hwz.symm, hvd.symm,
            hvz.symm]
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hp
          rcases hp with rfl | rfl <;>
            simp [hxd.symm, hwz.symm, hxz.symm, hvz.symm, hvd.symm, ht3, ht4,
              add_nonneg]
        · rw [hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
            Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [hxd.symm, hxz.symm, hwz.symm, hvd.symm, hvz.symm]
          linarith
    · rcases eq_or_ne w z with rfl | hwz
      · -- x ≠ v, w = z : F = {x, v, w}
        have hF' : hfinUV.toFinset = insert x (insert v (insert w (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (∅ : Finset V3))) := by
          simp [hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (∅ : Finset V3)) := by simp [hvd]
        refine ⟨fun p => if p = x then t1 else if p = v then t2 else
          if p = w then t3 + t4 else 0, hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm, hxv.symm, hxz.symm, hvd.symm,
            hvz.symm]
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hp
          rcases hp with rfl | rfl <;>
            simp [hxd.symm, hxv.symm, hxz.symm, hvz.symm, hvd.symm, ht3, ht4,
              add_nonneg]
        · rw [hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [hxd.symm, hxv.symm, hxz.symm, hvz.symm, hvd.symm]
          linarith
      · -- all four distinct : F = {x, v, w, z}
        have hF' : hfinUV.toFinset =
            insert x (insert v (insert w (insert z (∅ : Finset V3)))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (insert z (∅ : Finset V3)))) := by
          simp [hxd, hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hvd, hvz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        refine ⟨fun p => if p = x then t1 else if p = v then t2 else
          if p = w then t3 else if p = z then t4 else 0, hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm, hxv.symm, hxz.symm, hvz.symm,
            hwz.symm, hvd.symm]
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hp
          rcases hp with rfl | rfl <;>
            simp [hxd.symm, hxv.symm, hwz.symm, hxz.symm, hvz.symm, hvd.symm,
              ht3, ht4]
        · rw [hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [hxd.symm, hxv.symm, hxz.symm, hvz.symm, hwz.symm, hvd.symm]
          linarith

/-! ## marchal2.hl:68 MEASURABLE_ROGERS -/

/-- A `barV` list's Rogers simplex is a hull of finitely many points. -/
private theorem p12_rogers_finite (V : Set V3) (ul : List V3) (hb : barV V 3 ul) :
    (omegaListN V ul '' {j : ℕ | j < ul.length}).Finite := by
  have h4 : ul.length = 4 := hb.1
  have hset : {j : ℕ | j < ul.length} = {0, 1, 2, 3} := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  refine Set.Finite.image _ ?_
  rw [hset]
  exact by simp

/-- HOL `MEASURABLE_ROGERS` (marchal2.hl:68): `measurable (rogers V ul)`,
rendered as `MeasurableSet`. -/
theorem MEASURABLE_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    MeasurableSet (rogers V ul) := by
  have hc : IsClosed (convexHull ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})) :=
    (Set.Finite.isCompact_convexHull ℝ (p12_rogers_finite V ul hb)).isClosed
  rw [rogers]
  exact IsClosed.measurableSet hc

/-! ## marchal2.hl:90 CONVEX_RCONE_GE -/

/-- HOL `CONVEX_RCONE_GE` (marchal2.hl:90; stated for `real^N` in HOL,
restricted to `V3` per the Kepler `rconeGe` API). -/
theorem CONVEX_RCONE_GE (a : V3) (b : V3) (r : ℝ) (hr : 0 ≤ r) :
    Convex ℝ (rconeGe a b r) := by
  intro x hx y hy u v hu hv huv
  simp only [rconeGe, Set.mem_setOf_eq] at hx hy ⊢
  have hdba : 0 ≤ dist b a := dist_nonneg
  have hsub : u • x + v • y - a = u • (x - a) + v • (y - a) := by
    rw [smul_sub, smul_sub]
    have h1 : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
    conv_lhs => rw [h1]
    abel
  have hdist : dist (u • x + v • y) a ≤ u * dist x a + v * dist y a := by
    have key : dist (u • x + v • y) a = ‖u • (x - a) + v • (y - a)‖ := by
      rw [dist_eq_norm, hsub]
    rw [key]
    calc ‖u • (x - a) + v • (y - a)‖
        ≤ ‖u • (x - a)‖ + ‖v • (y - a)‖ := norm_add_le _ _
      _ = u * dist x a + v * dist y a := by
          simp [norm_smul, Real.norm_eq_abs, dist_eq_norm, abs_of_nonneg hu,
            abs_of_nonneg hv]
  show dist (u • x + v • y) a * dist b a * r ≤ (u • x + v • y - a) ⬝ᵥ (b - a)
  have hxN : x ⬝ᵥ b - a ⬝ᵥ b - (x ⬝ᵥ a - a ⬝ᵥ a) ≥ dist x a * dist b a * r := by
    simpa [inner_sub_left] using hx
  have hyN : y ⬝ᵥ b - a ⬝ᵥ b - (y ⬝ᵥ a - a ⬝ᵥ a) ≥ dist y a * dist b a * r := by
    simpa [inner_sub_left] using hy
  calc (u • x + v • y - a) ⬝ᵥ (b - a)
      = u * (x ⬝ᵥ b - a ⬝ᵥ b - (x ⬝ᵥ a - a ⬝ᵥ a))
        + v * (y ⬝ᵥ b - a ⬝ᵥ b - (y ⬝ᵥ a - a ⬝ᵥ a)) := by simp [hsub]; ring
    _ ≥ u * (dist x a * dist b a * r) + v * (dist y a * dist b a * r) := by
          have e1 : u * (x ⬝ᵥ b - a ⬝ᵥ b - (x ⬝ᵥ a - a ⬝ᵥ a))
              ≥ u * (dist x a * dist b a * r) :=
                mul_le_mul_of_nonneg_left hxN hu
          have e2 : v * (y ⬝ᵥ b - a ⬝ᵥ b - (y ⬝ᵥ a - a ⬝ᵥ a))
              ≥ v * (dist y a * dist b a * r) :=
                mul_le_mul_of_nonneg_left hyN hv
          linarith
    _ = (u * dist x a + v * dist y a) * (dist b a * r) := by ring
    _ ≥ dist (u • x + v • y) a * (dist b a * r) := by
          have h := mul_le_mul_of_nonneg_left hdist (mul_nonneg hdba hr)
          linarith [h, mul_comm (dist b a * r) (u * dist x a + v * dist y a),
            mul_comm (dist b a * r) (dist (u • x + v • y) a)]
    _ = dist (u • x + v • y) a * dist b a * r := by ring

/-! ## marchal2.hl:163 / :166 FINITE_PERMUTE_3 / FINITE_PERMUTE_4 -/

/-- HOL `FINITE_PERMUTE_3` (marchal2.hl:163): finiteness of the symmetric
group on `{0,1,2}`. FIDELITY-FIX 2026-09-19: HOL `permutes` (Library/perms.ml)
is complement-fixing, so the faithful set-builder is the tail-fixed
permutations `∀ j ≥ 3, p j = j` (the old pointwise-`permutes` set-builder
was infinite, hence false as encoded). -/
theorem FINITE_PERMUTE_3 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 3 ≤ j → p j = j} := by
  classical
  set S0 : Set ℕ := ({0, 1, 2} : Set ℕ) with hS0
  have hin : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 3 ≤ j → p j = j) →
      ∀ i : ℕ, i ≤ 2 → p i ∈ S0 := by
    intro p hp i hi
    by_contra hcon
    simp only [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
    have h3 : 3 ≤ p i := by omega
    have hfix : p i = p (p i) := (hp (p i) h3).symm
    have hij : i = p i := Equiv.injective p hfix
    omega
  have hf2 : S0.Finite := by simp [hS0]
  have hfp : ((S0 ×ˢ S0) ×ˢ S0).Finite := (hf2.prod hf2).prod hf2
  haveI := hfp.to_subtype
  have hmem : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 3 ≤ j → p j = j) →
      ((⟨⟨p 0, p 1⟩, p 2⟩ : (ℕ × ℕ) × ℕ) ∈ ((S0 ×ˢ S0) ×ˢ S0)) :=
    fun p hp => Set.mem_prod.mpr (And.intro
      (Set.mem_prod.mpr (And.intro (hin p hp 0 (by omega)) (hin p hp 1 (by omega))))
      (hin p hp 2 (by omega)))
  refine Finite.of_injective
    (f := fun p : {p : Equiv.Perm ℕ | ∀ j : ℕ, 3 ≤ j → p j = j} =>
      (⟨⟨⟨p.1 0, p.1 1⟩, p.1 2⟩, hmem p.1 p.2⟩ :
        ↥((S0 ×ˢ S0) ×ˢ S0))) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
  have hval : (⟨⟨p.1 0, p.1 1⟩, p.1 2⟩ : (ℕ × ℕ) × ℕ)
      = (⟨⟨q.1 0, q.1 1⟩, q.1 2⟩ : (ℕ × ℕ) × ℕ) :=
    congrArg Subtype.val heq
  have h0 : p.1 0 = q.1 0 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.1) hval
  have h1e : p.1 1 = q.1 1 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.2) hval
  have h2e : p.1 2 = q.1 2 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.2) hval
  have hext : p = q := Equiv.ext (fun j => by
    rcases Nat.lt_or_ge j 3 with hlt | hge
    · interval_cases j
      · exact h0
      · exact h1e
      · exact h2e
    · exact (hp j hge).trans (hq j hge).symm)
  exact Subtype.ext hext

/-- HOL `FINITE_PERMUTE_4` (marchal2.hl:166): finiteness of the symmetric
group on `{0,1,2,3}`. Same FIDELITY-FIX as `FINITE_PERMUTE_3`. -/
theorem FINITE_PERMUTE_4 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 4 ≤ j → p j = j} := by
  classical
  set S0 : Set ℕ := ({0, 1, 2, 3} : Set ℕ) with hS0
  have hin : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 4 ≤ j → p j = j) →
      ∀ i : ℕ, i ≤ 3 → p i ∈ S0 := by
    intro p hp i hi
    by_contra hcon
    simp only [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
    have h4 : 4 ≤ p i := by omega
    have hfix : p i = p (p i) := (hp (p i) h4).symm
    have hij : i = p i := Equiv.injective p hfix
    omega
  have hf2 : S0.Finite := by simp [hS0]
  have hfp : (((S0 ×ˢ S0) ×ˢ S0) ×ˢ S0).Finite :=
    ((hf2.prod hf2).prod hf2).prod hf2
  haveI := hfp.to_subtype
  have hmem : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 4 ≤ j → p j = j) →
      ((⟨⟨⟨p 0, p 1⟩, p 2⟩, p 3⟩ : ((ℕ × ℕ) × ℕ) × ℕ) ∈
        (((S0 ×ˢ S0) ×ˢ S0) ×ˢ S0)) :=
    fun p hp => Set.mem_prod.mpr (And.intro
      (Set.mem_prod.mpr (And.intro (Set.mem_prod.mpr
        (And.intro (hin p hp 0 (by omega)) (hin p hp 1 (by omega))))
        (hin p hp 2 (by omega))))
      (hin p hp 3 (by omega)))
  refine Finite.of_injective
    (f := fun p : {p : Equiv.Perm ℕ | ∀ j : ℕ, 4 ≤ j → p j = j} =>
      (⟨⟨⟨⟨p.1 0, p.1 1⟩, p.1 2⟩, p.1 3⟩, hmem p.1 p.2⟩ :
        ↥(((S0 ×ˢ S0) ×ˢ S0) ×ˢ S0))) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
  have hval : (⟨⟨⟨p.1 0, p.1 1⟩, p.1 2⟩, p.1 3⟩ :
      ((ℕ × ℕ) × ℕ) × ℕ)
      = (⟨⟨⟨q.1 0, q.1 1⟩, q.1 2⟩, q.1 3⟩ :
      ((ℕ × ℕ) × ℕ) × ℕ) :=
    congrArg Subtype.val heq
  have h0 : p.1 0 = q.1 0 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.1.1) hval
  have h1e : p.1 1 = q.1 1 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.1.2) hval
  have h2e : p.1 2 = q.1 2 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.2) hval
  have h3e : p.1 3 = q.1 3 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.2) hval
  have hext : p = q := Equiv.ext (fun j => by
    rcases Nat.lt_or_ge j 4 with hlt | hge
    · interval_cases j
      · exact h0
      · exact h1e
      · exact h2e
      · exact h3e
    · exact (hp j hge).trans (hq j hge).symm)
  exact Subtype.ext hext

/-! ## marchal2.hl:194 DIHV_SYM -/

/-- HOL `DIHV_SYM` (marchal2.hl:194): `dihV x y z t = dihV y x z t`.
Direct projection algebra (no collinearity hypotheses needed): with `c = y - x`,
swapping the edge endpoints replaces `(va, vc) := (z - x, y - x)` by
`(va - c, -c)`, and the `vap` vector is unchanged since
`((-c)⬝ᵥ(-c)) • (va - c) - ((va - c)⬝ᵥ(-c)) • (-c) = (c⬝ᵥc) • va - (va⬝ᵥc) • c`;
the same holds for `vbp`. Proved componentwise on `Fin 3` (the `WithLp`
wrapper blocks direct rewrites on the dot-product arguments). -/
theorem DIHV_SYM (x y z t : V3) : dihV x y z t = dihV y x z t := by
  simp only [dihV]
  congr 1
  · ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three]
    ring
  · ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three]
    ring

/-! ## marchal2.hl:255 RCONE_GT_SUBSET_RCONE_GE -/

/-- HOL `RCONE_GT_SUBSET_RCONE_GE` (marchal2.hl:255). -/
theorem RCONE_GT_SUBSET_RCONE_GE (z w : V3) (h : ℝ) :
    rconeGt z w h ⊆ rconeGe z w h := by
  intro x hx
  simp only [rconeGt, Set.mem_setOf_eq] at hx
  simp only [rconeGe, Set.mem_setOf_eq]
  exact le_of_lt hx

/-! ## marchal2.hl:262 MCELL_EXPLICIT -/

/-- HOL `MCELL_EXPLICIT` (marchal2.hl:262): the `mcell` dispatch on `i`. -/
theorem MCELL_EXPLICIT (k : ℕ) (V : Set V3) (ul : List V3) :
    mcell 0 V ul = mcell0 V ul ∧
    mcell 1 V ul = mcell1 V ul ∧
    mcell 2 V ul = mcell2 V ul ∧
    mcell 3 V ul = mcell3 V ul ∧
    (4 ≤ k → mcell k V ul = mcell4 V ul) := by
  refine ⟨rfl, rfl, rfl, rfl, fun hk => ?_⟩
  rw [mcell, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-! ## marchal2.hl:291 EVENTUALLY_RADIAL_EMPTY -/

/-- HOL `EVENTUALLY_RADIAL_EMPTY` (marchal2.hl:291), for the reconstructed
`eventuallyRadial_p12`. -/
theorem EVENTUALLY_RADIAL_EMPTY (v : V3) : eventuallyRadial_p12 v ∅ :=
  ⟨0, by norm_num, fun ε hε => ⟨v, by simp, by simpa using hε.le, by simp⟩⟩

/-! ## marchal2.hl:306 EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET -/

/-- HOL `EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET` (marchal2.hl:306): points off a
closed set see it escaped at every radius. -/
theorem EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET (v : V3) (S : Set V3) (hS : v ∉ S)
    (hc : IsClosed S) : eventuallyRadial_p12 v S := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 (hc.isOpen_compl) v
    (by simpa using hS : (v : V3) ∈ (Sᶜ : Set V3))
  refine ⟨0, by norm_num, ?_⟩
  intro ε hε
  have hpos : 0 ≤ min e ε / 2 := by positivity
  have hdist : dist (v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1:ℝ))) v
      = min e ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hpos]
    have h1 : ‖(EuclideanSpace.single (0 : Fin 3) (1:ℝ) : V3)‖ = 1 := by simp
    rw [h1]
    simp
  refine ⟨v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1:ℝ)), by simp, ?_, ?_⟩
  · rw [hdist]
    linarith [min_le_right e ε]
  · intro hu
    have hlt : dist (v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1:ℝ))) v < e := by
      rw [hdist]
      linarith [min_le_left e ε]
    exact hsub (by simpa using hlt) hu

/-! ## marchal2.hl:349 CLOSED_CONVEX_HULL_FINITE -/

/-- HOL `CLOSED_CONVEX_HULL_FINITE` (marchal2.hl:349). -/
theorem CLOSED_CONVEX_HULL_FINITE (s : Set V3) (hs : s.Finite) :
    IsClosed (convexHull ℝ s) :=
  (Set.Finite.isCompact_convexHull ℝ hs).isClosed

/-! ## marchal2.hl:355 CLOSED_ROGERS -/

/-- HOL `CLOSED_ROGERS` (marchal2.hl:355). -/
theorem CLOSED_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    IsClosed (rogers V ul) := by
  have hc : IsClosed (convexHull ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})) :=
    (Set.Finite.isCompact_convexHull ℝ (p12_rogers_finite V ul hb)).isClosed
  rw [rogers]
  exact hc

/-! ## marchal2.hl:376 CLOSED_SET_OF_LIST_KY_LEMMA_1 -/

/-- The point-set of a list is finite. -/
private theorem p12_setOfList_finite (l : List V3) : (setOfList l).Finite := by
  have h : setOfList l = (l.toFinset : Set V3) := by
    ext a
    simp [setOfList]
  rw [h]
  exact l.toFinset.finite_toSet

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_1` (marchal2.hl:376). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_1 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul})) := by
  have hfin : (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul}).Finite :=
    Set.Finite.union (p12_setOfList_finite _) (Set.finite_singleton (mxi V ul))
  exact (Set.Finite.isCompact_convexHull ℝ hfin).isClosed

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_2` (marchal2.hl:396). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_2 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (setOfList ul)) :=
  (Set.Finite.isCompact_convexHull ℝ (p12_setOfList_finite ul)).isClosed

/-! ## marchal2.hl:413 CLOSED_RCONE_GE -/

/-- HOL `CLOSED_RCONE_GE` (marchal2.hl:413). -/
theorem CLOSED_RCONE_GE (v0 v1 : V3) (a : ℝ) (_ha : 0 < a) : IsClosed (rconeGe v0 v1 a) := by
  have hset : rconeGe v0 v1 a
      = {x : V3 | dist x v0 * dist v1 v0 * a ≤ (x - v0) ⬝ᵥ (v1 - v0)} := by
    ext x
    simp only [rconeGe, Set.mem_setOf_eq, ge_iff_le]
  rw [hset]
  have hc1 : Continuous fun x : V3 => dist x v0 * dist v1 v0 * a :=
    Continuous.mul (Continuous.mul (continuous_id.dist continuous_const)
      continuous_const) continuous_const
  have hc2 : Continuous fun x : V3 => (x - v0) ⬝ᵥ (v1 - v0) := by
    fun_prop
  exact isClosed_le hc1 hc2

/-! ## marchal2.hl:481 SEGMENT_INTER_CBALL_LEMMA -/

/-- HOL `SEGMENT_INTER_CBALL_LEMMA` (marchal2.hl:2481): a segment whose
endpoint distances straddle `r` crosses the sphere of radius `r`. -/
theorem SEGMENT_INTER_CBALL_LEMMA (x : V3) (r : ℝ) (a b : V3)
    (h1 : dist x a ≤ r) (h2 : r ≤ dist x b) :
    ∃ c : V3, c ∈ segment ℝ a b ∧ dist x c = r := by
  have hcont : ContinuousOn (fun t : ℝ => dist x (AffineMap.lineMap a b t))
      (uIcc (0:ℝ) 1) :=
    (Continuous.dist continuous_const AffineMap.lineMap_continuous).continuousOn
  have h0 : dist x (AffineMap.lineMap a b (0:ℝ)) = dist x a := by
    simp [AffineMap.lineMap_apply]
  have h1v : dist x (AffineMap.lineMap a b (1:ℝ)) = dist x b := by
    simp [AffineMap.lineMap_apply]
  have key : r ∈ uIcc (dist x (AffineMap.lineMap a b (0:ℝ)))
      (dist x (AffineMap.lineMap a b (1:ℝ))) := by
    rw [h0, h1v]
    exact mem_uIcc_of_le h1 h2
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont key
  have hI : t ∈ Icc (0:ℝ) 1 := by
    rwa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  exact ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ a b hI, hval⟩

/-! ## marchal2.hl:487 BARV_IMP_HL_1_POS_LT -/

/-- HOL `BARV_IMP_HL_1_POS_LT` (marchal2.hl:487): `0 < hl (truncate 1 ul)`
for a `barV V 3` list. `truncate 1 ul = [u0; u1]` and
`hl [u0; u1] = dist u0 u1 / 2` (re-derivation of PackingAuto11's PRIVATE
`hlPair` from the public Rogers `HL_EQ_DIST0` + `CIRCUMCENTER_2`);
`u0 ≠ u1` because the nondg conditions force `affDim (voronoiList V [u0])`
to equal both `3` (from the singleton sublist) and `2` (from the pair
sublist) if `u0 = u1`. -/
theorem BARV_IMP_HL_1_POS_LT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    0 < hl (truncateSimplex 1 ul) := by
  obtain ⟨u0, u1, u2, u3, hul⟩ : ∃ a b c d : V3, ul = [a, b, c, d] :=
    BARV_3_EXPLICIT V ul hb
  subst hul
  have hv1 : voronoiNondg V [u0, u1] := hb.2 [u0, u1] ⟨⟨[u2, u3], rfl⟩, by simp⟩
  have hv0 : voronoiNondg V [u0] := hb.2 [u0] ⟨⟨[u1, u2, u3], rfl⟩, by simp⟩
  have hne : u0 ≠ u1 := by
    intro he
    subst he
    have hset : setOfList [u0, u0] = setOfList [u0] := by simp [setOfList]
    have h1 : affDim (voronoiSet V (setOfList [u0, u0])) + 2 = 4 := hv1.2.2
    have h0 : affDim (voronoiSet V (setOfList [u0])) + 1 = 4 := hv0.2.2
    rw [hset] at h1
    omega
  have hb1 : barV V 1 [u0, u1] := by
    refine ⟨rfl, fun vl hv => hb.2 vl ⟨?_, hv.2⟩⟩
    obtain ⟨yl, hy⟩ := hv.1
    refine ⟨yl ++ [u2, u3], ?_⟩
    show [u0, u1] ++ [u2, u3] = vl ++ (yl ++ [u2, u3])
    rw [hy, List.append_assoc]
  have hhl : hl [u0, u1] = dist u0 u1 / 2 := by
    have hhd : hdV [u0, u1] = u0 := rfl
    have hc : setOfList [u0, u1] = {u0, u1} := by
      ext x
      simp [setOfList]
    rw [HL_EQ_DIST0 V 1 [u0, u1] _hp hb1, hc, CIRCUMCENTER_2, hhd, dist_midpoint_left,
      Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, hhl]
  exact div_pos (dist_pos.mpr hne) (by norm_num)

/-! ### Closure kit for the `CLOSED_MCELL` `k = 2` wedge `affGe`
(all private, PA12-internal)

HOL `CLOSED_MCELL`'s `k = 2` case consumed Geomdetail's `CLOSED_AFF_GE`; here
the wedge `affGe {a,b} {c,d}` is closed by a direct finite-dimensional
argument (`p12_isClosed_affGe_pair_pair`): after `AFF_GE_2_2` reparametrizes
the wedge as the translate of the image of the closed slab
`K = {r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2}` under the linear map sending
coordinates to `(b - a, c - a, d - a)`-combinations, a linear right-inverse
section lifts convergent sequences, and closedness of `K + ker` is checked
coordinate-wise (`p12_closed_slab_add_subspace`: a subspace of `ℝ²` plus the
closed orthant is the orthant, a closed half-plane, or all of `ℝ²`,
`p12_closed_orthant_add_line`'s nine sign cases). No Geom/Aff change. -/

section
open scoped Pointwise

private theorem p12_sub_mul_le_of_ge_div {a t x : ℝ} (ha : a < 0) (h : x / a ≤ t) :
    0 ≤ x - t * a := by
  have h2 : (t - x / a) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) ha.le
  have e : (t - x / a) * a = t * a - x := by
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_lt ha)]
  have h3 : t * a - x ≤ 0 := by rwa [e] at h2
  linarith

private theorem p12_sub_mul_le_of_le_div {a t x : ℝ} (ha : 0 < a) (h : t ≤ x / a) :
    0 ≤ x - t * a := by
  have h2 : 0 ≤ (x / a - t) * a := mul_nonneg (sub_nonneg.2 h) ha.le
  have e : (x / a - t) * a = x - t * a := by
    rw [sub_mul, div_mul_cancel₀ _ ha.ne']
  rwa [e] at h2

private theorem p12_orthant_span_mem {a b x y : ℝ} {t : ℝ}
    (hx : 0 ≤ x - t * a) (hy : 0 ≤ y - t * b) :
    (x, y) ∈ (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) :=
  ⟨(x - t * a, y - t * b), ⟨hx, hy⟩, t • (a, b),
    Submodule.mem_span_singleton.2 ⟨t, rfl⟩, by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> ring⟩
/-- 9-case: the closed plane orthant stays closed after adding any line. -/
private theorem p12_closed_orthant_add_line (a b : ℝ) :
    IsClosed (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) := by
  rcases lt_trichotomy a 0 with han | haz | hap
  · rcases lt_trichotomy b 0 with hbn | hbz | hbp
    · -- a < 0, b < 0 : whole plane
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = Set.univ := by
        ext ⟨x, y⟩
        simp only [Set.mem_univ, iff_true]
        apply p12_orthant_span_mem
        · exact p12_sub_mul_le_of_ge_div han (le_max_left (x / a) (y / b))
        · exact p12_sub_mul_le_of_ge_div hbn (le_max_right (x / a) (y / b))
      rw [hset]; exact isClosed_univ
    · -- a < 0, b = 0 : the upper half-plane {0 ≤ q.2}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq2 : q.2 = 0 := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul, hbz] using e.symm
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          rw [← e2, hq2, add_zero]; exact hp2
        · intro hy
          apply p12_orthant_span_mem (t := x / a)
          · exact p12_sub_mul_le_of_ge_div han le_rfl
          · rw [hbz, mul_zero, sub_zero]; exact hy
      rw [hset]; exact isClosed_Ici.preimage continuous_snd
    · -- a < 0, b > 0 : the half-plane {-b*q.1 + a*q.2 ≤ 0}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | -b * q.1 + a * q.2 ≤ 0} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = t * a := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have hq2 : q.2 = t * b := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          have key : -b * x + a * y = -b * p.1 + a * p.2 := by
            rw [← e1, ← e2, hq1, hq2]; ring
          rw [key]
          have h1 : 0 ≤ p.1 * b := mul_nonneg hp1 hbp.le
          have e1' : -b * p.1 = -(p.1 * b) := by ring
          have h2 : a * p.2 ≤ 0 := by nlinarith
          rw [e1']; exact add_nonpos (neg_nonpos.2 h1) h2
        · intro hxy
          apply p12_orthant_span_mem (t := x / a)
          · exact p12_sub_mul_le_of_ge_div han le_rfl
          · have h' : a * y ≤ b * x := by linarith
            have e : y - (x / a) * b = (a * y - b * x) / a := by
              field_simp [ne_of_lt han]
            rw [e]
            exact div_nonneg_of_nonpos (sub_nonpos.2 h') han.le
      rw [hset]
      exact isClosed_Iic.preimage
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  · rcases lt_trichotomy b 0 with hbn | hbz | hbp
    · -- a = 0, b < 0 : the right half-plane {0 ≤ q.1}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = 0 := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul, haz] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          rw [← e1, hq1, add_zero]; exact hp1
        · intro hx
          apply p12_orthant_span_mem (t := y / b)
          · rw [haz, mul_zero, sub_zero]; exact hx
          · exact p12_sub_mul_le_of_ge_div hbn le_rfl
      rw [hset]; exact isClosed_Ici.preimage continuous_fst
    · -- a = 0, b = 0 : the orthant itself
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, hp, q, hqspan, hpq⟩
          have hq : q = (0, 0) := by
            obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
            rw [← htq]
            simp [Prod.smul_mk, smul_eq_mul, haz, hbz]
          have e1 : p.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa [hq] using e
          have e2 : p.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa [hq] using e
          rw [← e1, ← e2]; exact hp
        · intro hy
          refine ⟨(x, y), hy, (0, 0), Submodule.mem_span_singleton.2 ⟨0, zero_smul _ _⟩,
            add_zero _⟩
      rw [hset]
      exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)
    · -- a = 0, b > 0 : the right half-plane {0 ≤ q.1}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = 0 := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul, haz] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          rw [← e1, hq1, add_zero]; exact hp1
        · intro hx
          apply p12_orthant_span_mem (t := y / b)
          · rw [haz, mul_zero, sub_zero]; exact hx
          · exact p12_sub_mul_le_of_le_div hbp le_rfl
      rw [hset]; exact isClosed_Ici.preimage continuous_fst
  · rcases lt_trichotomy b 0 with hbn | hbz | hbp
    · -- a > 0, b < 0 : the half-plane {-b*q.1 + a*q.2 ≥ 0}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ -b * q.1 + a * q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = t * a := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have hq2 : q.2 = t * b := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          have key : -b * x + a * y = -b * p.1 + a * p.2 := by
            rw [← e1, ← e2, hq1, hq2]; ring
          rw [key]
          have h1 : 0 ≤ -b * p.1 := mul_nonneg (by linarith) hp1
          have h2 : 0 ≤ a * p.2 := mul_nonneg hap.le hp2
          linarith
        · intro hxy
          apply p12_orthant_span_mem (t := y / b)
          · have h' : b * x ≤ a * y := by linarith
            have e : x - (y / b) * a = (b * x - a * y) / b := by
              field_simp [ne_of_lt hbn]
            rw [e]
            exact div_nonneg_of_nonpos (sub_nonpos.2 h') hbn.le
          · exact p12_sub_mul_le_of_ge_div hbn le_rfl
      rw [hset]
      exact isClosed_Ici.preimage
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    · -- a > 0, b = 0 : the upper half-plane {0 ≤ q.2}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq2 : q.2 = 0 := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul, hbz] using e.symm
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          rw [← e2, hq2, add_zero]; exact hp2
        · intro hy
          apply p12_orthant_span_mem (t := x / a)
          · exact p12_sub_mul_le_of_le_div hap le_rfl
          · rw [hbz, mul_zero, sub_zero]; exact hy
      rw [hset]; exact isClosed_Ici.preimage continuous_snd
    · -- a > 0, b > 0 : whole plane
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = Set.univ := by
        ext ⟨x, y⟩
        simp only [Set.mem_univ, iff_true]
        apply p12_orthant_span_mem
        · exact p12_sub_mul_le_of_le_div hap (min_le_left (x / a) (y / b))
        · exact p12_sub_mul_le_of_le_div hbp (min_le_right (x / a) (y / b))
      rw [hset]; exact isClosed_univ



/-! ### Slab + subspace in ℝ³, and the affGe closedness helper -/

private theorem p12_closed_slab_add_subspace (T : Submodule ℝ (ℝ × ℝ × ℝ)) :
    IsClosed (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ))) := by
  let π₀ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun r => (r.2.1, r.2.2)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hcont : Continuous π₀ := π₀.continuous_of_finiteDimensional
  set W := Submodule.map π₀ T with hWdef
  have hbase : (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ)))
      = π₀ ⁻¹' (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) + (W : Set (ℝ × ℝ))) := by
    ext z
    simp only [Set.mem_add, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
      exact ⟨(k.2.1, k.2.2), ⟨hk1, hk2⟩, π₀ t, ⟨t, ht, rfl⟩, map_add π₀ k t⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, w, ⟨t, ht, hwt⟩, hzp⟩
      have h2 : z.2.1 = p.1 + t.2.1 := by
        have e := congrArg Prod.fst hzp
        have e2 := congrArg Prod.fst hwt
        have e3 : p.1 + w.1 = z.2.1 := by simpa [π₀] using e
        have e4 : w.1 = t.2.1 := by simpa [π₀] using e2.symm
        linarith
      have h3 : z.2.2 = p.2 + t.2.2 := by
        have e := congrArg Prod.snd hzp
        have e2 := congrArg Prod.snd hwt
        have e3 : p.2 + w.2 = z.2.2 := by simpa [π₀] using e
        have e4 : w.2 = t.2.2 := by simpa [π₀] using e2.symm
        linarith
      exact ⟨(z.1 - t.1, (p.1, p.2)), ⟨hp1, hp2⟩, t, ht,
        Prod.ext_iff.2 ⟨sub_add_cancel _ _, Prod.ext_iff.2 ⟨h2.symm, h3.symm⟩⟩⟩
  rw [hbase]
  have hWcl : IsClosed (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (W : Set (ℝ × ℝ))) := by
    rcases eq_or_ne W ⊥ with hbot | hne
    · rw [hbot]
      have hsb : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          ((⊥ : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
        ext z
        simp only [Set.mem_add, Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, hp, q, hq, hpq⟩
          simp only [SetLike.mem_coe, Submodule.mem_bot] at hq
          rw [← hpq, hq, add_zero]
          exact hp
        · intro hp
          exact ⟨z, hp, 0, Submodule.zero_mem _, add_zero z⟩
      rw [hsb]
      exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)
    · rcases eq_or_ne W ⊤ with htop | hne2
      · rw [htop]
        have hsb : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
            ((⊤ : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))) = Set.univ := by
          ext z
          constructor
          · intro _
            exact Set.mem_univ _
          · intro _
            exact ⟨0, ⟨le_rfl, le_rfl⟩, z, Submodule.mem_top, zero_add z⟩
        rw [hsb]
        exact isClosed_univ
      · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hspan : W = Submodule.span ℝ {v} := by
          have hle : Submodule.span ℝ {v} ≤ W := Submodule.span_le.2 (Set.singleton_subset_iff.2 hvW)
          apply le_antisymm
          · by_contra hcon
            have hlt : Submodule.span ℝ {v} < W := lt_of_le_of_ne hle (fun e ↦ hcon (e.symm ▸ le_refl _))
            have hf1 : Module.finrank ℝ ↥(Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
            have hf2 := Submodule.finrank_lt_finrank_of_lt hlt
            have hf3 : Module.finrank ℝ ↥W ≤ Module.finrank ℝ (ℝ × ℝ) := Submodule.finrank_le W
            have hf4 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
            have htop' : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hf4]; omega)
            exact hne2 htop'
          · exact hle
        rw [hspan]
        have hvv : ((Submodule.span ℝ {(v.1, v.2)} : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))
            = ((Submodule.span ℝ {v}) : Set (ℝ × ℝ)) := by
          rw [show ((v.1, v.2) : ℝ × ℝ) = v from Prod.eta v]
        rw [hvv]
        exact p12_closed_orthant_add_line v.1 v.2
  exact hWcl.preimage hcont

private def p12_affGeLin (a b c d : V3) : (ℝ × ℝ × ℝ) →ₗ[ℝ] V3 where
  toFun r := r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c x := by
    simp [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul]

private theorem p12_Ψ_image_closed (a b c d : V3) :
    IsClosed ((p12_affGeLin a b c d) ''
      ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
  set Ψ := p12_affGeLin a b c d with hΨdef
  have hKcl : IsClosed (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (LinearMap.ker Ψ : Set _)) := p12_closed_slab_add_subspace (LinearMap.ker Ψ)
  have hGcl : IsClosed ((LinearMap.range Ψ : Submodule ℝ V3) : Set V3) :=
    Submodule.closed_of_finiteDimensional _
  have hseq : IsSeqClosed (Ψ '' {r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2}) := by
    intro x y hxy hx
    choose z hz using fun n ↦ (Set.mem_image _ _ _).1 (hxy n)
    have hxmem : ∀ n, x n ∈ (LinearMap.range Ψ : Submodule ℝ V3) := fun n ↦ by
      rw [LinearMap.mem_range]
      exact ⟨z n, (hz n).2⟩
    have hy : y ∈ (LinearMap.range Ψ : Submodule ℝ V3) :=
      hGcl.isSeqClosed hxmem hx
    obtain ⟨σ, hσ⟩ : ∃ σ : (LinearMap.range Ψ) →ₗ[ℝ] (ℝ × ℝ × ℝ),
        Ψ.rangeRestrict ∘ₗ σ = LinearMap.id := by
      apply LinearMap.exists_rightInverse_of_surjective
      exact LinearMap.range_rangeRestrict Ψ
    have hσkey : ∀ w : (LinearMap.range Ψ), Ψ (σ w) = w.1 := fun w ↦ by
      have hw := LinearMap.congr_fun hσ w
      exact congrArg Subtype.val hw
    have hσcont : Continuous σ := σ.continuous_of_finiteDimensional
    have hsub : ∀ n, σ ⟨x n, hxmem n⟩ ∈
        (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
          (LinearMap.ker Ψ : Set _)) := by
      intro n
      have hk : Ψ (σ ⟨x n, hxmem n⟩ - z n) = 0 := by
        rw [map_sub, hσkey, (hz n).2, sub_self]
      refine ⟨z n, (hz n).1, σ ⟨x n, hxmem n⟩ - z n, ?_, by abel⟩
      exact hk
    have hlim : Filter.Tendsto (fun n ↦ σ ⟨x n, hxmem n⟩) Filter.atTop
        (nhds (σ ⟨y, hy⟩)) := hσcont.tendsto _ |>.comp (tendsto_subtype_rng.2 hx)
    obtain ⟨k, hk, t, ht, heq⟩ := hKcl.isSeqClosed hsub hlim
    have heq' : k + t = σ ⟨y, hy⟩ := heq
    refine ⟨k, hk, ?_⟩
    have hy' : y = Ψ (σ ⟨y, hy⟩) := (hσkey ⟨y, hy⟩).symm
    have e1 : Ψ (σ ⟨y, hy⟩) = Ψ (k + t) := by rw [heq']
    rw [map_add, LinearMap.mem_ker.1 ht, add_zero] at e1
    exact (hy'.trans e1).symm
  exact hseq.isClosed

private theorem p12_isClosed_affGe_pair_pair {a b c d : V3}
    (hdis : Disjoint ({a, b} : Set V3) ({c, d} : Set V3)) :
    IsClosed (affGe {a, b} {c, d}) := by
  have hrep : affGe {a, b} {c, d}
      = (a + ·) '' ((p12_affGeLin a b c d) ''
        ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
    rw [AFF_GE_2_2 a b c d hdis]
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum, hty⟩
      refine ⟨p12_affGeLin a b c d (t2, t3, t4), ⟨(t2, t3, t4), ⟨ht3, ht4⟩, rfl⟩, ?_⟩
      have ht1 : (1:ℝ) - t2 - t3 - t4 = t1 := by linarith
      rw [← ht1] at hty
      rw [hty]
      show a + (t2 • (b - a) + t3 • (c - a) + t4 • (d - a))
          = (1 - t2 - t3 - t4) • a + t2 • b + t3 • c + t4 • d
      module
    · rintro ⟨z, ⟨r, ⟨hr1, hr2⟩, hΨ⟩, hzy⟩
      refine ⟨1 - r.1 - r.2.1 - r.2.2, r.1, r.2.1, r.2.2, hr1, hr2, by ring, ?_⟩
      rw [← hzy, ← hΨ]
      show a + (r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a))
          = (1 - r.1 - r.2.1 - r.2.2) • a + r.1 • b + r.2.1 • c + r.2.2 • d
      module
  rw [hrep]
  exact (Homeomorph.addLeft a).isClosed_image.2 (p12_Ψ_image_closed a b c d)


/-! ### Scratch 2: disjointness + the two kit theorems -/
private theorem p12_sqrt2_lt_two : Real.sqrt 2 < 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

private theorem p12_barV_head_tail_ne {V : Set V3} {u0 u1 u2 u3 : V3}
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  have hbar1 : barV V 1 [u0, u1] := by
    have h := TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hb (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at h
  have haff := MHFTTZN1 V [u0, u1] 1 hp hbar1
  intro he
  rw [he, show setOfList [u1, u1] = ({u1} : Set V3) by ext x; simp [setOfList]] at haff
  rw [affDim_singleton] at haff
  omega

end

/-! ## marchal2.hl:609 BARV_IMP_u0_IN_V -/

/-- HOL `BARV_IMP_u0_IN_V` (marchal2.hl:609). -/
theorem BARV_IMP_u0_IN_V (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) (hul : ul = [u0, u1, u2, u3]) :
    u0 ∈ V := by
  have hv : voronoiNondg V ul := hb.2 ul
    ⟨⟨[], by rw [List.append_nil]⟩, by rw [hul]; exact Nat.succ_pos 3⟩
  have hsub : setOfList ul ⊆ V := hv.2.1
  have hmem : u0 ∈ setOfList ul := by rw [hul]; simp [setOfList]
  exact hsub hmem

/-! ## marchal2.hl:626 ROGERS_INTER_V_LEMMA -/

/-- HOL `ROGERS_INTER_V_LEMMA` (marchal2.hl:626): `v ∈ V` inside the Rogers
simplex forces `v = HD ul`.

FILLED (B6c, 2026-10-22), following the HOL proof: `ul = [u0,u1,u2,u3]` with
`u0 = HD ul`; `GLTVHUM_concl` (PA2, `→` direction, applied to `ul` itself)
puts the whole Rogers simplex inside `voronoiClosed V u0`, so for `v ∈ V` we
get `dist v u0 ≤ dist v v = 0`, hence `v = u0`. -/
theorem ROGERS_INTER_V_LEMMA (V : Set V3) (ul : List V3) (v : V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hv : v ∈ V) (_hr : v ∈ rogers V ul) : v = hdV ul := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul _hb
  have hu0 : u0 ∈ V := BARV_IMP_u0_IN_V V ul u0 u1 u2 u3 _hs _hp _hb hul
  have htr : truncateSimplex 0 ul = [u0] := by
    rw [hul]; exact (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2
  have hgl := (GLTVHUM_concl V u0 v ⟨_hp, _hs⟩ hu0).2 ⟨ul, _hb, _hr, htr⟩
  have hle : dist v u0 ≤ dist v v := hgl v _hv
  rw [dist_self] at hle
  have hdist : dist v u0 = 0 := le_antisymm hle dist_nonneg
  have hveq : v = u0 := dist_eq_zero.mp hdist
  rw [hveq, hul]
  rfl

/-! ## marchal2.hl:669 CONVEX_HULL_4 -/

/-- HOL `CONVEX_HULL_4` (marchal2.hl:669): the four-point hull as the set of
convex weights. -/
theorem CONVEX_HULL_4 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} =
      {z | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d} := by
  have hvsub : ({a, b, c, d} : Set V3) ⊆ {z : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧
      0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
      z = t1 • a + t2 • b + t3 • c + t4 • d} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    rcases hw with rfl | hw
    · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
    rcases hw with rfl | hw
    · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
    rcases hw with rfl | hw
    · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
    rcases hw with rfl
    exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
  have hvconv : Convex ℝ {z : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧
      0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    obtain ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hxsum, rfl⟩ := hx
    obtain ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hysum, rfl⟩ := hy
    have e1 : u * (x1 + x2 + x3 + x4) = u := by rw [hxsum, mul_one]
    have e2 : v * (y1 + y2 + y3 + y4) = v := by rw [hysum, mul_one]
    have e3 : (u * x1 + v * y1) + (u * x2 + v * y2) + (u * x3 + v * y3)
        + (u * x4 + v * y4)
        = u * (x1 + x2 + x3 + x4) + v * (y1 + y2 + y3 + y4) := by ring
    refine ⟨u * x1 + v * y1, u * x2 + v * y2, u * x3 + v * y3, u * x4 + v * y4,
      add_nonneg (mul_nonneg hu hx1) (mul_nonneg hv hy1),
      add_nonneg (mul_nonneg hu hx2) (mul_nonneg hv hy2),
      add_nonneg (mul_nonneg hu hx3) (mul_nonneg hv hy3),
      add_nonneg (mul_nonneg hu hx4) (mul_nonneg hv hy4),
      by rw [e3, e1, e2]; exact huv,
      by simp only [add_smul, smul_add, smul_smul]; abel⟩
  have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b, c, d} : Set V3))
  have ha_mem : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hb_mem : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hc_mem : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hd_mem : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · simp only [Set.mem_setOf_eq] at hz ⊢
    exact convexHull_min hvsub hvconv hz
  · simp only [Set.mem_setOf_eq] at hz ⊢
    obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hz
    rcases eq_or_ne (t3 + t4) 0 with h0 | h0
    · have h3 : t3 = 0 := by linarith [h0, ht4]
      have h4 : t4 = 0 := by linarith [h0, ht3]
      rw [h3, h4, add_zero, add_zero] at htsum
      rw [h3, h4, zero_smul, zero_smul, add_zero, add_zero]
      exact hconv ha_mem hb_mem ht1 ht2 htsum
    · have hS : 0 < t3 + t4 := by positivity
      have hn_mem : (t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d
          ∈ convexHull ℝ {a, b, c, d} :=
        hconv hc_mem hd_mem (div_nonneg ht3 hS.le) (div_nonneg ht4 hS.le)
          (by field_simp)
      have hm_mem : (t2 / (t2 + t3 + t4)) • b
            + ((t3 + t4) / (t2 + t3 + t4)) •
              ((t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d)
          ∈ convexHull ℝ {a, b, c, d} :=
        hconv hb_mem hn_mem (div_nonneg ht2 (by linarith)) (by positivity)
          (by field_simp [show (t2 + t3 + t4 : ℝ) ≠ 0 by linarith]; ring)
      have hz2 : t1 • a + (t2 • b + t3 • c + t4 • d)
          = t1 • a + (t2 + t3 + t4) • ((t2 / (t2 + t3 + t4)) • b
            + ((t3 + t4) / (t2 + t3 + t4)) •
              ((t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d)) := by
        congr 1
        simp only [smul_add, smul_smul]
        field_simp [show (t2 + t3 + t4 : ℝ) ≠ 0 by linarith]
        abel
      have hz3 : t1 • a + t2 • b + t3 • c + t4 • d
          = t1 • a + (t2 • b + t3 • c + t4 • d) := by abel
      rw [hz3, hz2]
      exact hconv ha_mem hm_mem ht1 (by positivity) (by linarith)

/-! ## marchal2.hl:681 REAL_LE_DIV_SIMPLIFY_KY_LEMMA -/

/-- HOL `REAL_LE_DIV_SIMPLIFY_KY_LEMMA` (marchal2.hl:681). -/
theorem REAL_LE_DIV_SIMPLIFY_KY_LEMMA (a b c : ℝ) (ha : 0 < a) (hb : b ≤ c / a) :
    a * b ≤ c := by
  have h := (le_div_iff₀ ha).mp hb
  linarith [h, mul_comm a b]

/-! ## marchal2.hl:697 EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1 -/

/-- HOL `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1` (marchal2.hl:697): `a` off the
face `{b,c,d}` sees the tetrahedron escaped at every radius (separation
functional + outward ray). -/
theorem EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1 (a b c d : V3)
    (ha : a ∉ convexHull ℝ {b, c, d}) :
    eventuallyRadial_p12 a (convexHull ℝ {a, b, c, d}) := by
  have hfin : ({b, c, d} : Set V3).Finite := by
    refine Set.Finite.insert b ?_
    refine Set.Finite.insert c ?_
    exact by simp
  have hc : IsClosed (convexHull ℝ {b, c, d}) :=
    (Set.Finite.isCompact_convexHull ℝ hfin).isClosed
  obtain ⟨f, u, hseple, hfau⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (s := ({b, c, d} : Set V3))) hc ha
  -- hseple : ∀ a ∈ hull{b,c,d}, f a < u;  hfau : f a < u
  have hfb : f b < u := hseple b (subset_convexHull ℝ _ (by simp))
  have hfc : f c < u := hseple c (subset_convexHull ℝ _ (by simp))
  have hfd : f d < u := hseple d (subset_convexHull ℝ _ (by simp))
  have hfab : f (a - b) = f a - f b := by rw [map_sub]
  have hw : 0 < f (a - b) := by rw [hfab]; linarith
  have hsep : ∀ z ∈ convexHull ℝ ({a, b, c, d} : Set V3), f z ≤ f a := by
    intro z hz
    rw [CONVEX_HULL_4 a b c d] at hz
    simp only [Set.mem_setOf_eq] at hz
    obtain ⟨t1, t2, t3, t4, m1, m2, m3, m4, msum, rfl⟩ := hz
    have hv : f (t1 • a + t2 • b + t3 • c + t4 • d)
        = t1 * f a + t2 * f b + t3 * f c + t4 * f d := by simp
    have key : 0 ≤ t2 * (f a - f b) + t3 * (f a - f c) + t4 * (f a - f d) := by
      have e1 := mul_nonneg m2 (by linarith : 0 ≤ f a - f b)
      have e2 := mul_nonneg m3 (by linarith : 0 ≤ f a - f c)
      have e3 := mul_nonneg m4 (by linarith : 0 ≤ f a - f d)
      linarith
    have hrew : t1 * f a + t2 * f b + t3 * f c + t4 * f d
        = f a - (t2 * (f a - f b) + t3 * (f a - f c) + t4 * (f a - f d)) := by
      have ht1' : t1 = 1 - t2 - t3 - t4 := by linarith
      rw [ht1']
      ring
    rw [hv, hrew]
    linarith [key]
  refine ⟨0, by norm_num, ?_⟩
  intro ε hε
  have hab_ne : a ≠ b := by
    intro e
    apply ha
    rw [e]
    exact subset_convexHull ℝ _ (by simp : (b : V3) ∈ ({b, c, d} : Set V3))
  have hnorm : 0 < ‖a - b‖ := by
    by_contra h0
    push_neg at h0
    have h0' : a - b = 0 := norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
    exact hab_ne (sub_eq_zero.1 h0')
  have hδpos : 0 < min ε 1 / (2 * ‖a - b‖) := by positivity
  refine ⟨a + (min ε 1 / (2 * ‖a - b‖)) • (a - b), by simp, ?_, ?_⟩
  · have hdd : dist (a + (min ε 1 / (2 * ‖a - b‖)) • (a - b)) a
        = min ε 1 / (2 * ‖a - b‖) * ‖a - b‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδpos]
    rw [hdd]
    have hsum2 : min ε 1 / (2 * ‖a - b‖) * ‖a - b‖ = min ε 1 / 2 := by
      field_simp [hnorm.ne]
    have hdiv : min ε 1 / 2 ≤ min ε 1 :=
      div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)
    rw [hsum2]
    exact le_trans (le_trans hdiv (min_le_left ε 1)) (by linarith)
  · intro hin
    have hvout : f (a + (min ε 1 / (2 * ‖a - b‖)) • (a - b))
        = f a + min ε 1 / (2 * ‖a - b‖) * f (a - b) := by
      rw [map_add, map_smul]; ring
    have hbound : f (a + (min ε 1 / (2 * ‖a - b‖)) • (a - b)) ≤ f a := hsep _ hin
    rw [hvout] at hbound
    have hpos : 0 < min ε 1 / (2 * ‖a - b‖) * f (a - b) := mul_pos hδpos hw
    linarith [hpos]

/-! ## marchal2.hl:1014 U0_NOT_IN_CONVEX_HULL_FROM_ROGERS -/

/-- HOL `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS` (marchal2.hl:1014): the first
vertex is not in the hull of the three omega points. Follows the HOL route:
each omega point lies in the convex cell `voronoiList V (truncate 1 ul)`
(`OMEGA_LIST_N_IN_VORONOI_LIST_GEN`), so the hull does too
(`Convex.convexHull_eq`); head membership would put `u0` in
`voronoiClosed V u1`, forcing `dist u0 u1 = 0` and contradicting the
1-truncation dimension `MHFTTZN1` (`p12_barV_head_tail_ne`). -/
theorem U0_NOT_IN_CONVEX_HULL_FROM_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    hdV ul ∉ convexHull ℝ {omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul _hb
  subst hul
  have hu0V : u0 ∈ V := BARV_IMP_u0_IN_V V [u0, u1, u2, u3] u0 u1 u2 u3 _hs _hp _hb rfl
  have hu01 : u0 ≠ u1 := p12_barV_head_tail_ne _hp _hb
  have hω1 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 1 _hp _hs _hb
    (by norm_num) (by norm_num)
  have hω2 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 2 _hp _hs _hb
    (by norm_num) (by norm_num)
  have hω3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 3 _hp _hs _hb
    (by norm_num) (by norm_num)
  have hVL : convexHull ℝ (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]))
      = voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) :=
    (CONVEX_VORONOI_LIST _ _).convexHull_eq
  have hsub : {omegaListN V [u0, u1, u2, u3] 1, omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3}
      ⊆ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hω1
    · exact hω2
    · exact hω3
  have hhull : convexHull ℝ {omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3}
      ⊆ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) := by
    rw [← hVL]
    exact convexHull_mono hsub
  intro hcon
  have hu0mem : u0 ∈ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) :=
    hhull hcon
  have hu0vc : u0 ∈ voronoiClosed V u1 := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, voronoiList, voronoiSet,
      Set.mem_sInter] at hu0mem
    exact hu0mem _ ⟨u1, by simp [setOfList], rfl⟩
  have h0 := hu0vc u0 hu0V
  rw [dist_self] at h0
  exact hu01 (dist_eq_zero.1 (le_antisymm h0 dist_nonneg))

/-! ## marchal2.hl:1151 RADIAL_VS_RADIAL_NORM -/

/-- HOL `RADIAL_VS_RADIAL_NORM` (marchal2.hl:1151), for the reconstructed
radial annotations. -/
theorem RADIAL_VS_RADIAL_NORM (r : ℝ) (x : V3) (C : Set V3) :
    radial_p12 r x C ↔ radialNorm_p12 r x C := by
  constructor <;> rintro ⟨hr0, h⟩
  · refine ⟨hr0, fun ε hε => ?_⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := h ε hε
    exact ⟨u, ⟨hu1, hu2⟩, hu3⟩
  · refine ⟨hr0, fun ε hε => ?_⟩
    obtain ⟨u, hu, hu3⟩ := h ε hε
    exact ⟨u, hu.1, hu.2, hu3⟩

/-! ## marchal2.hl:1161 EVENTUALLY_RADIAL_INTER -/

/-- HOL `EVENTUALLY_RADIAL_INTER` (marchal2.hl:1161): the witness for `C`
already witnesses `C ∩ C'`. -/
theorem EVENTUALLY_RADIAL_INTER (x : V3) (C C' : Set V3)
    (h : eventuallyRadial_p12 x C) (_h' : eventuallyRadial_p12 x C') :
    eventuallyRadial_p12 x (C ∩ C') := by
  obtain ⟨r, hr0, hr⟩ := h
  refine ⟨r, hr0, fun ε hε => ?_⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := hr ε hε
  exact ⟨u, hu1, hu2, fun hmem => hu3 hmem.1⟩

/-! ## marchal2.hl:1242 SET_EQ_LEMMA -/

/-- HOL `SET_EQ_LEMMA` (marchal2.hl:1242). -/
theorem SET_EQ_LEMMA (A B : Set V3) :
    A = B ↔ ∀ x, (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ A) := by
  constructor
  · intro h x
    subst h
    exact ⟨fun mm => mm, fun mm => mm⟩
  · intro h
    exact Set.ext fun x => ⟨fun m => (h x).1 m, fun m => (h x).2 m⟩

/-! ## marchal2.hl:1245 SET_OF_0_TO_3 -/

/-- HOL `SET_OF_0_TO_3` (marchal2.hl:1245). -/
theorem SET_OF_0_TO_3 : {j : ℕ | j < 4} = {0, 1, 2, 3} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ## marchal2.hl:1260 SET_OF_0_TO_2 -/

/-- HOL `SET_OF_0_TO_2` (marchal2.hl:1260). -/
theorem SET_OF_0_TO_2 : {j : ℕ | j ≤ 2} = {0, 1, 2} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ## marchal2.hl:1273 ZERO_LT_SQRT_2 -/

/-- HOL `ZERO_LT_SQRT_2` (marchal2.hl:1273). -/
theorem ZERO_LT_SQRT_2 : (1 : ℝ) < Real.sqrt 2 := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)

/-! ## marchal2.hl:1284 RCONE_GE_TRANS -/

/-- HOL `RCONE_GE_TRANS` (marchal2.hl:1284): membership persists along the
ray `a + t • r`. -/
theorem RCONE_GE_TRANS (a b : V3) (r : ℝ) (x : V3) (t : ℝ) (h0 : 0 ≤ t)
    (hx : a + x ∈ rconeGe a b r) : a + t • x ∈ rconeGe a b r := by
  simp only [rconeGe, Set.mem_setOf_eq] at hx ⊢
  have hdx : dist (a + x) a = ‖x‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hdx2 : dist (a + t • x) a = t * ‖x‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h0]
  have hx' : x ⬝ᵥ (b - a) ≥ ‖x‖ * dist b a * r := by
    have h := hx
    simp only [add_sub_cancel_left] at h
    rw [hdx] at h
    exact h
  have hdot : (a + t • x - a) ⬝ᵥ (b - a) = t * (x ⬝ᵥ (b - a)) := by
    simp
    ring
  have e1 : t * (x ⬝ᵥ (b - a)) ≥ t * (‖x‖ * dist b a * r) :=
    mul_le_mul_of_nonneg_left hx' h0
  have hrs : t * ‖x‖ * dist b a * r = t * (‖x‖ * dist b a * r) := by ring
  rw [hdot, hdx2, hrs]
  exact e1

/-! ### Private inner-algebra kit for the two rcone/voronoi giants

The `⬝ᵥ` dot on `V3` coerces through `WithLp`, so rewriting inside dot
arguments is shape-fragile; all algebra below is carried out in `inner ℝ`
(native `V3` arguments) and bridged back with `inner_eq_dot`. -/

/-- Pythagoras on the inner product. -/
private theorem p12_pythI {u v : V3} (h : inner ℝ u v = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

/-- Real-linearity of `inner ℝ` in the left argument. -/
private theorem p12_hsmL (t : ℝ) (u v : V3) : inner ℝ (t • u) v = t * inner ℝ u v :=
  (inner_smul_real_left u v t).trans (smul_eq_mul t (inner ℝ u v))

/-- Real-linearity of `inner ℝ` in the right argument. -/
private theorem p12_hsmR (t : ℝ) (u v : V3) : inner ℝ u (t • v) = t * inner ℝ u v :=
  (inner_smul_real_right u v t).trans (smul_eq_mul t (inner ℝ u v))

/-! ## marchal2.hl:1302 RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA -/

/-- HOL `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA` (marchal2.hl:1302).
CLOSED 2026-09-30 (PA12 lane): the foot of the perpendicular from `x` to the
line `affineSpan {a, b}` is `a + t • (b - a)` with
`t = ((x - a) ⬝ᵥ (b - a)) / ((b - a) ⬝ᵥ (b - a))`; `t < 0` contradicts the cone
bound, `t > 1` contradicts the Voronoi cell (`‖x - a‖ ≤ ‖x - b‖` vs
Pythagoras). -/
theorem RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA (a b : V3) (r : ℝ)
    (x : V3) (V : Set V3) (hr : 0 < r) (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V)
    (hx : x ∈ rconeGe a b r ∩ voronoiClosed V a) :
    ∃ s, s ∈ convexHull ℝ {a, b} ∧ (x - s) ⬝ᵥ (a - b) = 0 := by
  obtain ⟨hcone0, hcell0⟩ := hx
  have hcone : (x - a) ⬝ᵥ (b - a) ≥ dist x a * dist b a * r := hcone0
  have hcell : ∀ w ∈ V, dist x a ≤ dist x w := hcell0
  -- inner kit
  have hconeI : inner ℝ (x - a) (b - a) ≥ dist x a * dist b a * r := by
    rw [inner_eq_dot]; exact hcone
  have hDposI : (0 : ℝ) < inner ℝ (b - a) (b - a) := by
    have h := real_inner_self_eq_norm_sq (b - a)
    rw [h]
    have h2 : ((b - a : V3)) ≠ 0 := by
      intro h0
      exact hab (sub_eq_zero.mp h0).symm
    exact pow_pos (norm_pos_iff.mpr h2) 2
  have hnum : (0 : ℝ) ≤ inner ℝ (x - a) (b - a) :=
    le_trans (by positivity) hconeI
  set t : ℝ := inner ℝ (x - a) (b - a) / inner ℝ (b - a) (b - a) with htdef
  have htkeyI : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    rw [htdef]
    field_simp
  have ht0 : (0 : ℝ) ≤ t := div_nonneg hnum hDposI.le
  by_cases htn : t < 0
  · -- t < 0 contradicts the cone bound
    exfalso
    have hneg : inner ℝ (x - a) (b - a) < 0 := by
      rw [htkeyI]
      exact mul_neg_of_neg_of_pos htn hDposI
    linarith
  by_cases htt : t < 1
  · -- 0 ≤ t ≤ 1: the segment membership goes through
    refine ⟨a + t • (b - a), ?_, ?_⟩
    · rw [p12_hull_pair]
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      module
    · -- orthogonality
      have horthI : inner ℝ (x - (a + t • (b - a))) (b - a) = 0 := by
        have hdec : x - (a + t • (b - a)) = (x - a) - t • (b - a) := by abel
        rw [hdec, inner_sub_left, p12_hsmL t, htkeyI]
        ring
      have hb := inner_eq_dot (x - (a + t • (b - a))) (a - b)
      have hAB : inner ℝ (x - (a + t • (b - a))) (a - b) = 0 := by
        rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right,
          horthI, neg_zero]
      exact hb.symm.trans hAB
  · -- t ≥ 1: the Voronoi cell gives ‖x-a‖ ≤ ‖x-b‖, Pythagoras gives the opposite
    exfalso
    have hle : dist x a ≤ dist x b := hcell b hb
    have hle2 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      have h3 := hle
      rw [dist_eq_norm x a, dist_eq_norm x b] at h3
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact h3
    have hxsd : inner ℝ (x - (a + t • (b - a))) (b - a) = 0 := by
      have hdec : x - (a + t • (b - a)) = (x - a) - t • (b - a) := by abel
      rw [hdec, inner_sub_left, p12_hsmL t, htkeyI]
      ring
    have hsqA : ‖x - a‖ ^ 2
        = ‖x - (a + t • (b - a))‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
      have h1 := p12_pythI (u := x - (a + t • (b - a))) (v := t • (b - a))
        (by rw [p12_hsmR t, hxsd, mul_zero])
      have h2 : ‖t • (b - a)‖ ^ 2 = t ^ 2 * inner ℝ (b - a) (b - a) := by
        rw [← real_inner_self_eq_norm_sq, p12_hsmR t, p12_hsmL t]
        ring
      rw [show x - a = (x - (a + t • (b - a))) + t • (b - a) from by abel]
      rw [h1, h2]
    have hsqB : ‖x - b‖ ^ 2
        = ‖x - (a + t • (b - a))‖ ^ 2 + (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
      have h3 : ((a + t • (b - a)) - b : V3) = -((1 - t) • (b - a)) := by
        simp only [sub_smul, one_smul]
        abel
      have hvec : x - b = (x - (a + t • (b - a))) + ((a + t • (b - a)) - b) := by abel
      have hside : inner ℝ (x - (a + t • (b - a))) ((a + t • (b - a)) - b) = 0 := by
        rw [h3, inner_neg_right, p12_hsmR (1 - t), hxsd, mul_zero, neg_zero]
      have h1 := p12_pythI (u := x - (a + t • (b - a))) (v := (a + t • (b - a)) - b) hside
      have h2 : ‖(a + t • (b - a)) - b‖ ^ 2
          = (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
        rw [h3, norm_neg, ← real_inner_self_eq_norm_sq, p12_hsmR (1 - t),
          p12_hsmL (1 - t)]
        ring
      rw [hvec, h1, h2]
    have hsq : t ^ 2 * inner ℝ (b - a) (b - a)
        ≤ (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [hsqA, hsqB] at hle2
      linarith
    nlinarith [mul_pos hDposI (show (0:ℝ) < 2 * t - 1 by linarith)]

/-! ## marchal2.hl:1440 RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE -/

/-- HOL `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE` (marchal2.hl:1440).
CLOSED 2026-09-30 (PA12 lane): with the projection point `s` of the
`RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA` written as
`s = (1 - t) • a + t • b` (`t ∈ [0,1]`), the orthogonality `(x - s) ⬝ᵥ (a - b) = 0`
gives `(x - a) ⬝ᵥ (b - a) = t ‖b - a‖²`, `(x - b) ⬝ᵥ (a - b) = (1 - t) ‖b - a‖²`
and the Pythagorean splits `‖x - a‖² = ‖x - s‖² + t²‖b - a‖²`,
`‖x - b‖² = ‖x - s‖² + (1 - t)²‖b - a‖²`; the Voronoi cell membership
(`dist x a ≤ dist x b`, i.e. `t ≤ 1 - t`) then yields
`t ‖x - b‖ ≤ (1 - t) ‖x - a‖`, and chaining with the `rconeGe a b r` bound
finishes (degenerate cases `t = 0` forcing `x = a`, and `x = b` forcing
`a = b`, handled separately). -/
theorem RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE (V : Set V3) (a b : V3) (r : ℝ)
    (x : V3) (hp : Packing V) (hs : saturated V) (ha : a ∈ V) (hb : b ∈ V)
    (hab : a ≠ b) (hr : 0 < r) (hrle : r ≤ 1)
    (hx1 : x ∈ rconeGe a b r) (hx2 : x ∈ voronoiClosed V a) :
    x ∈ rconeGe b a r := by
  suffices key : (x - b) ⬝ᵥ (a - b) ≥ dist x b * dist a b * r by
    simpa only [rconeGe, Set.mem_setOf_eq] using key
  obtain ⟨s, hs_seg, hs_orth0⟩ := RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA
    a b r x V hr hab ha hb ⟨hx1, hx2⟩
  rw [p12_hull_pair] at hs_seg
  obtain ⟨u, t, hu, ht0, huw, hs_vec⟩ := hs_seg
  have hu' : u = 1 - t := by linarith
  have hcell : ∀ w ∈ V, dist x a ≤ dist x w := hx2
  -- inner kit
  have hsI : inner ℝ (x - s) (b - a) = 0 := by
    have h1 : inner ℝ (x - s) (b - a) = -inner ℝ (x - s) (a - b) := by
      rw [show (b - a : V3) = -(a - b) from (neg_sub a b).symm, inner_neg_right]
    have h2 : inner ℝ (x - s) (a - b) = 0 :=
      (inner_eq_dot (x - s) (a - b)).trans hs_orth0
    rw [h1, h2, neg_zero]
  have hconeI : inner ℝ (x - a) (b - a) ≥ dist x a * dist b a * r := by
    rw [inner_eq_dot]; exact hx1
  have hDposI : (0 : ℝ) < inner ℝ (b - a) (b - a) := by
    have h := real_inner_self_eq_norm_sq (b - a)
    rw [h]
    have h2 : ((b - a : V3)) ≠ 0 := by
      intro h0
      exact hab (sub_eq_zero.mp h0).symm
    exact pow_pos (norm_pos_iff.mpr h2) 2
  have hsa : s - a = t • (b - a) := by
    rw [← hs_vec, hu']
    module
  have hsb : s - b = -(u • (b - a)) := by
    rw [← hs_vec, hu']
    module
  -- F1 : inner (x - a) (b - a) = t * inner (b - a) (b - a)
  have hF1I : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    have hdec : x - a = (x - s) + (s - a) := by abel
    rw [hdec, inner_add_left, hsI, hsa, p12_hsmL t]
    ring
  -- Pythagoras squares
  have hpytA : ‖x - a‖ ^ 2 = ‖x - s‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
    have hside : inner ℝ (x - s) (s - a) = 0 := by
      rw [hsa, p12_hsmR t, hsI, mul_zero]
    have h1 := p12_pythI (u := x - s) (v := s - a) hside
    have h2 : ‖t • (b - a)‖ ^ 2 = t ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [← real_inner_self_eq_norm_sq, p12_hsmR t, p12_hsmL t]
      ring
    rw [show x - a = (x - s) + (s - a) from by abel]
    rw [h1, hsa, h2]
  have hpytB : ‖x - b‖ ^ 2 = ‖x - s‖ ^ 2 + u ^ 2 * inner ℝ (b - a) (b - a) := by
    have hside : inner ℝ (x - s) (s - b) = 0 := by
      rw [hsb, inner_neg_right, p12_hsmR u, hsI, mul_zero, neg_zero]
    have h1 := p12_pythI (u := x - s) (v := s - b) hside
    have h2 : ‖-(u • (b - a))‖ ^ 2 = u ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [norm_neg, ← real_inner_self_eq_norm_sq, p12_hsmR u, p12_hsmL u]
      ring
    rw [show x - b = (x - s) + (s - b) from by abel]
    rw [h1, hsb, h2]
  -- the cell gives t ≤ u
  have htu : t ≤ u := by
    have h3 := hcell b hb
    rw [dist_eq_norm x a, dist_eq_norm x b] at h3
    have h6 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact h3
    rw [hpytA, hpytB] at h6
    by_contra hcon
    push_neg at hcon
    have h8 : u ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [hu, ht0]) hcon
    have h9 : u ^ 2 * inner ℝ (b - a) (b - a)
        < t ^ 2 * inner ℝ (b - a) (b - a) :=
      mul_lt_mul_of_pos_right h8 hDposI
    linarith
  -- eliminate x = b
  have hxb : (x : V3) ≠ b := by
    intro he
    have h := hcell b hb
    rw [he, dist_self] at h
    exact hab (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm
  rcases eq_or_ne t 0 with htz | htnz
  · -- t = 0 → x = a; the key is then just r ≤ 1
    have h1 : inner ℝ (x - a) (b - a) = 0 := by rw [hF1I, htz, zero_mul]
    have hxa : x = a := by
      have h2 : dist x a = 0 := by
        by_contra hc
        have h3 : (0:ℝ) < dist x a * dist b a * r := by
          refine mul_pos (mul_pos (lt_of_le_of_ne dist_nonneg ?_)
            (dist_pos.mpr (fun he => hab he.symm))) hr
          intro he
          exact hc he.symm
        linarith
      exact dist_eq_zero.mp h2
    rw [hxa, dist_eq_norm a b]
    -- goal: (a - b) ⬝ᵥ (a - b) ≥ ‖a - b‖ * ‖a - b‖ * r
    have hfin : ‖a - b‖ * ‖a - b‖ * r ≤ inner ℝ (a - b) (a - b) := by
      have hd : inner ℝ (a - b) (a - b) = ‖a - b‖ * ‖a - b‖ := by
        rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right,
          inner_neg_left, neg_neg, real_inner_self_eq_norm_sq, norm_neg,
          norm_sub_rev b a, pow_two]
      have h11 : ‖a - b‖ * ‖a - b‖ * r ≤ ‖a - b‖ * ‖a - b‖ := by
        nlinarith [hrle, sq_nonneg ‖a - b‖]
      exact le_trans h11 (le_of_eq hd.symm)
    exact hfin.trans (inner_eq_dot (a - b) (a - b)).le
  · -- main chain
    have htp : (0 : ℝ) < t := lt_of_le_of_ne ht0 (Ne.symm htnz)
    have hsq2 : (t * ‖x - b‖) ^ 2 ≤ (u * ‖x - a‖) ^ 2 := by
      rw [mul_pow, mul_pow, hpytB, hpytA]
      nlinarith [htu, sq_nonneg t, sq_nonneg u, sq_nonneg ‖x - s‖,
        mul_nonneg (sub_nonneg.mpr htu) (add_nonneg hu ht0)]
    have hkey2 : t * ‖x - b‖ ≤ u * ‖x - a‖ :=
      le_of_sq_le_sq hsq2 (mul_nonneg hu (norm_nonneg _))
    have hrpos : (0:ℝ) ≤ ‖b - a‖ * r := mul_nonneg (norm_nonneg _) hr.le
    have h8I : ‖x - a‖ * ‖b - a‖ * r ≤ t * inner ℝ (b - a) (b - a) := by
      have hd1 : dist x a = ‖x - a‖ := dist_eq_norm x a
      have hd2 : dist b a = ‖b - a‖ := dist_eq_norm b a
      have hc := hconeI.le
      rw [hd1, hd2] at hc
      exact hc.trans hF1I.le
    have hstep1 : t * ‖x - b‖ * (‖b - a‖ * r) ≤ u * ‖x - a‖ * (‖b - a‖ * r) :=
      mul_le_mul_of_nonneg_right hkey2 hrpos
    have hstep2 : u * ‖x - a‖ * (‖b - a‖ * r) ≤ u * (t * inner ℝ (b - a) (b - a)) := by
      have h2d : u * ‖x - a‖ * (‖b - a‖ * r)
          = u * (‖x - a‖ * ‖b - a‖ * r) := by ring
      rw [h2d]
      exact mul_le_mul_of_nonneg_left h8I hu
    have hstep3 : t * ‖x - b‖ * (‖b - a‖ * r) ≤ u * (t * inner ℝ (b - a) (b - a)) :=
      le_trans hstep1 hstep2
    have hgoalI : ‖x - b‖ * (‖b - a‖ * r) ≤ u * inner ℝ (b - a) (b - a) := by
      nlinarith [hstep3, htp, hu, ht0]
    have hgoalI' : dist x b * dist a b * r ≤ u * inner ℝ (b - a) (b - a) := by
      rw [dist_eq_norm x b, dist_eq_norm a b, norm_sub_rev a b, mul_assoc]
      exact hgoalI
    have hsI2 : inner ℝ (x - s) (a - b) = 0 := by
      rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right, hsI,
        neg_zero]
    have h1 : inner ℝ (x - b) (a - b) = u * inner ℝ (b - a) (b - a) := by
      have hdec : x - b = (x - s) + (s - b) := by abel
      rw [hdec, inner_add_left, hsI2, hsb, inner_neg_left, p12_hsmL u]
      rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right]
      ring
    have hA : inner ℝ (x - b) (a - b) = u * inner ℝ (b - a) (b - a) := h1
    have hKeyLHS : (x - b) ⬝ᵥ (a - b) = u * ((b - a) ⬝ᵥ (b - a)) :=
      (inner_eq_dot (x - b) (a - b)).symm.trans
        (hA.trans (congrArg (fun r => u * r) (inner_eq_dot (b - a) (b - a)).symm))
    have hmid : dist x b * dist a b * r ≤ u * ((b - a) ⬝ᵥ (b - a)) :=
      hgoalI'.trans (mul_le_mul_of_nonneg_left (inner_eq_dot (b - a) (b - a)).le hu)
    have hgoalD : dist x b * dist a b * r ≤ (x - b) ⬝ᵥ (a - b) :=
      hmid.trans hKeyLHS.symm.le
    exact hgoalD

/-! ## marchal2.hl:1693 OMEGA_LIST_1_EXPLICIT_NEW -/

/-- HOL `OMEGA_LIST_1_EXPLICIT_NEW` (marchal2.hl:1693): the `hl [a;b] < √2`
variant of the omega-explicit lemma (differs from PackingAuto8's
`OMEGA_LIST_1_EXPLICIT`, whose hypothesis bounds `hl ul` of the full list).
Both reduce to the Rogers `XNHPWAB1` content applied to the pair `[a, b]`.
九发波真化（2026-10-19, lane pa24reuhady）：消费面从 PA2 收割 shim
`XNHPWAB1_concl`（PA2 因 import 成环不可达 PA7 真件，shim 仍在册供 PA8
`OMEGA_LIST_{1,2,3}_EXPLICIT` 消费）换接为 PA7 r3 lane 真证本体
`XNHPWAB1`（PA12 已 import PA7，前提 `saturated` 弃用——PA7 形仅取
`Packing`）。语句零改动；本件经此 axiom 三零（PA2 shim 残余债务记于
PA8 消费面，九发波二处方）。 -/
theorem OMEGA_LIST_1_EXPLICIT_NEW (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [a, b, c, d]) (hh : hl [a, b] < Real.sqrt 2) :
    omegaListN V ul 1 = circumcenter {a, b} := by
  rw [hul] at hb ⊢
  have hb1 : barV V 1 [a, b] := by
    simpa using BARV_INITIAL_SUBLIST V 3 [a, b, c, d] [a, b] hb
      (INITIAL_SUBLIST_APPEND [a, b] [c, d]) (by simp)
  have h1 : omegaListN V [a, b, c, d] 1 = omegaList V [a, b] := by
    show closestPoint (voronoiList V (truncateSimplex 1 [a, b, c, d])) (hdV [a, b, c, d])
        = closestPoint (voronoiList V (truncateSimplex 1 [a, b])) (hdV [a, b])
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).1]
    rfl
  have hcen : omegaList V [a, b] = circumcenter (setOfList [a, b]) :=
    XNHPWAB1 V [a, b] 1 _hp hb1 hh
  rw [h1, hcen]
  exact congrArg circumcenter (by ext x; simp [setOfList])

/-! ## marchal2.hl:1724 IN_SET_IMP_IN_CONVEX_HULL_SET -/

/-- HOL `IN_SET_IMP_IN_CONVEX_HULL_SET` (marchal2.hl:1724). -/
theorem IN_SET_IMP_IN_CONVEX_HULL_SET (a : V3) (S : Set V3) (ha : a ∈ S) :
    a ∈ convexHull ℝ S := subset_convexHull ℝ S ha

/-! ## marchal2.hl:1737 CONVEX_HULL_BREAK_KY_LEMMA -/

/-- HOL `CONVEX_HULL_BREAK_KY_LEMMA` (marchal2.hl:1737). CLOSED 2026-09-30
(PA12 lane): coefficient algebra on `CONVEX_HULL_4`; the split parameters
`(q, k)` of `x = q • a + k • b` come from `mem_segment_iff_div`. Honest copy
of PackingAuto13's `p13_hull_break4`, which until now worked around this very
sorry. -/
theorem CONVEX_HULL_BREAK_KY_LEMMA (a b c d x : V3) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ {a, b, c, d} =
      convexHull ℝ {a, x, c, d} ∪ convexHull ℝ {x, b, c, d} := by
  classical
  have hxco : ∃ q k : ℝ, 0 ≤ q ∧ 0 ≤ k ∧ q + k = 1 ∧ x = q • a + k • b := by
    rw [mem_segment_iff_div] at hx
    obtain ⟨α, β, hα, hβ, hsum, hse⟩ := hx
    refine ⟨α / (α + β), β / (α + β), div_nonneg hα (le_of_lt hsum),
      div_nonneg hβ (le_of_lt hsum), ?_, hse.symm⟩
    rw [← add_div, div_self hsum.ne']
  obtain ⟨q, k, hq, hk, hqk, hxL⟩ := hxco
  have hxh : x ∈ convexHull ℝ ({a, b} : Set V3) := by
    rw [hxL]
    have hset4 : convexHull ℝ ({a, b} : Set V3) = convexHull ℝ {a, b, b, b} := by
      congr 1
      ext y
      simp
    rw [hset4, CONVEX_HULL_4]
    refine ⟨q, k, 0, 0, hq, hk, by norm_num, by norm_num, by linarith, ?_⟩
    simp
  have hmono1 : convexHull ℝ {a, x, c, d} ⊆ convexHull ℝ {a, b, c, d} := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact convexHull_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto) hxh
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
  have hmono2 : convexHull ℝ {x, b, c, d} ⊆ convexHull ℝ {a, b, c, d} := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact convexHull_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto) hxh
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [CONVEX_HULL_4] at hz
    obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, hzvec⟩ := hz
    by_cases hk0 : k = 0
    · -- x = a
      have hxa : x = a := by
        rw [hxL, hk0, zero_smul, add_zero]
        have hq1 : q = 1 := by linarith
        rw [hq1, one_smul]
      refine Set.mem_union_right _ ?_
      rw [CONVEX_HULL_4]
      refine ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, ?_⟩
      rw [hzvec, hxa]
    by_cases hq0 : q = 0
    · -- x = b
      have hxb : x = b := by
        rw [hxL, hq0, zero_smul, zero_add]
        have hk1 : k = 1 := by linarith
        rw [hk1, one_smul]
      refine Set.mem_union_left _ ?_
      rw [CONVEX_HULL_4]
      refine ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, ?_⟩
      rw [hzvec, hxb]
    have hqnz : q ≠ 0 := hq0
    have hknz : k ≠ 0 := hk0
    have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hqnz)
    have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hknz)
    by_cases h2 : t2 = 0
    · -- t2 = 0: zero weight on b
      refine Set.mem_union_left _ ?_
      rw [CONVEX_HULL_4]
      refine ⟨t1, 0, t3, t4, ht1, by norm_num, ht3, ht4, ?_, ?_⟩
      · linarith
      · rw [hzvec, h2]
        module
    have ht2p : 0 < t2 := by
      refine lt_of_le_of_ne ht2 ?_
      intro hcon
      exact h2 hcon.symm
    set S := t1 + t2 with hSdef
    have hSp : 0 < S := by rw [hSdef]; linarith
    rcases le_or_gt (t2 / S) k with htle | hgt
    · -- p ∈ hull {a, x, c, d}: split at k
      refine Set.mem_union_left _ ?_
      rw [CONVEX_HULL_4]
      have hkey1 : t2 ≤ S * k := by
        have h1 := (div_le_iff₀ hSp).mp htle
        rw [mul_comm] at h1
        exact h1
      have hac2 : (t2 / k) * k = t2 := by field_simp
      have hac1 : S - t2 / k + (t2 / k) * q = t1 := by
        have h1 : (t2 / k) * (q + k) = (t2 / k) * q + (t2 / k) * k := mul_add _ _ _
        rw [hqk, mul_one, hac2] at h1
        linarith
      have hvec : t1 • a + t2 • b + t3 • c + t4 • d
          = (S - t2 / k) • a + (t2 / k) • x + t3 • c + t4 • d := by
        rw [hxL, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hac1, hac2]
      refine ⟨S - t2 / k, t2 / k, t3, t4, sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr hkey1),
        div_nonneg ht2 hkpos.le, ht3, ht4, ?_, ?_⟩
      · linarith
      · rw [hzvec, hvec]
    · -- p ∈ hull {x, b, c, d}: split at q
      refine Set.mem_union_right _ ?_
      rw [CONVEX_HULL_4]
      have hkey2 : S * k ≤ t2 := by
        have h1 : k * S < t2 := (lt_div_iff₀ hSp).mp hgt
        rw [mul_comm]
        exact le_of_lt h1
      have hac1' : (t1 / q) * q = t1 := by field_simp
      have key2 : (t1 / q) * k + (S - t1 / q) = t2 := by
        have h1 : (t1 / q) * (k + q) = (t1 / q) * k + (t1 / q) * q := mul_add _ _ _
        rw [add_comm k q, hqk, mul_one, hac1'] at h1
        linarith
      have hν2 : 0 ≤ S - t1 / q := by
        rw [sub_nonneg, div_le_iff₀ hqpos]
        have h4 : t1 = t1 * q + t1 * k := by rw [← mul_add, hqk, mul_one]
        have h5 : S * q = t1 * q + t2 * q := by rw [hSdef, add_mul]
        have hA : t1 * k + t2 * k = S * k := by rw [← add_mul, ← hSdef]
        have hB : t2 * q + t2 * k = t2 := by rw [← mul_add, hqk, mul_one]
        linarith
      have hvec2 : t1 • a + t2 • b + t3 • c + t4 • d
          = (t1 / q) • x + (S - t1 / q) • b + t3 • c + t4 • d := by
        rw [hxL, smul_add, smul_smul, smul_smul, hac1']
        rw [add_assoc (t1 • a) ((t1 / q * k) • b) ((S - t1 / q) • b), ← add_smul, key2]
      refine ⟨t1 / q, S - t1 / q, t3, t4, div_nonneg ht1 hqpos.le, hν2, ht3, ht4, ?_, ?_⟩
      · linarith
      · rw [hzvec, hvec2]
  · intro z hz
    rcases hz with h | h
    · exact hmono1 h
    · exact hmono2 h

/-! ## marchal2.hl:2002 CONVEX_HULL_4_SUBSET_AFF_GE_2_2 -/

/-- HOL `CONVEX_HULL_4_SUBSET_AFF_GE_2_2` (marchal2.hl:2002). -/
theorem CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} ⊆ affGe {a, b} {c, d} := by
  have hfin : (({a, b} : Set V3) ∪ {c, d}).Finite := by simp
  have hverts : ({a, b, c, d} : Set V3) ⊆ affGe {a, b} {c, d} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    have ha : a ∈ ({a, b} : Set V3) := by simp
    have hb' : b ∈ ({a, b} : Set V3) := by simp
    have hc' : c ∈ ({c, d} : Set V3) := by simp
    have hd' : d ∈ ({c, d} : Set V3) := by simp
    rcases hw with rfl | rfl | rfl | rfl
    · exact p12_mem_affGe_vertex hfin ha
    · exact p12_mem_affGe_vertex hfin hb'
    · exact p12_mem_affGe_vertex_t hfin hc'
    · exact p12_mem_affGe_vertex_t hfin hd'
  exact convexHull_min hverts (p12_convex_affGe hfin)

/-! ## marchal2.hl:2117 AFF_INDEPENDENT_SET_OF_LIST_BARV -/

/-- HOL `AFF_INDEPENDENT_SET_OF_LIST_BARV` (marchal2.hl:2117). CLOSED 2026-09-30
(PA12 lane): `MHFTTZN1` (PackingAuto6) gives `affDim (setOfList ul) = 3` and the
list bound `Nat.card (setOfList ul) ≤ 4` feeds PA6's `p6_affdep_of_dim`
(Rogers `AFFINE_INDEPENDENT_IFF_CARD` content). -/
theorem AFF_INDEPENDENT_SET_OF_LIST_BARV (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ¬affineDependent (setOfList ul) := by
  have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by ext x; simp [setOfList]
  have hfin : (setOfList ul).Finite := by rw [hE]; exact ul.toFinset.finite_toSet
  have hcard : ((Nat.card (setOfList ul) : ℕ) : ℤ) ≤ 4 := by
    have h2 : Nat.card (setOfList ul) = ul.toFinset.card := by
      rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    have h3 : ul.toFinset.card ≤ ul.length := List.toFinset_card_le ul
    have h4 : ul.length = 4 := _hb.1
    omega
  have hdim : affDim (setOfList ul) = 3 := MHFTTZN1 V ul 3 _hp _hb
  exact p6_affdep_of_dim (setOfList ul) hfin (by omega)

/-- HOL `AFF_DIM_EQ_0` (set theory): a set of affine dimension `0` is a
singleton (`∅ ↦ -1` forces nonemptiness). -/
private theorem p12_affDim_eq_zero (S : Set V3) (h : affDim S = 0) :
    ∃ a : V3, S = {a} := by
  have hne : S ≠ ∅ := by
    intro he
    rw [he, affDim_empty] at h
    norm_num at h
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
  refine ⟨a, ?_⟩
  have hd : affDim S = ((Module.finrank ℝ (vectorSpan ℝ S) : ℕ) : ℤ) := if_neg hne
  have hfr : (Module.finrank ℝ (vectorSpan ℝ S) : ℕ) = 0 := by omega
  have hbot : vectorSpan ℝ S = ⊥ := (Submodule.finrank_eq_zero).mp hfr
  ext b
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hb
    have hdir : (b - a : V3) ∈ vectorSpan ℝ S := by
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨b, hb, a, ha, rfl⟩)
    rw [hbot] at hdir
    have h0 : (b - a : V3) = 0 := Submodule.mem_bot ℝ |>.mp hdir
    exact sub_eq_zero.mp h0
  · intro hb
    rw [hb]
    exact ha

/-! ## marchal2.hl:2231 VORONOI_LIST_3_SINGLETON_EXPLICIT -/

/-- HOL `VORONOI_LIST_3_SINGLETON_EXPLICIT` (marchal2.hl:2231). CLOSED
2026-09-30 (PA12 lane), HL proof translated: `barV`'s `voronoi_nondg` clause on
`ul` itself gives `affDim (voronoiList V ul) = 0`, whence the cell is a
singleton `{a}` (`p12_affDim_eq_zero`); the cell membership plus
`setOfList ul ⊆ V` makes `a` equidistant from the four vertices; `affDim
(setOfList ul) = 3` (`MHFTTZN1`) turns the affine span into the whole space, so
`OAPVION3` identifies `a` with the circumcenter, and `OAPVION2` reads off
`hl ul`. -/
theorem VORONOI_LIST_3_SINGLETON_EXPLICIT (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ∃ a, voronoiList V ul = {a} ∧ a = circumcenter (setOfList ul) ∧
      hl ul = dist (hdV ul) a := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul _hb
  subst hul
  have hinit : initialSublist [u0, u1, u2, u3] [u0, u1, u2, u3] :=
    ⟨[], (List.append_nil _).symm⟩
  have hvn : voronoiNondg V [u0, u1, u2, u3] := _hb.2 [u0, u1, u2, u3] ⟨hinit, by simp⟩
  have hsubV : setOfList [u0, u1, u2, u3] ⊆ V := hvn.2.1
  have hd0 : affDim (voronoiList V [u0, u1, u2, u3])
      + ((([u0, u1, u2, u3] : List V3).length : ℕ) : ℤ) = 4 := hvn.2.2
  have hdim0 : affDim (voronoiList V [u0, u1, u2, u3]) = 0 := by norm_num at hd0; omega
  obtain ⟨a, ha⟩ := p12_affDim_eq_zero _ hdim0
  have hamem : a ∈ voronoiList V [u0, u1, u2, u3] := ha ▸ rfl
  have hcell : ∀ u ∈ setOfList [u0, u1, u2, u3], ∀ w ∈ V, dist a u ≤ dist a w := by
    intro u hu w hw
    have h1 : a ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList [u0, u1, u2, u3]} := by
      rw [voronoiList, voronoiSet] at hamem
      exact hamem
    rw [Set.mem_sInter] at h1
    exact h1 (voronoiClosed V u) ⟨u, hu, rfl⟩ w hw
  have hu0 : u0 ∈ setOfList [u0, u1, u2, u3] := by simp [setOfList]
  have hcell' : ∀ u ∈ setOfList [u0, u1, u2, u3], dist a u = dist a u0 := by
    intro u hu
    exact le_antisymm (hcell u hu u0 (hsubV hu0)) (hcell u0 hu0 u (hsubV hu))
  have hdep : ¬affineDependent (setOfList [u0, u1, u2, u3]) :=
    AFF_INDEPENDENT_SET_OF_LIST_BARV V [u0, u1, u2, u3] _hp _hs _hb
  have hSne : (setOfList [u0, u1, u2, u3]).Nonempty := ⟨u0, hu0⟩
  have hne : setOfList [u0, u1, u2, u3] ≠ ∅ := Set.nonempty_iff_ne_empty.mp hSne
  have hdim3 : affDim (setOfList [u0, u1, u2, u3]) = 3 :=
    MHFTTZN1 V [u0, u1, u2, u3] 3 _hp _hb
  have hfr3 : Module.finrank ℝ (vectorSpan ℝ (setOfList [u0, u1, u2, u3]))
      = Module.finrank ℝ V3 := by
    have hkey : affDim (setOfList [u0, u1, u2, u3])
        = ((Module.finrank ℝ (vectorSpan ℝ (setOfList [u0, u1, u2, u3])) : ℕ) : ℤ) := if_neg hne
    rw [hdim3] at hkey
    rw [finrank_euclideanSpace_fin]
    omega
  have hdir : vectorSpan ℝ (setOfList [u0, u1, u2, u3]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfr3
  have hspanmem : ∀ p : V3, p ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3]) : Set V3) := by
    intro p
    have hq : u0 ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3]) : Set V3) :=
      subset_affineSpan ℝ _ hu0
    have hdir2 : (p - u0 : V3) ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3])).direction := by
      rw [direction_affineSpan]
      rw [hdir]
      simp
    have hpv : (p : V3) = (p - u0) +ᵥ u0 := by
      rw [vadd_eq_add]
      abel
    rw [hpv]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir2 hq
  have hac : a = circumcenter (setOfList [u0, u1, u2, u3]) :=
    OAPVION3 (setOfList [u0, u1, u2, u3]) hdep a (hspanmem a) ⟨dist a u0, hcell'⟩
  refine ⟨a, ha, hac, ?_⟩
  have hO2 := OAPVION2 (setOfList [u0, u1, u2, u3]) hdep u0 hu0
  show radV (setOfList [u0, u1, u2, u3]) = dist (hdV [u0, u1, u2, u3]) a
  rw [hO2, ← hac, dist_comm]
  rfl

/-! ## marchal2.hl:2393 SIMPLEX_FURTHEST_LT_2 -/

/-- HOL `SIMPLEX_FURTHEST_LT_2` (marchal2.hl:2393): a hull point outside the
set is strictly closer to `a` than some set point. Strict convexity of the
Euclidean ball: `x` is a convex combination over `hs.toFinset`; its support
holds two distinct points (else `x` would be a vertex, i.e. `x ∈ s`), so
`norm_sum_lt_of_strictConvexSpace` bounds `x` strictly inside the ball of the
max-distance vertex `ystar`. Matches `PackingAuto11.simplexFurthestLt2`. -/
theorem SIMPLEX_FURTHEST_LT_2 (a : V3) (s : Set V3) (hs : s.Finite)
    (hx : x ∈ convexHull ℝ s) (hxs : x ∉ s) :
    ∃ y, y ∈ s ∧ ‖x - a‖ < ‖y - a‖ := by
  classical
  let T := hs.toFinset
  have hxT : x ∈ convexHull ℝ (T : Set V3) := by
    simpa [T, hs.coe_toFinset] using hx
  rw [Finset.convexHull_eq] at hxT
  simp only [Set.mem_setOf_eq] at hxT
  obtain ⟨w, hw0, hw1, hcm⟩ := hxT
  have hxsum : (∑ y ∈ T, w y • y) = x := by
    calc
      (∑ y ∈ T, w y • y) = T.centerMass w id := (Finset.centerMass_eq_of_sum_1 T id hw1).symm
      _ = x := hcm
  have hsumn0 : (∑ y ∈ T, w y) ≠ 0 := by
    rw [hw1]
    norm_num
  have hsup : ∃ y ∈ T, w y ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero hsumn0
  have h2pts : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
    by_contra hc
    rcases hsup with ⟨q, hqT, hqw⟩
    have hzall : ∀ y ∈ T, y ≠ q → w y = 0 := by
      intro y hyT hyneQ
      by_contra hwy
      have hyq : y = q := by
        by_contra hyneq
        exact hc ⟨y, hyT, q, hqT, hyneq, hwy, hqw⟩
      exact hyneQ hyq
    have hsum : (∑ y ∈ T, w y • y) = w q • q := by
      exact Finset.sum_eq_single (s := T) (f := fun y => w y • y) (a := q)
        (fun y hyT hyq => by
          rw [hzall y hyT hyq, zero_smul])
        (fun h => False.elim (h hqT))
    have hwq1 : w q = 1 := by
      have hsumW : (∑ y ∈ T, w y) = w q :=
        Finset.sum_eq_single (s := T) (f := w) (a := q)
          (fun y hyT hyq => hzall y hyT hyq)
          (fun h => False.elim (h hqT))
      rw [hw1] at hsumW
      exact hsumW.symm
    have hxeq : x = q := by
      rw [← hxsum, hsum, hwq1, one_smul]
    have hqm : q ∈ s := (Set.Finite.mem_toFinset hs).mp hqT
    exact hxs (by simpa [hxeq] using hqm)
  rcases h2pts with ⟨i, hiT, j, hjT, hij, hwi, hwj⟩
  have hTne : T.Nonempty := ⟨i, hiT⟩
  have hIm : (T.image fun y => dist y a).Nonempty := Finset.image_nonempty.2 hTne
  let r : ℝ := (T.image fun y => dist y a).max' hIm
  have hle_r : ∀ y ∈ T, dist y a ≤ r := by
    intro y hy
    exact Finset.le_max' (T.image fun z => dist z a) (dist y a) (by
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have hrmem : r ∈ T.image fun y => dist y a := Finset.max'_mem _ _
  obtain ⟨ystar, hyt, hrdist⟩ := Finset.mem_image.mp hrmem
  have hzlt : (∑ y ∈ T, w y • (y - a)) = x - a := by
    calc
      (∑ y ∈ T, w y • (y - a))
          = ∑ y ∈ T, (w y • y + w y • (-a : V3)) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [sub_eq_add_neg, smul_add]
      _ = (∑ y ∈ T, w y • y) + (∑ y ∈ T, w y) • (-a : V3) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = x - a := by
            rw [hxsum, hw1]
            ext i
            rw [sub_eq_add_neg]
            simp
  have hznorm : ∀ y ∈ T, ‖y - a‖ ≤ r := by
    intro y hy
    rw [← dist_eq_norm]
    exact hle_r y hy
  have hmain := norm_sum_lt_of_strictConvexSpace (t := T) (w := w) (r := r)
    (z := fun y : V3 => y - a) hw0 hw1 hiT hjT (by
      intro hneq
      exact hij (sub_left_inj.mp hneq)) hwi hwj hznorm
  have hnorm_lt : ‖x - a‖ < r := by
    rw [hzlt] at hmain
    exact hmain
  have hfinal : ‖x - a‖ < ‖ystar - a‖ := by
    calc
      ‖x - a‖ < r := hnorm_lt
      _ = dist ystar a := hrdist.symm
      _ = ‖ystar - a‖ := dist_eq_norm _ _
  exact ⟨ystar, (Set.Finite.mem_toFinset hs).mp hyt, hfinal⟩

/-! ## marchal2.hl:2424 DIST_BETWEEN_FURTHEST_LT -/

/-- Squared distance to a segment point (variance identity). -/
private theorem p12_norm_sq_convex (u v : V3) (t : ℝ) :
    ‖((1 - t) • u + t • v : V3)‖ ^ 2
      = (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = @inner ℝ _ _ w w :=
    fun w => (real_inner_self_eq_norm_sq w).symm
  simp only [hnorm, inner_sub_right, inner_sub_left, inner_add_left, inner_add_right,
    real_inner_smul_right, real_inner_comm]
  ring

/-- HOL `DIST_BETWEEN_FURTHEST_LT` (marchal2.hl:2424): an interior point `s`
of the segment `[a, b]` is strictly closer to `x` than `a` whenever `b` is.
Squared-distance variance identity along the segment
(36-line HOL case analysis collapses to one strict inequality). -/
theorem DIST_BETWEEN_FURTHEST_LT (x a b s : V3) (hs : s ∈ segment ℝ a b)
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b)
    (hd : dist x b ≤ dist x a) : dist x s < dist x a := by
  rw [mem_segment_iff_div] at hs
  obtain ⟨α, β, hα, hβ, hsum, hse⟩ := hs
  have h1 : α / (α + β) + β / (α + β) = 1 := by
    rw [← add_div, div_self hsum.ne']
  set t := β / (α + β) with htdef
  have htge : 0 ≤ t := div_nonneg hβ (le_of_lt hsum)
  have ht1 : t ≤ 1 := by
    have hα0 : 0 ≤ α / (α + β) := div_nonneg hα hsum.le
    linarith
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le htge with h | h
    · rw [← h] at h1
      simp at h1
      rw [← hse, ← h, h1] at hsa
      simp at hsa
    · exact h
  have htl1 : t < 1 := by
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [← h] at h1
      have h1' : α / (α + β) = 0 := by linarith
      rw [← hse, h, h1'] at hsb
      simp at hsb
    · exact h
  have hbA : ((x - a : V3) - (x - b)) = (b - a : V3) := by abel
  have hids : (x : V3) - s = (1 - t) • (x - a) + t • (x - b) := by
    rw [← hse, show (α / (α + β) : ℝ) = 1 - t from by linarith]
    module
  have hsq : ‖x - s‖ ^ 2
      = (1 - t) * ‖x - a‖ ^ 2 + t * ‖x - b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
    rw [hids]
    have h2 := p12_norm_sq_convex (x - a) (x - b) t
    rw [hbA] at h2
    exact h2
  have hdb : ‖x - b‖ ^ 2 ≤ ‖x - a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hlt2 : ‖x - s‖ ^ 2 < ‖x - a‖ ^ 2 := by
    have hmul : t * ‖x - b‖ ^ 2 ≤ t * ‖x - a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdb htge
    have hpos : 0 < t * (1 - t) * ‖b - a‖ ^ 2 :=
      mul_pos (mul_pos ht0 (by linarith))
        (pow_pos (norm_pos_iff.mpr (fun e => hab (sub_eq_zero.mp e).symm)) 2)
    rw [hsq]
    linarith
  have hlt : ‖x - s‖ < ‖x - a‖ := (abs_lt_of_sq_lt_sq' hlt2 (norm_nonneg _)).2
  rwa [dist_eq_norm, dist_eq_norm]

/-! ## marchal2.hl:2445 ROGERS_EXPLICIT -/

/-- HOL `ROGERS_EXPLICIT` (marchal2.hl:2445): the Rogers simplex is the hull
of the four omega points. -/
theorem ROGERS_EXPLICIT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    rogers V ul = convexHull ℝ {hdV ul, omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  have h4 : ul.length = 4 := hb.1
  have hset : omegaListN V ul '' {j : ℕ | j < ul.length}
      = {hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} := by
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [h4] at hj
      interval_cases j
      · simp [hdV, omegaListN]
      · simp
      · simp
      · simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
  rw [rogers, hset]

/-! ## marchal2.hl:2502 CLOSEST_POINT_SING -/

/-- HOL `CLOSEST_POINT_SING` (marchal2.hl:2502). -/
theorem CLOSEST_POINT_SING (a b : V3) : closestPoint {a} b = a := by
  have hP : (Classical.epsilon fun y : V3 => y ∈ ({a} : Set V3) ∧
      ∀ z ∈ ({a} : Set V3), dist b y ≤ dist b z) = a := by
    have h := Classical.epsilon_spec (p := fun y : V3 => y ∈ ({a} : Set V3) ∧
      ∀ z ∈ ({a} : Set V3), dist b y ≤ dist b z)
      ⟨a, by simp, by intro z hz; simp at hz; subst hz; exact le_refl _⟩
    exact Set.mem_singleton_iff.1 h.1
  rw [closestPoint, hP]

/-! ## marchal2.hl:2516 MXI_EXPLICIT -/

/-- HOL `MXI_EXPLICIT` (marchal2.hl:2516). DISCHARGES the public form of
PackingAuto11's PRIVATE sorry'd `mxiExplicit`.

九发波真化（2026-10-19, lane pa24reuhady）：证明体从 PA2 收割 shim
`MXI_EXISTS_concl`（PA2 因 import 成环不可达 PA7/PA12 真件；shim 仍在册，
残余消费者 = PA11 `mxiExplicit`/PA20:2031/PA24 B3 支 `p24_caseB3_*`，
九发波二处方）换接为 HL 原证路线的真证装配（语句零改动）：
端点 1 `dist u0 ω₂ = hl (trunc 2) < √2`（PA7 `XNHPWAB1` 真件 + Rogers
`HL_EQ_DIST0` + PA8 `OMEGA_LIST_TRUNCATE_2`）；端点 2 `dist u0 ω₃ = hl ≥ √2`
（PA12 `VORONOI_LIST_3_SINGLETON_EXPLICIT`：barV 3 全表 voronoi 胞 =
{外心} 单点 + `CLOSEST_POINT_SING`）；跨球存在性 = `SEGMENT_INTER_CBALL_LEMMA`；
`mxi` 认同 = 定义 if 负支 + `Classical.epsilon_spec`（HL SELECT_UNIQUE 臂）。
本件经此 axiom 三零；SLTSTLO1 案例树（PA13）随之脱离 sorryAx。 -/
theorem MXI_EXPLICIT (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) (h2 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    ∃ s : V3, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧
      dist (hdV ul) s = Real.sqrt 2 ∧ s = mxi V ul := by
  subst hul
  -- 端点 1：ω₂ = 三角外心，dist u0 ω₂ = hl (trunc 2) < √2
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
    rw [hTR2] at h
    exact h
  have hl2' : hl [u0, u1, u2] < Real.sqrt 2 := by rw [← hTR2]; exact h2
  have hcc2 : omegaListN V [u0, u1, u2, u3] 2 = circumcenter (setOfList [u0, u1, u2]) := by
    rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3,
      XNHPWAB1 V [u0, u1, u2] 2 hp hbar2 hl2']
  have hd0 : dist u0 (omegaListN V [u0, u1, u2, u3] 2)
      = hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [hTR2, hcc2, HL_EQ_DIST0 V 2 [u0, u1, u2] hp hbar2]
    have hhd : hdV [u0, u1, u2] = u0 := rfl
    rw [hhd, dist_comm]
  have hlt2 : dist u0 (omegaListN V [u0, u1, u2, u3] 2) < Real.sqrt 2 := by
    rw [hd0]; exact h2
  -- 端点 2：ω₃ = 全表 voronoi 单点胞最近点 = 外心，dist u0 ω₃ = hl ≥ √2
  obtain ⟨a, ha1, ha2, ha3⟩ :=
    VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
  have hw3e : omegaListN V [u0, u1, u2, u3] 3 = a := by
    show closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
        (closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]))
          (hdV [u0, u1, u2, u3]))) = a
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3),
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, ha1]
    exact CLOSEST_POINT_SING a _
  have hge3 : Real.sqrt 2 ≤ dist u0 (omegaListN V [u0, u1, u2, u3] 3) := by
    rw [hw3e]
    have ha3' : hl [u0, u1, u2, u3] = dist u0 a := by
      have hhd : hdV [u0, u1, u2, u3] = u0 := rfl
      rw [ha3, hhd]
    rw [← ha3']
    exact h3
  -- 跨球存在性 + mxi 认同（定义负支 + ε-spec）
  obtain ⟨c, hcseg, hcdist⟩ := SEGMENT_INTER_CBALL_LEMMA u0 (Real.sqrt 2)
    (omegaListN V [u0, u1, u2, u3] 2) (omegaListN V [u0, u1, u2, u3] 3)
    (le_of_lt hlt2) hge3
  have hnotle : ¬(Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])) :=
    not_le.mpr h2
  have hmxiP : (mxi V [u0, u1, u2, u3] ∈ convexHull ℝ
        {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
      dist (mxi V [u0, u1, u2, u3]) (hdV [u0, u1, u2, u3]) = Real.sqrt 2) := by
    unfold mxi
    rw [if_neg hnotle]
    exact Classical.epsilon_spec
      (show ∃ y : V3, y ∈ convexHull ℝ
          {omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} ∧
        dist y (hdV [u0, u1, u2, u3]) = Real.sqrt 2 from
        ⟨c, by rw [p12_hull_pair]; exact hcseg, by rw [dist_comm]; exact hcdist⟩)
  refine ⟨mxi V [u0, u1, u2, u3], ?_, ?_, rfl⟩
  · rw [← p12_hull_pair]
    exact hmxiP.1
  · exact (dist_comm _ _).trans hmxiP.2

/-! ## marchal2.hl:2864 CONVEX_HULL_4_IMP_2_2 -/

/-- HOL `CONVEX_HULL_4_IMP_2_2` (marchal2.hl:2864): a point of the
tetrahedron hull lies between a point of edge `ab` and a point of edge `cd`. -/
theorem CONVEX_HULL_4_IMP_2_2 (a b c d p : V3) (hp : p ∈ convexHull ℝ {a, b, c, d}) :
    ∃ m n : V3, p ∈ segment ℝ m n ∧ m ∈ segment ℝ a b ∧ n ∈ segment ℝ c d := by
  rw [CONVEX_HULL_4 a b c d] at hp
  simp only [Set.mem_setOf_eq] at hp
  obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hp
  have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b, c, d} : Set V3))
  have ham : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hbm : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hcm : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hdm : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  rcases eq_or_ne (t3 + t4) 0 with h0 | h0
  · -- p on edge ab: m := p, n := d
    have h3 : t3 = 0 := by linarith [h0, ht4]
    have h4 : t4 = 0 := by linarith [h0, ht3]
    have htsum' : t1 + t2 = 1 := by rw [h3, h4, add_zero, add_zero] at htsum; exact htsum
    rw [h3, h4, zero_smul, zero_smul, add_zero, add_zero]
    refine ⟨t1 • a + t2 • b, d, ⟨1, 0, by norm_num, by simp, by simp⟩, ?_,
      right_mem_segment ℝ c d⟩
    exact ⟨t1, t2, ht1, ht2, htsum', rfl⟩
  · rcases eq_or_ne (t1 + t2) 0 with h0' | h0'
    · -- p on edge cd: m := a, n := p
        have h1 : t1 = 0 := by linarith [h0', ht2]
        have h2 : t2 = 0 := by linarith [h0', ht1]
        have htsum' : t3 + t4 = 1 := by
          rw [h1, h2, zero_add, zero_add] at htsum
          exact htsum
        rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add]
        refine ⟨a, t3 • c + t4 • d, ⟨0, 1, by norm_num, by simp, by simp⟩,
          left_mem_segment ℝ a b, ?_⟩
        exact ⟨t3, t4, ht3, ht4, htsum', rfl⟩
    · -- general
      have hM : 0 < t1 + t2 := lt_of_le_of_ne (by linarith) (Ne.symm h0')
      have hN : 0 < t3 + t4 := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      refine ⟨(t1 / (t1 + t2)) • a + (t2 / (t1 + t2)) • b,
        (t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d, ?_, ?_, ?_⟩
      · refine ⟨t1 + t2, t3 + t4, by linarith, by linarith, by linarith, ?_⟩
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        field_simp [hM.ne', hN.ne']
        abel
      · exact ⟨t1 / (t1 + t2), t2 / (t1 + t2), div_nonneg ht1 hM.le,
          div_nonneg ht2 hM.le, by field_simp [hM.ne'], rfl⟩
      · exact ⟨t3 / (t3 + t4), t4 / (t3 + t4), div_nonneg ht3 hN.le,
          div_nonneg ht4 hN.le, by field_simp [hN.ne'], rfl⟩

/-! ## marchal2.hl:2932 MXI_EXPLICIT_OLD -/

/-- HOL `MXI_EXPLICIT_OLD` (marchal2.hl:2932): the same statement with the
four vertices named (HOL's free variables are implicitly quantified). -/
theorem MXI_EXPLICIT_OLD (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) (h2 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    ∃ s : V3, s ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) ∧
      dist u0 s = Real.sqrt 2 ∧ s = mxi V ul := by
  obtain ⟨s, hseg, hdist, hs⟩ := MXI_EXPLICIT V ul u0 u1 u2 u3 hs hp hb hul h2 h3
  have hh : hdV ul = u0 := by rw [hul]; rfl
  rw [hh] at hdist
  exact ⟨s, hseg, hdist, hs⟩

private theorem p12_mcell2_affGe_disjoint (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h3 : Real.sqrt 2 ≤ hl ul) :
    Disjoint ({hdV ul, hdV ul.tail} : Set V3) ({mxi V ul, omegaListN V ul 3} : Set V3) := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  subst hul
  have hu0V : u0 ∈ V := BARV_IMP_u0_IN_V V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl
  have hu1V : u1 ∈ V := by
    have hv := hb.2 [u0, u1] ⟨by refine ⟨[u2, u3], rfl⟩, by norm_num⟩
    exact hv.2.1 (by simp [setOfList])
  have hu01 : u0 ≠ u1 := p12_barV_head_tail_ne hp hb
  have hin : ∀ {i : ℕ} {v : V3} {wl : List V3},
      omegaListN V [u0, u1, u2, u3] i ∈ voronoiList V wl →
      v ∈ setOfList wl → omegaListN V [u0, u1, u2, u3] i ∈ voronoiClosed V v := by
    intro i v wl hmem hv
    rw [voronoiList, voronoiSet, Set.mem_sInter] at hmem
    exact hmem _ ⟨v, hv, rfl⟩
  have hω2' := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by norm_num)
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at hω2'
  have hω2u0 : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiClosed V u0 :=
    hin hω2' (by simp [setOfList])
  have hω2u1 : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiClosed V u1 :=
    hin hω2' (by simp [setOfList])
  have hω3' := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb (by norm_num)
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3)] at hω3'
  have hω3u0 : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiClosed V u0 :=
    hin hω3' (by simp [setOfList])
  have hω3u1 : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiClosed V u1 :=
    hin hω3' (by simp [setOfList])
  rw [Set.disjoint_left]
  intro a ha ha'
  simp only [hdV, Set.mem_insert_iff, Set.mem_singleton_iff, List.headD_cons] at ha ha'
  rcases ha with h0 | h1
  · subst a
    rcases ha' with hm | hw3
    · by_cases hc : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
      · have hm2 : mxi V [u0, u1, u2, u3] = omegaListN V [u0, u1, u2, u3] 2 := by
          simp only [mxi, if_pos hc]
        rw [hm2] at hm
        have h := hω2u1
        rw [← hm] at h
        have h0 := h u0 hu0V
        rw [dist_self] at h0
        exact hu01 (dist_eq_zero.1 (le_antisymm h0 dist_nonneg))
      · have hlt : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 := lt_of_not_ge hc
        obtain ⟨s, _hs1, hs2, hs3⟩ :=
          MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hlt h3
        rw [hs3, ← hm] at hs2
        simp only [hdV, List.headD_cons] at hs2
        rw [dist_self] at hs2
        have hpos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        linarith
    · have h := hω3u1
      rw [← hw3] at h
      have h0 := h u0 hu0V
      rw [dist_self] at h0
      exact hu01 (dist_eq_zero.1 (le_antisymm h0 dist_nonneg))
  · subst a
    rcases ha' with hm | hw3
    · by_cases hc : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
      · have hm2 : mxi V [u0, u1, u2, u3] = omegaListN V [u0, u1, u2, u3] 2 := by
          simp only [mxi, if_pos hc]
        rw [hm2] at hm
        have hm' : u1 = omegaListN V [u0, u1, u2, u3] 2 := hm
        have h := hω2u0
        rw [← hm'] at h
        have h0 := h u1 hu1V
        rw [dist_self] at h0
        exact hu01 (dist_eq_zero.1 (le_antisymm h0 dist_nonneg)).symm
      · have hlt : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 := lt_of_not_ge hc
        obtain ⟨s, _hs1, hs2, hs3⟩ :=
          MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hlt h3
        have hm' : u1 = mxi V [u0, u1, u2, u3] := hm
        rw [hs3, ← hm'] at hs2
        simp only [hdV, List.headD_cons] at hs2
        have hp2 := hp.dist_ge_two hu0V hu1V hu01
        linarith [p12_sqrt2_lt_two]
    · have hw3' : u1 = omegaListN V [u0, u1, u2, u3] 3 := hw3
      have h := hω3u0
      rw [← hw3'] at h
      have h0 := h u1 hu1V
      rw [dist_self] at h0
      exact hu01 (dist_eq_zero.1 (le_antisymm h0 dist_nonneg)).symm

/-! ## marchal2.hl:541 CLOSED_MCELL -/

/-- HOL `CLOSED_MCELL` (marchal2.hl:541): every Marchal cell is closed.
Cases `k = 0,1,3,4` are proved from CLOSED_ROGERS / cone-openness /
finite-hull closedness; the `k = 2` case closes the wedge `affGe` with the
in-file finite-dimension helper `p12_isClosed_affGe_pair_pair` (the HOL
original used Geomdetail's `CLOSED_AFF_GE`). RELOCATED below `MXI_EXPLICIT`
(both the `p12_mcell2_affGe_disjoint` side condition and the `u0 ∈ V`
lemma are defined later in this file; the statement is unchanged). -/
theorem CLOSED_MCELL (V : Set V3) (ul : List V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul) :
    ∀ k : ℕ, IsClosed (mcell k V ul) := by
  intro k
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · -- k = 0: rogers \ open ball
      show IsClosed (mcell0 V ul)
      rw [mcell0]
      exact (CLOSED_ROGERS V ul hs hp hb).inter Metric.isOpen_ball.isClosed_compl
    · -- k = 1: (rogers ∩ closedBall) \ open cone
      show IsClosed (mcell1 V ul)
      rw [mcell1]
      split_ifs with hle
      · have hc2 : Continuous fun x : V3 =>
            (x - hdV ul) ⬝ᵥ (hdV ul.tail - hdV ul) := by fun_prop
        have hc1 : Continuous fun x : V3 => dist x (hdV ul)
            * dist (hdV ul.tail) (hdV ul)
            * (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by fun_prop
        have hopen : IsOpen (rconeGt (hdV ul) (hdV ul.tail)
            (hl (truncateSimplex 1 ul) / Real.sqrt 2)) := by
          have hF : Continuous fun x : V3 =>
              (x - hdV ul) ⬝ᵥ (hdV ul.tail - hdV ul)
              - dist x (hdV ul) * dist (hdV ul.tail) (hdV ul)
                * (hl (truncateSimplex 1 ul) / Real.sqrt 2) := hc2.sub hc1
          have hset : rconeGt (hdV ul) (hdV ul.tail)
                (hl (truncateSimplex 1 ul) / Real.sqrt 2)
              = (fun x : V3 => (x - hdV ul) ⬝ᵥ (hdV ul.tail - hdV ul)
                  - dist x (hdV ul) * dist (hdV ul.tail) (hdV ul)
                    * (hl (truncateSimplex 1 ul) / Real.sqrt 2)) ⁻¹'
                Set.Ioi 0 := by
            ext x
            simp [rconeGt, Set.mem_preimage, sub_pos]
          rw [hset]
          exact hF.isOpen_preimage _ isOpen_Ioi
        exact ((CLOSED_ROGERS V ul hs hp hb).inter Metric.isClosed_closedBall).inter
          hopen.isClosed_compl
      · exact isClosed_empty
    · -- k = 2: both cones are closed (CLOSED_RCONE_GE with `0 < a` from
      -- BARV_IMP_HL_1_POS_LT) and the wedge `affGe {HD, HD TL} {mxi, ω3}` is
      -- closed by `p12_isClosed_affGe_pair_pair`, whose disjointness side
      -- condition `p12_mcell2_affGe_disjoint` comes from the packing /
      -- voronoi_closed distance arguments
      show IsClosed (mcell2 V ul)
      rw [mcell2]
      split_ifs with hcond
      · have ha : 0 < hl (truncateSimplex 1 ul) / Real.sqrt 2 := by
          exact div_pos (BARV_IMP_HL_1_POS_LT V ul hs hp hb)
            (Real.sqrt_pos.2 (by norm_num))
        exact ((CLOSED_RCONE_GE (hdV ul) (hdV ul.tail) _ ha).inter
          (CLOSED_RCONE_GE (hdV ul.tail) (hdV ul) _ ha)).inter
          (p12_isClosed_affGe_pair_pair
            (p12_mcell2_affGe_disjoint V ul hs hp hb hcond.2))
      · exact isClosed_empty
    · -- k = 3: finite hull
      show IsClosed (mcell3 V ul)
      rw [mcell3]
      split_ifs with hcond
      · exact (Set.Finite.isCompact_convexHull ℝ
          (Set.Finite.union (p12_setOfList_finite (truncateSimplex 2 ul))
            (Set.finite_singleton (mxi V ul)))).isClosed
      · exact isClosed_empty
  · -- k ≥ 4: dispatch resolves to mcell4
    rw [mcell, if_neg (by omega : ¬(k = 0)), if_neg (by omega : ¬(k = 1)),
      if_neg (by omega : ¬(k = 2)), if_neg (by omega : ¬(k = 3))]
    rw [mcell4]
    split_ifs with hlt
    · exact (Set.Finite.isCompact_convexHull ℝ (p12_setOfList_finite ul)).isClosed
    · exact isClosed_empty


/-! ## marchal2.hl:2942 proj_point (the file's one new_definition) -/

/-- HOL `proj_point` (marchal2.hl:2942, the file's only `new_definition`):
the component of `x` along `e` (HOL `projection e x` reconstructed as
`projHL`, see file header). -/
def proj_point (e x : V3) : V3 := x - projHL e x

/-- HOL `PRO_EXP` (marchal2.hl:2949): the explicit form of `proj_point`. -/
theorem PRO_EXP (e x : V3) : proj_point e x = ((x ⬝ᵥ e) / (e ⬝ᵥ e)) • e := by
  rw [proj_point, projHL, projection, sub_sub_cancel]

/-- HOL `projection_proj_point` (marchal2.hl:2945). -/
theorem projection_proj_point (e x : V3) : projHL e x = x - proj_point e x := by
  rw [proj_point, sub_sub_cancel]

/-- Linearity of `proj_point e ·` in the additive argument. -/
private theorem p12_proj_point_add (e u v : V3) :
    proj_point e (u + v) = proj_point e u + proj_point e v := by
  have hd : ((u + v) ⬝ᵥ e) = (u ⬝ᵥ e) + (v ⬝ᵥ e) :=
    add_dotProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) (e : Fin 3 → ℝ)
  rw [PRO_EXP, PRO_EXP, PRO_EXP, hd, add_div, add_smul]

/-- Linearity of `proj_point e ·` in the scalar argument. -/
private theorem p12_proj_point_smul (e : V3) (c : ℝ) (v : V3) :
    proj_point e (c • v) = c • proj_point e v := by
  have hd : ((c • v) ⬝ᵥ e) = c * (v ⬝ᵥ e) :=
    smul_dotProduct c (v : Fin 3 → ℝ) (e : Fin 3 → ℝ)
  rw [PRO_EXP, PRO_EXP, hd, smul_smul, mul_div_assoc']

/-- Linearity of `projHL e ·` in the scalar argument. -/
private theorem p12_projHL_smul (e : V3) (c : ℝ) (v : V3) :
    projHL e (c • v) = c • projHL e v := by
  rw [projection_proj_point, projection_proj_point, p12_proj_point_smul e,
    smul_sub]

/-- HOL `BETWEEN_PROJ_POINT` (marchal2.hl:2955): `proj_point e ·` is linear,
hence maps segments to segments. -/
theorem BETWEEN_PROJ_POINT (a b x e : V3) (hx : x ∈ segment ℝ a b) :
    proj_point e x ∈ segment ℝ (proj_point e a) (proj_point e b) := by
  rw [← p12_hull_pair] at hx
  have h2 : proj_point e x ∈ convexHull ℝ
      ((fun w : V3 => proj_point e w) '' ({a, b} : Set V3)) := by
    rw [← IsLinearMap.image_convexHull ⟨p12_proj_point_add e, p12_proj_point_smul e⟩]
    exact Set.mem_image_of_mem _ hx
  have himg : ((fun w : V3 => proj_point e w) '' ({a, b} : Set V3))
      = {proj_point e a, proj_point e b} := by
    ext y
    constructor
    · rintro ⟨w, hwmem, hwe⟩
      rw [← hwe]
      rcases hwmem with rfl | rfl
      · simp
      · simp
    · rintro (rfl | rfl)
      · exact ⟨a, by simp⟩
      · exact ⟨b, by simp⟩
  rw [himg, p12_hull_pair] at h2
  exact h2
theorem PARALLEL_PROJECTION (x y a b : V3) (hx : x ∈ segment ℝ a y) (hab : a ≠ b) :
    ∃ k : ℝ, k ≤ 1 ∧ 0 ≤ k ∧
      projHL (b - a) (x - a) = k • projHL (b - a) (y - a) := by
  rw [mem_segment_iff_div] at hx
  obtain ⟨α, β, hα, hβ, hsum, hxe⟩ := hx
  refine ⟨β / (α + β), (div_le_one hsum).2 (by linarith),
    div_nonneg hβ (le_of_lt hsum), ?_⟩
  have h1 : α / (α + β) + β / (α + β) = 1 := by
    rw [← add_div, div_self hsum.ne']
  have h1' : α / (α + β) = 1 - β / (α + β) := by linarith
  have hsub : x - a = (β / (α + β)) • (y - a) := by
    rw [← hxe, h1', sub_smul, one_smul, smul_sub]
    abel
  rw [hsub, p12_projHL_smul]
theorem OMEGA_LIST_TRUNCATE_1_NEW1 (V : Set V3) (u0 u1 u2 : V3) :
    omegaListN V [u0, u1, u2] 1 = omegaList V [u0, u1] := by
  have htr : truncateSimplex 1 [u0, u1, u2] = [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1
  show closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2]))
      (omegaListN V [u0, u1, u2] 0)
    = closestPoint (voronoiList V (truncateSimplex 1 [u0, u1])) (omegaListN V [u0, u1] 0)
  rw [htr, (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).1]
  rfl
theorem TRANSLATE_AFFINE_KY_LEMMA1 (a b c x y z : V3) (k : ℝ)
    (ha : a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hb : b ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hc : c ∈ affineSpan ℝ ({x, y, z} : Set V3)) :
    a + k • (b - c) ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hdir : (k : ℝ) • ((b : V3) - c) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    refine Submodule.smul_mem _ k ?_
    have hv : (b : V3) -ᵥ c ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
      AffineSubspace.vsub_mem_direction hb hc
    rwa [vsub_eq_sub] at hv
  have h := AffineSubspace.vadd_mem_of_mem_direction hdir ha
  rwa [vadd_eq_add, add_comm] at h
theorem IN_AFFINE_HULL_KY_LEMMA3 (x y z p a : V3) (r : ℝ)
    (h1 : p + a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (h2 : p + r • a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hr : r ≠ 1) : p ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hv : (p : V3) + r • a -ᵥ (p + a) ∈
      (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction h2 h1
  have hv' : (r - 1) • a ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    rw [sub_smul, one_smul]
    rwa [vsub_eq_sub, add_sub_add_left_eq_sub] at hv
  have hneg : (-a : V3) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    have h := Submodule.smul_mem (affineSpan ℝ ({x, y, z} : Set V3)).direction
      (r - 1)⁻¹ hv'
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero_of_ne hr), one_smul] at h
    exact Submodule.neg_mem _ h
  have hmem := (AffineSubspace.vadd_mem_iff_mem_direction (-a) h1).2 hneg
  have hp : (-a : V3) +ᵥ (p + a) = p := by rw [vadd_eq_add]; abel
  rwa [hp] at hmem
theorem IN_AFFINE_HULL_KY_LEMMA3_alt (x y z p a : V3) (r : ℝ)
    (h1 : p - a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (h2 : p - r • a ∈ affineSpan ℝ ({x, y, z} : Set V3))
    (hr : r ≠ 1) : p ∈ affineSpan ℝ ({x, y, z} : Set V3) := by
  have hv : (p : V3) - r • a -ᵥ (p - a) ∈
      (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction h2 h1
  have hv' : (1 - r) • a ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    rw [sub_smul, one_smul]
    rwa [vsub_eq_sub, sub_sub_sub_cancel_left] at hv
  have hmem : (a : V3) ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction := by
    have h := Submodule.smul_mem (affineSpan ℝ ({x, y, z} : Set V3)).direction
      (1 - r)⁻¹ hv'
    rw [smul_smul,
      inv_mul_cancel₀ (fun e => hr (sub_eq_zero.mp e).symm), one_smul] at h
    exact h
  have hfin := (AffineSubspace.vadd_mem_iff_mem_direction a h1).2 hmem
  have hp : (a : V3) +ᵥ (p - a) = p := by rw [vadd_eq_add]; abel
  rwa [hp] at hfin
theorem IN_AFFINE_HULL_3_KY_LEMMA2 (X Y Z a b c : V3)
    (hX : X ∈ affineSpan ℝ ({a, b, c} : Set V3))
    (hY : Y ∈ affineSpan ℝ ({a, b, c} : Set V3))
    (hZ : Z ∈ segment ℝ X Y) : Z ∈ affineSpan ℝ ({a, b, c} : Set V3) := by
  have hsub : ({X, Y} : Set V3) ⊆ (affineSpan ℝ ({a, b, c} : Set V3)) := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hX
    · exact hY
  have h1 : Z ∈ affineSpan ℝ ({X, Y} : Set V3) := by
    rw [← p12_hull_pair] at hZ
    exact convexHull_subset_affineSpan ({X, Y} : Set V3) hZ
  have hle : affineSpan ℝ ({X, Y} : Set V3) ≤ affineSpan ℝ ({a, b, c} : Set V3) :=
    affineSpan_le.2 hsub
  exact hle h1

private theorem p12_symm_lt3 (p : Equiv.Perm ℕ) (_hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) {j : ℕ} (hj : j < 3) : p.symm j < 3 := by
  by_contra h
  have h3 : 3 ≤ p.symm j := Nat.le_of_not_lt h
  have h4 := hfix (p.symm j) h3
  rw [Equiv.apply_symm_apply] at h4
  omega

private theorem p12_permutes_four (p : Equiv.Perm ℕ) (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) : permutes p {i : ℕ | i < 4} := by
  intro x
  constructor
  · intro hx
    by_cases hx3 : x < 3
    · have hp := (hperm x).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp hx3⟩)
      exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp hp).2 (by norm_num)
    · have hx3' : 3 ≤ x := Nat.le_of_not_lt hx3
      have hx3'' : x = 3 := le_antisymm (Nat.lt_succ_iff.mp hx) hx3'
      rw [hx3'', hfix 3 (by norm_num)]
      norm_num
  · intro hpx
    by_contra hx
    have hx4 : 4 ≤ x := Nat.le_of_not_lt hx
    rw [hfix x (le_trans (by norm_num) hx4)] at hpx
    exact absurd hpx (Nat.not_lt.mpr hx4)

private theorem p12_leftActionList_four_explicit (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3]
      = [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
         [u0, u1, u2, u3].getD (p.symm 2) default,
         [u0, u1, u2, u3].getD (p.symm 3) default] := by
  simp only [leftActionList]
  norm_num [List.range_succ, List.range_zero]

private theorem p12_getD_symm_mem (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    {j : ℕ} (hj : j < 3) :
    [u0, u1, u2, u3].getD (p.symm j) default ∈ ({u0, u1, u2} : Set V3) := by
  have hs := p12_symm_lt3 p hperm hfix hj
  interval_cases h : p.symm j <;> simp


private theorem p12_setOfList_trunc2_leftAction (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    setOfList (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) = {u0, u1, u2} := by
  rw [p12_leftActionList_four_explicit]
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2
    ([u0, u1, u2, u3].getD (p.symm 0) default) ([u0, u1, u2, u3].getD (p.symm 1) default)
    ([u0, u1, u2, u3].getD (p.symm 2) default)
    ([u0, u1, u2, u3].getD (p.symm 3) default)).2]
  ext x
  simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (by norm_num)
    · exact p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (by norm_num)
    · exact p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (by norm_num)
  · rintro (hx | hx | hx)
    · rw [hx]
      have hp0 : p 0 < 3 := by
        have h := (hperm 0).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩)
        exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp h).2 (by norm_num)
      have e : [u0, u1, u2, u3].getD (p.symm (p 0)) default = u0 := by
        rw [Equiv.symm_apply_apply]; rfl
      interval_cases h : p 0
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)
    · rw [hx]
      have hp1 : p 1 < 3 := by
        have h := (hperm 1).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩)
        exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp h).2 (by norm_num)
      have e : [u0, u1, u2, u3].getD (p.symm (p 1)) default = u1 := by
        rw [Equiv.symm_apply_apply]; rfl
      interval_cases h : p 1
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)
    · rw [hx]
      have hp2 : p 2 < 3 := by
        have h := (hperm 2).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩)
        exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp h).2 (by norm_num)
      have e : [u0, u1, u2, u3].getD (p.symm (p 2)) default = u2 := by
        rw [Equiv.symm_apply_apply]; rfl
      interval_cases h : p 2
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)

private theorem p12_affDim_affineSpan (s : Set V3) :
    affDim ((affineSpan ℝ s : Set V3)) = affDim s := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, affDim_empty, AffineSubspace.span_empty, AffineSubspace.bot_coe, affDim_empty]
  · have hne : s ≠ ∅ := Set.nonempty_iff_ne_empty.mp hs
    have hne2 : (affineSpan ℝ s : Set V3) ≠ ∅ := by
      intro h0
      exact hne (Set.subset_empty_iff.1 (h0 ▸ subset_affineSpan ℝ s))
    simp only [affDim, if_neg hne, if_neg hne2]
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

/-- `affDim` of a nondegenerate bisector is `2` (the `p15_affDim_bis_pair`
pattern: `BIS_EQ_HYPERPLANE` + `affDim_hyperplane`). -/
private theorem p12_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  have hsub : u1 - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [BIS_EQ_HYPERPLANE]
  have heq : {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
      {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact affDim_hyperplane hsub _

private theorem p12_affines_inter_ball_eq (s t : Set V3) (x : V3) (r : ℝ)
    (hs : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball x r = t ∩ Metric.ball x r)
    (hx : x ∈ s) : s = t := by
  have hxt : x ∈ t := by
    have h1 : x ∈ s ∩ Metric.ball x r := ⟨hx, Metric.mem_ball.mpr (by simpa using hr)⟩
    rw [heq] at h1
    exact h1.1
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  -- the shift `p ↦ p - x` carries a carrier through `x` onto its direction
  have shift : ∀ K : AffineSubspace ℝ V3, x ∈ K →
      ∃ L : Submodule ℝ V3, (L : Set V3) = (fun p : V3 => p - x) '' (K : Set V3) := by
    intro K hxK
    refine ⟨K.direction, ?_⟩
    ext q
    constructor
    · intro hq
      exact ⟨q + x, AffineSubspace.vadd_mem_of_mem_direction hq hxK, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      exact AffineSubspace.vsub_mem_direction hp hxK
  obtain ⟨Ls, hLs⟩ := shift Ks hx
  obtain ⟨Lt, hLt⟩ := shift Kt hxt
  -- the ball intersection transfers through the shift
  have key : ∀ K₁ K₂ : AffineSubspace ℝ V3,
      (K₁ : Set V3) ∩ Metric.ball x r = (K₂ : Set V3) ∩ Metric.ball x r →
      ((fun p : V3 => p - x) '' (K₁ : Set V3)) ∩ Metric.ball 0 r =
        ((fun p : V3 => p - x) '' (K₂ : Set V3)) ∩ Metric.ball 0 r := by
    intro K₁ K₂ h'
    ext q
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_image, Set.mem_image]
    constructor
    · rintro ⟨⟨p, hpK, rfl⟩, hqb⟩
      have hpx : dist p x < r := by
        rw [dist_eq_norm]
        simpa using hqb
      have hp2 : p ∈ (K₂ : Set V3) ∩ Metric.ball x r := by
        rw [← h']
        exact ⟨hpK, hpx⟩
      exact ⟨⟨p, hp2.1, rfl⟩, hqb⟩
    · rintro ⟨⟨p, hpK, rfl⟩, hqb⟩
      have hpx : dist p x < r := by
        rw [dist_eq_norm]
        simpa using hqb
      have hp2 : p ∈ (K₁ : Set V3) ∩ Metric.ball x r := by
        rw [h']
        exact ⟨hpK, hpx⟩
      exact ⟨⟨p, hp2.1, rfl⟩, hqb⟩
  have hshift := key Ks Kt heq
  have hsubspace := SUBSPACES_INTER_BALL_EQ_IMP_EQ
    ((fun p : V3 => p - x) '' (Ks : Set V3)) ((fun p : V3 => p - x) '' (Kt : Set V3)) r
    ⟨Ls, hLs⟩ ⟨Lt, hLt⟩ hr hshift
  -- translate back
  ext p
  constructor
  · intro hp
    have h1 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Ks : Set V3) := ⟨p, hp, rfl⟩
    have h2 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Kt : Set V3) := by
      rw [← hsubspace]
      exact h1
    obtain ⟨p', hp'Kt, hp'q⟩ := h2
    have hp'p : p' = p := by simpa using hp'q
    rw [hp'p] at hp'Kt
    exact hp'Kt
  · intro hp
    have h1 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Kt : Set V3) := ⟨p, hp, rfl⟩
    have h2 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Ks : Set V3) := by
      rw [hsubspace]
      exact h1
    obtain ⟨p', hp'Ks, hp'q⟩ := h2
    have hp'p : p' = p := by simpa using hp'q
    rw [hp'p] at hp'Ks
    exact hp'Ks

/-- The bisector family over a set is itself an affine set (the carrier of
its affine hull, by `AFFINE_HULL_INTERS_BIS`). -/
private theorem p12_inters_bis_affine (p : V3) (s : Set V3) :
    ∃ K : AffineSubspace ℝ V3, (K : Set V3) = ⋂₀ {bis p v | v ∈ s} :=
  ⟨affineSpan ℝ (⋂₀ {bis p v | v ∈ s}), AFFINE_HULL_INTERS_BIS p s⟩

/-- The pa18 copy of HOL `YIFVQDV_lemma_aff_dim` (Rogers.hl:8656): inside
the `hl < √2` margin the Voronoi list and the bisector intersection share
their affine hull, hence their affine dimension (`NEIGHBORHOOD_lemma` +
`XYOFCGX` + `p12_affines_inter_ball_eq`). -/

private theorem p12_YIFVQDV_lemma (V : Set V3) (vl : List V3) (hV : Packing V)
    (hsub : setOfList vl ⊆ V) (hind : ¬ affineDependent (setOfList vl))
    (hhl : hl vl < Real.sqrt 2) :
    affDim (voronoiList V vl) =
      affDim (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) := by
  classical
  rcases eq_or_ne (setOfList vl) (∅ : Set V3) with hE | hne
  · -- the empty list: both families are empty, both sides are `univ`
    cases vl with
    | nil =>
      have h1 : voronoiList V ([] : List V3) = (univ : Set V3) := by
        rw [voronoiList]
        ext q
        simp [voronoiSet, setOfList]
      have h2 : (⋂₀ {bis (hdV ([] : List V3)) v | v ∈ setOfList ([] : List V3)}) =
          (univ : Set V3) := by
        ext q
        simp [setOfList]
      rw [h1, h2]
    | cons a t =>
      have hmem : (a : V3) ∈ setOfList (a :: t) := by simp [setOfList]
      rw [hE] at hmem
      simp at hmem
  · -- the gap ball around the circumcenter
    have hgap : ∀ u ∈ setOfList vl, ∀ v ∈ V \ setOfList vl,
        dist v (circumcenter (setOfList vl)) > dist u (circumcenter (setOfList vl)) := by
      intro u hu v hv
      exact XYOFCGX V (setOfList vl) (circumcenter (setOfList vl)) hV hsub hind rfl hhl u v
        hu hv
    obtain ⟨r, hrpos, hrgap⟩ := NEIGHBORHOOD_lemma V (setOfList vl)
      (circumcenter (setOfList vl)) hV hsub hgap
    have hdm : hdV vl ∈ setOfList vl := by
      cases vl with
      | nil =>
        have hE0 : setOfList ([] : List V3) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro q hq
          exact absurd (Set.mem_setOf.mp hq) List.not_mem_nil
        exact absurd hE0 hne
      | cons a t => simp [setOfList, hdV]
    have hlen1 : 1 ≤ vl.length := by
      cases vl with
      | nil =>
        exact absurd (Set.eq_empty_of_forall_notMem fun q hq => by
          simp [setOfList] at hq) hne
      | cons a t => simp
    have hpH : circumcenter (setOfList vl) ∈
        (affineSpan ℝ (voronoiList V vl) : Set V3) :=
      subset_affineSpan ℝ _ (CIRCUMCENTER_IN_VORONOI_SET V (setOfList vl) hV hsub hind hhl)
    have heq : (affineSpan ℝ (voronoiList V vl) : Set V3) ∩ Metric.ball
        (circumcenter (setOfList vl)) r =
        (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) ∩ Metric.ball
        (circumcenter (setOfList vl)) r := by
      ext q
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hqa, hqb⟩
        exact ⟨AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V vl hsub hqa, hqb⟩
      · rintro ⟨hqt, hqb⟩
        have hqvc : q ∈ voronoiClosed V (hdV vl) := by
          intro w hw
          by_cases hwS : w ∈ setOfList vl
          · have h2 : dist q (hdV vl) = dist q w :=
              Set.mem_sInter.mp hqt _ (by simpa using ⟨w, hwS, rfl⟩)
            show dist q (hdV vl) ≤ dist q w
            linarith
          · have hg := hrgap q hqb (hdV vl) hdm w ⟨hw, hwS⟩
            rw [dist_comm w q, dist_comm (hdV vl) q] at hg
            exact le_of_lt hg
        have hqvl : q ∈ voronoiList V vl := by
          rw [VORONOI_LIST_EQ_INTERS_BIS V vl hsub hlen1]
          exact ⟨hqvc, hqt⟩
        exact ⟨subset_affineSpan ℝ _ hqvl, hqb⟩
    have hspaneq := p12_affines_inter_ball_eq
      (affineSpan ℝ (voronoiList V vl) : Set V3)
      (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl})
      (circumcenter (setOfList vl)) r
      ⟨affineSpan ℝ (voronoiList V vl), rfl⟩
      (p12_inters_bis_affine (hdV vl) (setOfList vl)) hrpos heq hpH
    calc affDim (voronoiList V vl)
        = affDim ((affineSpan ℝ (voronoiList V vl) : Set V3)) :=
          (p12_affDim_affineSpan (voronoiList V vl)).symm
      _ = affDim (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) := by rw [hspaneq]

/-- The bisector family over a pair collapses to the one nontrivial
bisector (`bis u u = univ`). -/
private theorem p12_inters_bis_pair (u v : V3) :
    ⋂₀ {bis u w | w ∈ ({u, v} : Set V3)} = bis u v := by
  ext q
  rw [Set.mem_sInter]
  constructor
  · intro h
    exact h (bis u v) ⟨v, by simp, rfl⟩
  · intro h T hT
    rw [Set.mem_setOf_eq] at hT
    obtain ⟨w, hw, rfl⟩ := hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwu | hwv
    · rw [hwu]
      show dist q u = dist q u
      rfl
    · rw [hwv]
      exact h

/-- The coe family on a set has the set as its range. -/
private theorem p12_range_coe {S : Set V3} :
    Set.range (fun x : ↥S => (x : V3)) = S := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩

private theorem p12_affDim_voronoiList_pair (V : Set V3) (a b : V3)
    (hp : Packing V) (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hhl : hl [a, b] < Real.sqrt 2) :
    affDim (voronoiList V [a, b]) = 2 := by
  have hsub : setOfList [a, b] ⊆ V := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    exact absurd hx (by simp)
  have hpair : setOfList [a, b] = ({a, b} : Set V3) := by
    ext x; simp [setOfList]
  have hind : ¬ affineDependent (setOfList [a, b]) := by
    rw [affineDependent, not_not, hpair]
    have hfin : ({a, b} : Set V3).Finite := Set.Finite.insert _ (Set.finite_singleton b)
    haveI : Fintype ↥({a, b} : Set V3) := hfin.fintype
    have hcard : Fintype.card ↥({a, b} : Set V3) = 0 + 2 := by
      have hn : Nat.card ({a, b} : Set V3) = 2 := by
        have e1 : ({a, b} : Set V3).ncard = ({b} : Set V3).ncard + 1 :=
          Set.ncard_insert_of_notMem (by simp [hne])
        have e2 : ({b} : Set V3).ncard = 1 := Set.ncard_singleton b
        have he : Nat.card ({a, b} : Set V3) = ({a, b} : Set V3).ncard := rfl
        rw [he, e1, e2]
      rw [Nat.card_eq_fintype_card] at hn
      omega
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({a, b} : Set V3) => (x : V3)) hcard, p12_range_coe,
      vectorSpan_pair, finrank_span_singleton
        (show (a -ᵥ b : V3) ≠ 0 from sub_ne_zero.mpr hne)]
    norm_num
  have hdim := p12_YIFVQDV_lemma V [a, b] hp hsub hind hhl
  rw [hdim]
  have hhd : hdV [a, b] = a := rfl
  have hinter : (⋂₀ {bis (hdV [a, b]) v | v ∈ setOfList [a, b]}) = bis a b := by
    rw [hhd]
    rw [hpair]
    exact p12_inters_bis_pair a b
  rw [hinter]
  exact p12_affDim_bis_pair hne

private theorem p12_norm_sq_dot (v : V3) :
    ‖v‖ ^ 2 = (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  have h := real_inner_self_eq_norm_sq v
  rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Membership in two Voronoi cells forces equidistance. -/
private theorem p12_dist_eq_of_mem {V : Set V3} {a b x : V3} (ha : a ∈ V) (hb : b ∈ V)
    (h0 : x ∈ voronoiClosed V a) (h1 : x ∈ voronoiClosed V b) : dist x a = dist x b :=
  le_antisymm (h0 b hb) (h1 a ha)

/-- equidistant endpoints propagate along the segment. -/
private theorem p12_seg_dist_eq {a b x y : V3} (h1 : dist a x = dist a y)
    (h2 : dist b x = dist b y) {p : V3} (hp : p ∈ segment ℝ a b) : dist p x = dist p y := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hp
  have hbrin : ∀ u v w : Fin 3 → ℝ, u ⬝ᵥ (v - w) = u ⬝ᵥ v - u ⬝ᵥ w := dotProduct_sub
  have hcomm : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm
  have haddl : ∀ u v w : Fin 3 → ℝ, (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := add_dotProduct
  have hsmull : ∀ (r : ℝ) (u w : Fin 3 → ℝ), (r • u) ⬝ᵥ w = r * (u ⬝ᵥ w) := smul_dotProduct
  have hsqrw : ∀ u v : Fin 3 → ℝ, (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (v ⬝ᵥ u) + v ⬝ᵥ v := by
    intro u v
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm v u]
    ring
  have key : ∀ z : V3, dist z x ^ 2 - dist z y ^ 2
      = 2 * ((z : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + (((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) - ((y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ))) := by
    intro z
    rw [dist_eq_norm, dist_eq_norm, p12_norm_sq_dot (z - x), p12_norm_sq_dot (z - y),
      WithLp.ofLp_sub, WithLp.ofLp_sub,
      hsqrw (z : Fin 3 → ℝ) (x : Fin 3 → ℝ), hsqrw (z : Fin 3 → ℝ) (y : Fin 3 → ℝ),
      hbrin (z : Fin 3 → ℝ) (y : Fin 3 → ℝ) (x : Fin 3 → ℝ),
      hcomm (x : Fin 3 → ℝ) (z : Fin 3 → ℝ), hcomm (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)]
    ring
  have hlin : (α • a + β • b : V3) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ))
      = α * ((a : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + β * ((b : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ))) := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, haddl, hsmull, hsmull]
  have haff : dist (α • a + β • b) x ^ 2 - dist (α • a + β • b) y ^ 2 = 0 := by
    have hsum : (α + β) * ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)
              - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ))
        = ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) := by
      rw [hαβ, one_mul]
    have φa : dist a x ^ 2 - dist a y ^ 2 = 0 := by rw [h1]; ring
    have φb : dist b x ^ 2 - dist b y ^ 2 = 0 := by rw [h2]; ring
    have e4t : 2 * ((a : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) = 0 := by
      rw [← key a]
      exact φa
    have e5t : 2 * ((b : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) = 0 := by
      rw [← key b]
      exact φb
    rw [key (α • a + β • b), hlin]
    linear_combination α * e4t + β * e5t - hsum
  have hsq : dist (α • a + β • b) x ^ 2 = dist (α • a + β • b) y ^ 2 :=
    sub_eq_zero.1 haff
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hsq
  exact hsq

/-- The left action of a permutation of `{0,1,2}` fixing the tail preserves
`barV V 3` (the `barV` half of HOL `LEFT_ACTION_LIST_PROPERTIES`).  Prefixes of
length `1,2,3,4` are dispatched by `AFF_DIM_VORONOI_CLOSED`, the pair-cell
dimension lemma, `TRUNCATE_SIMPLEX_BARV` on the first triple (the set is
unchanged by the permutation), and `barV`'s full-list clause. -/
private theorem p12_barV_three_leftAction {V : Set V3} {ul : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    barV V 3 (leftActionList p ul) := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
  subst hul
  set yl := leftActionList p [u0, u1, u2, u3] with hyl
  have hyllen : yl.length = 4 := by rw [hyl, LENGTH_LEFT_ACTION_LIST]; rfl
  set g : ℕ → V3 := fun j => [u0, u1, u2, u3].getD (p.symm j) default with hg
  have hyl_exp : yl = [g 0, g 1, g 2, g 3] := by
    rw [hyl]; exact p12_leftActionList_four_explicit p u0 u1 u2 u3
  have hcard : Nat.card (setOfList [u0, u1, u2, u3]) = 4 :=
    (BARV_IMP_LENGTH_EQ_CARD V [u0, u1, u2, u3] 3 hpack hbar).2
  have hVsub : setOfList [u0, u1, u2, u3] ⊆ V :=
    BARV_SUBSET V 3 [u0, u1, u2, u3] hbar
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := by
    intro x hx
    apply hVsub
    simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto
  have hg0V : g 0 ∈ V :=
    htriV (p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 0) (by norm_num))
  have hg1V : g 1 ∈ V :=
    htriV (p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 1) (by norm_num))
  have hg01 : g 0 ≠ g 1 := by
    intro he
    have h0 : p.symm 0 < 4 := by
      have := p12_symm_lt3 p hperm hfix (j := 0) (by norm_num); omega
    have h1 : p.symm 1 < 4 := by
      have := p12_symm_lt3 p hperm hfix (j := 1) (by norm_num); omega
    have hne : p.symm 0 ≠ p.symm 1 := fun h =>
      absurd (p.symm.injective h) (by decide : (0:ℕ) ≠ 1)
    exact (CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [u0, u1, u2, u3] hcard
      (p.symm 0) (p.symm 1) h0 h1 hne) he
  have hhl2 : hl [g 0, g 1] < Real.sqrt 2 := by
    have htri : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList]
    have hsub_t : setOfList [g 0, g 1] ⊆ ({u0, u1, u2} : Set V3) := by
      intro x hx
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 0) (by norm_num)
      · exact p12_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 1) (by norm_num)
    have hbar2 : barV V 2 [u0, u1, u2] := by
      have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hbar (by norm_num)
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
    have hhind3 : ¬ affineDependent ({u0, u1, u2} : Set V3) := by
      have h := BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hpack hbar2
      rwa [htri]
    have hne_t : setOfList [g 0, g 1] ≠ ∅ := by
      intro h
      have hmem : g 0 ∈ setOfList [g 0, g 1] := by simp [setOfList]
      rw [h] at hmem
      exact hmem
    have hradv := RADV_MONO ({u0, u1, u2} : Set V3) (setOfList [g 0, g 1])
      hhind3 hsub_t hne_t
    have hh1 : hl [u0, u1, u2] < Real.sqrt 2 := by
      have := h1
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at this
    have heq : radV ({u0, u1, u2} : Set V3) = hl [u0, u1, u2] := by
      rw [hl]; exact congrArg radV htri
    rw [hl]
    exact lt_of_le_of_lt hradv (by rw [heq]; exact hh1)
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hbar (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have hsetf : setOfList yl = setOfList [u0, u1, u2, u3] := by
    rw [hyl]
    exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
      (by simpa using p12_permutes_four p hperm hfix)
  have hdim_full : affDim (voronoiList V [u0, u1, u2, u3]) + ((4 : ℕ) : ℤ) = 4 :=
    (hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
  have hdim_tri : affDim (voronoiList V [u0, u1, u2]) + ((3 : ℕ) : ℤ) = 4 :=
    (hbar2.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
  have hdim_pair : affDim (voronoiList V [g 0, g 1]) = 2 :=
    p12_affDim_voronoiList_pair V (g 0) (g 1) hpack hg0V hg1V hg01 hhl2
  refine ⟨hyllen, ?_⟩
  rintro vl ⟨hinit, hpos⟩
  have hle : vl.length ≤ 4 := by
    have := INITIAL_SUBLIST_LENGTH_LE hinit
    omega
  have hvltrunc := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit (by omega : 1 ≤ vl.length)
  refine ⟨by omega, ?_, ?_⟩
  · intro x hx
    have h1 : x ∈ setOfList yl := SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx
    rw [hsetf] at h1
    exact hVsub h1
  · interval_cases hlen : vl.length
    · -- length 1
      have hvl1 : vl = [g 0] := by
        rw [hvltrunc.1]
        show truncateSimplex 0 yl = [g 0]
        rw [hyl_exp]
        rw [TRUNCATE_0_EQ_HEAD _ (by simp)]
        rfl
      rw [hvl1, VORONOI_LIST_SING (V := V) (u := g 0),
        AFF_DIM_VORONOI_CLOSED V (g 0) hpack]
      norm_num
    · -- length 2
      have hvl2 : vl = [g 0, g 1] := by
        rw [hvltrunc.1]
        show truncateSimplex 1 yl = [g 0, g 1]
        rw [hyl_exp]
        exact (TRUNCATE_SIMPLEX_EXPLICIT_1 (g 0) (g 1) (g 2) (g 3)).2.2
      rw [hvl2, hdim_pair]
      norm_num
    · -- length 3
      have hvl3 : vl = truncateSimplex 2 (leftActionList p [u0, u1, u2, u3]) := by
        rw [hvltrunc.1, hyl]
      have hset3 : setOfList vl = setOfList [u0, u1, u2] := by
        rw [hvl3, p12_setOfList_trunc2_leftAction p u0 u1 u2 u3 hperm hfix]
        ext x; simp [setOfList]
      have hcongr : voronoiList V vl = voronoiList V [u0, u1, u2] := by
        rw [voronoiList, voronoiList, hset3]
      rw [hcongr]; exact hdim_tri
    · -- length 4
      have hvl4 : vl = yl := by
        rw [hvltrunc.1]
        show truncateSimplex 3 yl = yl
        exact TRUNCATE_SIMPLEX_REFL 3 yl (by rw [hyllen])
      have hset4 : setOfList vl = setOfList [u0, u1, u2, u3] := by
        rw [hvl4]; exact hsetf
      have hcongr : voronoiList V vl = voronoiList V [u0, u1, u2, u3] := by
        rw [voronoiList, voronoiList, hset4]
      rw [hcongr]; exact hdim_full

/-- Membership of the omega points in a truncation's Voronoi cell makes them
equidistant from all points of that truncation (both in `V`). -/
private theorem p12_omega_dist_eq {V : Set V3} {wl : List V3} {j : ℕ} {a b : V3}
    (hmem : omegaListN V wl j ∈ voronoiList V (truncateSimplex j wl))
    (ha : a ∈ setOfList (truncateSimplex j wl)) (hb : b ∈ setOfList (truncateSimplex j wl))
    (haV : a ∈ V) (hbV : b ∈ V) :
    dist (omegaListN V wl j) a = dist (omegaListN V wl j) b := by
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hmem
  have h0 : omegaListN V wl j ∈ voronoiClosed V a :=
    hmem _ (Set.mem_setOf.2 ⟨a, ha, rfl⟩)
  have h1 : omegaListN V wl j ∈ voronoiClosed V b :=
    hmem _ (Set.mem_setOf.2 ⟨b, hb, rfl⟩)
  exact p12_dist_eq_of_mem haV hbV h0 h1

/-- `omegaListN` at level `2` is the circumcenter of the first triple below
the `sqrt 2` margin (HOL `OMEGA_LIST_2_EXPLICIT_NEW`). -/
private theorem p12_omega2_eq_circumcenter (V : Set V3) (ul : List V3)
    (u0 u1 u2 u3 : V3) (hpack : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3])
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2) :
    omegaListN V ul 2 = circumcenter (setOfList (truncateSimplex 2 ul)) := by
  subst hul
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have hlt : hl [u0, u1, u2] < Real.sqrt 2 := by
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h1
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3,
    XNHPWAB1 V [u0, u1, u2] 2 hpack hbar2 hlt]

/-- The last omega point of a `barV V 3` list is the singleton Voronoi point. -/
private theorem p12_omega3_eq (V : Set V3) (ul : List V3) (_hpack : Packing V)
    (_hsat : saturated V) (hb : barV V 3 ul) (a : V3)
    (ha : voronoiList V ul = {a}) :
    omegaListN V ul 3 = a := by
  show closestPoint (voronoiList V (truncateSimplex 3 ul)) (omegaListN V ul 2) = a
  rw [TRUNCATE_SIMPLEX_REFL 3 ul (by rw [hb.1])]
  rw [ha]
  exact CLOSEST_POINT_SING a _

/-- `mxi` is invariant when the two lists have the same `omega` points at
levels 2 and 3, the same truncated `hl`, and their heads are equidistant on
the `omega2--omega3` segment (the `p14_mxi_swap` pointwise-epsilon argument,
generalized to an arbitrary permutation of the first three indices). -/
private theorem p12_mxi_leftAction {V : Set V3} {ul xl : List V3}
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hhl2 : hl (truncateSimplex 2 xl) = hl (truncateSimplex 2 ul))
    (hω2 : omegaListN V xl 2 = omegaListN V ul 2)
    (hω3 : omegaListN V xl 3 = omegaListN V ul 3)
    (hseg : ∀ q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3),
      dist q (hdV xl) = dist q (hdV ul)) :
    mxi V xl = mxi V ul := by
  have h1x : hl (truncateSimplex 2 xl) < Real.sqrt 2 := by rw [hhl2]; exact h1
  have hpointwise : ∀ q : V3,
      (q ∈ convexHull ℝ {omegaListN V xl 2, omegaListN V xl 3} ∧
        dist q (hdV xl) = Real.sqrt 2) ↔
      (q ∈ convexHull ℝ {omegaListN V ul 2, omegaListN V ul 3} ∧
        dist q (hdV ul) = Real.sqrt 2) := by
    intro q
    rw [hω2, hω3]
    constructor
    · rintro ⟨hm, hd⟩
      have hq : q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) := by
        rwa [p12_hull_pair] at hm
      exact ⟨hm, by rw [← hseg q hq]; exact hd⟩
    · rintro ⟨hm, hd⟩
      have hq : q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) := by
        rwa [p12_hull_pair] at hm
      exact ⟨hm, by rw [hseg q hq]; exact hd⟩
  unfold mxi
  rw [if_neg (not_le.mpr h1x), if_neg (not_le.mpr h1)]
  exact congrArg Classical.epsilon (funext fun q => propext (hpointwise q))

/-- HOL `LEFT_ACTION_LIST_PROPERTIES` (marchal2.hl:4460-4474): the S₃ action on
`left_action_list p ul` preserves `barV V 3`, the omega points 2 and 3, and
`mxi`. The HOL `permutes` is complement-fixing; the Lean encoding takes the
tail-fixedness as the explicit hypothesis `hfix` (SF-48, approved 2026-10-22). -/
-- Orchestrator merge-conflict hotfix (2026-10-25): PackingAuto10 (imported here) now
-- declares a byte-identical public `LEFT_ACTION_LIST_PROPERTIES` (06f1cee5, Lane BA),
-- so this earlier copy (ae475e70) is renamed `_p12` to avoid the duplicate-declaration
-- error. Proof kept verbatim; all bare-name consumers (PackingAuto14 ×4) resolve to the
-- upstream PackingAuto10 statement, which is identical.
theorem LEFT_ACTION_LIST_PROPERTIES_p12 {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul := by
  have _h2 := h2
  subst hxl
  have hbxl := p12_barV_three_leftAction hpack hbar h1 hperm hfix
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
  subst hul
  obtain ⟨w0, w1, w2, w3, hwl⟩ :=
    BARV_3_EXPLICIT V (leftActionList p [u0, u1, u2, u3]) hbxl
  rw [hwl] at hbxl ⊢
  have hset_pref3 : setOfList [w0, w1, w2] = ({u0, u1, u2} : Set V3) := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2, ← hwl]
    exact p12_setOfList_trunc2_leftAction p u0 u1 u2 u3 hperm hfix
  have hset_pref3u : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by
    ext x; simp [setOfList]
  have hset_tr2 : setOfList (truncateSimplex 2 [w0, w1, w2, w3])
      = setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3, hset_pref3u]
  have hset_full : setOfList [w0, w1, w2, w3] = setOfList [u0, u1, u2, u3] := by
    rw [← hwl]
    exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
      (by simpa using p12_permutes_four p hperm hfix)
  have hhl2 : hl (truncateSimplex 2 [w0, w1, w2, w3])
      = hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [hl, hl, hset_tr2]
  have h1x : hl (truncateSimplex 2 [w0, w1, w2, w3]) < Real.sqrt 2 := by
    rw [hhl2]; exact h1
  have hω2 : omegaListN V [w0, w1, w2, w3] 2
      = omegaListN V [u0, u1, u2, u3] 2 := by
    rw [p12_omega2_eq_circumcenter V [w0, w1, w2, w3] w0 w1 w2 w3 hpack hbxl rfl h1x,
      p12_omega2_eq_circumcenter V [u0, u1, u2, u3] u0 u1 u2 u3 hpack hbar rfl h1,
      hset_tr2]
  obtain ⟨a, ha1, -, -⟩ :=
    VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hpack hsat hbar
  have hvleq : voronoiList V [w0, w1, w2, w3] = voronoiList V [u0, u1, u2, u3] := by
    rw [voronoiList, voronoiList, hset_full]
  have hω3 : omegaListN V [w0, w1, w2, w3] 3
      = omegaListN V [u0, u1, u2, u3] 3 := by
    rw [p12_omega3_eq V [w0, w1, w2, w3] hpack hsat hbxl a (by rw [hvleq, ha1]),
      p12_omega3_eq V [u0, u1, u2, u3] hpack hsat hbar a ha1]
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := by
    intro x hx
    have := BARV_SUBSET V 3 [u0, u1, u2, u3] hbar
    apply this
    simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto
  have hw0V : w0 ∈ V := by
    apply htriV
    have hw : w0 ∈ setOfList [w0, w1, w2] := by simp [setOfList]
    rw [hset_pref3] at hw
    exact hw
  have hu0V : u0 ∈ V := by
    apply htriV
    simp
  have hw0_pref : w0 ∈ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3u, ← hset_pref3]
    simp [setOfList]
  have hu0_pref : u0 ∈ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    simp [setOfList]
  have hw0_full : w0 ∈ setOfList [u0, u1, u2, u3] := by
    rw [← hset_full]
    simp [setOfList]
  have hu0_full : u0 ∈ setOfList [u0, u1, u2, u3] := by simp [setOfList]
  have hseg : ∀ q ∈ segment ℝ (omegaListN V [u0, u1, u2, u3] 2)
      (omegaListN V [u0, u1, u2, u3] 3),
      dist q (hdV [w0, w1, w2, w3]) = dist q (hdV [u0, u1, u2, u3]) := by
    intro q hq
    apply p12_seg_dist_eq
    · exact p12_omega_dist_eq
        (hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hbar (by norm_num))
        hw0_pref hu0_pref hw0V hu0V
    · exact p12_omega_dist_eq
        (hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hbar le_rfl)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; exact hw0_full)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; exact hu0_full) hw0V hu0V
    · exact hq
  have hmxi : mxi V [w0, w1, w2, w3] = mxi V [u0, u1, u2, u3] :=
    p12_mxi_leftAction h1 hhl2 hω2 hω3 hseg
  exact ⟨hbxl, hω2, hω3, hmxi⟩
