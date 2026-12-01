/-
Packing chapter, part 3: the `omega_list` / truncation calculus over Marchal
cells and the Voronoi-cell polytopality toolkit.

HOL source: Flyspeck `scripts/packing/pack3.hl` (module `Packing3`,
2529 lines; 1 `new_definition` (`discrete`) + 144 `prove` items, of which the
two leading ones (`packing_lt`, `BIS_SYM`) are the pack1/sphere bridges).
Ported as `Kepler/Text/PackingAuto5.lean`, skeleton batch: statements are
verbatim-faithful; short/mechanical proofs are discharged, the remaining
geometric arguments carry `sorry`.

Encoding notes.
- HOL `real^3` / `real^N` ↔ `V3 = EuclideanSpace ℝ (Fin 3)` (Kepler.Geom);
  generic (`A`-polymorphic) list/set lemmas are kept polymorphic where the
  dependencies allow, otherwise instantiated at `V3` (the only instance used
  downstream), matching the `V3`-specialized defs of PackingAuto2.
- HOL `packing` ↔ `Packing` (Kepler.Statement); `dist(x,y)` ↔ `dist x y`;
  `ball(x,r)` ↔ `Metric.ball x r`; `dot` ↔ `⬝ᵥ` (`Matrix.dotProduct`,
  bridged to the inner product by `Kepler.Geom.inner_eq_dot`).
- HOL `INTERS f` ↔ `⋂₀ f`; `UNIONS f` ↔ `⋃₀ f`; `IMAGE f s` ↔ `f '' s`;
  `PSUBSET` ↔ `⊂`; `HAS_SIZE n` ↔ `Set.Finite ∧ Nat.card = n`.
- HOL `bounded` ↔ `Bornology.IsBounded`; `closed`/`open` ↔ `IsClosed`/
  `IsOpen`; `compact` ↔ `IsCompact`; `measurable` ↔ `MeasurableSet`.
- HOL `BUTLAST`/`LAST` ↔ `List.dropLast`/`List.getLast` (junk-value cases
  are never used: all occurrences are guarded by length hypotheses).
- HOL `p permutes s` (pointwise biconditional `!x. x IN s <=> p x IN s`)
  ↔ `PackingAuto2.permutes`. NOTE: HOL Light's `permutes` additionally
  fixes the complement pointwise; `PERMUTES_TRIVIAL` is only true for the
  HOL-strong relation, hence `sorry`ed here (kept for statement fidelity).
- `bis`, `voronoi_open` are public re-copies of the private
  `PackingAuto2.bis` / `PackingAuto2.voronoiOpen` (sphere.hl:360/304);
  delete the private copies in a later merge lane.
- Imports: `Kepler.Text.PackingAuto2` only (it transitively supplies
  Polytope/Fan/Statement/Mathlib and all needed pack_defs encodings;
  `PackingAuto1` is a parallel lane whose `saturated`/`KIUMVTC`/`DRUQUFE`
  clash, so it is deliberately not imported here).
-/

import Kepler.Text.PackingAuto2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.SetNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Definitions -/

/-- HOL `discrete` (pack3.hl:49):
```
discrete S <=> ?e. &0 < e /\ (!x y. x IN S /\ y IN S /\ dist(x, y) < e ==> x = y)
```
-/
def discrete (S : Set V3) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ x y : V3, x ∈ S → y ∈ S → dist x y < e → x = y

/-- HOL `voronoi_open` (sphere.hl:304; also pack1.hl:153). Public copy of the
private `PackingAuto2.voronoiOpen` — delete that copy on merge. -/
def voronoiOpen (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

/-- HOL `bis` (sphere.hl:360). Public copy of the private `PackingAuto2.bis`
— delete that copy on merge. -/
def bis (u v : V3) : Set V3 := {x | dist x u = dist x v}

/-! ## Bridges (pack3.hl:23-35) -/

/-- pack3.hl:27 `PACKING_LT`. -/
theorem packing_lt (V : Set V3) :
    Packing V ↔ ∀ u v : V3, u ∈ V → v ∈ V → dist u v < 2 → u = v :=
  ⟨fun h u v hu hv hd => h u hu v hv hd, fun h u hu v hv hd => h u v hu hv hd⟩

/-- pack3.hl:34 `BIS_SYM`. -/
theorem BIS_SYM (p q : V3) : bis p q = bis q p :=
  Set.ext fun _ => eq_comm

/-! ## Auxiliary general lemmas (pack3.hl:45-381) -/

/-- pack3.hl:56 `IMAGE_LEMMA`. -/
theorem IMAGE_LEMMA {α β : Type*} (f : α → β) (s : Set α) : f '' s = {f x | x ∈ s} :=
  rfl

/-- pack3.hl:62 `SING_GSPEC_APP` (`{f x | x = a} = {f a}`). -/
theorem SING_GSPEC_APP {α β : Type*} (f : α → β) (a : α) : f '' {a} = {f a} :=
  Set.image_singleton

/-- pack3.hl:69 `SING_UNION_EQ_INSERT`. -/
theorem SING_UNION_EQ_INSERT {α : Type*} (s : Set α) (x : α) : {x} ∪ s = insert x s :=
  Set.singleton_union.symm

/-- pack3.hl:72 `IN_TRANS`. -/
theorem IN_TRANS {α : Type*} {x : α} {s t : Set α} (h : x ∈ t ∧ t ⊆ s) : x ∈ s :=
  h.2 h.1

/-- HOL `projection` (vectors.ml): `v - ((v dot d) / (d dot d)) % d`. -/
noncomputable def projection (v d : V3) : V3 := v - ((v ⬝ᵥ d) / (d ⬝ᵥ d)) • d

/-- pack3.hl:80 `LENGTH_IMP_CONS`. -/
theorem LENGTH_IMP_CONS (l : List V3) (h : 1 ≤ l.length) :
    ∃ (hd : V3) (tl : List V3), l = hd :: tl := by
  cases l with
  | nil => simp at h
  | cons a t => exact ⟨a, t, rfl⟩

/-- pack3.hl:90 `LENGTH_1_LEMMA`. -/
theorem LENGTH_1_LEMMA (ul : List V3) (h : ul.length = 1) : ul = [hdV ul] := by
  cases ul with
  | nil => simp at h
  | cons a t =>
    have ht : t = [] := by
      cases t with
      | nil => rfl
      | cons b s => simp at h
    subst ht
    simp [hdV]

/-- pack3.hl:103 `PERMUTES_TRIVIAL`. Unprovable as encoded: `PackingAuto2.permutes`
is the weak membership biconditional (see header), under which e.g. the
transposition `1 ↔ 2` permutes `{0}` without being the identity. The HOL
statement needs HOL Light's complement-fixing `permutes`.
STATEMENT-FIX 项 26 处置（2026-09-30 用户批准）：**冻结黑名单**——弱编码下
不可证（`swap 1↔2` 反例，扫雷探针 P4），待语义 `permutesHL` 重述波；零真实
消费者（仅 PA14:882 docstring 提及）。此 sorry 为永久记账，不入任何修复波。 -/
theorem PERMUTES_TRIVIAL (p : Equiv.Perm ℕ) : permutes p {0} ↔ p = Equiv.refl ℕ := sorry

/-- pack3.hl:131 `CONTAINS_BALL_AFFINE_HULL`. A set containing an open ball
has full affine span (the ball is open inside the convex hull). -/
theorem CONTAINS_BALL_AFFINE_HULL (s : Set V3) (x : V3) (r : ℝ) (hr : 0 < r)
    (h : Metric.ball x r ⊆ s) : affineSpan ℝ s = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior
    ⟨x, (interior_maximal
      ((subset_convexHull ℝ (Metric.ball x r)).trans (convexHull_mono h))
      Metric.isOpen_ball) (Metric.mem_ball_self hr)⟩

/-- pack3.hl:144 `CONV_UNION_lemma`. -/
theorem CONV_UNION_lemma (A B : Set V3) :
    convexHull ℝ (A ∪ B) = convexHull ℝ (A ∪ convexHull ℝ B) :=
  (convexHull_convexHull_union_right A B).symm

/-! ### pack3.hl:177 `CONVEX_HULL_EQ_EQ_SET_EQ` support kit

HOL's proof (`EXTREME_POINT_OF_CONVEX_HULL_AFFINE_INDEPENDENT`) shows that an
affinely independent set is exactly the set of extreme points of its convex
hull. Mathlib's `AffineIndependent.convexIndependent` bridge is still a TODO
(Analysis/Convex/Independent.lean:36), so we rebuild the needed ingredient
directly: for an affinely independent `s`, `convexHull s \ {x}` is convex for
`x ∈ s`. The proof uses uniqueness of convex coordinates, which is Mathlib's
`AffineIndependent.affineCombination_eq_iff_eq` after reindexing the
`V3`-indexed weights of `convexHull_range_eq_exists_affineCombination` to the
subtype `↥s`. -/

/-- Convex combinations of a finite set, indexed by the subtype `↥s`. -/
private lemma p5_mem_convexHull_set_iff (s : Set V3) [Fintype ↥s] (y : V3) :
    y ∈ convexHull ℝ s ↔ ∃ w : ↥s → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∑ i, w i • (i : V3)) = y := by
  constructor
  · intro hy
    have h : y ∈ convexHull ℝ (Set.range (fun x : ↥s => (x : V3))) := by simpa using hy
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨F, w, hw0, hw1, hwF⟩ := h
    refine ⟨fun i => if i ∈ F then w i else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ F
      · simpa [hi] using hw0 i hi
      · simp [hi]
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hw1
    · have hlin : (F.affineCombination ℝ (fun i : ↥s => (i : V3))) w
          = ∑ i ∈ F, w i • (i : V3) :=
        Finset.affineCombination_eq_linear_combination F _ w hw1
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← hlin, hwF]
  · rintro ⟨w, hw0, hw1, hw⟩
    exact mem_convexHull_of_exists_fintype w (fun i : ↥s => (i : V3)) hw0 hw1 (fun i => i.2) hw

/-- Uniqueness of convex coordinates of an affinely independent finite set. -/
private theorem p5_convex_coeff_unique {s : Set V3} [Fintype ↥s] (hs : ¬ affineDependent s)
    {w w' : ↥s → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hw0' : ∀ i, 0 ≤ w' i) (hw1' : ∑ i, w' i = 1)
    (heq : ∑ i, w i • (i : V3) = ∑ i, w' i • (i : V3)) : w = w' := by
  have haff : AffineIndependent ℝ (fun i : ↥s => (i : V3)) := not_not.mp hs
  have e1 : (Finset.univ.affineCombination ℝ (fun i : ↥s => (i : V3))) w
      = ∑ i, w i • (i : V3) :=
    Finset.affineCombination_eq_linear_combination _ _ _ hw1
  have e2 : (Finset.univ.affineCombination ℝ (fun i : ↥s => (i : V3))) w'
      = ∑ i, w' i • (i : V3) :=
    Finset.affineCombination_eq_linear_combination _ _ _ hw1'
  have hcomb : (Finset.univ.affineCombination ℝ (fun i : ↥s => (i : V3))) w
      = (Finset.univ.affineCombination ℝ (fun i : ↥s => (i : V3))) w' := by
    rw [e1, e2]; exact heq
  funext i
  exact (haff.affineCombination_eq_iff_eq (s := Finset.univ) hw1 hw1').1 hcomb i
    (Finset.mem_univ i)

/-- `convexHull ℝ s \ {x}` is convex for `x ∈ s` when `s` is affinely
independent: a segment between two points of the hull hits the vertex `x`
only at an endpoint (uniqueness of the `x`-coefficient). -/
private theorem p5_convex_convexHull_sdiff_singleton {s : Set V3} [Fintype ↥s]
    (hs : ¬ affineDependent s) {x : V3} (hx : x ∈ s) :
    Convex ℝ (convexHull ℝ s \ {x}) := by
  intro a ha b hb t u ht hu htu
  have haS : a ∈ convexHull ℝ s := ha.1
  have hbS : b ∈ convexHull ℝ s := hb.1
  have hax : a ≠ x := fun h => ha.2 (by rw [h]; exact rfl)
  have hbx : b ≠ x := fun h => hb.2 (by rw [h]; exact rfl)
  refine ⟨(convex_convexHull ℝ s) haS hbS ht hu htu, ?_⟩
  intro hmem
  have hcomb : t • a + u • b = x := by simpa using hmem
  obtain ⟨wa, hwa0, hwa1, hwaeq⟩ := (p5_mem_convexHull_set_iff (s := s) a).1 haS
  obtain ⟨wb, hwb0, hwb1, hwbeq⟩ := (p5_mem_convexHull_set_iff (s := s) b).1 hbS
  set ix : ↥s := ⟨x, hx⟩ with hixdef
  set W : ↥s → ℝ := fun i => t * wa i + u * wb i with hWdef
  have hW0 : ∀ i, 0 ≤ W i := fun i =>
    add_nonneg (mul_nonneg ht (hwa0 i)) (mul_nonneg hu (hwb0 i))
  have hW1 : ∑ i, W i = 1 := by
    simp only [hWdef]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwa1, hwb1]
    linarith
  have hWeq : ∑ i, W i • (i : V3) = x := by
    have hsplit : ∑ i, W i • (i : V3)
        = t • (∑ i, wa i • (i : V3)) + u • (∑ i, wb i • (i : V3)) := by
      calc ∑ i, W i • (i : V3)
          = ∑ i, (t • (wa i • (i : V3)) + u • (wb i • (i : V3))) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simp only [hWdef, add_smul, mul_smul]
          _ = t • ∑ i, wa i • (i : V3) + u • ∑ i, wb i • (i : V3) := by
              rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
    rw [hsplit, hwaeq, hwbeq, hcomb]
  set W0 : ↥s → ℝ := fun i => if i = ix then 1 else 0 with hW0def
  have hW00 : ∀ i, 0 ≤ W0 i := by
    intro i; simp only [hW0def]; split_ifs <;> norm_num
  have hW01 : ∑ i, W0 i = 1 := by
    simp only [hW0def]
    rw [Finset.sum_eq_single ix (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ ix) h)]
    simp
  have hW0eq : ∑ i, W0 i • (i : V3) = x := by
    simp only [hW0def]
    rw [Finset.sum_eq_single ix (fun j _ hj => by rw [if_neg hj, zero_smul])
      (fun h => absurd (Finset.mem_univ ix) h)]
    simp
    rfl
  have huniq : W = W0 := p5_convex_coeff_unique (s := s) hs hW0 hW1 hW00 hW01 (by rw [hWeq, hW0eq])
  have hWix : W ix = 1 := by
    rw [huniq]; simp [hW0def]
  have hWval : t * wa ix + u * wb ix = 1 := by
    rw [← hWix]
  have hwa_le : wa ix ≤ 1 := by
    have h := Finset.single_le_sum (f := wa) (fun i _ => hwa0 i) (Finset.mem_univ ix)
    linarith
  have hwb_le : wb ix ≤ 1 := by
    have h := Finset.single_le_sum (f := wb) (fun i _ => hwb0 i) (Finset.mem_univ ix)
    linarith
  rcases eq_or_lt_of_le ht with ht_eq | ht_pos
  · have ht_zero : t = 0 := ht_eq.symm
    have hu_eq : u = 1 := by linarith
    have h1 : t • a + u • b = b := by rw [ht_zero, hu_eq]; simp
    have : b = x := by
      rw [← hwbeq, ← hcomb, h1]
      exact hwbeq
    exact hbx this
  rcases eq_or_lt_of_le hu with hu_eq | hu_pos
  · have hu_zero : u = 0 := hu_eq.symm
    have ht_one : t = 1 := by linarith
    have h1 : t • a + u • b = a := by rw [hu_zero, ht_one]; simp
    have : a = x := by
      rw [← hwaeq, ← hcomb, h1]
      exact hwaeq
    exact hax this
  · have h1 : t * wa ix ≤ t * 1 := mul_le_mul_of_nonneg_left hwa_le (le_of_lt ht_pos)
    have h2 : u * wb ix ≤ u * 1 := mul_le_mul_of_nonneg_left hwb_le (le_of_lt hu_pos)
    have hta : t * wa ix = t := by linarith
    have hwa1' : wa ix = 1 :=
      mul_left_cancel₀ (ne_of_gt ht_pos) (by linarith)
    have hzero : ∀ j, j ≠ ix → wa j = 0 := by
      intro j hj
      have hsum_erase : ∑ k ∈ Finset.univ.erase ix, wa k = 0 := by
        have h := Finset.sum_erase_add (Finset.univ : Finset ↥s) wa (Finset.mem_univ ix)
        rw [hwa1'] at h
        linarith
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hwa0 k)).1 hsum_erase
      exact hz j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    have haeqx : a = x := by
      rw [← hwaeq]
      have hsingle : ∑ i, wa i • (i : V3) = wa ix • (ix : V3) :=
        Finset.sum_eq_single ix (fun j _ hj => by rw [hzero j hj, zero_smul])
          (fun h => absurd (Finset.mem_univ ix) h)
      rw [hsingle, hwa1']
      simp
      rfl
    exact hax haeqx

/-- For an affinely independent `s`, every point of `s` is an extreme point
of `convexHull ℝ s` (HOL `EXTREME_POINT_OF_CONVEX_HULL_AFFINE_INDEPENDENT`). -/
private lemma p5_mem_extremePoints_of_affineIndependent {s : Set V3} [Fintype ↥s]
    (hs : ¬ affineDependent s) {x : V3} (hx : x ∈ s) :
    x ∈ (convexHull ℝ s).extremePoints ℝ := by
  rw [Convex.mem_extremePoints_iff_convex_sdiff (convex_convexHull ℝ s)]
  exact ⟨subset_convexHull ℝ s hx, p5_convex_convexHull_sdiff_singleton (s := s) hs hx⟩

/-- pack3.hl:177 `CONVEX_HULL_EQ_EQ_SET_EQ`. FILLED (B6a, 2026-10-22):
affinely independent sets with equal convex hulls coincide. Forward: a point
`x ∈ s` is an extreme point of `convexHull ℝ s = convexHull ℝ t`, and the
extreme points of a convex hull lie in the generating set
(`extremePoints_convexHull_subset`); so `s ⊆ t`, symmetrically. -/
theorem CONVEX_HULL_EQ_EQ_SET_EQ (s t : Set V3) (hs : ¬ affineDependent s)
    (ht : ¬ affineDependent t) : (convexHull ℝ s = convexHull ℝ t ↔ s = t) := by
  have hsf : s.Finite := finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hs)
  have htf : t.Finite := finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp ht)
  haveI := hsf.fintype
  haveI := htf.fintype
  constructor
  · intro hconv
    have hst : s ⊆ t := by
      intro x hx
      have hext : x ∈ (convexHull ℝ t).extremePoints ℝ := by
        rw [← hconv]
        exact p5_mem_extremePoints_of_affineIndependent (s := s) hs hx
      exact extremePoints_convexHull_subset hext
    have hts : t ⊆ s := by
      intro x hx
      have hext : x ∈ (convexHull ℝ s).extremePoints ℝ := by
        rw [hconv]
        exact p5_mem_extremePoints_of_affineIndependent (s := t) ht hx
      exact extremePoints_convexHull_subset hext
    exact Set.Subset.antisymm hst hts
  · rintro rfl; rfl

/-- pack3.hl:208 `HULL_INTER_SUBSET_INTER_HULL` (instantiated at the convex
hull operator; HOL is generic in `P`). -/
theorem HULL_INTER_SUBSET_INTER_HULL (s t : Set V3) :
    convexHull ℝ (s ∩ t) ⊆ convexHull ℝ s ∩ convexHull ℝ t :=
  Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right)

/-- pack3.hl:213 `HULL_INTER_EQ_INTER` (convex-hull instance). -/
theorem HULL_INTER_EQ_INTER (s t : Set V3) (hs : Convex ℝ s) (ht : Convex ℝ t) :
    convexHull ℝ (s ∩ t) = s ∩ t :=
  Set.eq_of_subset_of_subset
    (Set.subset_inter (convexHull_min Set.inter_subset_left hs)
      (convexHull_min Set.inter_subset_right ht))
    (subset_convexHull ℝ _)

/-- pack3.hl:221 `SUBSET_INTERS`. -/
theorem SUBSET_INTERS {α : Type*} (s : Set α) (f : Set (Set α)) :
    s ⊆ ⋂₀ f ↔ ∀ t ∈ f, s ⊆ t :=
  Set.subset_sInter_iff

/-- pack3.hl:224 `HULL_INTERS_SUBSET_INTERS_HULL` (convex-hull instance). -/
theorem HULL_INTERS_SUBSET_INTERS_HULL (s : Set (Set V3)) :
    convexHull ℝ (⋂₀ s) ⊆ ⋂₀ (convexHull ℝ '' s) := by
  refine Set.subset_sInter_iff.2 fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := hu
  exact convexHull_mono (Set.sInter_subset_of_mem ht)

/-- pack3.hl:235 `HULL_INTERS_EQ_INTERS` (convex-hull instance). -/
theorem HULL_INTERS_EQ_INTERS (s : Set (Set V3)) (h : ∀ t ∈ s, Convex ℝ t) :
    convexHull ℝ (⋂₀ s) = ⋂₀ s :=
  Set.eq_of_subset_of_subset (convexHull_min (le_refl _) (convex_sInter h))
    (subset_convexHull ℝ _)

/-- pack3.hl:260 `INTERS_2_LEMMA`. -/
theorem INTERS_2_LEMMA {α β : Type*} (a b : α) (f : α → Set β) :
    ⋂₀ (f '' {a, b}) = f a ∩ f b := by
  simp [Set.sInter_image]

/-- pack3.hl:263 `INTER_INTERS`. -/
theorem INTER_INTERS {α β : Type*} (s : Set α) (f : Set β) (Q : β → Set α)
    (hne : f ≠ ∅) : s ∩ ⋂₀ (Q '' f) = ⋂₀ ((fun t => s ∩ Q t) '' f) := by
  ext x
  constructor
  · rintro ⟨hs, h⟩ t ⟨y, hy, rfl⟩
    exact ⟨hs, h (Q y) ⟨y, hy, rfl⟩⟩
  · rintro h
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.2 hne
    refine ⟨(h _ ⟨y, hy, rfl⟩).1, ?_⟩
    rintro u ⟨z, hz, rfl⟩
    exact (h _ ⟨z, hz, rfl⟩).2

/-- pack3.hl:306 `INTERS_UNIV`. -/
theorem INTERS_UNIV {α : Type*} (f : Set (Set α)) : ⋂₀ f = ⋂₀ (f \ {Set.univ}) := by
  ext x
  constructor
  · exact fun h t ⟨ht, _⟩ => h t ht
  · intro h t ht
    by_cases htU : t = Set.univ
    · simp [htU]
    · exact h t ⟨ht, htU⟩

/-- pack3.hl:312 `INTERS_INTER_INTERS`. -/
theorem INTERS_INTER_INTERS {α : Type*} (f g : Set (Set α)) :
    ⋂₀ f ∩ ⋂₀ g = ⋂₀ (f ∪ g) :=
  Set.sInter_union f g |>.symm

/-- pack3.hl:316 `INTERS_INTER_INTERS_ALT`. -/
theorem INTERS_INTER_INTERS_ALT {α β : Type*} (f g : Set β) (Q : β → Set α) :
    ⋂₀ (Q '' f) ∩ ⋂₀ (Q '' g) = ⋂₀ (Q '' (f ∪ g)) := by
  rw [Set.image_union, Set.sInter_union]

/-- pack3.hl:321 `REAL_DIV_LE_1`. -/
theorem REAL_DIV_LE_1 (a b : ℝ) (hb : 0 < b) : (a / b ≤ 1 ↔ a ≤ b) :=
  div_le_one hb

/-- pack3.hl:327 `UNIONS_FINITE_LEMMA`. -/
theorem UNIONS_FINITE_LEMMA {α β : Type*} (g : Set β) (Q : β → Set α)
    (hg : g.Finite) (hQ : ∀ t ∈ g, (Q t).Finite) : (⋃₀ (Q '' g)).Finite := by
  refine (hg.biUnion fun t ht => hQ t ht).subset ?_
  rintro x ⟨s, hsmem, hx⟩
  obtain ⟨t, ht, rfl⟩ := hsmem
  have : x ∈ Q t := hx
  exact Set.subset_biUnion_of_mem ht this

/-- pack3.hl:344 `REAL_FINITE_MIN_EXISTS`. -/
theorem REAL_FINITE_MIN_EXISTS (S : Set ℝ) (hS : S.Finite) (hne : S ≠ ∅) :
    ∃ m ∈ S, ∀ x ∈ S, m ≤ x := by
  obtain ⟨a, ha, hb⟩ :=
    Set.exists_min_image S id hS (Set.nonempty_iff_ne_empty.2 hne)
  exact ⟨a, ha, fun x hx => hb x hx⟩

/-- pack3.hl:348 `REAL_FINITE_MAX_EXISTS`. -/
theorem REAL_FINITE_MAX_EXISTS (S : Set ℝ) (hS : S.Finite) (hne : S ≠ ∅) :
    ∃ m ∈ S, ∀ x ∈ S, x ≤ m := by
  obtain ⟨a, ha, hb⟩ :=
    Set.exists_max_image S id hS (Set.nonempty_iff_ne_empty.2 hne)
  exact ⟨a, ha, fun x hx => hb x hx⟩

/-- pack3.hl:352 `REAL_FINITE_ARGMIN`. -/
theorem REAL_FINITE_ARGMIN {α : Type*} (f : α → ℝ) (S : Set α) (hS : S.Finite)
    (hne : S ≠ ∅) : ∃ a ∈ S, ∀ x ∈ S, f a ≤ f x :=
  Set.exists_min_image S f hS (Set.nonempty_iff_ne_empty.2 hne)

/-- pack3.hl:366 `REAL_FINITE_ARGMAX`. -/
theorem REAL_FINITE_ARGMAX {α : Type*} (f : α → ℝ) (S : Set α) (hS : S.Finite)
    (hne : S ≠ ∅) : ∃ a ∈ S, ∀ x ∈ S, f x ≤ f a :=
  Set.exists_max_image S f hS (Set.nonempty_iff_ne_empty.2 hne)

/-! ## Bisector halfspaces (pack3.hl:385-431) -/

/-- Bridge helper: dotProduct linearity in the left argument. -/
private theorem dsub_dot (a b z : V3) : (a - b) ⬝ᵥ z = a ⬝ᵥ z - b ⬝ᵥ z := by
  rw [← inner_eq_dot (a - b) z, inner_sub_left, inner_eq_dot a z, inner_eq_dot b z]

/-- Bridge helper: the bisector membership in dot form. -/
private theorem bis_mem_eq (u v x : V3) :
    x ∈ bis u v ↔ 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := by
    intro w
    rw [← inner_eq_dot w w, real_inner_self_eq_norm_sq]
  have key : ∀ w : V3, ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (w ⬝ᵥ x) + w ⬝ᵥ w := by
    intro w
    have h1 := norm_sub_sq_real (x := x) (y := w)
    rw [← real_inner_comm x w, inner_eq_dot w x, hnorm w] at h1
    linarith
  simp only [bis, Set.mem_setOf_eq, dist_eq_norm]
  constructor
  · intro h
    have h2 : ‖x - u‖ ^ 2 = ‖x - v‖ ^ 2 := by rw [h]
    have h3 := key u
    have h4 := key v
    rw [dsub_dot]
    linarith
  · intro h
    rw [dsub_dot] at h
    have h2 : ‖x - u‖ ^ 2 = ‖x - v‖ ^ 2 := by
      have h3 := key u
      have h4 := key v
      linarith
    have e1 : Real.sqrt (‖x - u‖ ^ 2) = ‖x - u‖ := Real.sqrt_sq (norm_nonneg _)
    have e2 : Real.sqrt (‖x - v‖ ^ 2) = ‖x - v‖ := Real.sqrt_sq (norm_nonneg _)
    have h4 : Real.sqrt (‖x - u‖ ^ 2) = Real.sqrt (‖x - v‖ ^ 2) := by rw [h2]
    rw [e1, e2] at h4
    exact h4

/-- Bridge helper: the bisector `bis_le` membership in dot form. -/
private theorem bis_mem_le (u v x : V3) :
    x ∈ bisLe u v ↔ 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := by
    intro w
    rw [← inner_eq_dot w w, real_inner_self_eq_norm_sq]
  have key : ∀ w : V3, ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (w ⬝ᵥ x) + w ⬝ᵥ w := by
    intro w
    have h1 := norm_sub_sq_real (x := x) (y := w)
    rw [← real_inner_comm x w, inner_eq_dot w x, hnorm w] at h1
    linarith
  simp only [bisLe, Set.mem_setOf_eq, dist_eq_norm]
  constructor
  · intro h
    have h2 : ‖x - u‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
      have hnu : 0 ≤ ‖x - u‖ := norm_nonneg _
      have hnv : 0 ≤ ‖x - v‖ := norm_nonneg _
      calc ‖x - u‖ ^ 2 = ‖x - u‖ * ‖x - u‖ := sq _
        _ ≤ ‖x - v‖ * ‖x - u‖ := by nlinarith
        _ ≤ ‖x - v‖ * ‖x - v‖ := by nlinarith
        _ = ‖x - v‖ ^ 2 := (sq _).symm
    have h3 := key u
    have h4 := key v
    rw [dsub_dot]
    linarith
  · intro h
    rw [dsub_dot] at h
    have h2 : ‖x - u‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
      have h3 := key u
      have h4 := key v
      linarith
    calc ‖x - u‖ = Real.sqrt (‖x - u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖x - v‖ ^ 2) := Real.sqrt_le_sqrt h2
      _ = ‖x - v‖ := Real.sqrt_sq (norm_nonneg _)

/-- pack3.hl:385 `BIS_EQ_HYPERPLANE`. -/
theorem BIS_EQ_HYPERPLANE (u v : V3) :
    bis u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (bis_mem_eq u v)

/-- pack3.hl:391 `BIS_LE_EQ_HALFSPACE`. -/
theorem BIS_LE_EQ_HALFSPACE (u v : V3) :
    bisLe u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (bis_mem_le u v)

/-- pack3.hl:397 `CONVEX_BIS_LE`. -/
theorem CONVEX_BIS_LE (u v : V3) : Convex ℝ (bisLe u v) := by
  intro x hx y hy a b ha hb hab
  rw [BIS_LE_EQ_HALFSPACE] at hx hy ⊢
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [← inner_eq_dot (v - u) (a • x + b • y), inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_eq_dot (v - u) x, inner_eq_dot (v - u) y]
  have h1 : 2 * (a * ((v - u) ⬝ᵥ x)) ≤ a * (v ⬝ᵥ v - u ⬝ᵥ u) := by
    rw [show 2 * (a * ((v - u) ⬝ᵥ x)) = a * (2 * ((v - u) ⬝ᵥ x)) from by ring]
    exact mul_le_mul_of_nonneg_left hx ha
  have h2 : 2 * (b * ((v - u) ⬝ᵥ y)) ≤ b * (v ⬝ᵥ v - u ⬝ᵥ u) := by
    rw [show 2 * (b * ((v - u) ⬝ᵥ y)) = b * (2 * ((v - u) ⬝ᵥ y)) from by ring]
    exact mul_le_mul_of_nonneg_left hy hb
  have h5 : a * (v ⬝ᵥ v - u ⬝ᵥ u) + b * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u := by
    rw [← add_mul, hab, one_mul]
  rw [mul_add]
  linarith

/-- pack3.hl:402 `CLOSED_BIS_LE`. -/
theorem CLOSED_BIS_LE (u v : V3) : IsClosed (bisLe u v) := by
  have hc : Continuous fun x : V3 => (v - u) ⬝ᵥ x := by
    have h2 : Continuous fun t : V3 => inner ℝ (v - u) t :=
      continuous_const.inner continuous_id
    simpa [inner_eq_dot] using h2
  rw [BIS_LE_EQ_HALFSPACE]
  exact isClosed_le (continuous_const.mul hc) continuous_const

/-- pack3.hl:406 `CONVEX_BIS`. -/
theorem CONVEX_BIS (u v : V3) : Convex ℝ (bis u v) := by
  have h : bis u v = bisLe u v ∩ bisLe v u := by
    ext x
    simp only [bis, bisLe, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h1
      exact ⟨le_of_eq h1, le_of_eq h1.symm⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 h2
  rw [h]
  exact (CONVEX_BIS_LE u v).inter (CONVEX_BIS_LE v u)

/-- pack3.hl:410 `POLYHEDRON_BIS`. -/
theorem POLYHEDRON_BIS (u v : V3) : polyhedron (bis u v) := by
  by_cases huv : u = v
  · subst huv
    refine ⟨∅, Set.finite_empty, ?_, ?_⟩
    · ext x
      simp only [Set.sInter_empty, Set.mem_univ, bis, Set.mem_setOf_eq]
    · intro h hF
      exact absurd hF (by simp)
  · have hne1 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
    have hne2 : u - v ≠ 0 := sub_ne_zero.2 huv
    set hA : Set V3 := {x : V3 | (v - u) ⬝ᵥ x ≤ (v ⬝ᵥ v - u ⬝ᵥ u) / 2} with hAdef
    set hB : Set V3 := {x : V3 | (u - v) ⬝ᵥ x ≤ (u ⬝ᵥ u - v ⬝ᵥ v) / 2} with hBdef
    refine ⟨{hA, hB}, Set.Finite.insert hA (Set.finite_singleton hB), ?_, ?_⟩
    · rw [Set.sInter_pair, BIS_EQ_HYPERPLANE u v]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      have hduv := dsub_dot v u x
      have hdvu := dsub_dot u v x
      constructor
      · intro h1
        have hA1 : (v - u) ⬝ᵥ x ≤ (v ⬝ᵥ v - u ⬝ᵥ u) / 2 := by linarith
        have hB1 : (u - v) ⬝ᵥ x ≤ (u ⬝ᵥ u - v ⬝ᵥ v) / 2 := by
          rw [hdvu]
          linarith
        rw [hAdef, hBdef]
        simp only [Set.mem_setOf_eq]
        exact ⟨hA1, hB1⟩
      · rintro ⟨h1, h2⟩
        rw [hAdef] at h1
        rw [hBdef] at h2
        simp only [Set.mem_setOf_eq] at h1 h2
        rw [hdvu] at h2
        linarith
    · intro h hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hE | hE
      · rw [hE, hAdef]
        exact ⟨v - u, (v ⬝ᵥ v - u ⬝ᵥ u) / 2, hne1, rfl⟩
      · rw [hE, hBdef]
        exact ⟨u - v, (u ⬝ᵥ u - v ⬝ᵥ v) / 2, hne2, rfl⟩

/-- Bridge: dot additivity in the second argument (`V3`-level, via the Pi-side
`dotProduct_add`). -/
private theorem p5_dot_add (u x y : V3) : u ⬝ᵥ (x + y) = u ⬝ᵥ x + u ⬝ᵥ y :=
  dotProduct_add (u : Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin 3 → ℝ)

/-- Bridge: dot homogeneity in the second argument (`V3`-level). -/
private theorem p5_dot_smul (u x : V3) (r : ℝ) : u ⬝ᵥ (r • x) = r * (u ⬝ᵥ x) :=
  dotProduct_smul r (u : Fin 3 → ℝ) (x : Fin 3 → ℝ)

/-- Bridge: dot subtractivity in the second argument (`V3`-level). -/
private theorem p5_dot_sub_right (u x y : V3) : u ⬝ᵥ (x - y) = u ⬝ᵥ x - u ⬝ᵥ y :=
  dotProduct_sub (u : Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin 3 → ℝ)

/-- pack3.hl:415 `AFFINE_BIS`. The bisector is the carrier of the affine
subspace through the midpoint `2⁻¹ • (a + b)` with direction the kernel of
`x ↦ inner (b - a) x` (membership algebra on the distance-equality squares). -/
theorem AFFINE_BIS (a b : V3) : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = bis a b := by
  refine ⟨AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b))
    (LinearMap.ker (innerSL ℝ (b - a) : V3 →ₗ[ℝ] ℝ)), ?_⟩
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  show inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ dist x a = dist x b
  have hsqinj : ‖x - a‖ = ‖x - b‖ ↔ ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by
    constructor
    · intro hh; rw [hh]
    · intro hh
      have hA : 0 ≤ ‖x - a‖ := norm_nonneg _
      have hB : 0 ≤ ‖x - b‖ := norm_nonneg _
      have hmul : (‖x - a‖ + ‖x - b‖) * (‖x - a‖ - ‖x - b‖) = 0 := by
        have key : ‖x - a‖ * ‖x - a‖ - ‖x - b‖ * ‖x - b‖ = 0 := by
          rw [← pow_two, ← pow_two, hh, sub_self]
        nlinarith [key]
      rcases mul_eq_zero.1 hmul with h | h
      · linarith
      · linarith
  rw [inner_sub_right, real_inner_smul_right, dist_eq_norm, dist_eq_norm, hsqinj,
    norm_sub_sq_real x a, norm_sub_sq_real x b]
  have hL : inner ℝ (b - a) x = inner ℝ b x - inner ℝ a x := inner_sub_left b a x
  have hE : inner ℝ (b - a) (a + b) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm b a,
      real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b]
    ring
  rw [hL, hE]
  constructor <;> intro h
  · linarith [real_inner_comm x a, real_inner_comm x b]
  · linarith [real_inner_comm x a, real_inner_comm x b]

/-- pack3.hl:419 `AFFINE_HULL_INTERS_BIS`. An intersection of bisectors
(affine sets, by `AFFINE_BIS`) is its own affine hull: take the infimum of the
bisector subspaces in `AffineSubspace ℝ V3` and use `affineSpan_coe`. -/
theorem AFFINE_HULL_INTERS_BIS (p : V3) (s : Set V3) :
    affineSpan ℝ (⋂₀ {bis p u | u ∈ s}) = ⋂₀ {bis p u | u ∈ s} := by
  classical
  have hex : ∀ u : s, ∃ K : AffineSubspace ℝ V3, (K : Set V3) = bis p (u : V3) :=
    fun u => AFFINE_BIS p u
  choose Kf hKf using hex
  set K : AffineSubspace ℝ V3 := sInf (Set.range Kf) with hKdef
  have hcarrier : ⋂₀ {bis p u | u ∈ s} = (K : Set V3) := by
    ext x
    rw [Set.mem_sInter, SetLike.mem_coe, AffineSubspace.mem_sInf_iff]
    constructor
    · intro hx K' hK'
      obtain ⟨u, rfl⟩ := Set.mem_range.1 hK'
      rw [← SetLike.mem_coe, hKf u]
      exact hx _ ⟨u.1, u.2, rfl⟩
    · intro hx T hT
      obtain ⟨u, hu, rfl⟩ := hT
      have he : x ∈ Kf ⟨u, hu⟩ := hx _ ⟨⟨u, hu⟩, rfl⟩
      rw [← SetLike.mem_coe, hKf ⟨u, hu⟩] at he
      exact he
  rw [hcarrier, AffineSubspace.affineSpan_coe]

/-- pack3.hl:428 `MID_POINT_EXISTS` (`between x (v,w)` encoded as
`dist v x + dist x w = dist v w`). -/
theorem MID_POINT_EXISTS (v w : V3) (d : ℝ) (hd1 : 0 ≤ d) (hd2 : d ≤ dist v w) :
    ∃ x : V3, dist v x + dist x w = dist v w ∧ dist v x = d := by
  by_cases hvw : v = w
  · subst hvw
    have hd0 : d = 0 := by have h := dist_self v; linarith
    refine ⟨v, ?_, ?_⟩ <;> simp [dist_self, hd0]
  · have hD : 0 < dist v w := dist_pos.2 hvw
    have hpos : 0 ≤ d / dist v w := div_nonneg hd1 hD.le
    have hle1 : d / dist v w ≤ 1 := (div_le_one hD).2 hd2
    have hnorm : ‖w - v‖ = dist v w := by rw [← dist_eq_norm, dist_comm]
    have xeq : dist (v + (d / dist v w) • (w - v)) v = d := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hpos, hnorm]
      field_simp
    have xeq2 : dist (v + (d / dist v w) • (w - v)) w = dist v w - d := by
      rw [dist_eq_norm]
      have hex : (v + (d / dist v w) • (w - v)) - w =
          ((d / dist v w) - 1) • (w - v) := by
        rw [sub_smul, smul_sub, one_smul]
        abel
      rw [hex, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : (d / dist v w) - 1 ≤ 0), hnorm]
      field_simp
      ring
    have xe1 : dist v (v + (d / dist v w) • (w - v)) = d := by
      rw [dist_comm]
      exact xeq
    exact ⟨v + (d / dist v w) • (w - v), by rw [xe1, xeq2]; ring, xe1⟩

/-! ## Discreteness (pack3.hl:464-541) -/

/-- pack3.hl:464 `CLOSED_DISCRETE`. -/
theorem CLOSED_DISCRETE (A : Set V3) (hA : discrete A) : IsClosed A := by
  obtain ⟨e, he, hsep⟩ := hA
  have hsub : closure A ⊆ A := by
    intro x hxc
    by_contra hxA
    obtain ⟨y0, hy0A, hy0d⟩ := Metric.mem_closure_iff.1 hxc (e / 2) (by linarith)
    have hball : ∀ z ∈ A, dist x z < e / 2 → z = y0 := by
      intro z hz hzd
      exact (hsep y0 z hy0A hz (by
        have ht := dist_triangle y0 x z
        rw [dist_comm y0 x] at ht
        linarith)).symm
    have hpos : 0 < dist x y0 := dist_pos.2 fun h => hxA (h ▸ hy0A)
    obtain ⟨z, hzA, hzd⟩ := Metric.mem_closure_iff.1 hxc (dist x y0 / 2) (by positivity)
    have hzlt : dist x z < e / 2 := by linarith
    have hzy := hball z hzA hzlt
    rw [hzy] at hzd
    linarith
  exact closure_subset_iff_isClosed.1 hsub

/-- pack3.hl:472 `DISCRETE_SUBSET`. -/
theorem DISCRETE_SUBSET (A B : Set V3) (hA : discrete A) (hB : B ⊆ A) : discrete B := by
  obtain ⟨e, he, hsep⟩ := hA
  exact ⟨e, he, fun x y hx hy hlt => hsep x y (hB hx) (hB hy) hlt⟩

/-- pack3.hl:485 `DISCRETE_OPEN_COVER` (`(b INTER S) HAS_SIZE 1` encoded as
`∃ p : V3, b ∩ S = {p}`). -/
theorem DISCRETE_OPEN_COVER (S : Set V3) (hS : discrete S) :
    ∃ f : Set (Set V3), (∀ b ∈ f, IsOpen b ∧ ∃ p : V3, b ∩ S = {p}) ∧
      S ⊆ ⋃₀ f := by
  obtain ⟨e, he, hsep⟩ := hS
  refine ⟨(fun x : V3 => Metric.ball x (e / 2)) '' S, ?_, ?_⟩
  · rintro b ⟨x, hxS, rfl⟩
    have hsub : (Metric.ball x (e / 2) ∩ S).Subsingleton := by
      rintro a ⟨ha1, ha2⟩ c ⟨hc1, hc2⟩
      have ha := Metric.mem_ball.1 ha1
      have hc := Metric.mem_ball.1 hc1
      rw [dist_comm c x] at hc
      have ht := dist_triangle a x c
      exact hsep a c ha2 hc2 (by linarith)
    have hxmem : x ∈ Metric.ball x (e / 2) ∩ S :=
      ⟨Metric.mem_ball_self (by linarith), hxS⟩
    refine ⟨Metric.isOpen_ball, x, hsub.eq_singleton_of_mem hxmem⟩
  · intro x hx
    exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ hx)
      (Metric.mem_ball_self (by linarith))

/-- pack3.hl:503 `DISCRETE_BOUNDED_IMP_FINITE`. -/
theorem DISCRETE_BOUNDED_IMP_FINITE (S : Set V3) (hS : discrete S)
    (hb : Bornology.IsBounded S) : S.Finite := by
  obtain ⟨e, he, hsep⟩ := hS
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hb
  rcases Set.eq_empty_or_nonempty S with hE | ⟨c0, hc0⟩
  · exact hE.symm ▸ Set.finite_empty
  have hsubCB : S ⊆ Metric.closedBall c0 R := fun x hx =>
    Metric.mem_closedBall.2 (by rw [dist_comm]; exact hR (x := c0) hc0 (y := x) hx)
  obtain ⟨t, htcov⟩ :=
    (isCompact_closedBall c0 R).elim_finite_subcover (fun i : V3 => Metric.ball i (e / 2))
      (fun _ => Metric.isOpen_ball)
      (fun p _ => Set.mem_iUnion.2 ⟨p, Metric.mem_ball_self (ε := e / 2) (by linarith)⟩)
  have htF : (t : Set V3).Finite := t.finite_toSet
  have hfin : ∀ y ∈ t, (Metric.ball y (e / 2) ∩ S).Finite := by
    intro y _
    have hsub1 : (Metric.ball y (e / 2) ∩ S).Subsingleton := by
      rintro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩
      have hta := dist_triangle a y b
      have ha := Metric.mem_ball.1 ha1
      have hb' := Metric.mem_ball.1 hb1
      rw [dist_comm b y] at hb'
      exact hsep a b ha2 hb2 (by linarith)
    rcases Set.eq_empty_or_nonempty (Metric.ball y (e / 2) ∩ S) with hE | ⟨p, hp⟩
    · rw [hE]
      exact Set.finite_empty
    · have heq : Metric.ball y (e / 2) ∩ S = {p} := hsub1.eq_singleton_of_mem hp
      exact heq ▸ Set.finite_singleton p
  refine (UNIONS_FINITE_LEMMA (t : Set V3) (fun y => Metric.ball y (e / 2) ∩ S) htF
    hfin).subset ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (htcov (hsubCB hx))
  have hxy' : x ∈ (Metric.ball y (e / 2) ∩ S : Set V3) := ⟨hxy, hx⟩
  exact Set.subset_sUnion_of_mem (Set.mem_image_of_mem _ hy) hxy'

/-- pack3.hl:479 `DISCRETE_IMP_BOUNDED_EQ_COMPACT`. -/
theorem DISCRETE_IMP_BOUNDED_EQ_COMPACT (S : Set V3) (hS : discrete S) :
    (Bornology.IsBounded S ↔ IsCompact S) := by
  constructor
  · intro hb
    exact (DISCRETE_BOUNDED_IMP_FINITE S hS hb).isCompact
  · intro hc
    exact hc.isBounded

/-- pack3.hl:536 `PACKING_IMP_DISCRETE`. -/
theorem PACKING_IMP_DISCRETE (V : Set V3) (hV : Packing V) : discrete V :=
  ⟨2, two_pos, fun x y hx hy hlt => hV x hx y hy hlt⟩

/-! ## KIUMVTC, TIWWFYQ (pack3.hl:541-613) -/

/-- pack3.hl:541 `KIUMVTC`. -/
theorem KIUMVTC (p : V3) (r : ℝ) (V : Set V3) (hV : Packing V) :
    (V ∩ Metric.ball p r).Finite := by
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.2 hr]
    simp
  · have hV' : Packing ((fun x : V3 => x - p) '' V) := by
      intro u hu v hv hlt
      obtain ⟨u, huV, rfl⟩ := hu
      obtain ⟨v, hvV, rfl⟩ := hv
      have hab : (u - p) - (v - p) = u - v := by abel
      have h1 : dist u v < 2 := by
        rw [dist_eq_norm, ← hab, ← dist_eq_norm]
        exact hlt
      exact congrArg (fun x => x - p) (hV u huV v hvV h1)
    have hfin : (((fun x : V3 => x - p) '' V) ∩ Metric.ball 0 r).Finite :=
      hV'.finite_inter_ball r
    have hsub : V ∩ Metric.ball p r ⊆
        (fun x : V3 => x + p) '' ((fun x : V3 => x - p) '' V ∩ Metric.ball 0 r) := by
      rintro x ⟨hxV, hxb⟩
      refine ⟨x - p, ⟨⟨x, hxV, rfl⟩, ?_⟩, by simp⟩
      have h0 : dist 0 (x - p) = dist x p := by
        rw [dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]
      exact Metric.mem_ball.2 (by rw [dist_comm, h0]; exact hxb)
    have himg : ((fun x : V3 => x + p) ''
        ((fun x : V3 => x - p) '' V ∩ Metric.ball 0 r)).Finite :=
      Set.Finite.image (fun x : V3 => x + p) hfin
    exact himg.subset hsub

/-- pack3.hl:564 `TIWWFYQ`. The closest packing point to `p` (among the finite
set `V ∩ ball p 2`, nonempty by saturation) has `p` in its Voronoi cell. -/
theorem TIWWFYQ (V : Set V3) (p : V3) (hV : Packing V) (hs : saturated V) :
    ∃ v ∈ V, p ∈ voronoiClosed V v := by
  obtain ⟨y, hyV, hyd⟩ := hs p
  have hyb : y ∈ V ∩ Metric.ball p 2 :=
    ⟨hyV, Metric.mem_ball.2 (by rwa [dist_comm])⟩
  obtain ⟨v, hv, hvmin⟩ := Set.exists_min_image (V ∩ Metric.ball p 2)
    (fun w : V3 => dist p w) (KIUMVTC p 2 V hV) ⟨y, hyb⟩
  refine ⟨v, hv.1, fun w hw => ?_⟩
  by_cases hfar : 2 ≤ dist p w
  · -- `v` is within 2 of `p` (it competes with `y`), so a far `w` loses
    have hvy : dist p v ≤ dist p y := hvmin y hyb
    have hylt : dist p y < 2 := hyd
    linarith
  · exact hvmin w ⟨hw, Metric.mem_ball.2 (by rw [dist_comm]; exact not_le.1 hfar)⟩

/-! ## Center and ball containment (pack3.hl:613-789) -/

/-- pack3.hl:613 `CENTER_IN_VORONOI_CELL`. -/
theorem CENTER_IN_VORONOI_CELL (V : Set V3) (v : V3) :
    v ∈ voronoiClosed V v ∧ v ∈ voronoiOpen V v := by
  refine ⟨fun w _ => by rw [dist_self]; exact dist_nonneg, fun w _ hwne => by
    rw [dist_self v]
    exact dist_pos.2 (Ne.symm hwne)⟩

/-- pack3.hl:629 `VORONOI_CLOSED_CONTAINS_BALL`. -/
theorem VORONOI_CLOSED_CONTAINS_BALL (V : Set V3) (v : V3) (hV : Packing V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ voronoiClosed V v := by
  by_cases hvV : v ∈ V
  · refine ⟨1, one_pos, fun x hx w hw => ?_⟩
    by_cases hvw : w = v
    · subst hvw; exact le_refl _
    · have h2 : 2 ≤ dist v w := by
        have h3 := hV.dist_ge_two hw hvV hvw
        rwa [dist_comm w v] at h3
      have h1 : dist x v < 1 := Metric.mem_ball.1 hx
      have ht := dist_triangle v x w
      rw [dist_comm v x] at ht
      linarith
  · have hVcl : IsClosed V := CLOSED_DISCRETE V (PACKING_IMP_DISCRETE V hV)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVcl.isOpen_compl v (by simpa using hvV)
    refine ⟨ε / 4, by linarith, fun x hx u hu => ?_⟩
    have hge : ∀ u ∈ V, ε ≤ dist v u := by
      intro u hu
      refine le_of_not_gt fun hcon => ?_
      have hmem : u ∈ Metric.ball v ε := Metric.mem_ball.2 (by rw [dist_comm]; exact hcon)
      have hc : u ∈ Vᶜ := hball hmem
      rw [Set.mem_compl_iff] at hc
      exact hc hu
    have hxv := Metric.mem_ball.1 hx
    have ht := dist_triangle v x u
    rw [dist_comm v x] at ht
    have hge' := hge u hu
    linarith

/-- Bridge: a set containing an open ball has `affDim = 3` (full affine span,
`affDim` reads off the `vectorSpan` finrank). -/
private theorem affDim_of_mem_ball (s : Set V3) (x : V3) (r : ℝ) (hr : 0 < r)
    (hsub : Metric.ball x r ⊆ s) : affDim s = 3 := by
  have hne : s ≠ ∅ := fun hc => nonempty_iff_ne_empty.1
    ⟨x, hsub (Metric.mem_ball_self hr)⟩ hc
  have htop : affineSpan ℝ s = ⊤ := CONTAINS_BALL_AFFINE_HULL s x r hr hsub
  have hd : vectorSpan ℝ s = ⊤ := by
    rw [← direction_affineSpan, htop]
    exact AffineSubspace.direction_top _ _ _
  rw [affDim, if_neg hne, hd, finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- pack3.hl:753 `AFF_DIM_VORONOI_CLOSED`. The closed Voronoi cell of a
packing point contains a ball around `v` (`VORONOI_CLOSED_CONTAINS_BALL`),
hence is full-dimensional. -/
theorem AFF_DIM_VORONOI_CLOSED (V : Set V3) (v : V3) (hV : Packing V) :
    affDim (voronoiClosed V v) = 3 := by
  obtain ⟨r, hr, hball⟩ := VORONOI_CLOSED_CONTAINS_BALL V v hV
  exact affDim_of_mem_ball _ v r hr hball

/-- pack3.hl:767 `VORONOI_BALL2`. -/
theorem VORONOI_BALL2 (V : Set V3) (v : V3) (hs : saturated V) :
    voronoiClosed V v ⊆ Metric.ball v 2 := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hs x
  exact Metric.mem_ball.2 (lt_of_le_of_lt (hx y hy) hxy)

/-- pack3.hl:782 `BOUNDED_VORONOI_CLOSED`. -/
theorem BOUNDED_VORONOI_CLOSED (V : Set V3) (v : V3) (hs : saturated V) :
    Bornology.IsBounded (voronoiClosed V v) :=
  (Metric.isBounded_ball).subset (VORONOI_BALL2 V v hs)

/-! ## voronoi_closed as intersection of bisectors (pack3.hl:789-970) -/

/-- pack3.hl:789 `VORONOI_CLOSED_EQ_INTERS_BIS_LE`. -/
theorem VORONOI_CLOSED_EQ_INTERS_BIS_LE (S : Set V3) (v : V3) :
    voronoiClosed S v = ⋂₀ ((fun w : V3 => bisLe v w) '' S) := by
  rw [voronoiClosed]
  ext x
  refine ⟨fun h t ht => ?_, fun h w hw => h (bisLe v w) ⟨w, hw, rfl⟩⟩
  obtain ⟨w, hw, heq⟩ := ht
  rw [← heq]
  exact h w hw

/-- pack3.hl:803 `VORONOI_CLOSED_EQ_INTERS_BIS_LE_ALT`. -/
theorem VORONOI_CLOSED_EQ_INTERS_BIS_LE_ALT (S : Set V3) (v : V3) :
    voronoiClosed S v =
      ⋂₀ ((fun w : V3 => bisLe v w) '' {w : V3 | w ∈ S ∧ w ≠ v}) := by
  rw [voronoiClosed]
  ext x
  refine ⟨fun h t ht => ?_, fun h w hw => ?_⟩
  · obtain ⟨w, ⟨hw, hwne⟩, heq⟩ := ht
    rw [← heq]
    exact h w hw
  · by_cases hwe : w = v
    · subst hwe; exact le_refl _
    · exact h (bisLe v w) ⟨w, ⟨hw, hwe⟩, rfl⟩

/-- pack3.hl:823 `VORONOI_INTER_BIS_LE`. -/
theorem VORONOI_INTER_BIS_LE (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V)
    (hv : v ∈ V) :
    voronoiClosed V v =
      ⋂₀ ((fun u : V3 => bisLe v u) '' {u : V3 | u ∈ V ∧ u ∈ Metric.ball v 4 ∧ u ≠ v}) := by
  ext x
  constructor
  · intro hx T hT
    obtain ⟨u, hu, rfl⟩ := hT
    exact hx u hu.1
  · intro hx w hw
    by_cases hwb : w ∈ Metric.ball v 4
    · by_cases hwv : w = v
      · subst hwv; exact le_refl _
      · exact hx (bisLe v w) ⟨w, ⟨hw, hwb, hwv⟩, rfl⟩
    · simp only [Metric.mem_ball, not_lt] at hwb
      have hx2 : dist x v ≤ 2 := by
        by_contra hcon
        push_neg at hcon
        have hdist : dist v x = dist x v := dist_comm v x
        obtain ⟨q, hqx, hqv⟩ := MID_POINT_EXISTS v x 2 (by norm_num : (0:ℝ) ≤ 2)
          (by rw [hdist]; linarith)
        obtain ⟨p, hpV, hpq⟩ := hs q
        have hpb : dist p v < 4 := by
          have h0 : dist p q = dist q p := dist_comm p q
          have h1 : dist q v = 2 := by rw [dist_comm q v]; exact hqv
          have h2 := dist_triangle p q v
          rw [h0] at h2
          linarith
        have hpv : p ≠ v := by
          intro h0
          rw [h0] at hpq
          have h3 : dist q v = 2 := by rw [dist_comm q v]; exact hqv
          linarith
        have hB : dist x v ≤ dist x p := hx (bisLe v p) ⟨p, ⟨hpV, Metric.mem_ball.2 hpb, hpv⟩, rfl⟩
        have h1 : dist x v = 2 + dist x q := by
          have e1 : dist q x = dist x q := dist_comm q x
          have e2 : dist v x = dist x v := hdist
          linarith
        have h2 : dist x p ≤ dist x q + dist q p := dist_triangle x q p
        linarith
      have h3 : dist w v ≤ dist x v + dist x w := by
        have h := dist_triangle w x v
        have e1 : dist w x = dist x w := dist_comm w x
        linarith
      linarith

/-- pack3.hl:886 `VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE`. -/
theorem VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE (V : Set V3) (v : V3) (hV : Packing V)
    (hs : saturated V) (hv : v ∈ V) :
    ∃ W : Set V3, W ⊆ V ∧ v ∉ W ∧ W.Finite ∧
      voronoiClosed V v = ⋂₀ ((fun u : V3 => bisLe v u) '' W) := by
  refine ⟨(V ∩ Metric.ball v 4) \ {v}, fun u hu => hu.1.1, ?_, ?_, ?_⟩
  · intro hcon
    exact hcon.2 rfl
  · exact (KIUMVTC v 4 V hV).subset Set.diff_subset
  · have hidx : {u : V3 | u ∈ V ∧ u ∈ Metric.ball v 4 ∧ u ≠ v} =
        (V ∩ Metric.ball v 4) \ {v} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff]
      tauto
    have hIB := VORONOI_INTER_BIS_LE V v hV hs hv
    rwa [hidx] at hIB

/-- `bisLe u v` is a (possibly trivial) polyhedron; the trivial `u = v` slot
gives `univ`. Used by `VORONOI_POLYHEDRON` (the witness `u ∉ W` there makes
the halfspace genuine, so the private form never sees `u = v`). -/
private theorem p5_polyhedron_bisLe (u v : V3) : polyhedron (bisLe u v) := by
  by_cases huv : u = v
  · rw [huv]
    have huniv : bisLe v v = (Set.univ : Set V3) := by
      ext y
      simp [bisLe]
    rw [huniv]
    exact POLYHEDRON_UNIV
  · rw [BIS_LE_EQ_HALFSPACE]
    have hdadd : ∀ (a b z : V3), (a + b) ⬝ᵥ z = a ⬝ᵥ z + b ⬝ᵥ z := by
      intro a b z
      rw [← inner_eq_dot (a + b) z, inner_add_left, inner_eq_dot a z, inner_eq_dot b z]
    have hset : {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} =
        {x : V3 | (v - u + (v - u)) ⬝ᵥ x ≤ v ⬝ᵥ v - u ⬝ᵥ u} := by
      ext x
      simp only [Set.mem_setOf_eq]
      rw [hdadd]
      constructor
      · intro h
        linarith
      · intro h
        linarith
    rw [hset]
    refine POLYHEDRON_HALFSPACE_LE ?_ (v ⬝ᵥ v - u ⬝ᵥ u)
    intro h0
    have h2 : (2:ℝ) • (v - u) = 0 := by rw [two_smul]; exact h0
    exact huv (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by norm_num))).symm

/-- pack3.hl:916 `VORONOI_POLYHEDRON`. -/
theorem VORONOI_POLYHEDRON (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V)
    (hv : v ∈ V) : polyhedron (voronoiClosed V v) := by
  obtain ⟨W, hWV, hvW, hWfin, hWeq⟩ := VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V v hV hs hv
  rw [hWeq]
  refine POLYHEDRON_INTERS (hWfin.image fun u : V3 => bisLe v u) ?_
  rintro T ⟨u, hu, rfl⟩
  exact p5_polyhedron_bisLe v u

/-- pack3.hl:940 `CONVEX_VORONOI_CLOSED`. -/
theorem CONVEX_VORONOI_CLOSED (S : Set V3) (v : V3) : Convex ℝ (voronoiClosed S v) := by
  rw [VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  refine convex_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact CONVEX_BIS_LE v w

/-- pack3.hl:949 `CLOSED_VORONOI_CLOSED`. -/
theorem CLOSED_VORONOI_CLOSED (S : Set V3) (v : V3) : IsClosed (voronoiClosed S v) := by
  rw [VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  refine isClosed_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact CLOSED_BIS_LE v w

/-- pack3.hl:957 `COMPACT_VORONOI_CLOSED`. -/
theorem COMPACT_VORONOI_CLOSED (S : Set V3) (v : V3) (hs : saturated S) :
    IsCompact (voronoiClosed S v) :=
  (isCompact_closedBall v 2).of_isClosed_subset (CLOSED_VORONOI_CLOSED S v)
    (fun x hx => Metric.ball_subset_closedBall (VORONOI_BALL2 S v hs hx))

/-- pack3.hl:970 `DRUQUFE`. -/
theorem DRUQUFE (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V) :
    IsCompact (voronoiClosed V v) ∧ Convex ℝ (voronoiClosed V v) ∧
      MeasurableSet (voronoiClosed V v) :=
  ⟨COMPACT_VORONOI_CLOSED V v hs, CONVEX_VORONOI_CLOSED V v,
    (CLOSED_VORONOI_CLOSED V v).measurableSet⟩

/-! ## initial_sublist and list utilities (pack3.hl:992-1672) -/

private theorem getD_map'' {α : Type*} [Inhabited α] (g : ℕ → α) (l : List ℕ) (i : ℕ)
    (d : α) (h : i < l.length) : (l.map g).getD i d = g (l.getD i (0 : ℕ)) := by
  have hlen : i < (l.map g).length := by
    simp only [List.length_map]
    exact h
  have h1 : (l.map g).getD i d = (l.map g)[i] :=
    List.getD_eq_getElem (l := l.map g) (n := i) (d := d) (by simpa using h)
  have h2 : (l.map g)[i] = g (l[i]) := by rw [List.getElem_map]
  have h3 : l[i] = l.getD i (0 : ℕ) :=
    (List.getD_eq_getElem l (0 : ℕ) h).symm
  rw [h1, h2, h3]

/-- pack3.hl:992 `INITIAL_SUBLIST_APPEND`. -/
theorem INITIAL_SUBLIST_APPEND (ul vl : List V3) : initialSublist ul (ul ++ vl) :=
  ⟨vl, rfl⟩

/-- pack3.hl:997 `INITIAL_SUBLIST_HEAD_EQ`. -/
theorem INITIAL_SUBLIST_HEAD_EQ {xl zl : List V3} {hx hz : V3} {tx tz : List V3}
    (hxl : xl = hx :: tx) (hzl : zl = hz :: tz) (h : initialSublist xl zl) : hx = hz := by
  obtain ⟨yl, hyl⟩ := h
  rw [hyl, hxl, List.cons_append] at hzl
  injection hzl with _ _

/-- pack3.hl:1006 `INITIAL_SUBLIST_HEAD_EQ_2`. -/
theorem INITIAL_SUBLIST_HEAD_EQ_2 {xl yl zl : List V3} {hx hy : V3} {tx ty : List V3}
    (hxl : xl = hx :: tx) (hyl : yl = hy :: ty)
    (h1 : initialSublist xl zl) (h2 : initialSublist yl zl) : hx = hy := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨t', ht'⟩ := h2
  have e1 : zl = hx :: (tx ++ t) := by rw [ht, hxl, List.cons_append]
  have e2 : zl = hy :: (ty ++ t') := by rw [ht', hyl, List.cons_append]
  injection e1.symm.trans e2

/-- pack3.hl:1011 `INITIAL_SUBLIST_TAIL`. -/
theorem INITIAL_SUBLIST_TAIL {xl zl : List V3} {hx : V3} {tx : List V3}
    (hxl : xl = hx :: tx) (h : initialSublist xl zl) : initialSublist tx zl.tail := by
  obtain ⟨yl, hyl⟩ := h
  exact ⟨yl, by rw [hyl, hxl, List.cons_append, List.tail_cons]⟩

/-- pack3.hl:1022 `INITIAL_SUBLIST_UNIQUE`. -/
theorem INITIAL_SUBLIST_UNIQUE {xl yl zl : List V3} {n : ℕ} (h1 : initialSublist xl zl)
    (h2 : initialSublist yl zl) (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  have heq : xl ++ t1 = yl ++ t2 := by rw [← ht1, ht2]
  rcases List.append_eq_append_iff.1 heq with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · rw [List.length_append, hl1] at hl2
    have ht0 : t.length = 0 := by omega
    rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
  · rw [List.length_append, hl2] at hl1
    have ht0 : t.length = 0 := by omega
    rw [List.length_eq_zero_iff.1 ht0, List.append_nil]

/-- pack3.hl:1044 `INITIAL_SUBLIST_TRANS`. -/
theorem INITIAL_SUBLIST_TRANS {xl yl zl : List V3} (h1 : initialSublist xl yl)
    (h2 : initialSublist yl zl) : initialSublist xl zl := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩

/-- pack3.hl:1051 `INITIAL_SUBLIST_REFL`. -/
theorem INITIAL_SUBLIST_REFL (ul : List V3) : initialSublist ul ul := ⟨[], by simp⟩

/-- pack3.hl:1055 `INITIAL_SUBLIST_NIL`. -/
theorem INITIAL_SUBLIST_NIL (zl : List V3) : initialSublist [] zl := ⟨zl, rfl⟩

/-- pack3.hl:1060 `INITIAL_SUBLIST_EXISTS_ALT`. -/
theorem INITIAL_SUBLIST_EXISTS_ALT (zl : List V3) (n : ℕ) (k : ℕ) (hn : zl.length = n)
    (hk : k ≤ n) : ∃ xl, initialSublist xl zl ∧ xl.length = k :=
  ⟨zl.take k, ⟨zl.drop k, (List.take_append_drop k zl).symm⟩, by
    rw [List.length_take_of_le (by omega)]⟩

/-- pack3.hl:1103 `INITIAL_SUBLIST_EXISTS`. -/
theorem INITIAL_SUBLIST_EXISTS (zl : List V3) (k : ℕ) (hk : k ≤ zl.length) :
    ∃ xl, initialSublist xl zl ∧ xl.length = k :=
  INITIAL_SUBLIST_EXISTS_ALT zl zl.length k rfl hk

/-- pack3.hl:1108 `INITIAL_SUBLIST_LENGTH_LE`. -/
theorem INITIAL_SUBLIST_LENGTH_LE {xl zl : List V3} (h : initialSublist xl zl) :
    xl.length ≤ zl.length := by
  obtain ⟨yl, hyl⟩ := h
  rw [hyl, List.length_append]
  omega

/-- pack3.hl:1115 `INITIAL_SUBLIST_APPEND_2`. Standard take/drop case split on
the relative lengths of `xl` and `ul`. -/
theorem INITIAL_SUBLIST_APPEND_2 (xl ul vl : List V3) :
    initialSublist xl (ul ++ vl) ↔
      initialSublist xl ul ∨ ∃ yl, initialSublist yl vl ∧ xl = ul ++ yl := by
  constructor
  · rintro ⟨t, ht⟩
    -- ht : ul ++ vl = xl ++ t
    rcases le_or_gt xl.length ul.length with hle | hlt
    · left
      have e1 : xl = (xl ++ t).take xl.length := List.take_left.symm
      rw [← ht, List.take_append, Nat.sub_eq_zero_iff_le.2 hle, List.take_zero,
        List.append_nil] at e1
      refine ⟨ul.drop xl.length, ?_⟩
      nth_rewrite 1 [e1]
      rw [List.take_append_drop]
    · -- `ul` is a proper prefix of `xl` : the remainder sits in `vl`
      right
      have e1 : ul = xl.take ul.length := by
        have h0 : ul = (ul ++ vl).take ul.length :=
          (List.take_left' (rfl : ul.length = ul.length)).symm
        rw [ht, List.take_append, Nat.sub_eq_zero_iff_le.2 (by omega), List.take_zero,
          List.append_nil] at h0
        exact h0
      have e2 : xl = ul ++ xl.drop ul.length := by
        have h3 := List.take_append_drop ul.length xl
        rw [← e1] at h3
        exact h3.symm
      refine ⟨xl.drop ul.length, ⟨t, ?_⟩, e2⟩
      have hcancel : xl ++ t = ul ++ vl := ht.symm
      rw [e2, List.append_assoc] at hcancel
      exact (List.append_inj_right hcancel rfl).symm
  · rintro (⟨t, ht⟩ | ⟨yl, ⟨t, hyl⟩, hxl⟩)
    · exact ⟨t ++ vl, by rw [ht, List.append_assoc]⟩
    · exact ⟨t, by rw [hxl, hyl, List.append_assoc]⟩
/-- pack3.hl:1185 `INITIAL_SUBLIST_SING`. -/
theorem INITIAL_SUBLIST_SING (v : V3) (xl : List V3) :
    initialSublist xl [v] ↔ xl = [] ∨ xl = [v] := by
  constructor
  · rintro ⟨yl, hyl⟩
    cases xl with
    | nil => exact Or.inl rfl
    | cons a t =>
      right
      injection hyl with he htail
      have h2 := List.append_eq_nil_iff.1 htail.symm
      rw [he, h2.1]
  · rintro (rfl | rfl)
    · exact ⟨[v], by simp⟩
    · exact ⟨[], by simp⟩
/-- pack3.hl:1218 `INITIAL_SUBLIST_APPEND_SING`. The `[v]`-instance of
`INITIAL_SUBLIST_APPEND_2` via `INITIAL_SUBLIST_SING`. -/
theorem INITIAL_SUBLIST_APPEND_SING (xl ul : List V3) (v : V3) :
    initialSublist xl (ul ++ [v]) ↔ initialSublist xl ul ∨ xl = ul ++ [v] := by
  rw [INITIAL_SUBLIST_APPEND_2]
  constructor
  · rintro (h | ⟨yl, ⟨t, ht⟩, hxl⟩)
    · exact Or.inl h
    · rcases (INITIAL_SUBLIST_SING v yl).1 ⟨t, ht⟩ with rfl | rfl
      · exact Or.inl (by rw [hxl, List.append_nil]; exact INITIAL_SUBLIST_REFL ul)
      · exact Or.inr hxl
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨[v], ⟨[], rfl⟩, rfl⟩
/-- pack3.hl:1235 `INITIAL_SUBLIST_HD`. -/
theorem INITIAL_SUBLIST_HD (ul : List V3) (h : 1 ≤ ul.length) :
    initialSublist [hdV ul] ul := by
  cases ul with
  | nil => simp at h
  | cons a t => exact ⟨t, rfl⟩

/-- pack3.hl:1245 `BUTLAST_INITIAL_SUBLIST`. -/
theorem BUTLAST_INITIAL_SUBLIST (ul : List V3) (h : 1 ≤ ul.length) :
    initialSublist ul.dropLast ul := by
  have hne : ul ≠ [] := by
    rcases ul with _ | ⟨a, t⟩
    · simp at h
    · exact List.cons_ne_nil a t
  exact ⟨[ul.getLast hne], (List.dropLast_append_getLast hne).symm⟩
/-- pack3.hl:1262 `LENGTH_BUTLAST`. -/
theorem LENGTH_BUTLAST (ul : List V3) (h : 1 ≤ ul.length) :
    ul.dropLast.length = ul.length - 1 :=
  List.length_dropLast
/-- pack3.hl:1274 `HD_IN_SET_OF_LIST`. -/
theorem HD_IN_SET_OF_LIST (ul : List V3) (h : 1 ≤ ul.length) : hdV ul ∈ setOfList ul := by
  cases ul with
  | nil => simp at h
  | cons a t => simp [setOfList, hdV]

/-- pack3.hl:1283 `HD_INITIAL_SUBLIST`. -/
theorem HD_INITIAL_SUBLIST {xl yl : List V3} (h : 1 ≤ yl.length)
    (hsub : initialSublist yl xl) : hdV yl = hdV xl := by
  cases yl with
  | nil => simp at h
  | cons a t =>
    obtain ⟨s, hs⟩ := hsub
    rw [hs]
    simp [hdV]
/-- pack3.hl:1303 `SET_OF_LIST_INITIAL_SUBLIST_SUBSET`. -/
theorem SET_OF_LIST_INITIAL_SUBLIST_SUBSET {vl ul : List V3} (h : initialSublist vl ul) :
    setOfList vl ⊆ setOfList ul := by
  obtain ⟨t, ht⟩ := h
  intro x hx
  rw [ht]
  simp only [setOfList, List.mem_append]
  exact Or.inl hx
/-- pack3.hl:1309 `LENGTH_REVERSE`. -/
theorem LENGTH_REVERSE (ul : List V3) : ul.reverse.length = ul.length :=
  List.length_reverse

/-- pack3.hl:1315 `EL_REVERSE`. -/
theorem EL_REVERSE (ul : List V3) (i : ℕ) (h : i < ul.length) :
    elV ul.reverse i = elV ul (ul.length - 1 - i) := by
  have hrev : ul.reverse.length = ul.length := List.length_reverse
  have hlt : ul.length - 1 - i < ul.length := by omega
  have hr' : i < ul.reverse.length := by rw [hrev]; exact h
  simp only [elV, List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hlt]
  rw [List.getElem_reverse hr']
/-- pack3.hl:1350 `LENGTH_TABLE`. -/
theorem LENGTH_TABLE (f : ℕ → V3) (n : ℕ) : (table f n).length = n := by
  have hrev : ∀ m : ℕ, (reverseTable f m).length = m := by
    intro m
    induction m with
    | zero => simp [reverseTable]
    | succ m ih => simp [reverseTable, ih, List.length_cons]
  simp [table, hrev, List.length_reverse]

/-- Bridge: element `j` of `reverseTable f m` is `f (m - 1 - j)` (in range). -/
private theorem el_reverseTable (f : ℕ → V3) : ∀ (m j : ℕ), j < m →
    elV (reverseTable f m) j = f (m - 1 - j)
  | 0, j, h => absurd h (by simp)
  | m + 1, j, h => by
    by_cases hj0 : j = 0
    · subst hj0
      simp [reverseTable, elV, List.getD_cons_zero]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hjm : j' < m := by omega
      have e1 : elV (reverseTable f (m + 1)) (j' + 1)
          = elV (reverseTable f m) j' := by
        simp only [reverseTable, elV, List.getD_cons_succ]
      rw [e1, el_reverseTable f m j' hjm]
      congr 1
      omega
/-- pack3.hl:1360 `EL_TABLE`. -/
theorem EL_TABLE (f : ℕ → V3) (n : ℕ) (i : ℕ) (h : i < n) :
    elV (table f n) i = f i := by
  have hlen : (reverseTable f n).length = n := by
    have h := LENGTH_TABLE f n
    simpa [table, List.length_reverse] using h
  rw [table, EL_REVERSE _ i (by rw [hlen]; exact h), hlen,
    el_reverseTable f n (n - 1 - i) (by omega)]
  congr 1
  omega
/-- pack3.hl:1380 `LENGTH_LEFT_ACTION_LIST`. -/
theorem LENGTH_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ) :
    (leftActionList p ul).length = ul.length := by
  simp [leftActionList]

/-- pack3.hl:1385 `EL_LEFT_ACTION_LIST`. -/
theorem EL_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ)
    (hp : permutes p {i : ℕ | i < ul.length}) (i : ℕ) (hi : i < ul.length) :
    elV ul i = elV (leftActionList p ul) (p i) := by
  have hpi : p i < ul.length := (hp i).1 hi
  have hd1 : ((List.range ul.length).map
        (fun j => ul.getD (p.symm j) (0:V3))).getD (p i) (0:V3)
      = ul.getD (p.symm (p i)) (0:V3) := by
    have hlen : p i < ((List.range ul.length).map
        (fun j => ul.getD (p.symm j) (0:V3))).length := by
      simpa using hpi
    rw [List.getD_eq_getElem _ _ hlen,
      List.getElem_map (fun j => ul.getD (p.symm j) (0:V3)),
      List.getElem_range (by simpa using hpi)]
  show ul.getD i 0 =
    ((List.range ul.length).map (fun j => ul.getD (p.symm j) (0:V3))).getD (p i) 0
  rw [hd1, Equiv.symm_apply_apply]
/-- pack3.hl:1408 `MEM_LEFT_ACTION_LIST`. -/
theorem MEM_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ)
    (hp : permutes p {i : ℕ | i < ul.length}) (x : V3) :
    x ∈ leftActionList p ul ↔ x ∈ ul := by
  rw [leftActionList, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : p.symm j < ul.length :=
      (hp (p.symm j)).2 (by simpa using hj)
    rw [List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem hj'
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    exact ⟨p k, List.mem_range.2 ((hp k).1 hk), by
      rw [Equiv.symm_apply_apply, List.getD_eq_getElem _ _ hk]⟩
/-- pack3.hl:1440 `SET_OF_LIST_LEFT_ACTION_LIST`. -/
theorem SET_OF_LIST_LEFT_ACTION_LIST (ul : List V3) (p : Equiv.Perm ℕ)
    (hp : permutes p {i : ℕ | i < ul.length}) :
    setOfList (leftActionList p ul) = setOfList ul := by
  ext x
  exact MEM_LEFT_ACTION_LIST ul p hp x
/-- pack3.hl:1448 `CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT`. A duplicate
entry can be erased (`List.eraseIdx`), keeping the point set unchanged while
shortening the list — contradicting the card/length equality. -/
theorem CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT (ul : List V3)
    (h : Nat.card (setOfList ul) = ul.length) (i j : ℕ) (hi : i < ul.length)
    (hj : j < ul.length) (hij : i ≠ j) : elV ul i ≠ elV ul j := by
  by_contra hcon
  have key : ∀ k l : ℕ, k < l → l < ul.length → elV ul k = elV ul l → False := by
    intro k l hkl hl heq
    have hkl' : k < ul.length := by omega
    have heq' : ul.getD k 0 = ul.getD l 0 := heq
    rw [List.getD_eq_getElem _ _ hkl', List.getD_eq_getElem _ _ hl] at heq'
    set ul2 := ul.eraseIdx l with hul2
    have hlen2 : ul2.length = ul.length - 1 := by
      rw [hul2, List.length_eraseIdx, if_pos hl]
    have hset : setOfList ul2 = setOfList ul := by
      ext x
      constructor
      · exact List.mem_of_mem_eraseIdx
      · intro hx
        obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.1 hx
        rcases eq_or_ne k' l with rfl | hne
        · exact List.mem_eraseIdx_iff_getElem.2 ⟨k, hkl', by omega, heq'⟩
        · exact List.mem_eraseIdx_iff_getElem.2 ⟨k', hk', hne, rfl⟩
    have hseteq : ∀ l : List V3, setOfList l = ((l.toFinset : Set V3)) := by
      intro l
      ext a
      simp [setOfList]
    have hcard : Nat.card (setOfList ul) = ul.toFinset.card := by
      rw [hseteq, Nat.card_eq_card_toFinset]
      simp
    have hcard2 : Nat.card (setOfList ul2) = ul2.toFinset.card := by
      rw [hseteq, Nat.card_eq_card_toFinset]
      simp
    have hcardEq : ul.toFinset.card = ul2.toFinset.card := by
      rw [← hcard, ← hcard2, hset]
    have hle2 : ul2.toFinset.card ≤ ul2.length := List.toFinset_card_le ul2
    rw [hlen2] at hle2
    omega
  rcases lt_or_gt_of_ne hij with hlt | hlt'
  · exact key i j hlt hj hcon
  · exact key j i hlt' hi hcon.symm
/-- pack3.hl:1499 `LENGTH_DROP`. -/
theorem LENGTH_DROP (i : ℕ) (ul : List V3) (h : i < ul.length) :
    (dropIth ul i).length = ul.length - 1 := by
  induction i generalizing ul with
  | zero => simp [dropIth, List.length_tail]
  | succ i ih =>
    cases ul with
    | nil => simp at h
    | cons a t =>
      have hi : i < t.length := by simpa using h
      simp only [dropIth, List.headD_cons, List.tail_cons, List.length_cons, ih t hi]
      omega
theorem EL_DROP (i : ℕ) (ul : List V3) (j : ℕ) (h : i < ul.length)
    (hj : j < ul.length - 1) :
    elV (dropIth ul i) j = if j < i then elV ul j else elV ul (j + 1) := by
  induction i generalizing ul j with
  | zero =>
    cases ul with
    | nil => exact absurd h (by simp)
    | cons a t =>
      simp only [dropIth, List.tail_cons]
      rw [if_neg (Nat.not_lt_zero j)]
      rfl
  | succ i ih =>
    cases ul with
    | nil => exact absurd h (by simp)
    | cons a t =>
      have hlen : (a :: t).length = t.length + 1 := rfl
      have hi : i < t.length := by simpa [hlen] using h
      simp only [dropIth, List.headD_cons, List.tail_cons]
      cases j with
      | zero =>
        rw [if_pos (by omega : 0 < i + 1)]
        rfl
      | succ j' =>
        rw [show elV (a :: dropIth t i) (j' + 1) = elV (dropIth t i) j' from rfl,
          ih t j' hi (by omega)]
        by_cases hjc : j' < i
        · rw [if_pos hjc, if_pos (by omega : j' + 1 < i + 1)]
          rfl
        · rw [if_neg hjc, if_neg (by omega : ¬ (j' + 1 < i + 1))]
          rfl

/-! ## barV and the truncation calculus (pack3.hl:1686-1960) -/

private theorem trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le (by omega),
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

/-- pack3.hl:1686 `BARV_SUBSET`. -/
theorem BARV_SUBSET (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    setOfList ul ⊆ V :=
      (hbar.2 ul ⟨INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.1

/-- pack3.hl:1702 `BARV_CONS`. -/
theorem BARV_CONS (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    ∃ hd : V3, ∃ tl : List V3, ul = hd :: tl ∧ hd = hdV ul := by
  cases ul with
  | nil => exact absurd hbar.1 (by simp)
  | cons a t => exact ⟨a, t, rfl, rfl⟩

/-- pack3.hl:1712 `BARV_INITIAL_SUBLIST`. -/
theorem BARV_INITIAL_SUBLIST (V : Set V3) (k : ℕ) (ul : List V3) (vl : List V3)
    (hbar : barV V k ul) (hsub : initialSublist vl ul) (hpos : 0 < vl.length) :
    barV V (vl.length - 1) vl := by
  refine ⟨by omega, fun wl hwl => hbar.2 wl ⟨INITIAL_SUBLIST_TRANS hwl.1 hsub, hwl.2⟩⟩

/-- Bridge: `voronoi_list` of a singleton is the cell (early copy; the public
`VORONOI_LIST_SING` appears later in the file). -/
private theorem vlist_sing (V : Set V3) (u : V3) : voronoiList V [u] = voronoiClosed V u := by
  rw [voronoiList, voronoiSet]
  ext x
  simp [setOfList]

/-- pack3.hl:1727 `BARV_0`. A single packing point is a `barV V 0` list: the
initial-sublist clause is `AFF_DIM_VORONOI_CLOSED` (full cell) or the empty
list (full space), both of dimension 3. -/
theorem BARV_0 (V : Set V3) (v : V3) (hV : Packing V) (hv : v ∈ V) : barV V 0 [v] := by
  refine ⟨by simp, ?_⟩
  rintro wl ⟨⟨yl, heq⟩, hpos⟩
  have hlen : wl.length + yl.length = 1 := by
    rw [← List.length_append, ← heq]; simp
  have hylen : yl.length = 0 := by omega
  have hyl : yl = [] := List.length_eq_zero_iff.mp hylen
  rw [hyl, List.append_nil] at heq
  subst heq
  refine ⟨by simp, ?_, ?_⟩
  · intro z hz
    have hz' : z = v := by simpa [setOfList] using hz
    rw [hz']
    exact hv
  · have hvl : voronoiList V [v] = voronoiClosed V v := by
      rw [voronoiList, voronoiSet]
      ext x
      constructor
      · intro hx
        exact hx (voronoiClosed V v) ⟨v, (by simp [setOfList] : v ∈ setOfList [v]), rfl⟩
      · intro hx T hT
        obtain ⟨w, hw, rfl⟩ := hT
        have hwv : w = v := by simpa [setOfList] using hw
        rw [hwv]
        exact hx
    rw [hvl]
    have hd3 := AFF_DIM_VORONOI_CLOSED V v hV
    simp only [List.length_cons, List.length_nil]
    omega

/-- pack3.hl:1740 `BARV_IMP_K_LE_3`. -/
theorem BARV_IMP_K_LE_3 (V : Set V3) (ul : List V3) (k : ℕ) (hbar : barV V k ul) :
    k ≤ 3 := by
  have h1 := hbar.2 ul ⟨INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩
  have h2 := h1.1
  have h3 := hbar.1
  omega

/-- pack3.hl:1749 `BARV_IMP_HD_IN_SET_OF_LIST`. -/
theorem BARV_IMP_HD_IN_SET_OF_LIST (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    hdV ul ∈ setOfList ul := by
  have h1 := hbar.1
  exact HD_IN_SET_OF_LIST ul (by omega)

/-- pack3.hl:1760 `TRUNCATE_SIMPLEX_INITIAL_SUBLIST`. -/
theorem TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k : ℕ) (xl zl : List V3) :
    (truncateSimplex k zl = xl ∧ k + 1 ≤ zl.length) ↔
      initialSublist xl zl ∧ xl.length = k + 1 := by
  constructor
  · rintro ⟨heps, hle⟩
    have hw : (truncateSimplex k zl).length = k + 1 ∧
        initialSublist (truncateSimplex k zl) zl :=
      Classical.epsilon_spec
        (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
        ⟨zl.take (k + 1), List.length_take_of_le (by omega),
          ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
    rw [heps] at hw
    exact ⟨hw.2, hw.1⟩
  · rintro ⟨hinit, hlen⟩
    have hle2 := INITIAL_SUBLIST_LENGTH_LE hinit
    have hw : (truncateSimplex k zl).length = k + 1 ∧
        initialSublist (truncateSimplex k zl) zl :=
      Classical.epsilon_spec
        (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
        ⟨zl.take (k + 1), List.length_take_of_le (by omega),
          ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
    refine ⟨(INITIAL_SUBLIST_UNIQUE hinit hw.2 hlen hw.1).symm, by omega⟩

/-- pack3.hl:1777 `TRUNCATE_SIMPLEX_BARV`. -/
theorem TRUNCATE_SIMPLEX_BARV (V : Set V3) (r k : ℕ) (zl : List V3) (hbar : barV V k zl)
    (hr : r ≤ k) : barV V r (truncateSimplex r zl) := by
  have hbl := hbar.1
  have h1 := trunc_init_len r zl (by omega)
  have hb := BARV_INITIAL_SUBLIST V k zl (truncateSimplex r zl) hbar h1.1 (by omega)
  rw [h1.2] at hb
  simpa using hb

/-- pack3.hl:1792 `TRUNCATE_SIMPLEX_REFL`. -/
theorem TRUNCATE_SIMPLEX_REFL (k : ℕ) (ul : List V3) (h : ul.length = k + 1) :
    truncateSimplex k ul = ul := by
  have heps : (truncateSimplex k ul).length = k + 1 ∧ initialSublist (truncateSimplex k ul) ul :=
    Classical.epsilon_spec (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl ul)
      ⟨ul, h, INITIAL_SUBLIST_REFL ul⟩
  exact INITIAL_SUBLIST_UNIQUE heps.2 (INITIAL_SUBLIST_REFL ul) heps.1 h

/-- pack3.hl:1799 `TRUNCATE_0_EQ_HEAD`. -/
theorem TRUNCATE_0_EQ_HEAD (ul : List V3) (h : 1 ≤ ul.length) :
    truncateSimplex 0 ul = [hdV ul] := by
  have hw : (truncateSimplex 0 ul).length = 0 + 1 ∧
      initialSublist (truncateSimplex 0 ul) ul :=
    Classical.epsilon_spec (p := fun vl : List V3 => vl.length = 0 + 1 ∧ initialSublist vl ul)
      ⟨[hdV ul], rfl, INITIAL_SUBLIST_HD ul h⟩
  have h1 := trunc_init_len 0 ul h
  exact INITIAL_SUBLIST_UNIQUE h1.1 (INITIAL_SUBLIST_HD ul h) hw.1 rfl

/-- pack3.hl:1807 `LENGTH_TRUNCATE_SIMPLEX`. -/
theorem LENGTH_TRUNCATE_SIMPLEX (k : ℕ) (ul : List V3) (h : k + 1 ≤ ul.length) :
    (truncateSimplex k ul).length = k + 1 := (trunc_init_len k ul h).2

/-- pack3.hl:1814 `TRUNCATE_SIMPLEX_EQ_BUTLAST`. -/
theorem TRUNCATE_SIMPLEX_EQ_BUTLAST (ul : List V3) (h : 2 ≤ ul.length) :
    truncateSimplex (ul.length - 2) ul = ul.dropLast := by
  have h1 := trunc_init_len (ul.length - 2) ul (by omega)
  have h2 : initialSublist ul.dropLast ul := BUTLAST_INITIAL_SUBLIST ul (by omega)
  have h3 := LENGTH_BUTLAST ul (by omega)
  have h3' : ul.dropLast.length = (ul.length - 2) + 1 := by omega
  exact INITIAL_SUBLIST_UNIQUE h1.1 h2 h1.2 h3'

/-- pack3.hl:1822 `HD_TRUNCATE_SIMPLEX`. -/
theorem HD_TRUNCATE_SIMPLEX (ul : List V3) (j : ℕ) (h : j + 1 ≤ ul.length) :
    hdV (truncateSimplex j ul) = hdV ul := by
  have h1 := trunc_init_len j ul h
  obtain ⟨yl, hyl⟩ := h1.1
  cases ul with
  | nil => exact absurd h (by simp [List.length_nil])
  | cons a t =>
    cases hs : truncateSimplex j (a :: t) with
    | nil =>
      rw [hs] at h1
      rw [List.length_nil] at h1
      exact absurd h1.2 (by omega)
    | cons b s =>
      rw [hs] at hyl
      injection hyl with e1 _
      simp only [hdV]
      exact e1.symm

/-- pack3.hl:1831 `TRUNCATE_TRUNCATE_SIMPLEX`. -/
theorem TRUNCATE_TRUNCATE_SIMPLEX (ul : List V3) (i j : ℕ) (hij : i ≤ j)
    (h : j + 1 ≤ ul.length) :
    truncateSimplex i (truncateSimplex j ul) = truncateSimplex i ul := by
  have hB := trunc_init_len j ul h
  have hlen : i + 1 ≤ (truncateSimplex j ul).length := by omega
  have hA := trunc_init_len i (truncateSimplex j ul) hlen
  have hC := trunc_init_len i ul (by omega)
  exact INITIAL_SUBLIST_UNIQUE (INITIAL_SUBLIST_TRANS hA.1 hB.1) hC.1 hA.2 hC.2

/-- pack3.hl:1856 `INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX`. -/
theorem INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX {xl yl : List V3} (h : initialSublist yl xl)
    (hpos : 1 ≤ yl.length) : yl = truncateSimplex (yl.length - 1) xl ∧ yl.length ≤ xl.length := by
  have hle := INITIAL_SUBLIST_LENGTH_LE h
  have h1 := trunc_init_len (yl.length - 1) xl (by omega)
  refine ⟨INITIAL_SUBLIST_UNIQUE h h1.1 (by omega) h1.2, INITIAL_SUBLIST_LENGTH_LE h⟩

/-- pack3.hl:1874 `LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST`. The truncated list is
the `dropLast`, so the original appends the last element back. -/
theorem LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST (ul : List V3) (h : 2 ≤ ul.length) :
    ul = truncateSimplex (ul.length - 2) ul ++ [elV ul (ul.length - 1)] := by
  have hne : ul ≠ [] := by rcases ul with _ | ⟨a, t⟩; simp at h; exact List.cons_ne_nil a t
  have hlast : elV ul (ul.length - 1) = ul.getLast hne := by
    cases ul with
    | nil => exact absurd h (by simp)
    | cons a t =>
      have hlen : (a :: t).length - 1 < (a :: t).length := by omega
      simp only [elV, List.getD_eq_getElem _ _ hlen, List.getLast_eq_getElem]
  rw [TRUNCATE_SIMPLEX_EQ_BUTLAST ul h, hlast, List.dropLast_append_getLast hne]

/-- pack3.hl:1913 `EL_TRUNCATE_SIMPLEX`. -/
theorem EL_TRUNCATE_SIMPLEX (ul : List V3) (k j : ℕ) (h : k + 1 ≤ ul.length)
    (hj : j ≤ k) : elV (truncateSimplex k ul) j = elV ul j := by
  have h1 := trunc_init_len k ul h
  obtain ⟨yl, hyl⟩ := h1.1
  have hlen : j < (truncateSimplex k ul).length := by omega
  have hlen2 : j < (truncateSimplex k ul ++ yl).length := by
    rw [List.length_append]
    omega
  have hget : elV (truncateSimplex k ul ++ yl) j = elV (truncateSimplex k ul) j := by
    simp only [elV, List.getD_eq_getElem _ (0 : V3) hlen2,
      List.getD_eq_getElem _ (0 : V3) hlen]
    rw [List.getElem_append (l₁ := truncateSimplex k ul) (l₂ := yl) (by omega),
      dif_pos hlen]
  have h2 : elV ul j = elV (truncateSimplex k ul ++ yl) j :=
    congrArg (fun w => elV w j) hyl
  rw [h2, hget]

/-- pack3.hl:1883 `TRUNCATE_SIMPLEX_ADD1`. -/
theorem TRUNCATE_SIMPLEX_ADD1 (ul : List V3) (k : ℕ) (h : k + 2 ≤ ul.length) :
    truncateSimplex (k + 1) ul =
      truncateSimplex k ul ++ [elV (truncateSimplex (k + 1) ul) (k + 1)] := by
  have hA1 : initialSublist (truncateSimplex k ul) ul :=
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).1 ⟨rfl, by omega⟩).1
  have hA2 : (truncateSimplex k ul).length = k + 1 := LENGTH_TRUNCATE_SIMPLEX k ul (by omega)
  have hB1 : initialSublist (truncateSimplex (k + 1) ul) ul :=
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k + 1) (truncateSimplex (k + 1) ul) ul).1
      ⟨rfl, by omega⟩).1
  have hB2 : (truncateSimplex (k + 1) ul).length = k + 2 :=
    LENGTH_TRUNCATE_SIMPLEX (k + 1) ul (by omega)
  obtain ⟨yl, hyl⟩ := hA1
  have hylen : ul.length = k + 1 + yl.length := by
    rw [hyl, List.length_append, hA2]
  have hy1 : 0 < yl.length := by omega
  rw [EL_TRUNCATE_SIMPLEX ul (k + 1) (k + 1) (by omega) (le_refl _)]
  rcases yl with _ | ⟨c, yl'⟩
  · have hL1 : ul.length = (truncateSimplex k ul).length := by
      conv => lhs; rw [hyl]
      rw [List.append_nil]
    have hle := INITIAL_SUBLIST_LENGTH_LE hB1
    rw [hL1, hA2] at hle
    omega
  · have hc : elV ul (k + 1) = c := by
      rw [hyl]
      simp only [elV, List.getD_append_right _ _ _ _ (le_of_eq hA2), hA2, Nat.sub_self,
        List.getD_cons_zero]
    have hR : initialSublist (truncateSimplex k ul ++ [elV ul (k + 1)]) ul := by
      rw [hc]
      refine ⟨yl', ?_⟩
      rw [List.append_assoc, List.cons_append, List.nil_append]
      exact hyl
    exact INITIAL_SUBLIST_UNIQUE hB1 hR hB2
      (by rw [List.length_append, List.length_singleton, hA2])

/-- pack3.hl:1928 `TRUNCATE_SIMPLEX_ADD1_ALT`. -/
theorem TRUNCATE_SIMPLEX_ADD1_ALT (ul : List V3) (k : ℕ) (h : k + 2 ≤ ul.length) :
    truncateSimplex (k + 1) ul = truncateSimplex k ul ++ [elV ul (k + 1)] := by
  have h1 := TRUNCATE_SIMPLEX_ADD1 ul k h
  rw [EL_TRUNCATE_SIMPLEX ul (k + 1) (k + 1) h (by omega)] at h1
  exact h1

/-! ## voronoi_set / voronoi_list (pack3.hl:1956-2158) -/

/-- pack3.hl:1956 `VORONOI_SET_SING`. -/
theorem VORONOI_SET_SING (V : Set V3) (u : V3) :
    voronoiSet V {u} = voronoiClosed V u := by
  ext x
  constructor
  · intro h t ht
    exact h (voronoiClosed V u) ⟨u, rfl, rfl⟩ t ht
  · intro h t ht
    obtain ⟨v, hv, hvt⟩ := ht
    rw [Set.mem_singleton_iff.1 hv] at hvt
    rw [← hvt]
    exact h

/-- pack3.hl:1961 `VORONOI_LIST_SING`. -/
theorem VORONOI_LIST_SING (V : Set V3) (u : V3) :
    voronoiList V [u] = voronoiClosed V u := by
  have hs : setOfList [u] = {u} := by simp [setOfList]
  rw [voronoiList, hs, VORONOI_SET_SING]

/-- pack3.hl:1966 `VORONOI_SET_2`. -/
theorem VORONOI_SET_2 (V : Set V3) (u v : V3) :
    voronoiSet V {u, v} = voronoiClosed V v ∩ voronoiClosed V u := by
  ext x
  constructor
  · intro h
    exact ⟨fun w hw => h _ ⟨v, Or.inr rfl, rfl⟩ w hw,
      fun w hw => h _ ⟨u, Or.inl rfl, rfl⟩ w hw⟩
  · rintro ⟨hv, hu⟩ t ht
    obtain ⟨w, hw, hwe⟩ := ht
    have hw2 : w = u ∨ w = v := by simpa using hw
    rcases hw2 with rfl | rfl
    · rw [← hwe]
      exact hu
    · rw [← hwe]
      exact hv

/-- pack3.hl:1971 `VORONOI_SET_2_BIS`. -/
theorem VORONOI_SET_2_BIS (V : Set V3) (u v : V3) (hu : u ∈ V) (hv : v ∈ V) :
    voronoiSet V {u, v} = voronoiClosed V v ∩ bis u v := by
  rw [VORONOI_SET_2]
  ext x
  simp only [voronoiClosed, bis, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, le_antisymm (h2 v hv) (h1 u hu)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun w hw => le_trans h2.le (h1 w hw)⟩

/-- pack3.hl:1979 `VORONOI_SET_2_BIS_LE`. -/
theorem VORONOI_SET_2_BIS_LE (V : Set V3) (u v : V3) (hu : u ∈ V) (hv : v ∈ V) :
    voronoiSet V {u, v} = voronoiClosed V v ∩ bisLe u v := by
  rw [VORONOI_SET_2]
  ext x
  simp only [voronoiClosed, bisLe, Set.mem_setOf_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 v hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun w hw => le_trans h2 (h1 w hw)⟩

/-- pack3.hl:1987 `VORONOI_LIST_BIS`. For a head `h` and tail `t`, the
`voronoi_list` is the cell of `h` cut by the bisectors against the tail
points (all in `V` by `hsub`). -/
theorem VORONOI_LIST_BIS (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) :
    voronoiList V ul = voronoiClosed V h ∩ ⋂₀ ((fun u : V3 => bis h u) '' setOfList t) := by
  subst hcons
  have hhV : h ∈ V := hsub (by simp [setOfList])
  have hset : setOfList (h :: t) = insert h (setOfList t) := by
    ext x; simp [setOfList]
  have h1 : voronoiList V (h :: t)
      = ⋂₀ {voronoiClosed V v | v ∈ insert h (setOfList t)} := by
    rw [voronoiList, voronoiSet, hset]
  have h2 : {voronoiClosed V v | v ∈ insert h (setOfList t)}
      = insert (voronoiClosed V h) {voronoiClosed V v | v ∈ setOfList t} := by
    congr 1
    ext T
    simp only [Set.mem_insert_iff]
    constructor
    · rintro ⟨v, hv | hv, rfl⟩
      · rw [hv]
        exact Or.inl rfl
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (rfl | ⟨v, hv, rfl⟩)
      · exact ⟨h, Set.mem_insert h (setOfList t), rfl⟩
      · exact ⟨v, Set.mem_insert_of_mem h hv, rfl⟩
  rw [h1, h2, Set.sInter_insert]
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    have hx' : ∀ w ∈ setOfList t, ∀ w' ∈ V, dist x w ≤ dist x w' := by
      intro w hw w' hw'
      have hzw : x ∈ voronoiClosed V w := hx2 _ ⟨w, hw, rfl⟩
      exact hzw w' hw'
    refine ⟨hx1, ?_⟩
    rw [Set.mem_sInter]
    intro T hT
    obtain ⟨u, hu, rfl⟩ := by simpa using hT
    exact le_antisymm (hx1 u (hsub (List.mem_cons_of_mem _ hu)))
      (hx' u hu h hhV)
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    rw [Set.mem_sInter]
    intro T hT
    obtain ⟨w, hw, rfl⟩ := by simpa using hT
    have hbw : x ∈ bis h w := hx2 (bis h w) ⟨w, hw, rfl⟩
    intro w' hw'
    rw [← hbw]
    exact hx1 w' hw'

/-- pack3.hl:2068 `LIST_SUBSET`. -/
theorem LIST_SUBSET (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) : h ∈ V ∧ setOfList t ⊆ V := by
  refine ⟨hsub ?_, fun u hu => hsub ?_⟩
  · rw [hcons]
    simp only [setOfList, List.mem_cons]
    exact Or.inl rfl
  · rw [hcons]
    simp only [setOfList, List.mem_cons]
    exact Or.inr hu

/-- pack3.hl:2080 `VORONOI_LIST_BIS_LE`. Same shape with the closed
half-spaces `bisLe u h`. -/
theorem VORONOI_LIST_BIS_LE (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) :
    voronoiList V ul = voronoiClosed V h ∩ ⋂₀ ((fun u : V3 => bisLe u h) '' setOfList t) := by
  subst hcons
  have hVh : h ∈ V := hsub (by simp [setOfList])
  ext x
  constructor
  · intro hx
    have h1 : x ∈ voronoiClosed V h :=
      hx (voronoiClosed V h) ⟨h, by simp [setOfList], rfl⟩
    have h2 : ∀ u ∈ setOfList t, dist x u ≤ dist x h := fun u hu =>
      hx (voronoiClosed V u) ⟨u, by
        simp only [setOfList, List.mem_cons]
        exact Or.inr hu, rfl⟩ h hVh
    exact ⟨h1, Set.mem_sInter.2 fun T hT => by
      obtain ⟨u, hu, rfl⟩ := hT
      exact h2 u hu⟩
  · rintro ⟨hcell, hu⟩
    have hu' : ∀ u ∈ setOfList t, x ∈ bisLe u h := fun u hmem =>
      Set.mem_sInter.1 hu (bisLe u h) ⟨u, hmem, rfl⟩
    intro T hT
    obtain ⟨v, hv, rfl⟩ := hT
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hcell
    · intro w hw
      have hv2 : dist x v ≤ dist x h := hu' v hv
      have hc : dist x h ≤ dist x w := hcell w hw
      exact le_trans hv2 hc

/-- pack3.hl:2099 `BOUNDED_VORONOI_LIST`. -/
theorem BOUNDED_VORONOI_LIST (V : Set V3) (k : ℕ) (ul : List V3) (hs : saturated V)
    (hbar : barV V k ul) : Bornology.IsBounded (voronoiList V ul) := by
  have hbl := hbar.1
  refine (Metric.isBounded_ball (x := hdV ul) (r := (2 : ℕ))).subset fun x hx => ?_
  have hmem := hx (voronoiClosed V (hdV ul)) ⟨hdV ul, HD_IN_SET_OF_LIST ul (by omega), rfl⟩
  exact Metric.mem_ball.2 (VORONOI_BALL2 V (hdV ul) hs hmem)

/-- pack3.hl:2115 `VORONOI_LIST_INTER_BIS`. Cutting by the bisector of `v ∈ V`
appends `v` to the list. -/
theorem VORONOI_LIST_INTER_BIS (V : Set V3) (ul : List V3) (v : V3) (h : V3) (t : List V3)
    (hsub : setOfList ul ⊆ V) (hv : v ∈ V) (hcons : ul = h :: t) :
    voronoiList V ul ∩ bis h v = voronoiList V (ul ++ [v]) := by
  subst hcons
  have hVh : h ∈ V := hsub (by simp [setOfList])
  ext x
  simp only [Set.mem_inter_iff, bis, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxl, hbis⟩
    intro T hT
    obtain ⟨w, hw, rfl⟩ := hT
    intro z hz
    have hw2 : w ∈ (h :: (t ++ [v]) : List V3) := hw
    rcases List.mem_cons.1 hw2 with heq | hwt
    · rw [heq]
      have hm : h ∈ setOfList (h :: t) := by simp [setOfList]
      exact hxl (voronoiClosed V h) ⟨h, hm, rfl⟩ z hz
    · rcases List.mem_append.1 hwt with hw' | heq2
      · have hm : w ∈ setOfList (h :: t) := by
          simp only [setOfList, List.mem_cons]
          exact Or.inr hw'
        exact hxl (voronoiClosed V w) ⟨w, hm, rfl⟩ z hz
      · rw [List.mem_singleton.1 heq2, ← hbis]
        have hm : h ∈ setOfList (h :: t) := by simp [setOfList]
        exact hxl (voronoiClosed V h) ⟨h, hm, rfl⟩ z hz
  · rintro hxm
    refine ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨w, hw, rfl⟩ := hT
      intro z hz
      have hw2 : w ∈ (h :: t : List V3) := hw
      rcases List.mem_cons.1 hw2 with heq | hw'
      · rw [heq]
        have hm : h ∈ setOfList (h :: (t ++ [v])) := by
          simp only [setOfList, List.mem_cons]
          exact Or.inl rfl
        exact hxm (voronoiClosed V h) ⟨h, hm, rfl⟩ z hz
      · have hm : w ∈ setOfList (h :: (t ++ [v])) := by
          simp only [setOfList, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl hw')
        exact hxm (voronoiClosed V w) ⟨w, hm, rfl⟩ z hz
    · have hm1 : h ∈ setOfList (h :: (t ++ [v])) := by
        simp only [setOfList, List.mem_cons]
        exact Or.inl rfl
      have hm2 : v ∈ setOfList (h :: (t ++ [v])) := by
        simp only [setOfList, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Or.inl rfl))
      have h1 : dist x h ≤ dist x v := hxm (voronoiClosed V h) ⟨h, hm1, rfl⟩ v hv
      have h2 : dist x v ≤ dist x h := hxm (voronoiClosed V v) ⟨v, hm2, rfl⟩ h hVh
      exact le_antisymm h1 h2

/-- pack3.hl:2145 `SUPSET_INTER`. -/
theorem SUPSET_INTER (s t u : Set V3) (h1 : s ⊆ t) (h2 : s = u) : u = t ∩ u := by
  subst h2
  rw [Set.inter_comm]
  exact (Set.inter_eq_self_of_subset_left h1).symm

/-- pack3.hl:2148 `INTER_AFFINE_HULL`. -/
theorem INTER_AFFINE_HULL (s : Set V3) :
    s = ((affineSpan ℝ s : Set V3) ∩ s) := by
  exact (Set.inter_eq_self_of_subset_right (subset_affineSpan ℝ s)).symm

/-! ## Canonical forms, polytope results (pack3.hl:2156-2420) -/

/-- Common core of `MINIMAL_INTERS_EXISTS` / `MINIMAL_INTER_INTERS_EXISTS`
(pack3.hl:2211/2235): among the admissible subfamilies `g ⊆ f` (nonempty
since `f` itself qualifies) pick one of minimal cardinality (`Nat.card`);
any proper subfamily then strictly grows `t ∩ ⋂₀ g`, else it would be an
even smaller admissible family. -/
private theorem p5_minimal_inters_aux {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' := by
  classical
  set A : Set (Set (Set α)) := {g : Set (Set α) | g ⊆ f ∧ s = t ∩ ⋂₀ g} with hAdef
  have hAfin : A.Finite := hf.powerset.subset (fun g hg => hg.1)
  have hAne : A.Nonempty := ⟨f, le_refl _, hs⟩
  obtain ⟨g, hgA, hmin⟩ := Set.exists_min_image A (fun g => Nat.card ↥g) hAfin hAne
  refine ⟨g, hgA.1, hgA.2, ?_⟩
  intro g' hg'
  have hsub : s ⊆ t ∩ ⋂₀ g' := by
    rw [hgA.2]
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1, fun T hT => hx2 T (hg'.1 hT)⟩
  refine Set.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
  intro heq
  have hg'A : g' ∈ A := ⟨hg'.1.trans hgA.1, heq⟩
  have hgfin : g.Finite := hf.subset hgA.1
  have hlt : Nat.card ↥g' < Nat.card ↥g := hgfin.card_lt_card hg'
  exact absurd (hmin g' hg'A) (not_le.2 hlt)

/-- pack3.hl:2207 `lemma1` (`HAS_SIZE n` encoded as `Finite ∧ Nat.card = n`). -/
theorem lemma1 {α : Type*} {f : Set α} (P : Set α → Prop) (hf : f.Finite) (hP : P f) :
    ∃ (n : ℕ) (g : Set α), g ⊆ f ∧ g.Finite ∧ Nat.card ↥g = n ∧ P g :=
  ⟨Nat.card ↥f, f, le_refl _, hf, rfl, hP⟩

/-- pack3.hl:2211 `MINIMAL_INTERS_EXISTS`. Pick an admissible subfamily of
minimal cardinality; any proper subfamily then strictly grows the
intersection (else it would contradict minimality). -/
theorem MINIMAL_INTERS_EXISTS {α : Type*} (s : Set α) (f : Set (Set α)) (hf : f.Finite)
    (hs : s = ⋂₀ f) : ∃ g ⊆ f, s = ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ ⋂₀ g' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := p5_minimal_inters_aux s univ f hf (by rw [Set.univ_inter]; exact hs)
  refine ⟨g, hg1, by rwa [Set.univ_inter] at hg2, ?_⟩
  intro g' hg'
  have := hg3 g' hg'
  rwa [Set.univ_inter] at this

/-- pack3.hl:2235 `MINIMAL_INTER_INTERS_EXISTS`. Same extremal-subfamily
argument for `t ∩ ⋂₀ f` presentations. -/
theorem MINIMAL_INTER_INTERS_EXISTS {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' :=
  p5_minimal_inters_aux s t f hf hs

/-- pack3.hl:2260 `VORONOI_LIST_CANONICAL`. The `univ`-deleted almost-canonical
family (`VORONOI_LIST_BIS_LE` + the finite bisector representation
`VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE`, with `INTERS_UNIV` folding the
`affineSpan` factor in via `INTER_AFFINE_HULL`), then minimized by
`MINIMAL_INTER_INTERS_EXISTS`. -/
theorem VORONOI_LIST_CANONICAL (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hV : Packing V) (hs : saturated V) (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = ((affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K) ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v)) ∧
      (∀ K' ⊂ K, voronoiList V ul ⊂ ((affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K')) := by
  subst hcons
  obtain ⟨hVh, hsubt⟩ := LIST_SUBSET V (h :: t) h t hsub rfl
  obtain ⟨W, hWV, hvW, hWfin, hWeq⟩ :=
    VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hV hs hVh
  have huniv : ∀ z : V3, bisLe z z = (Set.univ : Set V3) := fun z => by ext y; simp [bisLe]
  set K₀ : Set (Set V3) := (fun u : V3 => bisLe h u) '' W ∪ (fun u : V3 => bisLe u h) '' setOfList t
    with hK₀def
  have hK₀fin : K₀.Finite := (hWfin.image _).union ((List.finite_toSet t).image _)
  have heq₀ : voronoiList V (h :: t) = ⋂₀ K₀ := by
    rw [VORONOI_LIST_BIS_LE V (h :: t) h t hsub rfl, hWeq, ← INTERS_INTER_INTERS]
  have hmem₀ : ∀ a ∈ K₀ \ {(Set.univ : Set V3)},
      ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v) := by
    intro a ha
    obtain ⟨haK, haU⟩ := ha
    rcases haK with hmem | hmem
    · obtain ⟨u, huW, rfl⟩ := hmem
      refine ⟨u, hWV huW, ?_, Or.inr rfl⟩
      intro h0
      apply haU
      show bisLe h u ∈ {(Set.univ : Set V3)}
      rw [h0, huniv h]
      exact rfl
    · obtain ⟨u, hu, rfl⟩ := hmem
      refine ⟨u, hsubt hu, ?_, Or.inl rfl⟩
      intro h0
      apply haU
      show bisLe u h ∈ {(Set.univ : Set V3)}
      rw [h0, huniv h]
      exact rfl
  have heqK : voronoiList V (h :: t) =
      ((affineSpan ℝ (voronoiList V (h :: t)) : Set V3) ∩ ⋂₀ (K₀ \ {(Set.univ : Set V3)})) := by
    have hstep : ⋂₀ (K₀ \ {(Set.univ : Set V3)}) = ⋂₀ K₀ := (INTERS_UNIV K₀).symm
    rw [hstep, ← heq₀]
    exact INTER_AFFINE_HULL _
  have hKfin : (K₀ \ {(Set.univ : Set V3)}).Finite := hK₀fin.subset Set.diff_subset
  obtain ⟨g, hg₀, hgeq, hgmin⟩ := MINIMAL_INTER_INTERS_EXISTS
    (voronoiList V (h :: t)) ((affineSpan ℝ (voronoiList V (h :: t)) : Set V3))
    (K₀ \ {(Set.univ : Set V3)}) hKfin heqK
  refine ⟨g, hKfin.subset hg₀, hgeq, ?_, hgmin⟩
  intro a ha
  exact hmem₀ a (hg₀ ha)

/-- pack3.hl:2297 `POLYHEDRON_VORONOI_LIST`. Empty list: `voronoi_list` of
`[]` is `⋂₀ ∅ = univ. Cons list: the head cell (a polyhedron by
`VORONOI_POLYHEDRON`) cut by finitely many `bisLe` half-spaces. -/
theorem POLYHEDRON_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : setOfList ul ⊆ V) : polyhedron (voronoiList V ul) := by
  rcases ul with _ | ⟨h, t⟩
  · have h0 : voronoiList V [] = (Set.univ : Set V3) := by
      rw [voronoiList, voronoiSet]
      have h1 : setOfList ([] : List V3) = (∅ : Set V3) := by ext x; simp [setOfList]
      rw [h1]
      simp
    rw [h0]
    exact POLYHEDRON_UNIV
  · obtain ⟨hVh, hsubt⟩ := LIST_SUBSET V (h :: t) h t hsub rfl
    rw [VORONOI_LIST_BIS_LE V (h :: t) h t hsub rfl]
    refine POLYHEDRON_INTER (VORONOI_POLYHEDRON V h hV hs hVh) ?_
    refine POLYHEDRON_INTERS ((List.finite_toSet t).image fun u : V3 => bisLe u h) ?_
    rintro T ⟨u, hu, rfl⟩
    exact p5_polyhedron_bisLe u h

/-! ### polytope kit: compact polyhedra are polytopes (pack3.hl:2341背后的通用件)

NEEDS (通用正本): 仓库尚无 `POLYTOPE_EQ_BOUNDED_POLYHEDRON`（bounded 多面体 =
polytope；HOL polytope.ml:531，经 Krein–Milman / 极点有限性）。本波以私件
`p5_polytope_of_compact_polyhedron`（对 `affDim` 的强归纳 + 面/棱维数递降 +
`p5_mem_hull_insert_facet` 射线极大点）补位；Polytope.lean 立通用件后整体替换。
`p5_sSup_mem_closed` / `p5_mem_hull_insert_facet` 为 PA6 私件链复制（同 PA2
p2g kit），PA6 正本落地后同样机械替换。 -/

/-- 非空集合的 `affDim ≥ 0`（`affDim = -1 ↔ s = ∅` 的另一半）。 -/
private theorem p5_affDim_of_nonempty {s : Set V3} (hs : s ≠ ∅) : 0 ≤ affDim s := by
  by_cases h0 : s = ∅
  · exact absurd h0 hs
  · rw [affDim, if_neg h0]
    exact Nat.cast_nonneg _

/-- 非空有上界闭集的上确界属于该集（PA6 私件 `p6_sSup_mem_closed` 链复制）。 -/
private theorem p5_sSup_mem_closed (I : Set ℝ) (hne : I.Nonempty) (hbdd : BddAbove I)
    (hcl : IsClosed I) : sSup I ∈ I := by
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (sSup I) (by
    simpa using hnot)
  have hbound : ∀ x ∈ I, x ≤ sSup I - ε := by
    intro x hx
    have hxle : x ≤ sSup I := le_csSup hbdd hx
    have hlt : x < sSup I := by
      rcases eq_or_lt_of_le hxle with he | hl
      · exact absurd (he ▸ hx) hnot
      · exact hl
    have hballmem : x ∉ Metric.ball (sSup I) ε := fun hm => hball hm hx
    have hdist : ε ≤ dist x (sSup I) :=
      le_of_not_gt fun hlt' => hballmem (Metric.mem_ball.2 hlt')
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist
    linarith
  have hsup := csSup_le hne hbound
  linarith

/-- 边界点引理（PA6 私件 `p6_mem_hull_insert_facet`，HOL Rogers.hl:694 背后）：
紧多面体的点在 `p0` 与某个面的壳的并里（或是 `p0` 本身）。 -/
private theorem p5_mem_hull_insert_facet (s : Set V3) (p0 v : V3)
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) :
    v = p0 ∨ ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  classical
  by_cases hv0 : v = p0
  · exact Or.inl hv0
  · right
    have hdnz : v - p0 ≠ 0 := sub_ne_zero.2 hv0
    have hnormpos : (0 : ℝ) < ‖v - p0‖ := norm_pos_iff.2 hdnz
    have hcont : Continuous fun t : ℝ => p0 + t • (v - p0) := by fun_prop
    have hIcl : IsClosed {t : ℝ | p0 + t • (v - p0) ∈ s} :=
      (IsCompact.isClosed hcomp).preimage hcont
    have hone : (1 : ℝ) ∈ {t : ℝ | p0 + t • (v - p0) ∈ s} := by
      simp only [Set.mem_setOf_eq, one_smul, add_sub_cancel]
      exact hv
    have hzero : (0 : ℝ) ∈ {t : ℝ | p0 + t • (v - p0) ∈ s} := by
      simp only [Set.mem_setOf_eq, zero_smul, add_zero]
      exact hp0
    have hbdd : BddAbove {t : ℝ | p0 + t • (v - p0) ∈ s} := by
      obtain ⟨C, hC⟩ := IsCompact.exists_isMaxOn hcomp ⟨p0, hp0⟩
        (f := fun x : V3 => ‖x‖) (by fun_prop)
      refine ⟨(2 * ‖C‖) / ‖v - p0‖, ?_⟩
      intro t ht
      have hC0 : ‖p0‖ ≤ ‖C‖ := hC.2 hp0
      have h1 : ‖t • (v - p0)‖ ≤ ‖C‖ + ‖p0‖ := by
        have h2 : ‖t • (v - p0)‖ = ‖(p0 + t • (v - p0)) - p0‖ := by
          rw [add_sub_cancel_left]
        rw [h2]
        calc ‖(p0 + t • (v - p0)) - p0‖ ≤ ‖p0 + t • (v - p0)‖ + ‖p0‖ := norm_sub_le _ _
          _ ≤ ‖C‖ + ‖p0‖ := by
              exact add_le_add (hC.2 ht) (le_refl _)
      have h3 : |t| * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
        rw [norm_smul, Real.norm_eq_abs] at h1
        exact h1
      have h4 : t * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
        rcases abs_choice t with hc | hc
        · rw [← hc]
          exact h3
        · have ht0 : t ≤ 0 := by
            have habs : 0 ≤ |t| := abs_nonneg t
            linarith
          have hd0 : 0 ≤ ‖v - p0‖ := norm_nonneg _
          have hS0 : 0 ≤ ‖C‖ + ‖p0‖ := by
            have h1' : 0 ≤ ‖C‖ := norm_nonneg _
            have h2' : 0 ≤ ‖p0‖ := norm_nonneg _
            linarith
          nlinarith
      exact (le_div_iff₀ hnormpos).2 (by linarith)
    set T := sSup {t : ℝ | p0 + t • (v - p0) ∈ s} with hTdef
    have hTmem : p0 + T • (v - p0) ∈ s :=
      hTdef ▸ p5_sSup_mem_closed _ ⟨0, hzero⟩ hbdd hIcl
    have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd hone
    -- the farthest point of the polytope on the ray is not in the relative interior
    have haff : ∀ r : ℝ, p0 + r • (v - p0) ∈ (affineSpan ℝ s : Set V3) := by
      intro r
      have hA0 : p0 ∈ (affineSpan ℝ s : Set V3) := subset_affineSpan ℝ s hp0
      have hdir : (v - p0 : V3) ∈ (affineSpan ℝ s).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hv hp0
      have hv2 := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ r hdir) hA0
      rw [vadd_eq_add, add_comm] at hv2
      exact hv2
    have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := by
      intro hm
      obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
      have hpos : 0 < ε / (2 * ‖v - p0‖) := by
        apply div_pos hε
        linarith
      have hd : dist (p0 + (T + ε / (2 * ‖v - p0‖)) • (v - p0))
          (p0 + T • (v - p0)) < ε := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        field_simp
        linarith
      have hmem : (T + ε / (2 * ‖v - p0‖)) ∈
          {t : ℝ | p0 + t • (v - p0) ∈ s} :=
        Set.mem_setOf.2 (hball ⟨hd, haff _⟩)
      have hle := le_csSup hbdd hmem
      linarith
    rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
    have hU : p0 + T • (v - p0) ∈ ⋃₀ {f : Set V3 | FacetOf f s} := by
      by_contra hcon
      exact hwint ((Set.mem_sdiff _).2 ⟨hTmem, hcon⟩)
    obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.1 hU
    refine ⟨f, hf, ?_⟩
    have hTpos : (0 : ℝ) < T := by linarith
    have hseg : v ∈ convexHull ℝ {p0, p0 + T • (v - p0)} := by
      rw [convexHull_pair, segment_eq_image' ℝ p0 (p0 + T • (v - p0))]
      have hθ1 : (0:ℝ) ≤ 1 / T := div_nonneg (by norm_num) hTpos.le
      have hθ2 : 1 / T ≤ 1 := (div_le_one hTpos).2 hT1
      refine ⟨1 / T, ⟨hθ1, hθ2⟩, ?_⟩
      show p0 + (1 / T) • ((p0 + T • (v - p0)) - p0) = v
      rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hTpos),
        one_smul, add_sub_cancel]
    refine convexHull_mono ?_ hseg
    intro z hz
    rcases Set.mem_insert_iff.1 hz with hz | hz
    · subst hz
      exact Set.mem_insert z f
    · subst hz
      exact Set.mem_insert_of_mem _ hwf

/-- `hull (A ∪ hull B) = hull (A ∪ B)`（PA6 私件 `p6_convexHull_union_hull` 链复制）。 -/
private theorem p5_convexHull_union_hull (A B : Set V3) :
    convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) := by
  refine subset_antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_convexHull ℝ (A ∪ B))
    intro x hx
    rcases hx with hx | hx
    · exact subset_convexHull ℝ (A ∪ B) (Set.mem_union_left _ hx)
    · exact convexHull_min
        (fun y hy => subset_convexHull ℝ (A ∪ B) (Set.mem_union_right _ hy))
        (convex_convexHull ℝ (A ∪ B)) hx
  · refine convexHull_mono ?_
    intro y hy
    rcases hy with hy | hy
    · exact Set.mem_union_left _ hy
    · exact Set.mem_union_right _ (subset_convexHull ℝ B hy)

/-- 紧多面体是多胞形：对 `affDim` 的强归纳。基例为单点；归纳步用
`p5_mem_hull_insert_facet` 把每个点压进 `p₀` 与某张面的壳，面是低一维的
紧多面体（`FACE_OF_POLYHEDRON_POLYHEDRON` + 闭有界），面的壳由归纳有限。 -/
private theorem p5_polytope_of_compact_polyhedron_aux :
    ∀ (d : ℕ) (s : Set V3), polyhedron s → _root_.IsCompact s → affDim s ≤ (d : ℤ) →
      polytope s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hsp hcomp hle
    classical
    by_cases hs0 : s = ∅
    · rw [hs0]
      exact ⟨∅, Set.finite_empty, by rw [convexHull_empty]⟩
    obtain ⟨p₀, hp₀s⟩ := Set.nonempty_iff_ne_empty.2 hs0
    have hconv : Convex ℝ s := POLYHEDRON_IMP_CONVEX hsp
    by_cases hsingle : ∀ v ∈ s, v = p₀
    · refine ⟨{p₀}, Set.finite_singleton _, ?_⟩
      rw [convexHull_singleton]
      exact (Set.eq_singleton_iff_unique_mem.2 ⟨hp₀s, hsingle⟩).symm
    · have hfacetsfin : {f : Set V3 | FacetOf f s}.Finite :=
        Set.Finite.subset (FINITE_POLYHEDRON_FACES hsp) fun f hf => hf.1
      have hfacpoly : ∀ f ∈ {f : Set V3 | FacetOf f s}, polytope f := by
        intro f hf
        have hfne : f ≠ ∅ := hf.2.1
        have hfp : polyhedron f := FACE_OF_POLYHEDRON_POLYHEDRON hsp hf.1
        have hfc : _root_.IsCompact f :=
          Metric.isCompact_of_isClosed_isBounded (POLYHEDRON_IMP_CLOSED hfp)
            (hcomp.isBounded.subset hf.1.1)
        have hf0 : 0 ≤ affDim f := p5_affDim_of_nonempty hfne
        have hfd : affDim f = affDim s - 1 := hf.2.2
        have hfl : affDim f ≤ ((d - 1 : ℕ) : ℤ) := by
          have h3 : affDim s ≤ (d : ℤ) := hle
          omega
        exact ih (d - 1) (by omega) f hfp hfc hfl
      obtain ⟨Gfam, hG1, hG2⟩ : ∃ Gfam : Set V3 → Set V3,
          (∀ f : Set V3, f ∈ {f : Set V3 | FacetOf f s} → (Gfam f).Finite) ∧
          (∀ f : Set V3, f ∈ {f : Set V3 | FacetOf f s} → convexHull ℝ (Gfam f) = f) := by
        refine ⟨fun f => if hf : f ∈ {f : Set V3 | FacetOf f s} then (hfacpoly f hf).choose
          else ∅, ?_, ?_⟩
        · intro f hf
          show (if hf : f ∈ {f : Set V3 | FacetOf f s} then (hfacpoly f hf).choose else ∅).Finite
          rw [dif_pos hf]
          exact (hfacpoly f hf).choose_spec.1
        · intro f hf
          show (convexHull ℝ (if hf : f ∈ {f : Set V3 | FacetOf f s} then (hfacpoly f hf).choose
            else ∅) = f)
          rw [dif_pos hf]
          exact (hfacpoly f hf).choose_spec.2
      set Fam : Set (Set V3) := Gfam '' {f : Set V3 | FacetOf f s} with hFamdef
      have hFamfin : Fam.Finite := hfacetsfin.image Gfam
      have hFamsubfin : ∀ T ∈ Fam, T.Finite := by
        rintro T ⟨f, hf, rfl⟩
        exact hG1 f hf
      have hGfin : (insert p₀ (⋃₀ Fam)).Finite :=
        Set.Finite.insert p₀ (hFamfin.sUnion hFamsubfin)
      refine ⟨insert p₀ (⋃₀ Fam), hGfin, ?_⟩
      refine subset_antisymm (convexHull_min ?_ hconv) ?_
      · intro z hz
        rcases Set.mem_insert_iff.1 hz with rfl | hz
        · exact hp₀s
        · obtain ⟨T, ⟨f, hf, rfl⟩, hzT⟩ := Set.mem_sUnion.1 hz
          have hz2 : z ∈ convexHull ℝ (Gfam f) := subset_convexHull ℝ (Gfam f) hzT
          rw [hG2 f hf] at hz2
          exact hf.1.1 hz2
      · intro v hv
        by_cases hv0 : v = p₀
        · rw [hv0]
          exact subset_convexHull ℝ _ (Set.mem_insert p₀ _)
        · obtain ⟨f, hf, hvf⟩ :=
            (p5_mem_hull_insert_facet s p₀ v hsp hcomp hp₀s hv).resolve_left hv0
          have hfF : convexHull ℝ (insert p₀ f) =
              convexHull ℝ (insert p₀ (Gfam f)) := by
            conv_lhs => rw [← hG2 f hf]
            rw [Set.insert_eq, p5_convexHull_union_hull, ← Set.insert_eq]
          refine convexHull_mono ?_ (hfF ▸ hvf)
          intro z hz
          rcases Set.mem_insert_iff.1 hz with rfl | hz
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (Set.mem_sUnion.2 ⟨Gfam f, ⟨f, hf, rfl⟩, hz⟩)

/-- 紧多面体是多胞形。 -/
private theorem p5_polytope_of_compact_polyhedron {s : Set V3} (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) : polytope s := by
  by_cases hs0 : s = ∅
  · rw [hs0]
    exact ⟨∅, Set.finite_empty, by rw [convexHull_empty]⟩
  · have hd0 : 0 ≤ affDim s := p5_affDim_of_nonempty hs0
    have hdm : affDim s = ((affDim s).toNat : ℤ) := (Int.toNat_of_nonneg hd0).symm
    exact p5_polytope_of_compact_polyhedron_aux (affDim s).toNat s hsp hcomp (le_of_eq hdm)

/-- `closed (voronoi_list V ul)` 的提前副本：`CLOSED_VORONOI_LIST` 在本文件
更靠后（pack3.hl:2370），`POLYTOPE_VORONOI_LIST` 需要先行使用。
NEEDS: 合并波删除本私件、把 `CLOSED_VORONOI_LIST` 上移。 -/
private theorem p5_isClosed_voronoiList (V : Set V3) (ul : List V3) :
    IsClosed (voronoiList V ul) := by
  rw [voronoiList, voronoiSet]
  refine isClosed_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact CLOSED_VORONOI_CLOSED V w

/-- `BOUNDED_VORONOI_LIST` 的无 `barV` 变体（只需 `1 ≤ LENGTH ul`；
`BOUNDED_VORONOI_LIST` 上方已冻结为 `barV` 形状，不能改假设）。
NEEDS: 合并波可改为给 `BOUNDED_VORONOI_LIST` 加泛化私件。 -/
private theorem p5_bounded_voronoiList_of_len (V : Set V3) (ul : List V3) (hs : saturated V)
    (hlen : 1 ≤ ul.length) : Bornology.IsBounded (voronoiList V ul) := by
  refine (Metric.isBounded_ball (x := hdV ul) (r := (2 : ℕ))).subset fun x hx => ?_
  have hmem := hx (voronoiClosed V (hdV ul)) ⟨hdV ul, HD_IN_SET_OF_LIST ul hlen, rfl⟩
  exact Metric.mem_ball.2 (VORONOI_BALL2 V (hdV ul) hs hmem)

/-- pack3.hl:2341 `POLYTOPE_VORONOI_LIST`. Bounded (cell inside the head's
compact Voronoi ball) + polyhedron (`POLYHEDRON_VORONOI_LIST`) gives a
polytope. -/
theorem POLYTOPE_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : setOfList ul ⊆ V) (hne : ul ≠ []) :
    polytope (voronoiList V ul) := by
  obtain ⟨h, t, hcons⟩ := LENGTH_IMP_CONS ul (by
    cases ul with
    | nil => exact absurd rfl hne
    | cons a t => simp)
  subst hcons
  have hVh : h ∈ V := hsub (by simp [setOfList])
  have hsp : polyhedron (voronoiList V (h :: t)) :=
    POLYHEDRON_VORONOI_LIST V (h :: t) hV hs hsub
  have hcl : IsClosed (voronoiList V (h :: t)) := p5_isClosed_voronoiList V (h :: t)
  have hbdd : Bornology.IsBounded (voronoiList V (h :: t)) :=
    p5_bounded_voronoiList_of_len V (h :: t) hs (by simp)
  have hcomp : _root_.IsCompact (voronoiList V (h :: t)) :=
    Metric.isCompact_of_isClosed_isBounded hcl hbdd
  exact p5_polytope_of_compact_polyhedron hsp hcomp

/-- pack3.hl:2355 `POLYTOPE_VORONOI_LIST_BARV`. -/
theorem POLYTOPE_VORONOI_LIST_BARV (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hs : saturated V) (hbar : barV V k ul) : polytope (voronoiList V ul) := by
  have hbl := hbar.1
  exact POLYTOPE_VORONOI_LIST V ul hV hs (BARV_SUBSET V k ul hbar) (by
    intro h0
    simp [h0] at hbl)

/-- pack3.hl:2370 `CLOSED_VORONOI_LIST`. -/
theorem CLOSED_VORONOI_LIST (V : Set V3) (ul : List V3) : IsClosed (voronoiList V ul) := by
  rw [voronoiList, voronoiSet]
  refine isClosed_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact CLOSED_VORONOI_CLOSED V w

/-- pack3.hl:2380 `CONVEX_VORONOI_LIST`. -/
theorem CONVEX_VORONOI_LIST (V : Set V3) (ul : List V3) : Convex ℝ (voronoiList V ul) := by
  rw [voronoiList, voronoiSet]
  refine convex_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact CONVEX_VORONOI_CLOSED V w

/-- pack3.hl:2391 `AFF_DIM_VORONOI_LIST`. -/
theorem AFF_DIM_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ) (hbar : barV V k ul) :
    affDim (voronoiList V ul) = 3 - k := by
  have h1 := hbar.1
  have h3 := (hbar.2 ul ⟨INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.2
  omega

/-- pack3.hl:2399 `VORONOI_LIST_SUBSET_VORONOI_CLOSED`. -/
theorem VORONOI_LIST_SUBSET_VORONOI_CLOSED (V : Set V3) (vl : List V3) (h : 1 ≤ vl.length) :
    voronoiList V vl ⊆ voronoiClosed V (hdV vl) := by
  intro x hx
  exact hx _ ⟨hdV vl, HD_IN_SET_OF_LIST vl h, rfl⟩

/-! ## omega_list (pack3.hl:2423-2529) -/

/-- pack3.hl:2423 `OMEGA_LIST_N_LEMMA`. `omega_list_n` only reads the first
`k + 1` entries of the list: induction on `k`, using the truncation algebra
`TRUNCATE_TRUNCATE_SIMPLEX` and `HD_TRUNCATE_SIMPLEX`. -/
theorem OMEGA_LIST_N_LEMMA (V : Set V3) (ul : List V3) (k i : ℕ)
    (h : k + i + 1 ≤ ul.length) :
    omegaListN V ul k = omegaListN V (truncateSimplex (k + i) ul) k := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.zero_add]
    exact (HD_TRUNCATE_SIMPLEX ul i (by omega)).symm
  | succ k ih =>
    have h' : k + (i + 1) + 1 ≤ ul.length := by omega
    have h2 := ih (i + 1) h'
    have hshift : k + (i + 1) = k + 1 + i := by omega
    rw [hshift] at h2
    have htt := TRUNCATE_TRUNCATE_SIMPLEX ul (k + 1) (k + 1 + i) (by omega) (by omega)
    show closestPoint (voronoiList V (truncateSimplex (k + 1) ul)) (omegaListN V ul k) =
      closestPoint (voronoiList V (truncateSimplex (k + 1) (truncateSimplex (k + 1 + i) ul)))
        (omegaListN V (truncateSimplex (k + 1 + i) ul) k)
    rw [htt, h2]
/-- pack3.hl:2441 `OMEGA_LIST_LEMMA`. -/
theorem OMEGA_LIST_LEMMA (V : Set V3) (ul : List V3) (k : ℕ) (h : k + 1 ≤ ul.length) :
    omegaList V (truncateSimplex k ul) = omegaListN V ul k := by
  have hlen : (truncateSimplex k ul).length = k + 1 := LENGTH_TRUNCATE_SIMPLEX k ul h
  have h1 : omegaList V (truncateSimplex k ul)
      = omegaListN V (truncateSimplex k ul) ((truncateSimplex k ul).length - 1) := rfl
  rw [h1, hlen]
  have h2 := OMEGA_LIST_N_LEMMA V ul k 0 (by omega)
  simpa using h2.symm
/-- pack3.hl:2451 `BARV_IMP_VORONOI_LIST_NOT_EMPTY`. The `voronoi_nondg`
clause of `barV` gives `affDim (voronoi_list) = 3 - k ≥ 0`; the empty set has
dimension `-1`, so the list cell is nonempty. -/
theorem BARV_IMP_VORONOI_LIST_NOT_EMPTY (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : voronoiList V ul ≠ ∅ := by
  intro hc
  have hdim := AFF_DIM_VORONOI_LIST V ul k hbar
  rw [hc, affDim_empty] at hdim
  have hkle := BARV_IMP_K_LE_3 V ul k hbar
  omega
/-- pack3.hl:2472 `OMEGA_LIST_N_IN_VORONOI_LIST`. The successive
closest-point projections stay in the truncated cells: level 0 is the head
(`CENTER_IN_VORONOI_CELL`); the step uses the Hilbert-projection existence
theorem (`exists_norm_eq_iInf_of_complete_convex`) on the nonempty closed
convex cell (`BARV_IMP_VORONOI_LIST_NOT_EMPTY`, `CLOSED_VORONOI_LIST`,
`CONVEX_VORONOI_LIST`), then unfolds `closestPoint` by `epsilon_spec`. -/
theorem OMEGA_LIST_N_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k i : ℕ)
    (hbar : barV V k ul) (hi : i ≤ k) :
    omegaListN V ul i ∈ voronoiList V (truncateSimplex i ul) := by
  have hbl : ul.length = k + 1 := hbar.1
  have hne : ∀ j : ℕ, j ≤ k → (voronoiList V (truncateSimplex j ul)).Nonempty := by
    intro j hj
    exact Set.nonempty_iff_ne_empty.mpr
      (BARV_IMP_VORONOI_LIST_NOT_EMPTY V (truncateSimplex j ul) j
        (TRUNCATE_SIMPLEX_BARV V j k ul hbar hj))
  induction i with
  | zero =>
    rw [show omegaListN V ul 0 = hdV ul from rfl, TRUNCATE_0_EQ_HEAD ul (by omega),
      VORONOI_LIST_SING]
    exact (CENTER_IN_VORONOI_CELL V (hdV ul)).1
  | succ n ih =>
    show closestPoint (voronoiList V (truncateSimplex (n + 1) ul))
      (omegaListN V ul n) ∈ voronoiList V (truncateSimplex (n + 1) ul)
    have hKne := hne (n + 1) (by omega)
    have hKconv : Convex ℝ (voronoiList V (truncateSimplex (n + 1) ul)) :=
      CONVEX_VORONOI_LIST V (truncateSimplex (n + 1) ul)
    have hKcomp : IsComplete (voronoiList V (truncateSimplex (n + 1) ul)) :=
      (CLOSED_VORONOI_LIST V (truncateSimplex (n + 1) ul)).isComplete
    obtain ⟨y, hyK, hynorm⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv
      (omegaListN V ul n)
    -- bound-variable 形状调 ciInf_le（Mathlib Projection 文件 δ_le 同法；对
    -- 构造项 `⟨z, hz⟩` 直接展开会触发 isDefEq 死循环）
    have hstep : ∀ w : ↥(voronoiList V (truncateSimplex (n + 1) ul)),
        ‖omegaListN V ul n - y‖ ≤ ‖omegaListN V ul n - ↑w‖ := by
      intro w
      rw [hynorm]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun v => norm_nonneg _⟩ w
    have hmin : ∀ z ∈ voronoiList V (truncateSimplex (n + 1) ul),
        dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z := by
      intro z hz
      rw [dist_eq_norm, dist_eq_norm]
      exact hstep ⟨z, hz⟩
    exact (Classical.epsilon_spec
      (p := fun y : V3 => y ∈ voronoiList V (truncateSimplex (n + 1) ul) ∧
        ∀ z ∈ voronoiList V (truncateSimplex (n + 1) ul),
          dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z)
      ⟨y, hyK, hmin⟩).1
/-- pack3.hl:2507 `OMEGA_LIST_IN_VORONOI_LIST`. The top omega point is the
`k`-th tower point, and `truncateSimplex k ul = ul` for a `barV V k` list. -/
theorem OMEGA_LIST_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : omegaList V ul ∈ voronoiList V ul := by
  have hbl : ul.length = k + 1 := hbar.1
  have hw : omegaList V ul = omegaListN V ul k := by
    simp only [omegaList, hbl]
    simp
  rw [hw]
  have h1 := OMEGA_LIST_N_IN_VORONOI_LIST V ul k k hbar (le_refl k)
  rwa [TRUNCATE_SIMPLEX_REFL k ul hbl] at h1
end Kepler.Text
