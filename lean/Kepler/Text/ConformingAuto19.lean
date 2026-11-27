/-
Port of the HOL Light Flyspeck `Conforming.hl` top-level theorems, batch 19
(Conforming.hl:10304-12511).

Source: `reference/flyspeck/text_formalization/fan/Conforming.hl`
(Flyspeck book formalization, Hoang Le Truong, 2010); persistent copies
`lean/scripts/conforming.hl` and
`/dev/shm/kepler-ref/flyspeck/text_formalization/fan/Conforming.hl`.

Coverage (batch 19, Conforming.hl:10304-12511):
- `eventally_measurable_fanadd` (10304)
- `SOL_AFF_GT_2_1` (10455)
- `inverse1_sigma_fan_FANADD1` (10467)
- `inverse1_sigma_fan_FANADD2` (10530)
- `inverse1_sigma_fan_FANADD3` (10587)
- `DS1_DS2_EQ_DS_FANADD1` (10663)
- `DS1_DS2_EQ_DS_FANADD2` (11344)
- `DS1_DS2_EQ_DS_FANADD` (11882)
- `azim_fanadd_eq_ds` (11909)
- `TXFBALB` (12056)

Porting method: skeleton (frozen statements + per-theorem HOL docstrings);
proofs to be filled by the auto_loop/big-pickle harness. Every proof is a
bare `sorry`.

Encoding notes (gaps / closest existing encodings):
- HOL `real^3` ↔ `V3 = EuclideanSpace ℝ (Fin 3)` (Kepler/Geom/Azim.lean:33).
- HOL `FAN(x,V,E)` ↔ `FAN x V E` (Kepler/Text/Fan.lean:56); HOL
  `set_of_edge v V E` ↔ `setOfEdge v V E` (Kepler/Text/Fan.lean:62); HOL
  `sigma_fan` ↔ `sigmaFan` (Kepler/Text/Fan.lean:67); HOL `fan80` ↔
  `fan80` (Kepler/Text/Fan.lean:227); HOL
  `CARD (set_of_edge v V E) > 1` ↔ `1 < (setOfEdge v V E).ncard`; HOL
  `CARD ds > 3` ↔ `3 < ds.ncard`.
- HOL `hypermap1_of_fanx (x,V,E)` is NOT ported; as in
  Kepler/Text/PlanarityComponent.lean:37-48 and the earlier conforming
  batches, `face_set (hypermap1_of_fanx (x,V,E))` is encoded as
  `(hypermapOfFan x V E hfan).faceSet`, and `face (hypermap1_of_fanx
  (x,V,E)) f` as `(hypermapOfFan x V E hfan).face f`. Since
  `hypermapOfFan` (Kepler/Text/Fan.lean:1169) needs an explicit
  `hfan : FAN x V E`, every theorem that mentions it carries an extra
  explicit `(hfan : FAN x V E)` argument; theorems that also mention
  `hypermapOfFan x V E1` carry a second extra explicit argument
  `(hfan1 : FAN x V E1)`. These are the only deviations from the HOL
  signatures (HOL's `hypermap_of_fan` is total).
- HOL quadruple darts `real^3#real^3#real^3#real^3` are encoded as pair
  darts `V3 × V3` (Kepler/Text/PlanarityComponent.lean:37-48); `pr2 y`/
  `pr3 y` ↦ `y.1`/`y.2`. Consequently the HOL quadruples `(x,w,v,u)`,
  `(x,v,u,w)`, `(x,u,w,v)` contract to the pairs `(w,v)`, `(v,u)`, `(u,w)`,
  and `(x,v,w,sigma_fan x V E1 v w)` / `(x,w,v,sigma_fan x V E1 w v)` to
  the pairs `(v,w)` / `(w,v)` (also used for `ed1`/`ed2` below).
- HOL `f1_fan x V E` ↔ `f1Fan x V E` (Kepler/Text/ConformingDefs.lean:87).
- HOL `N_FAN` ↔ `nFan` (Kepler/Text/ConformingDefs.lean:204); HOL
  `conforming_fan (x,V,E)` ↔ `conformingFan x V E hfan`
  (Kepler/Text/ConformingDefs.lean:184).
- HOL `dartset_leads_into_fan` ↔ `dartsetLeadsIntoFan`
  (Kepler/Text/PlanarityComponent.lean:348).
- The inner quantifier `(!E1. ... ==> conforming_fan (x,V,E1))` shadows the
  outer `E1`; as in `minimallyNonconformingFan`
  (Kepler/Text/ConformingDefs.lean:226) the inner variable is renamed `E2`
  and, because `conformingFan`/`nFan` need a `FAN` witness, encoded as
  `∀ (E2 : Set (Set V3)) (hfan2 : FAN x V E2), FAN x V E2 ∧ ... →
  conformingFan x V E2 hfan2` (the `FAN x V E2` conjunct is kept to align
  with the HOL antecedent). The binder `!v. v IN V ==> ...` inside that
  block is renamed `v'` to avoid shadowing the outer parameter `v`.
- HOL `tran` (Conforming.hl:4097) is NOT ported. It is
  `(\(x,y,z,w). (x,y,z,sigma_fan x V E1 y z))`: it only rewrites the 4th
  component of a dart. Since the repo's pair-dart encoding keeps
  `(pr2,pr3)` and drops the 4th component, `tran x V E1` is the IDENTITY on
  pair darts (same convention as Kepler/Text/ConformingAuto13.lean:55-68,
  Kepler/Text/ConformingAuto14.lean:59-72 and
  Kepler/Text/ConformingAuto18.lean:63-71). Hence `IMAGE (tran x V E1) ds`
  is kept in the `DS1_DS2_*` statements as the identity image
  `(fun y : V3 × V3 => y) '' ds` (so that the statements stay structurally
  parallel to HOL), and in `azim_fanadd_eq_ds` the arguments
  `pr2 (tran x V E1 y)`, `pr3 (tran x V E1 y)` collapse to `y.1`, `y.2`.
- HOL `measurable` ↔ `MeasurableSet`; HOL `ball (x,r)` ↔ `Metric.ball x r`;
  HOL `eventually_radial` ↔ `EventuallyRadial` (Kepler/Geom/Volume.lean:32);
  HOL `sol` ↔ `sol` (Kepler/Geom/Volume.lean:36); HOL `&0`/`&2 * pi` ↦
  `0`/`2 * Real.pi` (same encoding as `conformingSolidAngleFan`,
  Kepler/Text/ConformingDefs.lean:139-150).
- HOL `collinear` ↔ `Collinear3` (Kepler/Geom/Azim.lean:43); HOL `aff_gt`
  ↔ `affGt` (Kepler/Geom/Aff.lean:39); HOL `DELETE` ↔ `\`; HOL
  `INTER`/`SUBSET`/`UNION`/`IMAGE` ↔ `∩`/`⊆`/`∪`/`Set.image`.
- Proof dependencies living in earlier conforming batches are NOT imported
  here (per the porting convention this batch imports only
  `PlanarityAuto16` and `ConformingDefs`); the proof sketches name them as
  candidates to be restated or imported by the worker pool.
- `SOL_AFF_GT_2_1` mentions only Mathlib-plus-`sol`/`affGt`/`Collinear3`
  vocabulary; `sol`/`affGt`/`Collinear3` are repo-specific, so it is not
  Mathlib-general and nothing is skipped.
-/

import Kepler.Text.PlanarityAuto16
import Kepler.Text.ConformingDefs
import Kepler.Text.ConformingAuto10
import Kepler.Text.ConformingAuto12
import Kepler.Text.ConformingAuto2
import Kepler.Text.ConformingAuto3
import Kepler.Text.ConformingAuto18

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Classical
open MeasureTheory

/-! ## 实心角的可测性与径向性（Conforming.hl:10304-10465） -/

/-- HOL Conforming.hl :10304-10451 `eventally_measurable_fanadd`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 f.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)= ds1
/\ face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)=ds2
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
/\ (!E1. FAN(x,V,E1)  /\
         (!v. v IN V==>CARD (set_of_edge v V E1) > 1) /\
         fan80(x,V,E1)/\
         N_FAN(x,V,E1)< N_FAN(x,V,E) ==> conforming_fan (x,V,E1))
/\ f IN face_set (hypermap1_of_fanx (x,V,E))
 ==> let U = dartset_leads_into_fan x V E f in
               ((!r. measurable (ball (x,r) INTER U)) /\
               eventually_radial x U)
```

编码说明：结论中的 HOL `let U = ... in` 保留为 Lean 结论级 `let`（与
`conformingSolidAngleFan`，Kepler/Text/ConformingDefs.lean:144-150 一致）；
`measurable` ↦ `MeasurableSet`；`ball (x,r)` ↦ `Metric.ball x r`；
`eventually_radial` ↦ `EventuallyRadial`（Kepler/Geom/Volume.lean:32，
不再就地展开）。内层 `!E1` 改名 `E2` 并携带 `hfan2`（见文件头）。
额外携带 `hfan`、`hfan1`。

证明思路：对任意 `f ∈ faceSet`，由 `dartset_leads_into_fan_eq_fanadd`
把 `dartsetLeadsIntoFan x V E f` 拆成 `ds1`/`ds2`（新增边两侧的两片）之
并（`tranf_eq_image_of_tran` + `DOMAIN_TRANF_FACE_DELETE_DS` + `rep_...`），
其中 `f = ds` 或 `f ∈ faceSet \ {ds}`：前者直接对 `ds1`/`ds2` 用
`ds1_in_face_set_fanadd`/`ds2_in_face_set_fanadd` + `measurable_dartset_leads_into30_fan` 型
参数 + `dartset_leads_into_fan_eventually_radial_norm`；后者用
`YFANADD_AFF_GT` 得 `dartsetLeadsIntoFan f = affGt {x}{v,w}` 的径向片，
再以 `RADIAL_AFF_GT_1_2`/`MEASURABLE_AFF_GT_2_1_INTER_BALL` 收口；
两片相并用 `MEASURABLE_UNION`（Mathlib `MeasurableSet.union`）与
`RADIAL_UNION`、`RADIAL_NORM_CO`（半径上调）。

候选已有引理：
- `dartset_leads_into_fan_eq_fanadd`（Kepler/Text/ConformingAuto18.lean:763）
- `rep_dartset_leads_into_fan_ds`（Kepler/Text/ConformingAuto18.lean:597）
- `ds1_in_face_set_fanadd`/`ds2_in_face_set_fanadd`
  （Kepler/Text/ConformingAuto14.lean:555/623）
- `measurable_dartset_leads_into30_fan`（Kepler/Text/ConformingAuto2.lean:165）
- `dartset_leads_into_fan_eventually_radial_norm`
  （Kepler/Text/PlanarityAuto16.lean:142）
- `RADIAL_UNION`（Kepler/Text/ConformingAuto3.lean:588）、
  `RADIAL_NORM_CO`（Kepler/Text/ConformingAuto18.lean:1434）
- `MeasurableSet.union`（Mathlib；HOL `MEASURABLE_UNION`）
- `DOMAIN_TRANF_FACE_DELETE_DS`（Kepler/Text/ConformingAuto14.lean:1033） -/
theorem eventally_measurable_fanadd (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (f : Set (V3 × V3)) (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 ∧
    (∀ (E2 : Set (Set V3)) (hfan2 : FAN x V E2),
      FAN x V E2 ∧
      (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E2).ncard) ∧
      fan80 x V E2 ∧
      nFan x V E2 hfan2 < nFan x V E hfan →
        conformingFan x V E2 hfan2) ∧
    f ∈ (hypermapOfFan x V E hfan).faceSet →
      let U := dartsetLeadsIntoFan x V E f
      (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ U)) ∧
        EventuallyRadial x U := by
  rintro ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1, hmin, hf⟩
  show (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ dartsetLeadsIntoFan x V E f)) ∧
      EventuallyRadial x (dartsetLeadsIntoFan x V E f)
  have collinear3_end_ca19 : ∀ a b : V3, Collinear3 a b a := fun a b => by
    have hset : ({a, b, a} : Set V3) = {a, b} := by
      ext z
      simp
      tauto
    show Collinear ℝ ({a, b, a} : Set V3)
    rw [hset]
    exact collinear_pair ℝ a b
  have hvwE1 : ({v, w} : Set V3) ∈ E1 := by
    rw [← hE1]
    exact Or.inr rfl
  have hnc_vw : ¬ Collinear3 x v w := fan_not_collinear hfan1 hvwE1
  have hdis : Disjoint ({x} : Set V3) {v, w} := by
    rw [Set.disjoint_singleton_left]
    intro hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with he | he
    · exact hnc_vw (collinear3_of_eq he.symm)
    · exact hnc_vw (by rw [he]; exact collinear3_end_ca19 w v)
  have hconf1 : conformingFan x V E1 hfan1 :=
    FANADD_CONFORMING x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmin⟩
  have hsol1 : conformingSolidAngleFan x V E1 hfan1 := hconf1.2.2.2.2.1
  have key2 : ∀ g : Set (V3 × V3), g ∈ (hypermapOfFan x V E1 hfan1).faceSet →
      (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ dartsetLeadsIntoFan x V E1 g)) ∧
        (∃ r : ℝ, 0 < r ∧ radialNorm r x
          (dartsetLeadsIntoFan x V E1 g ∩ Metric.ball x r)) := fun g hg =>
    ⟨(hsol1 g hg).1, (hsol1 g hg).2.1⟩
  by_cases hfds : f = ds
  · rw [hfds]
    have hU := rep_dartset_leads_into_fan_ds x V E E1 ds f1 f2 f3 v u w ds1 ds2
      f10 f20 f30
      (dartsetLeadsIntoFan x V E1 ds1 ∪ dartsetLeadsIntoFan x V E1 ds2 ∪
        affGt ({x} : Set V3) {v, w}) hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmin, rfl⟩
    have hds1mem : ds1 ∈ (hypermapOfFan x V E1 hfan1).faceSet :=
      ds1_in_face_set_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30
        hfanC hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1.symm, hds2.symm,
          hf10, hf20, hf30, hE1⟩
    have hds2mem : ds2 ∈ (hypermapOfFan x V E1 hfan1).faceSet :=
      ds2_in_face_set_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30
        hfanC hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2.symm,
          hf10, hf20, hf30, hE1⟩
    obtain ⟨mA1, mE1⟩ := key2 ds1 hds1mem
    obtain ⟨mB1, mE2⟩ := key2 ds2 hds2mem
    rw [hU]
    refine ⟨fun r => ?_, ?_⟩
    · rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
      refine MeasurableSet.union (MeasurableSet.union (mA1 r) (mB1 r)) ?_
      rw [Set.inter_comm]
      exact MEASURABLE_AFF_GT_2_1_INTER_BALL x v w r hnc_vw
    · obtain ⟨ra, hra0, hra⟩ := mE1
      obtain ⟨rb, hrb0, hrb⟩ := mE2
      have hA' := RADIAL_NORM_CO ra (min ra rb) x
        (dartsetLeadsIntoFan x V E1 ds1) ⟨min_le_left ra rb, lt_min hra0 hrb0⟩ hra
      have hB' := RADIAL_NORM_CO rb (min ra rb) x
        (dartsetLeadsIntoFan x V E1 ds2) ⟨min_le_right ra rb, lt_min hra0 hrb0⟩ hrb
      have hC' := RADIAL_AFF_GT_1_2 x v w (min ra rb) ⟨hdis, lt_min hra0 hrb0⟩
      refine ⟨min ra rb, lt_min hra0 hrb0, fun z hz => hz.2, ?_⟩
      intro u hu t ht htn
      rcases hu.1 with (huA | huB) | huC
      · obtain ⟨h1, h2⟩ := hA'.2 u ⟨huA, hu.2⟩ t ht htn
        exact ⟨Or.inl (Or.inl h1), h2⟩
      · obtain ⟨h1, h2⟩ := hB'.2 u ⟨huB, hu.2⟩ t ht htn
        exact ⟨Or.inl (Or.inr h1), h2⟩
      · obtain ⟨h1, h2⟩ := hC'.2 u ⟨huC, hu.2⟩ t ht htn
        exact ⟨Or.inr h1, h2⟩
  · have hdom := DOMAIN_TRANF_FACE_DELETE_DS x V E E1 ds f1 f2 f3 v u w ds1 ds2
      f10 f20 f30 f hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, ⟨hf, hfds⟩⟩
    have hfeq := dartset_leads_into_fan_eq_fanadd x V E E1 ds f1 f2 f3 v u w
      ds1 ds2 f10 f20 f30 f hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, ⟨hf, hfds⟩, hmin⟩
    dsimp only at hdom hfeq
    obtain ⟨hg1, -⟩ := (Set.mem_sdiff _).mp ((Set.mem_sdiff _).mp hdom).1
    obtain ⟨mA1, mE1⟩ := key2 _ hg1
    rw [← hfeq]
    exact ⟨mA1, mE1⟩

/-- HOL Conforming.hl :10455-10463 `SOL_AFF_GT_2_1`

HOL 原文：
```
!x:real^3 v:real^3 u:real^3.
~collinear {x,v,u}==>   sol x (aff_gt {x} {v,u})= &0
```

编码说明：`~collinear {x,v,u}` ↦ `¬ Collinear3 x v u`
（Kepler/Geom/Azim.lean:43）；`aff_gt {x} {v,u}` ↦
`affGt ({x} : Set V3) {v, u}`（Kepler/Geom/Aff.lean:39）；`sol` ↦
`sol`（Kepler/Geom/Volume.lean:36）；`&0` ↦ `(0 : ℝ)`。

证明思路：用 `sol_spec`（Kepler/Geom/Volume.lean:171）在 `r = 1` 处：
`MeasurableSet (affGt {x} {v,u} ∩ ball x 1)` 由
`MEASURABLE_AFF_GT_2_1_INTER_BALL` 给出；`radialNorm 1 x (affGt ∩ ball)`
由 `RADIAL_AFF_GT_1_2` 给出（其 `Disjoint {x} {v,u}` 前件由不共线性与
`x ≠ v`/`x ≠ u` 推出）；于是 `sol = 3 * volume.real (affGt ∩ ball x 1) / 1 = 0`，
体积为零由 `MEASURE_AFF_GT_2_1_INTER_BALL` 给出。

候选已有引理：
- `MEASURABLE_AFF_GT_2_1_INTER_BALL`（Kepler/Text/ConformingAuto3.lean:279）
- `RADIAL_AFF_GT_1_2`（Kepler/Text/ConformingAuto18.lean:1383）
- `MEASURE_AFF_GT_2_1_INTER_BALL`（Kepler/Text/ConformingAuto2.lean:656）
- `sol_spec`（Kepler/Geom/Volume.lean:171） -/
theorem SOL_AFF_GT_2_1 (x v u : V3) (h : ¬ Collinear3 x v u) :
    sol x (affGt ({x} : Set V3) {v, u}) = 0 := by
  have hxv : x ≠ v := fun he =>
    h (collinear3_of_eq (v := x) (w := v) (w1 := u) he.symm)
  have hxu : x ≠ u := fun he =>
    h (collinear3_pair_left (v0 := x) (v1 := v) (x := u) he.symm)
  have hdis : Disjoint ({x} : Set V3) {v, u} := by
    rw [Set.disjoint_left]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp [hxv, hxu]
  have hr : (0 : ℝ) < 1 := by norm_num
  have hm := MEASURABLE_AFF_GT_2_1_INTER_BALL x v u 1 h
  have hrad := RADIAL_AFF_GT_1_2 x v u 1 ⟨hdis, hr⟩
  have hvol : volume.real (affGt ({x} : Set V3) {v, u} ∩ Metric.ball x 1) = 0 := by
    rw [Measure.real_def, MEASURE_AFF_GT_2_1_INTER_BALL x v u 1 h]
    simp
  rw [sol_spec hr hm hrad, hvol]
  norm_num

/-! ## 加边后 `inverse1_sigma_fan` 的三个转移式（Conforming.hl:10467-10657） -/

/-- HOL Conforming.hl :10467-10526 `inverse1_sigma_fan_FANADD1`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)= ds1
/\ face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)=ds2
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> inverse1_sigma_fan x V E1 v (sigma_fan x V E v u) =  w
```

编码说明：`inverse1_sigma_fan` ↦ `inverse1SigmaFan`
（Kepler/Text/Fan.lean:240）。额外携带 `hfan`、`hfan1`。

证明思路：`SIGMA_FAN_OF_FANADD_AT_POINT1` 给出
`sigmaFan x V E1 v w = sigmaFan x V E v u`；又在 `E1` 中
`{v, sigmaFan x V E v u} ∈ E1`（`{v,u} ∈ E ⊆ E1`，`{v,w} ∈ E1` 由
`add_edge_graph_of_fanadd`），故对 `INVERSE1_SIGMA_FAN`（以 `FAN x V E1`
为见证）取 `w := w` 得 `inverse1SigmaFan x V E1 v (sigmaFan x V E1 v w) = w`，
两式改写即得。

候选已有引理：
- `SIGMA_FAN_OF_FANADD_AT_POINT1`（Kepler/Text/ConformingAuto10.lean:399）
- `INVERSE1_SIGMA_FAN`（Kepler/Text/Fan.lean:821）
- `add_edge_graph_of_fanadd`（Kepler/Text/ConformingAuto10.lean:230） -/
theorem inverse1_sigma_fan_FANADD1 (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      inverse1SigmaFan x V E1 v (sigmaFan x V E v u) = w := by
  intro h
  obtain ⟨-, hcard, h80, -, -, -, -, -, -, -, -, -, hvu, huw, hwv, hsigma,
    -, -, -, -, -, -, -, hE1⟩ := h
  have hs : sigmaFan x V E1 v w = sigmaFan x V E v u :=
    SIGMA_FAN_OF_FANADD_AT_POINT1 x V E E1 v u w
      ⟨hfan, hfan1, hvu, huw, hwv, hsigma, h80, hcard, hE1⟩
  have hvw1 : ({v, w} : Set V3) ∈ E1 := by
    rw [← hE1]
    exact Set.mem_union_right _ rfl
  have h3 := (INVERSE1_SIGMA_FAN (v := v) hfan1).2.2 w hvw1
  rw [hs] at h3
  exact h3

/-- HOL Conforming.hl :10530-10583 `inverse1_sigma_fan_FANADD2`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)= ds1
/\ face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)=ds2
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> inverse1_sigma_fan x V E1 v w=u
```

编码说明：`inverse1_sigma_fan` ↦ `inverse1SigmaFan`
（Kepler/Text/Fan.lean:240）。额外携带 `hfan`、`hfan1`。

证明思路：`SIGMA_FAN_OF_FANADD_AT_POINT2` 直接给出
`sigmaFan x V E1 v u = w`；`{v,u} ∈ E ⊆ E1`，故对
`INVERSE1_SIGMA_FAN`（以 `FAN x V E1` 为见证）在 `w := u` 处取第三支
`inverse1SigmaFan x V E1 v (sigmaFan x V E1 v u) = u`，改写即得。

候选已有引理：
- `SIGMA_FAN_OF_FANADD_AT_POINT2`（Kepler/Text/ConformingAuto10.lean:510）
- `INVERSE1_SIGMA_FAN`（Kepler/Text/Fan.lean:821）
- `add_edge_graph_of_fanadd`（Kepler/Text/ConformingAuto10.lean:230） -/
theorem inverse1_sigma_fan_FANADD2 (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      inverse1SigmaFan x V E1 v w = u := by
  intro h
  obtain ⟨-, hcard, h80, -, -, -, -, -, -, -, -, -, hvu, huw, hwv, hsigma,
    -, -, -, -, -, -, -, hE1⟩ := h
  have hs : sigmaFan x V E1 v u = w :=
    SIGMA_FAN_OF_FANADD_AT_POINT2 x V E E1 v u w
      ⟨hfan, hfan1, hvu, huw, hwv, hsigma, h80, hcard, hE1⟩
  have hvu1 : ({v, u} : Set V3) ∈ E1 := by
    rw [← hE1]
    exact Set.mem_union_left _ hvu
  have h3 := (INVERSE1_SIGMA_FAN (v := v) hfan1).2.2 u hvu1
  rw [hs] at h3
  exact h3

/-- HOL Conforming.hl :10587-10657 `inverse1_sigma_fan_FANADD3`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)= ds1
/\ face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)=ds2
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
==> inverse1_sigma_fan x V E1 u v=w
```

编码说明：`inverse1_sigma_fan` ↦ `inverse1SigmaFan`
（Kepler/Text/Fan.lean:240）。额外携带 `hfan`、`hfan1`。

证明思路：`{u,v} ∈ E1`（`Set.pair_comm` + `{v,u} ∈ E ⊆ E1`）；由
`SIGMA_FAN_OF_FANADD1`（在 `v1 = u, w1 = v`，需 `u ∉ {v,w}`，由
`v ≠ u`、`u ≠ w` 推出）得 `sigmaFan x V E1 u v = sigmaFan x V E u v`；
而 `sigmaFan x V E u v = w`（`sigmaFan x V E u w = v` 加
`INVERSE1_SIGMA_FAN` 在 `FAN x V E`、边 `{u,w} ∈ E` 处的 σ-置换性）；
最后对 `INVERSE1_SIGMA_FAN`（以 `FAN x V E1` 为见证）在 `w := v` 处取
第二支 `sigmaFan x V E1 u (inverse1SigmaFan x V E1 u v) = v` 并用 σ 在
`setOfEdge u V E1` 上的单射性（`sigmaFan` 为双射，见
`INVERSE1_SIGMA_FAN` 三条件）把 `inverse1SigmaFan x V E1 u v` 与 `w`
对齐。

候选已有引理：
- `SIGMA_FAN_OF_FANADD1`（Kepler/Text/ConformingAuto10.lean:197）
- `INVERSE1_SIGMA_FAN`（Kepler/Text/Fan.lean:821）
- `sigma_fan_in_setOfEdge`（Kepler/Text/Fan.lean:326）
- `add_edge_graph_of_fanadd`（Kepler/Text/ConformingAuto10.lean:230）
- `Set.pair_comm`（Mathlib） -/
theorem inverse1_sigma_fan_FANADD3 (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      inverse1SigmaFan x V E1 u v = w := by
  intro h
  obtain ⟨-, hcard, h80, -, -, -, -, -, -, -, -, -, hvu, huw, hwv, hsigma,
    -, -, -, -, -, -, -, hE1⟩ := h
  have hnotvw : ({v, w} : Set V3) ∉ E := fun hh => hwv (by
    rw [Set.pair_comm] at hh; exact hh)
  have huv' : u ≠ v := by
    intro hne
    rw [hne] at huw
    exact hnotvw huw
  have huw' : u ≠ w := by
    intro hne
    rw [hne] at hvu
    exact hnotvw hvu
  have hnot : u ∉ ({v, w} : Set V3) := by
    simp [huv', huw']
  have hs : sigmaFan x V E1 u w = v :=
    (SIGMA_FAN_OF_FANADD1 x V E E1 v w ⟨hfan, hfan1, hcard, hnotvw, hE1⟩ u w
      ⟨huw, hnot⟩).trans hsigma
  have huw1 : ({u, w} : Set V3) ∈ E1 := by
    rw [← hE1]
    exact Set.mem_union_left _ huw
  have h3 := (INVERSE1_SIGMA_FAN (v := u) hfan1).2.2 w huw1
  rwa [hs] at h3

/-! ## 加边面的 darts 交换（Conforming.hl:10663-11907） -/

/-- 桥引理（对任意 `FAN x V E`）：`hypermapOfFan` 的 face 分量在
`dart1OfFan V E` 上就是 `f1Fan x V E`（CA12/CA14 同名私有引理的重述，
因本文件此前未导入相应批次）。 -/
private theorem faceMap_eq_f1Fan_of_dart_aux {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap d = f1Fan x V E d := by
  have hD := finite_dart1_fan hfan
  have hs : (↑hD.toFinset : Set (V3 × V3)) = dart1OfFan V E := hD.coe_toFinset
  have hd' : d ∈ (↑hD.toFinset : Set (V3 × V3)) := by rw [hs]; exact hd
  have he : ({d.2, d.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    exact hd
  unfold hypermapOfFan
  dsimp only
  rw [apply_extendPerm_of_mem hd']
  unfold fFanPair f1Fan
  rw [inverse_sigma_fan_eq_inverse1 hfan he]

/-- HOL Conforming.hl :10663-11338 `DS1_DS2_EQ_DS_FANADD1`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 ed1 ed2.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ ds1=face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2=face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
/\ ed1=(x,v,w,sigma_fan x V E1 v w)
/\ ed2=(x,w,v,sigma_fan x V E1 w v)
==> (ds1 UNION ds2) DELETE ed1 DELETE ed2 SUBSET IMAGE (tran x V E1) ds
```

编码说明：`tran x V E1` 在点对编码下为恒等（见文件头），右端
`IMAGE (tran x V E1) ds` 保留为 `(fun y : V3 × V3 => y) '' ds`；
`ed1 = (v, w)`、`ed2 = (w, v)`（四元组收缩为点对，见文件头）；
`DELETE` ↦ `\`。额外携带 `hfan`、`hfan1`。

证明思路：任取 `z ∈ ((ds1 ∪ ds2) \ {ed1}) \ {ed2}`；`z` 落在
`ds1` 或 `ds2` 中且异于 `(v,w)`/`(w,v)`，由 `ds1_in_face_set_fanadd`/
`ds2_in_face_set_fanadd` 得 `ds1 ∪ ds2 ⊆ dart1OfFan V E1`，再用
`STEP3_REDUCE_FAN`/`FAN80_FANADD`/`YFANADD_AFF_GT` 把 `E1`-面
`ds1`、`ds2` 与 `E`-面 `ds` 的 `tran`（恒等）轨道联系起来：面内 dart
沿 `f1Fan` 轨道走，删去 `ed1`/`ed2` 后轨道不跨新增边，故
`z` 的 `f1Fan x V E`-轨道仍在 `ds` 中，即 `z ∈ ds`。

候选已有引理：
- `ds1_in_face_set_fanadd`/`ds2_in_face_set_fanadd`
  （Kepler/Text/ConformingAuto14.lean:555/623）
- `STEP3_REDUCE_FAN`（Kepler/Text/ConformingAuto9.lean:298）
- `FAN80_FANADD`（Kepler/Text/ConformingAuto15.lean:404）
- `YFANADD_AFF_GT`（Kepler/Text/ConformingAuto15.lean:1014）
- `disjoint_ds1_and_ds2`（Kepler/Text/ConformingAuto12.lean:819）
- `Set.mem_diff`、`Set.image_id'`（Mathlib） -/
theorem DS1_DS2_EQ_DS_FANADD1 (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (ed1 ed2 : V3 × V3) (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 ∧
    ed1 = (v, w) ∧ ed2 = (w, v) →
      ((ds1 ∪ ds2) \ {ed1}) \ {ed2} ⊆ (fun y : V3 × V3 => y) '' ds := by
  intro h
  obtain ⟨hfanC, hcard, hfan80, hds, hds3, hfsub, hf12, hf23, hf31,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1, hed1, hed2⟩ := h
  -- 基础图论事实与互异性
  have hEsub : E ⊆ E1 := fun e he => by rw [← hE1]; exact Set.mem_union_left _ he
  have hvwE1 : ({v, w} : Set V3) ∈ E1 := by rw [← hE1]; exact Or.inr rfl
  have hwvE1 : ({w, v} : Set V3) ∈ E1 := by
    rw [Set.pair_comm]; exact hvwE1
  have hvwD1 : (v, w) ∈ dart1OfFan V E1 := hvwE1
  have hvnu : v ≠ u := edge_ne_of_fan hfanC hvu
  have hunw : u ≠ w := edge_ne_of_fan hfanC huw
  have hθ0 : 0 < azim x u w v := by
    rw [← hsigma]; exact (hfan80 u w huw).1
  have hvnw : v ≠ w := by
    intro hveq
    rw [hveq, azim_self] at hθ0
    norm_num at hθ0
  have hwuE : ({w, u} : Set V3) ∈ E := by rw [Set.pair_comm]; exact huw
  have hpE : ({w, inverse1SigmaFan x V E w u} : Set V3) ∈ E :=
    (INVERSE1_SIGMA_FAN (v := w) hfanC).1 u hwuE
  -- f1、f2、f3 的点对形状
  have hf1val : f1 = (v, u) := Prod.ext_iff.mpr ⟨hf1v, hf1u⟩
  have hf2val : f2 = (u, w) := Prod.ext_iff.mpr ⟨hf2u, hf2w⟩
  have hf3val : f3 = (w, inverse1SigmaFan x V E w u) := by
    rw [← hf23, hf2val]
    simp [f1Fan]
  -- 加边处的 σ 值（ConformingAuto10/11）
  have hσ1 : sigmaFan x V E1 v w = sigmaFan x V E v u :=
    SIGMA_FAN_OF_FANADD_AT_POINT1 x V E E1 v u w
      ⟨hfanC, hfan1, hvu, huw, hwv, hsigma, hfan80, hcard, hE1⟩
  have hσ6 : sigmaFan x V E1 w (inverse1SigmaFan x V E w u) = v :=
    SIGMA_FAN_OF_FANADD_AT_POINT6 x V E E1 v u w (inverse1SigmaFan x V E w u)
      ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, rfl, hpE, hsigma, hcard, hE1⟩
  have hsnu : sigmaFan x V E v u ≠ u := by
    intro hsu
    have hθ := hfan80 v u hvu
    rw [hsu, azim_self] at hθ
    norm_num at hθ
  -- E1 中关键的 inverse1SigmaFan 值
  have hinvF1 : inverse1SigmaFan x V E1 w v = inverse1SigmaFan x V E w u := by
    have hin := (INVERSE1_SIGMA_FAN (v := w) hfan1).2.2 _ (hEsub hpE)
    rwa [hσ6] at hin
  have hescinv : inverse1SigmaFan x V E1 v (sigmaFan x V E v u) = w := by
    have hin := (INVERSE1_SIGMA_FAN (v := v) hfan1).2.2 w hvwE1
    rwa [hσ1] at hin
  have hnotvw : ({v, w} : Set V3) ∉ E := fun hh => hwv (by
    rw [Set.pair_comm] at hh; exact hh)
  -- 新边之外 inverse1SigmaFan 的不变性
  have hinv_off : ∀ b a : V3, b ∉ ({v, w} : Set V3) → ({b, a} : Set V3) ∈ E →
      inverse1SigmaFan x V E1 b a = inverse1SigmaFan x V E b a := by
    intro b a hb hba
    have htE : ({b, inverse1SigmaFan x V E b a} : Set V3) ∈ E :=
      (INVERSE1_SIGMA_FAN (v := b) hfanC).1 a hba
    have htσ : sigmaFan x V E b (inverse1SigmaFan x V E b a) = a :=
      (INVERSE1_SIGMA_FAN (v := b) hfanC).2.1 a hba
    have hσd : sigmaFan x V E1 b (inverse1SigmaFan x V E b a) = a := by
      rw [SIGMA_FAN_OF_FANADD1 x V E E1 v w ⟨hfanC, hfan1, hcard, hnotvw, hE1⟩ b
        (inverse1SigmaFan x V E b a) ⟨htE, hb⟩, htσ]
    have hin := (INVERSE1_SIGMA_FAN (v := b) hfan1).2.2 _ (hEsub htE)
    rwa [hσd] at hin
  have hinv_v : ∀ a : V3, a ≠ sigmaFan x V E v u → ({v, a} : Set V3) ∈ E →
      inverse1SigmaFan x V E1 v a = inverse1SigmaFan x V E v a := by
    intro a ha hva
    have htE : ({v, inverse1SigmaFan x V E v a} : Set V3) ∈ E :=
      (INVERSE1_SIGMA_FAN (v := v) hfanC).1 a hva
    have htσ : sigmaFan x V E v (inverse1SigmaFan x V E v a) = a :=
      (INVERSE1_SIGMA_FAN (v := v) hfanC).2.1 a hva
    have htne : u ≠ inverse1SigmaFan x V E v a := by
      intro hte
      apply ha
      rw [← htσ, hte]
    have hσd : sigmaFan x V E1 v (inverse1SigmaFan x V E v a) = a := by
      rw [SIGMA_FAN_OF_FANADD_AT_POINT4 x V E E1 v u w (inverse1SigmaFan x V E v a)
        ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, htne, htE, hsigma, hcard, hE1⟩, htσ]
    have hin := (INVERSE1_SIGMA_FAN (v := v) hfan1).2.2 _ (hEsub htE)
    rwa [hσd] at hin
  have hinv_w : ∀ a : V3, a ≠ u → ({w, a} : Set V3) ∈ E →
      inverse1SigmaFan x V E1 w a = inverse1SigmaFan x V E w a := by
    intro a ha hwa
    have htE : ({w, inverse1SigmaFan x V E w a} : Set V3) ∈ E :=
      (INVERSE1_SIGMA_FAN (v := w) hfanC).1 a hwa
    have htσ : sigmaFan x V E w (inverse1SigmaFan x V E w a) = a :=
      (INVERSE1_SIGMA_FAN (v := w) hfanC).2.1 a hwa
    have htne : inverse1SigmaFan x V E w a ≠ inverse1SigmaFan x V E w u := by
      intro hte
      apply ha
      rw [← htσ, hte]
      exact (INVERSE1_SIGMA_FAN (v := w) hfanC).2.1 u hwuE
    have hσd : sigmaFan x V E1 w (inverse1SigmaFan x V E w a) = a := by
      rw [SIGMA_FAN_OF_FANADD_AT_POINT5 x V E E1 v u w (inverse1SigmaFan x V E w a)
        ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, htne, htE, hsigma, hcard, hE1⟩, htσ]
    have hin := (INVERSE1_SIGMA_FAN (v := w) hfan1).2.2 _ (hEsub htE)
    rwa [hσd] at hin
  -- ds2 的三元表示（reperentation_of_ds2，ConformingAuto12）
  have hds2rep : ds2 = ({(w, v), (v, u), (u, w)} : Set (V3 × V3)) :=
    reperentation_of_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 (w, v) (v, u) (u, w)
      hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hfsub, hf12, hf23, hf31, hf1v, hf2u, hf3w,
        hvu, huw, hwv, hsigma, hds1, hds2, rfl, rfl, rfl, hE1⟩
  -- ds 在 E-faceMap 下不变
  have hinvar : ∀ c ∈ ds,
      ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c ∈ ds := by
    obtain ⟨x₀, hx₀d, hx₀eq⟩ :=
      Hypermap.face_representation (hypermapOfFan x V E hfanC) hds
    intro c hc
    have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E hfanC).faceMap 1 c
    rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
    have hcin : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c ∈
        (hypermapOfFan x V E hfanC).face c := hcin0
    have hfeq : (hypermapOfFan x V E hfanC).face x₀ = (hypermapOfFan x V E hfanC).face c :=
      Hypermap.face_eq_of_mem (hypermapOfFan x V E hfanC) (by rw [← hx₀eq]; exact hc)
    rw [hx₀eq, hfeq]
    exact hcin
  -- f1Fan x V E1 把 f2 = (u, w) 映到新 dart (w, v)
  have hcy1 : (w, v) = f1Fan x V E1 (u, w) :=
    f1_fan_of_f30_eq_f10 x V E E1 ds f1 f2 f3 v u w ds1 ds2 (w, v) (u, w) hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hfsub, hf12, hf23, hf31, hf1v, hf2u, hf3w,
        hvu, huw, hwv, hsigma, hds1, hds2, rfl, rfl, hE1⟩
  -- faceMap₁ 在新 dart 上的作用
  have hF1 : (hypermapOfFan x V E1 hfan1).faceMap (v, w) =
      (w, inverse1SigmaFan x V E w u) := by
    rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hvwD1]
    simp only [f1Fan]
    rw [hinvF1]
  -- 主归纳：E1-轨道上的每个 dart 要么在 ds 中，要么回到 (v, w)
  have key : ∀ k : ℕ,
      ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w) ∈ ds ∨
      ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w) = (v, w) := by
    intro k
    induction k with
    | zero => exact Or.inr rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hmem | hself
      · -- e := F^[k] (v, w) 是 E-dart
        have hdE : ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w) ∈
            dart1OfFan V E := by
          obtain ⟨x₀, hx₀d, hx₀eq⟩ :=
            Hypermap.face_representation (hypermapOfFan x V E hfanC) hds
          have hcd : ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w) ∈
              (hypermapOfFan x V E hfanC).darts := by
            have h2 : ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w) ∈
                (hypermapOfFan x V E hfanC).face x₀ := by rw [← hx₀eq]; exact hmem
            exact Hypermap.face_subset_darts _ hx₀d h2
          have hcd' : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) ∈
              ↑(finite_dart1_fan hfanC).toFinset := hcd
          exact (finite_dart1_fan hfanC).mem_toFinset.mp hcd'
        have hbe : ({(((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1,
            (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).2} : Set V3) ∈ E :=
          hdE
        have hdE1 : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) ∈
            dart1OfFan V E1 := hEsub hbe
        by_cases he2v : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).2 = v
        · by_cases he1u : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1 = u
          · -- e = (u, v)：照常走 E-步
            left
            have hve : ({v, (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1} : Set V3) ∈ E := by
              rw [he1u]
              rw [he1u, he2v, Set.pair_comm] at hbe
              exact hbe
            have heq : f1Fan x V E1
                (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) =
                f1Fan x V E
                (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) := by
              simp only [f1Fan, he2v, he1u]
              rw [hinv_v u (Ne.symm hsnu) hvu]
            rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq,
              ← faceMap_eq_f1Fan_of_dart_aux hfanC hdE]
            exact hinvar _ hmem
          · by_cases he1s : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1 =
                sigmaFan x V E v u
            · -- e = (s, v)：逃逸回新 dart (v, w)
              have heq : f1Fan x V E1
                  (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) =
                  (v, w) := by
                simp only [f1Fan, he2v, he1s]
                rw [hescinv]
              rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
              right
              rfl
            · -- 一般的 (a, v)：照常走 E-步
              left
              have hve : ({v, (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1} : Set V3) ∈ E := by
                rw [Set.pair_comm]
                rw [he2v] at hbe
                exact hbe
              have heq : f1Fan x V E1
                  (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) =
                  f1Fan x V E
                  (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) := by
                simp only [f1Fan, he2v]
                rw [hinv_v _ he1s hve]
              rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq,
                ← faceMap_eq_f1Fan_of_dart_aux hfanC hdE]
              exact hinvar _ hmem
        · by_cases he2w : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).2 = w
          · by_cases he1u : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1 = u
            · -- e = (u, w) = f2：与 ds2 的三元表示矛盾
              exfalso
              have hew : ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w) =
                  (u, w) := Prod.ext_iff.mpr ⟨he1u, he2w⟩
              have hdE1 : (u, w) ∈ dart1OfFan V E1 :=
                hEsub (show ({u, w} : Set V3) ∈ E from huw)
              have hit : ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k+1] (v, w) =
                  (w, v) := by
                rw [Function.iterate_succ_apply', hew,
                  faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, ← hcy1]
              have hp := pow_apply_mem_orbitMap
                (hypermapOfFan x V E1 hfan1).faceMap (k + 1) (v, w)
              rw [Equiv.Perm.coe_pow, hit] at hp
              have hmem2 : (w, v) ∈ (hypermapOfFan x V E1 hfan1).face (v, w) := hp
              have hfeq : (hypermapOfFan x V E1 hfan1).face (v, w) =
                  (hypermapOfFan x V E1 hfan1).face (w, v) :=
                Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hmem2
              have hvin : (v, w) ∈ ds2 := by
                rw [hds2, ← hfeq]
                exact Hypermap.mem_face_self (hypermapOfFan x V E1 hfan1) (v, w)
              rw [hds2rep] at hvin
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvin
              rcases hvin with hv | hv | hv
              · exact hvnw (Prod.ext_iff.mp hv).2.symm
              · exact hunw (Prod.ext_iff.mp hv).2.symm
              · exact hvnu (Prod.ext_iff.mp hv).1
            · -- 一般的 (a, w)：照常走 E-步
              left
              have hwa : ({w, (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1} : Set V3) ∈ E := by
                rw [he2w, Set.pair_comm] at hbe
                exact hbe
              have heq : f1Fan x V E1
                  (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) =
                  f1Fan x V E
                  (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) := by
                simp only [f1Fan, he2w]
                rw [hinv_w _ he1u hwa]
              rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq,
                ← faceMap_eq_f1Fan_of_dart_aux hfanC hdE]
              exact hinvar _ hmem
          · -- 一般 dart（第二分量不在新边上）：照常走 E-步
            left
            have hb2 : (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).2 ∉
                ({v, w} : Set V3) := by simp [he2v, he2w]
            have hba : ({(((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).2,
                (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)).1} : Set V3) ∈ E := by
              rw [Set.pair_comm] at hbe
              exact hbe
            have heq : f1Fan x V E1
                (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) =
                f1Fan x V E
                (((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)^[k] (v, w)) := by
              simp only [f1Fan]
              rw [hinv_off _ _ hb2 hba]
            rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq,
              ← faceMap_eq_f1Fan_of_dart_aux hfanC hdE]
            exact hinvar _ hmem
      · rw [hself, hF1, ← hf3val]
        left
        exact hfsub (by simp)
  intro z hz
  obtain ⟨⟨hzU, hz1⟩, hz2⟩ := hz
  rw [Set.mem_singleton_iff] at hz1 hz2
  rcases hzU with hz1' | hz2'
  · rw [hds1] at hz1'
    obtain ⟨n, hn⟩ := hz1'
    rw [Equiv.Perm.coe_pow] at hn
    rcases key n with hm | he
    · refine ⟨z, ?_, rfl⟩
      rw [← hn]
      exact hm
    · rw [he] at hn
      exact absurd (hn.symm.trans hed1.symm) hz1
  · rw [hds2rep] at hz2'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2'
    rcases hz2' with hzd | hzd | hzd
    · exact absurd (hzd.trans hed2.symm) hz2
    · exact ⟨z, by
        have hm1 : (v, u) ∈ ds := by
          rw [← hf1val]
          exact hfsub (Set.mem_insert _ _)
        rw [hzd]
        exact hm1, rfl⟩
    · exact ⟨z, by
        have hm2 : (u, w) ∈ ds := by
          rw [← hf2val]
          exact hfsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        rw [hzd]
        exact hm2, rfl⟩

/-- HOL Conforming.hl :11344-11877 `DS1_DS2_EQ_DS_FANADD2`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 ed1 ed2.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ ds1=face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2=face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
/\ ed1=(x,v,w,sigma_fan x V E1 v w)
/\ ed2=(x,w,v,sigma_fan x V E1 w v)
==> IMAGE (tran x V E1) ds SUBSET (ds1 UNION ds2) DELETE ed1 DELETE ed2
```

编码说明：同 `DS1_DS2_EQ_DS_FANADD1`（`tran` 恒等、`ed1 = (v, w)`、
`ed2 = (w, v)`、`DELETE` ↦ `\`）。额外携带 `hfan`、`hfan1`。

证明思路：对 `z ∈ ds` 分类讨论：`z = f1` 时 `tran z`（恒等）在 `E1`-面
`(v,w)` 中但 `z = ed1` 被删（需证 `f1 = (v,w)`，由 `f1.1 = v` 与
`f1Fan` 的点对形状）；`z = f3` 类似落入 `ed2`；其余 `z`（含 `f2`）的
`tran` 像落在 `ds1` 或 `ds2` 中——由 `hypermapOfFan` 面的轨道表示与
`SIGMA_FAN_OF_FANADD_AT_POINT1/2`（新增边两侧 σ-值的变化）确定
`z` 属于哪一侧，再以 `tranf_eq_image_of_tran` 与
`DOMAIN_TRANF_FACE_DELETE_DS` 收口。

候选已有引理：
- `ds1_in_face_set_fanadd`/`ds2_in_face_set_fanadd`
  （Kepler/Text/ConformingAuto14.lean:555/623）
- `STEP3_REDUCE_FAN`（Kepler/Text/ConformingAuto9.lean:298）
- `SIGMA_FAN_OF_FANADD_AT_POINT1`/`_AT_POINT2`
  （Kepler/Text/ConformingAuto10.lean:399/510）
- `tranf_eq_image_of_tran`（Kepler/Text/ConformingAuto18.lean:1492）
- `DOMAIN_TRANF_FACE_DELETE_DS`（Kepler/Text/ConformingAuto14.lean:1033）
- `disjoint_ds1_and_ds2`（Kepler/Text/ConformingAuto12.lean:819） -/
theorem DS1_DS2_EQ_DS_FANADD2 (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (ed1 ed2 : V3 × V3) (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 ∧
    ed1 = (v, w) ∧ ed2 = (w, v) →
      (fun y : V3 × V3 => y) '' ds ⊆ ((ds1 ∪ ds2) \ {ed1}) \ {ed2} := by
  intro h
  obtain ⟨hfanC, hcard, hfan80, hds, hds3, hfsub, hf12, hf23, hf31,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1, hed1, hed2⟩ := h
  obtain ⟨x₀, hx₀d, hx₀eq⟩ :=
    Hypermap.face_representation (hypermapOfFan x V E hfanC) hds
  -- 基础图论事实
  have hEsub : E ⊆ E1 := fun e he => by rw [← hE1]; exact Set.mem_union_left _ he
  have hvwE1 : ({v, w} : Set V3) ∈ E1 := by rw [← hE1]; exact Or.inr rfl
  have hvwD1 : (v, w) ∈ dart1OfFan V E1 := hvwE1
  have hwuE : ({w, u} : Set V3) ∈ E := by rw [Set.pair_comm]; exact huw
  have hpE : ({w, inverse1SigmaFan x V E w u} : Set V3) ∈ E :=
    (INVERSE1_SIGMA_FAN (v := w) hfanC).1 u hwuE
  have hf2val : f2 = (u, w) := Prod.ext_iff.mpr ⟨hf2u, hf2w⟩
  -- 加边处的 σ 值（ConformingAuto10/11）
  have hσ1 : sigmaFan x V E1 v w = sigmaFan x V E v u :=
    SIGMA_FAN_OF_FANADD_AT_POINT1 x V E E1 v u w
      ⟨hfanC, hfan1, hvu, huw, hwv, hsigma, hfan80, hcard, hE1⟩
  have hσ6 : sigmaFan x V E1 w (inverse1SigmaFan x V E w u) = v :=
    SIGMA_FAN_OF_FANADD_AT_POINT6 x V E E1 v u w (inverse1SigmaFan x V E w u)
      ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, rfl, hpE, hsigma, hcard, hE1⟩
  have hsnu : sigmaFan x V E v u ≠ u := by
    intro hsu
    have hθ := hfan80 v u hvu
    rw [hsu, azim_self] at hθ
    norm_num at hθ
  -- E1 中关键的 inverse1SigmaFan 值
  have hinvF1 : inverse1SigmaFan x V E1 w v = inverse1SigmaFan x V E w u := by
    have hin := (INVERSE1_SIGMA_FAN (v := w) hfan1).2.2 _ (hEsub hpE)
    rwa [hσ6] at hin
  have hescinv : inverse1SigmaFan x V E1 v (sigmaFan x V E v u) = w := by
    have hin := (INVERSE1_SIGMA_FAN (v := v) hfan1).2.2 w hvwE1
    rwa [hσ1] at hin
  have hnotvw : ({v, w} : Set V3) ∉ E := fun hh => hwv (by
    rw [Set.pair_comm] at hh; exact hh)
  -- 新边之外 inverse1SigmaFan 的不变性
  have hinv_off : ∀ b a : V3, b ∉ ({v, w} : Set V3) → ({b, a} : Set V3) ∈ E →
      inverse1SigmaFan x V E1 b a = inverse1SigmaFan x V E b a := by
    intro b a hb hba
    have htE : ({b, inverse1SigmaFan x V E b a} : Set V3) ∈ E :=
      (INVERSE1_SIGMA_FAN (v := b) hfanC).1 a hba
    have htσ : sigmaFan x V E b (inverse1SigmaFan x V E b a) = a :=
      (INVERSE1_SIGMA_FAN (v := b) hfanC).2.1 a hba
    have hσd : sigmaFan x V E1 b (inverse1SigmaFan x V E b a) = a := by
      rw [SIGMA_FAN_OF_FANADD1 x V E E1 v w ⟨hfanC, hfan1, hcard, hnotvw, hE1⟩ b
        (inverse1SigmaFan x V E b a) ⟨htE, hb⟩, htσ]
    have hin := (INVERSE1_SIGMA_FAN (v := b) hfan1).2.2 _ (hEsub htE)
    rwa [hσd] at hin
  have hinv_v : ∀ a : V3, a ≠ sigmaFan x V E v u → ({v, a} : Set V3) ∈ E →
      inverse1SigmaFan x V E1 v a = inverse1SigmaFan x V E v a := by
    intro a ha hva
    have htE : ({v, inverse1SigmaFan x V E v a} : Set V3) ∈ E :=
      (INVERSE1_SIGMA_FAN (v := v) hfanC).1 a hva
    have htσ : sigmaFan x V E v (inverse1SigmaFan x V E v a) = a :=
      (INVERSE1_SIGMA_FAN (v := v) hfanC).2.1 a hva
    have htne : u ≠ inverse1SigmaFan x V E v a := by
      intro hte
      apply ha
      rw [← htσ, hte]
    have hσd : sigmaFan x V E1 v (inverse1SigmaFan x V E v a) = a := by
      rw [SIGMA_FAN_OF_FANADD_AT_POINT4 x V E E1 v u w (inverse1SigmaFan x V E v a)
        ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, htne, htE, hsigma, hcard, hE1⟩, htσ]
    have hin := (INVERSE1_SIGMA_FAN (v := v) hfan1).2.2 _ (hEsub htE)
    rwa [hσd] at hin
  have hinv_w : ∀ a : V3, a ≠ u → ({w, a} : Set V3) ∈ E →
      inverse1SigmaFan x V E1 w a = inverse1SigmaFan x V E w a := by
    intro a ha hwa
    have htE : ({w, inverse1SigmaFan x V E w a} : Set V3) ∈ E :=
      (INVERSE1_SIGMA_FAN (v := w) hfanC).1 a hwa
    have htσ : sigmaFan x V E w (inverse1SigmaFan x V E w a) = a :=
      (INVERSE1_SIGMA_FAN (v := w) hfanC).2.1 a hwa
    have htne : inverse1SigmaFan x V E w a ≠ inverse1SigmaFan x V E w u := by
      intro hte
      apply ha
      rw [← htσ, hte]
      exact (INVERSE1_SIGMA_FAN (v := w) hfanC).2.1 u hwuE
    have hσd : sigmaFan x V E1 w (inverse1SigmaFan x V E w a) = a := by
      rw [SIGMA_FAN_OF_FANADD_AT_POINT5 x V E E1 v u w (inverse1SigmaFan x V E w a)
        ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, htne, htE, hsigma, hcard, hE1⟩, htσ]
    have hin := (INVERSE1_SIGMA_FAN (v := w) hfan1).2.2 _ (hEsub htE)
    rwa [hσd] at hin
  -- ds2 的三元表示
  have hds2rep : ds2 = ({(w, v), (v, u), (u, w)} : Set (V3 × V3)) :=
    reperentation_of_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 (w, v) (v, u) (u, w)
      hfanC hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hfsub, hf12, hf23, hf31, hf1v, hf2u, hf3w,
        hvu, huw, hwv, hsigma, hds1, hds2, rfl, rfl, rfl, hE1⟩
  -- ds 在 E-faceMap 下不变
  have hinvar : ∀ c ∈ ds,
      ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c ∈ ds := by
    intro c hc
    have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E hfanC).faceMap 1 c
    rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
    have hcin : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c ∈
        (hypermapOfFan x V E hfanC).face c := hcin0
    have hfeq : (hypermapOfFan x V E hfanC).face x₀ = (hypermapOfFan x V E hfanC).face c :=
      Hypermap.face_eq_of_mem (hypermapOfFan x V E hfanC) (by rw [← hx₀eq]; exact hc)
    rw [hx₀eq, hfeq]
    exact hcin
  -- ds 中的 dart 都是 E-dart
  have hdsDart : ∀ c ∈ ds, c ∈ dart1OfFan V E := by
    intro c hc
    have h2 : c ∈ (hypermapOfFan x V E hfanC).face x₀ := by rw [← hx₀eq]; exact hc
    have hcd := Hypermap.face_subset_darts (hypermapOfFan x V E hfanC) hx₀d h2
    have hcd' : c ∈ ↑(finite_dart1_fan hfanC).toFinset := hcd
    exact (finite_dart1_fan hfanC).mem_toFinset.mp hcd'
  -- 主归纳：E-轨道上的每个 dart 落入 ds1 或 ds2
  have key : ∀ k : ℕ,
      ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3)^[k] (u, w) ∈ ds ∧
      (((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3)^[k] (u, w) ∈ ds1 ∨
        ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3)^[k] (u, w) ∈ ds2) := by
    intro k
    induction k with
    | zero =>
        rw [Function.iterate_zero_apply]
        exact ⟨by rw [← hf2val]; exact hfsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
          by rw [hds2rep]; simp⟩
    | succ k ih =>
        obtain ⟨hmem, h12⟩ := ih
        rw [Function.iterate_succ_apply']
        set c := ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3)^[k] (u, w)
        refine ⟨hinvar _ hmem, ?_⟩
        have hdE : c ∈ dart1OfFan V E := hdsDart _ hmem
        have hbeE : ({c.1, c.2} : Set V3) ∈ E := hdE
        have hdE1 : c ∈ dart1OfFan V E1 := hEsub hbeE
        by_cases he2v : c.2 = v
        · by_cases he1s : c.1 = sigmaFan x V E v u
          · -- e = (s, v)：E-步落到 (v, u) ∈ ds2
            right
            have hceq : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                (v, u) := by
              rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE]
              simp only [f1Fan, he2v, he1s]
              rw [(INVERSE1_SIGMA_FAN (v := v) hfanC).2.2 u hvu]
            rw [hceq, hds2rep]
            simp
          · -- 一般的 (a, v)：照常走 E-步
            rcases h12 with hdd1 | hdd2
            · left
              have hve : ({v, c.1} : Set V3) ∈ E := by
                rw [Set.pair_comm]
                rw [he2v] at hbeE
                exact hbeE
              have heq : f1Fan x V E1 c = f1Fan x V E c := by
                simp only [f1Fan, he2v]
                rw [hinv_v _ he1s hve]
              have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                  ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3) c := by
                rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE,
                  faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
              rw [hstep, hds1]
              have hdd1' : c ∈ (hypermapOfFan x V E1 hfan1).face (v, w) := by
                rw [← hds1]; exact hdd1
              have hfeq : (hypermapOfFan x V E1 hfan1).face (v, w) =
                  (hypermapOfFan x V E1 hfan1).face c :=
                Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hdd1'
              have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 c
              rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
              rw [hfeq]
              exact hcin0
            · right
              have hve : ({v, c.1} : Set V3) ∈ E := by
                rw [Set.pair_comm]
                rw [he2v] at hbeE
                exact hbeE
              have heq : f1Fan x V E1 c = f1Fan x V E c := by
                simp only [f1Fan, he2v]
                rw [hinv_v _ he1s hve]
              have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                  ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3) c := by
                rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE,
                  faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
              rw [hstep, hds2]
              have hdd2' : c ∈ (hypermapOfFan x V E1 hfan1).face (w, v) := by
                rw [← hds2]; exact hdd2
              have hfeq : (hypermapOfFan x V E1 hfan1).face (w, v) =
                  (hypermapOfFan x V E1 hfan1).face c :=
                Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hdd2'
              have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 c
              rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
              rw [hfeq]
              exact hcin0
        · by_cases he2w : c.2 = w
          · by_cases he1u : c.1 = u
            · -- e = (u, w) = f2：E-步落到 f3 = (w, p) = faceMap₁ (v, w) ∈ ds1
              left
              have hc : c = (u, w) := Prod.ext_iff.mpr ⟨he1u, he2w⟩
              have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                  (w, inverse1SigmaFan x V E w u) := by
                rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE, hc]
                simp only [f1Fan]
              have hvwstep : ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3)
                  (v, w) = (w, inverse1SigmaFan x V E w u) := by
                rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hvwD1]
                simp only [f1Fan]
                rw [hinvF1]
              rw [hstep, ← hvwstep, hds1]
              have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1
                (v, w)
              rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
              exact hcin0
            · -- 一般的 (a, w)：照常走 E-步
              rcases h12 with hdd1 | hdd2
              · left
                have hwa : ({w, c.1} : Set V3) ∈ E := by
                  rw [he2w, Set.pair_comm] at hbeE
                  exact hbeE
                have heq : f1Fan x V E1 c = f1Fan x V E c := by
                  simp only [f1Fan, he2w]
                  rw [hinv_w _ he1u hwa]
                have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                    ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3) c := by
                  rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE,
                    faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
                rw [hstep, hds1]
                have hdd1' : c ∈ (hypermapOfFan x V E1 hfan1).face (v, w) := by
                  rw [← hds1]; exact hdd1
                have hfeq : (hypermapOfFan x V E1 hfan1).face (v, w) =
                    (hypermapOfFan x V E1 hfan1).face c :=
                  Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hdd1'
                have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 c
                rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
                rw [hfeq]
                exact hcin0
              · right
                have hwa : ({w, c.1} : Set V3) ∈ E := by
                  rw [he2w, Set.pair_comm] at hbeE
                  exact hbeE
                have heq : f1Fan x V E1 c = f1Fan x V E c := by
                  simp only [f1Fan, he2w]
                  rw [hinv_w _ he1u hwa]
                have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                    ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3) c := by
                  rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE,
                    faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
                rw [hstep, hds2]
                have hdd2' : c ∈ (hypermapOfFan x V E1 hfan1).face (w, v) := by
                  rw [← hds2]; exact hdd2
                have hfeq : (hypermapOfFan x V E1 hfan1).face (w, v) =
                    (hypermapOfFan x V E1 hfan1).face c :=
                  Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hdd2'
                have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 c
                rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
                rw [hfeq]
                exact hcin0
          · -- 一般 dart（第二分量不在新边上）：照常走 E-步
            rcases h12 with hdd1 | hdd2
            · left
              have hb2 : c.2 ∉ ({v, w} : Set V3) := by simp [he2v, he2w]
              have hba : ({c.2, c.1} : Set V3) ∈ E := by
                rw [Set.pair_comm]
                exact hbeE
              have heq : f1Fan x V E1 c = f1Fan x V E c := by
                simp only [f1Fan]
                rw [hinv_off _ _ hb2 hba]
              have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                  ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3) c := by
                rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE,
                  faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
              rw [hstep, hds1]
              have hdd1' : c ∈ (hypermapOfFan x V E1 hfan1).face (v, w) := by
                rw [← hds1]; exact hdd1
              have hfeq : (hypermapOfFan x V E1 hfan1).face (v, w) =
                  (hypermapOfFan x V E1 hfan1).face c :=
                Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hdd1'
              have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 c
              rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
              rw [hfeq]
              exact hcin0
            · right
              have hb2 : c.2 ∉ ({v, w} : Set V3) := by simp [he2v, he2w]
              have hba : ({c.2, c.1} : Set V3) ∈ E := by
                rw [Set.pair_comm]
                exact hbeE
              have heq : f1Fan x V E1 c = f1Fan x V E c := by
                simp only [f1Fan]
                rw [hinv_off _ _ hb2 hba]
              have hstep : ((hypermapOfFan x V E hfanC).faceMap : V3 × V3 → V3 × V3) c =
                  ((hypermapOfFan x V E1 hfan1).faceMap : V3 × V3 → V3 × V3) c := by
                rw [faceMap_eq_f1Fan_of_dart_aux hfanC hdE,
                  faceMap_eq_f1Fan_of_dart_aux hfan1 hdE1, heq]
              rw [hstep, hds2]
              have hdd2' : c ∈ (hypermapOfFan x V E1 hfan1).face (w, v) := by
                rw [← hds2]; exact hdd2
              have hfeq : (hypermapOfFan x V E1 hfan1).face (w, v) =
                  (hypermapOfFan x V E1 hfan1).face c :=
                Hypermap.face_eq_of_mem (hypermapOfFan x V E1 hfan1) hdd2'
              have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 c
              rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
              rw [hfeq]
              exact hcin0
  -- 收口
  rw [Set.image_id', hed1, hed2]
  intro z hz
  have hz0 : z ∈ (hypermapOfFan x V E hfanC).face x₀ := by rw [← hx₀eq]; exact hz
  have huwds : (u, w) ∈ ds := by
    rw [← hf2val]; exact hfsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hxu : (u, w) ∈ (hypermapOfFan x V E hfanC).face x₀ := by
    rw [← hx₀eq]; exact huwds
  have hfeq2 : (hypermapOfFan x V E hfanC).face x₀ =
      (hypermapOfFan x V E hfanC).face (u, w) :=
    Hypermap.face_eq_of_mem (hypermapOfFan x V E hfanC) hxu
  have hzu : z ∈ (hypermapOfFan x V E hfanC).face (u, w) := by
    rw [← hfeq2]; exact hz0
  obtain ⟨n, hn⟩ := hzu
  rw [Equiv.Perm.coe_pow] at hn
  rcases key n with ⟨-, h12⟩
  have hne1 : z ≠ (v, w) := by
    intro hz1
    apply hnotvw
    have hcdz : ({z.1, z.2} : Set V3) ∈ E := hdsDart z hz
    rw [hz1] at hcdz
    exact hcdz
  have hne2 : z ≠ (w, v) := by
    intro hz2
    apply hwv
    have hcdz : ({z.1, z.2} : Set V3) ∈ E := hdsDart z hz
    rw [hz2] at hcdz
    exact hcdz
  refine ⟨⟨?_, hne1⟩, hne2⟩
  rcases h12 with h1 | h2
  · rw [hn] at h1
    exact Or.inl h1
  · rw [hn] at h2
    exact Or.inr h2

/-- HOL Conforming.hl :11882-11907 `DS1_DS2_EQ_DS_FANADD`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 ed1 ed2.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ ds1=face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)
/\ ds2=face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
/\ ed1=(x,v,w,sigma_fan x V E1 v w)
/\ ed2=(x,w,v,sigma_fan x V E1 w v)
==> IMAGE (tran x V E1) ds = (ds1 UNION ds2) DELETE ed1 DELETE ed2
```

编码说明：同 `DS1_DS2_EQ_DS_FANADD1`（`tran` 恒等、`ed1 = (v, w)`、
`ed2 = (w, v)`、`DELETE` ↦ `\`）。额外携带 `hfan`、`hfan1`。

证明思路：直接由 `DS1_DS2_EQ_DS_FANADD1` 与 `DS1_DS2_EQ_DS_FANADD2`
（本文件上文）两个包含方向用 `Set.Subset.antisymm` 拼接。

候选已有引理：
- `DS1_DS2_EQ_DS_FANADD1`/`DS1_DS2_EQ_DS_FANADD2`（本文件上文）
- `Set.Subset.antisymm`（Mathlib） -/
theorem DS1_DS2_EQ_DS_FANADD (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (ed1 ed2 : V3 × V3) (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    ds1 = (hypermapOfFan x V E1 hfan1).face (v, w) ∧
    ds2 = (hypermapOfFan x V E1 hfan1).face (w, v) ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 ∧
    ed1 = (v, w) ∧ ed2 = (w, v) →
      (fun y : V3 × V3 => y) '' ds = ((ds1 ∪ ds2) \ {ed1}) \ {ed2} := by
  intro h
  exact Set.Subset.antisymm
    (DS1_DS2_EQ_DS_FANADD2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 ed1
      ed2 hfan hfan1 h)
    (DS1_DS2_EQ_DS_FANADD1 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 ed1
      ed2 hfan hfan1 h)

/-! ## 方位角不变性与实心角 conforming（Conforming.hl:11909-12507） -/

/-- HOL Conforming.hl :11909-12047 `azim_fanadd_eq_ds`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 y.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)= ds1
/\ face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)=ds2
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
/\ y IN ds
/\ ~(y=f1)
/\ ~(y=f3)
==> azim_fan x V E1 (pr2 (tran x V E1 y)) (pr3 (tran x V E1 y))
= azim_fan x V E (pr2 y) (pr3 y)
```

编码说明：`tran x V E1` 在点对编码下为恒等（见文件头），故左端
`pr2 (tran x V E1 y)`/`pr3 (tran x V E1 y)` 收缩为 `y.1`/`y.2`；
`azim_fan` ↦ `azimFan`（Kepler/Text/Fan.lean:177）。额外携带
`hfan`、`hfan1`。

证明思路：由 `y ∈ ds ⊆ dart1OfFan V E` 得 `{y.1, y.2} ∈ E`；对 `y.1`
分类（= `v`、= `w`、其余）：分别用
`SIGMA_FAN_OF_FANADD_AT_POINT1`/`_AT_POINT2`/`SIGMA_FAN_OF_FANADD1`
得 `sigmaFan x V E1 y.1 y.2 = sigmaFan x V E y.1 y.2`，再由
`azimFan_eq_of_sigmaFan_eq`（σ 相同则 azim 相同）收口；
`~(y = f1)`/`~(y = f3)` 用于排除 `y.2 = u`（当 `y.1 = v`）与
`y.2 = inverse1SigmaFan x V E w u`（当 `y.1 = w`）的退化情形——那里
`sigmaFan` 变了、结论对 `E1` 不再成立。

候选已有引理：
- `SIGMA_FAN_OF_FANADD_AT_POINT1`/`_AT_POINT2`
  （Kepler/Text/ConformingAuto10.lean:399/510）
- `SIGMA_FAN_OF_FANADD1`（Kepler/Text/ConformingAuto10.lean:197）
- `azimFan_eq_of_sigmaFan_eq`（Kepler/Text/ConformingAuto18.lean:1689 处使用）
- `azim_fanadd_eq`（Kepler/Text/ConformingAuto18.lean:1633，同型命题的
  `faceSet \ {ds}` 版本）
- `dart1OfFan`（Kepler/Text/Fan.lean:86） -/
private lemma azimFan_eq_of_sigmaFan_eq {x : V3} {V : Set V3}
    {E E1 : Set (Set V3)} {a b : V3}
    (h1 : 1 < (setOfEdge a V E).ncard)
    (h2 : 1 < (setOfEdge a V E1).ncard)
    (hσ : sigmaFan x V E1 a b = sigmaFan x V E a b) :
    azimFan x V E1 a b = azimFan x V E a b := by
  unfold azimFan
  rw [if_pos (show (setOfEdge a V E1).ncard > 1 from h2),
    if_pos (show (setOfEdge a V E).ncard > 1 from h1),
    hσ]

theorem azim_fanadd_eq_ds (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (y : V3 × V3) (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 ∧
    y ∈ ds ∧ ¬ (y = f1) ∧ ¬ (y = f3) →
      azimFan x V E1 y.1 y.2 = azimFan x V E y.1 y.2 := by
  rintro ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1, hy_ds, hy1, hy3⟩
  have hdarts_E : (↑(hypermapOfFan x V E hfanC).darts : Set (V3 × V3)) =
      dart1OfFan V E := by
    change (↑(finite_dart1_fan hfanC).toFinset : Set (V3 × V3)) = dart1OfFan V E
    exact (finite_dart1_fan hfanC).coe_toFinset
  obtain ⟨a, ha_darts, ha_face⟩ :=
    (hypermapOfFan x V E hfanC).face_representation hds
  have hds_subset : ds ⊆ (↑(hypermapOfFan x V E hfanC).darts : Set (V3 × V3)) := by
    rw [ha_face]
    exact (hypermapOfFan x V E hfanC).face_subset_darts ha_darts
  have hy_dart1_E : y ∈ dart1OfFan V E := by
    rw [← hdarts_E]
    exact hds_subset hy_ds
  have hy_edge : ({y.1, y.2} : Set V3) ∈ E := hy_dart1_E
  have hsubV : ⋃₀ E ⊆ V := hfanC.1
  obtain ⟨hy1V, -, -, -⟩ := in_setOfEdge V E y.1 y.2 hsubV hy_dart1_E
  have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E1).ncard :=
    add_edge_imp_card_set_edge_ge1_fan hfanC hcard hE1.symm
  have hvw_not : ({v, w} : Set V3) ∉ E := by
    rw [Set.pair_comm v w]; exact hwv
  by_cases hyv : y.1 = v
  · rw [hyv]
    have hvV : v ∈ V := hyv ▸ hy1V
    by_cases hyu : y.2 = u
    · exfalso
      exact hy1 (Prod.ext (by simp [hyv, hf1v]) (by simp [hyu, hf1u]))
    · have hune : u ≠ y.2 := fun h => hyu h.symm
      have hy_edge_v : ({v, y.2} : Set V3) ∈ E := by rw [← hyv]; exact hy_edge
      have hsig : sigmaFan x V E1 v y.2 = sigmaFan x V E v y.2 :=
        SIGMA_FAN_OF_FANADD_AT_POINT4 x V E E1 v u w y.2
          ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, hune, hy_edge_v, hsigma, hcard, hE1⟩
      exact azimFan_eq_of_sigmaFan_eq (hcard v hvV) (hcard1 v hvV) hsig
  · by_cases hyw : y.1 = w
    · rw [hyw]
      have hwV : w ∈ V := (fan_mem_of_edge hfanC huw).2
      by_cases hyp : y.2 = inverse1SigmaFan x V E w u
      · have hyf3 : y = f3 := by
          have hf2_eq : f2 = (u, w) := Prod.ext hf2u hf2w
          have hf3_val : f3 = (w, inverse1SigmaFan x V E w u) := by
            have h := hf2f3
            rw [hf2_eq] at h
            simpa only [f1Fan] using h.symm
          exact Prod.ext (by simp [hyw, hf3w]) (by simp [hyp, hf3_val])
        exact absurd hyf3 hy3
      · have hy_edge_w : ({w, y.2} : Set V3) ∈ E := by rw [← hyw]; exact hy_edge
        have hsig : sigmaFan x V E1 w y.2 = sigmaFan x V E w y.2 :=
          SIGMA_FAN_OF_FANADD_AT_POINT5 x V E E1 v u w y.2
            ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, hyp, hy_edge_w, hsigma, hcard, hE1⟩
        exact azimFan_eq_of_sigmaFan_eq (hcard w hwV) (hcard1 w hwV) hsig
    · have hy1_not : y.1 ∉ ({v, w} : Set V3) := by simp [hyv, hyw]
      have hS : setOfEdge y.1 V E1 = setOfEdge y.1 V E := by
        ext z
        simp only [setOfEdge, Set.mem_setOf_eq]
        constructor
        · rintro ⟨he, hz⟩
          rw [← hE1] at he
          rcases he with he | he
          · exact ⟨he, hz⟩
          · simp only [Set.mem_singleton_iff] at he
            exact absurd (by rw [← he]; simp : y.1 ∈ ({v, w} : Set V3)) hy1_not
        · rintro ⟨he, hz⟩
          exact ⟨by rw [← hE1]; exact Or.inl he, hz⟩
      have hsig : sigmaFan x V E1 y.1 y.2 = sigmaFan x V E y.1 y.2 :=
        SIGMA_FAN_OF_FANADD1 x V E E1 v w
          ⟨hfanC, hfan1, hcard, hvw_not, hE1⟩ y.1 y.2
          ⟨hy_edge, hy1_not⟩
      have h2 : 1 < (setOfEdge y.1 V E1).ncard := by rw [hS]; exact hcard y.1 hy1V
      exact azimFan_eq_of_sigmaFan_eq (hcard y.1 hy1V) h2 hsig

/-! ## `TXFBALB` 的私有辅助引理 -/

/-- 三点共线的后两点交换（薄封装）。 -/
private lemma collinear3_swap_tx {a b c : V3} (h : Collinear3 a b c) : Collinear3 a c b := by
  have hset : ({a, b, c} : Set V3) = ({a, c, b} : Set V3) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  show Collinear ℝ ({a, c, b} : Set V3)
  rw [← hset]
  exact h

@[simp] private theorem prod_fst_pair_tx {α : Type*} {β : Type*} (a : α) (b : β) :
    (a, b).1 = a := rfl

@[simp] private theorem prod_snd_pair_tx {α : Type*} {β : Type*} (a : α) (b : β) :
    (a, b).2 = b := rfl

/-- 同一 `topologicalComponentYfan` 中两个相交的连通分量相等。 -/
private lemma tcy_eq_of_mem_tx {x : V3} {V : Set V3} {E : Set (Set V3)}
    {A C : Set V3} (hA : A ∈ topologicalComponentYfan x V E)
    (hC : C ∈ topologicalComponentYfan x V E) {p : V3}
    (hpA : p ∈ A) (hpC : p ∈ C) : A = C := by
  rw [topologicalComponentYfan, Set.mem_setOf_eq] at hA hC
  obtain ⟨a, -, hAeq⟩ := hA
  obtain ⟨c, -, hCeq⟩ := hC
  rw [← hAeq] at hpA
  rw [← hCeq] at hpC
  rw [← hAeq, ← hCeq]
  exact (connectedComponentIn_eq hpA).trans (connectedComponentIn_eq hpC).symm

/-- **H1**（端点角平衡）：加边 `{v, w}` 后，四个受影响的 `E1`-方位角之和
等于两个保持不变的 `E`-方位角之和。 -/
private lemma azim_balance_fanadd_tx (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (v u w : V3) (hfan : FAN x V E) (hfan1 : FAN x V E1)
    (hcard : ∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard)
    (hcard1 : ∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E1).ncard)
    (hfan80 : fan80 x V E)
    (hvu : ({v, u} : Set V3) ∈ E) (huw : ({u, w} : Set V3) ∈ E)
    (hwv : ({w, v} : Set V3) ∉ E) (hsigma : sigmaFan x V E u w = v)
    (hE1 : E ∪ {({v, w} : Set V3)} = E1) :
    azimFan x V E1 v w + azimFan x V E1 w v + azimFan x V E1 v u
        + azimFan x V E1 w (inverse1SigmaFan x V E w u)
      = azimFan x V E v u + azimFan x V E w (inverse1SigmaFan x V E w u) := by
  have hvV : v ∈ V := (fan_mem_of_edge hfan hvu).1
  have hwV : w ∈ V := (fan_mem_of_edge hfan huw).2
  have hxv : v ≠ x := fun hh => hfan.2.2.2.1 (hh ▸ hvV)
  have hxw : w ≠ x := fun hh => hfan.2.2.2.1 (hh ▸ hwV)
  have hwuE : ({w, u} : Set V3) ∈ E := by rw [Set.pair_comm]; exact huw
  have hpE : ({w, inverse1SigmaFan x V E w u} : Set V3) ∈ E :=
    (INVERSE1_SIGMA_FAN (v := w) hfan).1 u hwuE
  have hσwt : sigmaFan x V E w (inverse1SigmaFan x V E w u) = u :=
    (INVERSE1_SIGMA_FAN (v := w) hfan).2.1 u hwuE
  have hvw_not : ({v, w} : Set V3) ∉ E := fun hh => hwv (by
    rw [Set.pair_comm] at hh; exact hh)
  have hθ := hfan80 u w huw
  rw [hsigma] at hθ
  have hcop : ¬ Coplanar ({x, v, u, w} : Set V3) :=
    properties_fully_surrounded hfan hvu huw hθ.1 hθ.2
  obtain ⟨-, -, hnc3⟩ := notcoplanar_imp_notcollinear_fan hcop
  have hncvw : ¬ Collinear3 x w v := fun hh => hnc3 (collinear3_swap_tx hh)
  have hncwu : ¬ Collinear3 x w u := fun hh =>
    (fan_not_collinear hfan huw) (collinear3_swap_tx hh)
  have hvuS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hvsE : ({v, sigmaFan x V E v u} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan x V E v (sigmaFan x V E v u) hfan).mpr
      (sigma_fan_in_setOfEdge hfan hvuS)
  have hsoe1 : 1 < (setOfEdge v V E1).ncard := hcard1 v hvV
  have hsoe2 : 1 < (setOfEdge w V E1).ncard := hcard1 w hwV
  have hsoe3 : 1 < (setOfEdge v V E).ncard := hcard v hvV
  have hsoe4 : 1 < (setOfEdge w V E).ncard := hcard w hwV
  have hA1 : azimFan x V E1 v w = azim x v w (sigmaFan x V E v u) := by
    unfold azimFan
    rw [if_pos hsoe1, SIGMA_FAN_OF_FANADD_AT_POINT1 x V E E1 v u w
      ⟨hfan, hfan1, hvu, huw, hwv, hsigma, hfan80, hcard, hE1⟩]
  have hA2 : azimFan x V E1 w v = azim x w v u := by
    unfold azimFan
    rw [if_pos hsoe2, SIGMA_FAN_OF_FANADD_AT_POINT3 x V E E1 v u w
      ⟨hfan, hfan1, hvu, huw, hwv, hsigma, hfan80, hcard, hE1⟩]
  have hA3 : azimFan x V E1 v u = azim x v u w := by
    unfold azimFan
    rw [if_pos hsoe1, SIGMA_FAN_OF_FANADD_AT_POINT2 x V E E1 v u w
      ⟨hfan, hfan1, hvu, huw, hwv, hsigma, hfan80, hcard, hE1⟩]
  have hA4 : azimFan x V E v u = azim x v u (sigmaFan x V E v u) := by
    unfold azimFan
    rw [if_pos hsoe3]
  have hA5 : azimFan x V E1 w (inverse1SigmaFan x V E w u)
      = azim x w (inverse1SigmaFan x V E w u) v := by
    unfold azimFan
    rw [if_pos hsoe2, SIGMA_FAN_OF_FANADD_AT_POINT6 x V E E1 v u w
      (inverse1SigmaFan x V E w u)
      ⟨hfan, hfan1, hfan80, hvu, huw, hwv, rfl, hpE, hsigma, hcard, hE1⟩]
  have hA6 : azimFan x V E w (inverse1SigmaFan x V E w u)
      = azim x w (inverse1SigmaFan x V E w u) u := by
    unfold azimFan
    rw [if_pos hsoe4, hσwt]
  have hwedge_v : azim x v u (sigmaFan x V E v u)
      = azim x v u w + azim x v w (sigmaFan x V E v u) :=
    sum4_azim_fan hxv (fan_not_collinear hfan hvu) hnc3
      (fan_not_collinear hfan hvsE)
      (angle_is_small_fan hfan hvu huw hsigma hfan80 hcard)
  have hwedge_w : azim x w (inverse1SigmaFan x V E w u) u
      = azim x w (inverse1SigmaFan x V E w u) v + azim x w v u :=
    sum5_azim_fan hxw (fan_not_collinear hfan hpE) hncvw hncwu
      (le_of_lt (azim_trangle_le_azim_face_fan x V E v u w (inverse1SigmaFan x V E w u)
        ⟨hfan, hvu, huw, hpE, hvw_not, hsigma, hσwt, hfan80, hcard⟩))
  rw [hA1, hA2, hA3, hA4, hA5, hA6, hwedge_v, hwedge_w]
  linarith

/-- **H2**：加边后两个新面的引导集不交。 -/
private lemma disjoint_dsl_ds1_ds2_tx (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1)
    (hconf1 : conformingFan x V E1 hfan1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
      Disjoint (dartsetLeadsIntoFan x V E1 ds1) (dartsetLeadsIntoFan x V E1 ds2) := by
  intro h
  obtain ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1⟩ := h
  have hds1m : ds1 ∈ (hypermapOfFan x V E1 hfan1).faceSet :=
    ds1_in_face_set_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1.symm, hds2.symm, hf10, hf20,
        hf30, hE1⟩
  have hds2m : ds2 ∈ (hypermapOfFan x V E1 hfan1).faceSet :=
    ds2_in_face_set_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2.symm, hf10, hf20, hf30,
        hE1⟩
  have hds12 : ds1 ≠ ds2 :=
    disjoint_ds1_and_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hds1.symm, hds2.symm, hf10, hf20, hf30, hE1⟩
  have hbij1 : ∀ s ∈ topologicalComponentYfan x V E1, ∃! f : Set (V3 × V3),
      f ∈ (hypermapOfFan x V E1 hfan1).faceSet ∧
        s = dartsetLeadsIntoFan x V E1 f := hconf1.2.2.1
  rw [Set.disjoint_left]
  intro q hqA hqB
  have hAmem : dartsetLeadsIntoFan x V E1 ds1 ∈ topologicalComponentYfan x V E1 :=
    dartset_leads_into_is_topological_component_yfan hfan1 hconf1.1 hconf1.2.1 hds1m
  have hBmem : dartsetLeadsIntoFan x V E1 ds2 ∈ topologicalComponentYfan x V E1 :=
    dartset_leads_into_is_topological_component_yfan hfan1 hconf1.1 hconf1.2.1 hds2m
  have hAB := tcy_eq_of_mem_tx hAmem hBmem hqA hqB
  obtain ⟨f, hfmem, hfuniq⟩ := hbij1 _ hAmem
  have h1 : ds1 = f := hfuniq ds1 ⟨hds1m, rfl⟩
  have h2 : ds2 = f := hfuniq ds2 ⟨hds2m, hAB⟩
  exact hds12 (h1.trans h2.symm)

/-- **H3**：两个新面引导集之并与楔形 `affGt {x} {v, w}` 不交。 -/
private lemma disjoint_dsl_union_affGt_tx (x : V3) (V : Set V3) (E1 : Set (Set V3))
    (v w : V3) (ds1 ds2 : Set (V3 × V3))
    (hfan1 : FAN x V E1)
    (hcard1 : ∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E1).ncard)
    (hfan801 : fan80 x V E1)
    (hds1m : ds1 ∈ (hypermapOfFan x V E1 hfan1).faceSet)
    (hds2m : ds2 ∈ (hypermapOfFan x V E1 hfan1).faceSet)
    (hvwE1 : ({v, w} : Set V3) ∈ E1) :
    Disjoint (dartsetLeadsIntoFan x V E1 ds1 ∪ dartsetLeadsIntoFan x V E1 ds2)
      (affGt ({x} : Set V3) {v, w}) := by
  have hvV : v ∈ V := hfan1.1 (Set.mem_sUnion.mpr ⟨{v, w}, hvwE1, by simp⟩)
  have hwV : w ∈ V := hfan1.1 (Set.mem_sUnion.mpr ⟨{v, w}, hvwE1, by simp⟩)
  have hxV : x ∉ V := hfan1.2.2.2.1
  have hxv : x ≠ v := fun hh => hxV (hh ▸ hvV)
  have hxw : x ≠ w := fun hh => hxV (hh ▸ hwV)
  have hdis_x : Disjoint ({x} : Set V3) ({v, w} : Set V3) := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxv, hxw⟩
  have hxfan : affGt ({x} : Set V3) {v, w} ⊆ xfan x V E1 :=
    (aff_gt_subset_aff_ge (x := x) (v := v) (u := w) hdis_x).trans
      (AFF_GE_SUBSET_XFAN x V E1 v w hvwE1)
  have hsub1 : dartsetLeadsIntoFan x V E1 ds1 ⊆ yfan x V E1 :=
    dartset_leads_into_subset_yfan hfan1 hcard1 hfan801 hds1m
  have hsub2 : dartsetLeadsIntoFan x V E1 ds2 ⊆ yfan x V E1 :=
    dartset_leads_into_subset_yfan hfan1 hcard1 hfan801 hds2m
  rw [Set.disjoint_union_left]
  constructor
  · rw [Set.disjoint_left]
    intro q hq hqw
    have hqy : q ∈ (Set.univ \ xfan x V E1) := hsub1 hq
    rw [Set.mem_sdiff] at hqy
    exact hqy.2 (hxfan hqw)
  · rw [Set.disjoint_left]
    intro q hq hqw
    have hqy : q ∈ (Set.univ \ xfan x V E1) := hsub2 hq
    rw [Set.mem_sdiff] at hqy
    exact hqy.2 (hxfan hqw)

/-- **H4**：`E`-面 `ds` 上的方位角和等于两个新面 `E1`-方位角和加 `2π`。 -/
private lemma sumAzim_ds_eq_tx (x : V3) (V : Set V3) (E E1 : Set (Set V3))
    (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3) (v u w : V3)
    (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 →
    ∑ᶠ y ∈ ds, (azimFan x V E y.1 y.2 - Real.pi)
      = (∑ᶠ y ∈ ds1, (azimFan x V E1 y.1 y.2 - Real.pi))
          + ∑ᶠ y ∈ ds2, (azimFan x V E1 y.1 y.2 - Real.pi) + 2 * Real.pi := by
  intro h
  obtain ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1⟩ := h
  have hf1val : f1 = (v, u) := Prod.ext_iff.mpr ⟨hf1v, hf1u⟩
  have hf2val : f2 = (u, w) := Prod.ext_iff.mpr ⟨hf2u, hf2w⟩
  have hf3val : f3 = (w, inverse1SigmaFan x V E w u) := by
    rw [← hf2f3, hf2val]
    simp [f1Fan]
  have hwuE : ({w, u} : Set V3) ∈ E := by rw [Set.pair_comm]; exact huw
  have hpE : ({w, inverse1SigmaFan x V E w u} : Set V3) ∈ E :=
    (INVERSE1_SIGMA_FAN (v := w) hfanC).1 u hwuE
  have hθ0 : 0 < azim x u w v := by rw [← hsigma]; exact (hfan80 u w huw).1
  have hvnw : v ≠ w := by
    intro hveq
    rw [hveq, azim_self] at hθ0
    norm_num at hθ0
  -- 基本成员关系与不交性
  have hds12 : ds1 ≠ ds2 :=
    disjoint_ds1_and_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hds1.symm, hds2.symm, hf10, hf20, hf30, hE1⟩
  have hdisj12 : Disjoint ds1 ds2 := by
    rcases orbitMap_disjoint_or_eq
        (hypermapOfFan x V E1 hfan1).faceMap_permutes (v, w) (w, v) with h | h
    · have h' : (hypermapOfFan x V E1 hfan1).face (v, w) ∩
          (hypermapOfFan x V E1 hfan1).face (w, v) = ∅ := h
      rw [← hds1, ← hds2]
      exact Set.disjoint_iff_inter_eq_empty.mpr h'
    · have h' : (hypermapOfFan x V E1 hfan1).face (v, w) =
          (hypermapOfFan x V E1 hfan1).face (w, v) := h
      rw [hds1, hds2] at h'
      exact absurd h' hds12
  have hed1 : (v, w) ∈ ds1 := by
    rw [← hds1]
    exact (hypermapOfFan x V E1 hfan1).mem_face_self (v, w)
  have hed2 : (w, v) ∈ ds2 := by
    rw [← hds2]
    exact (hypermapOfFan x V E1 hfan1).mem_face_self (w, v)
  have hds2rep : ds2 = ({(w, v), (v, u), (u, w)} : Set (V3 × V3)) :=
    reperentation_of_ds2 x V E E1 ds f1 f2 f3 v u w ds1 ds2 (w, v) (v, u) (u, w)
      hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hds1.symm, hds2.symm, rfl, rfl, rfl, hE1⟩
  have hf1ds2 : f1 ∈ ds2 := by rw [hf1val, hds2rep]; simp
  have hf1nd1 : f1 ∉ ds1 := fun hmem => Set.disjoint_left.mp hdisj12 hmem hf1ds2
  have htw : inverse1SigmaFan x V E w u ≠ v := by
    intro hh
    refine hwv ?_
    rw [← hh]
    exact hpE
  have hf3nd2 : f3 ∉ ds2 := by
    intro hc
    rw [hf3val, hds2rep] at hc
    simp [htw, hvnw.symm, (edge_ne_of_fan hfanC huw).symm] at hc
  -- f3 在 ds1 中（经 faceMap 一步）
  have hvwE1 : ({v, w} : Set V3) ∈ E1 := by rw [← hE1]; exact Or.inr rfl
  have hEsub : E ⊆ E1 := fun e he => by rw [← hE1]; exact Set.mem_union_left _ he
  have hσ6 : sigmaFan x V E1 w (inverse1SigmaFan x V E w u) = v :=
    SIGMA_FAN_OF_FANADD_AT_POINT6 x V E E1 v u w (inverse1SigmaFan x V E w u)
      ⟨hfanC, hfan1, hfan80, hvu, huw, hwv, rfl, hpE, hsigma, hcard, hE1⟩
  have hinvF1 : inverse1SigmaFan x V E1 w v = inverse1SigmaFan x V E w u := by
    have hin := (INVERSE1_SIGMA_FAN (v := w) hfan1).2.2 _ (hEsub hpE)
    rwa [hσ6] at hin
  have hvwD1 : (v, w) ∈ dart1OfFan V E1 := hvwE1
  have hF1 : (hypermapOfFan x V E1 hfan1).faceMap (v, w) = f3 := by
    rw [faceMap_eq_f1Fan_of_dart_aux hfan1 hvwD1]
    simp only [f1Fan]
    rw [hinvF1]
    exact hf3val.symm
  have hf3ds1 : f3 ∈ ds1 := by
    have hcin0 := pow_apply_mem_orbitMap (hypermapOfFan x V E1 hfan1).faceMap 1 (v, w)
    rw [Equiv.Perm.coe_pow, Function.iterate_one] at hcin0
    have hcin : (hypermapOfFan x V E1 hfan1).faceMap (v, w) ∈
        (hypermapOfFan x V E1 hfan1).face (v, w) := hcin0
    rw [hF1, hds1] at hcin
    exact hcin
  -- 有限性
  have hfin1 : ds1.Finite := by
    rw [← hds1]
    exact (hypermapOfFan x V E1 hfan1).face_finite (v, w)
  have hfin2 : ds2.Finite := by
    rw [← hds2]
    exact (hypermapOfFan x V E1 hfan1).face_finite (w, v)
  -- ds 的集合表示
  have hT : (fun y : V3 × V3 => y) '' ds = ((ds1 ∪ ds2) \ {(v, w)}) \ {(w, v)} :=
    DS1_DS2_EQ_DS_FANADD x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 (v, w) (w, v)
      hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1.symm, hds2.symm,
        hf10, hf20, hf30, hE1, rfl, rfl⟩
  have hDsEq : ds = ((ds1 ∪ ds2) \ {(v, w)}) \ {(w, v)} := by
    rw [← Set.image_id' (s := ds)]
    exact hT
  have hmem_ds : ∀ q ∈ ((ds1 ∪ ds2) \ {(v, w)}) \ {(w, v)}, q ∈ ds := fun q hq => by
    rw [hDsEq]
    exact hq
  have hmem_ds1 : ∀ q ∈ ds1 \ {(v, w)}, q ∈ ds := by
    intro q hq
    refine hmem_ds q (Set.mem_sdiff_of_mem ?_ ?_)
    · exact Set.mem_sdiff_of_mem (Or.inl hq.1) hq.2
    · intro hc
      have h2 := hq.1
      rw [Set.mem_singleton_iff.mp hc] at h2
      exact Set.disjoint_left.mp hdisj12 h2 hed2
  have hmem_ds2 : ∀ q ∈ ds2 \ {(w, v)}, q ∈ ds := by
    intro q hq
    refine hmem_ds q (Set.mem_sdiff_of_mem ?_ ?_)
    · refine Set.mem_sdiff_of_mem (Or.inr hq.1) (fun hc => ?_)
      have h2 := hq.1
      rw [Set.mem_singleton_iff.mp hc] at h2
      exact Set.disjoint_left.mp hdisj12 hed1 h2
    · exact hq.2
  have hDeq : ((ds1 ∪ ds2) \ {(v, w)}) \ {(w, v)} = (ds1 \ {(v, w)}) ∪ (ds2 \ {(w, v)}) := by
    ext z
    constructor
    · rintro ⟨⟨hz12, hz1⟩, hz2⟩
      have hz12' : z ∈ ds1 ∨ z ∈ ds2 := hz12
      rcases hz12' with h | h
      · exact Or.inl ⟨h, hz1⟩
      · exact Or.inr ⟨h, hz2⟩
    · rintro (⟨h, hz1⟩ | ⟨h, hz2⟩)
      · refine ⟨⟨Or.inl h, hz1⟩, fun hc => ?_⟩
        have h2 := h
        rw [hc] at h2
        exact Set.disjoint_left.mp hdisj12 h2 hed2
      · refine ⟨⟨Or.inr h, fun hc => ?_⟩, hz2⟩
        have h2 := h
        rw [hc] at h2
        exact Set.disjoint_left.mp hdisj12 hed1 h2
  -- 逐点改写（删去两端点后 azimFan 不变）
  have hcongr1 : ∀ q ∈ (ds1 \ {(v, w)}) \ {f3},
      (azimFan x V E q.1 q.2 - Real.pi) = (azimFan x V E1 q.1 q.2 - Real.pi) := by
    intro q hq
    rw [azim_fanadd_eq_ds x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 q hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmem_ds1 q hq.1, fun hc => by
          have h3 : q ∈ ds1 := hq.1.1
          rw [hc] at h3
          exact hf1nd1 h3,
        fun hc => hq.2 (by rw [hc]; simp)⟩]
  have hcongr2 : ∀ q ∈ (ds2 \ {(w, v)}) \ {f1},
      (azimFan x V E q.1 q.2 - Real.pi) = (azimFan x V E1 q.1 q.2 - Real.pi) := by
    intro q hq
    rw [azim_fanadd_eq_ds x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 q hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmem_ds2 q hq.1, fun hc => hq.2 (by rw [hc]; simp),
        fun hc => by
          have h3 : q ∈ ds2 := hq.1.1
          rw [hc] at h3
          exact hf3nd2 h3⟩]
  -- 两块的两个拆分
  have hf3B1 : f3 ∈ ds1 \ {(v, w)} := by
    refine ⟨hf3ds1, ?_⟩
    intro hc
    rw [hf3val] at hc
    exact hvnw (Prod.ext_iff.mp hc).1.symm
  have hf1B2 : f1 ∈ ds2 \ {(w, v)} := by
    refine ⟨hf1ds2, ?_⟩
    intro hc
    rw [hf1val] at hc
    exact hvnw (Prod.ext_iff.mp hc).1
  have hB1 : ∑ᶠ y ∈ ds1 \ {(v, w)}, (azimFan x V E1 y.1 y.2 - Real.pi)
      = (azimFan x V E1 f3.1 f3.2 - Real.pi)
        + ∑ᶠ y ∈ (ds1 \ {(v, w)}) \ {f3}, (azimFan x V E1 y.1 y.2 - Real.pi) := by
    rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.2 hf3B1) hfin1.sdiff,
      finsum_mem_singleton]
  have hB1E : ∑ᶠ y ∈ ds1 \ {(v, w)}, (azimFan x V E y.1 y.2 - Real.pi)
      = (azimFan x V E f3.1 f3.2 - Real.pi)
        + ∑ᶠ y ∈ (ds1 \ {(v, w)}) \ {f3}, (azimFan x V E y.1 y.2 - Real.pi) := by
    rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.2 hf3B1) hfin1.sdiff,
      finsum_mem_singleton]
  have hB2 : ∑ᶠ y ∈ ds2 \ {(w, v)}, (azimFan x V E1 y.1 y.2 - Real.pi)
      = (azimFan x V E1 f1.1 f1.2 - Real.pi)
        + ∑ᶠ y ∈ (ds2 \ {(w, v)}) \ {f1}, (azimFan x V E1 y.1 y.2 - Real.pi) := by
    rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.2 hf1B2) hfin2.sdiff,
      finsum_mem_singleton]
  have hB2E : ∑ᶠ y ∈ ds2 \ {(w, v)}, (azimFan x V E y.1 y.2 - Real.pi)
      = (azimFan x V E f1.1 f1.2 - Real.pi)
        + ∑ᶠ y ∈ (ds2 \ {(w, v)}) \ {f1}, (azimFan x V E y.1 y.2 - Real.pi) := by
    rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.2 hf1B2) hfin2.sdiff,
      finsum_mem_singleton]
  -- 拼装
  have hfB1' : (ds1 \ {(v, w)}).Finite := hfin1.sdiff
  have hfB2' : (ds2 \ {(w, v)}).Finite := hfin2.sdiff
  have hdB : Disjoint (ds1 \ {(v, w)}) (ds2 \ {(w, v)}) :=
    hdisj12.mono (fun q hq => hq.1) (fun q hq => hq.1)
  rw [hDsEq, hDeq, finsum_mem_union hdB hfB1' hfB2']
  have heq1 : ∑ᶠ y ∈ ds1 \ {(v, w)}, (azimFan x V E y.1 y.2 - Real.pi)
      = ∑ᶠ y ∈ ds1, (azimFan x V E1 y.1 y.2 - Real.pi)
        - (azimFan x V E1 v w - Real.pi)
        + (azimFan x V E f3.1 f3.2 - Real.pi)
        - (azimFan x V E1 f3.1 f3.2 - Real.pi) := by
    have hT1 : ∑ᶠ y ∈ ds1, (azimFan x V E1 y.1 y.2 - Real.pi)
        = (azimFan x V E1 v w - Real.pi)
          + ∑ᶠ y ∈ ds1 \ {(v, w)}, (azimFan x V E1 y.1 y.2 - Real.pi) := by
      rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.2 hed1) hfin1,
        finsum_mem_singleton]
    have hE3 : ∑ᶠ y ∈ (ds1 \ {(v, w)}) \ {f3}, (azimFan x V E y.1 y.2 - Real.pi)
        = ∑ᶠ y ∈ (ds1 \ {(v, w)}) \ {f3}, (azimFan x V E1 y.1 y.2 - Real.pi) :=
      finsum_mem_congr rfl hcongr1
    linarith
  have heq2 : ∑ᶠ y ∈ ds2 \ {(w, v)}, (azimFan x V E y.1 y.2 - Real.pi)
      = ∑ᶠ y ∈ ds2, (azimFan x V E1 y.1 y.2 - Real.pi)
        - (azimFan x V E1 w v - Real.pi)
        + (azimFan x V E f1.1 f1.2 - Real.pi)
        - (azimFan x V E1 f1.1 f1.2 - Real.pi) := by
    have hT2 : ∑ᶠ y ∈ ds2, (azimFan x V E1 y.1 y.2 - Real.pi)
        = (azimFan x V E1 w v - Real.pi)
          + ∑ᶠ y ∈ ds2 \ {(w, v)}, (azimFan x V E1 y.1 y.2 - Real.pi) := by
      rw [← finsum_mem_add_sdiff (Set.singleton_subset_iff.2 hed2) hfin2,
        finsum_mem_singleton]
    have hE3 : ∑ᶠ y ∈ (ds2 \ {(w, v)}) \ {f1}, (azimFan x V E y.1 y.2 - Real.pi)
        = ∑ᶠ y ∈ (ds2 \ {(w, v)}) \ {f1}, (azimFan x V E1 y.1 y.2 - Real.pi) :=
      finsum_mem_congr rfl hcongr2
    linarith
  rw [heq1, heq2]
  simp only [hf1val, hf3val]
  have hcard1 : ∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E1).ncard :=
    add_edge_imp_card_set_edge_ge1_fan hfanC hcard hE1.symm
  have hbal := azim_balance_fanadd_tx x V E E1 v u w hfan hfan1 hcard hcard1 hfan80
    hvu huw hwv hsigma hE1
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  linarith

/-- HOL Conforming.hl :12056-12507 `TXFBALB`

HOL 原文：
```
!x:real^3 (V:real^3->bool) (E:(real^3->bool)->bool) E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30.
FAN(x,V,E)
 /\ (!v. v IN V==>CARD (set_of_edge v V E) > 1)
/\ fan80(x,V,E)
/\ ds IN face_set(hypermap1_of_fanx (x,V,E)) /\ CARD ds >3
/\ {f1,f2,f3} SUBSET ds /\ f1_fan x V E f1=f2 /\ f1_fan x V E f2 =f3 /\ ~(f1_fan x V E f3 =f1)
/\  pr2 f1 =v /\  pr2 f2 =u /\  pr2 f3=w
/\ {v,u} IN E /\ {u,w} IN E /\ ~({w,v} IN E)
/\ sigma_fan x V E u w = v /\ pr3 f1= u /\ pr3 f2= w
/\ face (hypermap1_of_fanx (x,V,E1)) (x,v,w,sigma_fan x V E1 v w)= ds1
/\ face (hypermap1_of_fanx (x,V,E1)) (x,w,v,sigma_fan x V E1 w v)=ds2
/\ (x,w,v,u)=f10
/\ (x,v,u,w)=f20
/\ (x,u,w,v)=f30
/\ E UNION {{v,w}}= E1
/\ (!E1. FAN(x,V,E1)  /\
         (!v. v IN V==>CARD (set_of_edge v V E1) > 1) /\
         fan80(x,V,E1)/\
         N_FAN(x,V,E1)< N_FAN(x,V,E) ==> conforming_fan (x,V,E1))
==> conforming_solid_angle_fan(x,V,E)
```

编码说明：`conforming_solid_angle_fan (x,V,E)` ↦
`conformingSolidAngleFan x V E hfan`
（Kepler/Text/ConformingDefs.lean:139-150，携带 `hfan` 见文件头）；
内层 `!E1` 改名 `E2` 并携带 `hfan2`（见文件头）。额外携带
`hfan`、`hfan1`。

证明思路：`FANADD_CONFORMING` 给出 `conformingFan x V E1 hfan1`，其
第三支为 `conformingSolidAngleFan x V E1 hfan1`；再把 `E1`-面的
`sol`/径向/可测条件沿 `dartset_leads_into_fan_eq_fanadd`（每个
`E`-面 `f` 的引导集等于 `E1`-面对应面 `tranf f` 的引导集，`tran` 恒等，
即 `ds1 ∪ ds2` 删两端）转移回 `E`：`sol` 用 `SOL_DISJOINT_UNION` 拆并、
`azim` 项用 `azim_fanadd_eq_ds`/`azim_fanadd_eq` 逐点改写，可测与径向
用 `eventally_measurable_fanadd`（本文件上文）+ `MEASURABLE_UNION` +
`RADIAL_UNION` + `RADIAL_NORM_CO`。

候选已有引理：
- `FANADD_CONFORMING`（Kepler/Text/ConformingAuto15.lean:588）
- `conformingSolidAngleFan`（Kepler/Text/ConformingDefs.lean:139）
- `eventally_measurable_fanadd`（本文件上文）
- `azim_fanadd_eq_ds`（本文件上文）、
  `azim_fanadd_eq`（Kepler/Text/ConformingAuto18.lean:1633）
- `dartset_leads_into_fan_eq_fanadd`（Kepler/Text/ConformingAuto18.lean:763）
- `DS1_DS2_EQ_DS_FANADD`（本文件上文）、
  `disjoint_ds1_and_ds2`（Kepler/Text/ConformingAuto12.lean:819）
- `SOL_DISJOINT_UNION`（Kepler/Text/ConformingAuto5.lean:212）、
  `RADIAL_UNION`（Kepler/Text/ConformingAuto3.lean:588）、
  `RADIAL_NORM_CO`（Kepler/Text/ConformingAuto18.lean:1434）
- `MeasurableSet.union`（Mathlib；HOL `MEASURABLE_UNION`） -/
theorem TXFBALB (x : V3) (V : Set V3)
    (E E1 : Set (Set V3)) (ds : Set (V3 × V3)) (f1 f2 f3 : V3 × V3)
    (v u w : V3) (ds1 ds2 : Set (V3 × V3)) (f10 f20 f30 : V3 × V3)
    (hfan : FAN x V E) (hfan1 : FAN x V E1) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E ∧
    ds ∈ (hypermapOfFan x V E hfan).faceSet ∧ 3 < ds.ncard ∧
    ({f1, f2, f3} : Set (V3 × V3)) ⊆ ds ∧
    f1Fan x V E f1 = f2 ∧ f1Fan x V E f2 = f3 ∧ ¬ (f1Fan x V E f3 = f1) ∧
    f1.1 = v ∧ f2.1 = u ∧ f3.1 = w ∧
    ({v, u} : Set V3) ∈ E ∧ ({u, w} : Set V3) ∈ E ∧ ({w, v} : Set V3) ∉ E ∧
    sigmaFan x V E u w = v ∧ f1.2 = u ∧ f2.2 = w ∧
    (hypermapOfFan x V E1 hfan1).face (v, w) = ds1 ∧
    (hypermapOfFan x V E1 hfan1).face (w, v) = ds2 ∧
    f10 = (w, v) ∧ f20 = (v, u) ∧ f30 = (u, w) ∧
    E ∪ {({v, w} : Set V3)} = E1 ∧
    (∀ (E2 : Set (Set V3)) (hfan2 : FAN x V E2),
      FAN x V E2 ∧
      (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E2).ncard) ∧
      fan80 x V E2 ∧
      nFan x V E2 hfan2 < nFan x V E hfan →
        conformingFan x V E2 hfan2) →
      conformingSolidAngleFan x V E hfan := by
  intro hH
  obtain ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne,
    hf1v, hf2u, hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2,
    hf10, hf20, hf30, hE1, hmin⟩ := hH
  have hconf1 : conformingFan x V E1 hfan1 :=
    FANADD_CONFORMING x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmin⟩
  have hcsa1 : conformingSolidAngleFan x V E1 hfan1 := hconf1.2.2.2.2.1
  have hcard1 : ∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E1).ncard := hconf1.1
  have hfan801 : fan80 x V E1 := hconf1.2.1
  have hvwE1 : ({v, w} : Set V3) ∈ E1 := by rw [← hE1]; exact Or.inr rfl
  have hds1m : ds1 ∈ (hypermapOfFan x V E1 hfan1).faceSet :=
    ds1_in_face_set_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1.symm, hds2.symm, hf10, hf20,
        hf30, hE1⟩
  have hds2m : ds2 ∈ (hypermapOfFan x V E1 hfan1).faceSet :=
    ds2_in_face_set_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2.symm, hf10, hf20, hf30,
        hE1⟩
  have hdisjAB : Disjoint (dartsetLeadsIntoFan x V E1 ds1)
      (dartsetLeadsIntoFan x V E1 ds2) :=
    disjoint_dsl_ds1_ds2_tx x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
      hconf1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30, hE1⟩
  have hdisjW : Disjoint (dartsetLeadsIntoFan x V E1 ds1 ∪
      dartsetLeadsIntoFan x V E1 ds2) (affGt ({x} : Set V3) {v, w}) :=
    disjoint_dsl_union_affGt_tx x V E1 v w ds1 ds2 hfan1 hcard1 hfan801 hds1m hds2m
      hvwE1
  -- 公共半径
  obtain ⟨r1, hr1pos, hr1rad⟩ := (hcsa1 ds1 hds1m).2.1
  obtain ⟨r2, hr2pos, hr2rad⟩ := (hcsa1 ds2 hds2m).2.1
  have hr0pos : (0:ℝ) < min r1 r2 := lt_min hr1pos hr2pos
  have hrA : radialNorm (min r1 r2) x
      (dartsetLeadsIntoFan x V E1 ds1 ∩ Metric.ball x (min r1 r2)) :=
    RADIAL_NORM_CO r1 (min r1 r2) x (dartsetLeadsIntoFan x V E1 ds1)
      ⟨min_le_left r1 r2, hr0pos⟩ hr1rad
  have hrB : radialNorm (min r1 r2) x
      (dartsetLeadsIntoFan x V E1 ds2 ∩ Metric.ball x (min r1 r2)) :=
    RADIAL_NORM_CO r2 (min r1 r2) x (dartsetLeadsIntoFan x V E1 ds2)
      ⟨min_le_right r1 r2, hr0pos⟩ hr2rad
  have hmsA : MeasurableSet
      (dartsetLeadsIntoFan x V E1 ds1 ∩ Metric.ball x (min r1 r2)) := by
    rw [Set.inter_comm]
    exact (hcsa1 ds1 hds1m).1 (min r1 r2)
  have hmsB : MeasurableSet
      (dartsetLeadsIntoFan x V E1 ds2 ∩ Metric.ball x (min r1 r2)) := by
    rw [Set.inter_comm]
    exact (hcsa1 ds2 hds2m).1 (min r1 r2)
  have hmsAB : MeasurableSet ((dartsetLeadsIntoFan x V E1 ds1 ∪
      dartsetLeadsIntoFan x V E1 ds2) ∩ Metric.ball x (min r1 r2)) := by
    rw [Set.union_inter_distrib_right]
    exact hmsA.union hmsB
  have hrAB : radialNorm (min r1 r2) x ((dartsetLeadsIntoFan x V E1 ds1 ∪
      dartsetLeadsIntoFan x V E1 ds2) ∩ Metric.ball x (min r1 r2)) := by
    rw [Set.union_inter_distrib_right]
    exact RADIAL_UNION (min r1 r2) x _ _ hrA hrB
  -- 楔形的可测性、径向性与零实心角
  have hvV : v ∈ V := hfan1.1 (Set.mem_sUnion.mpr ⟨{v, w}, hvwE1, by simp⟩)
  have hwV : w ∈ V := hfan1.1 (Set.mem_sUnion.mpr ⟨{v, w}, hvwE1, by simp⟩)
  have hxV : x ∉ V := hfan1.2.2.2.1
  have hxv : x ≠ v := fun hh => hxV (hh ▸ hvV)
  have hxw : x ≠ w := fun hh => hxV (hh ▸ hwV)
  have hdis_x : Disjoint ({x} : Set V3) ({v, w} : Set V3) := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxv, hxw⟩
  have hncvw : ¬ Collinear3 x v w := by
    have hθ := hfan80 u w huw
    rw [hsigma] at hθ
    have hcop : ¬ Coplanar ({x, v, u, w} : Set V3) :=
      properties_fully_surrounded hfanC hvu huw hθ.1 hθ.2
    exact (notcoplanar_imp_notcollinear_fan hcop).2.2
  have hmsW : MeasurableSet
      (affGt ({x} : Set V3) {v, w} ∩ Metric.ball x (min r1 r2)) :=
    MEASURABLE_AFF_GT_2_1_INTER_BALL x v w (min r1 r2) hncvw
  have hrsW : radialNorm (min r1 r2) x
      (affGt ({x} : Set V3) {v, w} ∩ Metric.ball x (min r1 r2)) :=
    RADIAL_AFF_GT_1_2 x v w (min r1 r2) ⟨hdis_x, hr0pos⟩
  -- E-面 ds 的引导集分解
  have hsol1 : sol x (dartsetLeadsIntoFan x V E1 ds1) =
      2 * Real.pi + ∑ᶠ y ∈ ds1, (azimFan x V E1 y.1 y.2 - Real.pi) :=
    (hcsa1 ds1 hds1m).2.2
  have hsol2 : sol x (dartsetLeadsIntoFan x V E1 ds2) =
      2 * Real.pi + ∑ᶠ y ∈ ds2, (azimFan x V E1 y.1 y.2 - Real.pi) :=
    (hcsa1 ds2 hds2m).2.2
  have hrep : dartsetLeadsIntoFan x V E ds =
      dartsetLeadsIntoFan x V E1 ds1 ∪ dartsetLeadsIntoFan x V E1 ds2 ∪
        affGt ({x} : Set V3) {v, w} :=
    rep_dartset_leads_into_fan_ds x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30
      (dartsetLeadsIntoFan x V E1 ds1 ∪ dartsetLeadsIntoFan x V E1 ds2 ∪
        affGt ({x} : Set V3) {v, w}) hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmin, rfl⟩
  intro f hf
  show (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ dartsetLeadsIntoFan x V E f)) ∧
      EventuallyRadial x (dartsetLeadsIntoFan x V E f) ∧
      sol x (dartsetLeadsIntoFan x V E f) =
        2 * Real.pi + ∑ᶠ y ∈ f, (azimFan x V E y.1 y.2 - Real.pi)
  have hEM : (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ dartsetLeadsIntoFan x V E f)) ∧
      EventuallyRadial x (dartsetLeadsIntoFan x V E f) :=
    eventally_measurable_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 f
      hfan hfan1
      ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
        hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
        hE1, hmin, hf⟩
  obtain ⟨hmeas, hrad⟩ := hEM
  refine ⟨hmeas, hrad, ?_⟩
  by_cases hfds : f = ds
  · rw [hfds]
    rw [hrep,
      SOL_DISJOINT_UNION x (dartsetLeadsIntoFan x V E1 ds1 ∪
        dartsetLeadsIntoFan x V E1 ds2) (affGt ({x} : Set V3) {v, w}) (min r1 r2)
        hr0pos hmsAB hmsW hdisjW hrAB hrsW,
      SOL_DISJOINT_UNION x (dartsetLeadsIntoFan x V E1 ds1)
        (dartsetLeadsIntoFan x V E1 ds2) (min r1 r2) hr0pos hmsA hmsB hdisjAB
        hrA hrB,
      hsol1, hsol2, SOL_AFF_GT_2_1 x v w hncvw,
      sumAzim_ds_eq_tx x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 hfan hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
          hE1⟩]
    linarith
  · have hf' : f ∈ (hypermapOfFan x V E hfan).faceSet \ {ds} := ⟨hf, hfds⟩
    set trF : Set (V3 × V3) → Set (V3 × V3) := fun s =>
      if h : (∃ g : Set (V3 × V3), ∃ z : V3 × V3,
          g = (hypermapOfFan x V E1 hfan1).face z ∧ z ∈ s)
      then Classical.choose h else ∅ with htrF
    have hL : dartsetLeadsIntoFan x V E1 (trF f) = dartsetLeadsIntoFan x V E f :=
      dartset_leads_into_fan_eq_fanadd x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20
        f30 f hfan hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
          hE1, ⟨hf, hfds⟩, hmin⟩
    have hD : trF f ∈ (((hypermapOfFan x V E1 hfan1).faceSet \ {ds1}) \ {ds2}) :=
      DOMAIN_TRANF_FACE_DELETE_DS x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 f
        hfan hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
          hE1, ⟨hf, hfds⟩⟩
    have hD' : trF f ∈ (hypermapOfFan x V E1 hfan1).faceSet := hD.1.1
    have hTf : trF f = (fun y : V3 × V3 => y) '' f :=
      tranf_eq_image_of_tran x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 f
        hfan hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
          hE1, ⟨hf, hfds⟩⟩
    have hsolE1 : sol x (dartsetLeadsIntoFan x V E1 (trF f)) =
        2 * Real.pi + ∑ᶠ y ∈ trF f, (azimFan x V E1 y.1 y.2 - Real.pi) :=
      (hcsa1 (trF f) hD').2.2
    rw [← hL, hsolE1, hTf, Set.image_id']
    rw [finsum_mem_congr rfl (fun y hy => by
      rw [azim_fanadd_eq x V E E1 ds f1 f2 f3 v u w ds1 ds2 f10 f20 f30 f y
        hfan hfan1
        ⟨hfanC, hcard, hfan80, hds, hds3, hsub, hf1f2, hf2f3, hf3ne, hf1v, hf2u,
          hf3w, hvu, huw, hwv, hsigma, hf1u, hf2w, hds1, hds2, hf10, hf20, hf30,
          hE1, ⟨hf, hfds⟩, hy⟩])]

end Kepler.Text
