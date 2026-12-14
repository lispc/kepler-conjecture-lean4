/-
Kepler.Text.Local.LA35.EjrcfjdAugNowrap — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.EjrcfjdW4Asm

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## EJRCFJD chain W4-bridge — the ternary augmented-carrier hypermap
witness (lane `ejrcfjd-dw-A-hs3-w1`, 2026-10-28)

The `HS`/`hHS` slot of `EJRCFJD_W4_ASSEMBLY_p35` (`IsHypE_p35 V (E ∪ {{v, w}}) HS`)
discharged from the frozen root `EJRCFJD_p35` signature: the five root
premises `hfan hv hw hwv hsub` plus the stack-conventional explicit
two-neighbour hypothesis `hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2` (the
W2-note surface: `LocalFan` does not force 2-regularity on all of `V`;
folding it in is the HOL-faithful residual, tracked upstream as W3a — the
banked binary `HS_EXISTS_p35` carries the same explicit premise).

Route (the gap-A sizing of the w4splice DELIVERY §5):
1. **Transplants** — the R-e block (`cardff-re-w1/re_block.lean`, whole-block)
   and the R-b span (LocalAuto35 `diagPlace_p35`/`eeAug*`/`azimSpec_rayShift_p35`
   /`collinear3_rayShift_p35`/`dartNonColl2_p35`, private upstream, absent from
   the frozen stack): from the five root premises these supply `hdiag`
   (diagonal off the edge set), both sector placements
   `0 < azim 0 u ρu x < azim 0 u ρu ιu` (`x` the opposite endpoint), the
   non-collinearity `¬ Collinear3 0 u x`, and the three-neighbour
   identifications `EE_p3 u (E ∪ {{v, w}}) = {ιu, ρu, x}`.
2. **`hs3NodeTab_p35`** — the per-node cyclic table: at every `u ∈ V` and
   neighbour `x`, both `azimCycle_p3` and `ivsAzimCycle_p3` stay inside the
   neighbour set and compose to the identity in both orders (`sigmaTable3_p35`
   at the two ternary nodes, the unconditional 2-element kit
   `azimCycle_pairEE_p35` at every interior node via `eeAugNe_p35`).
3. **`HS_EXISTS3_p35`** — the `Hypermap` assembly: the binary
   `nnMaps/nnInjOn/nnInvol + comp_eq_one` bookkeeping of `HS_EXISTS_p35`
   re-paid on the ternary dart set, with the involution data replaced by the
   two-sided composition identities of `hs3TabP_p35` (σ∘ι = ι∘σ = id at every
   node is exactly what makes nn and ff `BijOn`s and drives the per-dart
   `edge ∘ node ∘ face = id`).
-/

/-! ### Transplanted supply (verbatim upstream pieces; private there, absent
from the frozen LA35 stack) -/

/-- The diagonal endpoint is neither fan neighbour at the opposite node
(distinctness supply of the ternary neighbour table, from `hdiag`). -/
theorem hs3DiagNe_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    (hv : v ∈ V)
    (hdiag : ({v, w} : Set V3) ∉ E) :
    w ≠ rhoNode1 FF v ∧ w ≠ ivsRhoNode1 FF v := by
  obtain ⟨hdart, hpre, -, -, -, -⟩ := lfVertKit_p35 hfan hEE2 hv
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hE := kchDartInE_p35 hfan hdart
    rw [← hc] at hE
    exact hdiag hE
  · have hE := kchDartInE_p35 hfan hpre
    rw [← hc] at hE
    rw [Set.pair_comm] at hE
    exact hdiag hE

/-- The per-node cyclic-table predicate: at every node the `azimCycle_p3`
step and its `ivsAzimCycle_p3` inverse stay inside the neighbour set and
compose to the identity in both orders — the ternary generalization of the
binary involution content (`nnInvol_p35` family). -/
private def hs3TabP_p35 (V : Set V3) (E' : Set (Set V3)) : Prop :=
  ∀ u ∈ V, ∀ x ∈ EE_p3 u E',
    azimCycle_p3 (EE_p3 u E') 0 u x ∈ EE_p3 u E' ∧
    ivsAzimCycle_p3 (EE_p3 u E') 0 u x ∈ EE_p3 u E' ∧
    azimCycle_p3 (EE_p3 u E') 0 u
      (ivsAzimCycle_p3 (EE_p3 u E') 0 u x) = x ∧
    ivsAzimCycle_p3 (EE_p3 u E') 0 u
      (azimCycle_p3 (EE_p3 u E') 0 u x) = x

/-- **The ternary per-node cycle table** — `hs3TabP_p35` for the augmented
carrier: `sigmaTable3_p35` at the two ternary nodes (under the transplanted
sector placements), the unconditional two-element kit
`azimCycle_pairEE_p35` at every interior node (via `eeAugNe_p35`). -/
private theorem hs3NodeTab_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    {v w : V3}
    (hEEv : EE_p3 v (E ∪ {{v, w}}) = {ivsRhoNode1 FF v, rhoNode1 FF v, w})
    (hEEw : EE_p3 w (E ∪ {{v, w}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v})
    (hv : v ∈ V) (hw : w ∈ V)
    (hnc1v : ¬ Collinear3 0 v (rhoNode1 FF v))
    (hncpv : ¬ Collinear3 0 v (ivsRhoNode1 FF v))
    (hspv : ivsRhoNode1 FF v ≠ rhoNode1 FF v)
    (hsvv : w ≠ rhoNode1 FF v) (hwpv : w ≠ ivsRhoNode1 FF v)
    (hncav : ¬ Collinear3 0 v w)
    (hposv : 0 < azim 0 v (rhoNode1 FF v) w)
    (hltv : azim 0 v (rhoNode1 FF v) w < azim 0 v (rhoNode1 FF v) (ivsRhoNode1 FF v))
    (hnc1w : ¬ Collinear3 0 w (rhoNode1 FF w))
    (hncpw : ¬ Collinear3 0 w (ivsRhoNode1 FF w))
    (hspw : ivsRhoNode1 FF w ≠ rhoNode1 FF w)
    (hsvw : v ≠ rhoNode1 FF w) (hwpw : v ≠ ivsRhoNode1 FF w)
    (hncaw : ¬ Collinear3 0 w v)
    (hposw : 0 < azim 0 w (rhoNode1 FF w) v)
    (hltw : azim 0 w (rhoNode1 FF w) v < azim 0 w (rhoNode1 FF w) (ivsRhoNode1 FF w))
    (hVE : ⋃₀ E ⊆ V) (hVfin : V.Finite)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    hs3TabP_p35 V (E ∪ {{v, w}}) := by
  intro u hu x hx
  by_cases huv : u = v
  · subst huv
    rw [hEEv] at hx ⊢
    obtain ⟨hσs, hσa, hσpr, hιa, hιs, hιpr⟩ := sigmaTable3_p35 (u := u)
      (s := rhoNode1 FF u) (pr := ivsRhoNode1 FF u) (a := w)
      hnc1v hncpv hspv hsvv hwpv hncav hposv hltv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσpr]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inl rfl))
      · rw [hιpr]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inr rfl))
      · rw [hιpr, hσa]
      · rw [hσpr, hιs]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσs]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inr rfl))
      · rw [hιs]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · rw [hιs, hσpr]
      · rw [hσs, hιa]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσa]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · rw [hιa]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inl rfl))
      · rw [hιa, hσs]
      · rw [hσa, hιpr]
  · by_cases huw : u = w
    · subst huw
      rw [hEEw] at hx ⊢
      obtain ⟨hσs, hσa, hσpr, hιa, hιs, hιpr⟩ := sigmaTable3_p35 (u := u)
        (s := rhoNode1 FF u) (pr := ivsRhoNode1 FF u) (a := v)
        hnc1w hncpw hspw hsvw hwpw hncaw hposw hltw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hσpr]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inl rfl))
        · rw [hιpr]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inr rfl))
        · rw [hιpr, hσa]
        · rw [hσpr, hιs]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hσs]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inr rfl))
        · rw [hιs]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
        · rw [hιs, hσpr]
        · rw [hσs, hιa]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hσa]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
        · rw [hιa]; exact Set.mem_insert_iff.mpr (Or.inr (Or.inl rfl))
        · rw [hιa, hσs]
        · rw [hσa, hιpr]
    · -- interior node: the augmented neighbour set is the base one, and the
      -- two-element cycle kit applies unconditionally
      have hEEn : EE_p3 u (E ∪ {{v, w}}) = EE_p3 u E := eeAugNe_p35 huv huw
      rw [hEEn] at hx ⊢
      have hfinEE : (EE_p3 u E).Finite := eeFiniteOfSubVDart_p35 hVE hVfin
      obtain ⟨c, hcm, hcb, hS⟩ := exists_other_p35 hfinEE (hEE2 u hu) hx
      obtain ⟨h1, h2, h3, h4⟩ := azimCycle_pairEE_p35 hS (Ne.symm hcb)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1, hS]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
      · rw [h3, hS]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
      · rw [h3, h2]
      · rw [h1, h4]

/-- Dart decomposition on the ternary carrier: every dart is an ordered pair
(the `self_pairs` branch dies: every vertex carries a neighbour), with both
ends in `V` and each end in the other's neighbour set. -/
private theorem hs3DartEE_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) :
    ({d.1, d.2} : Set V3) ∈ E' ∧ d.1 ∈ V ∧ d.2 ∈ V ∧
      d.2 ∈ EE_p3 d.1 E' ∧ d.1 ∈ EE_p3 d.2 E' := by
  simp only [dartsOfHyp_p3, Set.mem_union, ordPairs_p3, selfPairs_p3,
    Set.mem_setOf_eq] at hd
  rcases hd with hord | hself
  · exact ⟨hord,
      hVE (Set.mem_sUnion_of_mem (Set.mem_insert_iff.mpr (Or.inl rfl)) hord),
      hVE (Set.mem_sUnion_of_mem
        (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) hord),
      hord, by show ({d.2, d.1} : Set V3) ∈ E'; rw [Set.pair_comm d.2 d.1]; exact hord⟩
  · exact absurd hself.2.2 (hEEne d.1 hself.2.1)

/-- The node map carries darts to darts (ternary carrier). -/
private theorem hs3NNmaps_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    (hvTab : hs3TabP_p35 V E') {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) :
    nnOfHyp_p3 0 V E' d ∈ dartsOfHyp_p3 E' V := by
  obtain ⟨hord, hd1V, hd2V, hEEab, -⟩ := hs3DartEE_p35 hVE hEEne hd
  rw [nnOfHyp_p3, if_pos hd]
  refine Set.mem_union_left _ ?_
  show ({d.1, azimCycle_p3 (EE_p3 d.1 E') 0 d.1 d.2} : Set V3) ∈ E'
  exact (hvTab d.1 hd1V d.2 hEEab).1

/-- The node map is injective on the ternary dart set (σ∘ι = id at every
node). -/
private theorem hs3NNinj_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    (hvTab : hs3TabP_p35 V E') :
    Set.InjOn (nnOfHyp_p3 0 V E') (dartsOfHyp_p3 E' V) := by
  intro a ha b hb hab
  obtain ⟨-, ha1V, -, hEEa, -⟩ := hs3DartEE_p35 hVE hEEne ha
  obtain ⟨-, hb1V, -, hEEb, -⟩ := hs3DartEE_p35 hVE hEEne hb
  rw [nnOfHyp_p3, if_pos ha, nnOfHyp_p3, if_pos hb, Prod.mk.injEq] at hab
  obtain ⟨h11, h22⟩ := hab
  rw [h11] at hEEa h22
  have hiv := congrArg (ivsAzimCycle_p3 (EE_p3 b.1 E') 0 b.1) h22
  rw [(hvTab b.1 hb1V a.2 hEEa).2.2.2, (hvTab b.1 hb1V b.2 hEEb).2.2.2] at hiv
  exact Prod.ext h11 hiv

/-- The node map is surjective on the ternary dart set (ι lands in the
neighbour set and σ∘ι = id). -/
private theorem hs3NNsurj_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    (hvTab : hs3TabP_p35 V E') {b : V3 × V3} (hb : b ∈ dartsOfHyp_p3 E' V) :
    ∃ a : V3 × V3, a ∈ dartsOfHyp_p3 E' V ∧ nnOfHyp_p3 0 V E' a = b := by
  obtain ⟨-, hb1V, -, hEEb, -⟩ := hs3DartEE_p35 hVE hEEne hb
  obtain ⟨c, e⟩ := b
  have hι := (hvTab c hb1V e hEEb).2.1
  have hpre : (c, ivsAzimCycle_p3 (EE_p3 c E') 0 c e) ∈ dartsOfHyp_p3 E' V :=
    Set.mem_union_left _ (by
      show ({c, ivsAzimCycle_p3 (EE_p3 c E') 0 c e} : Set V3) ∈ E'
      exact hι)
  refine ⟨(c, ivsAzimCycle_p3 (EE_p3 c E') 0 c e), hpre, ?_⟩
  rw [nnOfHyp_p3, if_pos hpre]
  show (c, azimCycle_p3 (EE_p3 c E') 0 c
      (ivsAzimCycle_p3 (EE_p3 c E') 0 c e)) = (c, e)
  rw [(hvTab c hb1V e hEEb).2.2.1]

/-- The face map carries darts to darts (ternary carrier). -/
private theorem hs3FFmaps_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    (hvTab : hs3TabP_p35 V E') {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) :
    ffOfHyp_p3 0 V E' d ∈ dartsOfHyp_p3 E' V := by
  obtain ⟨-, -, hd2V, -, hEEba⟩ := hs3DartEE_p35 hVE hEEne hd
  rw [ffOfHyp_p3, if_pos hd]
  refine Set.mem_union_left _ ?_
  show ({d.2, ivsAzimCycle_p3 (EE_p3 d.2 E') 0 d.2 d.1} : Set V3) ∈ E'
  exact (hvTab d.2 hd2V d.1 hEEba).2.1

/-- The face map is injective on the ternary dart set (ι∘σ = id at every
node). -/
private theorem hs3FFinj_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    (hvTab : hs3TabP_p35 V E') :
    Set.InjOn (ffOfHyp_p3 0 V E') (dartsOfHyp_p3 E' V) := by
  intro a ha b hb hab
  obtain ⟨-, ha1V, ha2V, -, hEEa⟩ := hs3DartEE_p35 hVE hEEne ha
  obtain ⟨-, hb1V, hb2V, -, hEEb⟩ := hs3DartEE_p35 hVE hEEne hb
  rw [ffOfHyp_p3, if_pos ha, ffOfHyp_p3, if_pos hb, Prod.mk.injEq] at hab
  obtain ⟨h11, h22⟩ := hab
  rw [h11] at hEEa h22
  have hiv := congrArg (azimCycle_p3 (EE_p3 b.2 E') 0 b.2) h22
  rw [(hvTab b.2 hb2V a.1 hEEa).2.2.1, (hvTab b.2 hb2V b.1 hEEb).2.2.1] at hiv
  exact Prod.ext hiv h11

/-- The face map is surjective on the ternary dart set (σ lands in the
neighbour set and ι∘σ = id). -/
private theorem hs3FFsurj_p35 {V : Set V3} {E' : Set (Set V3)}
    (hVE : ⋃₀ E' ⊆ V) (hEEne : ∀ u ∈ V, (EE_p3 u E') ≠ ∅)
    (hvTab : hs3TabP_p35 V E') {b : V3 × V3} (hb : b ∈ dartsOfHyp_p3 E' V) :
    ∃ a : V3 × V3, a ∈ dartsOfHyp_p3 E' V ∧ ffOfHyp_p3 0 V E' a = b := by
  obtain ⟨-, hb1V, -, hEEb, -⟩ := hs3DartEE_p35 hVE hEEne hb
  obtain ⟨c, e⟩ := b
  have hσ := (hvTab c hb1V e hEEb).1
  have hpre : (azimCycle_p3 (EE_p3 c E') 0 c e, c) ∈ dartsOfHyp_p3 E' V :=
    Set.mem_union_left _ (by
      show ({azimCycle_p3 (EE_p3 c E') 0 c e, c} : Set V3) ∈ E'
      rw [Set.pair_comm]
      exact hσ)
  refine ⟨(azimCycle_p3 (EE_p3 c E') 0 c e, c), hpre, ?_⟩
  rw [ffOfHyp_p3, if_pos hpre]
  show (c, ivsAzimCycle_p3 (EE_p3 c E') 0 c
      (azimCycle_p3 (EE_p3 c E') 0 c e)) = (c, e)
  rw [(hvTab c hb1V e hEEb).2.2.2]

/-- **EJRCFJD chain W4-bridge** — the augmented-carrier hypermap witness
exists at three-neighbour diagonal nodes: the ternary rendering of the banked
binary `HS_EXISTS_p35`, with the involution bookkeeping replaced by the
per-node cyclic tables (`hs3TabP_p35`: σ∘ι = ι∘σ = id drives the nn/ff
`BijOn`s and the per-dart `edge ∘ node ∘ face = id`).  Premises: the frozen
root `EJRCFJD_p35` signature five plus the stack-conventional explicit
two-neighbour hypothesis `hEE2` (the W3a surface; the binary carrier lemma
carries the same). -/
theorem HS_EXISTS3_p35 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∃ HS : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HS := by
  -- 0. the fan world
  obtain ⟨hLF, hconv⟩ := hfan
  have hVE : (⋃₀ E) ⊆ V := hLF.1.1
  have hVfin : V.Finite := hLF.1.2.2.1.1
  -- 1. the augmented carrier
  have hVE' : (⋃₀ (E ∪ {{v, w}})) ⊆ V := by
    intro z hz
    obtain ⟨e, he, hze⟩ := hz
    rcases he with hEe | hDe
    · exact hVE (Set.mem_sUnion_of_mem hze hEe)
    · rw [show e = ({v, w} : Set V3) from hDe, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hze
      rcases hze with hh | hh
      · exact hh ▸ hv
      · exact hh ▸ hw
  have hfinE' : (dartsOfHyp_p3 (E ∪ {{v, w}}) V).Finite :=
    dartsOfHyp_finite_p35 hVE' hVfin
  -- 2. the R-e / R-b transplants: hdiag and the two sector placements
  have hdiag : ({v, w} : Set V3) ∉ E := diagNotEdge_p35 ⟨hLF, hconv⟩ hv hw hwv hsub
  have hdiagW : ({w, v} : Set V3) ∉ E := by
    intro hc
    refine hdiag ?_
    rw [Set.pair_comm] at hc
    exact hc
  have hsubW : ∀ x ∈ FF, affGt ({0} : Set V3) {w, v} ⊆ wedgeInFanGt_p3 x E := by
    intro x hx z hz
    rw [Set.pair_comm] at hz
    exact hsub x hx hz
  obtain ⟨hncaw, hposw, hltw⟩ := diagPlace_p35 hLF hEE2 hv hw hwv hsub hdiag
  obtain ⟨hncav, hposv, hltv⟩ :=
    diagPlace_p35 hLF hEE2 hw hv (Ne.symm hwv) hsubW hdiagW
  -- 3. the ternary distinctness supply at both nodes
  obtain ⟨hsvv, hwpv⟩ := hs3DiagNe_p35 hLF hEE2 hv hdiag
  have hsvw : v ≠ rhoNode1 FF w := by
    have hE := kchDartInE_p35 hLF ((lfVertKit_p35 hLF hEE2 hw).1)
    intro hc
    refine hdiagW ?_
    rw [← hc] at hE
    exact hE
  have hwpw : v ≠ ivsRhoNode1 FF w := by
    have hE := kchDartInE_p35 hLF ((lfVertKit_p35 hLF hEE2 hw).2.1)
    intro hc
    refine hdiagW ?_
    rw [← hc] at hE
    rw [Set.pair_comm] at hE
    exact hE
  -- 4. the fan non-collinearity of ρ/ι at both nodes (types inferred; the
  -- annotated `have` form spins the unifier here — see DELIVERY note)
  have hnc1v := kchDartNonColl_p35 hLF ((lfVertKit_p35 hLF hEE2 hv).1)
  have hncpv := dartNonColl2_p35 hLF ((lfVertKit_p35 hLF hEE2 hv).2.1)
  have hnc1w := kchDartNonColl_p35 hLF ((lfVertKit_p35 hLF hEE2 hw).1)
  have hncpw := dartNonColl2_p35 hLF ((lfVertKit_p35 hLF hEE2 hw).2.1)
  have hspv : ivsRhoNode1 FF v ≠ rhoNode1 FF v :=
    Ne.symm ((lfVertKit_p35 hLF hEE2 hv).2.2.2.2.2)
  have hspw : ivsRhoNode1 FF w ≠ rhoNode1 FF w :=
    Ne.symm ((lfVertKit_p35 hLF hEE2 hw).2.2.2.2.2)
  -- 5. the three-neighbour identifications
  have hEEv : EE_p3 v (E ∪ {{v, w}}) = {ivsRhoNode1 FF v, rhoNode1 FF v, w} := by
    have h := eeAugThree_p35 (v := w) (w := v) hLF hEE2 hv (Ne.symm hwv) hsvv hwpv
    rw [show ((E ∪ {{w, v}} : Set (Set V3))) = (E ∪ {{v, w}}) from by
      rw [Set.pair_comm w v]] at h
    exact h
  have hEEw : EE_p3 w (E ∪ {{v, w}}) = {ivsRhoNode1 FF w, rhoNode1 FF w, v} :=
    eeAugThree_p35 hLF hEE2 hw hwv hsvw hwpw
  -- 6. every vertex carries a neighbour (kills the self_pairs branch)
  have hEEne : ∀ u ∈ V, (EE_p3 u (E ∪ {{v, w}})) ≠ ∅ := by
    intro u hu hc
    rcases Classical.em (u = v) with huv | huv
    · have hm : (rhoNode1 FF v) ∈ ({ivsRhoNode1 FF v, rhoNode1 FF v, w} : Set V3) :=
        Set.mem_insert_iff.mpr (Or.inr (Or.inl rfl))
      rw [huv, hEEv] at hc
      rw [hc] at hm
      exact Set.notMem_empty _ hm
    · rcases Classical.em (u = w) with huw | huw
      · have hm : (rhoNode1 FF w) ∈ ({ivsRhoNode1 FF w, rhoNode1 FF w, v} : Set V3) :=
          Set.mem_insert_iff.mpr (Or.inr (Or.inl rfl))
        rw [huw, hEEw] at hc
        rw [hc] at hm
        exact Set.notMem_empty _ hm
      · have h2 := hEE2 u hu
        have hc' : (EE_p3 u E) = ∅ := by rw [← eeAugNe_p35 huv huw]; exact hc
        rw [hc', Set.ncard_empty] at h2
        exact absurd h2 (by decide : ¬((0:ℕ) = 2))
  -- 7. the per-node cyclic table
  have hvTab : hs3TabP_p35 V (E ∪ {{v, w}}) :=
    hs3NodeTab_p35 hEEv hEEw hv hw hnc1v hncpv hspv hsvv hwpv hncav hposv hltv
      hnc1w hncpw hspw hsvw hwpw hncaw hposw hltw hVE hVfin hEE2
  -- 8. the Hypermap assembly (binary HS_EXISTS_p35 pattern)
  have hBijNN : Set.BijOn (nnOfHyp_p3 0 V (E ∪ {{v, w}}))
      (dartsOfHyp_p3 (E ∪ {{v, w}}) V) (dartsOfHyp_p3 (E ∪ {{v, w}}) V) :=
    ⟨fun d hd => hs3NNmaps_p35 hVE' hEEne hvTab hd,
      hs3NNinj_p35 hVE' hEEne hvTab,
      fun b hb => hs3NNsurj_p35 hVE' hEEne hvTab hb⟩
  have hBijFF : Set.BijOn (ffOfHyp_p3 0 V (E ∪ {{v, w}}))
      (dartsOfHyp_p3 (E ∪ {{v, w}}) V) (dartsOfHyp_p3 (E ∪ {{v, w}}) V) :=
    ⟨fun d hd => hs3FFmaps_p35 hVE' hEEne hvTab hd,
      hs3FFinj_p35 hVE' hEEne hvTab,
      fun b hb => hs3FFsurj_p35 hVE' hEEne hvTab hb⟩
  refine ⟨⟨hfinE'.toFinset, eePermOfHyp_p35 0 V (E ∪ {{v, w}}),
    permOfBijOn_p35 _ hBijNN, permOfBijOn_p35 _ hBijFF, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    show eeOfHyp_p3 0 V (E ∪ {{v, w}}) x = x
    exact eeOfHyp_apply_notmem_p35 0 V (E ∪ {{v, w}})
      (fun hc => hx ((finDartsMem_p35 hfinE').mpr hc))
  · intro x hx
    exact permOfBijOn_apply_notmem_p35
      (fun hc => hx ((finDartsMem_p35 hfinE').mpr hc))
  · intro x hx
    exact permOfBijOn_apply_notmem_p35
      (fun hc => hx ((finDartsMem_p35 hfinE').mpr hc))
  · refine Equiv.ext fun d => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hd : d ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V
    · obtain ⟨hord, hd1V, hd2V, hEEab, hEEba⟩ := hs3DartEE_p35 hVE' hEEne hd
      have hdart1 : ffOfHyp_p3 0 V (E ∪ {{v, w}}) d
          = (d.2, ivsAzimCycle_p3 (EE_p3 d.2 (E ∪ {{v, w}})) 0 d.2 d.1) := by
        rw [ffOfHyp_p3, if_pos hd]
      have hdart1m : (d.2, ivsAzimCycle_p3 (EE_p3 d.2 (E ∪ {{v, w}})) 0 d.2 d.1)
          ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
        rw [← hdart1]; exact hs3FFmaps_p35 hVE' hEEne hvTab hd
      have hdart2 : nnOfHyp_p3 0 V (E ∪ {{v, w}})
          (d.2, ivsAzimCycle_p3 (EE_p3 d.2 (E ∪ {{v, w}})) 0 d.2 d.1)
          = (d.2, d.1) := by
        rw [nnOfHyp_p3, if_pos hdart1m]
        exact congrArg (fun z : V3 => (d.2, z))
          ((hvTab d.2 hd2V d.1 hEEba).2.2.1)
      rw [permOfBijOn_apply_mem_p35 hd, hdart1,
        permOfBijOn_apply_mem_p35 hdart1m, hdart2]
      show eeOfHyp_p3 0 V (E ∪ {{v, w}}) (d.2, d.1) = d
      exact eeOfHyp_apply_mem_p35 0 V (E ∪ {{v, w}})
        (V_IN_DARTS_IMP_SWICH_SO_DO hd)
    · rw [permOfBijOn_apply_notmem_p35 hd]
      rw [permOfBijOn_apply_notmem_p35 hd]
      show eeOfHyp_p3 0 V (E ∪ {{v, w}}) d = d
      exact eeOfHyp_apply_notmem_p35 0 V (E ∪ {{v, w}}) hd
  · rw [IsHypE_p35]
    refine ⟨hfinE'.coe_toFinset, rfl, ?_, ?_⟩
    · funext d
      by_cases hd : d ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V
      · rw [permOfBijOn_apply_mem_p35 hd, nnOfHyp_p3, if_pos hd]
      · rw [permOfBijOn_apply_notmem_p35 hd, nnOfHyp_p3, if_neg hd]
    · funext d
      by_cases hd : d ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V
      · rw [permOfBijOn_apply_mem_p35 hd, ffOfHyp_p3, if_pos hd]
      · rw [permOfBijOn_apply_notmem_p35 hd, ffOfHyp_p3, if_neg hd]

-- ===== merged block: lane C2 (续135 M1 合并, 编排者) =====
/-! ## CE-aug wave（车道 `ejrcfjd-dw-CE-aug-w1`，2026-10-28）— C/E 槽口件

供出装配定理 `EJRCFJD_W4_ASSEMBLY_p35` 的三槽（`hfanAug`/`hdV`/`hdW`）。
三部分：

**PART R — `hdiag` 件移植**（cardff-re-w1 `re_block.lean` 逐字；依赖
`azimSpec_rayShift_p35` 逐字取自 cardff4-w1 kit_fixed6、`kchFFSubDart1_p35`
逐字取自 stack34/cardff5）。产出 `diagNotEdge_p35 : ({v, w} : Set V3) ∉ E`
——根五前提（`ConvexLocalFan` + `hsub`）直接推论。

**PART E — E 槽口的面原生核心**：`rhoNode1 FF v = ε(fun b => (v, b) ∈ FF)`，
面内以 `v` 为首坐标的 dart 存在 ⟹ 主 dart 落面（`Classical.epsilon_spec`，
无需唯一性）⟹ `kchDartInE_p35` 供 `{v, ρv} ∈ E` ⟹ 装配成
`(v, ρv) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V`。面成员前提
`FacePlacement = ∃ X ∈ FF, X.1 = v`（W3a sector-placement 根级供给）诚实
承入；`hEE2` 在手时经 `lfVertKit_p35` 全闭（`slotE_ofEE2_p35`）。

**PART C — C 槽口的 junk-exclusion 件**：`hfan7new` 的 V-单点支
（`e2 = {u}`）在「u 有 FF 尾 dart」前提下全闭：面尾 dart 的切片楔以 u 射线
为楔轴 ⟹ `u ∉ affGt {0} {v, w}`（`noRayOfFaceTail_p35`，仅消费
`wedgeMem_p35` 的共线支），锥代数渲染 + `pmSameRayKill_p35` 收掉其余方位。
e2 ∈ E 支（楔排除 + 平面论证）与 `hcol` 为 C 的精确剩余（见 DELIVERY）。
-/

/-! ### PART R — hdiag 件移植 -/

/-! ### PART E — E 槽口的面原生核心 -/

/-- **E 核心 1（ε 钉扎）**：面内存在以 `v` 为首坐标的 dart ⟹ 主 dart
`(v, rhoNode1 FF v)` 落面。`rhoNode1 FF v = ε(fun b => (v, b) ∈ FF)`，
`Classical.epsilon_spec` 直接供成员（无需唯一性）。 -/
private theorem rhoDartOfFaceMem_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v : V3}
    (hmem : ∃ X : V3 × V3, X ∈ FF ∧ X.1 = v) :
    (v, rhoNode1 FF v) ∈ FF := by
  obtain ⟨X, hX, hXv⟩ := hmem
  have hxv : (v, X.2) ∈ FF := by rw [← hXv]; exact hX
  exact Classical.epsilon_spec (p := fun z : V3 => (v, z) ∈ FF) ⟨X.2, hxv⟩

/-- **E 核心 2（装配形）**：FacePlacement + `LocalFan` ⟹ E 槽口。
`FacePlacement = ∃ X ∈ FF, X.1 = v` 是 W3a sector-placement 的根级供给
（诚实承入；`hEE2` 在手时由 `lfVertKit_p35.1` 直接供出）。 -/
private theorem slotE_ofFaceMem_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w : V3} (hfanL : LocalFan V E FF)
    (hmem : ∃ X : V3 × V3, X ∈ FF ∧ X.1 = v) :
    (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V := by
  have hd : (v, rhoNode1 FF v) ∈ FF := rhoDartOfFaceMem_p35 (V := V) (E := E) hmem
  refine Set.mem_union_left _ ?_
  show ({(v, rhoNode1 FF v).1, (v, rhoNode1 FF v).2} : Set V3) ∈ E ∪ {{v, w}}
  exact Set.mem_union_left _ (kchDartInE_p35 hfanL hd)

/-- **E 槽口（hEE2 全闭形）**：`hEE2` 在手时 `lfVertKit_p35.1` 供面成员，
E 槽口全闭。 -/
theorem slotE_ofEE2_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w : V3} (hfanL : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hv : v ∈ V) :
    (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
  slotE_ofFaceMem_p35 hfanL ⟨(v, rhoNode1 FF v),
    (lfVertKit_p35 hfanL hEE2 hv).1, rfl⟩

/-! ### PART C — junk-exclusion 件（V-单点支） -/

/-- 锥点渲染：`x ∈ affGe {0} {v, w}` ⟹ 非负系数组合。 -/
theorem affGePairRender_p35 {v w : V3} (hv0 : (0:V3) ≠ v) (hw0 : (0:V3) ≠ w)
    (hwv : w ≠ v) {x : V3} (hx : x ∈ affGe ({0} : Set V3) ({v, w} : Set V3)) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v + t • w := by
  rw [affGe, Set.mem_setOf_eq, Affsign] at hx
  obtain ⟨f, hfin, hval, hsgn, hsum⟩ := hx
  have h3 : hfin.toFinset = ({(0:V3), v, w} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0n : (0:V3) ∉ ({v, w} : Finset V3) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hv0 h'
    · exact hw0 (Finset.mem_singleton.mp h')
  have hvn : (v:V3) ∉ ({w} : Finset V3) := fun h =>
    hwv (Finset.mem_singleton.mp h).symm
  have hsumV : ∑ q ∈ hfin.toFinset, f q • q
      = f (0:V3) • (0:V3) + f v • v + f w • w := by
    rw [h3, Finset.sum_insert h0n, Finset.sum_insert hvn, Finset.sum_singleton]
    simp [add_assoc]
  have hsumS : ∑ q ∈ hfin.toFinset, f q = f (0:V3) + f v + f w := by
    rw [h3, Finset.sum_insert h0n, Finset.sum_insert hvn, Finset.sum_singleton]
    ring
  rw [hsumV] at hval
  refine ⟨f v, f w, hsgn v (by simp), hsgn w (by simp), ?_⟩
  rw [hval]
  simp [add_assoc]

/-- 严格锥成员：正系数组合落在开锥 `affGt {0} {v, w}`。 -/
theorem affGtPairOfSums_p35 {v w : V3} (hv0 : (0:V3) ≠ v) (hw0 : (0:V3) ≠ w)
    (hwv : w ≠ v) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : V3)
    (hx : x = s • v + t • w) :
    x ∈ affGt ({0} : Set V3) ({v, w} : Set V3) := by
  simp only [affGt, Set.mem_setOf_eq, Affsign]
  have hfin : (({(0:V3)} : Set V3) ∪ ({v, w} : Set V3)).Finite := by simp
  have h3 : hfin.toFinset = ({(0:V3), v, w} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0n : (0:V3) ∉ ({v, w} : Finset V3) := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hv0 h'
    · exact hw0 (Finset.mem_singleton.mp h')
  have hvn : (v:V3) ∉ ({w} : Finset V3) := fun h =>
    hwv (Finset.mem_singleton.mp h).symm
  refine ⟨fun z => if z = v then s else if z = w then t else 1 - s - t, hfin,
    ?_, ?_, ?_⟩
  · rw [h3, Finset.sum_insert h0n, Finset.sum_insert hvn, Finset.sum_singleton]
    show x = (if (0:V3) = v then s else if (0:V3) = w then t else 1 - s - t) • (0:V3)
        + ((if (v:V3) = v then s else if (v:V3) = w then t else 1 - s - t) • v
          + (if (w:V3) = v then s else if (w:V3) = w then t else 1 - s - t) • w)
    rw [if_neg hv0, if_neg hw0, if_pos rfl, if_neg hwv, if_pos rfl, hx]
    simp
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h1 | h1
    · rw [h1]
      show 0 < (if (v:V3) = v then s else if (v:V3) = w then t else 1 - s - t)
      rw [if_pos rfl]
      exact hs
    · rw [h1]
      show 0 < (if (w:V3) = v then s else if (w:V3) = w then t else 1 - s - t)
      rw [if_neg hwv, if_pos rfl]
      exact ht
  · rw [h3, Finset.sum_insert h0n, Finset.sum_insert hvn, Finset.sum_singleton]
    show (if (0:V3) = v then s else if (0:V3) = w then t else 1 - s - t)
        + ((if (v:V3) = v then s else if (v:V3) = w then t else 1 - s - t)
          + (if (w:V3) = v then s else if (w:V3) = w then t else 1 - s - t)) = 1
    rw [if_neg hv0, if_neg hw0, if_pos rfl, if_neg hwv, if_pos rfl]
    ring

/-- 单点锥渲染：`x ∈ affGe {0} {u}` ⟹ `x = r • u`，`r ≥ 0`。 -/
theorem affGeOneRender_p35 {u : V3} (hu0 : (0:V3) ≠ u)
    {x : V3} (hx : x ∈ affGe ({0} : Set V3) ({u} : Set V3)) :
    ∃ r : ℝ, 0 ≤ r ∧ x = r • u := by
  rw [affGe, Set.mem_setOf_eq, Affsign] at hx
  obtain ⟨f, hfin, hval, hsgn, hsum⟩ := hx
  have h3 : hfin.toFinset = ({(0:V3), u} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0n : (0:V3) ∉ ({u} : Finset V3) := fun h => hu0 (Finset.mem_singleton.mp h)
  have hsumV : ∑ q ∈ hfin.toFinset, f q • q = f (0:V3) • (0:V3) + f u • u := by
    rw [h3, Finset.sum_insert h0n, Finset.sum_singleton]
  rw [hsumV] at hval
  refine ⟨f u, hsgn u (by simp), ?_⟩
  rw [hval]
  simp

/-- 零向量在双点锥中：`0 ∈ affGe {0} {v, w}`。 -/
theorem zeroMemConePair_p35 {v w : V3} (hv0 : (0:V3) ≠ v) (hw0 : (0:V3) ≠ w)
    (hwv : w ≠ v) :
    (0:V3) ∈ affGe ({0} : Set V3) ({v, w} : Set V3) :=
  kchMemAffGePair_p35 (x := (0:V3)) (u := v) (v := w) (s := 0) (t := 0)
    hv0 hw0 (Ne.symm hwv) (by norm_num) (by norm_num) (by simp)

/-- 零向量在单点锥中：`0 ∈ affGe {0} {u}`。 -/
theorem zeroMemConeOne_p35 {u : V3} (hu0 : (0:V3) ≠ u) :
    (0:V3) ∈ affGe ({0} : Set V3) ({u} : Set V3) := by
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  have hfin : (({(0:V3)} : Set V3) ∪ ({u} : Set V3)).Finite := by simp
  have h3 : hfin.toFinset = ({(0:V3), u} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  have h0n : (0:V3) ∉ ({u} : Finset V3) := fun h => hu0 (Finset.mem_singleton.mp h)
  refine ⟨fun z => if z = u then 0 else 1, hfin, ?_, ?_, ?_⟩
  · rw [h3, Finset.sum_insert h0n, Finset.sum_singleton]
    show (0:V3) = (if (0:V3) = u then 0 else 1) • (0:V3)
        + (if (u:V3) = u then 0 else 1) • u
    rw [if_neg hu0, if_pos rfl]
    simp
  · intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    simp
  · rw [h3, Finset.sum_insert h0n, Finset.sum_singleton]
    show (if (0:V3) = u then 0 else 1) + (if (u:V3) = u then 0 else 1) = 1
    rw [if_neg hu0, if_pos rfl]
    norm_num

/-- 空 apex 锥塌缩为原点：`affGe {0} ∅ = {0}`（集合形式）。 -/
theorem affGeEmptySet_p35 :
    affGe ({0} : Set V3) (∅ : Set V3) = ({(0:V3)} : Set V3) := by
  ext q
  rw [Set.mem_singleton_iff]
  constructor
  · intro hq
    rw [affGe, Set.mem_setOf_eq, Affsign] at hq
    obtain ⟨f, hfin, hval, -, hsum⟩ := hq
    have h3 : hfin.toFinset = ({(0:V3)} : Finset V3) := by
      ext z
      simp
    rw [h3, Finset.sum_singleton] at hval hsum
    rw [hval, hsum]
    simp
  · intro hq
    rw [hq]
    simp only [affGe, Set.mem_setOf_eq, Affsign]
    have hfin : (({(0:V3)} : Set V3) ∪ (∅ : Set V3)).Finite := by simp
    have h3 : hfin.toFinset = ({(0:V3)} : Finset V3) := by
      ext z
      simp
    refine ⟨fun z => if z = (0:V3) then 1 else 0, hfin, ?_, ?_, ?_⟩
    · rw [h3, Finset.sum_singleton]
      show (0:V3) = (if (0:V3) = 0 then 1 else 0) • (0:V3)
      rw [if_pos rfl]
      simp
    · intro z hz
      exact absurd hz (Set.notMem_empty z)
    · rw [h3, Finset.sum_singleton]
      show (if (0:V3) = 0 then 1 else 0) = 1
      rw [if_pos rfl]

/-- 单点锥落双点锥：`affGe {0} {v} ⊆ affGe {0} {v, w}`。 -/
theorem coneOneSubsetConePair_p35 {v w : V3} (hv0 : (0:V3) ≠ v)
    (hw0 : (0:V3) ≠ w) (hwv : w ≠ v) :
    affGe ({0} : Set V3) ({v} : Set V3) ⊆ affGe ({0} : Set V3) ({v, w} : Set V3) := by
  intro x hx
  obtain ⟨r, hr, hx⟩ := affGeOneRender_p35 hv0 hx
  exact kchMemAffGePair_p35 (x := (0:V3)) (u := v) (v := w) (s := r) (t := 0)
    hv0 hw0 (Ne.symm hwv) hr (by norm_num) (by rw [hx]; simp)

/-- **C junk-exclusion 核心**：`u` 是某 FF dart 的尾 ⟹ u 射线不在对角开锥内
（面尾 dart 的切片楔以 u 为轴，`wedgeMem_p35` 的共线支直接排除）。 -/
theorem noRayOfFaceTail_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w u : V3} (hfan : ConvexLocalFan V E FF)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    {b : V3} (hd : (u, b) ∈ FF) :
    u ∉ affGt ({0} : Set V3) ({v, w} : Set V3) := by
  obtain ⟨hLF, hconv⟩ := hfan
  have hc2 := twoNbrOfDart_p35 hconv hd
  have hu := hsub (u, b) hd
  rw [wedgeUnpackPair_p35 (a := u) (b := b) hc2] at hu
  intro huA
  obtain ⟨hnc, -, -⟩ := wedgeMem_p35 (hu huA)
  exact hnc (collinear3_pair_right (v0 := (0:V3)) (v1 := u) (x := u) rfl)

/-- E 的边有面尾 dart：`{u, z} ∈ E` ⟹ 存在以 `u` 为尾的 FF dart
（`Dih2k` 覆盖：真 dart ∈ FF ∪ node '' FF，node 像首坐标 = d.1）。 -/
theorem tailOfEdge_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfanL : LocalFan V E FF) {u z : V3} (he : ({u, z} : Set V3) ∈ E) :
    ∃ b : V3, (u, b) ∈ FF := by
  obtain ⟨hF, x0, hx0d, hFF, hdih, htwo⟩ := hfanL
  have hdih2 := hdih
  obtain ⟨_, hunion, _, _, _⟩ := hdih
  have hcoe : ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hF)) : Set (V3 × V3)) = Fan.dart1OfFan V E :=
    hypermapOfFan_darts_p35 hF
  have hd1 : (u, z) ∈ Fan.dart1OfFan V E := by
    show ({(u, z).1, (u, z).2} : Set V3) ∈ E
    exact he
  have hU := hunion x0 hx0d
  rw [← hFF] at hU
  have hmemU : (u, z) ∈ FF ∪
      (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hF)) '' FF := by
    rw [hU, hcoe]
    exact hd1
  rcases hmemU with hA | hB
  · exact ⟨z, hA⟩
  · obtain ⟨d, hdFF, hd'eq⟩ := hB
    have hd1' : d ∈ Fan.dart1OfFan V E :=
      kchFFSubDart1_p35 ⟨hF, x0, hx0d, hFF, hdih2, htwo⟩ hdFF
    have hnode := hypermapOfFan_node_apply_p35 hF d
    rw [if_pos hd1'] at hnode
    rw [hnode] at hd'eq
    rw [Prod.mk.injEq] at hd'eq
    have hdu : d = (u, d.2) := by
      rw [Prod.mk.injEq]
      exact ⟨hd'eq.1, rfl⟩
    exact ⟨d.2, hdu ▸ hdFF⟩

/-- hEE2 的边供给：每顶点有边。 -/
theorem edgeOfVertex_p35 {V : Set V3} {E : Set (Set V3)} {u : V3}
    (h2 : (EE_p3 u E).ncard = 2) : ∃ z : V3, ({u, z} : Set V3) ∈ E := by
  by_cases hne : (EE_p3 u E) = ∅
  · rw [hne, Set.ncard_empty] at h2
    exact absurd h2 (by norm_num)
  · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ⟨z, hz⟩

/-- **C junk-exclusion（V-单点支全闭）**：`u ∈ V` 有边 ⟹ 增广 fan7 的
单点支成立：`affGe {0} {v,w} ∩ affGe {0} {u} = affGe {0} ({v,w} ∩ {u})`。
`u ∉ {v,w}` 支 = 渲染 + 射线归位（`pmSameRayKill_p35`）+ 楔排除；
`u ∈ {v,w}` 支 = 纯锥代数。此件 + e2 ∈ E 支（楔排除 + 平面论证，剩余）+
`hcol` 合成 `hfan7new`。 -/
theorem fan7AugSingletonKill_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w u : V3} (hfan : ConvexLocalFan V E FF)
    (hv : v ∈ V) (hw : w ∈ V) (hu : u ∈ V) (hwv : v ≠ w) (huv : u ≠ v) (huw : u ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hedge : ∃ z : V3, ({u, z} : Set V3) ∈ E) :
    affGe ({0} : Set V3) ({v, w} : Set V3) ∩ affGe ({0} : Set V3) ({u} : Set V3)
      = affGe ({0} : Set V3) (({v, w} : Set V3) ∩ ({u} : Set V3)) := by
  have hF : Kepler.Text.Fan.FAN 0 V E := hfan.1.1
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  have hv0 : (0:V3) ≠ v := fun hc => h0V (hc ▸ hv)
  have hw0 : (0:V3) ≠ w := fun hc => h0V (hc ▸ hw)
  have hu0 : (0:V3) ≠ u := fun hc => h0V (hc ▸ hu)
  obtain ⟨zu, hzu⟩ := hedge
  obtain ⟨b, hdb⟩ := tailOfEdge_p35 hfan.1 hzu
  have hnoray := noRayOfFaceTail_p35 hfan hsub hdb
  have huv' : v ≠ u := fun hc => huv hc.symm
  have huw' : w ≠ u := fun hc => huw hc.symm
  ext x
  by_cases huab : u ∈ ({v, w} : Set V3)
  · -- u ∈ {v, w}：纯锥代数
    rcases Set.mem_insert_iff.mp huab with hue | hue
    · -- u = v
      have hue' : u = v := hue
      have hint2 : ({v, w} : Set V3) ∩ ({u} : Set V3) = ({u} : Set V3) := by
        rw [hue']
        ext q
        simp
      rw [hint2]
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, hxu⟩
        exact hxu
      · intro hxu
        rw [hue'] at hxu ⊢
        exact ⟨coneOneSubsetConePair_p35 hv0 hw0 (Ne.symm hwv) hxu, hxu⟩
    · -- u = w
      have hue' : u = w := Set.mem_singleton_iff.mp hue
      have hint2 : ({v, w} : Set V3) ∩ ({u} : Set V3) = ({u} : Set V3) := by
        rw [hue']
        ext q
        simp
      rw [hint2]
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, hxu⟩
        exact hxu
      · intro hxu
        rw [hue'] at hxu ⊢
        rw [Set.pair_comm v w]
        exact ⟨coneOneSubsetConePair_p35 hw0 hv0 hwv hxu, hxu⟩
  · -- u ∉ {v, w}：RHS 塌缩为 {0}，LHS 射线归位排除
    have hint : ({v, w} : Set V3) ∩ ({u} : Set V3) = (∅ : Set V3) := by
      ext q
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.notMem_empty]
      constructor
      · rintro ⟨hIn, h2⟩
        rcases hIn with h1 | h1
        · subst h2
          apply huab
          rw [h1]
          simp
        · subst h2
          apply huab
          rw [h1]
          simp
      · exact fun h2 => h2.elim
    rw [hint, affGeEmptySet_p35]
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxu⟩
      obtain ⟨s, t, hs0, ht0, hx⟩ := affGePairRender_p35 hv0 hw0 (Ne.symm hwv) hx
      obtain ⟨r, hr0, hxu⟩ := affGeOneRender_p35 hu0 hxu
      rcases eq_or_lt_of_le hr0 with hr | hr
      · -- r = 0 ⟹ x = 0
        rw [hxu, ← hr, zero_smul]
      · -- r > 0：u 归入对角锥，非负系数 u = (r⁻¹*s)•v + (r⁻¹*t)•w
        have huinv : u = r⁻¹ • x := by
          rw [hxu, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
        have huval : u = (r⁻¹ * s) • v + (r⁻¹ * t) • w := by
          rw [huinv, hx, smul_add, smul_smul, smul_smul]
        rcases Classical.em (s = 0) with hs | hs
        · rcases Classical.em (t = 0) with ht | ht
          · -- u = 0 ⟹ x = 0
            rw [hxu, huval, hs, ht, mul_zero, zero_smul, zero_smul, add_zero,
              smul_zero]
          · -- u = (r⁻¹ * t) • w：pmSameRayKill
            rw [hs, mul_zero, zero_smul, zero_add] at huval
            exact (pmSameRayKill_p35 (v := w) (u := u) hF hw hu huw'
              (Ne.symm hw0) ⟨r⁻¹ * t,
                mul_pos (inv_pos.mpr hr) (lt_of_le_of_ne ht0 (Ne.symm ht)), by
                rw [sub_zero, sub_zero]; exact huval⟩).elim
        · rcases Classical.em (t = 0) with ht | ht
          · -- u = (r⁻¹ * s) • v：pmSameRayKill
            rw [ht, mul_zero, zero_smul, add_zero] at huval
            exact (pmSameRayKill_p35 (v := v) (u := u) hF hv hu huv'
              (Ne.symm hv0) ⟨r⁻¹ * s,
                mul_pos (inv_pos.mpr hr) (lt_of_le_of_ne hs0 (Ne.symm hs)), by
                rw [sub_zero, sub_zero]; exact huval⟩).elim
          · -- 两系数皆正：u ∈ 开锥，楔排除
            exact absurd (affGtPairOfSums_p35 hv0 hw0 (Ne.symm hwv)
              (mul_pos (inv_pos.mpr hr) (lt_of_le_of_ne hs0 (Ne.symm hs)))
              (mul_pos (inv_pos.mpr hr) (lt_of_le_of_ne ht0 (Ne.symm ht))) u huval)
              hnoray
    · intro hx
      subst hx
      exact ⟨zeroMemConePair_p35 hv0 hw0 (Ne.symm hwv), zeroMemConeOne_p35 hu0⟩

-- DISCHARGES（ejrcfjd-dw-CE-aug-w1，2026-10-28）：
-- PART R：`diagNotEdge_p35`（hdiag 槽）——根五前提直出，cardff-re-w1
--   re_block.lean 逐字移植（含 azimSpec_rayShift_p35 / kchFFSubDart1_p35）。
-- PART E：`slotE_ofFaceMem_p35`（E 槽口，FacePlacement 前提下闭）+
--   `slotE_ofEE2_p35`（hEE2 全闭形）。
-- PART C：`fan7AugSingletonKill_p35`（hfan7new 的 V-单点支全闭）。
-- 剩余（见 DELIVERY.md）：hcol、hfan7new 的 e2 ∈ E 支、FacePlacement。


-- ===== merged block: lane N (续135 M1 合并, 编排者) =====
/-! ## NOWRAP 装配波（lane `ejrcfjd-dw-N-nowrap-w1`，2026-10-28）

路线裁定（续 132）的执行：`EJRCFJD_W4_ASSEMBLY_p35` 的 kch 槽对一般切片为假，
本波把 `hnowrap` 改由原扇凸性 + fan7 直供——单步回卷角点的扇论排除
（HOL `MONO_AZIM_AS_BTA_I` ll:6687–6850 的机制：对径开半平面 ⟹ 线段穿轴
⟹ 穿点 ∈ `aff_ge {0} {x,y}` ⟹ fan7 射线-棱锥交零 ⟹ 穿点 = 0 ⟹ 共线矛盾）
+ 去 kch/hsgn 的窗口装配。

诚实定尺（GATE-B 残差）：HOL 在 `AFF_IN_TWO_PARTS` 后半（穿点落 `(0,u)` 轴
**负**射线支）由 KCHMAMG 平面化（ll:6790–6927）闭合；纯 fan7 前提下该支
**不被排除**（穿点在负射线 ⟺ `-u ∈ aff_gt {0} {x,y}`，与 FAN 相容——显式
反例 u = e₁, b = e₂, x = -u-b, y = -2u+b 满足全部局部前提）。故角点杀
`nwCornerKill_p35` 携带显式对径前提 `hanti`（`-u ∉ aff_gt {0} {x,y}`，逐
dart 形），`nwNoWrapOfWindow_p35` 按步承接；该前提在消费端须由更深层的原扇
凸性理论供给，即 KCHMAMG 残差的显式接缝。 -/

/-- `Affsign` 的符号单调（同一见证）：`0 <` 系数面 ⊆ `0 ≤` 系数面。 -/
private theorem nwAffsignMono_p35 {s t : Set V3} {z : V3}
    (h : Affsign (fun x : ℝ => 0 < x) s t z) :
    Affsign (fun x : ℝ => 0 ≤ x) s t z := by
  obtain ⟨f, hfin, hv, hpos, hone⟩ := h
  exact ⟨f, hfin, hv, fun w hw => le_of_lt (hpos w hw), hone⟩

/-- `affGe {0} ∅ = {0}` 的消费形：成员即零。 -/
private theorem nwAffGeEmptyEq_p35 {z : V3}
    (h : z ∈ affGe ({(0:V3)} : Set V3) (∅ : Set V3)) : z = 0 := by
  simp only [affGe, Set.mem_setOf_eq, Affsign] at h
  obtain ⟨f, hfin, hv, -, hone⟩ := h
  have h1 : hfin.toFinset = ({(0:V3)} : Finset V3) := by
    ext w
    simp [hfin.mem_toFinset]
  rw [h1, Finset.sum_singleton] at hv hone
  rw [hv, hone]
  simp

/-- 单点基/单点带号的 `affGe {0} {u}` 成员构造：`c ≥ 0` 时 `c•u` 落
`u`-闭射线。 -/
private theorem nwMemAffGeSingle_p35 {u : V3} (c : ℝ) (hc : 0 ≤ c) (h0u : 0 ≠ u) :
    c • u ∈ affGe ({(0:V3)} : Set V3) ({u} : Set V3) := by
  have hfin : ({(0:V3)} ∪ {u} : Set V3).Finite :=
    Set.Finite.insert (0:V3) (Set.finite_singleton u)
  have h2 : hfin.toFinset = ({(0:V3), u} : Finset V3) := by
    ext w
    simp [hfin.mem_toFinset, h0u]
    tauto
  refine ⟨fun w => if w = u then c else 1 - c, hfin, ?_, ?_, ?_⟩
  · rw [h2, Finset.sum_insert (show (0:V3) ∉ ({u} : Finset V3) from by simp [h0u]),
      Finset.sum_singleton]
    show c • u = (if (0:V3) = u then c else 1 - c) • (0:V3)
        + (if (u:V3) = u then c else 1 - c) • u
    rw [if_neg h0u, if_pos rfl]
    module
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    rcases hw with rfl
    show 0 ≤ (if (w:V3) = w then c else 1 - c)
    rw [if_pos rfl]
    exact hc
  · rw [h2, Finset.sum_insert (show (0:V3) ∉ ({u} : Finset V3) from by simp [h0u]),
      Finset.sum_singleton]
    show (if (0:V3) = u then c else 1 - c) + (if (u:V3) = u then c else 1 - c) = 1
    rw [if_neg h0u, if_pos rfl]
    ring

/-- 载体 dart 的边提取（`ord_pairs` 支直读，`self_pairs` 支由 `a ≠ b` 排除）。 -/
private theorem nwEdgeOfDart_p35 {E : Set (Set V3)} {V : Set V3} {a b : V3}
    (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b) : {a, b} ∈ E := by
  rcases hd with hord | hself
  · simp only [dartsOfHyp_p3, Set.mem_union, ordPairs_p3, Set.mem_setOf_eq] at hord
    exact hord
  · simp only [dartsOfHyp_p3, Set.mem_union, selfPairs_p3, Set.mem_setOf_eq] at hself
    exact absurd hself.1 hab

/-- **角点杀（fan7 直供，GATE-B 残差显式定尺）** — HOL `MONO_AZIM_AS_BTA_I`
ll:6687–6850 的扇论排除。回卷角点（`x` 落 `b` 反向开半平面、`y` 落 `b` 开
锥，同落 `(0,u,b)` 面）下线段 `xy` 必穿 `(0,u)` 轴线：穿点 `z = α•x + β•y`
（`α, β > 0`）落 `u`-线。正射线支：`z ∈ aff_ge {0} {u} ∩ aff_ge {0} {x,y}`
经 fan7（`{u}` 单射边由顶点 `u ∈ V` 自动入 fan7 边域，`{x,y}` 为增广边）交
出 `aff_ge {0} ∅ = {0}`，穿点 = 0，`¬Collinear3 0 x y` 排之。负射线支：
`z` 落负射线 ⟺ `-u ∈ aff_gt {0} {x,y}`，由 `hanti` 排除——该支在 flyspeck
中由 KCHMAMG 平面化闭合，纯 fan7 不备。 -/
theorem nwCornerKill_p35 {V : Set V3} {E' : Set (Set V3)} {u b x y : V3}
    (hu0 : u ≠ 0) (hb : ¬ Collinear3 0 u b)
    (hx : ¬ Collinear3 0 u x) (hy : ¬ Collinear3 0 u y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) (hncxy : ¬ Collinear3 0 x y)
    (hpi : azim 0 u b x = Real.pi) (hze : azim 0 u b y = 0)
    (huV : u ∈ V) (hxyE : {x, y} ∈ E')
    (huxy : u ∉ ({x, y} : Set V3))
    (hfan7 : Kepler.Text.Fan.fan7 0 V E')
    (hanti : (-u) ∉ affGt ({(0:V3)} : Set V3) ({x, y} : Set V3)) : False := by
  have hb0 : b ≠ 0 := by
    intro hz
    apply hb
    rw [hz]
    exact (collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := (0:V3)) hu0).mpr
      ⟨0, by rw [zero_smul, sub_self]⟩
  have hbu : b ≠ u := by
    intro hz
    apply hb
    rw [hz]
    exact collinear3_pair_right (v0 := (0:V3)) (v1 := u) (x := u) rfl
  -- y 侧渲染（b 开锥，t > 0）
  obtain ⟨sy, ty, hry, hty⟩ := monoStepRender0_p35 hu0 hb0 hbu hb hy hze
  simp only [sub_zero] at hry
  -- x 侧渲染（π 侧）+ b-系数负号
  obtain ⟨sx, tx, hrx⟩ := pmRenderPi_p35 (a := u) (b := b) (x := x) hu0 hb0 hb hpi
  simp only [sub_zero] at hrx
  have htxne : tx ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hrx
    exact hx ((collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := x) hu0).mpr
      ⟨sx, by rw [sub_zero, sub_zero]; exact hrx⟩)
  have htxneg : tx < 0 := by
    rcases lt_or_gt_of_ne htxne with h | h
    · exact h
    · exfalso
      have hrw : x - 0 = tx • (b - 0) + sx • (u - 0) := by
        simp only [sub_zero]
        rw [hrx]
        module
      have hmem : x ∈ affGt ({(0:V3), u} : Set V3) ({b} : Set V3) := by
        rw [affGt_pair_iff (v0 := (0:V3)) (v1 := u) (x := b) (y := x)
          (Ne.symm hu0) hb0 hbu]
        exact ⟨tx, h, sx, hrw⟩
      have hz0 : azim 0 u b x = 0 :=
        (azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := u) (w := b) (x := x) hb hx).mpr hmem
      rw [hpi] at hz0
      exact Real.pi_ne_zero hz0
  -- 穿点构造：z = α•x + β•y，b-系数相消，z 落 u-线
  set d : ℝ := ty - tx with hddef
  have hdpos : 0 < d := by rw [hddef]; linarith
  set α : ℝ := ty / d with hαdef
  set β : ℝ := -tx / d with hβdef
  have hα : 0 < α := div_pos hty hdpos
  have hβ : 0 < β := div_pos (neg_pos.mpr htxneg) hdpos
  have hzero : α * tx + β * ty = 0 := by
    rw [hαdef, hβdef]
    field_simp
    ring
  set c0 : ℝ := α * sx + β * sy with hc0def
  have hzEq : α • x + β • y = c0 • u := by
    rw [hrx, hry]
    have hsplit : α • (sx • u + tx • b) + β • (sy • u + ty • b)
        = (α * sx + β * sy) • u + (α * tx + β * ty) • b := by
      simp only [smul_add, smul_smul]
      module
    rw [hsplit, hzero, zero_smul, add_zero]
  -- {x,y} 开锥成员（两支共用）
  have hmemXYgt : α • x + β • y ∈ affGt ({(0:V3)} : Set V3) ({x, y} : Set V3) := by
    rw [triMemAffGt_p35 (v0 := (0:V3)) hx0 hy0 hxy]
    refine ⟨α, β, hα, hβ, ?_⟩
    rw [sub_zero]
    module
  have hmemXY : α • x + β • y ∈ affGe ({(0:V3)} : Set V3) ({x, y} : Set V3) :=
    nwAffsignMono_p35 hmemXYgt
  rcases le_or_gt 0 c0 with hc0ge | hc0lt
  · -- 正射线支：fan7 交零 ⟹ 穿点 = 0 ⟹ 共线矛盾
    have hzmemU : c0 • u ∈ affGe ({(0:V3)} : Set V3) ({u} : Set V3) :=
      nwMemAffGeSingle_p35 c0 hc0ge (Ne.symm hu0)
    rw [← hzEq] at hzmemU
    have hfanI := hfan7 ({u} : Set V3)
      (Set.mem_union_right _ (Set.mem_setOf.mpr ⟨u, huV, rfl⟩))
      ({x, y} : Set V3) (Set.mem_union_left _ hxyE)
    have hcap : ({u} : Set V3) ∩ ({x, y} : Set V3) = (∅ : Set V3) := by
      ext w
      simp [huxy]
    rw [hcap] at hfanI
    have hzint : α • x + β • y ∈ affGe ({(0:V3)} : Set V3) ({u} : Set V3) ∩
        affGe ({(0:V3)} : Set V3) ({x, y} : Set V3) := ⟨hzmemU, hmemXY⟩
    rw [hfanI] at hzint
    have hz0 : α • x + β • y = (0:V3) := nwAffGeEmptyEq_p35 hzint
    have hkey : α • x = -(β • y) := by
      rw [eq_neg_iff_add_eq_zero]
      exact hz0
    have hxs : x - 0 = (-(β/α)) • (y - 0) := by
      rw [sub_zero, sub_zero]
      rw [show x = (α:ℝ)⁻¹ • (α • x) from by
        rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]]
      rw [hkey, smul_neg, smul_smul]
      module
    have hcolyx : Collinear3 0 y x :=
      (collinear3_iff_smul (v := (0:V3)) (w := y) (w1 := x) hy0).mpr ⟨-(β/α), hxs⟩
    exact hncxy (by
      show Collinear ℝ ({(0:V3), x, y} : Set V3)
      rw [show ({(0:V3), x, y} : Set V3) = ({(0:V3), y, x} : Set V3) from by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto]
      exact hcolyx)
  · -- 负射线支：穿点落负射线 ⟺ -u ∈ {x,y} 开锥 ⟹ 对径前提矛盾
    have hmemB : (-u) ∈ affGt ({(0:V3)} : Set V3) ({x, y} : Set V3) := by
      rw [triMemAffGt_p35 (v0 := (0:V3)) hx0 hy0 hxy]
      refine ⟨α / -c0, β / -c0, div_pos hα (neg_pos.mpr hc0lt),
        div_pos hβ (neg_pos.mpr hc0lt), ?_⟩
      simp only [sub_zero]
      have hs : (-1:ℝ) / c0 * c0 = (-1:ℝ) := by field_simp [hc0lt.ne]
      have h1 : (-1 / c0) • (c0 • u) = (-u : V3) := by
        rw [smul_smul, hs, neg_one_smul]
      calc (-u : V3) = (-1 / c0) • (c0 • u) := h1.symm
        _ = (-1 / c0) • (α • x + β • y) := by rw [hzEq]
        _ = (α / -c0) • x + (β / -c0) • y := by
            rw [smul_add, smul_smul, smul_smul]
            have hEq1 : (-1:ℝ) / c0 * α = α / -c0 := by field_simp [hc0lt.ne]
            have hEq2 : (-1:ℝ) / c0 * β = β / -c0 := by field_simp [hc0lt.ne]
            rw [hEq1, hEq2]
    exact absurd hmemB hanti

/-- 窗口槽逐支平铺体（`W4AsmWindowSlot_p35` 的 `∃ c k ρ` 体逐字；hnw 接口
与 `nwNoWrapOfWindow_p35` 的共同形）。 -/
def nwWindowBody_p35 (V : Set V3) (E' : Set (Set V3))
    (fv : Set (V3 × V3)) (p : V3 × V3) (c : V3) (k : ℕ) (ρ : ℕ → V3) : Prop :=
  EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3) ∧ p.2 ≠ c ∧ 2 ≤ k ∧
  ρ 0 = p.1 ∧ ρ (k - 1) = c ∧
  (∀ z ∈ vPrime_p3 V fv, ∃ j, j < k ∧ ρ j = z) ∧
  p.1 ≠ 0 ∧ ¬ Collinear3 0 p.1 p.2 ∧
  (∀ i, 0 < i → i < k → ¬ Collinear3 0 p.1 (ρ i)) ∧
  (∀ i, 0 < i → i < k → ρ i ≠ 0) ∧
  (∀ i, 0 < i → i < k → 0 ≤ azim 0 p.1 p.2 (ρ i) ∧
    azim 0 p.1 p.2 (ρ i) ≤ Real.pi) ∧
  (∀ i, i + 1 < k → ¬ Collinear3 0 (ρ i) (ρ (i + 1)) ∧
    0 ≤ azim 0 (ρ i) (ρ (i + 1)) p.1 ∧
    azim 0 (ρ i) (ρ (i + 1)) p.1 ≤ Real.pi) ∧
  (∀ j, j < k → ρ j ∈ vPrime_p3 V fv) ∧
  (∀ i, i + 1 < k → (ρ i, ρ (i + 1)) ∈ fv)

/-- 槽体平铺桥：`W4AsmWindowSlot_p35` ↔ `∃ c k ρ, nwWindowBody_p35`（同体）。 -/
theorem nwSlotIff_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {p : V3 × V3} :
    W4AsmWindowSlot_p35 V E' fv p ↔ ∃ c : V3, ∃ k : ℕ, ∃ ρ : ℕ → V3,
      nwWindowBody_p35 V E' fv p c k ρ := by
  constructor
  · rintro ⟨c, k, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨c, k, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · rintro ⟨c, k, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨c, k, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **窗口无回卷（原扇凸性 + fan7 直供）** — 全支窗口体 + 载体前提
（`fv ⊆ dartsOfHyp_p3 E' V`、基 dart `p ∈ fv`、增广 `FAN 0 V E'`）+ 逐 dart
对径前提 ⟹ 冻结 `hnowrap` 形。`monoStepOrbit_p35` 右支的角点由
`nwCornerKill_p35` 排除；正射线支走 fan7 射线-棱锥交零（`{u}` 单射边自动入
fan7 边域），负射线支走 `hanti`（KCHMAMG 残差接缝）。 -/
theorem nwNoWrapOfWindow_p35 {V : Set V3} {E' : Set (Set V3)}
    {fv : Set (V3 × V3)} {p : V3 × V3} {c : V3} {k : ℕ} {ρ : ℕ → V3}
    (hfanAug : Kepler.Text.Fan.FAN 0 V E')
    (hsub' : fv ⊆ dartsOfHyp_p3 E' V)
    (hp : p ∈ fv)
    (hb : nwWindowBody_p35 V E' fv p c k ρ)
    (hanti : ∀ i : ℕ, i + 1 < k →
      (-p.1) ∉ affGt ({(0:V3)} : Set V3) ({ρ i, ρ (i + 1)} : Set V3)) :
    ∀ i : ℕ, i + 1 < k →
      ¬(azim 0 p.1 p.2 (ρ i) = Real.pi ∧ azim 0 p.1 p.2 (ρ (i + 1)) = 0) := by
  obtain ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds, hdart,
    hrV, hstep⟩ := hb
  intro i hik hcorner
  have hi1 : 0 < i := by
    rcases Nat.lt_or_ge i 1 with h | h
    · exfalso
      have hi : i = 0 := Nat.lt_one_iff.mp h
      have hax : azim 0 p.1 p.2 p.1 = 0 :=
        azimAxis_p35 (collinear3_pair_right (v0 := (0:V3)) (v1 := p.1)
          (x := p.1) rfl)
      rw [hi, hr0] at hcorner
      rw [hax] at hcorner
      exact (Ne.symm Real.pi_ne_zero) hcorner.1
    · exact h
  rcases hcorner with ⟨hpi, hze⟩
  have hncxi : ¬ Collinear3 0 (ρ i) (ρ (i + 1)) := (hdart i hik).1
  have hxyne : ρ i ≠ ρ (i + 1) := fun he =>
    hncxi (collinear3_pair_right (v0 := (0:V3)) (v1 := ρ i) (x := ρ (i + 1)) he.symm)
  have huxy : p.1 ∉ ({ρ i, ρ (i + 1)} : Set V3) := by
    intro hmem
    rcases Set.mem_insert_iff.mp hmem with he | he
    · exact (hvx i hi1 (lt_of_le_of_lt (Nat.le_succ i) hik))
        (by rw [← he]; exact
          collinear3_pair_right (v0 := (0:V3)) (v1 := p.1) (x := p.1) rfl)
    · exact (hvx (i + 1) (Nat.succ_pos i) hik)
        (by rw [← he]; exact
          collinear3_pair_right (v0 := (0:V3)) (v1 := p.1) (x := p.1) rfl)
  exact nwCornerKill_p35 (u := p.1) (b := p.2) (x := ρ i) (y := ρ (i + 1))
    hv0 hbp2 (hvx i hi1 (lt_of_le_of_lt (Nat.le_succ i) hik))
    (hvx (i + 1) (Nat.succ_pos i) hik)
    (hvx0 i hi1 (lt_of_le_of_lt (Nat.le_succ i) hik))
    (hvx0 (i + 1) (Nat.succ_pos i) hik)
    hxyne hncxi hpi hze
    (dartsOfHyp_ends_V_p35 hfanAug.1 (hsub' hp)).1
    (nwEdgeOfDart_p35 (hsub' (hstep i hik)) hxyne)
    huxy
    hfanAug.2.2.2.2.2
    (hanti i hik)

/-- **EJRCFJD W4 装配（NOWRAP 形，去 kch/hsgn）** — `EJRCFJD_W4_ASSEMBLY_p35`
的签名去 `eU eW hkchU hkchW` 与四个 `hsgn`，四窗口前提保持
`W4AsmWindowSlot_p35` 形并新增 `hnwUU/hnwWU/hnwUW/hnwWW`（形：
`∀ c k ρ, nwWindowBody_p35 … → hnowrap 冻结形`；`nwWindowBody_p35` 为槽的
`∃ c k ρ` 体逐字平铺，`nwSlotIff_p35` 桥回）。体内四窗口束由 hnw 直供
`hnowrap` 合取支（⟨c, k, ρ, 槽体, hnw c k ρ 槽体⟩）；根体逐字内联——
`EJRCFJD_W4_SKELETON_p35` 的 `hkch` 槽为死前件（其证体从不消费），故
NOWRAP 形不经 `EJRCFJD_W4_ROOT_p35` 而把骨架证体逐字内联，kch 槽零出现。结论与
`EJRCFJD_W4_ASSEMBLY_p35` 逐字同形。一键替换形（原装配 6244 体）：
`exact EJRCFJD_W4_ASSEMBLY_NOWRAP_p35 V E FF v w hfan hv hw hwv hsub HS hHS
hfanAug hdV hdW hstepU hvisitU hstepW hvisitW hdUU hdWU hdUW hdWW hnwUU hnwWU
hnwUW hnwWW hsplitU hsplitW`（四 dart 隐参由窗口槽面成员定位，合成失败则
`(dU := …)` 钉死）。 -/
theorem EJRCFJD_W4_ASSEMBLY_NOWRAP_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3)
    (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (hfanAug : Kepler.Text.Fan.FAN 0 V (E ∪ {{v, w}}))
    (hdV : (v, rhoNode1 FF v) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hdW : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{v, w}}) V)
    (hstepU : ∀ p ∈ HS.face (v, rhoNode1 FF v), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{v, w}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitU : Set.InjOn Prod.fst (HS.face (v, rhoNode1 FF v)))
    (hstepW : ∀ p ∈ HS.face (w, rhoNode1 FF w), ∃ c : V3,
      ffOfHyp_p3 0 V (E ∪ {{w, v}}) p = (p.2, c) ∧ c ≠ p.1)
    (hvisitW : Set.InjOn Prod.fst (HS.face (w, rhoNode1 FF w)))
    {dU dW dU' dW' : V3 × V3}
    (hdUU : dU ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU)
    (hdWU : dW ∈ HS.face (v, rhoNode1 FF v) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dW)
    (hdUW : dU' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dU')
    (hdWW : dW' ∈ HS.face (w, rhoNode1 FF w) ∧
      W4AsmWindowSlot_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dW')
    (hnwUU : ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dU c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 dU.1 dU.2 (ρ i) = Real.pi ∧
          azim 0 dU.1 dU.2 (ρ (i + 1)) = 0))
    (hnwWU : ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{v, w}}) (HS.face (v, rhoNode1 FF v)) dW c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 dW.1 dW.2 (ρ i) = Real.pi ∧
          azim 0 dW.1 dW.2 (ρ (i + 1)) = 0))
    (hnwUW : ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dU' c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 dU'.1 dU'.2 (ρ i) = Real.pi ∧
          azim 0 dU'.1 dU'.2 (ρ (i + 1)) = 0))
    (hnwWW : ∀ c : V3, ∀ k : ℕ, ∀ ρ : ℕ → V3,
      nwWindowBody_p35 V (E ∪ {{w, v}}) (HS.face (w, rhoNode1 FF w)) dW' c k ρ →
      ∀ i : ℕ, i + 1 < k →
        ¬(azim 0 dW'.1 dW'.2 (ρ i) = Real.pi ∧
          azim 0 dW'.1 dW'.2 (ρ (i + 1)) = 0))
    (hsplitU : W4RootSplitSlot_p35 V E (E ∪ {{v, w}}) FF
      (HS.face (v, rhoNode1 FF v)) dU dW)
    (hsplitW : W4RootSplitSlot_p35 V E (E ∪ {{w, v}}) FF
      (HS.face (w, rhoNode1 FF w)) dU' dW') :
    ∃ HSx : Hypermap (V3 × V3), IsHypE_p35 V (E ∪ {{v, w}}) HSx ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (v, rhoNode1 FF v)))
        (ePrime_p3 (E ∪ {{v, w}}) (HSx.face (v, rhoNode1 FF v)))
        (HSx.face (v, rhoNode1 FF v)) ∧
      ConvexLocalFan (vPrime_p3 V (HSx.face (w, rhoNode1 FF w)))
        (ePrime_p3 (E ∪ {{w, v}}) (HSx.face (w, rhoNode1 FF w)))
        (HSx.face (w, rhoNode1 FF w)) := by
  -- 槽位回收：finite + graph 从增广 FAN 分量直出（原装配体逐字）
  have hVE : ⋃₀ (E ∪ {{v, w}}) ⊆ V := hfanAug.1
  have hfinG : (dartsOfHyp_p3 (E ∪ {{v, w}}) V).Finite :=
    dartsOfHyp_finite_p35 hVE hfanAug.2.2.1.1
  have hgraph : Kepler.Text.Fan.Graph (E ∪ {{v, w}}) := hfanAug.2.1
  -- 换序桥（w 面）（原装配体逐字）
  have hAugW : (E ∪ {{w, v}} : Set (Set V3)) = E ∪ {{v, w}} := by
    rw [Set.pair_comm w v]
  have hHSw : IsHypE_p35 V (E ∪ {{w, v}}) HS := by rw [hAugW]; exact hHS
  have hgraphW : Kepler.Text.Fan.Graph (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hgraph
  have hfanAugW : Kepler.Text.Fan.FAN 0 V (E ∪ {{w, v}}) := by
    rw [hAugW]; exact hfanAug
  have hVEW : ⋃₀ (E ∪ {{w, v}}) ⊆ V := by rw [hAugW]; exact hVE
  have hfinGW : (dartsOfHyp_p3 (E ∪ {{w, v}}) V).Finite :=
    dartsOfHyp_finite_p35 hVEW hfanAugW.2.2.1.1
  have hdWw : (w, rhoNode1 FF w) ∈ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact hdW
  -- U 半扇：param → HS′ 构造 → HAFL 链输出（原装配体逐字）
  have hsubU : HS.face (v, rhoNode1 FF v) ⊆ dartsOfHyp_p3 (E ∪ {{v, w}}) V :=
    fvSubsetDarts_p35 HS hHS hdV
  have hparamU : faceCycleParam_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) :=
    FACE_CYCLE_PARAM_p35 hgraph HS hHS hdV hstepU hvisitU
  obtain ⟨HS'U, hHS'U⟩ := w4rSliceHypermap_p35 HS hHS hdV hVE hparamU hfinG
  have hselfU : (v, rhoNode1 FF v) ∈ HS.face (v, rhoNode1 FF v) := ⟨0, rfl⟩
  have hlfU := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraph HS hHS hfanAug hdV
    hstepU hvisitU HS'U hHS'U (param_dart_slice_p35 hparamU hselfU)
  -- W 半扇：换序桥过同一条链（原装配体逐字）
  have hsubW : HS.face (w, rhoNode1 FF w) ⊆ dartsOfHyp_p3 (E ∪ {{w, v}}) V := by
    rw [hAugW]; exact fvSubsetDarts_p35 HS hHS hdW
  have hparamW : faceCycleParam_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) :=
    FACE_CYCLE_PARAM_p35 hgraphW HS hHSw hdWw hstepW hvisitW
  obtain ⟨HS'W, hHS'W⟩ := w4rSliceHypermap_p35 HS hHSw hdWw hVEW hparamW hfinGW
  have hselfW : (w, rhoNode1 FF w) ∈ HS.face (w, rhoNode1 FF w) := ⟨0, rfl⟩
  have hlfW := HAFL_CIRCLE_FORM_OF_HALF_CIRCLE_p35 hgraphW HS hHSw hfanAugW hdWw
    hstepW hvisitW HS'W hHS'W (param_dart_slice_p35 hparamW hselfW)
  -- 四个窗口束重建：hnowrap 由 hnw 接口直供（去 kch/hsgn）
  have hdUUb : w4pWindowData_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) dU := by
    obtain ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
      hvx0, hbnds, hdart, hrV, hstep⟩ := nwSlotIff_p35.mp hdUU.2
    refine Exists.intro c (Exists.intro k (Exists.intro ρ ?_))
    refine ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds,
      hdart, hnwUU c k ρ ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
        hvx0, hbnds, hdart, hrV, hstep⟩⟩
  have hdWUb : w4pWindowData_p35 V (E ∪ {{v, w}})
      (HS.face (v, rhoNode1 FF v)) dW := by
    obtain ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
      hvx0, hbnds, hdart, hrV, hstep⟩ := nwSlotIff_p35.mp hdWU.2
    refine Exists.intro c (Exists.intro k (Exists.intro ρ ?_))
    refine ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds,
      hdart, hnwWU c k ρ ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
        hvx0, hbnds, hdart, hrV, hstep⟩⟩
  have hdUWb : w4pWindowData_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) dU' := by
    obtain ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
      hvx0, hbnds, hdart, hrV, hstep⟩ := nwSlotIff_p35.mp hdUW.2
    refine Exists.intro c (Exists.intro k (Exists.intro ρ ?_))
    refine ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds,
      hdart, hnwUW c k ρ ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
        hvx0, hbnds, hdart, hrV, hstep⟩⟩
  have hdWWb : w4pWindowData_p35 V (E ∪ {{w, v}})
      (HS.face (w, rhoNode1 FF w)) dW' := by
    obtain ⟨c, k, ρ, hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
      hvx0, hbnds, hdart, hrV, hstep⟩ := nwSlotIff_p35.mp hdWW.2
    refine Exists.intro c (Exists.intro k (Exists.intro ρ ?_))
    refine ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx, hvx0, hbnds,
      hdart, hnwWW c k ρ ⟨hpc, hcne, hk2, hr0, hlast, hvert, hv0, hbp2, hvx,
        hvx0, hbnds, hdart, hrV, hstep⟩⟩
  -- 根体拼合（ROOT 体逐字内联；SKELETON 的 kch 槽为死前件，不传）
  refine ⟨HS, hHS, ?_, ?_⟩
  · -- SKELETON 体逐字内联（kch 死前件不传）
    have hfinU : (HS.face (v, rhoNode1 FF v)).Finite :=
      fvFinite_p35 (V := V) (E := E ∪ {{v, w}}) HS (v, rhoNode1 FF v)
    refine COVEX_OF_HAFL_p35 hlfU hparamU.1 ?_
    refine covexSandwichOfCore_p35 hsubU hparamU hfinU ?_
    intro p hp
    rcases hsplitU p hp with rfl | rfl | ⟨c, hcne, hpFF, hEEo, hEEs⟩
    · exact w4pSandwichDiag_p35 hdUUb
    · exact w4pSandwichDiag_p35 hdWUb
    · exact ⟨c, w4pSandwichInterior_p35 hfan hpFF hEEo hcne hEEs⟩
  · have hfinW : (HS.face (w, rhoNode1 FF w)).Finite :=
      fvFinite_p35 (V := V) (E := E ∪ {{w, v}}) HS (w, rhoNode1 FF w)
    refine COVEX_OF_HAFL_p35 hlfW hparamW.1 ?_
    refine covexSandwichOfCore_p35 hsubW hparamW hfinW ?_
    intro p hp
    rcases hsplitW p hp with rfl | rfl | ⟨c, hcne, hpFF, hEEo, hEEs⟩
    · exact w4pSandwichDiag_p35 hdUWb
    · exact w4pSandwichDiag_p35 hdWWb
    · exact ⟨c, w4pSandwichInterior_p35 hfan hpFF hEEo hcne hEEs⟩

-- ===== merged block: lane J (续135 M1 合并, 编排者) =====
/-! ## lane_J（ejrcfjd-dw-J-junk-w1）：junk 顶点问题的 p35 渲染件

HOL 考古（T1）结论：junk 顶点（u ∈ V 而无任何边）在 HOL 侧由 `local_fan`
的 HYP 自环层排除——`darts_of_hyp E V = ord_pairs E ∪ self_pairs E V`
（localization.hl:42-45）把孤立点编码为自环 dart，`dih2k` 合取支
（dart = face ∪ node''face 对每个 dart 成立 + edge_map 阶 2）与真 dart
行不相容，故 HOL `local_fan` 蕴含「每顶点 ≥1 边」，再经
`LOCAL_FAN_RHO_NODE_PROS`（local_lemmas.hl:69）+ `LOCAL_FAN_ORBIT_MAP_V`
（:469）+ `LOFA_IMP_EE_TWO_ELMS`（:1907）升级为 2-正则。Lean 侧
`LocalFan` 用 `hypermapOfFan`（无自环层），junk 顶点对超映射不可见，
故根 `EJRCFJD_p35` 的五前提联合可满足 junk v——(a) 型排除件
`jVertOfHsub`（根五前提 → v,w ∈ ⋃₀E）在 Lean 前提下不成立（不是
难证而是假），退化支吸收也不可复用（见 DELIVERY）。

本块交付 (b) 的 ⋃₀E 限制半边 kit（全部 hEE2-自由，仅 LocalFan）：
dart 带（belt）结构 + 边端点顶点非叶（≥2 邻）+ 落 FF 首坐标圈。
完整 2-正则还需 node-双射内容（t_v ≤ 1，即 HOL BIJ_BETWEEN_FF_AND_V
的 choose_nd_point 方位角几何），本车道未闭，见 DELIVERY EVOLUTION 草案。

实例纪律：Hypermap 组件一律在单证明内 obtain（lfVertKit 同款
letI-λ + set 模式），不跨陈述传递，杜绝 dartDecEq3/λ 实例壁。 -/

/-- Graph 二元提取：`s ∈ E` 中任取一点 `u`，边必为 `{u, a}` 形。 -/
private theorem jEdgePairAt_p35 {E : Set (Set V3)}
    (hgraph : Kepler.Text.Fan.Graph E) {s : Set V3} {u : V3}
    (hsE : s ∈ E) (hus : u ∈ s) : ∃ a : V3, a ≠ u ∧ s = {u, a} := by
  obtain ⟨hfin, h2⟩ := hgraph s hsE
  have hc : (hfin.toFinset : Set V3) = s := hfin.coe_toFinset
  have hc2 : (hfin.toFinset : Finset V3).card = 2 := h2
  rw [Finset.card_eq_two] at hc2
  obtain ⟨p, q, hpq, heq⟩ := hc2
  have hseq : s = {p, q} := by rw [← hc, heq]; simp
  rw [hseq, Set.mem_insert_iff, Set.mem_singleton_iff] at hus
  rcases hus with hu1 | hu2
  · refine ⟨q, ?_, ?_⟩
    · intro hcon
      rw [← hu1] at hpq
      exact hpq hcon.symm
    · rw [hu1, hseq]
  · exact ⟨p, by rw [hu2]; exact hpq, by rw [hu2, hseq]; exact Set.pair_comm p q⟩

/-- **边端点顶点非叶**（HOL `local_fan` 排除 1-价顶点这一事实在
⋃₀E 限制下的 Lean 重制）：若 `EE u E = {a}` 单邻，则 dart `(u,a)` 同时
落在 face 行与 node 行，与两行不交（纯计数）矛盾。 -/
theorem jTwoLeNbrOnUnio_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) : ∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard := by
  intro u hu
  obtain ⟨s, hsE, hus⟩ := hu
  obtain ⟨hF, x, hx, hFF, hdih, -⟩ := hfan
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := hdih
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  -- 连贯件（lfUniqueFirst_p35 内部同款，hEE2-自由）
  have hVE : (⋃₀ E) ⊆ V := hF.1
  have hcoe : (↑H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx
  have hdarts_eq : Fan.dart1OfFan V E = FF ∪ H.nodeMap '' FF := by
    have h1 := horb x hx
    rw [← hFF] at h1
    rw [← hcoe, ← h1]
  have hfinD1 : (Fan.dart1OfFan V E).Finite := by
    have hsub : Fan.dart1OfFan V E ⊆ V ×ˢ V := by
      intro d hd
      simp only [Fan.dart1OfFan, Set.mem_setOf_eq] at hd
      exact ⟨hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_iff.mpr (Or.inl rfl)) hd),
        hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_of_mem _ (Set.mem_singleton d.2)) hd)⟩
    exact (hF.2.2.1.1.prod hF.2.2.1.1).subset hsub
  have hfinFF : FF.Finite := hfinD1.subset hFFsub
  have hdisj : Disjoint FF (H.nodeMap '' FF) := by
    rw [Set.disjoint_iff]
    have hfinI : (H.nodeMap '' FF).Finite :=
      hfinD1.subset (by
        rintro y ⟨z, hz, rfl⟩
        rw [← hcoe]
        have hz2 : z ∈ Fan.dart1OfFan V E := hFFsub hz
        rw [← hypermapOfFan_darts_p35 hF] at hz2
        exact Finset.mem_coe.mpr (H.nodeMap_permutes.apply_mem (Finset.mem_coe.mp hz2)))
    have hIinj : Set.InjOn (⇑H.nodeMap) FF :=
      fun a b _ _ hab => H.nodeMap.injective hab
    have hfinI' : (H.nodeMap '' FF).ncard = FF.ncard := hIinj.ncard_image
    have hcard1 : (↑H.darts : Set (V3 × V3)).ncard = H.darts.card :=
      Set.ncard_coe_finset _
    rintro a haFII
    have hne : ¬ Disjoint FF (H.nodeMap '' FF) := by
      intro hc
      rw [Set.disjoint_iff] at hc
      exact hc haFII
    have hlt := Set.ncard_union_lt hfinFF hfinI hne
    rw [← hdarts_eq] at hlt
    rw [hfinI'] at hlt
    rw [← hcoe, hcard1, hcard] at hlt
    rw [two_mul] at hlt
    exact lt_irrefl _ hlt
  have hfirst : ∀ d ∈ Fan.dart1OfFan V E, (H.nodeMap d).1 = d.1 := by
    intro d hd
    rw [hypermapOfFan_node_apply_p35 hF d, if_pos hd]
  -- 边提取与邻域有限性
  have hgraph : Kepler.Text.Fan.Graph E := hF.2.1
  obtain ⟨a, hau, hseq⟩ := jEdgePairAt_p35 hgraph hsE hus
  have haE : ({u, a} : Set V3) ∈ E := by rw [← hseq]; exact hsE
  have haV : a ∈ V := hVE (Set.mem_sUnion_of_mem
    (Set.mem_insert_of_mem u (Set.mem_singleton_iff.mpr rfl)) haE)
  have hfinEE : (EE_p3 u E).Finite := eeFiniteOfSubVDart_p35 hVE hF.2.2.1.1
  by_contra hge
  push_neg at hge
  -- hge : (EE_p3 u E).ncard ≤ 1；EE 非空（a 是邻居）
  have haEE : a ∈ EE_p3 u E := haE
  have hEq : EE_p3 u E = {a} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨haEE, ?_⟩
    intro z hz
    by_contra hza
    have hsub : ({a, z} : Set V3) ⊆ EE_p3 u E := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw1 | hw1
      · rw [hw1]; exact haEE
      · rw [hw1]; exact hz
    have h3 : ({a, z} : Set V3).ncard = 2 := by
      rw [show ({a, z} : Set V3) = insert a {z} from rfl,
        Set.ncard_insert_of_notMem (by exact fun hcon => hza hcon.symm),
        Set.ncard_singleton]
    have h4 : ({a, z} : Set V3).ncard ≤ (EE_p3 u E).ncard :=
      Set.ncard_le_ncard hsub hfinEE
    omega
  -- setOfEdge u V E = {a}，故 σ_u 固定 a，nodeMap 固定 dart (u,a)
  have hsoe : Fan.setOfEdge u V E = {a} := by
    ext w
    simp only [Fan.setOfEdge, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hw
      obtain ⟨hw1, hw2⟩ := hw
      have hwm : w ∈ EE_p3 u E := hw1
      rw [hEq] at hwm
      exact Set.mem_singleton_iff.mp hwm
    · intro hw
      rw [hw]
      exact ⟨haE, haV⟩
  have hsig : Fan.sigmaFan 0 V E u a = a := by
    unfold Fan.sigmaFan
    rw [hsoe]
    exact if_pos rfl
  -- dart (u,a) 同时落在两行 → 矛盾
  have hd : (u, a) ∈ Fan.dart1OfFan V E := by
    simp only [Fan.dart1OfFan, Set.mem_setOf_eq]
    exact haE
  have hmemH : (u, a) ∈ Fan.dart1OfFan V E := hd
  rw [hdarts_eq] at hmemH
  rcases hmemH with hmemF | hmemN
  · have hna : H.nodeMap (u, a) = (u, a) := by
      rw [hypermapOfFan_node_apply_p35 hF (u, a), if_pos hd, hsig]
    exact Set.disjoint_left.mp hdisj hmemF ⟨(u, a), hmemF, hna⟩
  · obtain ⟨d, hdFF, hde⟩ := hmemN
    have hd1 : d.1 = u := by
      have hcc := congrArg Prod.fst hde
      rw [hfirst d (hFFsub hdFF)] at hcc
      exact hcc
    have hdFF' : (u, d.2) ∈ FF := by
      rw [← hd1]; exact hdFF
    have hda : d.2 = a := by
      have hm : d.2 ∈ EE_p3 u E := by
        show ({u, d.2} : Set V3) ∈ E
        exact hFFsub hdFF'
      rw [hEq] at hm
      exact Set.mem_singleton_iff.mp hm
    have hdu : (u, d.2) = (u, a) := by rw [hda]
    have hdFFa : (u, a) ∈ FF := by rw [← hdu]; exact hdFF'
    have hna : H.nodeMap (u, a) = (u, a) := by
      rw [hypermapOfFan_node_apply_p35 hF (u, a), if_pos hd, hsig]
    exact Set.disjoint_left.mp hdisj hdFFa ⟨(u, a), hdFFa, hna⟩

/-- **边端点顶点落 FF 面圈**：`u ∈ ⋃₀E` 时 u 是某 FF dart 的首坐标
（`v_prime` 内容；HOL `LOCAL_FAN_RHO_NODE_PROS` 第一支的 ⋃₀E 限制形）。 -/
theorem jUnioMemVPrime_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) : ∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF := by
  intro u hu
  obtain ⟨s, hsE, hus⟩ := hu
  obtain ⟨hF, x, hx, hFF, hdih, -⟩ := hfan
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := hdih
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  have hVE : (⋃₀ E) ⊆ V := hF.1
  have hcoe : (↑H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx
  have hdarts_eq : Fan.dart1OfFan V E = FF ∪ H.nodeMap '' FF := by
    have h1 := horb x hx
    rw [← hFF] at h1
    rw [← hcoe, ← h1]
  have hgraph : Kepler.Text.Fan.Graph E := hF.2.1
  obtain ⟨a, hau, hseq⟩ := jEdgePairAt_p35 hgraph hsE hus
  have haE : ({u, a} : Set V3) ∈ E := by rw [← hseq]; exact hsE
  have hd : (u, a) ∈ Fan.dart1OfFan V E := by
    simp only [Fan.dart1OfFan, Set.mem_setOf_eq]
    exact haE
  have hmemH : (u, a) ∈ Fan.dart1OfFan V E := hd
  rw [hdarts_eq] at hmemH
  rcases hmemH with hmemF | hmemN
  · simp only [vPrime_p3, Set.mem_setOf_eq]
    exact ⟨hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_iff.mpr (Or.inl rfl)) haE), a, hmemF⟩
  · obtain ⟨d, hdFF, hde⟩ := hmemN
    have hfirst : ∀ d₀ ∈ Fan.dart1OfFan V E, (H.nodeMap d₀).1 = d₀.1 := by
      intro d₀ hd₀
      rw [hypermapOfFan_node_apply_p35 hF d₀, if_pos hd₀]
    have hd1 : d.1 = u := by
      have hcc := congrArg Prod.fst hde
      rw [hfirst d (hFFsub hdFF)] at hcc
      exact hcc
    simp only [vPrime_p3, Set.mem_setOf_eq]
    refine ⟨hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_iff.mpr (Or.inl rfl)) haE), d.2, ?_⟩
    rw [← hd1]; exact hdFF

/-- **lane_J 接口件**（(b) 的诚实弱化版）：⋃₀E 上每顶点 ≥2 邻、
且落 FF 首坐标圈；完整 `ncard = 2`（HOL `LOFA_IMP_EE_TWO_ELMS` 面）
的残差为 t_u ≤ 1（node-双射内容），见 DELIVERY。 -/
theorem jUnioVertKit_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) :
    (∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard) ∧ (∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF) :=
  ⟨jTwoLeNbrOnUnio_p35 hfan, jUnioMemVPrime_p35 hfan⟩

/-- **边端点顶点偶数邻**（2-正则的必要约束）：`u ∈ ⋃₀E` 的邻数恒为偶
——u 上方 dart 列拆成 face 行与 node 行各半。与 `jTwoLeNbrOnUnio_p35`
合并即得邻数 ∈ {2, 4, 6, …}；排除 ≥4 需 node-双射内容（DELIVERY）。 -/
theorem jEvenNbrOnUnio_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) :
    ∀ u ∈ ⋃₀ E, ∃ t : ℕ, (EE_p3 u E).ncard = 2 * t := by
  intro u hu
  obtain ⟨s, hsE, hus⟩ := hu
  obtain ⟨hF, x, hx, hFF, hdih, -⟩ := hfan
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := hdih
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  -- 连贯件（lfUniqueFirst_p35 内部同款，hEE2-自由）
  have hVE : (⋃₀ E) ⊆ V := hF.1
  have hcoe : (↑H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E := hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx
  have hdarts_eq : Fan.dart1OfFan V E = FF ∪ H.nodeMap '' FF := by
    have h1 := horb x hx
    rw [← hFF] at h1
    rw [← hcoe, ← h1]
  have hfinD1 : (Fan.dart1OfFan V E).Finite := by
    have hsub : Fan.dart1OfFan V E ⊆ V ×ˢ V := by
      intro d hd
      simp only [Fan.dart1OfFan, Set.mem_setOf_eq] at hd
      exact ⟨hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_iff.mpr (Or.inl rfl)) hd),
        hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_of_mem _ (Set.mem_singleton d.2)) hd)⟩
    exact (hF.2.2.1.1.prod hF.2.2.1.1).subset hsub
  have hfinFF : FF.Finite := hfinD1.subset hFFsub
  have hdisj : Disjoint FF (H.nodeMap '' FF) := by
    rw [Set.disjoint_iff]
    have hfinI : (H.nodeMap '' FF).Finite :=
      hfinD1.subset (by
        rintro y ⟨z, hz, rfl⟩
        rw [← hcoe]
        have hz2 : z ∈ Fan.dart1OfFan V E := hFFsub hz
        rw [← hypermapOfFan_darts_p35 hF] at hz2
        exact Finset.mem_coe.mpr (H.nodeMap_permutes.apply_mem (Finset.mem_coe.mp hz2)))
    have hIinj : Set.InjOn (⇑H.nodeMap) FF :=
      fun a b _ _ hab => H.nodeMap.injective hab
    have hfinI' : (H.nodeMap '' FF).ncard = FF.ncard := hIinj.ncard_image
    have hcard1 : (↑H.darts : Set (V3 × V3)).ncard = H.darts.card :=
      Set.ncard_coe_finset _
    rintro a haFII
    have hne : ¬ Disjoint FF (H.nodeMap '' FF) := by
      intro hc
      rw [Set.disjoint_iff] at hc
      exact hc haFII
    have hlt := Set.ncard_union_lt hfinFF hfinI hne
    rw [← hdarts_eq] at hlt
    rw [hfinI'] at hlt
    rw [← hcoe, hcard1, hcard] at hlt
    rw [two_mul] at hlt
    exact lt_irrefl _ hlt
  have hfirst : ∀ d ∈ Fan.dart1OfFan V E, (H.nodeMap d).1 = d.1 := by
    intro d hd
    rw [hypermapOfFan_node_apply_p35 hF d, if_pos hd]
  -- u 上方 dart 列：D = {d ∈ dart1OfFan | d.1 = u}，face 行 T = {d ∈ FF | d.1 = u}
  have hgraph : Kepler.Text.Fan.Graph E := hF.2.1
  obtain ⟨a, hau, hseq⟩ := jEdgePairAt_p35 hgraph hsE hus
  have haE : ({u, a} : Set V3) ∈ E := by rw [← hseq]; exact hsE
  set D : Set (V3 × V3) := {d : V3 × V3 | d ∈ Fan.dart1OfFan V E ∧ d.1 = u} with hDdef
  set T : Set (V3 × V3) := {d : V3 × V3 | d ∈ FF ∧ d.1 = u} with hTdef
  have himg : (fun w : V3 => (u, w)) '' EE_p3 u E = D := by
    ext d
    simp only [Set.mem_image, Set.mem_setOf_eq, EE_p3, Fan.dart1OfFan, hDdef]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, rfl⟩
    · rintro ⟨hd, hd1⟩
      rw [hd1] at hd
      exact ⟨d.2, hd, by rw [hd1.symm]⟩
  have hinj : Set.InjOn (fun w : V3 => (u, w)) (EE_p3 u E) :=
    fun x _ y _ hcon => by simpa using congrArg Prod.snd hcon
  have hncD : D.ncard = (EE_p3 u E).ncard := by
    rw [← hinj.ncard_image, himg]
  have hTD : T ∪ H.nodeMap '' T = D := by
    ext d
    show (d ∈ T ∨ d ∈ H.nodeMap '' T) ↔ d ∈ Fan.dart1OfFan V E ∧ d.1 = u
    constructor
    · rintro (hdT | ⟨e, heT, hde⟩)
      · obtain ⟨hdT1, hdT2⟩ := hdT
        exact ⟨hFFsub hdT1, hdT2⟩
      · obtain ⟨heT1, heT2⟩ := heT
        refine ⟨?_, ?_⟩
        · rw [← hde]
          have he1 : e ∈ Fan.dart1OfFan V E := hFFsub heT1
          rw [← hypermapOfFan_darts_p35 hF] at he1
          have he2 := H.nodeMap_permutes.apply_mem (Finset.mem_coe.mp he1)
          rw [← hypermapOfFan_darts_p35 hF]
          exact Finset.mem_coe.mpr he2
        · have hcc := congrArg Prod.fst hde
          rw [hfirst e (hFFsub heT1)] at hcc
          rw [← hcc]
          exact heT2
    · rintro ⟨hd, hd1⟩
      have hdm : d ∈ Fan.dart1OfFan V E := hd
      rw [hdarts_eq] at hdm
      rcases hdm with hdmF | ⟨e, heFF, hde⟩
      · exact Or.inl ⟨hdmF, hd1⟩
      · refine Or.inr ⟨e, (show e ∈ FF ∧ e.1 = u by
          refine ⟨heFF, ?_⟩
          have hcc := congrArg Prod.fst hde
          rw [hfirst e (hFFsub heFF)] at hcc
          rw [hcc, hd1]), hde⟩
  have hdisjT : Disjoint T (H.nodeMap '' T) := by
    rw [Set.disjoint_left]
    intro a haT hmem
    obtain ⟨e, heT, hae⟩ := hmem
    obtain ⟨heT1, -⟩ := heT
    obtain ⟨haT1, -⟩ := haT
    exact Set.disjoint_left.mp hdisj haT1 ⟨e, heT1, hae⟩
  have hfinT : T.Finite := hfinFF.subset (fun d hd => hd.1)
  have hfinNT : (H.nodeMap '' T).Finite :=
    hfinD1.subset (by
      rintro y ⟨z, hz, rfl⟩
      rw [← hcoe]
      obtain ⟨hz1, -⟩ := hz
      have hz2 : z ∈ Fan.dart1OfFan V E := hFFsub hz1
      rw [← hypermapOfFan_darts_p35 hF] at hz2
      exact Finset.mem_coe.mpr (H.nodeMap_permutes.apply_mem (Finset.mem_coe.mp hz2)))
  have hinjT : Set.InjOn (⇑H.nodeMap) T := fun a b _ _ hab => H.nodeMap.injective hab
  have hncNT : (H.nodeMap '' T).ncard = T.ncard := hinjT.ncard_image
  refine ⟨T.ncard, ?_⟩
  rw [← hncD, ← hTD, Set.ncard_union_eq hdisjT hfinT hfinNT, hncNT, two_mul]

-- ===== merged block: lane B2 (续136 M1b 合并, 编排者) =====

end Kepler.Text
