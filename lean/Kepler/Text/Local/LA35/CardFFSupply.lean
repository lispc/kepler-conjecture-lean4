/-
Kepler.Text.Local.LA35.CardFFSupply — cohesive submodule split from `Kepler.Text.LocalAuto35`.
-/

import Kepler.Text.Polytope
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto3
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto23
import Kepler.Text.PackingAuto2
import Mathlib
import Kepler.Text.Local.LA35.CardFF

set_option maxHeartbeats 5000000
open Kepler.Geom Set Classical
namespace Kepler.Text

/-! ## CARD_FF R-a: per-vertex two-neighbour supply `hEE2` (cardff5-w1)

HOL `LOFA_IMP_EE_TWO_ELMS` (local_lemmas.hl:1899): a local fan's graph is
2-regular at every vertex.  On the LA35 import face the per-vertex orbit
facts carried `hEE2` as an explicit premise because `LocalFan` as encoded
does not by itself force 2-regularity on all of `V` (the W2 surface note at
`lfUniqueFirst_p35`: an isolated vertex is invisible to `dart1OfFan`).
This block closes the supply from `LocalFan` plus the root hypothesis
`hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E`, without the HOL HYP-layer node
bijection.  Route:
1. the `Dih2k` darts-covering splits `dart1OfFan` into the face orbit `FF`
   and its node image, and the two halves are disjoint (finite card count,
   the `hdisj` argument of `lfUniqueFirst_p35`, which uses only the `Dih2k`
   card conjunct); a one-neighbour vertex would put its unique dart in both
   halves — its node image is itself, so it lies in both;
2. `nodeMap` of the fan hypermap has order 2, so on the dart `(w, u)` the
   azimuth successor `sigmaFan` is an involution: `σ_w (σ_w u) = u`
   (`Fan.SIGMA_FAN` supplies the ε three conditions);
3. a neighbour set of size ≥ 3 is impossible: with `u2 = σ_w p1` and a
   third neighbour `w3`, the ε-minimality at `p1` and at `u2` plus
   `triAzimAdd_p35` force `2*π - azim 0 w p1 u2 ≤ azim 0 w u2 w3` while
   `azim 0 w p1 w3 = azim 0 w p1 u2 + azim 0 w u2 w3 < 2*π`.
   The `azim = 0` degeneracy (two distinct neighbours on one azimuth ray)
   is killed first: `azim_eq_zero_iff` + `affGt_pair_iff` put each neighbour
   as a combination of the other with a strictly positive coefficient, and
   `fan7` (the aff_ge intersection axiom of `FAN`) then folds one edge cone
   into the other, forcing collinearity with the axis against `fan6`.
Combined with `hedge` (degree ≥ 1) every vertex has exactly two neighbours. -/

/-- An edge of a fan graph never degenerates to a single point (`Graph`:
every edge carries exactly two points). -/
private theorem eeEdgeNe_p35 {V : Set V3} {E : Set (Set V3)} {w z : V3}
    (hF : Fan.FAN 0 V E) (hz : ({w, z} : Set V3) ∈ E) : w ≠ z := by
  intro he
  have hset : (({w, z} : Set V3)) = ({z} : Set V3) := by
    rw [he]
    ext x
    simp
  obtain ⟨hf, hc2⟩ := hF.2.1 ({w, z} : Set V3) hz
  have hnc2 : (({w, z} : Set V3)).ncard = 2 := by
    rw [Set.ncard_eq_toFinset_card ({w, z} : Set V3) hf]
    exact hc2
  rw [hset, Set.ncard_singleton] at hnc2
  exact absurd hnc2 (by norm_num)

/-- Two distinct neighbours of a fan vertex never share an azimuth ray: the
`azim 0 w a b = 0` degeneracy puts `a` in `affGt {0, w} {b}` and (by
`azim_eq_zero_symm`) `b` in `affGt {0, w} {a}`; the strictly positive
coefficient then folds one edge cone into the other, and `fan7` forces the
folded cone to be the axis ray, contradicting `fan6` on the edge. -/
private theorem eeAzimNe_p35 {V : Set V3} {E : Set (Set V3)} {w a b : V3}
    (hF : Fan.FAN 0 V E) (hwV : w ∈ V) (haE : ({w, a} : Set V3) ∈ E)
    (hbE : ({w, b} : Set V3) ∈ E) (hab : a ≠ b) :
    azim (0:V3) w a b ≠ 0 := by
  have h0w : (0:V3) ≠ w := fun he => hF.2.2.2.1 (by rw [he]; exact hwV)
  have haV : a ∈ V := hF.1 (Set.mem_sUnion_of_mem
    (Set.mem_insert_of_mem w (Set.mem_singleton_iff.mpr rfl)) haE)
  have hbV : b ∈ V := hF.1 (Set.mem_sUnion_of_mem
    (Set.mem_insert_of_mem w (Set.mem_singleton_iff.mpr rfl)) hbE)
  have ha0 : a ≠ (0:V3) := fun he => hF.2.2.2.1 (by rw [← he]; exact haV)
  have hb0 : b ≠ (0:V3) := fun he => hF.2.2.2.1 (by rw [← he]; exact hbV)
  have haw : a ≠ w := (eeEdgeNe_p35 hF haE).symm
  have hbw : b ≠ w := (eeEdgeNe_p35 hF hbE).symm
  have hncA : ¬ Collinear3 (0:V3) w a := hF.2.2.2.2.1 ({w, a} : Set V3) haE
  have hncB : ¬ Collinear3 (0:V3) w b := hF.2.2.2.2.1 ({w, b} : Set V3) hbE
  -- fan7 at the two edges: the cone intersection collapses to the axis ray
  have hfan7ab := hF.2.2.2.2.2 ({w, a} : Set V3) (Set.mem_union_left _ haE)
    ({w, b} : Set V3) (Set.mem_union_left _ hbE)
  have hinter : (({w, a} : Set V3) ∩ {w, b}) = ({w} : Set V3) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      rcases hz.1 with h1 | h1
      · exact h1
      · rcases hz.2 with h2 | h2
        · exact h2
        · exact absurd (h1.symm.trans h2) hab
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hinter] at hfan7ab
  -- the cone-membership builder: p = hh•w + hc•q with hh, hc ≥ 0 lies in
  -- aff_ge {0} {w, q}
  have hcone : ∀ {p q : V3} (hh hc : ℝ), 0 ≤ hh → 0 ≤ hc →
      p = (1 - hh - hc) • ((0:V3)) + hh • w + hc • q →
      q ≠ (0:V3) → w ≠ q →
      p ∈ affGe ({(0:V3)} : Set V3) ({w, q} : Set V3) := by
    intro p q hh hc hhn hcn hy hq0 hwq
    exact Affsign.of_triple (sgn := fun r => 0 ≤ r) (x := (0:V3)) (v := w) (u := q)
      (y := p) hh hc hhn hcn hy h0w (Ne.symm hq0) hwq
  intro hzero
  obtain ⟨c, hc0, h, hvec⟩ := (affGt_pair_iff (v0 := (0:V3)) (v1 := w) (x := b) (y := a)
    h0w hb0 hbw).mp ((azim_eq_zero_iff hncA hncB).mp hzero)
  rcases le_or_gt 0 h with hnn | hneg
  · -- a in the cone over the b-edge: the intersection contains a, not the ray
    have hmemAB : a ∈ affGe ({(0:V3)} : Set V3) ({w, b} : Set V3) :=
      hcone h c hnn hc0.le
        (by rw [← sub_zero a, hvec, sub_zero, sub_zero, smul_zero, zero_add, add_comm])
        hb0 hbw.symm
    have hmemAA : a ∈ affGe ({(0:V3)} : Set V3) ({w, a} : Set V3) :=
      hcone 0 1 (le_refl 0) (by norm_num) (by simp) ha0 haw.symm
    have hviol : a ∈ affGe ({(0:V3)} : Set V3) ({w} : Set V3) := by
      rw [← hfan7ab]
      exact ⟨hmemAA, hmemAB⟩
    obtain ⟨t, ht⟩ := affGe_ray h0w hviol
    exact hncA ((collinear3_iff_smul (v := (0:V3)) (w := w) (w1 := a) (Ne.symm h0w)).mpr
      ⟨t, ht⟩)
  · -- mirror: b in the cone over the a-edge
    have hzero' : azim (0:V3) w b a = 0 := (azim_eq_zero_symm hncA hncB).mp hzero
    obtain ⟨c', hc'0, h', hvec'⟩ := (affGt_pair_iff (v0 := (0:V3)) (v1 := w) (x := a)
      (y := b) h0w ha0 haw).mp ((azim_eq_zero_iff hncB hncA).mp hzero')
    rcases le_or_gt 0 h' with h'nn | h'neg
    · have hmemBA : b ∈ affGe ({(0:V3)} : Set V3) ({w, a} : Set V3) :=
        hcone h' c' h'nn hc'0.le
        (by rw [← sub_zero b, hvec', sub_zero, sub_zero, smul_zero, zero_add, add_comm])
        ha0 haw.symm
      have hmemBB : b ∈ affGe ({(0:V3)} : Set V3) ({w, b} : Set V3) :=
        hcone 0 1 (le_refl 0) (by norm_num) (by simp) hb0 hbw.symm
      have hviol : b ∈ affGe ({(0:V3)} : Set V3) ({w} : Set V3) := by
        rw [← hfan7ab]
        exact ⟨hmemBA, hmemBB⟩
      obtain ⟨t, ht⟩ := affGe_ray h0w hviol
      exact hncB ((collinear3_iff_smul (v := (0:V3)) (w := w) (w1 := b) (Ne.symm h0w)).mpr
        ⟨t, ht⟩)
    · -- both coefficients negative: substitution contradicts positivity
      have e1 : a = c • b + h • w := by
        have h1 : a - (0:V3) = c • (b - (0:V3)) + h • (w - (0:V3)) := hvec
        simpa using h1
      have e2 : b = c' • a + h' • w := by
        have h2 : b - (0:V3) = c' • (a - (0:V3)) + h' • (w - (0:V3)) := hvec'
        simpa using h2
      have e3 : a = (c * c') • a + (c * h' + h) • w := by
        nth_rewrite 1 [e1]
        nth_rewrite 1 [e2]
        rw [smul_add, smul_smul, smul_smul, add_assoc, add_smul]
      have hcomb : (1 - c * c') • a = (c * h' + h) • w := by
        have e4 : a - (c * c') • a = (c * h' + h) • w := by
          nth_rewrite 1 [e3]
          simp
        have h5 : (1 - c * c') • a = a - (c * c') • a := by
          rw [sub_smul, one_smul]
        rw [h5, e4]
      rcases eq_or_ne (c * c') 1 with hcc | hcc
      · have hz : (c * h' + h) • w = (0:V3) := by
          rw [← hcomb, hcc]
          simp
        rcases smul_eq_zero.mp hz with h0 | h0
        · have h2 : c * h' = -h := by linarith
          have h3 : (0:ℝ) < -h := by linarith
          have h5 : (0:ℝ) < h' := by
            have h5a : h' = -h / c := by field_simp; linarith
            rw [h5a]
            exact div_pos h3 hc0
          linarith
        · exact absurd h0.symm h0w
      · have hd0 : (1 - c * c') ≠ 0 := fun hz =>
          hcc (by rw [sub_eq_zero.mp hz])
        have hmul : a = ((c * h' + h) / (1 - c * c')) • w := by
          have hstep : a = (1 - c * c')⁻¹ • ((1 - c * c') • a) :=
            Eq.symm (inv_smul_smul₀ hd0 a)
          rw [hstep, hcomb, smul_smul]
          congr 1
          field_simp
        exact hncA ((collinear3_iff_smul (v := (0:V3)) (w := w) (w1 := a)
          (Ne.symm h0w)).mpr ⟨_, by rw [hmul, sub_zero, sub_zero]⟩)

/-- **R-a 供出件 (cardff5-w1)** — the per-vertex two-neighbour supply:
a local fan whose every vertex carries an edge is 2-regular at every
vertex (HOL `LOFA_IMP_EE_TWO_ELMS`, local_lemmas.hl:1899).  See the block
docstring above for the route. -/
private theorem eeTwoElms_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hfan : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    ∀ u ∈ V, (EE_p3 u E).ncard = 2 := by
  obtain ⟨hF, x0, hx0, hFF, hdih, -⟩ := hfan
  obtain ⟨hcard, horb, hof, hoe, hon⟩ := hdih
  letI hDartEq : DecidableEq (V3 × V3) := fun a b => instDecidableEqProd a b
  set H := Fan.hypermapOfFan 0 V E hF with hHdef
  have hVE : (⋃₀ E) ⊆ V := hF.1
  have hfinV : V.Finite := hF.2.2.1.1
  have hnot0 : (0:V3) ∉ V := hF.2.2.2.1
  -- dart layer
  have hcoe : (↑H.darts : Set (V3 × V3)) = Fan.dart1OfFan V E :=
    hypermapOfFan_darts_p35 hF
  have hFFsub : FF ⊆ Fan.dart1OfFan V E := by
    rw [hFF, ← hcoe]
    exact orbitMap_subset_of_permutesOn H.faceMap_permutes hx0
  have hdarts_eq : Fan.dart1OfFan V E = FF ∪ H.nodeMap '' FF := by
    have h1 := horb x0 hx0
    rw [← hFF] at h1
    rw [← hcoe, ← h1]
  -- the two halves of the covering are disjoint (finite count; the argument
  -- of `lfUniqueFirst_p35`, which needs only the `Dih2k` card conjunct)
  have hfinD1 : (Fan.dart1OfFan V E).Finite := by
    have hsub : Fan.dart1OfFan V E ⊆ V ×ˢ V := by
      intro d hd
      simp only [Fan.dart1OfFan, Set.mem_setOf_eq] at hd
      exact ⟨hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_iff.mpr (Or.inl rfl)) hd),
        hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_of_mem _ (Set.mem_singleton d.2)) hd)⟩
    exact (hfinV.prod hfinV).subset hsub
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
      fun a _ b _ hab => H.nodeMap.injective hab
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
  intro w hw
  have hfinEE : (EE_p3 w E).Finite := eeFiniteOfSubVDart_p35 hVE hfinV
  have hsoe : Fan.setOfEdge w V E = EE_p3 w E := by
    ext z
    show (({w, z} : Set V3) ∈ E ∧ z ∈ V) ↔ (({w, z} : Set V3) ∈ E)
    constructor
    · rintro ⟨h, -⟩
      exact h
    · intro h
      exact ⟨h, hVE (Set.mem_sUnion_of_mem
        (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) h)⟩
  have hwE : ∀ z ∈ EE_p3 w E, ({w, z} : Set V3) ∈ E := fun z hz => hz
  have memV : ∀ z ∈ EE_p3 w E, z ∈ V := fun z hz =>
    hVE (Set.mem_sUnion_of_mem
      (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) (hwE z hz))
  have memOe : ∀ z ∈ EE_p3 w E, z ∈ Fan.setOfEdge w V E := fun z hz =>
    ⟨hwE z hz, memV z hz⟩
  have h0w : (0:V3) ≠ w := fun he => hnot0 (by rw [he]; exact hw)
  -- the azim = 0 exclusion for distinct neighbours
  have hzero : ∀ a ∈ EE_p3 w E, ∀ b ∈ EE_p3 w E, a ≠ b → azim (0:V3) w a b ≠ 0 :=
    fun a ha b hb hab => eeAzimNe_p35 hF hw (hwE a ha) (hwE b hb) hab
  rcases Nat.lt_or_ge (EE_p3 w E).ncard 2 with hlt2 | hge2
  · -- degree ≤ 1: 0 is excluded by `hedge`, 1 by the covering disjointness
    have hne0 : 1 ≤ (EE_p3 w E).ncard := by
      obtain ⟨z, hzE⟩ := hedge w hw
      have h1 : ({z} : Set V3) ⊆ EE_p3 w E := by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hzE
      have hle := Set.ncard_le_ncard h1 hfinEE
      simp only [Set.ncard_singleton] at hle
      exact hle
    have heq1 : (EE_p3 w E).ncard = 1 := by omega
    obtain ⟨v, hvE⟩ : (EE_p3 w E).Nonempty := (Set.ncard_pos hfinEE).mp (by omega)
    have hsub1 : ∀ z ∈ EE_p3 w E, z = v := by
      intro z hz
      by_contra hzc
      have h2 : ({v, z} : Set V3) ⊆ EE_p3 w E := by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact hvE
        · exact hz
      have hle := Set.ncard_le_ncard h2 hfinEE
      have hpair : ({v, z} : Set V3).ncard = 2 := by
        rw [show ({v, z} : Set V3) = insert v ({z} : Set V3) from rfl,
          Set.ncard_insert_of_notMem (by intro hh; exact hzc hh.symm),
          Set.ncard_singleton]
      omega
    have hwvE : ({w, v} : Set V3) ∈ E := hvE
    have hd1 : ((w, v) : V3 × V3) ∈ Fan.dart1OfFan V E := hwvE
    have hd1' : ((w, v) : V3 × V3) ∈ Fan.dart1OfFan V E := hd1
    have hsingle : Fan.setOfEdge w V E = {v} := by
      rw [hsoe]
      ext z
      constructor
      · intro h
        simpa using hsub1 z h
      · intro h
        rw [Set.mem_singleton_iff.mp h]
        exact hvE
    have hsig : Fan.sigmaFan 0 V E w v = v := by
      unfold Fan.sigmaFan
      rw [hsingle, if_pos rfl]
    rw [hdarts_eq] at hd1
    rcases hd1 with hmemF | hmemN
    · -- the unique dart is fixed by the node map, so it lies in both halves
      have hnode : H.nodeMap ((w, v) : V3 × V3) = ((w, v) : V3 × V3) := by
        rw [hypermapOfFan_node_apply_p35 hF (w, v), if_pos hd1', hsig]
      exact (Set.disjoint_left.mp hdisj hmemF
        ⟨((w, v) : V3 × V3), hmemF, hnode⟩).elim
    · -- the preimage dart is over `w` too, hence is `(w, v)` itself
      obtain ⟨d, hdFF, hdE0⟩ := hmemN
      have hdE' : H.nodeMap d = ((w, v) : V3 × V3) := hdE0
      have hd1d : d ∈ Fan.dart1OfFan V E := hFFsub hdFF
      rw [hypermapOfFan_node_apply_p35 hF d, if_pos hd1d] at hdE0
      have hdd : d = ((w, v) : V3 × V3) := by
        have hf : d.1 = w := congrArg Prod.fst hdE0
        have hs : d.2 = v := hsub1 d.2 (by
          show ({w, d.2} : Set V3) ∈ E
          have hd1E : ({d.1, d.2} : Set V3) ∈ E := hd1d
          rw [hf] at hd1E
          exact hd1E)
        exact Prod.ext hf hs
      have hmemF' : ((w, v) : V3 × V3) ∈ FF := by rw [← hdd]; exact hdFF
      have hmemN' : ((w, v) : V3 × V3) ∈ H.nodeMap '' FF := ⟨d, hdFF, hdE'⟩
      exact (Set.disjoint_left.mp hdisj hmemF' hmemN').elim
  · -- degree ≥ 2: 2 is the goal, ≥ 3 is impossible
    rcases Nat.lt_or_ge (EE_p3 w E).ncard 3 with h23 | hge3
    · omega
    · -- three distinct neighbours p1, p2, p3
      have hp1ne : (EE_p3 w E).Nonempty := by
        by_contra hc
        simp only [Set.nonempty_iff_ne_empty, not_not] at hc
        rw [hc, Set.ncard_empty] at hge3
        exact absurd hge3 (by norm_num)
      obtain ⟨p₁, hp₁E⟩ := hp1ne
      have hfin1 : ((EE_p3 w E \ {p₁} : Set V3)).Finite :=
        hfinEE.subset (fun z hz => hz.1)
      have hd1c : 2 ≤ ((EE_p3 w E \ {p₁} : Set V3)).ncard := by
        have hsub : (EE_p3 w E : Set V3) ⊆ insert p₁ (EE_p3 w E \ {p₁}) := by
          intro z hz
          by_cases h : z = p₁
          · rw [h]
            exact Set.mem_insert p₁ _
          · exact Set.mem_insert_of_mem _ ⟨hz, h⟩
        have hle1 := Set.ncard_le_ncard hsub (hfin1.insert p₁)
        have hle2 := Set.ncard_insert_le p₁ (EE_p3 w E \ {p₁})
        omega
      have hp2ne : ((EE_p3 w E \ {p₁} : Set V3)).Nonempty :=
        (Set.ncard_pos hfin1).mp (by omega)
      obtain ⟨p₂, hp₂diff⟩ := hp2ne
      have hp₂E : p₂ ∈ EE_p3 w E := hp₂diff.1
      have hp₁₂ : p₁ ≠ p₂ := fun he =>
        hp₂diff.2 (by rw [he]; exact Set.mem_singleton p₂)
      have hfin2 : ((EE_p3 w E \ insert p₁ {p₂} : Set V3)).Finite :=
        hfinEE.subset (fun z hz => by
          obtain ⟨h, -⟩ := hz
          exact h)
      have hd2c : 1 ≤ ((EE_p3 w E \ insert p₁ {p₂} : Set V3)).ncard := by
        have hsub : (EE_p3 w E : Set V3) ⊆
            insert p₁ (insert p₂ (EE_p3 w E \ insert p₁ {p₂})) := by
          intro z hz
          by_cases h1 : z = p₁
          · rw [h1]
            exact Set.mem_insert p₁ _
          by_cases h2 : z = p₂
          · rw [h2]
            exact Set.mem_insert_of_mem p₁ (Set.mem_insert p₂ _)
          · exact Set.mem_insert_of_mem p₁ (Set.mem_insert_of_mem p₂ ⟨hz, by
              intro hh
              rcases Set.mem_insert_iff.mp hh with h | h
              · exact h1 h
              · exact h2 h⟩)
        have hle1 := Set.ncard_le_ncard hsub
          (Set.Finite.insert p₁ (Set.Finite.insert p₂ hfin2))
        have hle2 := Set.ncard_insert_le p₁
          (insert p₂ (EE_p3 w E \ insert p₁ {p₂}))
        have hle3 := Set.ncard_insert_le p₂ (EE_p3 w E \ insert p₁ {p₂})
        omega
      have hp3ne : ((EE_p3 w E \ insert p₁ {p₂} : Set V3)).Nonempty :=
        (Set.ncard_pos hfin2).mp (by omega)
      obtain ⟨p₃, hp₃diff⟩ := hp3ne
      have hp₃E : p₃ ∈ EE_p3 w E := hp₃diff.1
      have hp₁₃ : p₁ ≠ p₃ := fun he => hp₃diff.2 (by rw [he]; simp)
      have hp₂₃ : p₂ ≠ p₃ := fun he => hp₃diff.2 (by rw [he]; simp)
      -- the sigma successor u2 of p1 with its ε-minimality (`Fan.SIGMA_FAN`)
      have hsoene : Fan.setOfEdge w V E ≠ {p₁} := by
        intro hc
        have hEE : (EE_p3 w E) = ({p₁} : Set V3) := hsoe.symm.trans hc
        have h1c : (EE_p3 w E).ncard = 1 := by rw [hEE]; simp
        omega
      obtain ⟨hu₂oe, hu₂ne, hu₂min⟩ := Fan.SIGMA_FAN (x := (0:V3)) (v := w)
        (u := p₁) hsoene hF (memOe p₁ hp₁E)
      have hu₂E : Fan.sigmaFan 0 V E w p₁ ∈ EE_p3 w E := by
        rw [← hsoe]
        exact hu₂oe
      -- the node map has order 2, so σ is an involution at p1's dart
      have hon2 : H.nodeMap ^ 2 = 1 := hon.2
      have hp₁dart : ((w, p₁) : V3 × V3) ∈ Fan.dart1OfFan V E := hwE p₁ hp₁E
      have hnode1 : H.nodeMap ((w, p₁) : V3 × V3) =
          ((w, Fan.sigmaFan 0 V E w p₁) : V3 × V3) := by
        rw [hypermapOfFan_node_apply_p35 hF (w, p₁), if_pos hp₁dart]
      have hfix : H.nodeMap (H.nodeMap ((w, p₁) : V3 × V3)) =
          ((w, p₁) : V3 × V3) := by
        have h2 := congrArg (fun g : Equiv.Perm (V3 × V3) => g (w, p₁)) hon2
        rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at h2
        exact h2
      rw [hnode1] at hfix
      have hu₂dart : ((w, Fan.sigmaFan 0 V E w p₁) : V3 × V3) ∈
          Fan.dart1OfFan V E := hwE _ hu₂E
      rw [hypermapOfFan_node_apply_p35 hF (w, Fan.sigmaFan 0 V E w p₁),
        if_pos hu₂dart] at hfix
      have hsqsig : Fan.sigmaFan 0 V E w (Fan.sigmaFan 0 V E w p₁) = p₁ :=
        congrArg Prod.snd hfix
      -- ε-minimality at u2 (the singleton branch is excluded by p1 ≠ u2)
      have hsoene2 : Fan.setOfEdge w V E ≠
          {Fan.sigmaFan 0 V E w p₁} := by
        intro hc
        have hEE : (EE_p3 w E) = ({Fan.sigmaFan 0 V E w p₁} : Set V3) :=
          hsoe.symm.trans hc
        have hmem : p₁ ∈ ({Fan.sigmaFan 0 V E w p₁} : Set V3) := hEE ▸ hp₁E
        exact hu₂ne (Set.mem_singleton_iff.mp hmem).symm
      obtain ⟨hu₁oe, hu₁ne, hu₁min⟩ := Fan.SIGMA_FAN (x := (0:V3)) (v := w)
        (u := Fan.sigmaFan 0 V E w p₁) hsoene2 hF ⟨hwE _ hu₂E, memV _ hu₂E⟩
      -- a third neighbour distinct from p1 and from u2
      obtain ⟨w₃, hw₃E, hw₃₁, hw₃₂⟩ :
          ∃ z, z ∈ EE_p3 w E ∧ z ≠ p₁ ∧ z ≠ Fan.sigmaFan 0 V E w p₁ := by
        by_cases hu₂p₃ : Fan.sigmaFan 0 V E w p₁ = p₃
        · exact ⟨p₂, hp₂E, Ne.symm hp₁₂, by rw [hu₂p₃]; exact hp₂₃⟩
        · exact ⟨p₃, hp₃E, Ne.symm hp₁₃, Ne.symm hu₂p₃⟩
      have hw₃oe : w₃ ∈ Fan.setOfEdge w V E := by rw [hsoe]; exact hw₃E
      -- the azimuth chain
      have hncA : ¬ Collinear3 (0:V3) w p₁ := hF.2.2.2.2.1 _ (hwE p₁ hp₁E)
      have hncB : ¬ Collinear3 (0:V3) w (Fan.sigmaFan 0 V E w p₁) :=
        hF.2.2.2.2.1 _ (hwE _ hu₂E)
      have hncC : ¬ Collinear3 (0:V3) w w₃ := hF.2.2.2.2.1 _ (hwE w₃ hw₃E)
      have hA : azim (0:V3) w p₁ (Fan.sigmaFan 0 V E w p₁) ≠ 0 :=
        hzero p₁ hp₁E _ hu₂E (Ne.symm hu₂ne)
      have hA' : azim (0:V3) w (Fan.sigmaFan 0 V E w p₁) p₁ =
          2 * Real.pi - azim (0:V3) w p₁ (Fan.sigmaFan 0 V E w p₁) := by
        rw [azim_compl hncA hncB, if_neg hA]
      have hmin1 : azim (0:V3) w p₁ (Fan.sigmaFan 0 V E w p₁) ≤
          azim (0:V3) w p₁ w₃ := hu₂min w₃ hw₃oe hw₃₁
      have htri := triAzimAdd_p35 (x := (0:V3)) (v := w) (u := p₁)
        (w1 := Fan.sigmaFan 0 V E w p₁) (w2 := w₃) (Ne.symm h0w) hncA hncB hncC
        hmin1
      have hmin2 : azim (0:V3) w (Fan.sigmaFan 0 V E w p₁) p₁ ≤
          azim (0:V3) w (Fan.sigmaFan 0 V E w p₁) w₃ := by
        have hmin2' := hu₁min w₃ hw₃oe hw₃₂
        rwa [hsqsig] at hmin2'
      have hlt := azim_lt_two_pi (0:V3) w p₁ w₃
      rw [htri] at hlt
      linarith


/-! ## R-e (cardff-re-w1, 2026-10-28): `hdiag` — the diagonal is not an edge

`hdiag : ({v, w} : Set V3) ∉ E` supplied from the frozen slice premise
`hsub` alone, so the EQ master `cardFF_EQ_main_p35`'s non-root premise
list contracts back to `hEE2`.  Geometry: assuming `{v, w} ∈ E`, the dart
`(v, w)` lies in `FF ∪ nodeMap '' FF` (the `Dih2k` union identity), and
`hsub` at the witnessing dart places the diagonal midpoint strictly inside
a sector wedge whose boundary ray it sits on:
- on `(v, w) ∈ FF` the wedge `0 v w q` has the midpoint at the azimuth of
  the boundary point `w` itself (`azim 0 v w mid = azim 0 v w w = 0` via
  the ray-shift invariance and `azim_self`), contradicting `0 < azim`;
- on `(v, w) = nodeMap (v, u)` the cycle successor identifies with the
  `sigmaFan` value `w` (`AZIM_CYCLE_EQ_SIGMA_FAN`), so the strict upper
  bound reads `azim 0 v u w < azim 0 v u w`.
The per-dart two-neighbour supply `1 < ncard (EE_p3 v E)` comes from the
`ConvexLocalFan` conjunct `azimInFan x E ≤ π` (the `1 < ncard` failure
branch of `azimInFan` evaluates to `2π > π`).  Premises are a subset of
the frozen root `CARD_FF_EQ_CARD_SLICE_FF_p35` signature. -/

/-- Fan-hypermap node map on the true dart layer: `hypermapOfFan`'s
`nodeMap` acts as `n_fan_pair` on darts (twin of
`hypermapOfFan_edge_apply_p35`, same AzimBridge-free derivation; the
`@`-explicit instance pin follows the AzimBridge note — `hypermapOfFan`
terms are baked to `instDecidableEqProd` and must never be synthesized
against LA3's global `dartDecEq3`). -/
private theorem nodeOfFan_apply_p35 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN x V E) (d : V3 × V3) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan x V E hfan)) d =
      if d ∈ Fan.dart1OfFan V E then Fan.nFanPair x V E d else d := by
  unfold Fan.hypermapOfFan Fan.extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(Fan.finite_dart1_fan hfan).coe_toFinset]

/-- Two-neighbour supply at a face-dart tail, read off the
`ConvexLocalFan` conjunct `azimInFan x E ≤ Real.pi` (the `else` branch of
`azimInFan` evaluates to `2 * Real.pi`). -/
theorem twoNbrOfDart_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)}
    (hconv : ∀ x ∈ FF, azimInFan x E ≤ Real.pi ∧ V ⊆ wedgeInFanGe x E)
    {d : V3 × V3} (hd : d ∈ FF) : 1 < (EE_p3 d.1 E).ncard := by
  by_cases hc2 : 1 < (EE_p3 d.1 E).ncard
  · exact hc2
  · exfalso
    obtain ⟨hz1, -⟩ := hconv d hd
    have hc2' : ¬(1 < (ee d.1 E).ncard) := hc2
    rw [azimInFan, if_neg hc2'] at hz1
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    linarith

/-- The open-sector unpack of `wedge_in_fan_gt` at a dart with two or more
neighbours (the general-neighbour twin of the identification step inside
`wedgeInFanGt_two_p35`). -/
private theorem wedgeUnpack_p35 {d : V3 × V3} {E : Set (Set V3)}
    (hc2 : 1 < (EE_p3 d.1 E).ncard) :
    wedgeInFanGt_p3 d E
      = Kepler.Geom.wedge 0 d.1 d.2 (azimCycle_p3 (EE_p3 d.1 E) 0 d.1 d.2) := by
  rw [wedgeInFanGt_p3, if_pos hc2]

/-- Pair-dart corollary of `wedgeUnpack_p35`, stated projection-free on
the two coordinates. -/
theorem wedgeUnpackPair_p35 {a b : V3} {E : Set (Set V3)}
    (hc2 : 1 < (EE_p3 a E).ncard) :
    wedgeInFanGt_p3 (a, b) E
      = Kepler.Geom.wedge 0 a b (azimCycle_p3 (EE_p3 a E) 0 a b) := by
  have hc2' : 1 < (EE_p3 (a, b).1 E).ncard := hc2
  rw [wedgeUnpack_p35 hc2']

/-- The diagonal midpoint sits at the azimuth of the diagonal endpoint `w`
about any axis `(0, v)`: the ray-shift invariance moves
`mid = (1/2)v + (1/2)w` to `w` along the axis-parallel term
(`2·mid − v = w`), and `AzimSpec` pins both azimuths to one `θ`. -/
private theorem azimMidShift_p35 {v w b mid : V3}
    (hv : v ≠ (0:V3))
    (hshift : (0:V3) + (2:ℝ) • (mid - (0:V3)) + (-1:ℝ) • (v - (0:V3)) = w)
    (hncb : ¬ Collinear3 (0:V3) v b) (hncm : ¬ Collinear3 (0:V3) v mid)
    (hncw : ¬ Collinear3 (0:V3) v w) :
    azim (0:V3) v b mid = azim (0:V3) v b w := by
  obtain ⟨θ, hθ⟩ := azimSpec_exists (v := (0:V3)) (w := v) (w1 := b) (w2 := mid)
    hncb hncm
  have haeq : azim (0:V3) v b mid = θ := azim_eq_of_spec hncb hncm hθ
  have hrs := azimSpec_rayShift_p35 (v := (0:V3)) (w := v) (w1 := b) (w2 := mid)
    (θ := θ) (c := 2) (t := (-1:ℝ)) hv (by norm_num) hθ
  rw [hshift] at hrs
  exact haeq.trans (azim_eq_of_spec hncb hncw hrs).symm

/-- **R-e** — the diagonal is not an edge, from the slice premise `hsub`
alone.  Premises are a subset of the frozen root
`CARD_FF_EQ_CARD_SLICE_FF_p35` signature, so the piece feeds the `hdiag`
slot of `cardFF_EQ_main_p35` directly and the EQ master's non-root
premises contract to `hEE2`. -/
theorem diagNotEdge_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w : V3} (hfan : ConvexLocalFan V E FF)
    (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E) :
    ({v, w} : Set V3) ∉ E := by
  intro hevw
  obtain ⟨hLF, hconv⟩ := hfan
  obtain ⟨hF, x0, hx0d, hFF, hdih, htwo⟩ := hLF
  have hLFre : LocalFan V E FF := ⟨hF, x0, hx0d, hFF, hdih, htwo⟩
  obtain ⟨-, hunion, -, -, -⟩ := hdih
  have h0V : (0:V3) ∉ V := hF.2.2.2.1
  have hv0 : (0:V3) ≠ v := fun hc => h0V (hc ▸ hv)
  have hw0 : (0:V3) ≠ w := fun hc => h0V (hc ▸ hw)
  have hvne : v ≠ (0:V3) := Ne.symm hv0
  have hncw : ¬ Collinear3 (0:V3) v w := hF.2.2.2.2.1 ({v, w} : Set V3) hevw
  -- the diagonal midpoint is an interior point of the open cone
  have hz1 : ((1:ℝ) - 1 / 2 - 1 / 2) = 0 := by norm_num
  have hmem : (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) ∈ affGt ({0} : Set V3) {v, w} := by
    refine affGt_two_mem_p35 (v0 := 0) (v1 := v) (v2 := w) (c1 := 1/2) (c2 := 1/2)
      (by norm_num) (by norm_num) (by norm_num) ?_ hv0 hw0 hwv
    rw [hz1, zero_smul, zero_add]
  -- the ray-shift identity `2·mid − v = w`, shared by both cases
  have hshiftId : (0:V3) + (2:ℝ) • ((((1:ℝ)/2)•v + ((1:ℝ)/2)•w) - (0:V3))
      + (-1:ℝ) • (v - (0:V3)) = w := by
    rw [zero_add, sub_zero, sub_zero]
    module
  -- FF ∪ nodeMap '' FF = dart1OfFan (Dih2k union identity), so the
  -- diagonal dart is a face dart or the node image of one
  have hcoe : ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (Fan.hypermapOfFan 0 V E hF)) : Set (V3 × V3)) = Fan.dart1OfFan V E :=
    hypermapOfFan_darts_p35 hF
  have hd1 : (v, w) ∈ Fan.dart1OfFan V E := by
    show ({(v, w).1, (v, w).2} : Set V3) ∈ E
    exact hevw
  have hU := hunion x0 hx0d
  rw [← hFF] at hU
  have hmemU : (v, w) ∈ FF ∪
      (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (Fan.hypermapOfFan 0 V E hF)) '' FF := by
    rw [hU, hcoe]
    exact hd1
  rcases hmemU with hA | hB
  · -- Case A: the dart `(v, w)` itself is a face dart; `hsub` places the
    -- midpoint strictly inside the wedge `0 v w q`, yet its azimuth is that
    -- of the boundary point `w` itself (`azim_self` gives `0`).
    have hwedge := hsub (v, w) hA hmem
    rw [wedgeUnpackPair_p35 (a := v) (b := w) (twoNbrOfDart_p35 hconv hA)] at hwedge
    obtain ⟨hncm, hposm, -⟩ := wedgeMem_p35 hwedge
    have hzero : azim (0:V3) v w (((1:ℝ)/2)•v + ((1:ℝ)/2)•w) = 0 := by
      rw [azimMidShift_p35 (v := v) (w := w) (b := w)
        (mid := (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)) hvne hshiftId hncw hncm hncw]
      exact azim_self 0 v w
    rw [hzero] at hposm
    exact absurd hposm (by norm_num)
  · -- Case B: `(v, w) = nodeMap d` for some face dart `d = (v, u)`; the
    -- cycle successor at that dart is `σ_v u = w`, so the strict upper
    -- wedge bound closes against the same ray-shift equality.
    obtain ⟨d, hdFF, hd'eq⟩ := hB
    have hd1' : d ∈ Fan.dart1OfFan V E := kchFFSubDart1_p35 hLFre hdFF
    have hnode := nodeOfFan_apply_p35 hF d
    rw [if_pos hd1'] at hnode
    rw [hnode] at hd'eq
    have hnp : Fan.nFanPair 0 V E d = (d.1, Fan.sigmaFan 0 V E d.1 d.2) := rfl
    rw [hnp, Prod.mk.injEq] at hd'eq
    have hpair : d.1 = v ∧ Fan.sigmaFan 0 V E d.1 d.2 = w :=
      ⟨hd'eq.1, hd'eq.2⟩
    have huV : d.2 ∈ V := (kchDartInV_p35 hLFre hdFF).2
    have huE : ({v, d.2} : Set V3) ∈ E := by
      have h := kchDartInE_p35 hLFre hdFF
      rwa [hpair.1] at h
    have hncu : ¬ Collinear3 (0:V3) v d.2 := by
      intro hc
      rw [← hpair.1] at hc
      exact kchDartNonColl_p35 hLFre hdFF hc
    have hwedge := hsub d hdFF hmem
    rw [wedgeUnpack_p35 (twoNbrOfDart_p35 hconv hdFF)] at hwedge
    have hwm := wedgeMem_p35 hwedge
    rw [hpair.1] at hwm
    obtain ⟨hncm, -, hltm⟩ := hwm
    have hσ : Fan.sigmaFan 0 V E v d.2 = w := by
      have hσ0 := hpair.2
      rw [hpair.1] at hσ0
      exact hσ0
    have hucyc : azimCycle_p3 (EE_p3 v E) 0 v d.2 = Fan.sigmaFan 0 V E v d.2 :=
      AZIM_CYCLE_EQ_SIGMA_FAN hF (by exact ⟨huE, huV⟩)
    rw [hucyc, hσ] at hltm
    rw [azimMidShift_p35 (v := v) (w := w) (b := d.2)
      (mid := (((1:ℝ)/2)•v + ((1:ℝ)/2)•w)) hvne hshiftId hncu hncm hncw] at hltm
    exact absurd hltm (lt_irrefl _)

-- DISCHARGES (cardff-re-w1 2026-10-28): the `hdiag` slot of the EQ master
-- `cardFF_EQ_main_p35` is supplied by `diagNotEdge_p35` from `hsub` plus
-- the `ConvexLocalFan` sector kit; the master's non-root premise list
-- contracts to `hEE2`.  No sorries; premises a subset of the frozen root
-- signature (hedge / hHS / hfv / hfw unused).


/-- HOL `CARD_FF_EQ_CARD_SLICE_FF` (QKNVMLB.hl:9059).
FIDELITY (SF-83): HOL freezes `HS = hypermap (HYP (vec 0,V,E UNION {{v, w}}))`
(QKNVMLB.hl:9065); the frozen hypothesis keeps the diag-augmented edge. -/
theorem CARD_FF_EQ_CARD_SLICE_FF_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
    (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w)) :
    Set.ncard FF = Set.ncard fv + Set.ncard fw - 2 := by
  exact cardFF_EQ_main_p35 V E FF v w HS hfan hedge hv hw hwv hsub hHS fv hfv hfw
    (diagNotEdge_p35 hfan hv hw hwv hsub) (eeTwoElms_p35 hfan.1 hedge)
  -- DISCHARGES (cardff-land-w1): CLOSED on the cardff stack; sorry count 4 -> 3.
  -- DISCHARGES: source 9059-9122; the diag edge splits FF into the two
  -- slice faces sharing exactly the {v,w}-edge (PROVE_THE_SLICE_ASSUMPTION
  -- + COMPATIBLE_BW_TWO_LEMMAS of Local_lemmas/Nkezbfc_local).

/-- HOL `CARD_SLICE_FF_LE_3` (QKNVMLB.hl:9122).
FIDELITY (SF-83): HOL freezes `HS = hypermap (HYP (vec 0,V,E UNION {{v, w}}))`
(QKNVMLB.hl:9128); the frozen hypothesis keeps the diag-augmented edge. -/
theorem CARD_SLICE_FF_LE_3_p35 (V : Set V3) (E : Set (Set V3))
    (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
    (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
    (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
    (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
    (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
    (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w)) :
    3 ≤ Set.ncard fv ∧ 3 ≤ Set.ncard fw := by
  exact cardFF_LE3_main_p35 V E FF v w HS hfan hedge hv hw hwv hsub hHS hfv fw hfw
    (eeTwoElms_p35 hfan.1 hedge)
  -- DISCHARGES (cardff-land-w1): CLOSED on the cardff stack; sorry count 3 -> 2.
  -- DISCHARGES: source 9122-9193; each slice face is a proper fan face
  -- (≥ 3 darts), same external kit as CARD_FF_EQ_CARD_SLICE_FF_p35.

theorem azimSumCore_le4 {x v u w1 w2 : V3} (hxv : v ≠ x)
    (hncu : ¬ Collinear3 x v u) (hnc1 : ¬ Collinear3 x v w1)
    (hnc2 : ¬ Collinear3 x v w2) :
    ∃ n : ℤ, azim x v u w2 =
      azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x)
    (sub_ne_zero.mpr (fun he => hxv he))
  have hax : (v - x : V3) = dist v x • f3 := by
    rw [dist_eq_norm]
    exact halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ := azim_frame_spec hncu hnc1 hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ := azim_frame_spec hncu hnc2 hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ :=
    azim_frame_spec hnc1 hnc2 hon hax hxv
  have hψu : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ2 : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  have hE2 : Complex.exp ((((ψ + azim x v u w1 : ℝ) : ℂ)) * Complex.I)
      = Complex.exp (((ψ' : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  have hE1' : Complex.exp ((((ψ2 + azim x v u w2 : ℝ) : ℂ)) * Complex.I)
      = Complex.exp ((((ψ' + azim x v w1 w2 : ℝ) : ℂ)) * Complex.I) :=
    exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I] at hE1'
  rw [exp_add_I] at hE2
  rw [hψu.symm] at hE1'
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * Complex.I) := by
    have hkey : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim x v u w2 : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        * Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * Complex.I) := by
      rw [hE1', mul_assoc, ← exp_add_I]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  refine ⟨n, ?_⟩
  have hc2 : ((azim x v u w2 : ℝ) : ℂ) * Complex.I
      = ((((azim x v u w1 + azim x v w1 w2 : ℝ)
          + (n:ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
    rw [hn]
    push_cast
    ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2

/-! ### EJRCFJD landing closure (lane ejrcfjd-landing-w1, 2026-10-28):
96 prefix units missing from the repo in these forms (verbatim, original
`private`; incl. the kchPeriodMod_p35/kchNoTwoV_p35 explicit-form twins), then
the suffix M2+FIN final state (header stripped, 28 repo-duplicated units skipped).
HEAD's own private same-name twins live in namespace LandingKchTwin (opened above). -/

/-- LA35-world `CVX_LO_IMP_LO` (local_lemmas.hl:2531). The LocalAuto5:4710
twin lives on the p2 carrier and outside the import face; here the
projection is definitional. -/
theorem CVX_LO_IMP_LO_p35 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : ConvexLocalFan V E FF) : LocalFan V E FF := h.1

/-- One-step unfolding of `eeOfHyp_p3` on a dart. -/
theorem eeOfHyp_apply_mem_p35 (x : V3) (V : Set V3) (E : Set (Set V3))
    {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E V) : eeOfHyp_p3 x V E d = (d.2, d.1) := by
  rw [eeOfHyp_p3, if_pos hd]

/-- One-step unfolding of `eeOfHyp_p3` off the dart set. -/
theorem eeOfHyp_apply_notmem_p35 (x : V3) (V : Set V3) (E : Set (Set V3))
    {d : V3 × V3} (hd : d ∉ dartsOfHyp_p3 E V) : eeOfHyp_p3 x V E d = d := by
  rw [eeOfHyp_p3, if_neg hd]

/-- `eeOfHyp_p3` is a global involution (LA3 `EE_OF_HYP_PERMUTES_DARTS`
world, strengthened to every point; no fan hypothesis needed). -/
theorem eeOfHyp_involution_p35 (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    eeOfHyp_p3 x V E (eeOfHyp_p3 x V E d) = d := by
  by_cases hd : d ∈ dartsOfHyp_p3 E V
  · rw [eeOfHyp_apply_mem_p35 x V E hd,
      eeOfHyp_apply_mem_p35 x V E (V_IN_DARTS_IMP_SWICH_SO_DO hd)]
  · rw [eeOfHyp_apply_notmem_p35 x V E hd, eeOfHyp_apply_notmem_p35 x V E hd]

/-- The edge map of `HYP_p3 0 V E` as an `Equiv.Perm` (no hypotheses): the
edgeMap component of an `IsHypE_p35` hypermap construction for the
augmented carrier. -/
noncomputable def eePermOfHyp_p35 (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Equiv.Perm (V3 × V3) :=
  Equiv.ofBijective (eeOfHyp_p3 x V E)
    (by
      refine ⟨?_, ?_⟩
      · intro a b h
        have h2 := congrArg (eeOfHyp_p3 x V E) h
        rwa [eeOfHyp_involution_p35, eeOfHyp_involution_p35] at h2
      · intro y
        exact ⟨eeOfHyp_p3 x V E y, eeOfHyp_involution_p35 x V E y⟩)

@[simp] theorem eePermOfHyp_p35_apply (x : V3) (V : Set V3) (E : Set (Set V3))
    (d : V3 × V3) : eePermOfHyp_p35 x V E d = eeOfHyp_p3 x V E d := rfl

/-- True fan darts survive edge-set augmentation: `dart1OfFan V E ⊆
dartsOfHyp_p3 E' V` for `E ⊆ E'` (the inclusion step of the EJRCFJD HS
assembly — the fan's darts are exactly the ord pairs). NOTE: full
`dartsOfHyp_p3 E V ⊆ dartsOfHyp_p3 E' V` is FALSE in general (an isolated
vertex's self-pair drops out when augmentation gives it a neighbour), so
the HS assembly must source the augmented dart set from the fan's true
darts plus the two diagonal darts. -/
theorem dart1OfFan_subset_dartsOfHyp_p35 {E E' : Set (Set V3)} {V : Set V3}
    (hsub : E ⊆ E') : Fan.dart1OfFan V E ⊆ dartsOfHyp_p3 E' V := by
  intro d hd
  have hdE : ({d.1, d.2} : Set V3) ∈ E := by
    show ({d.1, d.2} : Set V3) ∈ E
    exact hd
  have hmem : d ∈ ordPairs_p3 E' := by
    show ({d.1, d.2} : Set V3) ∈ E'
    exact hsub hdE
  exact Set.mem_union_left _ hmem

/-! ## Non-collinearity kit, wave W1 (ejrcfjd-w01-w3): first closed bricks
toward HOL `PROVE_THE_SLICE_ASSUMPTION` (local_lemmas1.hl:5647). The
case-splitting entry point is closed here together with the four
degenerate-convention helpers its two z=v / z=w halves consume; the halves
themselves need the `KCHMAMG`/`HKIRPEP` orbit machinery
(local_lemmas.hl:3197/:6027), not yet on the LA35 face (see the lane
DELIVERY for the route map). -/

/-- HOL `CVLF_COLLINEAR_CIRCULAR_LUNAR` (local_lemmas1.hl:944): a
collinear edge pair in a convex local fan is circular or lunar. -/
theorem CVLF_CIRCULAR_LUNAR_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v w : V3}
    (_hfan : ConvexLocalFan V E FF) (hvw : {v, w} ⊆ V)
    (hcol : Collinear ℝ ({0, v, w} : Set V3)) (hwv : v ≠ w) :
    Circular V E ∨ Lunar v w V E := by
  rcases Classical.em (Circular V E) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hvw, hwv, hcol⟩

/-- Degenerate azimuth convention baked into the `Kepler.Geom.azim` def
(flyspeck.ml:2148; HOL `AZIM_DEGENERATE` half): the angle vanishes whenever
either ray endpoint is collinear with the axis. -/
theorem azimDeg_p35 {v w w1 w2 : V3}
    (h : Collinear3 v w w1 ∨ Collinear3 v w w2) : azim v w w1 w2 = 0 := by
  unfold azim
  exact if_pos h

/-- HOL `WEDGE_IN_FAN_LOFA_DETER2` (local_lemmas1.hl:5609): the fan wedge
at the principal dart is the open geometric wedge over the dart and its
inverse successor (the orbit half W1 left open; the geometric half is
`wedgeInFanGt_two_p35`). -/
theorem WEDGE_IN_FAN_LOFA_DETER2_p35 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} {v : V3} (hfan : LocalFan V E FF)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hv : v ∈ V) :
    wedgeInFanGt_p3 (v, rhoNode1 FF v) E
      = Kepler.Geom.wedge (0 : V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v) := by
  obtain ⟨-, -, -, -, hP5, hP6⟩ := lfVertKit_p35 hfan hEE2 hv
  exact wedgeInFanGt_two_p35 hP5 hP6 rfl
/-! ## HS-assembly bricks, wave W2 (scout §4 W2 items 1-2) -/

/-- Set-level identity-extension `Equiv.Perm` (the `Fan.extendPerm` twin
over a `Set`): a bijection of `S` extends by the identity outside `S`.
The first brick of the HS assembly (scout §4 W2 item 1). -/
noncomputable def permOfBijOn_p35 {α : Type*} [DecidableEq α] {S : Set α}
    (f : α → α) (hf : Set.BijOn f S S) : Equiv.Perm α :=
  Equiv.ofBijective (fun a => if a ∈ S then f a else a)
    ⟨by
      intro a b h
      have h' : (if a ∈ S then f a else a) = (if b ∈ S then f b else b) := h
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · rw [if_pos ha, if_pos hb] at h'
        exact hf.2.1 ha hb h'
      · rw [if_pos ha, if_neg hb] at h'
        exact absurd (h' ▸ hf.1 ha) hb
      · rw [if_neg ha, if_pos hb] at h'
        exact absurd (h'.symm ▸ hf.1 hb) ha
      · rw [if_neg ha, if_neg hb] at h'
        exact h',
     by
      intro y
      by_cases hy : y ∈ S
      · obtain ⟨x, hx, hfxy⟩ := hf.2.2 hy
        refine ⟨x, ?_⟩
        show (if x ∈ S then f x else x) = y
        rw [if_pos hx]
        exact hfxy
      · exact ⟨y, if_neg hy⟩⟩

/-- On-set application of `permOfBijOn_p35`. -/
theorem permOfBijOn_apply_mem_p35 {α : Type*} [DecidableEq α] {S : Set α}
    {f : α → α} {hf : Set.BijOn f S S} {a : α} (ha : a ∈ S) :
    permOfBijOn_p35 f hf a = f a := by
  show (fun a => if a ∈ S then f a else a) a = f a
  exact if_pos ha

/-- Off-set application of `permOfBijOn_p35` (the identity). -/
theorem permOfBijOn_apply_notmem_p35 {α : Type*} [DecidableEq α] {S : Set α}
    {f : α → α} {hf : Set.BijOn f S S} {a : α} (ha : a ∉ S) :
    permOfBijOn_p35 f hf a = a := by
  show (fun a => if a ∈ S then f a else a) a = a
  exact if_neg ha

/-- `permOfBijOn_p35` permutes a finite dart set (the `PermutesOn` face
the `Hypermap` fields need). -/
theorem permOfBijOn_permutesOn_p35 {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → α} {hbf : Set.BijOn f (↑s : Set α) (↑s : Set α)} :
    PermutesOn (permOfBijOn_p35 f hbf) s := by
  intro a ha
  rw [permOfBijOn_apply_notmem_p35 (Finset.mem_coe.not.mp ha)]

/-- Finiteness of the augmented-carrier dart set (scout §4 W2 item 2):
`dartsOfHyp_p3 E V ⊆ V ×ˢ V` as soon as `⋃₀ E ⊆ V`. -/
theorem dartsOfHyp_finite_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V) (hV : V.Finite) : (dartsOfHyp_p3 E V).Finite := by
  have hsub : dartsOfHyp_p3 E V ⊆ V ×ˢ V := by
    rintro ⟨d1, d2⟩ hd
    simp only [dartsOfHyp_p3, Set.mem_union, ordPairs_p3, selfPairs_p3,
      Set.mem_setOf_eq, Set.mem_prod, Set.mem_singleton_iff] at hd
    rcases hd with h | h
    · exact ⟨hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_iff.mpr (Or.inl rfl)) h),
        hVE (Set.mem_sUnion_of_mem
          (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) h)⟩
    · exact ⟨h.2.1, by rw [← h.1]; exact h.2.1⟩
  exact (hV.prod hV).subset hsub

/-- Membership conversion between the finite dart set and its `Finset`
witness (orientation-proof bridge for the `PermutesOn` fields). -/
theorem finDartsMem_p35 {V : Set V3} {E : Set (Set V3)}
    (hfin : (dartsOfHyp_p3 E V).Finite) {x : V3 × V3} :
    x ∈ hfin.toFinset ↔ x ∈ dartsOfHyp_p3 E V :=
  hfin.mem_toFinset

/-- The node step on a dart: `azim_cycle` at a two-element neighbour set is
the swap. -/
private theorem azimCycleDart_p35 {V : Set V3} {E : Set (Set V3)}
    {v w c : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) (hEE : (EE_p3 v E) = {w, c})
    (hcw : c ≠ w) : azimCycle_p3 (EE_p3 v E) 0 v w = c :=
  azimCycle2_p35 (v := (0:V3)) (w := v) (a := c) (p := w) hcw
    (by rw [hEE]; exact pairSwap_p35 w c)

/-- The node map on a dart: the two-element cycle swap. -/
private theorem nnDart_p35 {V : Set V3} {E : Set (Set V3)}
    {v w c : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) (hEE : (EE_p3 v E) = {w, c})
    (hcw : c ≠ w) : nnOfHyp_p3 0 V E (v, w) = (v, c) := by
  rw [nnOfHyp_p3, if_pos hd, azimCycleDart_p35 hd hEE hcw]

/-- The node map carries darts to darts. -/
private theorem nnMaps_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) :
    nnOfHyp_p3 0 V E (v, w) ∈ dartsOfHyp_p3 E V := by
  obtain ⟨c, hEE, hcw, hcd, -⟩ := dartOther_p35 hVE hEE2 hd
  rw [nnDart_p35 hd hEE hcw]
  exact hcd

/-- The node map is an involution on the dart set (the two-element swap is
its own inverse). -/
private theorem nnInvol_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) :
    nnOfHyp_p3 0 V E (nnOfHyp_p3 0 V E (v, w)) = (v, w) := by
  obtain ⟨c, hEE, hcw, hcd, -⟩ := dartOther_p35 hVE hEE2 hd
  rw [nnDart_p35 hd hEE hcw]
  obtain ⟨c', hEE', hc'c, hcd', -⟩ := dartOther_p35 hVE hEE2 hcd
  have hc'w : c' = w := by
    have hm : c' ∈ EE_p3 v E := by
      rw [hEE']; exact Set.mem_insert_iff.mpr (Or.inr rfl)
    rw [hEE] at hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h
    · exact h
    · exact absurd h hc'c
  rw [nnDart_p35 hcd hEE' hc'c, hc'w]

/-- Injectivity of the node map on the dart set (from the involution). -/
private theorem nnInjOn_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    Set.InjOn (nnOfHyp_p3 0 V E) (dartsOfHyp_p3 E V) := by
  intro a ha b hb hab
  have h2 := congrArg (nnOfHyp_p3 0 V E) hab
  rwa [nnInvol_p35 hVE hEE2 ha, nnInvol_p35 hVE hEE2 hb] at h2

/-- The face map carries darts to darts. -/
private theorem ffMaps_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
    {v w : V3} (hd : (v, w) ∈ dartsOfHyp_p3 E V) :
    ffOfHyp_p3 0 V E (v, w) ∈ dartsOfHyp_p3 E V := by
  obtain ⟨c, hEE, hcv, hcd, -⟩ :=
    dartOther_p35 hVE hEE2 (V_IN_DARTS_IMP_SWICH_SO_DO hd)
  rw [ffDart_p35 hd hEE hcv]
  exact hcd

/-- Injectivity of the face map on the dart set: equal images share the
head, and the inverse-cycle partner pins the tail. -/
private theorem ffInjOn_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    Set.InjOn (ffOfHyp_p3 0 V E) (dartsOfHyp_p3 E V) := by
  intro a ha b hb hab
  obtain ⟨v1, w1⟩ := a
  obtain ⟨v2, w2⟩ := b
  obtain ⟨c1, hEE1, hc1, hcd1, -⟩ :=
    dartOther_p35 hVE hEE2 (V_IN_DARTS_IMP_SWICH_SO_DO ha)
  obtain ⟨c2, hEE2', hc2, hcd2, -⟩ :=
    dartOther_p35 hVE hEE2 (V_IN_DARTS_IMP_SWICH_SO_DO hb)
  rw [ffDart_p35 ha hEE1 hc1, ffDart_p35 hb hEE2' hc2] at hab
  rw [Prod.mk.injEq] at hab
  obtain ⟨hw12, hc12⟩ := hab
  rw [hw12] at hEE1
  rw [hc12] at hEE1
  have hv1m : v1 ∈ EE_p3 w2 E := by
    rw [hEE1]; exact Set.mem_insert_iff.mpr (Or.inl rfl)
  rw [hEE2'] at hv1m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv1m
  rcases hv1m with h | h
  · rw [Prod.mk.injEq]
    exact ⟨h, hw12⟩
  · have hne : v1 ≠ c2 := fun hh => hc1 (hc12.trans hh.symm)
    exact absurd h hne

/-- Surjectivity of the face map on the dart set: the explicit preimage is
the partner dart at the tail. -/
private theorem ffSurjOn_p35 {V : Set V3} {E : Set (Set V3)}
    (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) {b : V3 × V3}
    (hb : b ∈ dartsOfHyp_p3 E V) :
    ∃ a : V3 × V3, a ∈ dartsOfHyp_p3 E V ∧ ffOfHyp_p3 0 V E a = b := by
  obtain ⟨v, w⟩ := b
  obtain ⟨c, hEE, hcw, hcd, -⟩ := dartOther_p35 hVE hEE2 hb
  have hEEv : (EE_p3 v E) = {c, w} := by rw [hEE]; exact pairSwap_p35 w c
  have hcvd : (c, v) ∈ dartsOfHyp_p3 E V := V_IN_DARTS_IMP_SWICH_SO_DO hcd
  refine ⟨(c, v), hcvd, ?_⟩
  exact ffDart_p35 hcvd hEEv (Ne.symm hcw)

/-- **EJRCFJD chain W2c**: the HYP carrier exists (HOL
`hypermap (HYP (vec 0, V, E))`, WRGCVDR.hl:140, rendered existentially):
under two-regularity on `V` the four `Hypermap` proof fields are paid
explicitly — the three `PermutesOn` fields are the off-dart identity
branches of the `*_of_hyp_p3` definitions, and `comp_eq_one` is the per-dart
`edge ∘ node ∘ face = id` three-step computation (HOL `hypermap_lemma`).
Downstream (W4 assembly) the premises discharge on the slicing fan:
`hfin` via `dartsOfHyp_finite_p35`, `hVE`/`hEE2` as fan facts. -/
theorem HS_EXISTS_p35 (V : Set V3) (E : Set (Set V3))
    (hfin : (dartsOfHyp_p3 E V).Finite) (hVE : ⋃₀ E ⊆ V)
    (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) :
    ∃ HS : Hypermap (V3 × V3), IsHypE_p35 V E HS := by
  have hBijNN : Set.BijOn (nnOfHyp_p3 0 V E) (dartsOfHyp_p3 E V)
      (dartsOfHyp_p3 E V) :=
    ⟨fun d hd => nnMaps_p35 hVE hEE2 hd, nnInjOn_p35 hVE hEE2,
      fun b hb => ⟨nnOfHyp_p3 0 V E b, nnMaps_p35 hVE hEE2 hb,
        nnInvol_p35 hVE hEE2 hb⟩⟩
  have hBijFF : Set.BijOn (ffOfHyp_p3 0 V E) (dartsOfHyp_p3 E V)
      (dartsOfHyp_p3 E V) :=
    ⟨fun d hd => ffMaps_p35 hVE hEE2 hd, ffInjOn_p35 hVE hEE2,
      fun b hb => ffSurjOn_p35 hVE hEE2 hb⟩
  refine ⟨⟨hfin.toFinset, eePermOfHyp_p35 0 V E, permOfBijOn_p35 _ hBijNN,
    permOfBijOn_p35 _ hBijFF, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    show eeOfHyp_p3 0 V E x = x
    refine eeOfHyp_apply_notmem_p35 0 V E (fun hc => hx ((finDartsMem_p35 hfin).mpr hc))
  · intro x hx
    exact permOfBijOn_apply_notmem_p35
      (fun hc => hx ((finDartsMem_p35 hfin).mpr hc))
  · intro x hx
    exact permOfBijOn_apply_notmem_p35
      (fun hc => hx ((finDartsMem_p35 hfin).mpr hc))
  · refine Equiv.ext fun d => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · obtain ⟨c, hEEs, hcd1, -, -⟩ := dartOther_p35 hVE hEE2
        (V_IN_DARTS_IMP_SWICH_SO_DO hd)
      rw [permOfBijOn_apply_mem_p35 hd, ffDart_p35 hd hEEs hcd1]
      have hce : c ∈ EE_p3 d.2 E := by
        rw [hEEs]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
      have hmd : (d.2, c) ∈ dartsOfHyp_p3 E V :=
        Set.mem_union_left _ (by show ({d.2, c} : Set V3) ∈ E; exact hce)
      obtain ⟨c2, hEEc, hc2c, -, -⟩ := dartOther_p35 hVE hEE2 hmd
      have hc2d1 : c2 = d.1 := by
        have hm : c2 ∈ EE_p3 d.2 E := by
          rw [hEEc]; exact Set.mem_insert_iff.mpr (Or.inr rfl)
        rw [hEEs] at hm
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with h | h
        · exact h
        · exact absurd h hc2c
      rw [permOfBijOn_apply_mem_p35 hmd, nnDart_p35 hmd hEEc hc2c, hc2d1]
      show eeOfHyp_p3 0 V E (d.2, d.1) = d
      exact eeOfHyp_apply_mem_p35 0 V E (V_IN_DARTS_IMP_SWICH_SO_DO hd)
    · rw [permOfBijOn_apply_notmem_p35 hd]
      rw [permOfBijOn_apply_notmem_p35 hd]
      show eeOfHyp_p3 0 V E d = d
      exact eeOfHyp_apply_notmem_p35 0 V E hd
  · rw [IsHypE_p35]
    refine ⟨hfin.coe_toFinset, rfl, ?_, ?_⟩
    · funext d
      by_cases hd : d ∈ dartsOfHyp_p3 E V
      · rw [permOfBijOn_apply_mem_p35 hd, nnOfHyp_p3, if_pos hd]
      · rw [permOfBijOn_apply_notmem_p35 hd, nnOfHyp_p3, if_neg hd]
    · funext d
      by_cases hd : d ∈ dartsOfHyp_p3 E V
      · rw [permOfBijOn_apply_mem_p35 hd, ffOfHyp_p3, if_pos hd]
      · rw [permOfBijOn_apply_notmem_p35 hd, ffOfHyp_p3, if_neg hd]


/-! ## KCHMAMG 移植备料（EJRCFJD 链 W1 残支前置波，ejrcfjd-kchmam-w1，2026-10-28）

HOL `local_lemmas.hl:3197` `KCHMAMG`：circular 支的可行路陈述——
`convex_local_fan (V,E,FF) /\ circular V E` 给出
(i) `∀ v ∈ V, interior_angle1 (vec 0) FF v = pi`（全部内角平角）；
(ii) 存在平面 `A ∋ 0 ⊇ V` 与其法向 `e`，`cyclic_set V (vec 0) e`，且
`∀ v ∈ V: azim_cycle V 0 e v = rho_node1 FF v`、
`azim 0 e v (rho_node1 FF v) = dihV = arcV < pi`。

本波落：陈述定型（Prop 级 def，本体未闭——零 sorry 铁律）+ 依赖工具箱
（HOL :3197 闭包内 cyclic_set/dihV/arcV 面的算术+几何小件，private `_p35`，
逐件 axioms 标准三）。`dihV`/`arcV`/`azim_dihv_same`/`azim_dihv_compl`/
`azim_master` 已在 import 面（Kepler.Geom），`cyclicSet_p3`/`azimCycle_p3`
（LocalAuto3）、`interiorAngle1`/`rhoNode1`/`ConvexLocalFan`/`Circular`
（LocalAuto1）在本 namespace。

名字对照（HOL → Lean）：`convex_local_fan` ↦ `ConvexLocalFan`（LocalAuto1
localization 版，与栈内 `CVLF_CIRCULAR_LUNAR_p35` 同族）；`circular` ↦
`Circular`；`interior_angle1` ↦ `interiorAngle1`；`plane A` ↦ 内联
`∃ u v w, ¬ Collinear ℝ {u,v,w} ∧ A = affineSpan ℝ {u,v,w}`
（flyspeck_multivariate.ml:305 逐字；Mathlib `Collinear` 即仿射共线）；
`cyclic_set` ↦ `cyclicSet_p3`（polyhedron.hl:126）；`azim_cycle` ↦
`azimCycle_p3`；`rho_node1` ↦ `rhoNode1`；`dihV`/`arcV` ↦ Kepler.Geom 同名。
-/

/-- HOL `KCHMAMG`（local_lemmas.hl:3197）陈述定型（Prop 级；本体闭待
KCHMAMG 波：KOMWBWC 四件套 LOCAL_FAN_IMP_CYCLIC_SET /
RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT / AZIM_LAST_POINT_IN_RHO_SET2 /
FIRST_AZIM_CYCLE_EQ_RHO_NODE + 轨道面，见交付 DELIVERY.md 残差定尺）。 -/
def KCHMAMG_p35 : Prop :=
  ∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)},
    ConvexLocalFan V E FF → Circular V E →
      (∀ v ∈ V, interiorAngle1 0 FF v = Real.pi) ∧
      ∃ A : Set V3,
        (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
            A = affineSpan ℝ ({u, v, w} : Set V3)) ∧
        (0 : V3) ∈ A ∧ V ⊆ A ∧
        ∃ e : V3,
          (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
          cyclicSet_p3 V 0 e ∧
          ∀ v ∈ V,
            azimCycle_p3 V 0 e v = rhoNode1 FF v ∧
              azim 0 e v (rhoNode1 FF v) = dihV 0 e v (rhoNode1 FF v) ∧
              azim 0 e v (rhoNode1 FF v) = arcV 0 v (rhoNode1 FF v) ∧
              azim 0 e v (rhoNode1 FF v) < Real.pi

/-! ### V3 → Pi 的 coe 桥（Assembly.lean:4260 同款，rfl） -/

/-- coe 保零。 -/
theorem kchCoeZero_p35 : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

/-- coe 保减。 -/
theorem kchCoeSub_p35 (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

/-- coe 保加。 -/
theorem kchCoeAdd_p35 (a b : V3) :
    ((a + b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) + (b : Fin 3 → ℝ) := rfl

/-- coe 保数乘。 -/
theorem kchCoeSmul_p35 (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

/-! ### Pi 侧 crossProduct 线性 + ON 标架循环恒等式（Assembly.lean:4273 同款） -/

private theorem kchCrossAdd_p35 (p q r : Fin 3 → ℝ) :
    crossProduct (p + q) r = crossProduct p r + crossProduct q r := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply]

private theorem kchCrossSmul_p35 (t : ℝ) (p r : Fin 3 → ℝ) :
    crossProduct (t • p) r = t • crossProduct p r := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply]

theorem kchCrossAdd'_p35 (p q r : Fin 3 → ℝ) :
    crossProduct p (q + r) = crossProduct p q + crossProduct p r := by
  rw [← cross_anticomm (q + r) p, ← cross_anticomm q p, ← cross_anticomm r p,
    kchCrossAdd_p35, neg_add]

theorem kchCrossSmul'_p35 (t : ℝ) (p r : Fin 3 → ℝ) :
    crossProduct p (t • r) = t • crossProduct p r := by
  rw [← cross_anticomm (t • r) p, kchCrossSmul_p35, ← cross_anticomm p r, smul_neg,
    neg_neg]

/-- 右手 ON 标架：`f3 × f1 = f2`（Assembly.lean:4296 同款）。 -/
private theorem kchCrossE3E1_p35 {f1 f2 f3 : V3} (h : Orthonormal3 f1 f2 f3) :
    crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ) = (f2 : Fin 3 → ℝ) := by
  have hXf1 : (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) ⬝ᵥ (f1 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  have hXf2 : (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) ⬝ᵥ (f2 : Fin 3 → ℝ) = 1 := by
    rw [dotProduct_comm, triple_product_permutation, on3_cross h]
    exact h.2.2.1
  have hXf3 : (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) ⬝ᵥ (f3 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have hexp := on3_expand h (WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) : V3)
  rw [hXf1, hXf2, hXf3] at hexp
  simp only [zero_smul, one_smul, zero_add, add_zero] at hexp
  have hcoe : ((WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) : V3) :
      Fin 3 → ℝ) = (f2 : Fin 3 → ℝ) := by rw [hexp]
  rw [coe_toLp] at hcoe
  exact hcoe

/-- 右手 ON 标架：`f3 × f2 = -f1`（Assembly.lean:4315 同款）。 -/
private theorem kchCrossE3E2_p35 {f1 f2 f3 : V3} (h : Orthonormal3 f1 f2 f3) :
    crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ) = -(f1 : Fin 3 → ℝ) := by
  have hXf1 : (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) ⬝ᵥ (f1 : Fin 3 → ℝ) = -1 := by
    rw [dotProduct_comm, triple_product_permutation,
      ← cross_anticomm (f1 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ), dotProduct_comm, neg_dotProduct,
      on3_cross h]
    rw [h.2.2.1]
  have hXf2 : (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) ⬝ᵥ (f2 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  have hXf3 : (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) ⬝ᵥ (f3 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have hexp := on3_expand h (WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) : V3)
  rw [hXf1, hXf2, hXf3] at hexp
  simp only [zero_smul, neg_smul, one_smul, add_zero] at hexp
  have hcoe : ((WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) : V3) :
      Fin 3 → ℝ) = -(f1 : Fin 3 → ℝ) := by
    rw [hexp]; rfl
  rw [coe_toLp] at hcoe
  exact hcoe

/-! ### JBDNJJB 符号面（Trigonometry2.JBDNJJB 的符号内容；
Assembly.lean:4340 `crossDotEqSmulSin`/`:4434 sinAzimCrossSign` 同款移植） -/

/-- 点积对左关联三项和的展开（assoc-robust 局部桥）。 -/
private theorem kchDotAddSmul_p35 (a : Fin 3 → ℝ) (t1 t2 t3 : ℝ) (p q r : Fin 3 → ℝ) :
    a ⬝ᵥ (t1 • p + t2 • q + t3 • r)
      = t1 * (a ⬝ᵥ p) + t2 * (a ⬝ᵥ q) + t3 * (a ⬝ᵥ r) := by
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]

/-- crossProduct 对右参数左关联三项和的展开（assoc-robust 局部桥）。 -/
private theorem kchCrossAdd2'_p35 (p s t u : Fin 3 → ℝ) :
    crossProduct p (s + t + u)
      = crossProduct p s + crossProduct p t + crossProduct p u := by
  rw [kchCrossAdd'_p35 p (s + t) u, kchCrossAdd'_p35 p s t]

/-- `cross·w = c·sin(azim)`，`c ≥ 0`（HOL JBDNJJB3 主恒等式的符号内容）。 -/
theorem kchCrossDotSmulSin_p35 (u v w : V3) (hu : u ≠ 0) (hnc : ¬ Collinear3 0 u v) :
    ∃ c : ℝ, 0 ≤ c ∧
      (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)
        = c * Real.sin (azim 0 u v w) := by
  obtain ⟨g1, g2, g3, hf, halign⟩ := exists_on3_eq_smul u hu
  have huc : (u : Fin 3 → ℝ) = ‖u‖ • (g3 : Fin 3 → ℝ) := by
    have h := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) halign
    simpa using h
  have hax : (u - 0 : V3) = dist u 0 • g3 := by
    rw [dist_eq_norm]
    simpa using halign
  obtain ⟨-, -, hmain⟩ := azim_master 0 u v w
  obtain ⟨k1, k2, hframe⟩ := hmain
  obtain ⟨ψ, r1, r2, hv, hw, hr1, hr2⟩ := hframe g1 g2 g3 hf hax hu
  have hr1pos : 0 < r1 := hr1 hnc
  have o11 : ((g1 : Fin 3 → ℝ)) ⬝ᵥ ((g1 : Fin 3 → ℝ)) = 1 := hf.1
  have o22 : ((g2 : Fin 3 → ℝ)) ⬝ᵥ ((g2 : Fin 3 → ℝ)) = 1 := hf.2.1
  have o12 : ((g1 : Fin 3 → ℝ)) ⬝ᵥ ((g2 : Fin 3 → ℝ)) = 0 := hf.2.2.2.1
  have o13 : ((g1 : Fin 3 → ℝ)) ⬝ᵥ ((g3 : Fin 3 → ℝ)) = 0 := hf.2.2.2.2.1
  have o23 : ((g2 : Fin 3 → ℝ)) ⬝ᵥ ((g3 : Fin 3 → ℝ)) = 0 := hf.2.2.2.2.2.1
  have o21 : ((g2 : Fin 3 → ℝ)) ⬝ᵥ ((g1 : Fin 3 → ℝ)) = 0 := by
    rw [dotProduct_comm]; exact o12
  have o1u : ((g1 : Fin 3 → ℝ)) ⬝ᵥ (u : Fin 3 → ℝ) = 0 := by
    rw [huc, dotProduct_smul, o13, smul_zero]
  have o2u : ((g2 : Fin 3 → ℝ)) ⬝ᵥ (u : Fin 3 → ℝ) = 0 := by
    rw [huc, dotProduct_smul, o23, smul_zero]
  have hv' : (v : Fin 3 → ℝ) = (r1 * Real.cos ψ) • (g1 : Fin 3 → ℝ)
      + (r1 * Real.sin ψ) • (g2 : Fin 3 → ℝ) + k1 • (u : Fin 3 → ℝ) := by
    have hcc := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hv
    rw [kchCoeAdd_p35, kchCoeSmul_p35, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35,
      kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
      sub_zero] at hcc
    exact hcc
  have hw' : (w : Fin 3 → ℝ) = (r2 * Real.cos (ψ + azim 0 u v w)) • (g1 : Fin 3 → ℝ)
      + (r2 * Real.sin (ψ + azim 0 u v w)) • (g2 : Fin 3 → ℝ)
      + k2 • (u : Fin 3 → ℝ) := by
    have hcc := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hw
    rw [kchCoeAdd_p35, kchCoeSmul_p35, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35,
      kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSub_p35, kchCoeZero_p35,
      sub_zero] at hcc
    exact hcc
  have hd1 : (g1 : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) = r2 * Real.cos (ψ + azim 0 u v w) := by
    rw [hw', kchDotAddSmul_p35, o11, o12, o1u]
    ring
  have hd2 : (g2 : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) = r2 * Real.sin (ψ + azim 0 u v w) := by
    rw [hw', kchDotAddSmul_p35, o21, o22, o2u]
    ring
  have hcross : crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)
      = (‖u‖ * (r1 * Real.cos ψ)) • (g2 : Fin 3 → ℝ)
        + (-(‖u‖ * (r1 * Real.sin ψ))) • (g1 : Fin 3 → ℝ) := by
    rw [hv', huc, kchCrossSmul_p35, kchCrossAdd2'_p35, kchCrossSmul'_p35, kchCrossSmul'_p35,
      kchCrossSmul'_p35, kchCrossSmul'_p35, kchCrossE3E1_p35 hf, kchCrossE3E2_p35 hf,
      cross_self, smul_zero, smul_zero, add_zero, smul_add, smul_smul, smul_smul, smul_neg,
      neg_smul]
  rcases Classical.em (Collinear3 0 u w) with hcolw | hcolw
  · -- 退化支：w 在轴上，sin azim = 0 且 cross·w = 0（Assembly 同款）
    obtain ⟨kk, hkw⟩ := (collinear3_iff_smul (v := 0) (w := u) (w1 := w) hu).mp hcolw
    have haxw : (w : Fin 3 → ℝ) = kk • (u : Fin 3 → ℝ) := by
      have hcc := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hkw
      rw [kchCoeSub_p35, kchCoeZero_p35, sub_zero, kchCoeSmul_p35, kchCoeSub_p35,
        kchCoeZero_p35, sub_zero] at hcc
      exact hcc
    refine ⟨0, le_refl 0, ?_⟩
    have hazim0 : azim 0 u v w = 0 := by
      show (if Collinear3 0 u v ∨ Collinear3 0 u w then (0 : ℝ)
        else Classical.epsilon (AzimSpec 0 u v w)) = 0
      rw [if_pos (Or.inr hcolw)]
    rw [hazim0, Real.sin_zero, haxw, dotProduct_smul,
      dotProduct_comm, dot_self_cross (u : Fin 3 → ℝ) (v : Fin 3 → ℝ), smul_zero]
    ring
  · refine ⟨‖u‖ * r1 * r2,
      mul_nonneg (mul_nonneg (norm_nonneg u) hr1pos.le) (hr2 hcolw).le, ?_⟩
    rw [hcross, add_dotProduct, smul_dotProduct, smul_dotProduct, hd2, hd1]
    simp only [smul_eq_mul]
    have hsub : Real.sin ((ψ + azim 0 u v w) - ψ)
        = Real.sin (ψ + azim 0 u v w) * Real.cos ψ
          - Real.cos (ψ + azim 0 u v w) * Real.sin ψ := Real.sin_sub _ _
    rw [show (ψ + azim 0 u v w) - ψ = azim 0 u v w from by ring] at hsub
    rw [hsub]
    ring

/-- 正弦符号桥（JBDNJJB 消费形态）：`π ≤ azim 0 u v w` 时 `u × v · w ≤ 0`。 -/
theorem kchSinAzimCrossSign_p35 (u v w : V3) (hu : u ≠ 0) (hnc : ¬ Collinear3 0 u v)
    (hge : Real.pi ≤ azim 0 u v w) :
    (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) ≤ 0 := by
  obtain ⟨c, hc0, hcid⟩ := kchCrossDotSmulSin_p35 u v w hu hnc
  have hθ2 := azim_lt_two_pi 0 u v w
  have h1 : 0 ≤ azim 0 u v w - Real.pi := by linarith
  have h2 : azim 0 u v w - Real.pi ≤ Real.pi := by linarith
  have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  have h4 : Real.sin (azim 0 u v w) = -Real.sin (azim 0 u v w - Real.pi) := by
    rw [show azim 0 u v w = (azim 0 u v w - Real.pi) + Real.pi from by ring]
    rw [Real.sin_add]
    simp
  have hs : Real.sin (azim 0 u v w) ≤ 0 := by rw [h4]; linarith
  rw [hcid]
  exact mul_nonpos_of_nonneg_of_nonpos hc0 hs

/-! ### cyclic_set / dot-cross 面（HOL :3197 闭包小件） -/

/-- 轴向纯量倍点落在 `{0, a}` 的仿射包里（HOL `AFFINE_HULL_2` 过 0 特款；
Mathlib `affineSpan_insert_zero` 桥）。 -/
private theorem kchSmulMemAffSpanZero_p35 (a : V3) (c : ℝ) :
    c • a ∈ affineSpan ℝ ({0, a} : Set V3) := by
  show c • a ∈ (affineSpan ℝ (insert 0 ({a} : Set V3)) : Set V3)
  rw [affineSpan_insert_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))

/-- `toLp ∘ ofLp = id`（V3 coe 往返桥；Assembly `coe_toLp` 的逆）。 -/
private theorem kchToLpOfLp_p35 (x : V3) :
    WithLp.toLp 2 ((x : V3) : Fin 3 → ℝ) = x := rfl

/-- **CYCLIC_SET_IMP_NOT_COLLINEAR 面**（Wrgcvdr_cizmrrh，KCHMAMG :3394 消费）：
cyclic 集的点与轴不共线（以 `Collinear3` 渲染，供 `azim_dihv_same` 直接消费）。 -/
theorem kchNotCollinear3_of_cyclicSet_p35 {W : Set V3} {e x : V3}
    (hcy : cyclicSet_p3 W 0 e) (hx : x ∈ W) : ¬ Collinear3 0 e x := by
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := e) (w1 := x)
    (Ne.symm hcy.1)).mp hcol
  have hxm : x ∈ affineSpan ℝ ({0, e} : Set V3) := by
    have h1 : x - 0 = c • (e - 0) := hc
    simp only [sub_zero] at h1
    rw [h1]
    exact kchSmulMemAffSpanZero_p35 e c
  have hmem : x ∈ W ∩ (affineSpan ℝ ({0, e} : Set V3) : Set V3) := Set.mem_inter hx hxm
  have hmem2 : x ∈ (∅ : Set V3) := hcy.2.2.2 ▸ hmem
  exact absurd hmem2 (by simp)

/-- **DOT_POS_LT 面**：cyclic 轴自点积为正（KCHMAMG :3429 `SIMP_TAC[DOT_POS_LT;
cyclic_set]` 消费）。 -/
theorem kchCyclicDotSelfPos_p35 {W : Set V3} {e : V3} (hcy : cyclicSet_p3 W 0 e) :
    0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
  have hne : ((e : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro h
    refine hcy.1 ?_
    rw [← kchToLpOfLp_p35 e, h, ← kchCoeZero_p35, kchToLpOfLp_p35]
  exact dot_self_pos_iff _ |>.mpr hne

/-- **`v' dot e = 0` 面**（KCHMAMG :3412/:3433 消费）：`{a,b}` 平面内的点与
`a × b` 点积为零（`V ⊆ affine hull {v, w, 0}` 直接给出前提）。 -/
theorem kchCrossDotZero_of_mem_p35 {a b x : V3}
    (hx : x ∈ affineSpan ℝ (insert 0 ({a, b} : Set V3))) :
    (crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)) ⬝ᵥ (x : Fin 3 → ℝ) = 0 := by
  have hx2 : x ∈ (affineSpan ℝ (insert 0 ({a, b} : Set V3)) : Set V3) := hx
  rw [affineSpan_insert_zero] at hx2
  obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp hx2
  have hcoe : ((x : V3) : Fin 3 → ℝ)
      = m • ((a : V3) : Fin 3 → ℝ) + n • ((b : V3) : Fin 3 → ℝ) := by
    rw [← hmn, kchCoeAdd_p35, kchCoeSmul_p35, kchCoeSmul_p35]
  rw [hcoe, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm, dot_self_cross a b, dotProduct_comm, dot_cross_self a b]
  simp

end Kepler.Text
