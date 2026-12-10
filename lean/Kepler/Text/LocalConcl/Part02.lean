/-
  Part 2/3 of `Kepler.Text.LocalConcl`, split verbatim from
  `Kepler/Text/LocalConcl.lean` @ HEAD 004237b6 (module refactor lane refactor-c1b).
  No statement, definition or proof body was edited; only file layout.  Imports Part01.
-/
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto11
import Kepler.Text.LocalAuto8
import Kepler.Text.LocalAuto12
import Kepler.Text.Local.Yxionxl2
import Kepler.Text.LocalAuto14
import Kepler.Text.LocalAuto15
import Kepler.Text.LocalAuto16
import Kepler.Text.LocalAuto17
import Kepler.Text.LocalAuto18
import Kepler.Text.LocalAuto19
import Kepler.Text.LocalAuto20
import Kepler.Text.LocalAuto21
import Kepler.Text.LocalAuto22
import Kepler.Text.LocalAuto23
import Kepler.Text.LocalAuto24
import Kepler.Text.LocalAuto25
import Kepler.Text.LocalAuto26
import Kepler.Text.LocalAuto27
import Kepler.Text.LocalAuto28
import Kepler.Text.LocalAuto29
import Kepler.Text.Local.Uaghhbm
import Kepler.Text.LocalAuto31
import Kepler.Text.Local.Miqmcsn
import Kepler.Text.LocalAuto33
import Kepler.Text.LocalAuto34
import Kepler.Text.LocalAuto35
import Kepler.Text.LocalAuto36
import Kepler.Text.LocalAuto37
import Kepler.Text.LocalAuto38
import Kepler.Text.Local.Vasyyau.VasMasterKit
import Kepler.Text.Local.Vasyyau.VasTuaKit
import Kepler.Text.Local.Vasyyau.YebwjngKit
import Mathlib

import Kepler.Text.LocalConcl.Part01

namespace Kepler.Text

set_option maxHeartbeats 5000000

open Kepler.Geom Set Classical

/-! ### SCS_6I1 hexagon chain upshift (lane defix-small-w1, 2026-11-12; DEF-FIX scheme
1B of the dagcut-eval-w1 SCS_6I1 verdict): the LA20 hexagon pieces
`SCS_6M1_IMP_SCS_6T1`, `SCS_6I1_IMP_SCS_6T1`, `SCS_6I1_BERAK_BY_CSTAB`, `OEHDBEN_PRIME`
and `OEHDBEN` move here verbatim (statements and proof bodies byte-identical, zero import
edge changes), landing the chain in the one module that sees both its LA20 dependencies
and the LA26/LA27/LA1 hmn wires.  The three sorries land on this file (LA20 -3 / LocalConcl
+3; tree-wide count and root face unchanged).  ERRATUM to the eval workorder: LA16's
`JEJTVGB_p16` consumes `OEHDBEN` in live code (LocalAuto16:503) and LA16 cannot import this
file (cycle), so `JEJTVGB_p16` and its in-file-only consumer `nonlinear_imp_lp_main_estimate_p16`
move here verbatim as well; both are fully proved, so the sorry delta stays exactly 3. -/

/-- HOL `SCS_6M1_IMP_SCS_6T1` (hexagons.hl:1740). -/
theorem SCS_6M1_IMP_SCS_6T1 (hmn : main_nonlinear_terminal_v11) :
    ∀ v : ℕ → V3, v ∈ MMsV39 scs6M1 →
      (∀ i j, scsDiag 6 i j → cstab < dist (v i) (v j)) →
      v ∈ MMsV39 scs6T1 := by
  -- DISCHARGES (2026-11-13, lane sc6i1close-w1): HOL hexagons.hl:1740-1810 --
  -- `MMS_IMP_BBS_p28` -> `RRCWNSJ_p26` (generic) -> `JCYFMRP_p27` (seed edge)
  -- -> `JLXFDMJ_ge4_p27` (all-edge propagation, `scsM scs6M1 = ∅` makes the
  -- mod premise vacuous) -> `MXQTIED_concl` (6M1 -> 6T1 transfer; the 6T1
  -- upper edge bound `b = 2` is exactly the propagated `dist = 2`).
  intro v hv hdiag
  have hBB : BBsV39 scs6M1 v := MMS_IMP_BBS_p28 scs6M1 v hv
  have hdiagC : ∀ i j, scsDiag 6 i j →
      scs6M1.a i j ≤ cstab ∧ cstab < dist (v i) (v j) :=
    fun i j hd => ⟨h0_LT_B_SCS_6M1.2 i j hd, hdiag i j hd⟩
  have hk3 : 3 < scs6M1.k := by rw [K_SCS_6M1.1]; norm_num
  have hgen : scsGeneric v :=
    RRCWNSJ_p26 hmn scs6M1 v SCS_6M1_IS_SCS SCS_6M1_BASIC hv hk3
      h0_LT_B_SCS_6M1.1 hdiagC B_LE_CSTAB_6M1.1
  obtain ⟨i0, hi0⟩ :=
    JCYFMRP_p27 hmn scs6M1 v hk3 SCS_6M1_IS_SCS hv hgen SCS_6M1_BASIC
      h0_LT_B_SCS_6M1.1 CARD_SCS_M_6M1 B_LE_CSTAB_6M1.2.2.2 hdiagC
  have ha2 : scs6M1.a i0 (i0 + 1) = 2 := a_edge_6M1_p20 i0
  have hble : scs6M1.b i0 (i0 + 1) ≤ 2 * h0 := by rw [b_edge_6M1_p20 i0]
  have hlt : ∀ i, scs6M1.a i (i + 1) < scs6M1.b i (i + 1) := fun i => by
    rw [a_edge_6M1_p20 i, b_edge_6M1_p20 i]
    exact two_lt_two_h0_p20
  have hnotmem : ∀ j, j % 6 ∉ scsM scs6M1 := by
    intro j hj
    rw [SCS_M_6M1] at hj
    exact hj
  have hall0 : ∀ j, j % 6 ∉ scsM scs6M1 → dist (v j) (v (j + 1)) = 2 :=
    JLXFDMJ_ge4_p27 hmn scs6M1 v i0 hk3 SCS_6M1_IS_SCS hv hgen SCS_6M1_BASIC hi0
      h0_LT_B_SCS_6M1.1 CARD_SCS_M_6M1 hdiagC hlt ha2 hble
  have hall : ∀ j, dist (v j) (v (j + 1)) = 2 := fun j => hall0 j (hnotmem j)
  have hBB' : BBsV39 scs6T1 v := by
    have h1 := hBB.1
    have h2 := hBB.2.1
    have h3 := hBB.2.2.1
    have h4 := hBB.2.2.2
    refine ⟨h1, h2, ?_, ?_⟩
    · intro i j
      refine ⟨(h3 i j).1, ?_⟩
      show dist (v i) (v j) ≤ csAdj 6 2 6 i j
      unfold csAdj
      split_ifs with hsame hadj
      · have hvij : v i = v j :=
          (BB_VV_FUN_EQ_p26 scs6M1 v SCS_6M1_IS_SCS hBB i j).mpr hsame
        rw [hvij]
        simp
      · rcases hadj with h | h
        · have hvij : v j = v (i + 1) :=
            (BB_VV_FUN_EQ_p26 scs6M1 v SCS_6M1_IS_SCS hBB j (i + 1)).mpr h
          rw [hvij, hall i]
        · have hvji : v i = v (j + 1) :=
            (BB_VV_FUN_EQ_p26 scs6M1 v SCS_6M1_IS_SCS hBB i (j + 1)).mpr h.symm
          rw [hvji, dist_comm, hall j]
      · have hle : dist (v i) (v j) ≤ csAdj 6 (2 * h0) 6 i j := (h3 i j).2
        simp only [csAdj] at hle
        rw [if_neg hsame, if_neg hadj] at hle
        exact hle
    · exact h4
  exact MXQTIED_concl scs6M1 scs6T1 v SCS_6M1_IS_SCS SCS_6T1_IS_SCS
    SCS_6M1_BASIC SCS_6T1_BASIC (by rw [SCS_M_6M1, SCS_M_6T1]) rfl hv hBB' rfl
    (fun i => rfl)
    (fun i j => ⟨le_refl _,
      csAdj_le_p20 6 2 (2 * h0) 6 6 i j (le_of_lt two_lt_two_h0_p20) (le_refl 6)⟩)

/-- HOL `SCS_6I1_IMP_SCS_6T1` (hexagons.hl:1812). -/
theorem SCS_6I1_IMP_SCS_6T1 (hmn : main_nonlinear_terminal_v11) :
    ∀ v : ℕ → V3, v ∈ MMsV39 scs6I1 →
      (∀ i j, scsDiag 6 i j → cstab < dist (v i) (v j)) →
      v ∈ MMsV39 scs6T1 := by
  -- DISCHARGES (2026-11-13, lane sc6i1close-w1): HOL hexagons.hl:1812-1827 --
  -- `PEDSLGV2_concl` lifts the `scs_6I1` realisation to `scs_6M1` (the strict
  -- diagonal bound gives the non-strict one), then the 6M1 chain upshifts.
  intro v hv hdiag
  have hM1 : v ∈ MMsV39 scs6M1 :=
    PEDSLGV2_concl v hv (fun i j hd => le_of_lt (hdiag i j hd))
  exact SCS_6M1_IMP_SCS_6T1 hmn v hM1 hdiag

/-- HOL `SCS_6I1_BERAK_BY_CSTAB` (hexagons.hl:1831). -/
theorem SCS_6I1_BERAK_BY_CSTAB (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs6I1}
      ({scs6T1} ∪ {x | ∃ i j, scsDiag 6 i j ∧ x = scsStabDiagV39 scs6I1 i j}) := by
  -- DISCHARGES (2026-11-13, lane sc6i1close-w1): HOL hexagons.hl:1831-1888 --
  -- right-set `isScs` half: `SCS_6T1_IS_SCS` + `STAB_IS_SCS_p17` (the `a`
  -- bound on diagonals is `h0_LT_B_SCS_6I1`); non-emptiness half: if
  -- `MMs scs6I1 = ∅` the left disjunct holds, else a realisation `v` either
  -- satisfies the strict diagonal bound globally (`SCS_6I1_IMP_SCS_6T1`
  -- lands in `scs6T1`) or has a diagonal pair with `dist ≤ cstab`
  -- (`PEDSLGV1_concl` lands in that `scs_stab_diag`).
  have hk6 : 3 < scs6I1.k := by rw [K_SCS_6I1]; norm_num
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [Set.mem_union] at hs
    rcases hs with h6 | hstab
    · rw [Set.mem_singleton_iff] at h6
      rw [h6]
      exact SCS_6T1_IS_SCS
    · obtain ⟨i, j, hd, rfl⟩ := hstab
      exact STAB_IS_SCS_p17 scs6I1 i j SCS_6I1_IS_SCS SCS_6I1_BASIC hk6
        hd (h0_LT_B_SCS_6I1.2 i j hd)
  · by_cases hM : MMsV39 scs6I1 = ∅
    · exact Or.inl (fun s hs => by
        rw [Set.mem_singleton_iff] at hs
        rw [hs]
        exact hM)
    · right
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hM
      by_cases hdiag : ∀ i j, scsDiag 6 i j → cstab < dist (v i) (v j)
      · exact ⟨scs6T1, Or.inl rfl,
          Set.nonempty_iff_ne_empty.mp ⟨v, SCS_6I1_IMP_SCS_6T1 hmn v hv hdiag⟩⟩
      · push_neg at hdiag
        obtain ⟨i, j, hd, hlt⟩ := hdiag
        refine ⟨scsStabDiagV39 scs6I1 i j, Or.inr ⟨i, j, hd, rfl⟩, ?_⟩
        exact Set.nonempty_iff_ne_empty.mp
          ⟨v, PEDSLGV1_concl v i j hv hd hlt⟩

/-- HOL `OEHDBEN_PRIME` (hexagons.hl:2117). `FZIOTEF_TRANS` through
`{scs_6T1} ∪ {stab i j | diag}`, the two arrows being
`SCS_6I1_BERAK_BY_CSTAB` and `FZIOTEF_UNION (FZIOTEF_REFL scs_6T1)
SET_EQ_DIAG_STAB_6I1`. -/
theorem OEHDBEN_PRIME (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs6I1}
      {scs6T1, scsStabDiagV39 scs6I1 0 2, scsStabDiagV39 scs6I1 0 3} := by
  have hrefl : scsArrowV39 {scs6T1} {scs6T1} :=
    FZIOTEF_REFL _ (fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact SCS_6T1_IS_SCS)
  have hunion : scsArrowV39 ({scs6T1} ∪ {x | ∃ i j, scsDiag 6 i j ∧
        x = scsStabDiagV39 scs6I1 i j})
      ({scs6T1} ∪ {scsStabDiagV39 scs6I1 0 2, scsStabDiagV39 scs6I1 0 3}) :=
    FZIOTEF_UNION _ _ _ _ hrefl SET_EQ_DIAG_STAB_6I1
  exact FZIOTEF_TRANS _ _ _ (SCS_6I1_BERAK_BY_CSTAB hmn) hunion

/-- HOL `OEHDBEN` (hexagons.hl:2135): the master arrow breaking the hexagon
into the 6T1 / 5M1 / 4M2 / 3M1 terminals. `FZIOTEF_TRANS` through the
`OEHDBEN_PRIME` middle set, then `FZIOTEF_UNION (FZIOTEF_REFL scs_6T1)
(FZIOTEF_UNION AQICLXA FZIOTEF)`. -/
theorem OEHDBEN (hmn : main_nonlinear_terminal_v11) :
    scsArrowV39 {scs6I1} {scs6T1, scs5M1, scs4M2, scs3M1} := by
  have hrefl : scsArrowV39 {scs6T1} {scs6T1} :=
    FZIOTEF_REFL _ (fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact SCS_6T1_IS_SCS)
  have hset : (({scs6T1} ∪ ({scs3M1, scs5M1} ∪ {scs4M2}) : Set ScsV39)) =
      {scs6T1, scs5M1, scs4M2, scs3M1} := by
    ext s
    simp [Set.mem_insert_iff]
    tauto
  have hunion : scsArrowV39 ({scs6T1, scsStabDiagV39 scs6I1 0 2,
        scsStabDiagV39 scs6I1 0 3})
      ({scs6T1} ∪ ({scs3M1, scs5M1} ∪ {scs4M2})) :=
    FZIOTEF_UNION _ _ _ _ hrefl (FZIOTEF_UNION _ _ _ _ AQICLXA FZIOTEF)
  rw [hset] at hunion
  exact FZIOTEF_TRANS _ _ _ (OEHDBEN_PRIME hmn) hunion

/-- HOL `JEJTVGB` (JEJTVGB.hl:218): `main_nonlinear_terminal_v11` implies
`JEJTVGB_assume_v39`.
NEEDS: Hexagons.OEHDBEN — the arrow in the JEJTVGB.hl breakdown reads
`{scs6I1} -> {scs6T1, scs5M1, scs4M2, scs3M1}` (hexagons.hl:2135), while
LocalAuto1's registry binding `OEHDBEN_concl` (appendix.hl:1394) carries
the older `{..., scs3T1}` form, so the mechanical assembly
(`JEJTVGB_case_breakdown_p16` + the 22 remaining `*_concl` arrows +
`BKOSSGE_p16`) is short exactly that one theorem.  In HOL the step is
pure rewriting (`REWRITE_TAC (map UNDISCH2 [...])`). -/
theorem JEJTVGB_p16 (h : main_nonlinear_terminal_v11) : JEJTVGB_assume_v39 := by
  exact JEJTVGB_case_breakdown_p16 h (OEHDBEN h) OTMTOTJ1_concl OTMTOTJ2_concl
    OTMTOTJ3_concl OTMTOTJ4_concl
    (p16h_arrow_congr HIJQAHA_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr CNICGSF1_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr CNICGSF2_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr CNICGSF3_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    CNICGSF4_concl
    (p16h_arrow_congr CNICGSF5_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    FYSSVEV_concl ARDBZYE_concl AUEAHEH_concl
    (p16h_arrow_congr VQFYMZY_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr BNAWVNH_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr RAWZDIB_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr MFKLVDK_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr RYPDIXT_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    NWDGKXH_concl
    (p16h_arrow_congr YOBIMPP_concl rfl (by ext s; simp [Set.mem_insert_iff]; tauto))
    MIQMCSN_concl BKOSSGE_p16

/-- HOL `nonlinear_imp_lp_main_estimate` (JEJTVGB.hl:244). -/
theorem nonlinear_imp_lp_main_estimate_p16 :
    main_nonlinear_terminal_v11 → lp_main_estimate := fun h =>
  lp_main_estimate_JEJTVGB_p16.2 (JEJTVGB_p16 h)

/-! ### (d) Twin proved but the shape delta is not bridgeable (4 after
      SF-87 wired QKNVMLB3; was 5) -/

/-- WIRE `LocalAuto1.OEHDBEN_concl` <- `OEHDBEN` (verbatim twin; SF-73
rebased this exit onto the corpus original form -- mnt11 antecedent, tail
slot `scs3M1`).  Debt-consolidating wiring, sorryAx standing: the twin's
body is a pure `FZIOTEF_TRANS`/`FZIOTEF_REFL`/`FZIOTEF_UNION` combination
(combinators clean); the axiom arrives from `AQICLXA` (LA20:986),
`FZIOTEF` (LA20:1008) and `SCS_6I1_BERAK_BY_CSTAB` (this file's own
since the 2026-11-12 upshift; was LA20:1221) in the
mnt11 bank (deep roots `AQICLXA_SLICE` LA20:957 / `FUNOUYH_SLICE`
LA20:999); the debt has those known roots and self-clears when they
close. -/
theorem OEHDBEN_discharged : main_nonlinear_terminal_v11 →
    scsArrowV39 {scs6I1} {scs6T1, scs5M1, scs4M2, scs3M1} :=
  OEHDBEN

/-- WIRE `LocalAuto1.TBRMXRZ1_concl` <- `TBRMXRZ1_p22` (verbatim twin;
SF-69: registry re-based onto the corpus original form — `(g ∘ f)` order,
inner-slope `0 < f'`, concl `reEqvl h' g'`; the appendix's `f ∘ g` shape
is a false proposition, unfixedable). -/
theorem TBRMXRZ1_discharged : ∀ (f g : ℝ → ℝ) (f' g' h' x y : ℝ),
    derivedForm True f f' x (Set.univ : Set ℝ) →
    derivedForm True g g' y (Set.univ : Set ℝ) →
    derivedForm True (g ∘ f) h' x (Set.univ : Set ℝ) →
    0 < f' → f x = y → reEqvl h' g' :=
  TBRMXRZ1_p22

/-- WIRE `LocalAuto1.VPWSHTO_concl` <- `VPWSHTO_PRIME_p15` (verbatim twin;
SF-63 rebased this exit onto the corpus original `VPWSHTO_PRIME` form).
Debt-consolidating wiring, sorryAx standing: the twin's body refines to the
still-sorried master `VPWSHTO_p15` (LA15:409), so this exit still shows
`sorryAx`; the debt has that single known root and self-clears when the
root is filled. -/
theorem VPWSHTO_discharged : ∀ vv : ℕ → V3,
    ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) ⊆ ballAnnulus →
    Kepler.Packing ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) →
    vv 0 ≠ vv 1 → vv 0 ≠ vv 1 → vv 0 ≠ vv 2 → vv 0 ≠ vv 3 →
    vv 0 ≠ vv 4 → vv 1 ≠ vv 2 → vv 1 ≠ vv 3 → vv 1 ≠ vv 4 →
    vv 2 ≠ vv 3 → vv 2 ≠ vv 4 → vv 3 ≠ vv 4 →
    norm (vv 0 - vv 1) = 2 → norm (vv 1 - vv 2) = 2 → norm (vv 2 - vv 3) = 2 →
    norm (vv 3 - vv 4) = 2 → norm (vv 4 - vv 0) = 2 →
    ∃ i : ℕ, i ∈ Set.Icc (0 : ℕ) 4 ∧
      norm (vv i - vv ((i + 2) % 5)) ≤ 1 + Real.sqrt 5 ∧
      norm (vv i - vv ((i + 3) % 5)) ≤ 1 + Real.sqrt 5 :=
  VPWSHTO_PRIME_p15

/-- WIRE `LocalAuto1.XWNHLMD_concl` <- `XWNHLMD_p26` (verbatim twin; SF-71
added the corpus `s.d ≤ s'.d` antecedent).  Debt-consolidating wiring,
sorryAx standing: the twin's own body is clean, but the axiom arrives via
`XWNHLMD_MM_p26` -> `SGTRNAF_p27` -> `UXCKFPE2_p27` -> `UXCKFPE_p24` from
the LA24 case bank (`XWITCCN_CASE_3/4/5/6_IS_SCS_p24`, sorries at
LA24:1387/1128/1163/1196); the debt has that single known root bank and
self-clears when the four cases close. -/
theorem XWNHLMD_discharged : ∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s →
    isScsV39 s' → scsBasicV39 s → scsBasicV39 s' → s.k = s'.k →
    s.d ≤ s'.d →
    v ∈ MMsV39 s → BBsV39 s' v →
    scsArrowV39 {s} {s'} :=
  XWNHLMD_p26

/-- WIRE `LocalAuto1.QKNVMLB3_concl` <- `QKNVMLB3_p35` (verbatim twin,
LA35:33360).  SF-87 re-based this exit onto the corpus original form:
the half-slice realisation pair is carried as the corpus two-equation
antecedents `scsHalfSliceV39 s p q d' mkj = s'` /
`scsHalfSliceV39 s q p d'' mkj = s''` (QKNVMLB.hl:10665/:10666; twin
`hs'`/`hs''` same direction) instead of the `(s', s'') = scsSliceV39 ...`
tuple slot -- inter-derivable via the `scsSliceV39` def +
`Prod.mk.injEq` (content-preserving); the realisations stay inlined (=
the `let vv'`/`let vv''` shape of the proved master `QKNVMLB3`,
QKNVMLB.hl:10665-10675; `vv (i MOD s'.k + p MOD s.k)` at :10667 and
`vv (i MOD s''.k + q MOD s.k)` at :10669, RULING 2026-09-21 IV).
Debt: measured CLEAN at this exit -- the twin case-splits onto
`QKNVMLB3_Eq4_p35`/`QKNVMLB3_LE4_p35`, both PROVED through the
`tausplit_le4` assembly (LA35:32955; the old "still-sorried branches"
blocker is voided by lkgrqui-le4eq4-fin-w2), and its axiom face is
`[propext, Classical.choice, Quot.sound]` (the tausplit chain is closed;
the recon-era pmPlaneCrowding-pollution expectation no longer applies to
this item).
History: HOLD (d) 2026-09-19..2026-10-31 (SF-66 had already fixed
the index convention; the tuple slot was the remaining registry
delta). -/
theorem QKNVMLB3_discharged : ∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    taustarV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      taustarV39 s'' (fun i => vv (i % s''.k + q % s.k)) ≤ taustarV39 s vv :=
  fun s s' s'' p q d' d'' mkj vv hs' hs'' hMM hscs hdiag hsl hd =>
    QKNVMLB3_p35 (vv' := fun i => vv (i % s'.k + p % s.k))
      (vv'' := fun i => vv (i % s''.k + q % s.k))
      s s' s'' p q d' d'' mkj vv hs' hs'' rfl rfl hMM hscs hdiag hsl hd

/-! ## Debt ledger (`#print axioms` ground truth)

The WIRE entries that transitively rest on a `sorry` show `sorryAx` here —
by design (assembly mode).  Of the 16 classic discharges, six are sorry-free
(`YXIONXL3`, `EYYPQDW`, `EYYPQDW2`, `EYYPQDW3`, `unadorned_MMs`, `HXHYTIJ`;
per the 2026-09-21 log); the other ten rest on their waves' own sorried
inputs (e.g. `YXIONXL1` via an LA12 wave input, `PQCSXWG2` via
`PQCSXWG2_ATREAL_p11`).  Every HOLD entry depends on `sorryAx` outright. -/

#print axioms YXIONXL1_discharged
#print axioms YXIONXL3_discharged
#print axioms EYYPQDW_discharged
#print axioms EYYPQDW2_discharged
#print axioms EYYPQDW3_discharged
#print axioms unadorned_MMs_discharged
#print axioms HXHYTIJ_discharged
#print axioms PQCSXWG2_discharged
#print axioms GSXRFWM_discharged
#print axioms AUEAHEH_discharged
#print axioms ZNLLLDL_discharged
#print axioms VQFYMZY_discharged
#print axioms BNAWVNH_discharged
#print axioms RAWZDIB_discharged
#print axioms MFKLVDK_discharged
#print axioms RYPDIXT_discharged
#print axioms XWITCCN_discharged
#print axioms XWITCCN2_discharged
#print axioms AYQJTMD_discharged
#print axioms EAPGLE_discharged
#print axioms JKQEWGV1_discharged
#print axioms JKQEWGV2_discharged
#print axioms JKQEWGV3_discharged
#print axioms ZLZTHIC_discharged
#print axioms UAGHHBM_discharged
#print axioms LKGRQUI_discharged
#print axioms ODXLSTCv2_discharged
#print axioms IMJXPHRv2_discharged
#print axioms NUXCOEAv2_discharged
#print axioms PQCSXWG1_discharged
#print axioms FEKTYIY_discharged
#print axioms AURSIPD_discharged
#print axioms PPBTYDQ_discharged
#print axioms MXQTIED_discharged
#print axioms AXJRPNC_discharged
#print axioms RRCWNSJ_discharged
#print axioms JCYFMRP_discharged
#print axioms TFITSKC_discharged
#print axioms AQICLXA_discharged
#print axioms FUNOUYH_discharged
#print axioms HIJQAHA_discharged
#print axioms CNICGSF1_discharged
#print axioms CNICGSF2_discharged
#print axioms CNICGSF3_discharged
#print axioms CNICGSF4_discharged
#print axioms CNICGSF5_discharged
#print axioms ARDBZYE_discharged
#print axioms FYSSVEV_discharged
#print axioms NWDGKXH_discharged
#print axioms YOBIMPP_discharged
#print axioms MIQMCSN_discharged
#print axioms BKOSSGE_discharged
#print axioms YRTAFYH_discharged
#print axioms MHAEYJN_discharged
#print axioms CUXVZOZ_discharged
#print axioms CJBDXXN_discharged
#print axioms OTMTOTJ1_discharged
#print axioms OTMTOTJ2_discharged
#print axioms OTMTOTJ3_discharged
#print axioms OTMTOTJ4_discharged
#print axioms ASSWPOW_discharged
#print axioms DRNDRDV_discharged
#print axioms QKNVMLB1_discharged
#print axioms QKNVMLB2_discharged
#print axioms QKNVMLB3_discharged


/-! ### Consumption upshift (lane la1concl-reroute-w1, 2026-10):
the `JEJTVGB_p16` assembly assembled from THIS file's WIRE exits, so the
e2e cone consumes the assembly layer instead of the LocalAuto1 registry
sorries.  Statement = this file's own `JEJTVGB_p16` (the LA16 original,
upshifted here 2026-11-12 by lane defix-small-w1) verbatim; body =
`LocalAuto16.JEJTVGB_case_breakdown_p16` with the 21 registry slots
refilled from this file's `*_discharged` exits (`_concl` -> `_discharged`,
positions verbatim modulo the arrow-set-equality shims, which are the same
`p16h_arrow_congr` wraps as in LocalAuto16).  The a01 slot keeps
`(OEHDBEN h)` (this file's own since the upshift) and the a23 slot keeps
`BKOSSGE_p16` (LA16 original, debt-identical to today's chain).  Zero new proof debt: no new
proof obligation is discharged here, the axiom faces of all 21 exits are
untouched. -/

/-- HOL `JEJTVGB` assembly, consumption-upshift version (lane
la1concl-reroute-w1): same statement as this file's `JEJTVGB_p16` (the
LA16 original, upshifted into this file by lane defix-small-w1), with
the LocalAuto1 registry arrows replaced by this file's `*_discharged`
exits (debt flows along the proof term, per the ASSEMBLY WAVE contract).
After `Kepler.Assembly` re-points its two consumption sites at
`nonlinear_imp_lp_main_estimate_p16_discharged`, the moved
`JEJTVGB_p16` chain stays outside the e2e cone (registry fidelity only). -/
theorem JEJTVGB_p16_discharged (h : main_nonlinear_terminal_v11) :
    JEJTVGB_assume_v39 := by
  exact JEJTVGB_case_breakdown_p16 h (OEHDBEN h) OTMTOTJ1_discharged
    OTMTOTJ2_discharged OTMTOTJ3_discharged OTMTOTJ4_discharged
    (p16h_arrow_congr (HIJQAHA_discharged h) rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr CNICGSF1_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr CNICGSF2_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr CNICGSF3_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    CNICGSF4_discharged
    (p16h_arrow_congr CNICGSF5_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (FYSSVEV_discharged h) (ARDBZYE_discharged h) AUEAHEH_discharged
    (p16h_arrow_congr VQFYMZY_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr BNAWVNH_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr RAWZDIB_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr MFKLVDK_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (p16h_arrow_congr RYPDIXT_discharged rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (NWDGKXH_discharged h)
    (p16h_arrow_congr (YOBIMPP_discharged h) rfl
      (by ext s; simp [Set.mem_insert_iff]; tauto))
    (MIQMCSN_discharged h) BKOSSGE_p16
/-- Assembly-side switch wrapper, mirrors `LocalAuto16.
nonlinear_imp_lp_main_estimate_p16`; `Kepler.Assembly`'s two consumption
sites (`linearProgrammingResults`, `textCapstone`) re-point to this name. -/
theorem nonlinear_imp_lp_main_estimate_p16_discharged :
    main_nonlinear_terminal_v11 → lp_main_estimate := fun h =>
  lp_main_estimate_JEJTVGB_p16.2 (JEJTVGB_p16_discharged h)

#print axioms JEJTVGB_p16_discharged
#print axioms nonlinear_imp_lp_main_estimate_p16_discharged

/-! ### S1 wiring capstone (lane localconcl-wiring-w1, 2026-11-03):

the e2e cone consumed only this file's `nonlinear_imp_lp_main_estimate_p16_discharged`
assembly (via `Kepler.Assembly.linearProgrammingResults`/`textCapstone`); the other
47 twin-body `*_discharged` registry exits (orphan-scout WIRE table, 2026-11-03 logs,
`orphan_hist_full.out`) were reachable from NO e2e root.  This capstone re-exposes them
as ONE conjunction whose first conjunct is exactly that p16 switch statement, so the
Assembly re-point is statement-preserving (GATE_MODE=REWIRE, RW_DONOR = this name).

Anchors (per the orphan-scout discipline, no fabricated edges): every conjunct is
asserted in the verbatim wording of its `*_discharged` exit above, and the body is
the assembly `<exit_1, ..., exit_N>` -- zero new proof obligations, zero new imports,
debt flows along the proof term per the ASSEMBLY WAVE contract (LEDGER above).
Per-exit twin pointers: the exit docstrings and the LEDGER (c)/(d) entries.
Unwired and staying so this wave: the 21 HOLD stubs ((a) no-twin 5, (b) circular
re-export 11, (c) shape-blocked 5) -- their bodies are bare `sorry` with reason
recorded; wiring them would only visualize the registry sorry itself.
-/

/-- S1 aggregate wiring capstone (47 exits + the p16 switch as conjunct 1).
Conjunct order: orphan-scout WIRE increments, descending.  See the section
comment above for the wiring discipline and the per-exit anchors. -/
theorem localconcl_wire_capstone_w1 (hmn : main_nonlinear_terminal_v11) :
    (main_nonlinear_terminal_v11 → lp_main_estimate) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → s.k = 4 → v ∈ MMsV39 s →
      scsGeneric v) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
    ¬Circular (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3) (v w : V3),
    isScsV39 s → BBsV39 s vv → taustarV39 s vv < 0 →
    Lunar v w (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) → 3 < s.k →
    interiorAngle1 0 (Set.range fun i => (vv i, vv (i + 1))) v <
      Real.pi / 2) ∧
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 2} {scs5M1, scs3M1}) ∧
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 → s = 1 ∨ s = -1 →
      v3 = mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 s →
      Coplanar ({v0, v1, v2, v3} : Set V3) ∧
      x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧
      ∃ t : ℝ, 0 < t ∧ t • cross3 (v3 - v0) (v1 - v0) = s • cross3 (v1 - v0) (v2 - v0)) ∧
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 3} {scs4M2}) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
    solLocal (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) < Real.pi) ∧
    (∀ vv : ℕ → V3,
    ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) ⊆ ballAnnulus →
    Kepler.Packing ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) →
    vv 0 ≠ vv 1 → vv 0 ≠ vv 1 → vv 0 ≠ vv 2 → vv 0 ≠ vv 3 →
    vv 0 ≠ vv 4 → vv 1 ≠ vv 2 → vv 1 ≠ vv 3 → vv 1 ≠ vv 4 →
    vv 2 ≠ vv 3 → vv 2 ≠ vv 4 → vv 3 ≠ vv 4 →
    norm (vv 0 - vv 1) = 2 → norm (vv 1 - vv 2) = 2 → norm (vv 2 - vv 3) = 2 →
    norm (vv 3 - vv 4) = 2 → norm (vv 4 - vv 0) = 2 →
    ∃ i : ℕ, i ∈ Set.Icc (0 : ℕ) 4 ∧
      norm (vv i - vv ((i + 2) % 5)) ≤ 1 + Real.sqrt 5 ∧
      norm (vv i - vv ((i + 3) % 5)) ≤ 1 + Real.sqrt 5) ∧
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 →
      ContinuousAt (fun q => mkPlanar2 v0 v1 q x1 x2 x3 x5 x6 s) v2) ∧
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    ContinuousAt (fun q => mkSimplex1 v0 v1 v2 x1 x2 x3 x4 q x6) x5) ∧
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 →
      ContinuousAt (fun q => mkPlanar2 v0 v1 v2 x1 x2 q x5 x6 s) x3) ∧
    (∀ (s t : ScsV39), isScsV39 s → transferV39 s t → scsArrowV39 {s} {t}) ∧
    (main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s →
      scsGeneric v →
      3 ≤ dist (v (p1 + 1)) (v (p1 + k - 1)) →
      (∀ i j, scsDiag k i j ∧ psort k (i, j) ≠ psort k (p1 + 1, p1 + k - 1) →
        s.a i j < dist (v i) (v j)) →
      (∀ i j, scsDiag k i j → 4 * h0 < s.b i j) →
      interiorAngle1 0 FF (v p1) < Real.pi →
      (Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
        interiorAngle1 0 FF (v (p1 + k - 1)) < Real.pi) →
      s.a p1 (p1 + k - 1) = 2 → s.b p1 (p1 + k - 1) ≤ 2 * h0 →
      2 ≤ dist (v (p1 + 1)) (v p1) →
      dist (v (p1 + 1)) (v p1) ≤ cstab →
      dist (v p1) (v (p1 + k - 1)) = 2) ∧
    (main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s →
      scsGeneric v →
      3 ≤ dist (v (p1 + k - 1)) (v (p1 + 1)) →
      (∀ i j, scsDiag k i j ∧ psort k (i, j) ≠ psort k (p1 + k - 1, p1 + 1) →
        s.a i j < dist (v i) (v j)) →
      (∀ i j, scsDiag k i j → 4 * h0 < s.b i j) →
      interiorAngle1 0 FF (v p1) < Real.pi →
      (Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
        interiorAngle1 0 FF (v (p1 + 1)) < Real.pi) →
      s.a p1 (p1 + 1) = 2 → s.b p1 (p1 + 1) ≤ 2 * h0 →
      2 ≤ dist (v (p1 + k - 1)) (v p1) →
      dist (v (p1 + k - 1)) (v p1) ≤ cstab →
      dist (v p1) (v (p1 + 1)) = 2) ∧
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧ x4 = dist v3 v2 ^ 2 ∧
      0 < ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((v2 - v0 : V3) : Fin 3 → ℝ) ((v3 - v0 : V3) : Fin 3 → ℝ))) ∧
    (∀ (f g : ℝ → ℝ) (f' g' h' x y : ℝ),
    derivedForm True f f' x (Set.univ : Set ℝ) →
    derivedForm True g g' y (Set.univ : Set ℝ) →
    derivedForm True (g ∘ f) h' x (Set.univ : Set ℝ) →
    0 < f' → f x = y → reEqvl h' g') ∧
    (∀ (s : ScsV39) (i j : ℕ) (c : ℝ),
    isScsV39 s → s.a i j ≤ c → c ≤ s.b i j → 3 < s.k →
    ¬(i % s.k = j % s.k) → ¬s.J i j →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k → ¬(c = s.am i j)) →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k →
      2 < s.a i j ∨ 2 * h0 < s.b i j) →
    scsArrowV39 {s} (setOfList (subdivV39 s i j c))) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), 3 < s.k → isScsV39 s →
    scsGeneric v → v ∈ MMsV39 s →
    3 + {i | i < s.k ∧ scsIsStr s v i}.ncard ≤ s.k) ∧
    (∀ y1 y2 y6 : ℝ,
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      (Set.univ : Set ℝ)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 →
    3 < s.k →
    (∀ i, s.a i (i + 1) = 2) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    ∃ i, dist (v i) (v (i + 1)) = 2) ∧
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
      (f : V3 → ℝ → V3) (v w u : V3),
      ConvexLocalFan V E FF →
      Lunar v w V E →
      Deformation f V a b →
      interiorAngle1 0 FF v < Real.pi →
      u ∈ V → u ≠ v → u ≠ w →
      (∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u') →
      (∀ t ∈ Icc a b, f u t ∈ affineSpan ℝ ({0, v, w, u} : Set V3)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        ConvexLocalFan ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)
          ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
        Lunar v w ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    scsBasicV39 s → 3 < s.k → v ∈ MMsV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    (∀ i, s.b i (i + 1) ≤ cstab) → scsGeneric v) ∧
    (∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    3 < s.k → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    s.a (i + 1) (i + 2) = 2 → s.b (i + 1) (i + 2) = 2 * h0 →
    dist (v i) (v (i + 1)) = 2 →
    (∀ i j, scsDiag s.k i j → (s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) ∧
      4 * h0 < s.b i j) →
    2 < s.b i (i + 1) → s.a (i + 2) (i + 3) < s.b (i + 2) (i + 3) →
    dist (v (i + 1)) (v (i + 2)) = 2) ∧
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
      (f : V3 → ℝ → V3),
      ConvexLocalFan V E FF →
      Generic V E →
      Deformation f V a b →
      (∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
        interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        ConvexLocalFan ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)
          ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
        Generic ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    v ∈ MMsV39 s → s.k = 4 → scsBasicV39 s →
    s.b i (i + 1) ≤ 2 * h0 → s.b (i + 1) (i + 2) ≤ 2 * h0 →
    xrr (norm (v i)) (norm (v (i + 2))) (dist (v i) (v (i + 2))) ≤ 15.53) ∧
    (∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s →
    isScsV39 s' → scsBasicV39 s → scsBasicV39 s' → scsM s = scsM s' →
    s.k = s'.k → v ∈ MMsV39 s → BBsV39 s' v → s.d = s'.d →
    (∀ i, s'.a i (i + 1) = s.a i (i + 1)) →
    (∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j) → v ∈ MMsV39 s') ∧
    (∀ (s : ScsV39) (v : ℕ → V3) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → v ∈ MMsV39 s → (∀ i, s.b i (i + 1) ≤ cstab) →
    Lunar (v i) (v j) (Set.range v) (Set.range fun i => {v i, v (i + 1)}) →
    s.k = 6 ∧ v j = v (i + 3)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → 3 < s.k →
    ¬Coplanar (({0} ∪ Set.range v : Set V3))) ∧
    (∀ (s : ScsV39) (vv ww : ℕ → V3), isScsV39 s →
    vv ∈ BBprime2V39 s → BBsV39 s ww →
    taustarV39 s vv < taustarV39 s ww ∨ BBindexV39 s vv ≤ BBindexV39 s ww) ∧
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s →
    azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
    k = s.k → 3 < k →
    ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) →
    w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3) →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, scsDiag k l i → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1)))) ∧
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ),
    isScsV39 s → w ∈ MMsV39 s →
    azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
    ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) →
    w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3) →
    k = s.k → 3 < k →
    (j % k = (l + 1) % k ∨ (j + 1) % k = l % k) →
    s.a j l = dist (w j) (w l) → s.a j l < s.b j l →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) →
    (∀ i, scsDiag k l i → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1)))) ∧
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s → k = s.k → 3 < k →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, ¬(i % k = l % k) → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    False) ∧
    (∀ (u v p : V3), ¬Collinear ℝ ({0, v, p} : Set V3) →
    ¬Collinear ℝ ({0, u, p} : Set V3) →
    arcV 0 u p + arcV 0 p v < Real.pi →
    ¬(0 ∈ convexHull ℝ ({u, v} : Set V3))) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprime2V39 s ≠ ∅) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprimeV39 s ≠ ∅) ∧
    (∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s →
    isScsV39 s' → scsBasicV39 s → scsBasicV39 s' → s.k = s'.k →
    s.d ≤ s'.d →
    v ∈ MMsV39 s → BBsV39 s' v →
    scsArrowV39 {s} {s'}) ∧
    (∀ s : ScsV39, unadornedV39 s → MMsV39 s = BBprime2V39 s) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → MMsV39 s ≠ ∅) ∧
    (scsArrowV39 {scs3M1} {scs3T1, scs3T5}) ∧
    ((∀ s ∈ sInitListV39, MMsV39 s = ∅) → JEJTVGB_assume_v39) ∧
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop),
    isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    scsArrowV39 {s} {s', s''}) ∧
    (main_nonlinear_terminal_v11 →
    scsArrowV39 {scs6I1} {scs6T1, scs5M1, scs4M2, scs3M1}) ∧
    (∀ (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv : ℕ → V3),
    MMsV39 s vv → s.bm p q < 4 → (s.k = 4 ∨ s.bm p q ≤ cstab) → isScsV39 s →
    d' < 0.9 → scsDiag s.k p q →
    BBsV39 (scsHalfSliceV39 s p q d' mkj)
      (fun i => vv (i % (scsHalfSliceV39 s p q d' mkj).k + p % s.k))) ∧
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    dsvV39 s vv ≤ dsvV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      dsvV39 s'' (fun i => vv (i % s''.k + q % s.k))) ∧
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    taustarV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      taustarV39 s'' (fun i => vv (i % s''.k + q % s.k)) ≤ taustarV39 s vv) ∧
    (∀ (s : ScsV39) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → 3 < s.k → scsDiag s.k i j → s.a i j ≤ cstab →
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j)) ∧
    (scsArrowV39 {scsStabDiagV39 scs4I3 0 2} {scs4T4})
  := ⟨nonlinear_imp_lp_main_estimate_p16_discharged, GSXRFWM_discharged, JKQEWGV2_discharged,
      JKQEWGV3_discharged, AQICLXA_discharged, EYYPQDW_discharged, FUNOUYH_discharged,
      JKQEWGV1_discharged, VPWSHTO_discharged, EYYPQDW3_discharged, PQCSXWG2_discharged,
      EYYPQDW2_discharged, YXIONXL1_discharged, CJBDXXN_discharged, CUXVZOZ_discharged,
      PQCSXWG1_discharged, TBRMXRZ1_discharged, UAGHHBM_discharged, AURSIPD_discharged,
      DRNDRDV_discharged, JCYFMRP_discharged hmn, MHAEYJN_discharged, RRCWNSJ_discharged hmn,
      TFITSKC_discharged hmn, ZLZTHIC_discharged, ASSWPOW_discharged, MXQTIED_discharged,
      AXJRPNC_discharged, FEKTYIY_discharged, HXHYTIJ_discharged, IMJXPHRv2_discharged,
      NUXCOEAv2_discharged, ODXLSTCv2_discharged, PPBTYDQ_discharged, XWITCCN2_discharged,
      XWITCCN_discharged, XWNHLMD_discharged, unadorned_MMs_discharged, AYQJTMD_discharged,
      BKOSSGE_discharged, EAPGLE_discharged, LKGRQUI_discharged, OEHDBEN_discharged,
      QKNVMLB1_discharged, QKNVMLB2_discharged, QKNVMLB3_discharged, YRTAFYH_discharged,
      ZNLLLDL_discharged⟩

/-! ### LA35 materialization capstone (lane la35-root-w1, 2026-11-03,
after the la35-mat-scout workorder R1): the 88 public top-level
LocalAuto35 exits that no e2e root reaches (orphan-scout 741 account =
88 top-level + 653 aux; 268 private + 29 derived items are structurally
unreachable by pure wiring) are re-exposed as ONE conjunction -- 71
exits implemented, 17 dropped because their statements name
LA35-module-private constants, are `def`-kind statement
definitions (not proven exits), or are universe-polymorphic (which
would break the mandated Assembly consumption shape) -- all per the
workorder's no-forcing rule (see the theorem docstring) -- and a type-preserving w2 forward re-points the
Assembly `textCapstone` consumer with `.1` projection semantics
unchanged (S1 precedent `ebe0d0b7`).  Measured on HEAD 0c445f94: full
88-seed closure = +453 fresh nodes (444 LA35 + 9 LA23), sorried-0,
standard-three axiom face (scout logs/la35_group_r1.out,
la35_axprobe.out); the exact kit yield is re-measured at the
orchestrator e2e gate. -/

/-! ### LA22 materialization capstone (lane lv7-w1, 2026-11-04,
after the leftover-mat-scout workorder §2-16 LV7): the 88 public
top-level LocalAuto22 clean exits that no e2e root reaches are
re-exposed as ONE conjunction -- 87 exits implemented, 1
dropped (equation-compiler lemmas with no source signature, def-kind
statement definitions, or statements naming module-private constants)
-- all per the no-forcing rule (see the theorem docstring).
Measured on HEAD 1e139a28 (baseline I): the 88-seed closure = +137
fresh nodes, sorried-0, standard-three axiom face (scout logs/probe2.out
GROUP_VS_CONE, axprobe.out SYNQIWN_p22 = standard three); the exact kit
yield is re-measured at the orchestrator e2e gate (lv-wire-w2 wiring). -/

/-- LA22 materialization capstone (scout lane leftover-mat-scout §2-16 LV7,
implementation lane lv7-w1, 2026-11-04).  The public top-level
LocalAuto22 exits unreachable from every e2e root and sorried-0 in
their whole closure (probe1: 163 top-level exits = 88 clean + 75
sorried; the 75 sorried exits are excluded per the workorder -- not one
enters; probe2: 88-seed closure GROUP_FRESH_VS_CONE 137, GROUP_SORRIED
0, i.e. sorried-0, K_SORRIED 134 and K_AXIOM 624 unchanged).
Implemented here: 87 of the 88.  Of these, 53 carry their verbatim source signature and 34 are equation-lemma exits carried by their verbatim printer signature.  Dropped per the
no-forcing rule ("抽不出/不一致 → 剔除并如实报"), mechanically detected
by the generator, recorded one by one:
--   assocdV39.eq_def: universe-polymorphic statement (free universe in Sort/Type position); a universe parameter would change the capstone shape

Anchors (no fabricated edges): every conjunct is asserted verbatim --
for plain seeds the conjunct text is the declaration's source signature
in LocalAuto22.lean (binders + conclusion, copied verbatim and
mechanically split at the binder/conclusion separator by the generator
gen_items.py); for equation-lemma exits (`X.eq_1`/`X.eq_def` generated
by the equation compiler, present in no source file as a declaration)
the conjunct text is the `#check @name` printer dump
(logs/sigprobe_88.out), which re-elaborates to the very same type;
semantic identity is re-verified by the elaboration of the `<...>`
assembly below (each component must unify definitionally with its
conjunct).  Conjunct order: the seed-list order (probe1 LA22 sorried-0
list = seeds_clean.txt LA22 subset), drops removed.  Body = the
assembly of the exit constants -- zero new proof obligations, zero new
imports. -/
theorem la22_capstone_w1 :
    -- 1. CARD_3_SUBSET_p22 (LA22:1147; HOL `CARD_3_SUBSET`)
    (∀ (f : ℕ → Prop)
    ,
          {i | i < 3 ∧ f i}.ncard ≤ 3
    ) ∧
    -- 2. DOT_LSUB_p22 (LA22:138; HOL `DOT_LSUB`)
    (∀ (x y z : V3)
    ,
          (x - y) ⬝ᵥ z = x ⬝ᵥ z - y ⬝ᵥ z
    ) ∧
    -- 3. DOT_RSUB_p22 (LA22:143; HOL `DOT_RSUB`)
    (∀ (x y z : V3)
    ,
          x ⬝ᵥ (y - z) = x ⬝ᵥ y - x ⬝ᵥ z
    ) ∧
    -- 4. I_LT_J_LT_5_EXPLICIT_p22 (LA22:1162; HOL `I_LT_J_LT_5_EXPLICIT`)
    (∀ (i j : ℕ)
    ,
          (i < j ∧ j < 5) ↔
          ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨
            (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) ∨
            (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4))
    ) ∧
    -- 5. MOD_5_EXPLICIT_p22 (LA22:1170; HOL `MOD_5_EXPLICIT`)
    (0 % 5 = 0 ∧ 1 % 5 = 1 ∧ 2 % 5 = 2 ∧ 3 % 5 = 3 ∧ 4 % 5 = 4 ∧
          5 % 5 = 0 ∧ 6 % 5 = 1 ∧ 7 % 5 = 2
    ) ∧
    -- 6. MOD_EQ_MOD_SHIFT_p22 (LA22:1108; HOL `MOD_EQ_MOD_SHIFT`)
    (∀ {n x1 x2 y : ℕ} (hn : n ≠ 0)
    ,
          ((y + x1) % n = (y + x2) % n) ↔ (x1 % n = x2 % n)
    ) ∧
    -- 7. REAL_OPEN_REAL_INTERVAL_p22 (LA22:361; HOL `REAL_OPEN_REAL_INTERVAL`)
    (∀ (a b : ℝ)
    ,
          IsOpen (Set.Ioo a b)
    ) ∧
    -- 8. SYNQIWN_p22 (LA22:1815; HOL `SYNQIWN`)
    (∀ (h : main_nonlinear_terminal_v11) (s : ScsV39) (v : ℕ → V3) (i k : ℕ)
          (h1 : isScsV39 s) (h2 : BBsV39 s v) (hkk : s.k = k) (h3 : 3 < k)
          (hears : (norm (v (i + 1)) = 2 ∧ dist (v i) (v (i + k - 1)) = 2) ∨
            (norm (v (i + k - 1)) = 2 ∧ dist (v i) (v (i + 1)) = 2) ∨
            (norm (v (i + 1)) = 2 ∧ norm (v (i + k - 1)) = 2) ∨
            (dist (v i) (v (i + 1)) = 2 ∧ dist (v i) (v (i + k - 1)) = 2) ∨
            (norm (v (i + 1)) = 2 ∧ dist (v i) (v (i + 1)) = 2) ∨
            (norm (v (i + k - 1)) = 2 ∧ dist (v i) (v (i + k - 1)) = 2))
          (he1 : dist (v i) (v (i + 1)) ≤ 2 * h0)
          (he2 : dist (v i) (v (i + k - 1)) ≤ 2 * h0)
          (hc : cstab ≤ dist (v (i + 1)) (v (i + k - 1))),
          Real.pi / 2 < azim 0 (v i) (v (i + 1)) (v (i + k - 1))
    ) ∧
    -- 9. basic_examples_p22 (LA22:2591; no HOL anchor line in file docstring)
    (scsBasicV39 scs6I1 ∧
          scsBasicV39 scs5I1 ∧
          scsBasicV39 scs5I2 ∧
          scsBasicV39 scs5I3 ∧
          scsBasicV39 scs4I1 ∧
          scsBasicV39 scs4I2 ∧
          scsBasicV39 scs4I3 ∧
          scsBasicV39 scs3I1 ∧
          scsBasicV39 scs6T1 ∧
          scsBasicV39 scs5T1 ∧
          scsBasicV39 scs4T1 ∧
          scsBasicV39 scs4T2 ∧
          scsBasicV39 scs4T3 ∧
          scsBasicV39 scs4T4 ∧
          scsBasicV39 scs4T5 ∧
          scsBasicV39 scs3T1 ∧
          scsBasicV39 scs3T2 ∧
          scsBasicV39 scs3T3 ∧
          scsBasicV39 scs3T4 ∧
          scsBasicV39 scs3T5 ∧
          scsBasicV39 scs3T6' ∧
          scsBasicV39 scs3T7 ∧
          scsBasicV39 scs6M1 ∧
          scsBasicV39 scs5M1 ∧
          scsBasicV39 scs5M2 ∧
          scsBasicV39 scs4M1 ∧
          scsBasicV39 scs4M2 ∧
          scsBasicV39 scs4M3' ∧
          scsBasicV39 scs4M4' ∧
          scsBasicV39 scs4M5' ∧
          scsBasicV39 scs4M6' ∧
          scsBasicV39 scs4M7 ∧
          scsBasicV39 scs4M8 ∧
          scsBasicV39 scs3M1
    ) ∧
    -- 10. const1_pos_p22 (LA22:1195; HOL `const1_pos`)
    (0 < const1_p22
    ) ∧
    -- 11. csAdj_ge2_p22 (LA22:881; no HOL anchor line in file docstring)
    (∀ {k : ℕ} {a1 a2 : ℝ} (h1 : 2 ≤ a1) (h2 : 2 ≤ a2) {i j : ℕ}
          (h : ¬ (i % k = j % k)),
          2 ≤ csAdj k a1 a2 i j
    ) ∧
    -- 12. cs_adj_SUC_p22 (LA22:899; HOL `cs_adj_SUC`)
    (∀ {k : ℕ} {a1 a2 : ℝ} (hk : 1 < k) (i : ℕ)
    ,
          csAdj k a1 a2 i (i + 1) = a1
    ) ∧
    -- 13. dTame.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (∀ (n : ℕ),
          dTame n = if n = 3 then 0 else if n = 4 then 0.206 else if n = 5 then 0.4819 else if n = 6 then 0.712 else tgt
    ) ∧
    -- 14. delta_diff4_p22 (LA22:252; HOL `delta_diff4`)
    (∀ (x1 x2 x3 x4 x5 x6 z4 : ℝ)
    ,
          deltaX x1 x2 x3 x4 x5 x6 =
          deltaX x1 x2 x3 z4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 * (x4 - z4)
            + x1 * (x4 - z4) ^ 2
    ) ∧
    -- 15. delta_x4_dim_reduction_p22 (LA22:323; HOL `delta_x4_dim_reduction`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0)
          (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0),
          deltaX4 4 4 4 (8 * (1 - (y2 * y2 + y3 * y3 - y4 * y4) / (2 * y2 * y3)))
            (8 * (1 - (y1 * y1 + y3 * y3 - y5 * y5) / (2 * y1 * y3)))
            (8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))) =
          16 * yOfX (deltaX4) y1 y2 y3 y4 y5 y6 / (y1 * y1 * y2 * y3)
    ) ∧
    -- 16. delta_x_xrr_p22 (LA22:312; HOL `delta_x_xrr`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
          (hy3 : y3 ≠ 0),
          deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
          64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2
    ) ∧
    -- 17. delta_y_dim_reduction_p22 (LA22:300; HOL `delta_y_dim_reduction`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0)
          (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0),
          deltaX 4 4 4 (8 * (1 - (y2 * y2 + y3 * y3 - y4 * y4) / (2 * y2 * y3)))
            (8 * (1 - (y1 * y1 + y3 * y3 - y5 * y5) / (2 * y1 * y3)))
            (8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))) =
          64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2
    ) ∧
    -- 18. delta_y_pos_xrr_p22 (LA22:739; HOL `delta_y_pos_xrr`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
          (hy3 : 0 < y3),
          (0 < deltaY y1 y2 y3 y4 y5 y6 ↔
          0 < deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6))
    ) ∧
    -- 19. derived_form_b_p22 (LA22:148; HOL `derived_form_b`)
    (∀ (b : Prop) (f : ℝ → ℝ) (f' x : ℝ) (s : Set ℝ)
    ,
          (derivedForm b f f' x s ↔ (b → derivedForm True f f' x s))
    ) ∧
    -- 20. derived_form_delta_x4_wrt_x4_p22 (LA22:334; HOL `derived_form_delta_x4_wrt_x4`)
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ)
    ,
          derivedForm True (fun q => deltaX4 x1 x2 x3 q x5 x6) (-2 * x1) x4 Set.univ
    ) ∧
    -- 21. derived_form_delta_x4_wrt_x5_p22 (LA22:345; HOL `derived_form_delta_x4_wrt_x5`)
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ)
    ,
          derivedForm True (fun q => deltaX4 x1 x2 x3 x4 q x6) (x1 + x2 - x6) x5 Set.univ
    ) ∧
    -- 22. derived_form_delta_x_wrt_x4_p22 (LA22:207; HOL `derived_form_delta_x_wrt_x4`)
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ)
    ,
          derivedForm True (fun q => deltaX x1 x2 x3 q x5 x6)
          (deltaX4 x1 x2 x3 x4 x5 x6) x4 Set.univ
    ) ∧
    -- 23. derived_form_delta_x_wrt_x5_p22 (LA22:225; HOL `derived_form_delta_x_wrt_x5`)
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ)
    ,
          derivedForm True (fun q => deltaX x1 x2 x3 x4 q x6)
          (deltaX5 x1 x2 x3 x4 x5 x6) x5 Set.univ
    ) ∧
    -- 24. derived_form_dnum1_p22 (LA22:408; HOL `derived_form_dnum1`)
    (∀ (x4 x5 x6 e1 e2 e3 : ℝ)
    ,
          derivedForm True (fun q => num1 e1 e2 e3 q x5 x6)
          (4 * dnum1 e1 e2 e3 x4 x5 x6) x4 Set.univ
    ) ∧
    -- 25. derived_form_num1_p22 (LA22:393; HOL `derived_form_num1`)
    (∀ (x4 x5 x6 e1 e2 e3 : ℝ)
    ,
          derivedForm True (fun q => num1 e1 e2 e3 q x5 x6)
          (4 * ((16 - 2 * x4) * e1 + (x5 - 8) * e2 + (x6 - 8) * e3)) x4 Set.univ
    ) ∧
    -- 26. derived_form_xrr_D2_p22 (LA22:278; HOL `derived_form_xrr_D2`)
    (∀ (y1 y2 y6 : ℝ)
    ,
          derivedForm (0 < y1 ∧ 0 < y2) (fun q => 8 * q / (y1 * y2)) (8 / (y1 * y2)) y6
          Set.univ
    ) ∧
    -- 27. derived_form_xrr_D3_p22 (LA22:291; HOL `derived_form_xrr_D3`)
    (∀ (y1 y2 y6 : ℝ)
    ,
          derivedForm (0 < y1 ∧ 0 < y2) (fun _q => 8 / (y1 * y2)) 0 y6 Set.univ
    ) ∧
    -- 28. funlistV39.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (∀ (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ),
          funlistV39 data d k i j =
            if i % k = j % k then 0 else assocdV39 (psort k (i, j)) (List.map (fun p => (psort k p.1, p.2)) data) d
    ) ∧
    -- 29. is_scs_5T1_p22 (LA22:1066; HOL `is_scs_5T1`)
    (isScsV39 scs5T1
    ) ∧
    -- 30. is_scs_6M1_p22 (LA22:1095; HOL `is_scs_6M1`)
    (isScsV39 scs6M1
    ) ∧
    -- 31. is_scs_funlist_basic_p22 (LA22:1417; HOL `is_scs_funlist_basic`)
    (∀ (k : ℕ) (d : ℝ) (a0 b0 : List ((ℕ × ℕ) × ℝ))
          (a b : ℕ × ℕ → ℝ) (hd : d < 0.9) (hk1 : 3 ≤ k) (hk2 : k ≤ 6)
          (hchain : ∀ i j, i < j ∧ j < k →
            funlistV39 a0 d k i j ≤ funlistV39 b0 d k i j)
          (ha : ∀ i j, i < j ∧ j < k → 2 ≤ funlistV39 a0 d k i j)
          (hb3 : ∀ i, i < 3 ∧ k = 3 → funlistV39 b0 d k i (Nat.succ i) < 4)
          (hbk : ∀ i, i < k ∧ 3 < k → funlistV39 b0 d k i (Nat.succ i) ≤ cstab)
          (hcard : {i | i < k ∧ (2 * h0 < funlistV39 b0 d k i (Nat.succ i) ∨
              2 < funlistV39 a0 d k i (Nat.succ i))}.ncard + k ≤ 6),
          isScsV39 (mkUnadornedV39 k d (funlistV39 a0 d k) (funlistV39 b0 d k))
    ) ∧
    -- 32. pos_imp_scs_arrow_empty_p22 (LA22:2652; HOL `pos_imp_scs_arrow_empty`)
    (∀ (s : ScsV39)
          (h : ∀ vv, BBsV39 s vv → 0 ≤ taustarV39 s vv),
          scsArrowV39 {s} ∅
    ) ∧
    -- 33. psort_4_p22 (LA22:1176; HOL `psort_4`)
    (∀ (i : ℕ)
    ,
          psort 4 (i, 4) = psort 4 (i, 0) ∧ psort 4 (4, i) = psort 4 (0, i)
    ) ∧
    -- 34. psort_5_p22 (LA22:1181; HOL `psort_5`)
    (psort 5 (0, 1) = (0, 1) ∧ psort 5 (0, 2) = (0, 2) ∧ psort 5 (0, 3) = (0, 3) ∧
          psort 5 (0, 4) = (0, 4) ∧ psort 5 (1, 1) = (1, 1) ∧ psort 5 (1, 2) = (1, 2) ∧
          psort 5 (1, 3) = (1, 3) ∧ psort 5 (1, 4) = (1, 4) ∧ psort 5 (2, 1) = (1, 2) ∧
          psort 5 (2, 2) = (2, 2) ∧ psort 5 (2, 3) = (2, 3) ∧ psort 5 (2, 4) = (2, 4) ∧
          psort 5 (3, 1) = (1, 3) ∧ psort 5 (3, 2) = (2, 3) ∧ psort 5 (3, 3) = (3, 3) ∧
          psort 5 (3, 4) = (3, 4) ∧ psort 5 (4, 1) = (1, 4) ∧ psort 5 (4, 2) = (2, 4) ∧
          psort 5 (4, 3) = (3, 4) ∧ psort 5 (4, 4) = (4, 4) ∧ psort 5 (4, 5) = (0, 4) ∧
          psort 5 (5, 4) = (0, 4)
    ) ∧
    -- 35. real_open_contains_real_interval_p22 (LA22:771; HOL `real_open_contains_real_interval`)
    (∀ (x : ℝ) (s : Set ℝ) (hx : x ∈ s)
          (hopen : IsOpen s),
          ∃ a b, x ∈ Set.Ioo a b ∧ Set.Ioo a b ⊆ s
    ) ∧
    -- 36. real_open_univ_p22 (LA22:358; HOL `real_open_univ`)
    (IsOpen (Set.univ : Set ℝ)
    ) ∧
    -- 37. rho_bounds_p22 (LA22:1214; HOL `rho_bounds`)
    (∀ (y : ℝ) (hy1 : 2 ≤ y) (hy2 : y ≤ 2 * h0)
    ,
          1 ≤ rho y ∧ rho y ≤ 1 + sol0 / Real.pi
    ) ∧
    -- 38. scs3I1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3I1 = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)
    ) ∧
    -- 39. scs3M1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3M1 =
          mkUnadornedV39 3 0.103 (funlistV39 [((0, 1), 2 * h0)] 2 3) (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    ) ∧
    -- 40. scs3T1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T1 =
          { k := 3, d := 0.11, a := funlistV39 [((0, 1), √8)] 2 3, am := funlistV39 [((0, 1), √8)] 2 3,
            bm := funlistV39 [((0, 1), cstab)] (2 * h0) 3, b := funlistV39 [((0, 1), cstab)] (2 * h0) 3,
            J := fun x x_1 => False, lo := fun x => False, hi := fun x => False, str := fun x => False }
    ) ∧
    -- 41. scs3T2.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T2 = mkUnadornedV39 3 0 (funlistV39 [] 2 3) (funlistV39 [] 2 3)
    ) ∧
    -- 42. scs3T3.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T3 = mkUnadornedV39 3 0.476 (funlistV39 [] (2 * h0) 3) (funlistV39 [] cstab 3)
    ) ∧
    -- 43. scs3T4.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T4 =
          mkUnadornedV39 3 0.2759 (funlistV39 [((0, 1), 2)] (2 * h0) 3) (funlistV39 [((0, 1), 2 * h0)] cstab 3)
    ) ∧
    -- 44. scs3T5.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T5 = mkUnadornedV39 3 0.103 (funlistV39 [((0, 1), 2 * h0)] 2 3) (funlistV39 [((0, 1), √8)] (2 * h0) 3)
    ) ∧
    -- 45. scs3T6'.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T6' =
          mkUnadornedV39 3 0.4348 (funlistV39 [((0, 1), √8), ((1, 2), √8)] 2 3)
            (funlistV39 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3)
    ) ∧
    -- 46. scs3T7.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs3T7 =
          mkUnadornedV39 3 0.2565 (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3)
            (funlistV39 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3)
    ) ∧
    -- 47. scs4I1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4I1 = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6)
    ) ∧
    -- 48. scs4I2.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4I2 = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6)
    ) ∧
    -- 49. scs4I3.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4I3 =
          mkUnadornedV39 4 0.477 (funlistV39 [((0, 1), 2 * h0), ((0, 2), √8), ((1, 3), √8)] 2 4)
            (funlistV39 [((0, 1), √8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 50. scs4M1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M1 =
          mkUnadornedV39 4 0.3401 (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 51. scs4M2.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M2 =
          mkUnadornedV39 4 0.3789 (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 52. scs4M3'.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M3' =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), √8), ((0, 2), √8), ((1, 3), √8)] 2 4)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 53. scs4M4'.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M4' =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
            (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 54. scs4M5'.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M5' =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
            (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 55. scs4M6'.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M6' =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 56. scs4M7.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M7 =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
            (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 57. scs4M8.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4M8 =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
            (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)] (2 * h0) 4)
    ) ∧
    -- 58. scs4T1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4T1 = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 2 6)
    ) ∧
    -- 59. scs4T2.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4T2 = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 3)
    ) ∧
    -- 60. scs4T3.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4T3 =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4)
    ) ∧
    -- 61. scs4T4.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4T4 =
          mkUnadornedV39 4 0.477 (funlistV39 [((0, 1), 2 * h0), ((0, 2), √8), ((1, 3), √8)] 2 4)
            (funlistV39 [((0, 1), √8), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)
    ) ∧
    -- 62. scs4T5.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs4T5 =
          mkUnadornedV39 4 0.513 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)
    ) ∧
    -- 63. scs5I1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs5I1 = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6)
    ) ∧
    -- 64. scs5I2.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs5I2 = mkUnadornedV39 5 0.616 (csAdj 5 2 √8) (csAdj 5 (2 * h0) 6)
    ) ∧
    -- 65. scs5I3.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs5I3 =
          mkUnadornedV39 5 0.616
            (funlistV39
              [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
            (funlistV39 [((0, 1), √8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)
    ) ∧
    -- 66. scs5M1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs5M1 =
          mkUnadornedV39 5 0.616
            (funlistV39
              [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0), ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)
    ) ∧
    -- 67. scs5M2.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs5M2 =
          mkUnadornedV39 5 0.616
            (funlistV39 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5)
            (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)
    ) ∧
    -- 68. scs5T1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs5T1 = mkUnadornedV39 5 0.616 (csAdj 5 2 cstab) (csAdj 5 2 6)
    ) ∧
    -- 69. scs6T1.eq_1 (equation-lemma exit, printer signature (sigprobe_88.out))
    (scs6T1 = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 cstab) (csAdj 6 2 6)
    ) ∧
    -- 70. scs_basic_unadorned_p22 (LA22:907; HOL `scs_basic_unadorned`)
    (∀ {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ}
    ,
          scsBasicV39 (mkUnadornedV39 k d a b)
    ) ∧
    -- 71. scs_diag_2_p22 (LA22:1121; HOL `scs_diag_2`)
    (∀ {k i : ℕ} (hk : 3 < k)
    ,
          scsDiag k (i + 1) (i + (k - 1))
    ) ∧
    -- 72. scs_diag_cs_adj_p22 (LA22:889; HOL `scs_diag_cs_adj`)
    (∀ {k : ℕ} {a b : ℝ} {i j : ℕ} (h : scsDiag k i j)
    ,
          csAdj k a b i j = b
    ) ∧
    -- 73. scs_lb_2_p22 (LA22:1572; HOL `scs_lb_2`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (i j : ℕ)
          (h1 : isScsV39 s) (h2 : BBsV39 s vv) (hne : i % s.k ≠ j % s.k),
          2 ≤ dist (vv i) (vv j)
    ) ∧
    -- 74. scs_mk_unadorned_unadorned_p22 (LA22:903; HOL `scs_mk_unadorned_unadorned`)
    (∀ {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ}
    ,
          unadornedV39 (mkUnadornedV39 k d a b)
    ) ∧
    -- 75. scs_vv_MOD_p22 (LA22:1308; HOL `scs_vv_MOD`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (i : ℕ)
          (h1 : isScsV39 s) (h2 : BBsV39 s vv),
          vv (i % s.k) = vv i
    ) ∧
    -- 76. unadorned_examples_p22 (LA22:2548; HOL `unadorned_examples`)
    (unadornedV39 scs6I1 ∧
          unadornedV39 scs5I1 ∧
          unadornedV39 scs5I2 ∧
          unadornedV39 scs5I3 ∧
          unadornedV39 scs4I1 ∧
          unadornedV39 scs4I2 ∧
          unadornedV39 scs4I3 ∧
          unadornedV39 scs3I1 ∧
          unadornedV39 scs6T1 ∧
          unadornedV39 scs5T1 ∧
          unadornedV39 scs4T1 ∧
          unadornedV39 scs4T2 ∧
          unadornedV39 scs4T3 ∧
          unadornedV39 scs4T4 ∧
          unadornedV39 scs4T5 ∧
          unadornedV39 scs3T1 ∧
          unadornedV39 scs3T2 ∧
          unadornedV39 scs3T3 ∧
          unadornedV39 scs3T4 ∧
          unadornedV39 scs3T5 ∧
          unadornedV39 scs3T6' ∧
          unadornedV39 scs3T7 ∧
          unadornedV39 scs6M1 ∧
          unadornedV39 scs5M1 ∧
          unadornedV39 scs5M2 ∧
          unadornedV39 scs4M1 ∧
          unadornedV39 scs4M2 ∧
          unadornedV39 scs4M3' ∧
          unadornedV39 scs4M4' ∧
          unadornedV39 scs4M5' ∧
          unadornedV39 scs4M6' ∧
          unadornedV39 scs4M7 ∧
          unadornedV39 scs4M8 ∧
          unadornedV39 scs3M1
    ) ∧
    -- 77. ups_x_delta_x_p22 (LA22:245; HOL `ups_x_delta_x`)
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ)
    ,
          deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 =
          upsX x1 x3 x5 * upsX x1 x2 x6
    ) ∧
    -- 78. ups_x_triangle_ineq_p22 (LA22:571; HOL `ups_x_triangle_ineq`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
          (hy6 : 0 < y6),
          (0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) ↔
          (y1 < y2 + y6 ∧ y2 < y1 + y6 ∧ y6 < y1 + y2))
    ) ∧
    -- 79. xrr_bounds_2_p22 (LA22:610; HOL `xrr_bounds_2`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6)
    ,
          (0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) ↔
          0 < xrr y1 y2 y6 ∧ xrr y1 y2 y6 < 16)
    ) ∧
    -- 80. xrr_bounds_p22 (LA22:603; HOL `xrr_bounds`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6)
          (hu : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)),
          0 < xrr y1 y2 y6 ∧ xrr y1 y2 y6 < 16
    ) ∧
    -- 81. xrr_factor_8_p22 (LA22:544; HOL `xrr_factor_8`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    ,
          16 - xrr y1 y2 y6 = 4 * ((y6 + y2 + y1) * (y2 + y1 - y6)) / (y1 * y2)
    ) ∧
    -- 82. xrr_factor_p22 (LA22:537; HOL `xrr_factor`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
    ,
          xrr y1 y2 y6 = 4 * ((y6 + y2 - y1) * (y6 - y2 + y1)) / (y1 * y2)
    ) ∧
    -- 83. xrr_increasing_p22 (LA22:1252; HOL `xrr_increasing`)
    (∀ (y1 y2 y6 y6' : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
          (hy6 : 0 ≤ y6) (hlt : y6 < y6'),
          xrr y1 y2 y6 < xrr y1 y2 y6'
    ) ∧
    -- 84. xrr_le_16_p22 (LA22:644; HOL `xrr_le_16`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6)
          (hu : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)),
          xrr y1 y2 y6 ≤ 16
    ) ∧
    -- 85. xrr_lt_16_p22 (LA22:560; HOL `xrr_lt_16`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6)
          (t3 : y6 < y1 + y2),
          xrr y1 y2 y6 < 16
    ) ∧
    -- 86. xrr_pos_p22 (LA22:551; HOL `xrr_pos`)
    (∀ (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2)
          (t1 : y1 < y2 + y6) (t2 : y2 < y1 + y6),
          0 < xrr y1 y2 y6
    ) ∧
    -- 87. xrr_sym_p22 (LA22:296; HOL `xrr_sym`)
    (∀ (y1 y2 y6 : ℝ)
    ,
          xrr y1 y2 y6 = xrr y2 y1 y6
    ) :=
    ⟨CARD_3_SUBSET_p22, DOT_LSUB_p22, DOT_RSUB_p22, I_LT_J_LT_5_EXPLICIT_p22, MOD_5_EXPLICIT_p22,
      MOD_EQ_MOD_SHIFT_p22, REAL_OPEN_REAL_INTERVAL_p22, SYNQIWN_p22, basic_examples_p22,
      const1_pos_p22, csAdj_ge2_p22, cs_adj_SUC_p22, dTame.eq_1, delta_diff4_p22,
      delta_x4_dim_reduction_p22, delta_x_xrr_p22, delta_y_dim_reduction_p22,
      delta_y_pos_xrr_p22, derived_form_b_p22, derived_form_delta_x4_wrt_x4_p22,
      derived_form_delta_x4_wrt_x5_p22, derived_form_delta_x_wrt_x4_p22,
      derived_form_delta_x_wrt_x5_p22, derived_form_dnum1_p22, derived_form_num1_p22,
      derived_form_xrr_D2_p22, derived_form_xrr_D3_p22, funlistV39.eq_1, is_scs_5T1_p22,
      is_scs_6M1_p22, @is_scs_funlist_basic_p22, pos_imp_scs_arrow_empty_p22, psort_4_p22,
      psort_5_p22, @real_open_contains_real_interval_p22, real_open_univ_p22, rho_bounds_p22,
      scs3I1.eq_1, scs3M1.eq_1, scs3T1.eq_1, scs3T2.eq_1, scs3T3.eq_1, scs3T4.eq_1, scs3T5.eq_1,
      scs3T6'.eq_1, scs3T7.eq_1, scs4I1.eq_1, scs4I2.eq_1, scs4I3.eq_1, scs4M1.eq_1, scs4M2.eq_1,
      scs4M3'.eq_1, scs4M4'.eq_1, scs4M5'.eq_1, scs4M6'.eq_1, scs4M7.eq_1, scs4M8.eq_1,
      scs4T1.eq_1, scs4T2.eq_1, scs4T3.eq_1, scs4T4.eq_1, scs4T5.eq_1, scs5I1.eq_1, scs5I2.eq_1,
      scs5I3.eq_1, scs5M1.eq_1, scs5M2.eq_1, scs5T1.eq_1, scs6T1.eq_1, scs_basic_unadorned_p22,
      scs_diag_2_p22, scs_diag_cs_adj_p22, scs_lb_2_p22, scs_mk_unadorned_unadorned_p22,
      scs_vv_MOD_p22, unadorned_examples_p22, ups_x_delta_x_p22, ups_x_triangle_ineq_p22,
      xrr_bounds_2_p22, xrr_bounds_p22, xrr_factor_8_p22, xrr_factor_p22, xrr_increasing_p22,
      xrr_le_16_p22, xrr_lt_16_p22, xrr_pos_p22, xrr_sym_p22⟩

#print axioms la22_capstone_w1

/-- LA35 materialization capstone (design lane la35-mat-scout R1,
implementation lane la35-root-w1, 2026-11-03).  The 88 public top-level
LocalAuto35 exits unreachable from every e2e root (orphan-scout 741
account: 88 top-level + 653 aux; the 88-seed closure probe:
GROUP_FRESH_VS_CONE 453 = 444 LA35 + 9 LA23, GROUP_SORRIED 0, i.e. the
new closure is sorried-0, K_SORRIED 135 and K_AXIOM 624 unchanged).
Implemented here: 71 of the 88.  Dropped per the workorder's
no-forcing rule ("抽不出/不一致 → 剔除并如实报"), mechanically detected
by the generator:
--   EJRCFJD_W4_ASSEMBLY_OF_RESIDUE_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.W4AsmWindowSlot_p35 (unstatable from LocalConcl)
--   EJRCFJD_W4_ASSEMBLY_SGNFREE_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.W4AsmWindowSlot_p35, Kepler.Text.W4RootSplitSlot_p35 (unstatable from LocalConcl)
--   EJRCFJD_W4_ASSEMBLY_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.W4AsmWindowSlot_p35, Kepler.Text.W4RootSplitSlot_p35 (unstatable from LocalConcl)
--   KCHMAMG_thm_p35: statement names LA35-private constant(s) Kepler.Text.kchPlane_p35 (unstatable from LocalConcl)
--   W4_SGN_OF_KCH_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.W4AsmWindowSlot_p35 (unstatable from LocalConcl)
--   dwDhplaneOfCircular_p35: statement names LA35-private constant(s) Kepler.Text.kchPlane_p35 (unstatable from LocalConcl)
--   dwDhplaneOfDartCross_p35: statement names LA35-private constant(s) Kepler.Text.kchPlane_p35 (unstatable from LocalConcl)
--   dwDkchPair_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.kchPlane_p35 (unstatable from LocalConcl)
--   dwDkchSlotU_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.kchPlane_p35 (unstatable from LocalConcl)
--   dwDkchSlotW_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.kchPlane_p35 (unstatable from LocalConcl)
--   frSplitAsmCheck_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmKchSlot_p35, Kepler.Text.W4AsmWindowSlot_p35 (unstatable from LocalConcl)
--   w1OrigWindow_p35: statement names LA35-private constant(s) Kepler.Text.W4AsmWindowSlot_p35 (unstatable from LocalConcl)
--   KCHMAMG_p35: declared `def` (LA35:21824) = statement definition, not a proven exit
--   kchKOMWBWC_p35: declared `def` (LA35:22261) = statement definition, not a proven exit
--   FFBD_PER1_p35: universe-polymorphic statement (free universe in Sort/Type position); a universe parameter would break the mandated `have hcap := <name>` consumption shape
--   NEXT_PRO_IMP_ALLS_STRICT_p35: universe-polymorphic statement (free universe in Sort/Type position); a universe parameter would break the mandated `have hcap := <name>` consumption shape
--   permOfBijOn_permutesOn_p35: universe-polymorphic statement (free universe in Sort/Type position); a universe parameter would break the mandated `have hcap := <name>` consumption shape

Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LA35 declaration -- the conjunct text is the
declaration's source signature (binders + conclusion, copied verbatim
and mechanically split at the binder/conclusion separator by the
generator gen_items.py); the Lean `#check @name` printer dump
(scout pipeline, logs/sigprobe_88.out) is retained as a cross
reference; semantic identity is re-verified by the elaboration of the
`<...>` assembly below (each component must unify definitionally with
its conjunct); the per-conjunct comments carry each exit's LA35
declaration line, file-local docstring HOL anchor and section.
Conjunct order: the seed-list order (la35_orphan_seeds_88.txt), drops
removed.  Body = the assembly of the exit constants -- zero new proof
obligations, zero new imports. -/
theorem la35_wire_capstone_w1 :
    -- 1. CARD_FF_EQ_CARD_SLICE_FF_p35 (LA35:21341; HOL `CARD_FF_EQ_CARD_SLICE_FF`)
    (∀ (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
          (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
          (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
          (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
          (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w)),
          Set.ncard FF = Set.ncard fv + Set.ncard fw - 2
    ) ∧
    -- 2. CARD_FF_EQ_SCS_K_3_p35 (LA35:39103; HOL `CARD_FF_EQ_SCS_K_3`)
    (∀ (s : ScsV39) (k : ℕ) (FF : Set (V3 × V3))
          (vv : ℕ → V3) (hk : s.k = k)
          (hFF : FF = Set.range fun i => (vv i, vv (i + 1)))
          (hscs : isScsV39 s) (hk3 : k = 3) (hBB : BBsV39 s vv),
          Set.ncard FF = 3
    ) ∧
    -- 3. CARD_SLICE_FF_LE_3_p35 (LA35:21359; HOL `CARD_SLICE_FF_LE_3`)
    (∀ (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
          (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
          (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
          (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
          (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w)),
          3 ≤ Set.ncard fv ∧ 3 ≤ Set.ncard fw
    ) ∧
    -- 4. CARD_V_EQ_SCS_K_p35 (LA35:15660; HOL `CARD_V_EQ_SCS_K`)
    (∀ (s : ScsV39) (k p q : ℕ) (V : Set V3) (vv : ℕ → V3)
          (hk : s.k = k) (hV : Set.range vv = V) (hscs : isScsV39 s)
          (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv),
          Set.ncard V = k
    ) ∧
    -- 5. COVEX_OF_LOFA_HALF_CIRCLE2_p35 (LA35:28209; HOL `COVEX_OF_LOFA_HALF_CIRCLE2`)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          {fv fw : Set (V3 × V3)}
          (hlfv : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
          (hsandv : covexSandwich_p35 V E' fv)
          (hlfw : LocalFan (vPrime_p3 V fw) (ePrime_p3 E' fw) fw)
          (hsandw : covexSandwich_p35 V E' fw),
          ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv ∧
          ConvexLocalFan (vPrime_p3 V fw) (ePrime_p3 E' fw) fw
    ) ∧
    -- 6. CVX_LO_IMP_LO_p35 (LA35:21427; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (h : ConvexLocalFan V E FF),
          LocalFan V E FF
    ) ∧
    -- 7. DIAGE_VAL_P_Q_p35 (LA35:40723; HOL `DIAGE_VAL_P_Q`)
    (∀ (p q : ℕ) (h1 : p % 4 ≠ q % 4)
          (h2 : (p + 1) % 4 ≠ q % 4) (h3 : p % 4 ≠ (q + 1) % 4),
          q % 4 = (p % 4 + 2) % 4
    ) ∧
    -- 8. DIAG_NOT_IN_SCS_J_p35 (LA35:17061; HOL `DIAG_NOT_IN_SCS_J`)
    (∀ (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
          (hdiag : scsDiag s.k p q),
          ¬ s.J p q
    ) ∧
    -- 9. DIST_DIAG_LE_CSTAB_p35 (LA35:17886; HOL `DIST_DIAG_LE_CSTAB`)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
          (mkj : Prop) (vv : ℕ → V3)
          (hj : ¬(s.k = 4 ∧ ¬s'.J 0 (s'.k - 1)))
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
          (hsl : isScsSliceV39 s s' s'' p q),
          norm (vv (p % s.k) - vv (q % s.k)) ≤ cstab
    ) ∧
    -- 10. EJRCFJD_W4_SKELETON_p35 (LA35:29149; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E E' : Set (Set V3)}
          {FF fv : Set (V3 × V3)} {dU dW : V3 × V3}
          (hlf : localFan_p3 (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
          (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
          (hfin : fv.Finite)
          (hkch : (∀ v ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv v = Real.pi) ∧
            ∃ A : Set V3,
              (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
                  A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
              (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
              ∃ e : V3,
                (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
                cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e ∧
                ∀ v ∈ vPrime_p3 V fv,
                  azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
                    azim 0 e v (rhoNode1 fv v) =
                      dihV (0:V3) e v (rhoNode1 fv v) ∧
                    azim 0 e v (rhoNode1 fv v) =
                      arcV 0 v (rhoNode1 fv v) ∧
                    azim 0 e v (rhoNode1 fv v) < Real.pi)
          (hconvO : ConvexLocalFan V E FF)
          (hdU : dU ∈ fv ∧ w4pWindowData_p35 V E' fv dU)
          (hdW : dW ∈ fv ∧ w4pWindowData_p35 V E' fv dW)
          (hsplit : ∀ p ∈ fv, p = dU ∨ p = dW ∨
            ∃ c : V3, c ≠ p.2 ∧ p ∈ FF ∧
              EE_p3 p.1 E = ({p.2, c} : Set V3) ∧
              EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3)),
          ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv
    ) ∧
    -- 11. FFBD_MODEQ_EQ_p35 (LA35:305; no HOL anchor line in file docstring)
    (∀ {k a b : ℕ} (h : a % k = b % k) (ha : a < k) (hb : b < k)
    ,
          a = b
    ) ∧
    -- 12. FV_NCARD_GE2_p35 (LA35:25191; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
          {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) (hdd : d.1 ≠ d.2),
          2 ≤ (HS.face d).ncard
    ) ∧
    -- 13. HAFL2_CIRCLE_FORM_LOCAL_FAN_p35 (LA35:26786; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
          (hfan : Kepler.Text.Fan.FAN 0 V E')
          {dv dw : V3 × V3} (hdv : dv ∈ dartsOfHyp_p3 E' V)
          (hdw : dw ∈ dartsOfHyp_p3 E' V)
          (hparamv : faceCycleParam_p35 V E' (HS.face dv))
          (hparamw : faceCycleParam_p35 V E' (HS.face dw))
          (HSv' : Hypermap (V3 × V3))
          (hHSv' : IsHypE_p35 (vPrime_p3 V (HS.face dv))
            (ePrime_p3 E' (HS.face dv)) HSv')
          (hdv' : dv ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face dv))
            (vPrime_p3 V (HS.face dv)))
          (HSw' : Hypermap (V3 × V3))
          (hHSw' : IsHypE_p35 (vPrime_p3 V (HS.face dw))
            (ePrime_p3 E' (HS.face dw)) HSw')
          (hdw' : dw ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face dw))
            (vPrime_p3 V (HS.face dw))),
          localFan_p3 (vPrime_p3 V (HS.face dv)) (ePrime_p3 E' (HS.face dv))
            (HS.face dv)
          ∧ localFan_p3 (vPrime_p3 V (HS.face dw)) (ePrime_p3 E' (HS.face dw))
            (HS.face dw)
    ) ∧
    -- 14. HAFL2_RED_p35 (LA35:25250; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
          (hfan : Kepler.Text.Fan.FAN 0 V E')
          {dv dw : V3 × V3} (hdv : dv ∈ dartsOfHyp_p3 E' V)
          (hdw : dw ∈ dartsOfHyp_p3 E' V),
          Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face dv)) (ePrime_p3 E' (HS.face dv)) ∧
          Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face dw)) (ePrime_p3 E' (HS.face dw))
    ) ∧
    -- 15. HAFL_EDGE_ORD2_p35 (LA35:25267; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`)
    (∀ {V : Set V3} {E : Set (Set V3)} {a b : V3}
          (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b),
          hasOrders_p3 (eeOfHyp_p3 0 V E : V3 × V3 → V3 × V3) 2
    ) ∧
    -- 16. HAFL_HALF_CIRCLE_SLICED_p35 (LA35:27496; no HOL anchor line in file docstring)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
          (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
          (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hk' : s'.k = k') (hk : s.k = k)
          (hp : vv (p % k) = u) (hq : vv (q % k) = w)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hnorm : norm (u - w) ≤ cstab)
          (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
          (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
          (hfan : Kepler.Text.Fan.FAN 0 V (E ∪ {{u, w}}))
          (HS' : Hypermap (V3 × V3))
          (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
            (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u))) HS')
          (hd' : (u, rhoNode1 FF u) ∈ dartsOfHyp_p3 (ePrime_p3 (E ∪ {{u, w}})
            (HS.face (u, rhoNode1 FF u))) (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))),
          localFan_p3 (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
          (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
          (HS.face (u, rhoNode1 FF u))
    ) ∧
    -- 17. HALF_CIRCLE_STEP_SEQ_p35 (LA35:27079; no HOL anchor line in file docstring)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
          (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
          (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hk' : s'.k = k') (hk : s.k = k)
          (hp : vv (p % k) = u) (hq : vv (q % k) = w)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hnorm : norm (u - w) ≤ cstab)
          (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
          (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS),
          ∀ i : ℕ, ffOfHyp_p3 0 V (E ∪ {{u, w}})
            (vv (i % k' + p % k), vv ((i + 1) % k' + p % k))
          = (vv ((i + 1) % k' + p % k), vv ((i + 1 + 1) % k' + p % k))
    ) ∧
    -- 18. HALF_CIRCLE_STEP_p35 (LA35:27386; no HOL anchor line in file docstring)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
          (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
          (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hk' : s'.k = k') (hk : s.k = k)
          (hp : vv (p % k) = u) (hq : vv (q % k) = w)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hnorm : norm (u - w) ≤ cstab)
          (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
          (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS),
          ∀ p ∈ HS.face (u, rhoNode1 FF u),
          ∃ c : V3, ffOfHyp_p3 0 V (E ∪ {{u, w}}) p = (p.2, c) ∧ c ≠ p.1
    ) ∧
    -- 19. HNOWRAP_OF_KCHMAMG_p35 (LA35:29345; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          {fv : Set (V3 × V3)} {p : V3 × V3} {k : ℕ} {ρ : ℕ → V3} {e : V3}
          (hr0 : ρ 0 = p.1) (hv0 : p.1 ≠ 0) (hb0 : p.2 ≠ 0)
          (hb : ¬ Collinear3 0 p.1 p.2)
          (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 p.1 (ρ i))
          (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
          (hfanL : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
          (hEE2 : ∀ u ∈ vPrime_p3 V fv, (EE_p3 u (ePrime_p3 E' fv)).ncard = 2)
          (hv0V : p.1 ∈ vPrime_p3 V fv)
          (hrV : ∀ j, j < k → ρ j ∈ vPrime_p3 V fv)
          (hstep : ∀ i, i + 1 < k → (ρ i, ρ (i + 1)) ∈ fv)
          (hplane : ∃ A : Set V3,
            (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
                A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
              (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
              ∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0)
          (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
          (hq : ∀ v ∈ vPrime_p3 V fv,
            azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
              azim 0 e v (rhoNode1 fv v) = dihV (0:V3) e v (rhoNode1 fv v) ∧
              azim 0 e v (rhoNode1 fv v) = arcV 0 v (rhoNode1 fv v) ∧
              azim 0 e v (rhoNode1 fv v) < Real.pi)
          (hsgn : 0 < (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ
            (p.2 : Fin 3 → ℝ)),
          ∀ i, i + 1 < k →
          ¬(azim 0 p.1 p.2 (ρ i) = Real.pi ∧ azim 0 p.1 p.2 (ρ (i + 1)) = 0)
    ) ∧
    -- 20. HVISIT_HALF_CIRCLE_p35 (LA35:27028; no HOL anchor line in file docstring)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
          (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
          (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hk' : s'.k = k') (hk : s.k = k)
          (hp : vv (p % k) = u) (hq : vv (q % k) = w)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hnorm : norm (u - w) ≤ cstab)
          (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
          (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS),
          Set.InjOn Prod.fst (HS.face (u, rhoNode1 FF u))
    ) ∧
    -- 21. LOFA_HYP_UNION_CARD_GT2_p35 (LA35:24907; HOL `LOFA_HYP_UNION_CARD_GT2`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS)
          (hVE : ⋃₀ E ⊆ V) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
          (hgraph : Kepler.Text.Fan.Graph E) {v w : V3} (hvw : v ≠ w)
          (hd : (v, w) ∈ dartsOfHyp_p3 E V),
          2 < (HS.face (v, w)).ncard
    ) ∧
    -- 22. MOD_EQ_IMP_MOD_EQ_0_p35 (LA35:112; HOL `MOD_EQ_IMP_MOD_EQ_0`)
    (∀ {k p q : ℕ} (hk : k ≠ 0) (hmod : p % k = q % k)
          (hle : q ≤ p),
          (p - q) % k = 0
    ) ∧
    -- 23. MONO_AZIM_AS_BTA_I_p35 (LA35:28123; HOL `MONO_AZIM_AS_BTA_I`)
    (∀ (k : ℕ) {v0 : V3} (ρ : ℕ → V3)
          (hstep : ∀ i, i + 1 < k → azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ (i + 1)))
          {i j : ℕ} (hij : i < j) (hjk : j < k),
          azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ j)
    ) ∧
    -- 24. NUMSEG_2_p35 (LA35:18444; HOL `NUMSEG_2`)
    ({i : ℕ | i < 3} = {0, 1, 2}
    ) ∧
    -- 25. NUMSEG_3_p35 (LA35:39073; HOL `NUMSEG_3`)
    ({i : ℕ | i < 4} = {0, 1, 2, 3}
    ) ∧
    -- 26. SCS_K_LE_6_p35 (LA35:970; HOL `SCS_K_LE_6`)
    (∀ (s : ScsV39) (h : isScsV39 s)
    ,
          s.k ≤ 6
    ) ∧
    -- 27. SCS_K_PRIME_CASE_5_p35 (LA35:147; HOL `SCS_K_PRIME_CASE_5`)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
          (hs' : s' = scsHalfSliceV39 s p q d' mkj)
          (hs'' : s'' = scsHalfSliceV39 s q p d' mkj) (hscs : isScsV39 s)
          (hk : s.k = 5) (hdiag : scsDiag s.k p q),
          (s'.k = 3 ∧ s''.k = 4) ∨ (s'.k = 4 ∧ s''.k = 3)
    ) ∧
    -- 28. SCS_K_PRIME_CASE_6_p35 (LA35:166; HOL `SCS_K_PRIME_CASE_6`)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
          (hs' : s' = scsHalfSliceV39 s p q d' mkj)
          (hs'' : s'' = scsHalfSliceV39 s q p d' mkj) (hscs : isScsV39 s)
          (hk : s.k = 6) (hdiag : scsDiag s.k p q),
          (s'.k = 3 ∧ s''.k = 5) ∨ (s'.k = 5 ∧ s''.k = 3) ∨ (s'.k = 4 ∧ s''.k = 4)
    ) ∧
    -- 29. SLICE_HYP_EXISTS_p35 (LA35:26519; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
          (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
          (hne : fv.Nonempty),
          ∃ HS' : Hypermap (V3 × V3),
          IsHypE_p35 (vPrime_p3 V fv) (ePrime_p3 E' fv) HS'
    ) ∧
    -- 30. SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 (LA35:41035; HOL `SUM_AZIM_EQ_ANGLE_EQ4`)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
          (mkj : Prop) (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (vv vv' vv'' : ℕ → V3) (HS : Hypermap (V3 × V3))
          (hk' : k' = 3)
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
          (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
          (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
          (hsl : isScsSliceV39 s s' s'' p q) (hk's' : s'.k = k') (hk : s.k = k)
          (hp : vv (p % k) = u) (hq : vv (q % k) = w)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hnorm : norm (u - w) ≤ cstab)
          (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
          (hfan : ConvexLocalFan
            (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
            (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
            (HS.face (u, rhoNode1 FF u))),
          tau3 (vv (0 % k' + p % k)) (vv (1 % k' + p % k)) (vv (2 % k' + p % k)) =
          setSum {i | i < k'}
              (fun i => rhoFun (norm (vv (i + p % k))) *
                interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
            (Real.pi + sol0)
    ) ∧
    -- 31. SUM_AZIM_EQ_ANGLE_EQ4_p35 (LA35:41073; HOL `SUM_AZIM_EQ_ANGLE_EQ4`)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
          (mkj : Prop) (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (vv vv' vv'' : ℕ → V3) (HS : Hypermap (V3 × V3))
          (hk' : k' = 3)
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
          (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
          (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
          (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
          (hsl : isScsSliceV39 s s' s'' p q) (hk's' : s'.k = k') (hk : s.k = k)
          (hp : vv (p % k) = u) (hq : vv (q % k) = w)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hnorm : norm (u - w) ≤ cstab)
          (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
          (hfan : ConvexLocalFan
            (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
            (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
            (HS.face (u, rhoNode1 FF u))),
          tau3 (vv (0 % k' + p % k)) (vv (1 % k' + p % k)) (vv (2 % k' + p % k)) =
          setSum {i | i < k'}
              (fun i => rhoFun (norm (vv (i + p % k))) *
                interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
            (Real.pi + sol0)
    ) ∧
    -- 32. SUM_AZIM_EQ_ANGLE_LE4_p35 (LA35:18316; HOL `SUM_AZIM_EQ_ANGLE_LE4`)
    (∀ (s : ScsV39) (p q : ℕ) (u : V3) (V : Set V3)
          (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
          (hk3 : ¬(s.k ≤ 3)) (hBB : BBsV39 s vv) (hscs : isScsV39 s)
          (hp : vv (p % s.k) = u)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF),
          setSum {i | i < s.k}
            (fun i => rhoFun (norm (vv (i + p % s.k))) *
              interiorAngle1 0 FF ((rhoNode1 FF)^[i] u)) =
          setSum FF (fun e => rhoFun (norm e.1) * azimInFan e E)
    ) ∧
    -- 33. SUM_NUMSEG3_p35 (LA35:18450; HOL `SUM_NUMSEG3`)
    (∀ (t : ℕ → ℝ)
    ,
          ∑ i ∈ Finset.range 4, t i = t 0 + t 1 + t 2 + t 3
    ) ∧
    -- 34. TECOXBM2_p35 (LA35:15552; no HOL anchor line in file docstring)
    (∀ (u w : V3) (hu : u ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
          (h2 : (2:ℝ) ≤ ‖u - w‖) (hc : ‖u - w‖ ≤ cstab),
          ¬ Collinear3 0 u w
    ) ∧
    -- 35. TECOXBMv2_step01_p35 (LA35:1138; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
          (hdiag : scsDiag s.k p q),
          s.k = 4 ∨ s.k = 5 ∨ s.k = 6
    ) ∧
    -- 36. TECOXBMv2_step02_p35 (LA35:15411; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
          (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
          (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w) (hBB : BBsV39 s vv),
          (2 : ℝ) ≤ dist u w
    ) ∧
    -- 37. TECOXBMv2_step03_p35 (LA35:15431; HOL `IN_IMAGE_VV`)
    (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
          (hscs : isScsV39 s) (_hdiag : scsDiag s.k p q)
          (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
          (hk : s.k = 4 ∨ s.k = 5 ∨ s.k = 6),
          {u, w} ⊆ V_SY_p4 (cycRow_p23 vv s.k)
    ) ∧
    -- 38. TECOXBMv2_step04_p35 (LA35:15460; HOL `Tecoxbm.TECOXBM`)
    (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (vv : ℕ → V3)
          (hscs : isScsV39 s) (hk : s.k = 4) (hdiag : scsDiag s.k p q)
          (hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
          (hBB : BBsV39 s vv)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hIN : flattenRow_p23 vv 4 ∈
            {l : FinVec 4 3 | (∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus) ∧
              CONDITION1_SY_p4
                (fun i j => s.a (((i : ℕ) + 1) % 4) (((j : ℕ) + 1) % 4))
                (fun i j => s.b (((i : ℕ) + 1) % 4) (((j : ℕ) + 1) % 4))
                (cycRow_p23 vv 4) ∧
              CONDITION2_SY_p4 (cycRow_p23 vv 4)})
          (hVEF : V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
            E_SY_p4 (cycRow_p23 vv 4) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
            F_SY_p4 (cycRow_p23 vv 4) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ),
          ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E
    ) ∧
    -- 39. TECOXBMv2_step05_p35 (LA35:15488; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (vv : ℕ → V3)
          (hscs : isScsV39 s) (hk : s.k = 5 ∨ s.k = 6) (hdiag : scsDiag s.k p q)
          (hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
          (hBB : BBsV39 s vv)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hIN : (s.k = 5 → flattenRow_p23 vv 5 ∈
                {l : FinVec 5 3 | (∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus) ∧
                  CONDITION1_SY_p4
                    (fun i j => s.a (((i : ℕ) + 1) % 5) (((j : ℕ) + 1) % 5))
                    (fun i j => s.b (((i : ℕ) + 1) % 5) (((j : ℕ) + 1) % 5))
                    (cycRow_p23 vv 5) ∧
                  CONDITION2_SY_p4 (cycRow_p23 vv 5)}) ∧
            (s.k = 6 → flattenRow_p23 vv 6 ∈
                {l : FinVec 6 3 | (∀ i : Fin 6, cycRow_p23 vv 6 i ∈ ballAnnulus) ∧
                  CONDITION1_SY_p4
                    (fun i j => s.a (((i : ℕ) + 1) % 6) (((j : ℕ) + 1) % 6))
                    (fun i j => s.b (((i : ℕ) + 1) % 6) (((j : ℕ) + 1) % 6))
                    (cycRow_p23 vv 6) ∧
                  CONDITION2_SY_p4 (cycRow_p23 vv 6)}))
          (hVEF : (s.k = 5 → V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
                E_SY_p4 (cycRow_p23 vv 5) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
                F_SY_p4 (cycRow_p23 vv 5) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ) ∧
            (s.k = 6 → V_SY_p4 (cycRow_p23 vv 6) = Set.range vv ∧
                E_SY_p4 (cycRow_p23 vv 6) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
                F_SY_p4 (cycRow_p23 vv 6) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ)),
          ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E
    ) ∧
    -- 40. TECOXBMv2_step06_p35 (LA35:15524; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
          (FF : Set (V3 × V3)) (vv : ℕ → V3) (hscs : isScsV39 s)
          (hdiag : scsDiag s.k p q)
          (h4 : s.k = 4 → ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E)
          (h56 : s.k = 5 ∨ s.k = 6 →
            ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E),
          ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E
    ) ∧
    -- 41. VV_INJ_p35 (LA35:15647; HOL `VV_INJ`)
    (∀ (s : ScsV39) (k : ℕ) (vv : ℕ → V3) (hk : s.k = k)
          (hscs : isScsV39 s) (hBB : BBsV39 s vv),
          ∀ i j, i < k ∧ j < k ∧ i ≠ j → vv i ≠ vv j
    ) ∧
    -- 42. VV_SUC_EQ_RHO_NODE_PRIME_p35 (LA35:18295; HOL `VV_SUC_EQ_RHO_NODE_PRIME`)
    (∀ (s : ScsV39) (k p1 p q : ℕ) (u : V3)
          (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
          (hk : s.k = k) (hp1 : vv p1 = u)
          (hV : Set.range vv = V)
          (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hscs : isScsV39 s) (hk3 : ¬(k ≤ 3)) (hBB : BBsV39 s vv),
          ∀ m, (rhoNode1 FF)^[m] u = vv (m + p1)
    ) ∧
    -- 43. V_SLICE_EQ_NUMSEG_p35 (LA35:18362; HOL `V_SLICE_EQ_NUMSEG`)
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ)
          (mkj : Prop) (k k' : ℕ) (u : V3) (FF : Set (V3 × V3)) (vv : ℕ → V3)
          (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
          (hk : s.k = k) (hk' : s'.k = k') (hp : vv (p % k) = u)
          (hs' : scsHalfSliceV39 s p q d' mkj = s')
          (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
          (hsl : isScsSliceV39 s s' s'' p q),
          {i | i < k ∧ (rhoNode1 FF)^[i] u ∈ Set.range (fun j => vv (j % k' + p % k))} =
          {i | i < k'}
    ) ∧
    -- 44. WEDGE_IN_FAN_LOFA_DETER2_p35 (LA35:21535; HOL `WEDGE_IN_FAN_LOFA_DETER2`)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} {v : V3} (hfan : LocalFan V E FF)
          (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hv : v ∈ V),
          wedgeInFanGt_p3 (v, rhoNode1 FF v) E
          = Kepler.Geom.wedge (0 : V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v)
    ) ∧
    -- 45. azimCycle_singleton_p35 (LA35:25306; HOL `azim_cycle`)
    (∀ (v w p : V3)
    ,
          azimCycle_p3 ({p} : Set V3) v w p = p
    ) ∧
    -- 46. b2AzimCyclePredFalse_p35 (LA35:33529; no HOL anchor line in file docstring)
    (¬ ∀ (W : Set V3) (u z : V3), W.Finite → z ∈ W → (∃ y ∈ W, y ≠ z) →
          ∃ x ∈ W, azimCycle_p3 W (0:V3) u x = z
    ) ∧
    -- 47. b2AzimSmulZero_p35 (LA35:33404; no HOL anchor line in file docstring)
    (∀ {u y : V3} (c : ℝ) (hc : 0 < c)
          (hcol : ¬ Collinear3 (0:V3) u y),
          azim (0:V3) u y (c • y) = 0
    ) ∧
    -- 48. dart1OfFan_subset_dartsOfHyp_p35 (LA35:21473; no HOL anchor line in file docstring)
    (∀ {E E' : Set (Set V3)} {V : Set V3}
          (hsub : E ⊆ E'),
          Fan.dart1OfFan V E ⊆ dartsOfHyp_p3 E' V
    ) ∧
    -- 49. dartsOfHyp_ne_mono_p35 (LA35:25113; no HOL anchor line in file docstring)
    (∀ {E E' : Set (Set V3)} {V : Set V3} {a b : V3}
          (hsub : E ⊆ E') (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b),
          (a, b) ∈ dartsOfHyp_p3 E' V
    ) ∧
    -- 50. ePrime_subset_p35 (LA35:25287; no HOL anchor line in file docstring)
    (∀ {E : Set (Set V3)} {fv : Set (V3 × V3)}
    ,
          ePrime_p3 E fv ⊆ E
    ) ∧
    -- 51. eePermOfHyp_p35_apply (LA35:21463; no HOL anchor line in file docstring)
    (∀ (x : V3) (V : Set V3) (E : Set (Set V3))
          (d : V3 × V3),
          eePermOfHyp_p35 x V E d = eeOfHyp_p3 x V E d
    ) ∧
    -- 52. fstCoverOfUnio_p35 (LA35:31534; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (hfanL : LocalFan V E FF) {u : V3} (hu : u ∈ ⋃₀ E),
          ∃ d ∈ FF, d.1 = u
    ) ∧
    -- 53. jEvenNbrOnUnio_p35 (LA35:33238; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (hfan : LocalFan V E FF),
          ∀ u ∈ ⋃₀ E, ∃ t : ℕ, (EE_p3 u E).ncard = 2 * t
    ) ∧
    -- 54. jTwoLeNbrOnUnio_p35 (LA35:33053; HOL `local_fan`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (hfan : LocalFan V E FF),
          ∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard
    ) ∧
    -- 55. jUnioMemVPrime_p35 (LA35:33185; HOL `LOCAL_FAN_RHO_NODE_PROS`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (hfan : LocalFan V E FF),
          ∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF
    ) ∧
    -- 56. jUnioVertKit_p35 (LA35:33230; HOL `LOFA_IMP_EE_TWO_ELMS`)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          (hfan : LocalFan V E FF),
          (∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard) ∧ (∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF)
    ) ∧
    -- 57. kchS0NeZeroOfPlane_p35 (LA35:30525; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          {fv : Set (V3 × V3)} {p : V3 × V3} {e : V3}
          (hv0 : p.1 ≠ 0) (hb0 : p.2 ≠ 0) (hb : ¬ Collinear3 0 p.1 p.2)
          (hv0V : p.1 ∈ vPrime_p3 V fv) (hp2V : p.2 ∈ vPrime_p3 V fv)
          (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
          (heperp : ∀ x ∈ vPrime_p3 V fv,
            ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0),
          (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ (p.2 : Fin 3 → ℝ) ≠ 0
    ) ∧
    -- 58. kchS0NeZero_p35 (LA35:30450; no HOL anchor line in file docstring)
    (∀ {e p1 p2 : V3}
          (hE : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) ≠ 0)
          (hp1e : ((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
          (hp2e : ((p2 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
          (hp10 : p1 ≠ 0) (hp20 : p2 ≠ 0) (hb : ¬ Collinear3 0 p1 p2),
          (crossProduct (e : Fin 3 → ℝ) (p1 : Fin 3 → ℝ)) ⬝ᵥ (p2 : Fin 3 → ℝ) ≠ 0
    ) ∧
    -- 59. ncExistsAffGt_p35 (LA35:34165; HOL `Planarity.exists_in_aff_gt_disjoint`, HOL `AFF_GT_SUB_AFF_UNION`)
    (∀ {v w : V3} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hwv : v ≠ w)
    ,
          ∃ y : V3, y ∈ affGt ({(0:V3)} : Set V3) ({v, w} : Set V3) ∧
          y ∈ (affineSpan ℝ ({(0:V3), v, w} : Set V3) : Set V3)
    ) ∧
    -- 60. ncSliceNoncollinear_p35 (LA35:35677; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
          {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V)
          (hwv : v ≠ w)
          (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
          (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
          (hnl : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
            Collinear ℝ ({(0:V3), a, b} : Set V3) → ¬ Lunar a b V E),
          ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t
    ) ∧
    -- 61. twoNbrOfUnio_p35 (LA35:31572; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)}
          {FF : Set (V3 × V3)} (hfan : ConvexLocalFan V E FF) {u : V3}
          (hu : u ∈ ⋃₀ E),
          1 < (EE_p3 u E).ncard
    ) ∧
    -- 62. vPrime_subset_p35 (LA35:25283; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {fv : Set (V3 × V3)}
    ,
          vPrime_p3 V fv ⊆ V
    ) ∧
    -- 63. w1NoIsoAux_p35 (LA35:27601; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p3 V E FF)
    ,
          ∀ u ∈ V, EE_p3 u E ≠ ∅
    ) ∧
    -- 64. w1SigmaBndAux_p35 (LA35:27665; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p3 V E FF)
    ,
          ∀ u ∈ V, (EE_p3 u E).ncard ≤ 2
    ) ∧
    -- 65. w1TwoLeAux_p35 (LA35:27749; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p3 V E FF)
    ,
          ∀ u ∈ V, 2 ≤ (EE_p3 u E).ncard
    ) ∧
    -- 66. w1_azim3_p35 (LA35:27647; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} (hfan : Fan.FAN 0 V E) {v u0 s q : V3}
          (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
          (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q)
          (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
          (hsne : s ≠ u0),
          False
    ) ∧
    -- 67. w1_nnFst_p35 (LA35:27588; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E : Set (Set V3)} (z : V3 × V3)
    ,
          (nnOfHyp_p3 0 V E z).1 = z.1
    ) ∧
    -- 68. w1_nn_apply_p35 (LA35:27593; no HOL anchor line in file docstring)
    (∀ {E : Set (Set V3)} (V : Set V3) {E : Set (Set V3)} {a b : V3}
          (hab : {a, b} ∈ E),
          nnOfHyp_p3 0 V E (a, b) = (a, azimCycle_p3 (EE_p3 a E) 0 a b)
    ) ∧
    -- 69. w4pHintOfOZSlice_p35 (LA35:29031; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          {fv : Set (V3 × V3)}
          (hconv : ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
          (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
          (hfin : fv.Finite)
          (hOZ : ∀ x ∈ vPrime_p3 V fv, ∃ u w : V3,
            ({u, x, w} : Set V3) ⊆ vPrime_p3 V fv ∧
            (({u, w} : Set V3) ∩
                (affineSpan ℝ ({(0:V3), x} : Set V3) : Set V3)) = ∅ ∧
            ¬((affineSpan ℝ ({x, (0:V3)} : Set V3) : Set V3) ∩
              ozConv0_p35 ({w, u} : Set V3) = ∅) ∧
            ∃ P : Set V3, ({(0:V3), u, x, w} : Set V3) ⊆ P ∧
              ∃ a b c : V3, ¬ Collinear3 a b c ∧
                P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)),
          ∀ x ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv x = Real.pi
    ) ∧
    -- 70. w4pNowrapOfRendered_p35 (LA35:29194; no HOL anchor line in file docstring)
    (∀ (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
          (hv0 : v0 ≠ 0) (hb0 : b ≠ 0) (hbu : b ≠ v0) (hb : ¬ Collinear3 0 v0 b)
          (hnc : ∀ i, i + 1 < k → ¬ Collinear3 0 v0 (ρ (i + 1)))
          (hcornerR : ∀ i, i + 1 < k → azim 0 v0 b (ρ i) = Real.pi →
            ∀ s t : ℝ, ρ (i + 1) - 0 = s • (v0 - 0) + t • (b - 0) → t ≤ 0),
          ∀ i, i + 1 < k →
          ¬(azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0)
    ) ∧
    -- 71. w4pOZTripleSlice_p35 (LA35:29010; no HOL anchor line in file docstring)
    (∀ {V : Set V3} {E' : Set (Set V3)}
          {fv : Set (V3 × V3)} {P : Set V3} {u v w : V3}
          (hconv : ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
          (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
          (hfin : fv.Finite)
          (hsub3 : ({u, v, w} : Set V3) ⊆ vPrime_p3 V fv)
          (hplane : ∃ a b c : V3, ¬ Collinear3 a b c ∧
            P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3))
          (hP : ({(0:V3), u, v, w} : Set V3) ⊆ P)
          (hdisj : (({u, w} : Set V3) ∩
              (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3)) = ∅)
          (hint : ¬((affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3) ∩
            ozConv0_p35 ({w, u} : Set V3) = ∅)),
          interiorAngle1 (0:V3) fv v = Real.pi ∧ rhoNode1 fv v ∈ P ∧
          ivsRhoNode1 fv v ∈ P
    ) :=
    ⟨CARD_FF_EQ_CARD_SLICE_FF_p35, CARD_FF_EQ_SCS_K_3_p35, CARD_SLICE_FF_LE_3_p35,
      CARD_V_EQ_SCS_K_p35, @COVEX_OF_LOFA_HALF_CIRCLE2_p35, CVX_LO_IMP_LO_p35, DIAGE_VAL_P_Q_p35,
      DIAG_NOT_IN_SCS_J_p35, DIST_DIAG_LE_CSTAB_p35, @EJRCFJD_W4_SKELETON_p35, FFBD_MODEQ_EQ_p35,
      @FV_NCARD_GE2_p35, @HAFL2_CIRCLE_FORM_LOCAL_FAN_p35, @HAFL2_RED_p35, HAFL_EDGE_ORD2_p35,
      HAFL_HALF_CIRCLE_SLICED_p35, HALF_CIRCLE_STEP_SEQ_p35, HALF_CIRCLE_STEP_p35,
      @HNOWRAP_OF_KCHMAMG_p35, HVISIT_HALF_CIRCLE_p35, LOFA_HYP_UNION_CARD_GT2_p35,
      MOD_EQ_IMP_MOD_EQ_0_p35, MONO_AZIM_AS_BTA_I_p35, NUMSEG_2_p35, NUMSEG_3_p35,
      SCS_K_LE_6_p35, SCS_K_PRIME_CASE_5_p35, SCS_K_PRIME_CASE_6_p35, @SLICE_HYP_EXISTS_p35,
      @SUM_AZIM_EQ_ANGLE_EQ4_HS_p35, @SUM_AZIM_EQ_ANGLE_EQ4_p35, SUM_AZIM_EQ_ANGLE_LE4_p35,
      SUM_NUMSEG3_p35, TECOXBM2_p35, TECOXBMv2_step01_p35, TECOXBMv2_step02_p35,
      @TECOXBMv2_step03_p35, @TECOXBMv2_step04_p35, @TECOXBMv2_step05_p35, @TECOXBMv2_step06_p35,
      VV_INJ_p35, VV_SUC_EQ_RHO_NODE_PRIME_p35, @V_SLICE_EQ_NUMSEG_p35,
      WEDGE_IN_FAN_LOFA_DETER2_p35, azimCycle_singleton_p35, b2AzimCyclePredFalse_p35,
      b2AzimSmulZero_p35, @dart1OfFan_subset_dartsOfHyp_p35, @dartsOfHyp_ne_mono_p35,
      @ePrime_subset_p35, eePermOfHyp_p35_apply, fstCoverOfUnio_p35, jEvenNbrOnUnio_p35,
      jTwoLeNbrOnUnio_p35, jUnioMemVPrime_p35, jUnioVertKit_p35, @kchS0NeZeroOfPlane_p35,
      kchS0NeZero_p35, ncExistsAffGt_p35, ncSliceNoncollinear_p35, twoNbrOfUnio_p35,
      @vPrime_subset_p35, w1NoIsoAux_p35, w1SigmaBndAux_p35, w1TwoLeAux_p35, w1_azim3_p35,
      w1_nnFst_p35, w1_nn_apply_p35, @w4pHintOfOZSlice_p35, w4pNowrapOfRendered_p35,
      @w4pOZTripleSlice_p35⟩

/-- LA35 wire forwarding, wave w2 (lane la35-root-w1, 2026-11-03;
S1 rewire precedent `ebe0d0b7` same shape).  Type-preserving re-point
target for `Kepler.Assembly.textCapstone`: the statement is exactly

  (S1 conjunct 1: the p16 switch, verbatim) ∧
  (la35_wire_capstone_w1's full 88-exit conjunction, verbatim) ∧
  (S1 conjuncts 2..47, verbatim, in their S1 order)

so the Assembly consumer's `.1` projection keeps its exact statement
(`hcap.1 hmnt` elaborates to the same `lp_main_estimate` derivation).
Body = repackaging of `la35_wire_capstone_w1` and the S1 capstone by
projections -- zero new proof obligations. -/
theorem localconcl_wire_capstone_w2 (hmn : main_nonlinear_terminal_v11) :
    (main_nonlinear_terminal_v11 → lp_main_estimate) ∧
    (
  -- 1. CARD_FF_EQ_CARD_SLICE_FF_p35 (LA35:21341; HOL `CARD_FF_EQ_CARD_SLICE_FF`)
  (∀ (V : Set V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
        (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
        (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
        (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
        (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
        (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w)),
        Set.ncard FF = Set.ncard fv + Set.ncard fw - 2
  ) ∧
  -- 2. CARD_FF_EQ_SCS_K_3_p35 (LA35:39103; HOL `CARD_FF_EQ_SCS_K_3`)
  (∀ (s : ScsV39) (k : ℕ) (FF : Set (V3 × V3))
        (vv : ℕ → V3) (hk : s.k = k)
        (hFF : FF = Set.range fun i => (vv i, vv (i + 1)))
        (hscs : isScsV39 s) (hk3 : k = 3) (hBB : BBsV39 s vv),
        Set.ncard FF = 3
  ) ∧
  -- 3. CARD_SLICE_FF_LE_3_p35 (LA35:21359; HOL `CARD_SLICE_FF_LE_3`)
  (∀ (V : Set V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (v w : V3) (HS : Hypermap (V3 × V3))
        (hfan : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hv : v ∈ V) (hw : w ∈ V) (hwv : v ≠ w)
        (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
        (hHS : IsHypE_p35 V (E ∪ {{v, w}}) HS)
        (fv : Set (V3 × V3)) (hfv : fv = HS.face (v, rhoNode1 FF v))
        (fw : Set (V3 × V3)) (hfw : fw = HS.face (w, rhoNode1 FF w)),
        3 ≤ Set.ncard fv ∧ 3 ≤ Set.ncard fw
  ) ∧
  -- 4. CARD_V_EQ_SCS_K_p35 (LA35:15660; HOL `CARD_V_EQ_SCS_K`)
  (∀ (s : ScsV39) (k p q : ℕ) (V : Set V3) (vv : ℕ → V3)
        (hk : s.k = k) (hV : Set.range vv = V) (hscs : isScsV39 s)
        (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv),
        Set.ncard V = k
  ) ∧
  -- 5. COVEX_OF_LOFA_HALF_CIRCLE2_p35 (LA35:28209; HOL `COVEX_OF_LOFA_HALF_CIRCLE2`)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        {fv fw : Set (V3 × V3)}
        (hlfv : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
        (hsandv : covexSandwich_p35 V E' fv)
        (hlfw : LocalFan (vPrime_p3 V fw) (ePrime_p3 E' fw) fw)
        (hsandw : covexSandwich_p35 V E' fw),
        ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv ∧
        ConvexLocalFan (vPrime_p3 V fw) (ePrime_p3 E' fw) fw
  ) ∧
  -- 6. CVX_LO_IMP_LO_p35 (LA35:21427; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
        (h : ConvexLocalFan V E FF),
        LocalFan V E FF
  ) ∧
  -- 7. DIAGE_VAL_P_Q_p35 (LA35:40723; HOL `DIAGE_VAL_P_Q`)
  (∀ (p q : ℕ) (h1 : p % 4 ≠ q % 4)
        (h2 : (p + 1) % 4 ≠ q % 4) (h3 : p % 4 ≠ (q + 1) % 4),
        q % 4 = (p % 4 + 2) % 4
  ) ∧
  -- 8. DIAG_NOT_IN_SCS_J_p35 (LA35:17061; HOL `DIAG_NOT_IN_SCS_J`)
  (∀ (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
        (hdiag : scsDiag s.k p q),
        ¬ s.J p q
  ) ∧
  -- 9. DIST_DIAG_LE_CSTAB_p35 (LA35:17886; HOL `DIST_DIAG_LE_CSTAB`)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
        (mkj : Prop) (vv : ℕ → V3)
        (hj : ¬(s.k = 4 ∧ ¬s'.J 0 (s'.k - 1)))
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
        (hsl : isScsSliceV39 s s' s'' p q),
        norm (vv (p % s.k) - vv (q % s.k)) ≤ cstab
  ) ∧
  -- 10. EJRCFJD_W4_SKELETON_p35 (LA35:29149; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E E' : Set (Set V3)}
        {FF fv : Set (V3 × V3)} {dU dW : V3 × V3}
        (hlf : localFan_p3 (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
        (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
        (hfin : fv.Finite)
        (hkch : (∀ v ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv v = Real.pi) ∧
          ∃ A : Set V3,
            (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
                A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
            (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
            ∃ e : V3,
              (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
              cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e ∧
              ∀ v ∈ vPrime_p3 V fv,
                azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
                  azim 0 e v (rhoNode1 fv v) =
                    dihV (0:V3) e v (rhoNode1 fv v) ∧
                  azim 0 e v (rhoNode1 fv v) =
                    arcV 0 v (rhoNode1 fv v) ∧
                  azim 0 e v (rhoNode1 fv v) < Real.pi)
        (hconvO : ConvexLocalFan V E FF)
        (hdU : dU ∈ fv ∧ w4pWindowData_p35 V E' fv dU)
        (hdW : dW ∈ fv ∧ w4pWindowData_p35 V E' fv dW)
        (hsplit : ∀ p ∈ fv, p = dU ∨ p = dW ∨
          ∃ c : V3, c ≠ p.2 ∧ p ∈ FF ∧
            EE_p3 p.1 E = ({p.2, c} : Set V3) ∧
            EE_p3 p.1 (ePrime_p3 E' fv) = ({p.2, c} : Set V3)),
        ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv
  ) ∧
  -- 11. FFBD_MODEQ_EQ_p35 (LA35:305; no HOL anchor line in file docstring)
  (∀ {k a b : ℕ} (h : a % k = b % k) (ha : a < k) (hb : b < k)
  ,
        a = b
  ) ∧
  -- 12. FV_NCARD_GE2_p35 (LA35:25191; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
        {d : V3 × V3} (hd : d ∈ dartsOfHyp_p3 E' V) (hdd : d.1 ≠ d.2),
        2 ≤ (HS.face d).ncard
  ) ∧
  -- 13. HAFL2_CIRCLE_FORM_LOCAL_FAN_p35 (LA35:26786; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
        (hfan : Kepler.Text.Fan.FAN 0 V E')
        {dv dw : V3 × V3} (hdv : dv ∈ dartsOfHyp_p3 E' V)
        (hdw : dw ∈ dartsOfHyp_p3 E' V)
        (hparamv : faceCycleParam_p35 V E' (HS.face dv))
        (hparamw : faceCycleParam_p35 V E' (HS.face dw))
        (HSv' : Hypermap (V3 × V3))
        (hHSv' : IsHypE_p35 (vPrime_p3 V (HS.face dv))
          (ePrime_p3 E' (HS.face dv)) HSv')
        (hdv' : dv ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face dv))
          (vPrime_p3 V (HS.face dv)))
        (HSw' : Hypermap (V3 × V3))
        (hHSw' : IsHypE_p35 (vPrime_p3 V (HS.face dw))
          (ePrime_p3 E' (HS.face dw)) HSw')
        (hdw' : dw ∈ dartsOfHyp_p3 (ePrime_p3 E' (HS.face dw))
          (vPrime_p3 V (HS.face dw))),
        localFan_p3 (vPrime_p3 V (HS.face dv)) (ePrime_p3 E' (HS.face dv))
          (HS.face dv)
        ∧ localFan_p3 (vPrime_p3 V (HS.face dw)) (ePrime_p3 E' (HS.face dw))
          (HS.face dw)
  ) ∧
  -- 14. HAFL2_RED_p35 (LA35:25250; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN2`)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E' HS)
        (hfan : Kepler.Text.Fan.FAN 0 V E')
        {dv dw : V3 × V3} (hdv : dv ∈ dartsOfHyp_p3 E' V)
        (hdw : dw ∈ dartsOfHyp_p3 E' V),
        Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face dv)) (ePrime_p3 E' (HS.face dv)) ∧
        Kepler.Text.Fan.FAN 0 (vPrime_p3 V (HS.face dw)) (ePrime_p3 E' (HS.face dw))
  ) ∧
  -- 15. HAFL_EDGE_ORD2_p35 (LA35:25267; HOL `HAFL_CIRCLE_FORM_LOCAL_FAN`)
  (∀ {V : Set V3} {E : Set (Set V3)} {a b : V3}
        (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b),
        hasOrders_p3 (eeOfHyp_p3 0 V E : V3 × V3 → V3 × V3) 2
  ) ∧
  -- 16. HAFL_HALF_CIRCLE_SLICED_p35 (LA35:27496; no HOL anchor line in file docstring)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
        (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
        (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hk' : s'.k = k') (hk : s.k = k)
        (hp : vv (p % k) = u) (hq : vv (q % k) = w)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hnorm : norm (u - w) ≤ cstab)
        (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
        (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
        (hfan : Kepler.Text.Fan.FAN 0 V (E ∪ {{u, w}}))
        (HS' : Hypermap (V3 × V3))
        (hHS' : IsHypE_p35 (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
          (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u))) HS')
        (hd' : (u, rhoNode1 FF u) ∈ dartsOfHyp_p3 (ePrime_p3 (E ∪ {{u, w}})
          (HS.face (u, rhoNode1 FF u))) (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))),
        localFan_p3 (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
        (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
        (HS.face (u, rhoNode1 FF u))
  ) ∧
  -- 17. HALF_CIRCLE_STEP_SEQ_p35 (LA35:27079; no HOL anchor line in file docstring)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
        (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
        (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hk' : s'.k = k') (hk : s.k = k)
        (hp : vv (p % k) = u) (hq : vv (q % k) = w)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hnorm : norm (u - w) ≤ cstab)
        (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
        (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS),
        ∀ i : ℕ, ffOfHyp_p3 0 V (E ∪ {{u, w}})
          (vv (i % k' + p % k), vv ((i + 1) % k' + p % k))
        = (vv ((i + 1) % k' + p % k), vv ((i + 1 + 1) % k' + p % k))
  ) ∧
  -- 18. HALF_CIRCLE_STEP_p35 (LA35:27386; no HOL anchor line in file docstring)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
        (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
        (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hk' : s'.k = k') (hk : s.k = k)
        (hp : vv (p % k) = u) (hq : vv (q % k) = w)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hnorm : norm (u - w) ≤ cstab)
        (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
        (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS),
        ∀ p ∈ HS.face (u, rhoNode1 FF u),
        ∃ c : V3, ffOfHyp_p3 0 V (E ∪ {{u, w}}) p = (p.2, c) ∧ c ≠ p.1
  ) ∧
  -- 19. HNOWRAP_OF_KCHMAMG_p35 (LA35:29345; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        {fv : Set (V3 × V3)} {p : V3 × V3} {k : ℕ} {ρ : ℕ → V3} {e : V3}
        (hr0 : ρ 0 = p.1) (hv0 : p.1 ≠ 0) (hb0 : p.2 ≠ 0)
        (hb : ¬ Collinear3 0 p.1 p.2)
        (hvx : ∀ i, 0 < i → i < k → ¬ Collinear3 0 p.1 (ρ i))
        (hvx0 : ∀ i, 0 < i → i < k → ρ i ≠ 0)
        (hfanL : LocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
        (hEE2 : ∀ u ∈ vPrime_p3 V fv, (EE_p3 u (ePrime_p3 E' fv)).ncard = 2)
        (hv0V : p.1 ∈ vPrime_p3 V fv)
        (hrV : ∀ j, j < k → ρ j ∈ vPrime_p3 V fv)
        (hstep : ∀ i, i + 1 < k → (ρ i, ρ (i + 1)) ∈ fv)
        (hplane : ∃ A : Set V3,
          (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
              A = (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ∧
            (0:V3) ∈ A ∧ vPrime_p3 V fv ⊆ A ∧
            ∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0)
        (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
        (hq : ∀ v ∈ vPrime_p3 V fv,
          azimCycle_p3 (vPrime_p3 V fv) (0:V3) e v = rhoNode1 fv v ∧
            azim 0 e v (rhoNode1 fv v) = dihV (0:V3) e v (rhoNode1 fv v) ∧
            azim 0 e v (rhoNode1 fv v) = arcV 0 v (rhoNode1 fv v) ∧
            azim 0 e v (rhoNode1 fv v) < Real.pi)
        (hsgn : 0 < (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ
          (p.2 : Fin 3 → ℝ)),
        ∀ i, i + 1 < k →
        ¬(azim 0 p.1 p.2 (ρ i) = Real.pi ∧ azim 0 p.1 p.2 (ρ (i + 1)) = 0)
  ) ∧
  -- 20. HVISIT_HALF_CIRCLE_p35 (LA35:27028; no HOL anchor line in file docstring)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ) (mkj : Prop)
        (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
        (vv : ℕ → V3) (HS : Hypermap (V3 × V3))
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hk' : s'.k = k') (hk : s.k = k)
        (hp : vv (p % k) = u) (hq : vv (q % k) = w)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hnorm : norm (u - w) ≤ cstab)
        (hscs : isScsV39 s) (hdiag : scsDiag s.k p q) (hBB : BBsV39 s vv)
        (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS),
        Set.InjOn Prod.fst (HS.face (u, rhoNode1 FF u))
  ) ∧
  -- 21. LOFA_HYP_UNION_CARD_GT2_p35 (LA35:24907; HOL `LOFA_HYP_UNION_CARD_GT2`)
  (∀ {V : Set V3} {E : Set (Set V3)}
        (HS : Hypermap (V3 × V3)) (hHS : IsHypE_p35 V E HS)
        (hVE : ⋃₀ E ⊆ V) (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
        (hgraph : Kepler.Text.Fan.Graph E) {v w : V3} (hvw : v ≠ w)
        (hd : (v, w) ∈ dartsOfHyp_p3 E V),
        2 < (HS.face (v, w)).ncard
  ) ∧
  -- 22. MOD_EQ_IMP_MOD_EQ_0_p35 (LA35:112; HOL `MOD_EQ_IMP_MOD_EQ_0`)
  (∀ {k p q : ℕ} (hk : k ≠ 0) (hmod : p % k = q % k)
        (hle : q ≤ p),
        (p - q) % k = 0
  ) ∧
  -- 23. MONO_AZIM_AS_BTA_I_p35 (LA35:28123; HOL `MONO_AZIM_AS_BTA_I`)
  (∀ (k : ℕ) {v0 : V3} (ρ : ℕ → V3)
        (hstep : ∀ i, i + 1 < k → azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ (i + 1)))
        {i j : ℕ} (hij : i < j) (hjk : j < k),
        azim 0 v0 (ρ 1) (ρ i) ≤ azim 0 v0 (ρ 1) (ρ j)
  ) ∧
  -- 24. NUMSEG_2_p35 (LA35:18444; HOL `NUMSEG_2`)
  ({i : ℕ | i < 3} = {0, 1, 2}
  ) ∧
  -- 25. NUMSEG_3_p35 (LA35:39073; HOL `NUMSEG_3`)
  ({i : ℕ | i < 4} = {0, 1, 2, 3}
  ) ∧
  -- 26. SCS_K_LE_6_p35 (LA35:970; HOL `SCS_K_LE_6`)
  (∀ (s : ScsV39) (h : isScsV39 s)
  ,
        s.k ≤ 6
  ) ∧
  -- 27. SCS_K_PRIME_CASE_5_p35 (LA35:147; HOL `SCS_K_PRIME_CASE_5`)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
        (hs' : s' = scsHalfSliceV39 s p q d' mkj)
        (hs'' : s'' = scsHalfSliceV39 s q p d' mkj) (hscs : isScsV39 s)
        (hk : s.k = 5) (hdiag : scsDiag s.k p q),
        (s'.k = 3 ∧ s''.k = 4) ∨ (s'.k = 4 ∧ s''.k = 3)
  ) ∧
  -- 28. SCS_K_PRIME_CASE_6_p35 (LA35:166; HOL `SCS_K_PRIME_CASE_6`)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
        (hs' : s' = scsHalfSliceV39 s p q d' mkj)
        (hs'' : s'' = scsHalfSliceV39 s q p d' mkj) (hscs : isScsV39 s)
        (hk : s.k = 6) (hdiag : scsDiag s.k p q),
        (s'.k = 3 ∧ s''.k = 5) ∨ (s'.k = 5 ∧ s''.k = 3) ∨ (s'.k = 4 ∧ s''.k = 4)
  ) ∧
  -- 29. SLICE_HYP_EXISTS_p35 (LA35:26519; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        {fv : Set (V3 × V3)} (hsub : fv ⊆ dartsOfHyp_p3 E' V)
        (hparam : faceCycleParam_p35 V E' fv) (hfin : fv.Finite)
        (hne : fv.Nonempty),
        ∃ HS' : Hypermap (V3 × V3),
        IsHypE_p35 (vPrime_p3 V fv) (ePrime_p3 E' fv) HS'
  ) ∧
  -- 30. SUM_AZIM_EQ_ANGLE_EQ4_HS_p35 (LA35:41035; HOL `SUM_AZIM_EQ_ANGLE_EQ4`)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
        (mkj : Prop) (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (vv vv' vv'' : ℕ → V3) (HS : Hypermap (V3 × V3))
        (hk' : k' = 3)
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
        (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
        (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
        (hsl : isScsSliceV39 s s' s'' p q) (hk's' : s'.k = k') (hk : s.k = k)
        (hp : vv (p % k) = u) (hq : vv (q % k) = w)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hnorm : norm (u - w) ≤ cstab)
        (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
        (hfan : ConvexLocalFan
          (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
          (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
          (HS.face (u, rhoNode1 FF u))),
        tau3 (vv (0 % k' + p % k)) (vv (1 % k' + p % k)) (vv (2 % k' + p % k)) =
        setSum {i | i < k'}
            (fun i => rhoFun (norm (vv (i + p % k))) *
              interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
          (Real.pi + sol0)
  ) ∧
  -- 31. SUM_AZIM_EQ_ANGLE_EQ4_p35 (LA35:41073; HOL `SUM_AZIM_EQ_ANGLE_EQ4`)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
        (mkj : Prop) (k k' : ℕ) (u w : V3) (V : Set V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (vv vv' vv'' : ℕ → V3) (HS : Hypermap (V3 × V3))
        (hk' : k' = 3)
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hs'' : scsHalfSliceV39 s q p d'' mkj = s'')
        (hvv' : vv' = fun i => vv (i % s'.k + p % s.k))
        (hvv'' : vv'' = fun i => vv (i % s''.k + q % s.k))
        (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
        (hsl : isScsSliceV39 s s' s'' p q) (hk's' : s'.k = k') (hk : s.k = k)
        (hp : vv (p % k) = u) (hq : vv (q % k) = w)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hnorm : norm (u - w) ≤ cstab)
        (hHS : IsHypE_p35 V (E ∪ {{u, w}}) HS)
        (hfan : ConvexLocalFan
          (vPrime_p3 V (HS.face (u, rhoNode1 FF u)))
          (ePrime_p3 (E ∪ {{u, w}}) (HS.face (u, rhoNode1 FF u)))
          (HS.face (u, rhoNode1 FF u))),
        tau3 (vv (0 % k' + p % k)) (vv (1 % k' + p % k)) (vv (2 % k' + p % k)) =
        setSum {i | i < k'}
            (fun i => rhoFun (norm (vv (i + p % k))) *
              interiorAngle1 0 (HS.face (u, rhoNode1 FF u)) ((rhoNode1 FF)^[i] u)) -
          (Real.pi + sol0)
  ) ∧
  -- 32. SUM_AZIM_EQ_ANGLE_LE4_p35 (LA35:18316; HOL `SUM_AZIM_EQ_ANGLE_LE4`)
  (∀ (s : ScsV39) (p q : ℕ) (u : V3) (V : Set V3)
        (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
        (hk3 : ¬(s.k ≤ 3)) (hBB : BBsV39 s vv) (hscs : isScsV39 s)
        (hp : vv (p % s.k) = u)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF),
        setSum {i | i < s.k}
          (fun i => rhoFun (norm (vv (i + p % s.k))) *
            interiorAngle1 0 FF ((rhoNode1 FF)^[i] u)) =
        setSum FF (fun e => rhoFun (norm e.1) * azimInFan e E)
  ) ∧
  -- 33. SUM_NUMSEG3_p35 (LA35:18450; HOL `SUM_NUMSEG3`)
  (∀ (t : ℕ → ℝ)
  ,
        ∑ i ∈ Finset.range 4, t i = t 0 + t 1 + t 2 + t 3
  ) ∧
  -- 34. TECOXBM2_p35 (LA35:15552; no HOL anchor line in file docstring)
  (∀ (u w : V3) (hu : u ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
        (h2 : (2:ℝ) ≤ ‖u - w‖) (hc : ‖u - w‖ ≤ cstab),
        ¬ Collinear3 0 u w
  ) ∧
  -- 35. TECOXBMv2_step01_p35 (LA35:1138; no HOL anchor line in file docstring)
  (∀ (s : ScsV39) (p q : ℕ) (hscs : isScsV39 s)
        (hdiag : scsDiag s.k p q),
        s.k = 4 ∨ s.k = 5 ∨ s.k = 6
  ) ∧
  -- 36. TECOXBMv2_step02_p35 (LA35:15411; no HOL anchor line in file docstring)
  (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
        (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
        (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w) (hBB : BBsV39 s vv),
        (2 : ℝ) ≤ dist u w
  ) ∧
  -- 37. TECOXBMv2_step03_p35 (LA35:15431; HOL `IN_IMAGE_VV`)
  (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (vv : ℕ → V3)
        (hscs : isScsV39 s) (_hdiag : scsDiag s.k p q)
        (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
        (hk : s.k = 4 ∨ s.k = 5 ∨ s.k = 6),
        {u, w} ⊆ V_SY_p4 (cycRow_p23 vv s.k)
  ) ∧
  -- 38. TECOXBMv2_step04_p35 (LA35:15460; HOL `Tecoxbm.TECOXBM`)
  (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (vv : ℕ → V3)
        (hscs : isScsV39 s) (hk : s.k = 4) (hdiag : scsDiag s.k p q)
        (hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
        (hBB : BBsV39 s vv)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hIN : flattenRow_p23 vv 4 ∈
          {l : FinVec 4 3 | (∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus) ∧
            CONDITION1_SY_p4
              (fun i j => s.a (((i : ℕ) + 1) % 4) (((j : ℕ) + 1) % 4))
              (fun i j => s.b (((i : ℕ) + 1) % 4) (((j : ℕ) + 1) % 4))
              (cycRow_p23 vv 4) ∧
            CONDITION2_SY_p4 (cycRow_p23 vv 4)})
        (hVEF : V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 4) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
          F_SY_p4 (cycRow_p23 vv 4) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ),
        ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E
  ) ∧
  -- 39. TECOXBMv2_step05_p35 (LA35:15488; no HOL anchor line in file docstring)
  (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (vv : ℕ → V3)
        (hscs : isScsV39 s) (hk : s.k = 5 ∨ s.k = 6) (hdiag : scsDiag s.k p q)
        (hdist : dist u w ≤ cstab) (hp : vv (p % s.k) = u) (hq : vv (q % s.k) = w)
        (hBB : BBsV39 s vv)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hIN : (s.k = 5 → flattenRow_p23 vv 5 ∈
              {l : FinVec 5 3 | (∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus) ∧
                CONDITION1_SY_p4
                  (fun i j => s.a (((i : ℕ) + 1) % 5) (((j : ℕ) + 1) % 5))
                  (fun i j => s.b (((i : ℕ) + 1) % 5) (((j : ℕ) + 1) % 5))
                  (cycRow_p23 vv 5) ∧
                CONDITION2_SY_p4 (cycRow_p23 vv 5)}) ∧
          (s.k = 6 → flattenRow_p23 vv 6 ∈
              {l : FinVec 6 3 | (∀ i : Fin 6, cycRow_p23 vv 6 i ∈ ballAnnulus) ∧
                CONDITION1_SY_p4
                  (fun i j => s.a (((i : ℕ) + 1) % 6) (((j : ℕ) + 1) % 6))
                  (fun i j => s.b (((i : ℕ) + 1) % 6) (((j : ℕ) + 1) % 6))
                  (cycRow_p23 vv 6) ∧
                CONDITION2_SY_p4 (cycRow_p23 vv 6)}))
        (hVEF : (s.k = 5 → V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
              E_SY_p4 (cycRow_p23 vv 5) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
              F_SY_p4 (cycRow_p23 vv 5) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ) ∧
          (s.k = 6 → V_SY_p4 (cycRow_p23 vv 6) = Set.range vv ∧
              E_SY_p4 (cycRow_p23 vv 6) = (fun i : ℕ => {vv i, vv (i + 1)}) '' Set.univ ∧
              F_SY_p4 (cycRow_p23 vv 6) = (fun i : ℕ => (vv i, vv (i + 1))) '' Set.univ)),
        ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E
  ) ∧
  -- 40. TECOXBMv2_step06_p35 (LA35:15524; no HOL anchor line in file docstring)
  (∀ (s : ScsV39) (p q : ℕ) (u w : V3) (E : Set (Set V3))
        (FF : Set (V3 × V3)) (vv : ℕ → V3) (hscs : isScsV39 s)
        (hdiag : scsDiag s.k p q)
        (h4 : s.k = 4 → ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E)
        (h56 : s.k = 5 ∨ s.k = 6 →
          ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E),
        ∀ x ∈ FF, affGt ({0} : Set V3) {u, w} ⊆ wedgeInFanGt_p3 x E
  ) ∧
  -- 41. VV_INJ_p35 (LA35:15647; HOL `VV_INJ`)
  (∀ (s : ScsV39) (k : ℕ) (vv : ℕ → V3) (hk : s.k = k)
        (hscs : isScsV39 s) (hBB : BBsV39 s vv),
        ∀ i j, i < k ∧ j < k ∧ i ≠ j → vv i ≠ vv j
  ) ∧
  -- 42. VV_SUC_EQ_RHO_NODE_PRIME_p35 (LA35:18295; HOL `VV_SUC_EQ_RHO_NODE_PRIME`)
  (∀ (s : ScsV39) (k p1 p q : ℕ) (u : V3)
        (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)) (vv : ℕ → V3)
        (hk : s.k = k) (hp1 : vv p1 = u)
        (hV : Set.range vv = V)
        (hE : Set.range (fun i => {vv i, vv (i + 1)}) = E)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hscs : isScsV39 s) (hk3 : ¬(k ≤ 3)) (hBB : BBsV39 s vv),
        ∀ m, (rhoNode1 FF)^[m] u = vv (m + p1)
  ) ∧
  -- 43. V_SLICE_EQ_NUMSEG_p35 (LA35:18362; HOL `V_SLICE_EQ_NUMSEG`)
  (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' : ℝ)
        (mkj : Prop) (k k' : ℕ) (u : V3) (FF : Set (V3 × V3)) (vv : ℕ → V3)
        (hFF : Set.range (fun i => (vv i, vv (i + 1))) = FF)
        (hk : s.k = k) (hk' : s'.k = k') (hp : vv (p % k) = u)
        (hs' : scsHalfSliceV39 s p q d' mkj = s')
        (hMM : vv ∈ MMsV39 s) (hscs : isScsV39 s) (hdiag : scsDiag s.k p q)
        (hsl : isScsSliceV39 s s' s'' p q),
        {i | i < k ∧ (rhoNode1 FF)^[i] u ∈ Set.range (fun j => vv (j % k' + p % k))} =
        {i | i < k'}
  ) ∧
  -- 44. WEDGE_IN_FAN_LOFA_DETER2_p35 (LA35:21535; HOL `WEDGE_IN_FAN_LOFA_DETER2`)
  (∀ {V : Set V3} {E : Set (Set V3)}
        {FF : Set (V3 × V3)} {v : V3} (hfan : LocalFan V E FF)
        (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2) (hv : v ∈ V),
        wedgeInFanGt_p3 (v, rhoNode1 FF v) E
        = Kepler.Geom.wedge (0 : V3) v (rhoNode1 FF v) (ivsRhoNode1 FF v)
  ) ∧
  -- 45. azimCycle_singleton_p35 (LA35:25306; HOL `azim_cycle`)
  (∀ (v w p : V3)
  ,
        azimCycle_p3 ({p} : Set V3) v w p = p
  ) ∧
  -- 46. b2AzimCyclePredFalse_p35 (LA35:33529; no HOL anchor line in file docstring)
  (¬ ∀ (W : Set V3) (u z : V3), W.Finite → z ∈ W → (∃ y ∈ W, y ≠ z) →
        ∃ x ∈ W, azimCycle_p3 W (0:V3) u x = z
  ) ∧
  -- 47. b2AzimSmulZero_p35 (LA35:33404; no HOL anchor line in file docstring)
  (∀ {u y : V3} (c : ℝ) (hc : 0 < c)
        (hcol : ¬ Collinear3 (0:V3) u y),
        azim (0:V3) u y (c • y) = 0
  ) ∧
  -- 48. dart1OfFan_subset_dartsOfHyp_p35 (LA35:21473; no HOL anchor line in file docstring)
  (∀ {E E' : Set (Set V3)} {V : Set V3}
        (hsub : E ⊆ E'),
        Fan.dart1OfFan V E ⊆ dartsOfHyp_p3 E' V
  ) ∧
  -- 49. dartsOfHyp_ne_mono_p35 (LA35:25113; no HOL anchor line in file docstring)
  (∀ {E E' : Set (Set V3)} {V : Set V3} {a b : V3}
        (hsub : E ⊆ E') (hd : (a, b) ∈ dartsOfHyp_p3 E V) (hab : a ≠ b),
        (a, b) ∈ dartsOfHyp_p3 E' V
  ) ∧
  -- 50. ePrime_subset_p35 (LA35:25287; no HOL anchor line in file docstring)
  (∀ {E : Set (Set V3)} {fv : Set (V3 × V3)}
  ,
        ePrime_p3 E fv ⊆ E
  ) ∧
  -- 51. eePermOfHyp_p35_apply (LA35:21463; no HOL anchor line in file docstring)
  (∀ (x : V3) (V : Set V3) (E : Set (Set V3))
        (d : V3 × V3),
        eePermOfHyp_p35 x V E d = eeOfHyp_p3 x V E d
  ) ∧
  -- 52. fstCoverOfUnio_p35 (LA35:31534; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)}
        {FF : Set (V3 × V3)} (hfanL : LocalFan V E FF) {u : V3} (hu : u ∈ ⋃₀ E),
        ∃ d ∈ FF, d.1 = u
  ) ∧
  -- 53. jEvenNbrOnUnio_p35 (LA35:33238; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
        (hfan : LocalFan V E FF),
        ∀ u ∈ ⋃₀ E, ∃ t : ℕ, (EE_p3 u E).ncard = 2 * t
  ) ∧
  -- 54. jTwoLeNbrOnUnio_p35 (LA35:33053; HOL `local_fan`)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
        (hfan : LocalFan V E FF),
        ∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard
  ) ∧
  -- 55. jUnioMemVPrime_p35 (LA35:33185; HOL `LOCAL_FAN_RHO_NODE_PROS`)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
        (hfan : LocalFan V E FF),
        ∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF
  ) ∧
  -- 56. jUnioVertKit_p35 (LA35:33230; HOL `LOFA_IMP_EE_TWO_ELMS`)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
        (hfan : LocalFan V E FF),
        (∀ u ∈ ⋃₀ E, 2 ≤ (EE_p3 u E).ncard) ∧ (∀ u ∈ ⋃₀ E, u ∈ vPrime_p3 V FF)
  ) ∧
  -- 57. kchS0NeZeroOfPlane_p35 (LA35:30525; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        {fv : Set (V3 × V3)} {p : V3 × V3} {e : V3}
        (hv0 : p.1 ≠ 0) (hb0 : p.2 ≠ 0) (hb : ¬ Collinear3 0 p.1 p.2)
        (hv0V : p.1 ∈ vPrime_p3 V fv) (hp2V : p.2 ∈ vPrime_p3 V fv)
        (hcy : cyclicSet_p3 (vPrime_p3 V fv) (0:V3) e)
        (heperp : ∀ x ∈ vPrime_p3 V fv,
          ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0),
        (crossProduct (e : Fin 3 → ℝ) (p.1 : Fin 3 → ℝ)) ⬝ᵥ (p.2 : Fin 3 → ℝ) ≠ 0
  ) ∧
  -- 58. kchS0NeZero_p35 (LA35:30450; no HOL anchor line in file docstring)
  (∀ {e p1 p2 : V3}
        (hE : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) ≠ 0)
        (hp1e : ((p1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
        (hp2e : ((p2 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0)
        (hp10 : p1 ≠ 0) (hp20 : p2 ≠ 0) (hb : ¬ Collinear3 0 p1 p2),
        (crossProduct (e : Fin 3 → ℝ) (p1 : Fin 3 → ℝ)) ⬝ᵥ (p2 : Fin 3 → ℝ) ≠ 0
  ) ∧
  -- 59. ncExistsAffGt_p35 (LA35:34165; HOL `Planarity.exists_in_aff_gt_disjoint`, HOL `AFF_GT_SUB_AFF_UNION`)
  (∀ {v w : V3} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hwv : v ≠ w)
  ,
        ∃ y : V3, y ∈ affGt ({(0:V3)} : Set V3) ({v, w} : Set V3) ∧
        y ∈ (affineSpan ℝ ({(0:V3), v, w} : Set V3) : Set V3)
  ) ∧
  -- 60. ncSliceNoncollinear_p35 (LA35:35677; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
        {v w : V3} (hfan : ConvexLocalFan V E FF) (hv : v ∈ V) (hw : w ∈ V)
        (hwv : v ≠ w)
        (hsub : ∀ x ∈ FF, affGt ({0} : Set V3) {v, w} ⊆ wedgeInFanGt_p3 x E)
        (hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2)
        (hnl : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
          Collinear ℝ ({(0:V3), a, b} : Set V3) → ¬ Lunar a b V E),
        ∀ z ∈ ({v, w} : Set V3), ∀ t ∈ V, t ≠ z → ¬ Collinear3 (0:V3) z t
  ) ∧
  -- 61. twoNbrOfUnio_p35 (LA35:31572; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)}
        {FF : Set (V3 × V3)} (hfan : ConvexLocalFan V E FF) {u : V3}
        (hu : u ∈ ⋃₀ E),
        1 < (EE_p3 u E).ncard
  ) ∧
  -- 62. vPrime_subset_p35 (LA35:25283; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {fv : Set (V3 × V3)}
  ,
        vPrime_p3 V fv ⊆ V
  ) ∧
  -- 63. w1NoIsoAux_p35 (LA35:27601; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p3 V E FF)
  ,
        ∀ u ∈ V, EE_p3 u E ≠ ∅
  ) ∧
  -- 64. w1SigmaBndAux_p35 (LA35:27665; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p3 V E FF)
  ,
        ∀ u ∈ V, (EE_p3 u E).ncard ≤ 2
  ) ∧
  -- 65. w1TwoLeAux_p35 (LA35:27749; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)} (h : localFan_p3 V E FF)
  ,
        ∀ u ∈ V, 2 ≤ (EE_p3 u E).ncard
  ) ∧
  -- 66. w1_azim3_p35 (LA35:27647; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} (hfan : Fan.FAN 0 V E) {v u0 s q : V3}
        (hu0E : {v, u0} ∈ E) (hsE : {v, s} ∈ E) (hqE : {v, q} ∈ E)
        (hmin1 : azim 0 v u0 s ≤ azim 0 v u0 q)
        (hmin2 : azim 0 v s u0 ≤ azim 0 v s q)
        (hsne : s ≠ u0),
        False
  ) ∧
  -- 67. w1_nnFst_p35 (LA35:27588; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E : Set (Set V3)} (z : V3 × V3)
  ,
        (nnOfHyp_p3 0 V E z).1 = z.1
  ) ∧
  -- 68. w1_nn_apply_p35 (LA35:27593; no HOL anchor line in file docstring)
  (∀ {E : Set (Set V3)} (V : Set V3) {E : Set (Set V3)} {a b : V3}
        (hab : {a, b} ∈ E),
        nnOfHyp_p3 0 V E (a, b) = (a, azimCycle_p3 (EE_p3 a E) 0 a b)
  ) ∧
  -- 69. w4pHintOfOZSlice_p35 (LA35:29031; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        {fv : Set (V3 × V3)}
        (hconv : ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
        (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
        (hfin : fv.Finite)
        (hOZ : ∀ x ∈ vPrime_p3 V fv, ∃ u w : V3,
          ({u, x, w} : Set V3) ⊆ vPrime_p3 V fv ∧
          (({u, w} : Set V3) ∩
              (affineSpan ℝ ({(0:V3), x} : Set V3) : Set V3)) = ∅ ∧
          ¬((affineSpan ℝ ({x, (0:V3)} : Set V3) : Set V3) ∩
            ozConv0_p35 ({w, u} : Set V3) = ∅) ∧
          ∃ P : Set V3, ({(0:V3), u, x, w} : Set V3) ⊆ P ∧
            ∃ a b c : V3, ¬ Collinear3 a b c ∧
              P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)),
        ∀ x ∈ vPrime_p3 V fv, interiorAngle1 (0:V3) fv x = Real.pi
  ) ∧
  -- 70. w4pNowrapOfRendered_p35 (LA35:29194; no HOL anchor line in file docstring)
  (∀ (k : ℕ) {v0 b : V3} (ρ : ℕ → V3)
        (hv0 : v0 ≠ 0) (hb0 : b ≠ 0) (hbu : b ≠ v0) (hb : ¬ Collinear3 0 v0 b)
        (hnc : ∀ i, i + 1 < k → ¬ Collinear3 0 v0 (ρ (i + 1)))
        (hcornerR : ∀ i, i + 1 < k → azim 0 v0 b (ρ i) = Real.pi →
          ∀ s t : ℝ, ρ (i + 1) - 0 = s • (v0 - 0) + t • (b - 0) → t ≤ 0),
        ∀ i, i + 1 < k →
        ¬(azim 0 v0 b (ρ i) = Real.pi ∧ azim 0 v0 b (ρ (i + 1)) = 0)
  ) ∧
  -- 71. w4pOZTripleSlice_p35 (LA35:29010; no HOL anchor line in file docstring)
  (∀ {V : Set V3} {E' : Set (Set V3)}
        {fv : Set (V3 × V3)} {P : Set V3} {u v w : V3}
        (hconv : ConvexLocalFan (vPrime_p3 V fv) (ePrime_p3 E' fv) fv)
        (hsub : fv ⊆ dartsOfHyp_p3 E' V) (hparam : faceCycleParam_p35 V E' fv)
        (hfin : fv.Finite)
        (hsub3 : ({u, v, w} : Set V3) ⊆ vPrime_p3 V fv)
        (hplane : ∃ a b c : V3, ¬ Collinear3 a b c ∧
          P = (affineSpan ℝ ({a, b, c} : Set V3) : Set V3))
        (hP : ({(0:V3), u, v, w} : Set V3) ⊆ P)
        (hdisj : (({u, w} : Set V3) ∩
            (affineSpan ℝ ({(0:V3), v} : Set V3) : Set V3)) = ∅)
        (hint : ¬((affineSpan ℝ ({v, (0:V3)} : Set V3) : Set V3) ∩
          ozConv0_p35 ({w, u} : Set V3) = ∅)),
        interiorAngle1 (0:V3) fv v = Real.pi ∧ rhoNode1 fv v ∈ P ∧
        ivsRhoNode1 fv v ∈ P
  )
    ) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s → s.k = 4 → v ∈ MMsV39 s →
      scsGeneric v) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
    ¬Circular (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3) (v w : V3),
    isScsV39 s → BBsV39 s vv → taustarV39 s vv < 0 →
    Lunar v w (Set.range vv)
      (Set.range fun i => {vv i, vv (i + 1)}) → 3 < s.k →
    interiorAngle1 0 (Set.range fun i => (vv i, vv (i + 1))) v <
      Real.pi / 2) ∧
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 2} {scs5M1, scs3M1}) ∧
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 → s = 1 ∨ s = -1 →
      v3 = mkPlanar2 v0 v1 v2 x1 x2 x3 x5 x6 s →
      Coplanar ({v0, v1, v2, v3} : Set V3) ∧
      x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧
      ∃ t : ℝ, 0 < t ∧ t • cross3 (v3 - v0) (v1 - v0) = s • cross3 (v1 - v0) (v2 - v0)) ∧
    (scsArrowV39 {scsStabDiagV39 scs6I1 0 3} {scs4M2}) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), isScsV39 s →
    BBsV39 s vv → taustarV39 s vv < 0 → 3 < s.k →
    solLocal (Set.range fun i => {vv i, vv (i + 1)})
      (Set.range fun i => (vv i, vv (i + 1))) < Real.pi) ∧
    (∀ vv : ℕ → V3,
    ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) ⊆ ballAnnulus →
    Kepler.Packing ({vv 0, vv 1, vv 2, vv 3, vv 4} : Set V3) →
    vv 0 ≠ vv 1 → vv 0 ≠ vv 1 → vv 0 ≠ vv 2 → vv 0 ≠ vv 3 →
    vv 0 ≠ vv 4 → vv 1 ≠ vv 2 → vv 1 ≠ vv 3 → vv 1 ≠ vv 4 →
    vv 2 ≠ vv 3 → vv 2 ≠ vv 4 → vv 3 ≠ vv 4 →
    norm (vv 0 - vv 1) = 2 → norm (vv 1 - vv 2) = 2 → norm (vv 2 - vv 3) = 2 →
    norm (vv 3 - vv 4) = 2 → norm (vv 4 - vv 0) = 2 →
    ∃ i : ℕ, i ∈ Set.Icc (0 : ℕ) 4 ∧
      norm (vv i - vv ((i + 2) % 5)) ≤ 1 + Real.sqrt 5 ∧
      norm (vv i - vv ((i + 3) % 5)) ≤ 1 + Real.sqrt 5) ∧
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 →
      ContinuousAt (fun q => mkPlanar2 v0 v1 q x1 x2 x3 x5 x6 s) v2) ∧
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    ContinuousAt (fun q => mkSimplex1 v0 v1 v2 x1 x2 x3 x4 q x6) x5) ∧
    (∀ (v0 v1 v2 : V3) (x1 x2 x3 x5 x6 s : ℝ),
      0 < x1 → 0 < x2 → 0 < x3 → 0 < x5 → 0 < x6 →
      ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
      x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
      0 < upsX x1 x3 x5 →
      ContinuousAt (fun q => mkPlanar2 v0 v1 v2 x1 x2 q x5 x6 s) x3) ∧
    (∀ (s t : ScsV39), isScsV39 s → transferV39 s t → scsArrowV39 {s} {t}) ∧
    (main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s →
      scsGeneric v →
      3 ≤ dist (v (p1 + 1)) (v (p1 + k - 1)) →
      (∀ i j, scsDiag k i j ∧ psort k (i, j) ≠ psort k (p1 + 1, p1 + k - 1) →
        s.a i j < dist (v i) (v j)) →
      (∀ i j, scsDiag k i j → 4 * h0 < s.b i j) →
      interiorAngle1 0 FF (v p1) < Real.pi →
      (Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
        interiorAngle1 0 FF (v (p1 + k - 1)) < Real.pi) →
      s.a p1 (p1 + k - 1) = 2 → s.b p1 (p1 + k - 1) ≤ 2 * h0 →
      2 ≤ dist (v (p1 + 1)) (v p1) →
      dist (v (p1 + 1)) (v p1) ≤ cstab →
      dist (v p1) (v (p1 + k - 1)) = 2) ∧
    (main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (FF : Set (V3 × V3)) (k p1 : ℕ) (v : ℕ → V3),
      FF = Set.range (fun i => (v i, v (i + 1))) →
      isScsV39 s → k = s.k → 3 < k → v ∈ MMsV39 s → scsBasicV39 s →
      scsGeneric v →
      3 ≤ dist (v (p1 + k - 1)) (v (p1 + 1)) →
      (∀ i j, scsDiag k i j ∧ psort k (i, j) ≠ psort k (p1 + k - 1, p1 + 1) →
        s.a i j < dist (v i) (v j)) →
      (∀ i j, scsDiag k i j → 4 * h0 < s.b i j) →
      interiorAngle1 0 FF (v p1) < Real.pi →
      (Real.pi / 2 < interiorAngle1 0 FF (v p1) ∨
        interiorAngle1 0 FF (v (p1 + 1)) < Real.pi) →
      s.a p1 (p1 + 1) = 2 → s.b p1 (p1 + 1) ≤ 2 * h0 →
      2 ≤ dist (v (p1 + k - 1)) (v p1) →
      dist (v (p1 + k - 1)) (v p1) ≤ cstab →
      dist (v p1) (v (p1 + 1)) = 2) ∧
    (∀ (v0 v1 v2 v3 : V3) (x1 x2 x3 x4 x5 x6 : ℝ),
    0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 → 0 < x5 → 0 < x6 →
    ¬Collinear ℝ ({v0, v1, v2} : Set V3) →
    x1 = dist v1 v0 ^ 2 → x2 = dist v2 v0 ^ 2 → x6 = dist v1 v2 ^ 2 →
    0 < deltaX x1 x2 x3 x4 x5 x6 →
    v3 = mkSimplex1 v0 v1 v2 x1 x2 x3 x4 x5 x6 →
    x3 = dist v3 v0 ^ 2 ∧ x5 = dist v3 v1 ^ 2 ∧ x4 = dist v3 v2 ^ 2 ∧
      0 < ((v1 - v0 : V3) : Fin 3 → ℝ) ⬝ᵥ
        (crossProduct ((v2 - v0 : V3) : Fin 3 → ℝ) ((v3 - v0 : V3) : Fin 3 → ℝ))) ∧
    (∀ (f g : ℝ → ℝ) (f' g' h' x y : ℝ),
    derivedForm True f f' x (Set.univ : Set ℝ) →
    derivedForm True g g' y (Set.univ : Set ℝ) →
    derivedForm True (g ∘ f) h' x (Set.univ : Set ℝ) →
    0 < f' → f x = y → reEqvl h' g') ∧
    (∀ (s : ScsV39) (i j : ℕ) (c : ℝ),
    isScsV39 s → s.a i j ≤ c → c ≤ s.b i j → 3 < s.k →
    ¬(i % s.k = j % s.k) → ¬s.J i j →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k → ¬(c = s.am i j)) →
    (j % s.k = (i + 1) % s.k ∨ (j + 1) % s.k = i % s.k →
      2 < s.a i j ∨ 2 * h0 < s.b i j) →
    scsArrowV39 {s} (setOfList (subdivV39 s i j c))) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), 3 < s.k → isScsV39 s →
    scsGeneric v → v ∈ MMsV39 s →
    3 + {i | i < s.k ∧ scsIsStr s v i}.ncard ≤ s.k) ∧
    (∀ y1 y2 y6 : ℝ,
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      (Set.univ : Set ℝ)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) → (scsM s).ncard ≤ 1 →
    3 < s.k →
    (∀ i, s.a i (i + 1) = 2) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    ∃ i, dist (v i) (v (i + 1)) = 2) ∧
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
      (f : V3 → ℝ → V3) (v w u : V3),
      ConvexLocalFan V E FF →
      Lunar v w V E →
      Deformation f V a b →
      interiorAngle1 0 FF v < Real.pi →
      u ∈ V → u ≠ v → u ≠ w →
      (∀ u' ∈ V, u ≠ u' → ∀ t ∈ Icc a b, f u' t = u') →
      (∀ t ∈ Icc a b, f u t ∈ affineSpan ℝ ({0, v, w, u} : Set V3)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        ConvexLocalFan ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)
          ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
        Lunar v w ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    scsBasicV39 s → 3 < s.k → v ∈ MMsV39 s →
    (∀ i j, scsDiag s.k i j → 4 * h0 < s.b i j) →
    (∀ i j, scsDiag s.k i j → s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) →
    (∀ i, s.b i (i + 1) ≤ cstab) → scsGeneric v) ∧
    (∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    3 < s.k → v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
    s.a (i + 1) (i + 2) = 2 → s.b (i + 1) (i + 2) = 2 * h0 →
    dist (v i) (v (i + 1)) = 2 →
    (∀ i j, scsDiag s.k i j → (s.a i j ≤ cstab ∧ cstab < dist (v i) (v j)) ∧
      4 * h0 < s.b i j) →
    2 < s.b i (i + 1) → s.a (i + 2) (i + 3) < s.b (i + 2) (i + 3) →
    dist (v (i + 1)) (v (i + 2)) = 2) ∧
    (∀ (a b : ℝ) (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
      (f : V3 → ℝ → V3),
      ConvexLocalFan V E FF →
      Generic V E →
      Deformation f V a b →
      (∀ v ∈ V, ∀ t ∈ Icc a b, interiorAngle1 0 FF v = Real.pi →
        interiorAngle1 0 ((fun d => (f d.1 t, f d.2 t)) '' FF) (f v t) ≤ Real.pi) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, -ε < t ∧ t < ε →
        ConvexLocalFan ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)
          ((fun d => (f d.1 t, f d.2 t)) '' FF) ∧
        Generic ((fun v => f v t) '' V)
          ((fun e => (fun v => f v t) '' e) '' E)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), isScsV39 s →
    v ∈ MMsV39 s → s.k = 4 → scsBasicV39 s →
    s.b i (i + 1) ≤ 2 * h0 → s.b (i + 1) (i + 2) ≤ 2 * h0 →
    xrr (norm (v i)) (norm (v (i + 2))) (dist (v i) (v (i + 2))) ≤ 15.53) ∧
    (∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s →
    isScsV39 s' → scsBasicV39 s → scsBasicV39 s' → scsM s = scsM s' →
    s.k = s'.k → v ∈ MMsV39 s → BBsV39 s' v → s.d = s'.d →
    (∀ i, s'.a i (i + 1) = s.a i (i + 1)) →
    (∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j) → v ∈ MMsV39 s') ∧
    (∀ (s : ScsV39) (v : ℕ → V3) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → v ∈ MMsV39 s → (∀ i, s.b i (i + 1) ≤ cstab) →
    Lunar (v i) (v j) (Set.range v) (Set.range fun i => {v i, v (i + 1)}) →
    s.k = 6 ∧ v j = v (i + 3)) ∧
    (∀ (s : ScsV39) (v : ℕ → V3), isScsV39 s →
    v ∈ MMsV39 s → 3 < s.k →
    ¬Coplanar (({0} ∪ Set.range v : Set V3))) ∧
    (∀ (s : ScsV39) (vv ww : ℕ → V3), isScsV39 s →
    vv ∈ BBprime2V39 s → BBsV39 s ww →
    taustarV39 s vv < taustarV39 s ww ∨ BBindexV39 s vv ≤ BBindexV39 s ww) ∧
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s →
    azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
    k = s.k → 3 < k →
    ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) →
    w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3) →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, scsDiag k l i → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1)))) ∧
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l j : ℕ),
    isScsV39 s → w ∈ MMsV39 s →
    azim 0 (w l) (w (l + 1)) (w (l + (s.k - 1))) = Real.pi →
    ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3) →
    w l ∈ affGt {0} ({w (l + 1), w (l + (s.k - 1))} : Set V3) →
    k = s.k → 3 < k →
    (j % k = (l + 1) % k ∨ (j + 1) % k = l % k) →
    s.a j l = dist (w j) (w l) → s.a j l < s.b j l →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) →
    (∀ i, scsDiag k l i → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    s.a l (l + 1) = dist (w l) (w (l + 1)) ∧
      s.a l (l + (k - 1)) = dist (w l) (w (l + (k - 1)))) ∧
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (l : ℕ),
    isScsV39 s → w ∈ MMsV39 s → k = s.k → 3 < k →
    (∀ i, scsDiag k l i → 4 * h0 < s.b l i) → norm (w l) ≠ 2 →
    (∀ i, ¬(i % k = l % k) → s.a l i < dist (w l) (w i)) →
    (∀ i, ¬s.J l i) →
    (∀ (V : Set V3) (E : Set (Set V3)) (v : V3), V = Set.range w →
      E = Set.range (fun i => {w i, w (i + 1)}) → ¬Lunar v (w l) V E) →
    False) ∧
    (∀ (u v p : V3), ¬Collinear ℝ ({0, v, p} : Set V3) →
    ¬Collinear ℝ ({0, u, p} : Set V3) →
    arcV 0 u p + arcV 0 p v < Real.pi →
    ¬(0 ∈ convexHull ℝ ({u, v} : Set V3))) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprime2V39 s ≠ ∅) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → BBprimeV39 s ≠ ∅) ∧
    (∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s →
    isScsV39 s' → scsBasicV39 s → scsBasicV39 s' → s.k = s'.k →
    s.d ≤ s'.d →
    v ∈ MMsV39 s → BBsV39 s' v →
    scsArrowV39 {s} {s'}) ∧
    (∀ s : ScsV39, unadornedV39 s → MMsV39 s = BBprime2V39 s) ∧
    (∀ (s : ScsV39) (vv : ℕ → V3), s ∈ sInitListV39 →
    BBsV39 s vv → taustarV39 s vv < 0 → MMsV39 s ≠ ∅) ∧
    (scsArrowV39 {scs3M1} {scs3T1, scs3T5}) ∧
    ((∀ s ∈ sInitListV39, MMsV39 s = ∅) → JEJTVGB_assume_v39) ∧
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop),
    isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    scsArrowV39 {s} {s', s''}) ∧
    (main_nonlinear_terminal_v11 →
    scsArrowV39 {scs6I1} {scs6T1, scs5M1, scs4M2, scs3M1}) ∧
    (∀ (s : ScsV39) (p q : ℕ) (d' : ℝ) (mkj : Prop)
    (vv : ℕ → V3),
    MMsV39 s vv → s.bm p q < 4 → (s.k = 4 ∨ s.bm p q ≤ cstab) → isScsV39 s →
    d' < 0.9 → scsDiag s.k p q →
    BBsV39 (scsHalfSliceV39 s p q d' mkj)
      (fun i => vv (i % (scsHalfSliceV39 s p q d' mkj).k + p % s.k))) ∧
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    dsvV39 s vv ≤ dsvV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      dsvV39 s'' (fun i => vv (i % s''.k + q % s.k))) ∧
    (∀ (s s' s'' : ScsV39) (p q : ℕ) (d' d'' : ℝ)
    (mkj : Prop) (vv : ℕ → V3),
    scsHalfSliceV39 s p q d' mkj = s' →
    scsHalfSliceV39 s q p d'' mkj = s'' →
    MMsV39 s vv → isScsV39 s → scsDiag s.k p q → isScsSliceV39 s s' s'' p q →
    s.d ≤ d' + d'' →
    taustarV39 s' (fun i => vv (i % s'.k + p % s.k)) +
      taustarV39 s'' (fun i => vv (i % s''.k + q % s.k)) ≤ taustarV39 s vv) ∧
    (∀ (s : ScsV39) (i j : ℕ), isScsV39 s →
    scsBasicV39 s → 3 < s.k → scsDiag s.k i j → s.a i j ≤ cstab →
    isScsV39 (scsStabDiagV39 s i j) ∧ scsBasicV39 (scsStabDiagV39 s i j)) ∧
    (scsArrowV39 {scsStabDiagV39 scs4I3 0 2} {scs4T4}) :=
    ⟨(localconcl_wire_capstone_w1 hmn).1, la35_wire_capstone_w1,
      (localconcl_wire_capstone_w1 hmn).2.1, (localconcl_wire_capstone_w1 hmn).2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.1, (localconcl_wire_capstone_w1 hmn).2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (localconcl_wire_capstone_w1 hmn).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### LV materialization capstones, slots A1+A2 (lane lv12-w1,
2026-11-04, after the leftover-mat-scout workorder): the clean public
top-level LocalAuto36 and LocalAuto38 exits that no e2e root reaches
(scout account, baseline I HEAD 1e139a28: LA36 149 top-level thm exits
= 138 clean + 11 sorried; LA38 110 = 74 clean + 36 sorried; clean-group
closures GROUP_SORRIED = 0, GROUP_FRESH +240 / +212 vs cone, axiom face
standard-three by axprobe sampling) are re-exposed as TWO conjunctions
-- 193 clean exits implemented (131 LA36 + 62 LA38),
19 dropped by the generator under the workorder no-forcing rule
(LA36: 7 generated-lemma (B_SY1_nc2_p36.eq_1, aPro.eq_1, change_type_v2.eq_1, change_type_v3.eq_1, cycRow_p23.eq_1, scsToStableSyD_p36.congr_simp, vecmats_p4.eq_1), 0 universe-poly; LA38: 4 generated-lemma (funlistAV39.eq_1, lnazim.eq_1, rho.eq_1, taum.eq_1), 8 universe-poly); the 47 sorried exits (LA36 11, LA38 36) are EXCLUDED per
the workorder, per-branch exclusion lists at
logs/excl_la36_sorried.txt / excl_la38_sorried.txt (debt owners:
XWITCCN_CASE family to queue 2-12 wave 2, OWZLKVY terminal stubs to
5-M1 terminal11/mnt11, HDPLYGY_CASE_3/CARD_SLICE_EQ to 2-1 GIANT);
LA36's single uncovered orphan (_private...bFlat3_p36.eq_1, a
module-private derived item) is structurally unreachable, recorded not
forced.  Zero new proof obligations, zero new imports; K_SORRIED 134
and K_AXIOM 624 unchanged; the exact kit yield is re-measured at the
orchestrator e2e gate. -/

/-- LA36 materialization capstone (design lane
leftover-mat-scout, implementation lane lv12-w1 slot A, 2026-11-04).
The 131 clean public top-level LA36 exits unreachable from
every e2e root (top-level thm exits minus the sorried half minus generated-lemma exits; closure GROUP_SORRIED 0) are re-exposed as ONE conjunction.
Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LA36 declaration -- the conjunct text is
the declaration's source signature (binders + conclusion, copied
verbatim and mechanically split at the binder/conclusion separator by
the generator gen_items_lv12w1.py); the Lean `#check @name` printer
dump (logs/sigprobe_212.out) is retained as a cross reference; semantic
identity is re-verified by the ⟨...⟩ assembly below (each component
must unify definitionally with its conjunct); the per-conjunct
comments carry each exit's LA36 declaration line and file-local
docstring HOL anchor.  Conjunct order: the clean-seed list order
(probe1.out, alphabetical per module).  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la36_capstone_w1 :
    -- 1. Kepler.Text.EQUALITY_V_SY_TAC_5 (LA36:1785; HOL `EQUALITY_V_SY_TAC_5`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5)
    ,
          V_SY_p4 (cycRow_p23 vv 5) = Set.range vv
    ) ∧
    -- 2. Kepler.Text.EQUALITY_V_SY_TAC_6 (LA36:2119; HOL `EQUALITY_V_SY_TAC_6`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6)
    ,
          V_SY_p4 (cycRow_p23 vv 6) = Set.range vv
    ) ∧
    -- 3. Kepler.Text.EQ_V_SY_TAC_4 (LA36:2088; HOL `EQ_V_SY_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
    ,
          Set.range vv = V_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 4. Kepler.Text.INEQUALITY_A_B_SCS_TAC_3 (LA36:1216; HOL `INEQUALITY_A_B_SCS_TAC_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          change_type_v3 s.a (i, j) ≤ dist (vv i) (vv j) ∧
          dist (vv i) (vv j) ≤ change_type_v3 s.b (i, j)
    ) ∧
    -- 5. Kepler.Text.INEQUALITY_A_B_SCS_TAC_30 (LA36:1208; HOL `INEQUALITY_A_B_SCS_TAC_30`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          change_type_v3 s.a (i, j) ≤ dist (vv i) (vv j) ∧
          dist (vv i) (vv j) ≤ change_type_v3 s.b (i, j)
    ) ∧
    -- 6. Kepler.Text.INEQUALITY_A_B_TAC_4 (LA36:2112; HOL `INEQUALITY_A_B_TAC_4`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 7. Kepler.Text.INEQUALITY_A_B_TAC_40 (LA36:2106; HOL `INEQUALITY_A_B_TAC_40`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 8. Kepler.Text.INEQUALITY_A_B_TAC_5 (LA36:1831; HOL `INEQUALITY_A_B_TAC_5`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 9. Kepler.Text.INEQUALITY_A_B_TAC_50 (LA36:1825; HOL `INEQUALITY_A_B_TAC_50`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 10. Kepler.Text.INEQUALITY_A_B_TAC_6 (LA36:2164; HOL `INEQUALITY_A_B_TAC_6`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 11. Kepler.Text.INEQUALITY_A_B_TAC_60 (LA36:2158; HOL `INEQUALITY_A_B_TAC_60`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 12. Kepler.Text.INEQUALITY_PROOF_TAC4 (LA36:1646; HOL `INEQUALITY_PROOF_TAC4`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 13. Kepler.Text.INEQUALITY_PROOF_TAC40 (LA36:1640; HOL `INEQUALITY_PROOF_TAC40`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 14. Kepler.Text.IN_BALL_ANNULUS_ROW_TAC_4 (LA36:1631; HOL `IN_BALL_ANNULUS_ROW_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
          (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 4),
          cycRow_p23 vv 4 i ∈ ballAnnulus
    ) ∧
    -- 15. Kepler.Text.IN_BALL_ANNULUS_TAC_4 (LA36:2099; HOL `IN_BALL_ANNULUS_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
          (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 4),
          cycRow_p23 vv 4 i ∈ ballAnnulus
    ) ∧
    -- 16. Kepler.Text.IN_BALL_ANNUUS_TAC_5 (LA36:1817; HOL `IN_BALL_ANNUUS_TAC_5`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5)
          (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 5),
          cycRow_p23 vv 5 i ∈ ballAnnulus
    ) ∧
    -- 17. Kepler.Text.IN_BALL_ANNUUS_TAC_6 (LA36:2150; HOL `IN_BALL_ANNUUS_TAC_6`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6)
          (hsub : Set.range vv ⊆ ballAnnulus) (i : Fin 6),
          cycRow_p23 vv 6 i ∈ ballAnnulus
    ) ∧
    -- 18. Kepler.Text.IN_B_SY1_COLLINEAR_CASE_3 (LA36:1487; HOL `IN_B_SY1_COLLINEAR_CASE_3`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (hk : s.k = 3),
          ∀ l ∈ B_SY1_nc2_p36
          (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)),
          ¬Collinear ℝ {0, rowSy_p23 l 0, rowSy_p23 l 1} ∧
          ¬Collinear ℝ {0, rowSy_p23 l 0, rowSy_p23 l 2} ∧
          ¬Collinear ℝ {0, rowSy_p23 l 1, rowSy_p23 l 2}
    ) ∧
    -- 19. Kepler.Text.IN_NOT_EMPTY_B1_SY_3 (LA36:1400; HOL `IN_NOT_EMPTY_B1_SY_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (hk : s.k = 3) (hper : Periodic vv 3)
          (hball : ∀ i : Fin 3, cycRow_p23 vv 3 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 3)),
          BBsV39 s vv
    ) ∧
    -- 20. Kepler.Text.IN_NOT_EMPTY_B1_SY_4 (LA36:1750; HOL `IN_NOT_EMPTY_B1_SY_4`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
          (hk : s.k = 4) (hper : Periodic vv 4)
          (hball : ∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 4))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 4)),
          BBsV39 s vv
    ) ∧
    -- 21. Kepler.Text.IN_NOT_EMPTY_B1_SY_4_3 (LA36:2513; HOL `IN_NOT_EMPTY_B1_SY_4_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
          (hk : s.k = 4) (hper : Periodic vv 4)
          (hball : ∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 4))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 4)),
          BBsV39 s vv
    ) ∧
    -- 22. Kepler.Text.IN_NOT_EMPTY_B1_SY_4_sqrt8 (LA36:2603; HOL `IN_NOT_EMPTY_B1_SY_4_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6))
          (hk : s.k = 4) (hper : Periodic vv 4)
          (hball : ∀ i : Fin 4, cycRow_p23 vv 4 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 4))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 4)),
          BBsV39 s vv
    ) ∧
    -- 23. Kepler.Text.IN_NOT_EMPTY_B1_SY_5 (LA36:1922; HOL `IN_NOT_EMPTY_B1_SY_5`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
          (hk : s.k = 5) (hper : Periodic vv 5)
          (hball : ∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 5))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 5)),
          BBsV39 s vv
    ) ∧
    -- 24. Kepler.Text.IN_NOT_EMPTY_B1_SY_5_pro_cs (LA36:2428; HOL `IN_NOT_EMPTY_B1_SY_5_pro_cs`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6))
          (hk : s.k = 5) (hper : Periodic vv 5)
          (hball : ∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 5))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 5)),
          BBsV39 s vv
    ) ∧
    -- 25. Kepler.Text.IN_NOT_EMPTY_B1_SY_5_sqrt8 (LA36:2338; HOL `IN_NOT_EMPTY_B1_SY_5_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
          (hk : s.k = 5) (hper : Periodic vv 5)
          (hball : ∀ i : Fin 5, cycRow_p23 vv 5 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 5))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 5)),
          BBsV39 s vv
    ) ∧
    -- 26. Kepler.Text.IN_NOT_EMPTY_B1_SY_6 (LA36:2254; HOL `IN_NOT_EMPTY_B1_SY_6`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
          (hk : s.k = 6) (hper : Periodic vv 6)
          (hball : ∀ i : Fin 6, cycRow_p23 vv 6 i ∈ ballAnnulus)
          (hC1 : CONDITION1_SY_p4
            (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
            (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
            (cycRow_p23 vv 6))
          (hC2 : CONDITION2_SY_p4 (cycRow_p23 vv 6)),
          BBsV39 s vv
    ) ∧
    -- 27. Kepler.Text.IN_NOT_EMPTY_CASE_3 (LA36:1225; HOL `IN_NOT_EMPTY_CASE_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 3),
          flattenRow_p23 vv 3 ∈ B_SY1_nc2_p36
          (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 28. Kepler.Text.IN_NOT_EMPTY_CASE_4 (LA36:1651; HOL `IN_NOT_EMPTY_CASE_4`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          flattenRow_p23 vv 4 ∈ B_SY1_p4
          (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 29. Kepler.Text.IN_NOT_EMPTY_CASE_4_3 (LA36:2467; HOL `IN_NOT_EMPTY_CASE_4_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          flattenRow_p23 vv 4 ∈ B_SY1_p4
          (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 30. Kepler.Text.IN_NOT_EMPTY_CASE_4_sqrt8 (LA36:2551; HOL `IN_NOT_EMPTY_CASE_4_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          flattenRow_p23 vv 4 ∈ B_SY1_p4
          (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 31. Kepler.Text.IN_NOT_EMPTY_CASE_5 (LA36:1836; HOL `IN_NOT_EMPTY_CASE_5`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          flattenRow_p23 vv 5 ∈ B_SY1_p4
          (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 32. Kepler.Text.IN_NOT_EMPTY_CASE_5_pro_cs (LA36:2376; HOL `IN_NOT_EMPTY_CASE_5_pro_cs`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          flattenRow_p23 vv 5 ∈ B_SY1_p4
          (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 33. Kepler.Text.IN_NOT_EMPTY_CASE_5_sqrt8 (LA36:2291; HOL `IN_NOT_EMPTY_CASE_5_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          flattenRow_p23 vv 5 ∈ B_SY1_p4
          (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 34. Kepler.Text.IN_NOT_EMPTY_CASE_6 (LA36:2169; HOL `IN_NOT_EMPTY_CASE_6`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 6),
          flattenRow_p23 vv 6 ∈ B_SY1_p4
          (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1))
    ) ∧
    -- 35. Kepler.Text.NOT_COLLINEAR_BBs_CASE_3 (LA36:1467; HOL `NOT_COLLINEAR_BBs_CASE_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (hBB : BBsV39 s vv),
          ¬Collinear ℝ {0, vv 1, vv 2} ∧ ¬Collinear ℝ {0, vv 1, vv 0} ∧
          ¬Collinear ℝ {0, vv 2, vv 0}
    ) ∧
    -- 36. Kepler.Text.NOT_EMPTY_CASE_3 (LA36:1254; HOL `NOT_EMPTY_CASE_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 3),
          B_SY1_nc2_p36
          (fun (i j : Fin 3) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 3) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 37. Kepler.Text.NOT_EMPTY_CASE_4 (LA36:1664; HOL `NOT_EMPTY_CASE_4`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          B_SY1_p4
          (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 38. Kepler.Text.NOT_EMPTY_CASE_4_3 (LA36:2478; HOL `NOT_EMPTY_CASE_4_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          B_SY1_p4
          (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 39. Kepler.Text.NOT_EMPTY_CASE_4_sqrt8 (LA36:2563; HOL `NOT_EMPTY_CASE_4_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          B_SY1_p4
          (fun (i j : Fin 4) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 4) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 40. Kepler.Text.NOT_EMPTY_CASE_5 (LA36:1847; HOL `NOT_EMPTY_CASE_5`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          B_SY1_p4
          (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 41. Kepler.Text.NOT_EMPTY_CASE_5_pro_cs (LA36:2388; HOL `NOT_EMPTY_CASE_5_pro_cs`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          B_SY1_p4
          (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 42. Kepler.Text.NOT_EMPTY_CASE_5_sqrt8 (LA36:2302; HOL `NOT_EMPTY_CASE_5_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          B_SY1_p4
          (fun (i j : Fin 5) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 5) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 43. Kepler.Text.NOT_EMPTY_CASE_6 (LA36:2179; HOL `NOT_EMPTY_CASE_6`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 6),
          B_SY1_p4
          (fun (i j : Fin 6) => change_type_v3 s.a ((i : ℕ) + 1, (j : ℕ) + 1))
          (fun (i j : Fin 6) => change_type_v3 s.b ((i : ℕ) + 1, (j : ℕ) + 1)) ≠ ∅
    ) ∧
    -- 44. Kepler.Text.PERIODIC_PROPERTY_p36 (LA36:132; HOL `PERIODIC_PROPERTY`)
    (∀ {vv : ℕ → V3} {k : ℕ} (_hk : k ≠ 0)
          (hper : Periodic vv k) (i : ℕ),
          vv (i % k) = vv i
    ) ∧
    -- 45. Kepler.Text.POINT_IN_BBS_IS_NOT_0_3 (LA36:1460; HOL `POINT_IN_BBS_IS_NOT_0_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
    ,
          ¬(vv 1 = 0) ∧ ¬(vv 2 = 0) ∧ ¬(vv 0 = 0)
    ) ∧
    -- 46. Kepler.Text.PROOF_E_EQ_IMAGE_4 (LA36:1611; HOL `PROOF_E_EQ_IMAGE_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4) (x : Set V3)
          (hx : x ∈ E_SY_p4 (cycRow_p23 vv 4)),
          x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})
    ) ∧
    -- 47. Kepler.Text.PROOF_E_EQ_TAC_4 (LA36:1745; HOL `PROOF_E_EQ_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4) (i : ℕ)
    ,
          {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 48. Kepler.Text.PROOF_E_EQ_TAC_5 (LA36:1910; HOL `PROOF_E_EQ_TAC_5`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5) (i : ℕ)
    ,
          {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 5)
    ) ∧
    -- 49. Kepler.Text.PROOF_E_EQ_TAC_6 (LA36:2242; HOL `PROOF_E_EQ_TAC_6`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6) (i : ℕ)
    ,
          {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 6)
    ) ∧
    -- 50. Kepler.Text.PROVE_EQ_V_SY_TAC_4 (LA36:1600; HOL `PROVE_EQ_V_SY_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
    ,
          Set.range vv = V_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 51. Kepler.Text.PROVE_E_SY_EQ_5_TAC (LA36:1795; HOL `PROVE_E_SY_EQ_5_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5)
    ,
          E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)})
    ) ∧
    -- 52. Kepler.Text.PROVE_E_SY_EQ_6_TAC (LA36:2129; HOL `PROVE_E_SY_EQ_6_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6)
    ,
          E_SY_p4 (cycRow_p23 vv 6) = Set.range (fun i : ℕ => {vv i, vv (i + 1)})
    ) ∧
    -- 53. Kepler.Text.PROVE_E_SY_EQ_IMAGE_VV_4 (LA36:1737; HOL `PROVE_E_SY_EQ_IMAGE_VV_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4) (x : Set V3)
          (hx : x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})),
          x ∈ E_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 54. Kepler.Text.PROVE_E_SY_EQ_IMAGE_VV_5 (LA36:1915; HOL `PROVE_E_SY_EQ_IMAGE_VV_5`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5) (x : Set V3)
          (hx : x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})),
          x ∈ E_SY_p4 (cycRow_p23 vv 5)
    ) ∧
    -- 55. Kepler.Text.PROVE_E_SY_EQ_IMAGE_VV_6 (LA36:2247; HOL `PROVE_E_SY_EQ_IMAGE_VV_6`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6) (x : Set V3)
          (hx : x ∈ Set.range (fun i : ℕ => {vv i, vv (i + 1)})),
          x ∈ E_SY_p4 (cycRow_p23 vv 6)
    ) ∧
    -- 56. Kepler.Text.PROVE_E_SY_EQ_INV_5_TAC (LA36:1801; HOL `PROVE_E_SY_EQ_INV_5_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5)
    ,
          Set.range (fun i : ℕ => {vv i, vv (i + 1)}) = E_SY_p4 (cycRow_p23 vv 5)
    ) ∧
    -- 57. Kepler.Text.PROVE_E_SY_EQ_INV_6_TAC (LA36:2134; HOL `PROVE_E_SY_EQ_INV_6_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6)
    ,
          Set.range (fun i : ℕ => {vv i, vv (i + 1)}) = E_SY_p4 (cycRow_p23 vv 6)
    ) ∧
    -- 58. Kepler.Text.PROVE_E_SY_EQ_MOD_TAC_4 (LA36:1731; HOL `PROVE_E_SY_EQ_MOD_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4) (i : ℕ)
    ,
          {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 59. Kepler.Text.PROVE_E_SY_EQ_MOD_TAC_5 (LA36:1904; HOL `PROVE_E_SY_EQ_MOD_TAC_5`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5) (i : ℕ)
    ,
          {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 5)
    ) ∧
    -- 60. Kepler.Text.PROVE_E_SY_EQ_MOD_TAC_6 (LA36:2236; HOL `PROVE_E_SY_EQ_MOD_TAC_6`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6) (i : ℕ)
    ,
          {vv i, vv (i + 1)} ∈ E_SY_p4 (cycRow_p23 vv 6)
    ) ∧
    -- 61. Kepler.Text.PROVE_E_SY_EQ_TAC (LA36:1594; HOL `PROVE_E_SY_EQ_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
    ,
          E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)})
    ) ∧
    -- 62. Kepler.Text.PROVE_E_SY_INV_TAC_4 (LA36:2094; HOL `PROVE_E_SY_INV_TAC_4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
    ,
          Set.range (fun i : ℕ => {vv i, vv (i + 1)}) = E_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 63. Kepler.Text.PROVE_F_SY_EQ_TAC (LA36:1606; HOL `PROVE_F_SY_EQ_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
    ,
          F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 64. Kepler.Text.PROVE_INEQUALITY_TAC_3 (LA36:1287; HOL `PROVE_INEQUALITY_TAC_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 65. Kepler.Text.PROVE_INEQUALITY_TAC_30 (LA36:1281; HOL `PROVE_INEQUALITY_TAC_30`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 66. Kepler.Text.PROVE_INEQUALITY_TAC_4 (LA36:1718; HOL `PROVE_INEQUALITY_TAC_4`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 67. Kepler.Text.PROVE_INEQUALITY_TAC_40 (LA36:1712; HOL `PROVE_INEQUALITY_TAC_40`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 68. Kepler.Text.PROVE_INEQUALITY_TAC_5 (LA36:1893; HOL `PROVE_INEQUALITY_TAC_5`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 69. Kepler.Text.PROVE_INEQUALITY_TAC_50 (LA36:1887; HOL `PROVE_INEQUALITY_TAC_50`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 70. Kepler.Text.PROVE_INEQUALITY_TAC_6 (LA36:2225; HOL `PROVE_INEQUALITY_TAC_6`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 71. Kepler.Text.PROVE_INEQUALITY_TAC_60 (LA36:2219; HOL `PROVE_INEQUALITY_TAC_60`)
    (∀ (s : ScsV39) (vv : ℕ → V3) (hBB : BBsV39 s vv)
          (i j : ℕ),
          s.a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ s.b i j
    ) ∧
    -- 72. Kepler.Text.PROVE_V_SY_EQ_5_TAC (LA36:1790; HOL `PROVE_V_SY_EQ_5_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5)
    ,
          V_SY_p4 (cycRow_p23 vv 5) = Set.range vv
    ) ∧
    -- 73. Kepler.Text.PROVE_V_SY_EQ_6_TAC (LA36:2124; HOL `PROVE_V_SY_EQ_6_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6)
    ,
          V_SY_p4 (cycRow_p23 vv 6) = Set.range vv
    ) ∧
    -- 74. Kepler.Text.PROVE_V_SY_EQ_TAC (LA36:1588; HOL `PROVE_V_SY_EQ_TAC`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4)
    ,
          V_SY_p4 (cycRow_p23 vv 4) = Set.range vv
    ) ∧
    -- 75. Kepler.Text.ROW_IN_BALL_ANNULUS_3 (LA36:1202; HOL `ROW_IN_BALL_ANNULUS_3`)
    (∀ (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
          (th : ℕ),
          vv th ∈ ballAnnulus
    ) ∧
    -- 76. Kepler.Text.SCS_3_IS_TRI_STABLE (LA36:1184; no HOL anchor line in file docstring)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)),
          triStable_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 77. Kepler.Text.SCS_4_3_IS_TRI_STABLE (LA36:2010; HOL `SCS_4_3_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 78. Kepler.Text.SCS_4_IS_TRI_STABLE (LA36:1962; HOL `SCS_4_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 79. Kepler.Text.SCS_4_sqrt8_IS_TRI_STABLE (LA36:2043; HOL `SCS_4_sqrt8_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 80. Kepler.Text.SCS_5_IS_TRI_STABLE (LA36:1978; HOL `SCS_5_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 81. Kepler.Text.SCS_5_pro_cs_IS_TRI_STABLE (LA36:2063; HOL `SCS_5_pro_cs_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 82. Kepler.Text.SCS_5_sqrt8_IS_TRI_STABLE (LA36:2026; HOL `SCS_5_sqrt8_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 83. Kepler.Text.SCS_6_IS_TRI_STABLE (LA36:1994; HOL `SCS_6_IS_TRI_STABLE`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6)),
          stableSystem_p23 s.k 0 (Set.Iic (s.k - 1))
          (fun i j => change_type_v3 s.a (i, j)) (fun i j => change_type_v3 s.b (i, j))
          (change_type_v2 s.J s.k) (fun i => (1 + i) % s.k)
    ) ∧
    -- 84. Kepler.Text.SCS_A_B__EQ_MOD_3 (LA36:1267; HOL `SCS_A_B__EQ_MOD_3`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 3) (j % 3) ∧ s.b i j = s.b (i % 3) (j % 3)
    ) ∧
    -- 85. Kepler.Text.SCS_A_B__EQ_MOD_4 (LA36:1704; HOL `SCS_A_B__EQ_MOD_4`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 4) (j % 4) ∧ s.b i j = s.b (i % 4) (j % 4)
    ) ∧
    -- 86. Kepler.Text.SCS_A_B__EQ_MOD_4_3 (LA36:2505; HOL `SCS_A_B__EQ_MOD_4_3`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 4) (j % 4) ∧ s.b i j = s.b (i % 4) (j % 4)
    ) ∧
    -- 87. Kepler.Text.SCS_A_B__EQ_MOD_4_sqrt8 (LA36:2592; HOL `SCS_A_B__EQ_MOD_4_sqrt8`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 4) (j % 4) ∧ s.b i j = s.b (i % 4) (j % 4)
    ) ∧
    -- 88. Kepler.Text.SCS_A_B__EQ_MOD_5 (LA36:1879; HOL `SCS_A_B__EQ_MOD_5`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 5) (j % 5) ∧ s.b i j = s.b (i % 5) (j % 5)
    ) ∧
    -- 89. Kepler.Text.SCS_A_B__EQ_MOD_5_pro_cs (LA36:2417; HOL `SCS_A_B__EQ_MOD_5_pro_cs`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 5) (j % 5) ∧ s.b i j = s.b (i % 5) (j % 5)
    ) ∧
    -- 90. Kepler.Text.SCS_A_B__EQ_MOD_5_sqrt8 (LA36:2329; HOL `SCS_A_B__EQ_MOD_5_sqrt8`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 5) (j % 5) ∧ s.b i j = s.b (i % 5) (j % 5)
    ) ∧
    -- 91. Kepler.Text.SCS_A_B__EQ_MOD_6 (LA36:2211; HOL `SCS_A_B__EQ_MOD_6`)
    (∀ (s : ScsV39)
          (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
          (i j : ℕ),
          s.a i j = s.a (i % 6) (j % 6) ∧ s.b i j = s.b (i % 6) (j % 6)
    ) ∧
    -- 92. Kepler.Text.TAUSTAR_EQ_TAU_STAR_3 (LA36:1559; HOL `TAUSTAR_EQ_TAU_STAR_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (hs : s = mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6))
          (hBB : BBsV39 s vv),
          taustarV39 s vv = tau3 (vv 1) (vv 2) (vv 0)
    ) ∧
    -- 93. Kepler.Text.TAUSTAR_EQ_TAU_STAR_4 (LA36:1687; HOL `TAUSTAR_EQ_TAU_STAR_4`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 4 3)
          (hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 4 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 94. Kepler.Text.TAUSTAR_EQ_TAU_STAR_4_3 (LA36:2493; HOL `TAUSTAR_EQ_TAU_STAR_4_3`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 4 3)
          (hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 4 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 95. Kepler.Text.TAUSTAR_EQ_TAU_STAR_4_sqrt8 (LA36:2579; HOL `TAUSTAR_EQ_TAU_STAR_4_sqrt8`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 4 3)
          (hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 4 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 96. Kepler.Text.TAUSTAR_EQ_TAU_STAR_5 (LA36:1862; HOL `TAUSTAR_EQ_TAU_STAR_5`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 5 3)
          (hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 5 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 97. Kepler.Text.TAUSTAR_EQ_TAU_STAR_5_pro_cs (LA36:2404; HOL `TAUSTAR_EQ_TAU_STAR_5_pro_cs`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 5 3)
          (hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 5 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 98. Kepler.Text.TAUSTAR_EQ_TAU_STAR_5_sqrt8 (LA36:2317; HOL `TAUSTAR_EQ_TAU_STAR_5_sqrt8`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 5 3)
          (hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 5 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 99. Kepler.Text.TAUSTAR_EQ_TAU_STAR_6 (LA36:2194; HOL `TAUSTAR_EQ_TAU_STAR_6`)
    (∀ (s : ScsV39) (s1 : StableSyP23) (vv : ℕ → V3)
          (l : FinVec 6 3)
          (hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 6)
          (hsS : isScsV39 s) (hs1 : s1 = scsToStableSyD_p36 s hsS (by omega)) (hl : flattenRow_p23 vv 6 = l),
          taustarV39 s vv = tauStar_p23 s1 l
    ) ∧
    -- 100. Kepler.Text.TRI_STABLE_K_EQ_3 (LA36:1454; HOL `TRI_STABLE_K_EQ_3`)
    (∀ {k : ℕ} {a b : ℕ → ℕ → ℝ} {J : Set (Set ℕ)}
          (ht : triStable_p23 k 0 (Set.Iic (k - 1)) a b J (fun i => (1 + i) % k)),
          k = 3 ∧ 2 < k
    ) ∧
    -- 101. Kepler.Text.VECTOR_3_3 (LA36:172; HOL `VECTOR_3_3`)
    (∀ (vv : ℕ → V3)
    ,
          cycRow_p23 vv 3 0 = vv 1 ∧ cycRow_p23 vv 3 1 = vv 2 ∧ cycRow_p23 vv 3 2 = vv 0
    ) ∧
    -- 102. Kepler.Text.VECTOR_3_4 (LA36:177; HOL `VECTOR_3_4`)
    (∀ (vv : ℕ → V3)
    ,
          cycRow_p23 vv 4 0 = vv 1 ∧ cycRow_p23 vv 4 1 = vv 2 ∧ cycRow_p23 vv 4 2 = vv 3 ∧
          cycRow_p23 vv 4 3 = vv 0
    ) ∧
    -- 103. Kepler.Text.VECTOR_3_5 (LA36:183; HOL `VECTOR_3_5`)
    (∀ (vv : ℕ → V3)
    ,
          cycRow_p23 vv 5 0 = vv 1 ∧ cycRow_p23 vv 5 1 = vv 2 ∧ cycRow_p23 vv 5 2 = vv 3 ∧
          cycRow_p23 vv 5 3 = vv 4 ∧ cycRow_p23 vv 5 4 = vv 0
    ) ∧
    -- 104. Kepler.Text.VECTOR_3_6 (LA36:189; HOL `VECTOR_3_6`)
    (∀ (vv : ℕ → V3)
    ,
          cycRow_p23 vv 6 0 = vv 1 ∧ cycRow_p23 vv 6 1 = vv 2 ∧ cycRow_p23 vv 6 2 = vv 3 ∧
          cycRow_p23 vv 6 3 = vv 4 ∧ cycRow_p23 vv 6 4 = vv 5 ∧ cycRow_p23 vv 6 5 = vv 0
    ) ∧
    -- 105. Kepler.Text.VV_IN_BALL_ANNULUS_TAC_3 (LA36:1275; HOL `VV_IN_BALL_ANNULUS_TAC_3`)
    (∀ (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
          (i : ℕ),
          vv i ∈ ballAnnulus
    ) ∧
    -- 106. Kepler.Text.VV_IN_BALL_ANNULUS_TAC_4 (LA36:1699; HOL `VV_IN_BALL_ANNULUS_TAC_4`)
    (∀ (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
          (i : ℕ),
          vv i ∈ ballAnnulus
    ) ∧
    -- 107. Kepler.Text.VV_IN_BALL_ANNULUS_TAC_5 (LA36:1874; HOL `VV_IN_BALL_ANNULUS_TAC_5`)
    (∀ (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
          (i : ℕ),
          vv i ∈ ballAnnulus
    ) ∧
    -- 108. Kepler.Text.VV_IN_BALL_ANNULUS_TAC_6 (LA36:2206; HOL `VV_IN_BALL_ANNULUS_TAC_6`)
    (∀ (vv : ℕ → V3) (hsub : Set.range vv ⊆ ballAnnulus)
          (i : ℕ),
          vv i ∈ ballAnnulus
    ) ∧
    -- 109. Kepler.Text.V_E_FF_CASE_4 (LA36:1619; HOL `V_E_FF_CASE_4`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 110. Kepler.Text.V_E_FF_CASE_4_3 (LA36:2456; HOL `V_E_FF_CASE_4_3`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 111. Kepler.Text.V_E_FF_CASE_4_sqrt8 (LA36:2539; HOL `V_E_FF_CASE_4_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 4 0.477 (aPro 4 (2 * h0) 2 (Real.sqrt 8))
            (aPro 4 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 4),
          V_SY_p4 (cycRow_p23 vv 4) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 4) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 112. Kepler.Text.V_E_FF_CASE_5 (LA36:1806; HOL `V_E_FF_CASE_5`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 113. Kepler.Text.V_E_FF_CASE_5_pro_cs (LA36:2364; HOL `V_E_FF_CASE_5_pro_cs`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 5 0.616 (aPro 5 (2 * h0) 2 (2 * h0))
            (aPro 5 (Real.sqrt 8) (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 114. Kepler.Text.V_E_FF_CASE_5_sqrt8 (LA36:2280; HOL `V_E_FF_CASE_5_sqrt8`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 5),
          V_SY_p4 (cycRow_p23 vv 5) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 5) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 115. Kepler.Text.V_E_FF_CASE_6 (LA36:2139; HOL `V_E_FF_CASE_6`)
    (∀ (s : ScsV39) (vv : ℕ → V3)
          (_hs : s = mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6))
          (hBB : BBsV39 s vv) (hk : s.k = 6),
          V_SY_p4 (cycRow_p23 vv 6) = Set.range vv ∧
          E_SY_p4 (cycRow_p23 vv 6) = Set.range (fun i : ℕ => {vv i, vv (i + 1)}) ∧
          F_SY_p4 (cycRow_p23 vv 6) = Set.range (fun i : ℕ => (vv i, vv (i + 1)))
    ) ∧
    -- 116. Kepler.Text.V_SY_EQ_IMAGE_VV_TAC4 (LA36:1724; HOL `V_SY_EQ_IMAGE_VV_TAC4`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 4) (x : V3)
          (hx : x ∈ Set.range vv),
          x ∈ V_SY_p4 (cycRow_p23 vv 4)
    ) ∧
    -- 117. Kepler.Text.V_SY_EQ_IMAGE_VV_TAC5 (LA36:1898; HOL `V_SY_EQ_IMAGE_VV_TAC5`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 5) (x : V3)
          (hx : x ∈ Set.range vv),
          x ∈ V_SY_p4 (cycRow_p23 vv 5)
    ) ∧
    -- 118. Kepler.Text.V_SY_EQ_IMAGE_VV_TAC6 (LA36:2230; HOL `V_SY_EQ_IMAGE_VV_TAC6`)
    (∀ (vv : ℕ → V3) (hper : Periodic vv 6) (x : V3)
          (hx : x ∈ Set.range vv),
          x ∈ V_SY_p4 (cycRow_p23 vv 6)
    ) ∧
    -- 119. Kepler.Text.aPro_mod_p36 (LA36:166; no HOL anchor line in file docstring)
    (∀ (k : ℕ) (p a1 a2 : ℝ) (i j : ℕ)
    ,
          aPro k p a1 a2 i j = aPro k p a1 a2 (i % k) (j % k)
    ) ∧
    -- 120. Kepler.Text.aPro_symm_p36 (LA36:372; no HOL anchor line in file docstring)
    (∀ {k : ℕ} {p a1 a2 : ℝ} {i j : ℕ}
    ,
          aPro k p a1 a2 i j = aPro k p a1 a2 j i
    ) ∧
    -- 121. Kepler.Text.change_type_v2_eq (LA36:138; no HOL anchor line in file docstring)
    (∀ {s : ScsV39} (hk : 0 < s.k) (hJp : Periodic2 s.J s.k)
    ,
          change_type_v2 s.J s.k = scsJSet_p23 s
    ) ∧
    -- 122. Kepler.Text.change_type_v2_mkUnadorned_p36 (LA36:402; no HOL anchor line in file docstring)
    (∀ {k : ℕ} (d : ℝ) (a b : ℕ → ℕ → ℝ)
    ,
          change_type_v2 (mkUnadornedV39 k d a b).J k = ∅
    ) ∧
    -- 123. Kepler.Text.csAdj_mod_p36 (LA36:161; no HOL anchor line in file docstring)
    (∀ (k : ℕ) (a1 a2 : ℝ) (i j : ℕ)
    ,
          csAdj k a1 a2 i j = csAdj k a1 a2 (i % k) (j % k)
    ) ∧
    -- 124. Kepler.Text.csAdj_symm_p36 (LA36:354; no HOL anchor line in file docstring)
    (∀ {k : ℕ} {a1 a2 : ℝ} {i j : ℕ}
    ,
          csAdj k a1 a2 i j = csAdj k a1 a2 j i
    ) ∧
    -- 125. Kepler.Text.scsJSet_mkUnadorned_p36 (LA36:410; no HOL anchor line in file docstring)
    (∀ {k : ℕ} (d : ℝ) (a b : ℕ → ℕ → ℝ)
    ,
          scsJSet_p23 (mkUnadornedV39 k d a b) = ∅
    ) ∧
    -- 126. Kepler.Text.stable_sy_explicit (LA36:197; HOL `stable_sy_explicit`)
    (∀ {k : ℕ} {I : Set ℕ} {a b : ℕ → ℕ → ℝ}
          {J : Set (Set ℕ)} {f : ℕ → ℕ} (hs : stableSystem_p23 k 0 I a b J f),
          (StableSyP23.k ⟨k, 0, I, a, b, J, f, hs⟩ : ℕ) = k ∧
          (StableSyP23.d ⟨k, 0, I, a, b, J, f, hs⟩ : ℝ) = 0 ∧
          (StableSyP23.I ⟨k, 0, I, a, b, J, f, hs⟩ : Set ℕ) = I ∧
          (StableSyP23.a ⟨k, 0, I, a, b, J, f, hs⟩) = a ∧
          (StableSyP23.b ⟨k, 0, I, a, b, J, f, hs⟩) = b ∧
          (StableSyP23.J ⟨k, 0, I, a, b, J, f, hs⟩ : Set (Set ℕ)) = J ∧
          (StableSyP23.f ⟨k, 0, I, a, b, J, f, hs⟩) = f
    ) ∧
    -- 127. Kepler.Text.succModIter_p36 (LA36:296; no HOL anchor line in file docstring)
    (∀ (k : ℕ) (hk : 0 < k) {j : ℕ} (hj : j < k) (n : ℕ)
    ,
          (fun i => (1 + i) % k)^[n] j = (j + n) % k
    ) ∧
    -- 128. Kepler.Text.succModIter_pos_p36 (LA36:306; no HOL anchor line in file docstring)
    (∀ (k : ℕ) (hk : 0 < k) (j n : ℕ) (hn : 0 < n)
    ,
          (fun i => (1 + i) % k)^[n] j = (j + n) % k
    ) ∧
    -- 129. Kepler.Text.succ_mod_ne_p36 (LA36:286; no HOL anchor line in file docstring)
    (∀ {k : ℕ} (hk : 1 < k) (n : ℕ)
    ,
          n % k ≠ (n + 1) % k
    ) ∧
    -- 130. Kepler.Text.torsor_succ_mod_p36 (LA36:318; no HOL anchor line in file docstring)
    (∀ {k : ℕ} (hk : 0 < k)
    ,
          torsor_p23 (Set.Iic (k - 1)) k (fun i => (1 + i) % k)
    ) ∧
    -- 131. Kepler.Text.vecmatsV3_flattenRow_p36 (LA36:454; no HOL anchor line in file docstring)
    (∀ {k : ℕ} (vv : ℕ → V3)
    ,
          vecmatsV3_p4 (flattenRow_p23 vv k) = cycRow_p23 vv k
    ) :=
    ⟨Kepler.Text.EQUALITY_V_SY_TAC_5, Kepler.Text.EQUALITY_V_SY_TAC_6, Kepler.Text.EQ_V_SY_TAC_4,
      Kepler.Text.INEQUALITY_A_B_SCS_TAC_3, Kepler.Text.INEQUALITY_A_B_SCS_TAC_30,
      Kepler.Text.INEQUALITY_A_B_TAC_4, Kepler.Text.INEQUALITY_A_B_TAC_40,
      Kepler.Text.INEQUALITY_A_B_TAC_5, Kepler.Text.INEQUALITY_A_B_TAC_50,
      Kepler.Text.INEQUALITY_A_B_TAC_6, Kepler.Text.INEQUALITY_A_B_TAC_60,
      Kepler.Text.INEQUALITY_PROOF_TAC4, Kepler.Text.INEQUALITY_PROOF_TAC40,
      Kepler.Text.IN_BALL_ANNULUS_ROW_TAC_4, Kepler.Text.IN_BALL_ANNULUS_TAC_4,
      Kepler.Text.IN_BALL_ANNUUS_TAC_5, Kepler.Text.IN_BALL_ANNUUS_TAC_6,
      Kepler.Text.IN_B_SY1_COLLINEAR_CASE_3, Kepler.Text.IN_NOT_EMPTY_B1_SY_3,
      Kepler.Text.IN_NOT_EMPTY_B1_SY_4, Kepler.Text.IN_NOT_EMPTY_B1_SY_4_3,
      Kepler.Text.IN_NOT_EMPTY_B1_SY_4_sqrt8, Kepler.Text.IN_NOT_EMPTY_B1_SY_5,
      Kepler.Text.IN_NOT_EMPTY_B1_SY_5_pro_cs, Kepler.Text.IN_NOT_EMPTY_B1_SY_5_sqrt8,
      Kepler.Text.IN_NOT_EMPTY_B1_SY_6, Kepler.Text.IN_NOT_EMPTY_CASE_3,
      Kepler.Text.IN_NOT_EMPTY_CASE_4, Kepler.Text.IN_NOT_EMPTY_CASE_4_3,
      Kepler.Text.IN_NOT_EMPTY_CASE_4_sqrt8, Kepler.Text.IN_NOT_EMPTY_CASE_5,
      Kepler.Text.IN_NOT_EMPTY_CASE_5_pro_cs, Kepler.Text.IN_NOT_EMPTY_CASE_5_sqrt8,
      Kepler.Text.IN_NOT_EMPTY_CASE_6, Kepler.Text.NOT_COLLINEAR_BBs_CASE_3,
      Kepler.Text.NOT_EMPTY_CASE_3, Kepler.Text.NOT_EMPTY_CASE_4, Kepler.Text.NOT_EMPTY_CASE_4_3,
      Kepler.Text.NOT_EMPTY_CASE_4_sqrt8, Kepler.Text.NOT_EMPTY_CASE_5,
      Kepler.Text.NOT_EMPTY_CASE_5_pro_cs, Kepler.Text.NOT_EMPTY_CASE_5_sqrt8,
      Kepler.Text.NOT_EMPTY_CASE_6, Kepler.Text.PERIODIC_PROPERTY_p36,
      Kepler.Text.POINT_IN_BBS_IS_NOT_0_3, Kepler.Text.PROOF_E_EQ_IMAGE_4,
      Kepler.Text.PROOF_E_EQ_TAC_4, Kepler.Text.PROOF_E_EQ_TAC_5, Kepler.Text.PROOF_E_EQ_TAC_6,
      Kepler.Text.PROVE_EQ_V_SY_TAC_4, Kepler.Text.PROVE_E_SY_EQ_5_TAC,
      Kepler.Text.PROVE_E_SY_EQ_6_TAC, Kepler.Text.PROVE_E_SY_EQ_IMAGE_VV_4,
      Kepler.Text.PROVE_E_SY_EQ_IMAGE_VV_5, Kepler.Text.PROVE_E_SY_EQ_IMAGE_VV_6,
      Kepler.Text.PROVE_E_SY_EQ_INV_5_TAC, Kepler.Text.PROVE_E_SY_EQ_INV_6_TAC,
      Kepler.Text.PROVE_E_SY_EQ_MOD_TAC_4, Kepler.Text.PROVE_E_SY_EQ_MOD_TAC_5,
      Kepler.Text.PROVE_E_SY_EQ_MOD_TAC_6, Kepler.Text.PROVE_E_SY_EQ_TAC,
      Kepler.Text.PROVE_E_SY_INV_TAC_4, Kepler.Text.PROVE_F_SY_EQ_TAC,
      Kepler.Text.PROVE_INEQUALITY_TAC_3, Kepler.Text.PROVE_INEQUALITY_TAC_30,
      Kepler.Text.PROVE_INEQUALITY_TAC_4, Kepler.Text.PROVE_INEQUALITY_TAC_40,
      Kepler.Text.PROVE_INEQUALITY_TAC_5, Kepler.Text.PROVE_INEQUALITY_TAC_50,
      Kepler.Text.PROVE_INEQUALITY_TAC_6, Kepler.Text.PROVE_INEQUALITY_TAC_60,
      Kepler.Text.PROVE_V_SY_EQ_5_TAC, Kepler.Text.PROVE_V_SY_EQ_6_TAC,
      Kepler.Text.PROVE_V_SY_EQ_TAC, Kepler.Text.ROW_IN_BALL_ANNULUS_3,
      Kepler.Text.SCS_3_IS_TRI_STABLE, Kepler.Text.SCS_4_3_IS_TRI_STABLE,
      Kepler.Text.SCS_4_IS_TRI_STABLE, Kepler.Text.SCS_4_sqrt8_IS_TRI_STABLE,
      Kepler.Text.SCS_5_IS_TRI_STABLE, Kepler.Text.SCS_5_pro_cs_IS_TRI_STABLE,
      Kepler.Text.SCS_5_sqrt8_IS_TRI_STABLE, Kepler.Text.SCS_6_IS_TRI_STABLE,
      Kepler.Text.SCS_A_B__EQ_MOD_3, Kepler.Text.SCS_A_B__EQ_MOD_4,
      Kepler.Text.SCS_A_B__EQ_MOD_4_3, Kepler.Text.SCS_A_B__EQ_MOD_4_sqrt8,
      Kepler.Text.SCS_A_B__EQ_MOD_5, Kepler.Text.SCS_A_B__EQ_MOD_5_pro_cs,
      Kepler.Text.SCS_A_B__EQ_MOD_5_sqrt8, Kepler.Text.SCS_A_B__EQ_MOD_6,
      Kepler.Text.TAUSTAR_EQ_TAU_STAR_3, Kepler.Text.TAUSTAR_EQ_TAU_STAR_4,
      Kepler.Text.TAUSTAR_EQ_TAU_STAR_4_3, Kepler.Text.TAUSTAR_EQ_TAU_STAR_4_sqrt8,
      Kepler.Text.TAUSTAR_EQ_TAU_STAR_5, Kepler.Text.TAUSTAR_EQ_TAU_STAR_5_pro_cs,
      Kepler.Text.TAUSTAR_EQ_TAU_STAR_5_sqrt8, Kepler.Text.TAUSTAR_EQ_TAU_STAR_6,
      Kepler.Text.TRI_STABLE_K_EQ_3, Kepler.Text.VECTOR_3_3, Kepler.Text.VECTOR_3_4,
      Kepler.Text.VECTOR_3_5, Kepler.Text.VECTOR_3_6, Kepler.Text.VV_IN_BALL_ANNULUS_TAC_3,
      Kepler.Text.VV_IN_BALL_ANNULUS_TAC_4, Kepler.Text.VV_IN_BALL_ANNULUS_TAC_5,
      Kepler.Text.VV_IN_BALL_ANNULUS_TAC_6, Kepler.Text.V_E_FF_CASE_4,
      Kepler.Text.V_E_FF_CASE_4_3, Kepler.Text.V_E_FF_CASE_4_sqrt8, Kepler.Text.V_E_FF_CASE_5,
      Kepler.Text.V_E_FF_CASE_5_pro_cs, Kepler.Text.V_E_FF_CASE_5_sqrt8,
      Kepler.Text.V_E_FF_CASE_6, Kepler.Text.V_SY_EQ_IMAGE_VV_TAC4,
      Kepler.Text.V_SY_EQ_IMAGE_VV_TAC5, Kepler.Text.V_SY_EQ_IMAGE_VV_TAC6,
      Kepler.Text.aPro_mod_p36, Kepler.Text.aPro_symm_p36, Kepler.Text.change_type_v2_eq,
      Kepler.Text.change_type_v2_mkUnadorned_p36, Kepler.Text.csAdj_mod_p36,
      Kepler.Text.csAdj_symm_p36, Kepler.Text.scsJSet_mkUnadorned_p36,
      Kepler.Text.stable_sy_explicit, Kepler.Text.succModIter_p36,
      Kepler.Text.succModIter_pos_p36, Kepler.Text.succ_mod_ne_p36,
      Kepler.Text.torsor_succ_mod_p36, Kepler.Text.vecmatsV3_flattenRow_p36⟩

#print axioms la36_capstone_w1

/-- LA38 materialization capstone (design lane
leftover-mat-scout, implementation lane lv12-w1 slot A, 2026-11-04).
The 62 clean public top-level LA38 exits unreachable from
every e2e root (top-level thm exits minus the sorried half minus generated-lemma exits; closure GROUP_SORRIED 0) are re-exposed as ONE conjunction.
Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LA38 declaration -- the conjunct text is
the declaration's source signature (binders + conclusion, copied
verbatim and mechanically split at the binder/conclusion separator by
the generator gen_items_lv12w1.py); the Lean `#check @name` printer
dump (logs/sigprobe_212.out) is retained as a cross reference; semantic
identity is re-verified by the ⟨...⟩ assembly below (each component
must unify definitionally with its conjunct); the per-conjunct
comments carry each exit's LA38 declaration line and file-local
docstring HOL anchor.  Conjunct order: the clean-seed list order
(probe1.out, alphabetical per module).  Body = the assembly of the
exit constants -- zero new proof obligations, zero new imports. -/
theorem la38_capstone_w1 :
    -- 1. Kepler.Text.DELTA_Y_POS_4POINTS (LA38:1343; HOL `DELTA_Y_POS_4POINTS`)
    (∀ (v0 v1 v2 v3 : V3)
    ,
          0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
          (dist v1 v3) (dist v1 v2)
    ) ∧
    -- 2. Kepler.Text.DIHV_EQ_DIH_Y_4PT (LA38:1440; HOL `DIHV_EQ_DIH_Y`)
    (∀ (v0 v1 v2 v3 : V3)
          (h2 : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
          (h3 : ¬ Collinear ℝ ({v0, v1, v3} : Set V3)),
          dihV v0 v1 v2 v3 =
          dihY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
            (dist v1 v3) (dist v1 v2)
    ) ∧
    -- 3. Kepler.Text.DIHV_NN_4PT (LA38:1474; no HOL anchor line in file docstring)
    (∀ (v0 v1 v2 v3 : V3)
          (h2 : ¬ Collinear ℝ ({v0, v1, v2} : Set V3))
          (h3 : ¬ Collinear ℝ ({v0, v1, v3} : Set V3)),
          0 ≤ dihV v0 v1 v2 v3
    ) ∧
    -- 4. Kepler.Text.DIH_X_NN (LA38:309; HOL `DIH_X_NN`)
    (∀ x1 x2 x3 x4 x5 x6 : ℝ,
          0 < x1 → 0 ≤ deltaX x1 x2 x3 x4 x5 x6 →
          0 ≤ dihXf x1 x2 x3 x4 x5 x6
    ) ∧
    -- 5. Kepler.Text.DIH_Y_NN (LA38:320; HOL `DIH_Y_NN`)
    (∀ y1 y2 y3 y4 y5 y6 : ℝ,
          0 < y1 → 0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
          0 ≤ dihY y1 y2 y3 y4 y5 y6
    ) ∧
    -- 6. Kepler.Text.EE_vv (LA38:2223; HOL `EE_vv`)
    (∀ (vv : ℕ → V3) (k i : ℕ) (hper : Periodic vv k) (hk : 3 ≤ k)
          (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j),
          ee (vv i) (Set.range fun i => {vv i, vv (i + 1)}) =
          {vv (i + 1), vv (i + (k - 1))}
    ) ∧
    -- 7. Kepler.Text.ITER_vv_rho_node1 (LA38:2483; HOL `ITER_vv_rho_node1`)
    (∀ (vv : ℕ → V3) (k j : ℕ) (hper : Periodic vv k)
          (hk : 3 ≤ k) (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
          (i : ℕ),
          (rhoNode1 (Set.range fun i => (vv i, vv (i + 1))))^[j] (vv i) = vv (i + j)
    ) ∧
    -- 8. Kepler.Text.I_LT_J_LT_3_EXPLICIT (LA38:3545; HOL `I_LT_J_LT_3_EXPLICIT`)
    (∀ (i j : ℕ)
    ,
          (i < j ∧ j < 3) ↔ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)
    ) ∧
    -- 9. Kepler.Text.I_LT_J_LT_4_EXPLICIT (LA38:3550; HOL `I_LT_J_LT_4_EXPLICIT`)
    (∀ (i j : ℕ)
    ,
          (i < j ∧ j < 4) ↔ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
          (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)
    ) ∧
    -- 10. Kepler.Text.LEMMA_4680581274_delta_issue_ups (LA38:3316; HOL `LEMMA_4680581274_delta_issue_ups`)
    (∀ (x1 x2 x3 x4 x5 x6 : ℝ)
    ,
          ineqP38 [(4.0, x1, 2.0 * 1.26 * 2.0 * 1.26), (4.0, x2, 2.0 * 1.26 * 2.0 * 1.26),
          (4.0, x3, 2.0 * 1.26 * 2.0 * 1.26), (3.01 * 3.01, x4, 3.166 * 3.166),
          (4.0, x5, 4.0), (4.0, x6, 4.0)]
          (0 < upsX x2 x3 x4 ∨
            10 + deltaX x1 x2 x3 x4 x5 x6 * -1 < 0 ∨
            deltaX4 x1 x2 x3 x4 x5 x6 * -1 < 0)
    ) ∧
    -- 11. Kepler.Text.MOD_4_EXPLICIT (LA38:1654; HOL `MOD_4_EXPLICIT`)
    (0 % 4 = 0 ∧ 1 % 4 = 1 ∧ 2 % 4 = 2 ∧ 3 % 4 = 3 ∧ 4 % 4 = 0 ∧ 5 % 4 = 1 ∧
          6 % 4 = 2
    ) ∧
    -- 12. Kepler.Text.NONPARALLEL_BALL_ANNULUS40 (LA38:678; HOL `NONPARALLEL_BALL_ANNULUS40`)
    (∀ (v w : V3)
    ,
          2 ≤ ‖v - w‖ → ‖v - w‖ < 4 → v ∈ ballAnnulus → w ∈ ballAnnulus →
          ¬ Collinear ℝ ({0, v, w} : Set V3)
    ) ∧
    -- 13. Kepler.Text.NONPARALLEL_BALL_ANNULUS40_ALT (LA38:695; HOL `NONPARALLEL_BALL_ANNULUS40_ALT`)
    (∀ (v w : V3)
    ,
          2 ≤ dist v w → dist v w < 4 → v ∈ ballAnnulus → w ∈ ballAnnulus →
          ¬ Collinear ℝ ({0, v, w} : Set V3)
    ) ∧
    -- 14. Kepler.Text.NONPARALLEL_BALL_ANNULUS_ALT (LA38:686; HOL `NONPARALLEL_BALL_ANNULUS_ALT`)
    (∀ (v w : V3)
    ,
          2 ≤ dist v w → dist v w ≤ 3.62 → v ∈ ballAnnulus → w ∈ ballAnnulus →
          ¬ Collinear ℝ ({0, v, w} : Set V3)
    ) ∧
    -- 15. Kepler.Text.REAL_FINITE_MIN_EXISTS_p38 (LA38:2003; HOL `REAL_FINITE_MIN_EXISTS`)
    (∀ (S : Set ℝ) (hfin : S.Finite)
          (hne : S.Nonempty),
          ∃ m, m ∈ S ∧ ∀ x ∈ S, m ≤ x
    ) ∧
    -- 16. Kepler.Text.REAL_WLOG_SQUARE2_LEMMA (LA38:2046; HOL `REAL_WLOG_SQUARE2_LEMMA`)
    (∀ (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
          (hrot : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
            P y1 y2 y3 y4 y5 y6 = P y2 y3 y4 y1 y6 y5 ∧
            P y1 y2 y3 y4 y5 y6 = P y1 y4 y3 y2 y6 y5)
          (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y2 ≤ y1 → y3 ≤ y1 → y4 ≤ y1 → y4 ≤ y2 →
            P y1 y2 y3 y4 y5 y6),
          ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6
    ) ∧
    -- 17. Kepler.Text.REAL_WLOG_SQUARE_LEMMA (LA38:2009; HOL `REAL_WLOG_SQUARE_LEMMA`)
    (∀ (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
          (hrot : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
            P y1 y2 y3 y4 y5 y6 = P y2 y3 y4 y1 y6 y5)
          (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y2 ≤ y1 → y3 ≤ y1 → y4 ≤ y1 →
            P y1 y2 y3 y4 y5 y6),
          ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6
    ) ∧
    -- 18. Kepler.Text.RHO_LB (LA38:332; HOL `RHO_LB`)
    (∀ (y : ℝ) (hy : (2 : ℝ) ≤ y)
    ,
          1 ≤ rho y
    ) ∧
    -- 19. Kepler.Text.SUC_EXPLICIT (LA38:2967; HOL `SUC_EXPLICIT`)
    (Nat.succ 0 = 1 ∧ Nat.succ 1 = 2 ∧ Nat.succ 2 = 3 ∧ Nat.succ 3 = 4 ∧
          Nat.succ 4 = 5 ∧ Nat.succ 5 = 6 ∧ Nat.succ 6 = 7 ∧ Nat.succ 7 = 8 ∧
          Nat.succ 8 = 9
    ) ∧
    -- 20. Kepler.Text.UNADORNED_NOT_EAR (LA38:397; HOL `UNADORNED_NOT_EAR`)
    (∀ (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ)
    ,
          ¬ isEarV39 (mkUnadornedV39 k d a b)
    ) ∧
    -- 21. Kepler.Text.convex_local_fan_azim_le_pi (LA38:2715; HOL `convex_local_fan_azim_le_pi`)
    (∀ (vv : ℕ → V3) (k i : ℕ)
          (hper : Periodic vv k) (hk : 3 ≤ k)
          (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
          (hcf : ConvexLocalFan (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
          (hsub : Set.range vv ⊆ ballAnnulus),
          azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) ≤ Real.pi
    ) ∧
    -- 22. Kepler.Text.cs_adj4_EXPLICIT (LA38:2974; HOL `cs_adj4_EXPLICIT`)
    (∀ (a b : ℝ)
    ,
          csAdj 4 a b 0 0 = 0 ∧ csAdj 4 a b 0 1 = a ∧ csAdj 4 a b 0 2 = b ∧
          csAdj 4 a b 0 3 = a ∧ csAdj 4 a b 1 0 = a ∧ csAdj 4 a b 1 1 = 0 ∧
          csAdj 4 a b 1 2 = a ∧ csAdj 4 a b 1 3 = b ∧ csAdj 4 a b 2 0 = b ∧
          csAdj 4 a b 2 1 = a ∧ csAdj 4 a b 2 2 = 0 ∧ csAdj 4 a b 2 3 = a ∧
          csAdj 4 a b 3 0 = a ∧ csAdj 4 a b 3 1 = b ∧ csAdj 4 a b 3 2 = a ∧
          csAdj 4 a b 3 3 = 0
    ) ∧
    -- 23. Kepler.Text.delta_4680581274 (LA38:2988; HOL `delta_4680581274`)
    (∀ (y1 y4 : ℝ) (hy1 : cstab ≤ y1) (hy4 : 4 ≤ y4)
    ,
          deltaY y1 2 2 y4 2 cstab < 0
    ) ∧
    -- 24. Kepler.Text.dsv_fun3 (LA38:533; HOL `dsv_fun3`)
    (∀ (d : ℝ) (a a' b' b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
          (s s' s'' : ℕ → Prop)
          (vv : ℕ → V3),
          dsvV39 (ScsV39.mk 3 d a a' b' b f s s' s'') vv =
          d + 0.1 * (if isEarV39 (ScsV39.mk 3 d a a' b' b f s s' s'') then 1 else -1) *
            ((if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
            (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
            (if f 2 3 then cstab - dist (vv 2) (vv 3) else 0) + 0)
    ) ∧
    -- 25. Kepler.Text.dsv_fun4 (LA38:545; HOL `dsv_fun4`)
    (∀ (d : ℝ) (a a' b' b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
          (s s' s'' : ℕ → Prop)
          (vv : ℕ → V3),
          dsvV39 (ScsV39.mk 4 d a a' b' b f s s' s'') vv =
          d - 0.1 * ((if f 0 1 then cstab - dist (vv 0) (vv 1) else 0) +
            (if f 1 2 then cstab - dist (vv 1) (vv 2) else 0) +
            (if f 2 3 then cstab - dist (vv 2) (vv 3) else 0) +
            (if f 3 4 then cstab - dist (vv 3) (vv 4) else 0) + 0)
    ) ∧
    -- 26. Kepler.Text.dsv_unadorned (LA38:407; HOL `dsv_unadorned`)
    (∀ (k : ℕ) (d : ℝ) (a b : ℕ → ℕ → ℝ) (vv : ℕ → V3)
    ,
          dsvV39 (mkUnadornedV39 k d a b) vv = d
    ) ∧
    -- 27. Kepler.Text.funlistA_empty (LA38:1725; HOL `funlistA_empty`, HOL `F`)
    (∀ (k : ℕ)
    ,
          funlistAV39 [] False False (A := Prop) k = fun _ _ => False
    ) ∧
    -- 28. Kepler.Text.funlist_diag (LA38:1714; HOL `funlist_diag`)
    (∀ (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ) (k i : ℕ)
    ,
          funlistV39 a a0 k i i = 0
    ) ∧
    -- 29. Kepler.Text.funlist_kik (LA38:3456; HOL `funlist_kik`)
    (∀ (b : List ((ℕ × ℕ) × ℝ)) (b0 : ℝ) (k i : ℕ)
    ,
          funlistV39 b b0 k i k = funlistV39 b b0 k 0 i
    ) ∧
    -- 30. Kepler.Text.funlist_sym (LA38:1704; HOL `funlist_sym`)
    (∀ (k : ℕ) (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ) (i j : ℕ)
    ,
          funlistV39 a a0 k i j = funlistV39 a a0 k j i
    ) ∧
    -- 31. Kepler.Text.is_ear_scs3 (LA38:1864; HOL `is_ear_scs3`)
    (∀ (a b : ℕ → ℕ → ℝ) (jf : ℕ → ℕ → Prop)
    ,
          isEarV39 (ScsV39.mk 3 0.11 a a b b jf (fun _ => False) (fun _ => False)
            (fun _ => False)) ↔
          isScsV39 (ScsV39.mk 3 0.11 a a b b jf (fun _ => False) (fun _ => False)
            (fun _ => False)) ∧ (∀ i, b i i = 0) ∧
          (∃ i, {j | j < 3 ∧ jf j (j + 1)} = {i} ∧ a i (i + 1) = Real.sqrt 8 ∧
            b i (i + 1) = cstab ∧
            (∀ j, j < 3 ∧ j ≠ i → a j (j + 1) = 2 ∧ b j (j + 1) = 2 * h0))
    ) ∧
    -- 32. Kepler.Text.is_scs_ear_3603097872 (LA38:1954; HOL `is_scs_ear_3603097872`)
    (isScsV39 (ScsV39.mk 3 0.11
          (funlistV39 [((0, 1), Real.sqrt 8)] 2 3) (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
          (funlistV39 [((0, 1), cstab)] (2 * h0) 3) (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
          (funlistAV39 [((0, 1), True)] False False 3)
          (fun _ => False) (fun _ => False) (fun _ => False))
    ) ∧
    -- 33. Kepler.Text.is_scs_funlist (LA38:1731; HOL `is_scs_funlist`)
    (∀ (k : ℕ) (d a0 b0 : ℝ) (j0 : Prop)
          (a : List ((ℕ × ℕ) × ℝ)) (b : List ((ℕ × ℕ) × ℝ))
          (j1 : List ((ℕ × ℕ) × Prop)) (u u' u'' : ℕ → Prop)
          (h1 : d < 0.9) (h2 : 3 ≤ k) (h3 : k ≤ 6)
          (h4 : Periodic u k) (h5 : Periodic u' k) (h6 : Periodic u'' k)
          (h7 : ∀ i j : ℕ, i < j ∧ j < k →
            funlistV39 a a0 k i j ≤ funlistV39 b b0 k i j)
          (h8 : ∀ i j : ℕ, i < j ∧ j < k → 2 ≤ funlistV39 a a0 k i j)
          (h9 : ∀ i : ℕ, i < 3 ∧ k = 3 → funlistV39 b b0 k i (i + 1) < 4)
          (h10 : ∀ i : ℕ, i < k ∧ 3 < k → funlistV39 b b0 k i (i + 1) ≤ cstab)
          (h11 : ∀ i j : ℕ, i < j ∧ j < k ∧ funlistAV39 j1 False j0 k i j →
            funlistV39 a a0 k i j = Real.sqrt 8 ∧ funlistV39 b b0 k i j = cstab)
          (h12 : ∀ i j : ℕ, i < j ∧ j < k ∧ funlistAV39 j1 False j0 k i j →
            j = i + 1 ∨ (i = 0 ∧ j + 1 = k))
          (h13 : {i : ℕ | i < k ∧ (2 * h0 < funlistV39 b b0 k i (i + 1) ∨
              2 < funlistV39 a a0 k i (i + 1))}.ncard + k ≤ 6),
          isScsV39 (ScsV39.mk k d (funlistV39 a a0 k) (funlistV39 a a0 k)
          (funlistV39 b b0 k) (funlistV39 b b0 k) (funlistAV39 j1 False j0 k)
          u u' u'')
    ) ∧
    -- 34. Kepler.Text.is_scs_scs3 (LA38:1883; HOL `is_scs_scs3`)
    (∀ (d : ℝ) (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ)
          (b : List ((ℕ × ℕ) × ℝ)) (b0 : ℝ) (jf : List ((ℕ × ℕ) × Prop)) (j0 : Prop)
          (h1 : d < 0.9)
          (h2 : funlistV39 a a0 3 0 1 ≤ funlistV39 b b0 3 0 1)
          (h3 : funlistV39 a a0 3 0 2 ≤ funlistV39 b b0 3 0 2)
          (h4 : funlistV39 a a0 3 1 2 ≤ funlistV39 b b0 3 1 2)
          (h5 : 2 ≤ funlistV39 a a0 3 0 1)
          (h6 : 2 ≤ funlistV39 a a0 3 1 2)
          (h7 : 2 ≤ funlistV39 a a0 3 0 2)
          (h8 : funlistV39 b b0 3 0 1 < 4)
          (h9 : funlistV39 b b0 3 0 2 < 4)
          (h10 : funlistV39 b b0 3 1 2 < 4)
          (h11 : ∀ i j : ℕ, i < j ∧ j < 3 ∧ funlistAV39 jf False j0 3 i j →
            funlistV39 a a0 3 i j = Real.sqrt 8 ∧ funlistV39 b b0 3 i j = cstab),
          isScsV39 (ScsV39.mk 3 d (funlistV39 a a0 3) (funlistV39 a a0 3)
          (funlistV39 b b0 3) (funlistV39 b b0 3)       (funlistAV39 jf False j0 3)
          (fun _ => False) (fun _ => False) (fun _ => False))
    ) ∧
    -- 35. Kepler.Text.periodic2_SUC_periodic (LA38:3515; HOL `periodic2_SUC_periodic`)
    (∀ (f : ℕ → ℕ → Prop) (k : ℕ)
          (h : Periodic2 f k),
          Periodic (fun i => f i (i + 1)) k
    ) ∧
    -- 36. Kepler.Text.periodic2_funlist (LA38:1685; HOL `periodic2_funlist`)
    (∀ (a : List ((ℕ × ℕ) × ℝ)) (a0 : ℝ) (k : ℕ)
    ,
          Periodic2 (funlistV39 a a0 k) k
    ) ∧
    -- 37. Kepler.Text.periodic2_mod_reduce (LA38:3478; HOL `periodic2_mod_reduce`)
    (∀ (P : ℕ → ℕ → Prop) (k : ℕ) (hk : ¬(k = 0))
          (hper : Periodic2 P k) (hb : ∀ i j : ℕ, i < k ∧ j < k → P i j) (i j : ℕ),
          P i j
    ) ∧
    -- 38. Kepler.Text.periodic2_mod_sym_reduce (LA38:3500; HOL `periodic2_mod_sym_reduce`)
    (∀ (P : ℕ → ℕ → Prop) (k : ℕ)
          (hk : ¬(k = 0)) (hper : Periodic2 P k) (hdiag : ∀ i, P i i)
          (hsym : ∀ i j, P i j = P j i)
          (htri : ∀ i j, i < j ∧ j < k → P i j) (i j : ℕ),
          P i j
    ) ∧
    -- 39. Kepler.Text.periodic_mod_reduce (LA38:3464; HOL `periodic_mod_reduce`)
    (∀ (P : ℕ → Prop) (k : ℕ) (hk : ¬(k = 0))
          (hper : Periodic P k) (hb : ∀ i, i < k → P i) (i : ℕ),
          P i
    ) ∧
    -- 40. Kepler.Text.psort_sym (LA38:1697; HOL `psort_sym`)
    (∀ (k i j : ℕ)
    ,
          psort k (i, j) = psort k (j, i)
    ) ∧
    -- 41. Kepler.Text.quadratic_root_upper_bound (LA38:3234; HOL `quadratic_root_upper_bound`)
    (∀ (a b c e x : ℝ) (ha : 0 < a)
          (hb : 0 < 2 * a * e + b) (hc : 0 < a * e ^ 2 + b * e + c)
          (h : a * x ^ 2 + b * x + c = 0),
          x < e
    ) ∧
    -- 42. Kepler.Text.quadratic_square_root_upper_bound (LA38:3251; HOL `quadratic_square_root_upper_bound`)
    (∀ (a b c e : ℝ) (ha : 0 < a)
          (hb : 0 < 2 * a * e + b) (hc : 0 < a * e ^ 2 + b * e + c)
          (hd : 0 ≤ b ^ 2 - 4 * a * c) (hbn : b ≤ 0) (he : 0 ≤ e),
          Real.sqrt (quadraticRootPlus a b c) < Real.sqrt e
    ) ∧
    -- 43. Kepler.Text.scs_unadorned_explicit (LA38:381; HOL `scs_unadorned_explicit`)
    ((∀ k d a b, (mkUnadornedV39 k d a b).k = k) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).d = d) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).a = a) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).am = a) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).b = b) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).bm = b) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).J = fun _ _ => False) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).lo = fun _ => False) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).hi = fun _ => False) ∧
          (∀ k d a b, (mkUnadornedV39 k d a b).str = fun _ => False)
    ) ∧
    -- 44. Kepler.Text.sq_imp_nn (LA38:3308; HOL `sq_imp_nn`)
    (∀ (c x : ℝ) (h : c ^ 2 ≤ x)
    ,
          0 ≤ x
    ) ∧
    -- 45. Kepler.Text.sqrt8_bounds (LA38:3094; HOL `sqrt8_bounds`)
    (Real.sqrt 8 ≤ 3.01 ∧ 2 ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ 3.62
    ) ∧
    -- 46. Kepler.Text.sqrt8_flyspeck (LA38:288; HOL `sqrt8_flyspeck`)
    ((2.828427 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 2.828428
    ) ∧
    -- 47. Kepler.Text.tau3_sym (LA38:3018; HOL `tau3_sym`)
    (∀ (v0 v1 v2 : V3)
    ,
          tau3 v0 v1 v2 = tau3 v0 v2 v1 ∧ tau3 v0 v1 v2 = tau3 v1 v0 v2
    ) ∧
    -- 48. Kepler.Text.tau3_taum (LA38:1286; HOL `tau3_taum`)
    (∀ (v0 v1 v2 : V3)
    ,
          v0 ∈ ballAnnulus → v1 ∈ ballAnnulus → v2 ∈ ballAnnulus →
          2 ≤ dist v0 v1 → 2 ≤ dist v0 v2 → 2 ≤ dist v1 v2 →
          dist v0 v1 ≤ 3.62 → dist v0 v2 ≤ 3.62 → dist v1 v2 ≤ 3.62 →
          tau3 v0 v1 v2 =
            taum ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1)
    ) ∧
    -- 49. Kepler.Text.tau3_taum_40 (LA38:1314; HOL `tau3_taum_40`)
    (∀ (v0 v1 v2 : V3)
    ,
          v0 ∈ ballAnnulus → v1 ∈ ballAnnulus → v2 ∈ ballAnnulus →
          2 ≤ dist v0 v1 → 2 ≤ dist v0 v2 → 2 ≤ dist v1 v2 →
          dist v0 v1 < 4 → dist v0 v2 < 4 → dist v1 v2 < 4 →
          tau3 v0 v1 v2 =
            taum ‖v0‖ ‖v1‖ ‖v2‖ (dist v1 v2) (dist v0 v2) (dist v0 v1)
    ) ∧
    -- 50. Kepler.Text.tau3_taum_d (LA38:1492; HOL `tau3_taum_d`)
    (∀ (d a01 a12 a02 b01 b12 b02 : ℝ)
          (h1 : 2 ≤ a01) (h2 : 2 ≤ a12) (h3 : 2 ≤ a02)
          (h4 : b01 ≤ 3.62) (h5 : b12 ≤ 3.62) (h6 : b02 ≤ 3.62)
          (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
            2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →
            a01 ≤ y6 → y6 ≤ b01 → a12 ≤ y4 → y4 ≤ b12 → a02 ≤ y5 → y5 ≤ b02 →
            0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
            d ≤ taum y1 y2 y3 y4 y5 y6)
          (v0 v1 v2 : V3),
          2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ → ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ →
          ‖v2‖ ≤ 2 * h0 → a01 ≤ dist v0 v1 → dist v0 v1 ≤ b01 →
          a12 ≤ dist v1 v2 → dist v1 v2 ≤ b12 → a02 ≤ dist v0 v2 →
          dist v0 v2 ≤ b02 → d ≤ tau3 v0 v1 v2
    ) ∧
    -- 51. Kepler.Text.tau3_taum_dfun (LA38:1536; HOL `tau3_taum_dfun`)
    (∀ (d : ℝ) (a01 a12 a02 b01 b12 b02 : ℝ) (f : ℝ → ℝ → ℝ → ℝ)
          (h1 : 2 ≤ a01) (h2 : 2 ≤ a12) (h3 : 2 ≤ a02)
          (h4 : b01 ≤ 3.62) (h5 : b12 ≤ 3.62) (h6 : b02 ≤ 3.62)
          (h : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
            2 ≤ y1 → y1 ≤ 2 * h0 → 2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * h0 →
            a01 ≤ y6 → y6 ≤ b01 → a12 ≤ y4 → y4 ≤ b12 → a02 ≤ y5 → y5 ≤ b02 →
            0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
            d + f y4 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6)
          (v0 v1 v2 : V3),
          2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ → ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ →
          ‖v2‖ ≤ 2 * h0 → a01 ≤ dist v0 v1 → dist v0 v1 ≤ b01 →
          a12 ≤ dist v1 v2 → dist v1 v2 ≤ b12 → a02 ≤ dist v0 v2 →
          dist v0 v2 ≤ b02 → d + f (dist v1 v2) (dist v0 v2) (dist v0 v1) ≤ tau3 v0 v1 v2
    ) ∧
    -- 52. Kepler.Text.tau_fun_azim (LA38:2422; HOL `tau_fun_azim`)
    (∀ (vv : ℕ → V3) (k : ℕ) (hper : Periodic vv k) (hk : 3 ≤ k)
          (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j),
          tauFun (Set.range vv) (Set.range fun i => {vv i, vv (i + 1)})
            (Set.range fun i => (vv i, vv (i + 1))) =
          setSum {i | i < k}
              (fun i => rhoFun ‖vv i‖ * azim 0 (vv i) (vv (i + 1)) (vv (i + (k - 1)))) -
            (Real.pi + sol0) * (k - 2)
    ) ∧
    -- 53. Kepler.Text.taum_sym2 (LA38:1638; HOL `taum_sym2`)
    (∀ (y1 y2 y3 y4 y5 y6 : ℝ)
    ,
          taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 ∧
          taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5
    ) ∧
    -- 54. Kepler.Text.taustar3 (LA38:566; HOL `taustar3`)
    (∀ (d : ℝ) (a b : ℕ → ℕ → ℝ)
          (h : ∀ v0 v1 v2 : V3, 2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ →
            ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ → ‖v2‖ ≤ 2 * h0 →
            a 0 1 ≤ dist v0 v1 → dist v0 v1 ≤ b 0 1 → a 1 2 ≤ dist v1 v2 →
            dist v1 v2 ≤ b 1 2 → a 0 2 ≤ dist v0 v2 → dist v0 v2 ≤ b 0 2 →
            d ≤ tau3 v0 v1 v2)
          (vv : ℕ → V3) (hbb : BBsV39 (mkUnadornedV39 3 d a b) vv),
          0 ≤ taustarV39 (mkUnadornedV39 3 d a b) vv
    ) ∧
    -- 55. Kepler.Text.taustar3_fun (LA38:591; HOL `taustar3_fun`)
    (∀ (d : ℝ) (a b : ℕ → ℕ → ℝ) (f : ℕ → ℕ → Prop)
          (h : ∀ v0 v1 v2 : V3, 2 ≤ ‖v0‖ → ‖v0‖ ≤ 2 * h0 → 2 ≤ ‖v1‖ →
            ‖v1‖ ≤ 2 * h0 → 2 ≤ ‖v2‖ → ‖v2‖ ≤ 2 * h0 →
            a 0 1 ≤ dist v0 v1 → dist v0 v1 ≤ b 0 1 → a 1 2 ≤ dist v1 v2 →
            dist v1 v2 ≤ b 1 2 → a 0 2 ≤ dist v0 v2 → dist v0 v2 ≤ b 0 2 →
            d + 0.1 * (if isEarV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
                (fun _ => False) (fun _ => False)) then 1 else -1) *
              ((if f 0 1 then cstab - dist v0 v1 else 0) +
              (if f 1 2 then cstab - dist v1 v2 else 0) +
              (if f 2 3 then cstab - dist v2 v0 else 0) + 0) ≤ tau3 v0 v1 v2)
          (vv : ℕ → V3) (hbb : BBsV39 (ScsV39.mk 3 d a a b b f (fun _ => False)
            (fun _ => False) (fun _ => False)) vv),
          0 ≤ taustarV39 (ScsV39.mk 3 d a a b b f (fun _ => False) (fun _ => False)
          (fun _ => False)) vv
    ) ∧
    -- 56. Kepler.Text.terminal_quad_lemma (LA38:3153; HOL `terminal_quad_lemma`)
    (∀ (d : ℝ) (a b : ℕ → ℕ → ℝ)
          (h : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ i ≠ j → 0 < a i j)
          (h2 : ∀ vv : ℕ → V3, Set.range vv ⊆ ballAnnulus → Periodic vv 4 →
            (∀ i j : ℕ, a i j ≤ dist (vv i) (vv j) ∧ dist (vv i) (vv j) ≤ b i j) →
            ConvexLocalFan (Set.range vv)
              (Set.range fun i => {vv i, vv (i + 1)})
              (Set.range fun i => (vv i, vv (i + 1))) →
              d ≤ (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
                rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 4) +
                rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 5) +
                rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 4) (vv 6) + 0) -
                (Real.pi + sol0) * (4 - 2))
          (vv : ℕ → V3) (hbb : BBsV39 (mkUnadornedV39 4 d a b) vv),
          0 ≤ taustarV39 (mkUnadornedV39 4 d a b) vv
    ) ∧
    -- 57. Kepler.Text.vv_azim_le (LA38:2509; HOL `vv_azim_le`)
    (∀ (vv : ℕ → V3) (k i j : ℕ)
          (hper : Periodic vv k) (hk : 3 ≤ k)
          (hsub : Set.range vv ⊆ ballAnnulus)
          (hd1 : dist (vv i) (vv (i + 1)) < 4)
          (hd2 : dist (vv i) (vv (i + (k - 1))) < 4)
          (hd3 : dist (vv i) (vv j) < 4)
          (hmod : ¬(i % k = j % k))
          (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
          (hcf : ConvexLocalFan (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
          (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j),
          azim 0 (vv i) (vv (i + 1)) (vv j) ≤
          azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1))
    ) ∧
    -- 58. Kepler.Text.vv_quad_split012 (LA38:2757; HOL `vv_quad_split012`)
    (∀ (vv : ℕ → V3)
          (hper : Periodic vv 4) (hsub : Set.range vv ⊆ ballAnnulus)
          (hd1 : dist (vv 0) (vv 1) < 4) (hd2 : dist (vv 0) (vv 2) < 4)
          (hd3 : dist (vv 0) (vv 3) < 4) (hd4 : dist (vv 1) (vv 2) < 4)
          (hd5 : dist (vv 2) (vv 3) < 4)
          (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
          (hcf : ConvexLocalFan (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
          (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j),
          (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
            rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 0) +
            rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 1) +
            rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 0) (vv 2)) -
          (Real.pi + sol0) * 2 =
          tau3 (vv 0) (vv 1) (vv 2) + tau3 (vv 2) (vv 3) (vv 0)
    ) ∧
    -- 59. Kepler.Text.vv_quad_split123 (LA38:2842; HOL `vv_quad_split123`)
    (∀ (vv : ℕ → V3)
          (hper : Periodic vv 4) (hsub : Set.range vv ⊆ ballAnnulus)
          (hd1 : dist (vv 0) (vv 1) < 4) (hd2 : dist (vv 0) (vv 3) < 4)
          (hd3 : dist (vv 1) (vv 2) < 4) (hd4 : dist (vv 1) (vv 3) < 4)
          (hd5 : dist (vv 2) (vv 3) < 4)
          (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
          (hcf : ConvexLocalFan (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
          (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j),
          (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
            rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 0) +
            rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 1) +
            rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 0) (vv 2)) -
          (Real.pi + sol0) * 2 =
          tau3 (vv 1) (vv 2) (vv 3) + tau3 (vv 3) (vv 0) (vv 1)
    ) ∧
    -- 60. Kepler.Text.vv_quad_split_short (LA38:2935; HOL `vv_quad_split_short`)
    (∀ (vv : ℕ → V3)
          (hper : Periodic vv 4) (hsub : Set.range vv ⊆ ballAnnulus)
          (hd1 : dist (vv 0) (vv 1) < 4) (hd2 : dist (vv 0) (vv 3) < 4)
          (hd3 : dist (vv 0) (vv 2) < 4) (hd4 : dist (vv 1) (vv 2) < 4)
          (hd5 : dist (vv 1) (vv 3) < 4) (hd6 : dist (vv 2) (vv 3) < 4)
          (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
          (hcf : ConvexLocalFan (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
          (hinj : ∀ i j : ℕ, i < 4 ∧ j < 4 ∧ vv i = vv j → i = j),
          ∃ i, i < 2 ∧ dist (vv i) (vv (i + 2)) ≤ dist (vv (i + 1)) (vv (i + 3)) ∧
          (rhoFun ‖vv 0‖ * azim 0 (vv 0) (vv 1) (vv 3) +
              rhoFun ‖vv 1‖ * azim 0 (vv 1) (vv 2) (vv 0) +
              rhoFun ‖vv 2‖ * azim 0 (vv 2) (vv 3) (vv 1) +
              rhoFun ‖vv 3‖ * azim 0 (vv 3) (vv 0) (vv 2)) -
            (Real.pi + sol0) * 2 =
            tau3 (vv i) (vv (i + 1)) (vv (i + 2)) +
              tau3 (vv (i + 2)) (vv (i + 3)) (vv i)
    ) ∧
    -- 61. Kepler.Text.vv_rho_node1 (LA38:2459; HOL `vv_rho_node1`)
    (∀ (vv : ℕ → V3) (k : ℕ) (hper : Periodic vv k) (hk : 3 ≤ k)
          (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j)
          (i : ℕ),
          rhoNode1 (Set.range fun i => (vv i, vv (i + 1))) (vv i) = vv (i + 1)
    ) ∧
    -- 62. Kepler.Text.vv_split_azim (LA38:2560; HOL `vv_split_azim`)
    (∀ (vv : ℕ → V3) (k i j : ℕ)
          (hper : Periodic vv k) (hk : 3 ≤ k)
          (hsub : Set.range vv ⊆ ballAnnulus)
          (hd1 : dist (vv i) (vv (i + 1)) < 4)
          (hd2 : dist (vv i) (vv (i + (k - 1))) < 4)
          (hd3 : dist (vv i) (vv j) < 4)
          (hmod : ¬(i % k = j % k))
          (hsep : ∀ i j : ℕ, ¬(vv i = vv j) → 2 ≤ dist (vv i) (vv j))
          (hcf : ConvexLocalFan (Set.range vv)
            (Set.range fun i => {vv i, vv (i + 1)}) (Set.range fun i => (vv i, vv (i + 1))))
          (hinj : ∀ i j : ℕ, i < k ∧ j < k ∧ vv i = vv j → i = j),
          azim 0 (vv i) (vv (i + 1)) (vv (i + k - 1)) =
          azim 0 (vv i) (vv (i + 1)) (vv j) +
            azim 0 (vv i) (vv j) (vv (i + k - 1))
    ) :=
    ⟨Kepler.Text.DELTA_Y_POS_4POINTS, Kepler.Text.DIHV_EQ_DIH_Y_4PT, Kepler.Text.DIHV_NN_4PT,
      Kepler.Text.DIH_X_NN, Kepler.Text.DIH_Y_NN, Kepler.Text.EE_vv,
      Kepler.Text.ITER_vv_rho_node1, Kepler.Text.I_LT_J_LT_3_EXPLICIT,
      Kepler.Text.I_LT_J_LT_4_EXPLICIT, Kepler.Text.LEMMA_4680581274_delta_issue_ups,
      Kepler.Text.MOD_4_EXPLICIT, Kepler.Text.NONPARALLEL_BALL_ANNULUS40,
      Kepler.Text.NONPARALLEL_BALL_ANNULUS40_ALT, Kepler.Text.NONPARALLEL_BALL_ANNULUS_ALT,
      Kepler.Text.REAL_FINITE_MIN_EXISTS_p38, Kepler.Text.REAL_WLOG_SQUARE2_LEMMA,
      Kepler.Text.REAL_WLOG_SQUARE_LEMMA, Kepler.Text.RHO_LB, Kepler.Text.SUC_EXPLICIT,
      Kepler.Text.UNADORNED_NOT_EAR, Kepler.Text.convex_local_fan_azim_le_pi,
      Kepler.Text.cs_adj4_EXPLICIT, Kepler.Text.delta_4680581274, Kepler.Text.dsv_fun3,
      Kepler.Text.dsv_fun4, Kepler.Text.dsv_unadorned, Kepler.Text.funlistA_empty,
      Kepler.Text.funlist_diag, Kepler.Text.funlist_kik, Kepler.Text.funlist_sym,
      Kepler.Text.is_ear_scs3, Kepler.Text.is_scs_ear_3603097872, Kepler.Text.is_scs_funlist,
      Kepler.Text.is_scs_scs3, Kepler.Text.periodic2_SUC_periodic, Kepler.Text.periodic2_funlist,
      Kepler.Text.periodic2_mod_reduce, Kepler.Text.periodic2_mod_sym_reduce,
      Kepler.Text.periodic_mod_reduce, Kepler.Text.psort_sym,
      Kepler.Text.quadratic_root_upper_bound, Kepler.Text.quadratic_square_root_upper_bound,
      Kepler.Text.scs_unadorned_explicit, Kepler.Text.sq_imp_nn, Kepler.Text.sqrt8_bounds,
      Kepler.Text.sqrt8_flyspeck, Kepler.Text.tau3_sym, Kepler.Text.tau3_taum,
      Kepler.Text.tau3_taum_40, Kepler.Text.tau3_taum_d, Kepler.Text.tau3_taum_dfun,
      Kepler.Text.tau_fun_azim, Kepler.Text.taum_sym2, Kepler.Text.taustar3,
      Kepler.Text.taustar3_fun, Kepler.Text.terminal_quad_lemma, Kepler.Text.vv_azim_le,
      Kepler.Text.vv_quad_split012, Kepler.Text.vv_quad_split123,
      Kepler.Text.vv_quad_split_short, Kepler.Text.vv_rho_node1, Kepler.Text.vv_split_azim⟩

#print axioms la38_capstone_w1

#print axioms localconcl_wire_capstone_w1
#print axioms la35_wire_capstone_w1
#print axioms localconcl_wire_capstone_w2



/-! ### LA18 + LA34 materialization capstones (lane lv56-w1, program
slot C = LV5 + LV6, 2026-11-04, after the leftover-mat-scout delivery
e342ff1b §2-17): the clean public top-level exits of LocalAuto18 (29
clean of 47 theorem exits) and LocalAuto34 (53 clean of 123) that no e2e
root reaches are re-exposed as ONE conjunction each -- the 18 + 70
sorried-exit branches are excluded per the workorder (scout probe1
per-item BFS closure sorried ≥ 1); both modules are already imported by
this file (LA18 :489, LA34 :505), so zero import changes.  Scout probe2
(baseline I 1e139a28): la18 clean-subset group closure +168 fresh vs
cone (163 LA18 + 5 LA4), la34 +156 (154 LA34 + 2 LA17), GROUP_SORRIED 0
x2; K_SORRIED 134 / K_AXIOM 624 unchanged at wiring time.  This wave is
LocalConcl-only (no Assembly re-point; lv-wire-w2 wires all four
program-C slots in one pass).  Extraction purely mechanical
(gen_items.py): conjuncts are verbatim module source signatures,
bodies are the exit constants; drops per the no-forcing rule are
recorded per item in the capstone docstrings and logs/gen_report.txt.
The exact kit yield is re-measured at the orchestrator e2e gate. -/


/-- LA18 materialization capstone (lane lv56-w1 slot
LV5, program slot C = LV5+LV6, 2026-11-04, after
the leftover-mat-scout delivery e342ff1b §1): the clean public top-level
LocalAuto18 exits unreachable from every e2e
root -- 29 of 47 theorem exits
(scout probe1 per-item BFS: clean = closure sorried-0; the 18
sorried-exit branches are excluded per the workorder, one does not enter,
each named in the lane gen_report).  Clean-subset group closure (scout
probe2, baseline I 1e139a28): GROUP_FRESH_VS_CONE 168
(163 LA18 + 5
LocalAuto4), GROUP_SORRIED 0, i.e. the new closure is
sorried-0; K_SORRIED 134 and K_AXIOM 624 unchanged when wired.
Implemented here: 26 of the 29.  Dropped per the workorder's
no-forcing rule ("抽不出/不一致 → 剔除并如实报"), mechanically detected
by the generator:
  - PERIODIC_IMAGE2_p18: universe-polymorphic statement (free universe in Sort/Type position; would give the capstone a universe parameter and break the future `have hcap := <name>` consumption shape)
  - periodic2_mod_p18: universe-polymorphic statement (free universe in Sort/Type position; would give the capstone a universe parameter and break the future `have hcap := <name>` consumption shape)
  - periodic_mod_p18: universe-polymorphic statement (free universe in Sort/Type position; would give the capstone a universe parameter and break the future `have hcap := <name>` consumption shape)
Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LA18 declaration -- the conjunct text is
the declaration's source signature (binders + conclusion, copied verbatim
and mechanically split at the binder/conclusion separator by the
generator gen_items.py; equation-lemma conjuncts have no source text and
take the `#check @name` printer dump verbatim); the printer dump
(logs/sigprobe_82.out) is retained as cross reference; semantic identity
is re-verified by the elaboration of the `⟨...⟩` assembly below (each
component must unify definitionally with its conjunct); per-conjunct
comments carry each exit's LA18 declaration line and file-local
docstring HOL anchor.
Conjunct order: the scout clean-seed-list order (logs/seeds_clean.txt
LA18 subset).  Body = the assembly of the exit constants --
zero new proof obligations, zero new imports. -/
theorem la18_capstone_w1 :
    -- 1. BOUNDED_SY_p18 (LA18:259; HOL `BOUNDED_SY`)
    (∀ {k : ℕ} {a b : ℕ → ℕ → ℝ}
    ,
          Bornology.IsBounded (SYset_p18 k a b)
    ) ∧
    -- 2. BSY1body_p18.eq_1 (LA18:186 (def BSY1body_p18 there; eq lemma, statement = probe printer dump verbatim); HOL `{matvec v | rows v in ball_annulus ∧ CONDITION1_SY a b v}`)
    (∀ (k : ℕ) (a b : ℕ → ℕ → ℝ),
          BSY1body_p18 k a b =
            {l |
              (∀ (j : Fin k), vecmatsV3_p4 l j ∈ ballAnnulus) ∧
                ∀ (i j : ℕ),
                  1 ≤ i →
                    i ≤ k → 1 ≤ j → j ≤ k → a i j ≤ ‖rowV3_p18 l i - rowV3_p18 l j‖ ∧ ‖rowV3_p18 l i - rowV3_p18 l j‖ ≤ b i j}
    ) ∧
    -- 3. CLOSED_SY_p18 (LA18:239; HOL `CLOSED_SY`)
    (∀ {k : ℕ} {d : ℝ} {s : Finset ℕ} {a b : ℕ → ℕ → ℝ}
          {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
          (_hsys : stableSystem_p18 k d s a b J f) (_hs : s = Finset.Iic (k - 1))
          (_hf : f = fun j => (1 + j) % k) (_hk1 : 1 < k) (_hk2 : 2 < k),
          IsClosed (SYset_p18 k a b)
    ) ∧
    -- 4. POWER_MOD_FUN_p18 (LA18:211; HOL `POWER_MOD_FUN`)
    (∀ (n i k : ℕ) (_hn : 1 ≤ n) (_hk : 1 < k)
    ,
          (fun j => (1 + j) % k)^[n] i = (n + i) % k
    ) ∧
    -- 5. REP_NUMSEG_p18 (LA18:1472; HOL `REP_NUMSEG`, HOL `0..(k-1)`)
    (∀ (k : ℕ) (_hk : k ≠ 0)
    ,
          {i : ℕ | i < k} = Finset.range k
    ) ∧
    -- 6. SCS_5I1_SLICE_02_p18 (LA18:2224; HOL `SCS_5I1_SLICE_02`)
    (scsArrowV39 {scsStabDiagV39 scs5I1 0 2}
          {scsPropEquV39 scs3M1 1, scsPropEquV39 scs4M2 1}
    ) ∧
    -- 7. SCS_5I2_SLICE_02_p18 (LA18:2253; HOL `SCS_5I2_SLICE_02`)
    (scsArrowV39 {scsStabDiagV39 scs5I2 0 2}
          {scsPropEquV39 scs3T1 1, scsPropEquV39 scs4M3' 1}
    ) ∧
    -- 8. SCS_5M1_SLICE_02_p18 (LA18:2282; HOL `SCS_5M1_SLICE_02`)
    (scsArrowV39 {scsStabDiagV39 scs5M1 0 2}
          {scsPropEquV39 scs3T4 2, scsPropEquV39 scs4M2 1}
    ) ∧
    -- 9. SCS_5M1_SLICE_03_p18 (LA18:2311; HOL `SCS_5M1_SLICE_03`)
    (scsArrowV39 {scsStabDiagV39 scs5M1 0 3}
          {scsPropEquV39 scs4M4' 1, scsPropEquV39 scs3M1 1}
    ) ∧
    -- 10. SCS_5M1_SLICE_24_p18 (LA18:2340; HOL `SCS_5M1_SLICE_24`)
    (scsArrowV39 {scsStabDiagV39 scs5M1 2 4}
          {scsPropEquV39 scs3M1 1, scsPropEquV39 scs4M5' 1}
    ) ∧
    -- 11. SCS_DIAG_SCS_5I1_02_p18 (LA18:1518; HOL `SCS_DIAG_SCS_5I1_02`)
    (scsDiag scs5I1.k 0 2
    ) ∧
    -- 12. SCS_DIAG_SCS_5I2_02_p18 (LA18:1525; HOL `SCS_DIAG_SCS_5I2_02`)
    (scsDiag scs5I2.k 0 2
    ) ∧
    -- 13. SCS_DIAG_SCS_5M1_02_p18 (LA18:1532; HOL `SCS_DIAG_SCS_5M1_02`)
    (scsDiag scs5M1.k 0 2
    ) ∧
    -- 14. SCS_DIAG_SCS_5M1_03_p18 (LA18:1539; HOL `SCS_DIAG_SCS_5M1_03`)
    (scsDiag scs5M1.k 0 3
    ) ∧
    -- 15. SCS_DIAG_SCS_5M1_24_p18 (LA18:1546; HOL `SCS_DIAG_SCS_5M1_24`)
    (scsDiag scs5M1.k 2 4
    ) ∧
    -- 16. SUM_NUMSEG4_p18 (LA18:371; HOL `SUM_NUMSEG4`)
    (∀ (t : ℕ → ℝ)
    ,
          ∑ i ∈ Finset.range 5, t i = t 0 + t 1 + t 2 + t 3 + t 4
    ) ∧
    -- 17. WJSCPRO_p18 (LA18:267; HOL `WJSCPRO`)
    (∀ {k : ℕ} {d : ℝ} {s : Finset ℕ} {a b : ℕ → ℕ → ℝ}
          {J : Finset (Finset ℕ)} {f : ℕ → ℕ}
          (hsys : stableSystem_p18 k d s a b J f) (hs : s = Finset.Iic (k - 1))
          (hf : f = fun j => (1 + j) % k) (hk1 : 1 < k) (hk2 : 2 < k),
          IsCompact (SYset_p18 k a b)
    ) ∧
    -- 18. a5_assumption_reduction_p18 (LA18:1092; HOL `a5_assumption_reduction`)
    (∀ (s : ScsV39) (f : V3 → ℝ → V3)
          (v : ℕ → V3) (e : ℝ) (his : isScsV39 s) (hk : s.k = 5) (hBB : BBsV39 s v)
          (hdiag : ∀ i j, scsDiag 5 i j → s.a i j < dist (v i) (v j))
          (_hdef : Deformation f (Set.range v) (-e) e)
          (hfix : ∀ (w : V3) (t : ℝ), w ≠ v 4 → w ≠ v 0 → f w t = w)
          (h40 : ∃ d > 0, ∀ t : ℝ, |t| < d →
            dist (f (v 4) t) (f (v 0) t) = dist (v 4) (v 0) ∧
              dist (f (v 4) t) (v 3) = dist (v 4) (v 3))
          (h01 : ∃ d > 0, ∀ t : ℝ, |t| < d → s.a 0 1 ≤ dist (f (v 0) t) (v 1)),
          ∀ i j : ℕ, ∃ d > 0, s.a i j = dist (v i) (v j) →
          ∀ t : ℝ, |t| < d → s.a i j ≤ dist (f (v i) t) (f (v j) t)
    ) ∧
    -- 19. b5_assumption_reduction_p18 (LA18:1220; HOL `b5_assumption_reduction`)
    (∀ (s : ScsV39) (f : V3 → ℝ → V3)
          (v : ℕ → V3) (e : ℝ) (his : isScsV39 s) (hk : s.k = 5) (hBB : BBsV39 s v)
          (hbdiag : ∀ i j, scsDiag 5 i j → 4 * h0 < s.b i j)
          (_hdef : Deformation f (Set.range v) (-e) e)
          (hfix : ∀ (w : V3) (t : ℝ), w ≠ v 4 → w ≠ v 0 → f w t = w)
          (h40 : ∃ d > 0, ∀ t : ℝ, |t| < d →
            dist (f (v 4) t) (f (v 0) t) = dist (v 4) (v 0) ∧
              dist (f (v 4) t) (v 3) = dist (v 4) (v 3))
          (h01 : ∃ d > 0, ∀ t : ℝ, |t| < d →
            dist (f (v 0) t) (v 1) ≤ dist (v 0) (v 1)),
          ∀ i j : ℕ, ∃ d > 0, dist (v i) (v j) = s.b i j →
          ∀ t : ℝ, |t| < d → dist (f (v i) t) (f (v j) t) ≤ s.b i j
    ) ∧
    -- 20. epsilon_hept_p18 (LA18:405; HOL `epsilon_hept`)
    (∀ {e e₁ e₂ e₃ e₄ e₅ e₆ : ℝ} (he : 0 < e) (he₁ : 0 < e₁)
          (he₂ : 0 < e₂) (he₃ : 0 < e₃) (he₄ : 0 < e₄) (he₅ : 0 < e₅)
          (he₆ : 0 < e₆),
          ∃ e₇ > 0, (∀ t, |t| < e₇ → |t| < e) ∧ (∀ t, |t| < e₇ → |t| < e₁) ∧
          (∀ t, |t| < e₇ → |t| < e₂) ∧ (∀ t, |t| < e₇ → |t| < e₃) ∧
          (∀ t, |t| < e₇ → |t| < e₄) ∧ (∀ t, |t| < e₇ → |t| < e₅) ∧
          (∀ t, |t| < e₇ → |t| < e₆)
    ) ∧
    -- 21. epsilon_hex_p18 (LA18:391; HOL `epsilon_hex`)
    (∀ {e e₁ e₂ e₃ e₄ e₅ : ℝ} (he : 0 < e) (he₁ : 0 < e₁)
          (he₂ : 0 < e₂) (he₃ : 0 < e₃) (he₄ : 0 < e₄) (he₅ : 0 < e₅),
          ∃ e₆ > 0, (∀ t, |t| < e₆ → |t| < e) ∧ (∀ t, |t| < e₆ → |t| < e₁) ∧
          (∀ t, |t| < e₆ → |t| < e₂) ∧ (∀ t, |t| < e₆ → |t| < e₃) ∧
          (∀ t, |t| < e₆ → |t| < e₄) ∧ (∀ t, |t| < e₆ → |t| < e₅)
    ) ∧
    -- 22. epsilon_pent_p18 (LA18:378; HOL `epsilon_pent`)
    (∀ {e e₁ e₂ e₃ e₄ : ℝ} (he : 0 < e) (he₁ : 0 < e₁)
          (he₂ : 0 < e₂) (he₃ : 0 < e₃) (he₄ : 0 < e₄),
          ∃ e₅ > 0, (∀ t, |t| < e₅ → |t| < e) ∧ (∀ t, |t| < e₅ → |t| < e₁) ∧
          (∀ t, |t| < e₅ → |t| < e₂) ∧ (∀ t, |t| < e₅ → |t| < e₃) ∧
          (∀ t, |t| < e₅ → |t| < e₄)
    ) ∧
    -- 23. quadratic_at_most_2_roots_p18 (LA18:332; HOL `quadratic_at_most_2_roots`)
    (∀ (a b c : ℝ)
    ,
          ∃ x₁ x₂ : ℝ, ∀ x, a ≠ 0 → a * x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂
    ) ∧
    -- 24. re_eqvl_imp_le_p18 (LA18:280; HOL `re_eqvl_imp_le`)
    (∀ {a b : ℝ} (h : reEqvl a b)
    ,
          0 ≤ a ↔ 0 ≤ b
    ) ∧
    -- 25. re_eqvl_real_sgn_p18 (LA18:294; HOL `re_eqvl_real_sgn`, HOL `real_sgn`)
    (∀ {x y : ℝ}
    ,
          reEqvl x y ↔ Real.sign x = Real.sign y
    ) ∧
    -- 26. real_continuous_finite_range_constant_p18 (LA18:440; HOL `real_continuous_finite_range_constant`)
    (∀ (f : ℝ → ℝ) (a b : ℝ)
          (hc : ContinuousOn f (Set.Ioo a b)) (hf : (f '' Set.Ioo a b).Finite),
          ∃ c, ∀ x ∈ Set.Ioo a b, f x = c
    ) :=
    ⟨@BOUNDED_SY_p18, BSY1body_p18.eq_1, CLOSED_SY_p18, POWER_MOD_FUN_p18, REP_NUMSEG_p18,
      @SCS_5I1_SLICE_02_p18, @SCS_5I2_SLICE_02_p18, @SCS_5M1_SLICE_02_p18,
      @SCS_5M1_SLICE_03_p18, @SCS_5M1_SLICE_24_p18, SCS_DIAG_SCS_5I1_02_p18,
      SCS_DIAG_SCS_5I2_02_p18, SCS_DIAG_SCS_5M1_02_p18, SCS_DIAG_SCS_5M1_03_p18,
      SCS_DIAG_SCS_5M1_24_p18, SUM_NUMSEG4_p18, WJSCPRO_p18, a5_assumption_reduction_p18,
      b5_assumption_reduction_p18, epsilon_hept_p18, epsilon_hex_p18, epsilon_pent_p18,
      quadratic_at_most_2_roots_p18, re_eqvl_imp_le_p18, re_eqvl_real_sgn_p18,
      real_continuous_finite_range_constant_p18⟩

#print axioms la18_capstone_w1


/-- LA34 materialization capstone (lane lv56-w1 slot
LV6, program slot C = LV5+LV6, 2026-11-04, after
the leftover-mat-scout delivery e342ff1b §1): the clean public top-level
LocalAuto34 exits unreachable from every e2e
root -- 53 of 123 theorem exits
(scout probe1 per-item BFS: clean = closure sorried-0; the 70
sorried-exit branches are excluded per the workorder, one does not enter,
each named in the lane gen_report).  Clean-subset group closure (scout
probe2, baseline I 1e139a28): GROUP_FRESH_VS_CONE 156
(154 LA34 + 2
LocalAuto17), GROUP_SORRIED 0, i.e. the new closure is
sorried-0; K_SORRIED 134 and K_AXIOM 624 unchanged when wired.
Implemented here: 52 of the 53.  Dropped per the workorder's
no-forcing rule ("抽不出/不一致 → 剔除并如实报"), mechanically detected
by the generator:
  - modFold_p34: universe-polymorphic statement (free universe in Sort/Type position; would give the capstone a universe parameter and break the future `have hcap := <name>` consumption shape)
Anchors (no fabricated edges): every conjunct is asserted in the
verbatim wording of its LA34 declaration -- the conjunct text is
the declaration's source signature (binders + conclusion, copied verbatim
and mechanically split at the binder/conclusion separator by the
generator gen_items.py; equation-lemma conjuncts have no source text and
take the `#check @name` printer dump verbatim); the printer dump
(logs/sigprobe_82.out) is retained as cross reference; semantic identity
is re-verified by the elaboration of the `⟨...⟩` assembly below (each
component must unify definitionally with its conjunct); per-conjunct
comments carry each exit's LA34 declaration line and file-local
docstring HOL anchor.
Conjunct order: the scout clean-seed-list order (logs/seeds_clean.txt
LA34 subset).  Body = the assembly of the exit constants --
zero new proof obligations, zero new imports. -/
theorem la34_capstone_w1 :
    -- 1. BBS_IMP_CONVEX_LOCAL_FAN_p34 (LA34:494; HOL `BBS_IMP_CONVEX_LOCAL_FAN`)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3)
          (hk : 3 < k) (hkk : s.k = k) (hBB : BBsV39 s w),
          ConvexLocalFan (Set.range w)
          (Set.range fun i => {w i, w (i + 1)})
          (Set.range fun i => (w i, w (i + 1)))
    ) ∧
    -- 2. CROSS_LAGRANGE1_p34 (LA34:893; HOL `CROSS_LAGRANGE1`)
    (∀ (x y z : V3)
    ,
          cross3 (cross3 x y) z = (x ⬝ᵥ z) • y - (y ⬝ᵥ z) • x
    ) ∧
    -- 3. DEFORMATION_SMALL_INTERVAL_p34 (LA34:1048; HOL `DEFORMATION_SMALL_INTERVAL`)
    (∀ {f : V3 → ℝ → V3} {V : Set V3} {a b c d : ℝ}
          (h : Deformation f V a b) (hac : a ≤ c) (hc : c < 0) (hd : 0 < d) (hdb : d ≤ b),
          Deformation f V c d
    ) ∧
    -- 4. EQ_W_L_IN_BBS_p34 (LA34:2718; HOL `EQ_W_L_IN_BBS`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (hk : 3 < k) (hkk : s.k = k) (hBB : BBsV39 s w),
          w ((l + k - 1) + 1) = w l
    ) ∧
    -- 5. EXISTS_SMALL_LE_CONST_V1_p34 (LA34:675; HOL `EXISTS_SMALL_LE_CONST_V1`)
    (∀ (v1 v2 w : V3) (x1 x2 x6 a c : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hclt : c < dist v2 w),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          c < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) w
    ) ∧
    -- 6. EXISTS_SMALL_LE_CONST_p34 (LA34:655; HOL `EXISTS_SMALL_LE_CONST`)
    (∀ (v1 v2 w : V3) (x1 x2 x6 a c : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hclt : c < dist v2 w),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          c < dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) w
    ) ∧
    -- 7. EXISTS_SMALL_LT_CONST_V1_p34 (LA34:849; HOL `EXISTS_SMALL_LT_CONST_V1`)
    (∀ (v1 v2 w : V3) (x1 x2 x6 a c : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hclt : dist v2 w < c),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e →
          dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) w < c
    ) ∧
    -- 8. EXISTS_SMALL_LT_CONST_p34 (LA34:829; HOL `EXISTS_SMALL_LT_CONST`)
    (∀ (v1 v2 w : V3) (x1 x2 x6 a c : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (hclt : dist v2 w < c),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, 0 < t ∧ t < e →
          dist (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) w < c
    ) ∧
    -- 9. EYYPQDW_CONTINUOUS_LIFT_DIST_p34 (LA34:644; HOL `EYYPQDW_CONTINUOUS_LIFT_DIST`, HOL `lift`)
    (∀ (v1 v2 v : V3) (x1 x2 x3 x4 x5 x6 a : ℝ)
          (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
          (h6 : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a ∈ ({-1, 1} : Set ℝ)) (hups : 0 < upsX x1 x3 x5),
          ContinuousAt (fun y => dist (v3DeforV1_p17 a v1 v2 x1 x2 x5 x6 y) v) x3
    ) ∧
    -- 10. E_DEFORMATION_V3_DEFOR_p34 (LA34:2547; HOL `E_DEFORMATION_V3_DEFOR`)
    (∀ (w : ℕ → V3) (x1 x2 x6 t : ℝ) (v1 v2 : V3)
    ,
          Set.range (fun i => {v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w i) t,
            v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (i + 1)) t}) =
          (fun e => (fun v => v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) '' e) ''
            Set.range (fun i => {w i, w (i + 1)})
    ) ∧
    -- 11. FUN_V3_DEFOR_p34 (LA34:465; HOL `FUN_V3_DEFOR`)
    (∀ (a x1 x2 x6 : ℝ) (v1 w v : V3)
    ,
          v3DeforV4_p34 a x1 x2 x6 v1 w v = fun t => v3DeforV4_p34 a x1 x2 x6 v1 w v t
    ) ∧
    -- 12. F_DEFORMATION_V3_DEFOR_p34 (LA34:2562; HOL `F_DEFORMATION_V3_DEFOR`)
    (∀ (w : ℕ → V3) (x1 x2 x6 t : ℝ) (v1 v2 : V3)
    ,
          Set.range (fun i => (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w i) t,
            v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w (i + 1)) t)) =
          (fun d : V3 × V3 => (v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 d.1 t,
            v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 d.2 t)) ''
            Set.range (fun i => (w i, w (i + 1)))
    ) ∧
    -- 13. MMs_periodic_p34 (LA34:756; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k : ℕ) (w : ℕ → V3) (hkk : s.k = k)
          (hmw : w ∈ MMsV39 s),
          ∀ i, w (i + k) = w i
    ) ∧
    -- 14. MOD_ADD_SUB_1_p34 (LA34:469; HOL `MOD_ADD_SUB_1`)
    (∀ {k l : ℕ} (hk : 1 < k)
    ,
          ¬((l + k - 1) % k = l % k)
    ) ∧
    -- 15. NORM_POS_COLLINEAR_p34 (LA34:584; HOL `NORM_POS_COLLINEAR`)
    (∀ (v1 v2 : V3) (x1 x2 x6 : ℝ)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6),
          0 < x1 ∧ 0 < x2 ∧ 0 < x6
    ) ∧
    -- 16. UPS_X_POS_SEG_C_p34 (LA34:528; HOL `UPS_X_POS_SEG_C`)
    (∀ (v1 v2 : V3) (x1 x2 x6 c : ℝ)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (h2 : 0 < x2) (hc : 0 < c),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → 0 < upsX x1 (x2 - t) x6 ∧ 0 < x2 - t ∧ t < c
    ) ∧
    -- 17. UPS_X_POS_SEG_p34 (LA34:504; HOL `UPS_X_POS_SEG`)
    (∀ (v1 v2 : V3) (x1 x2 x6 : ℝ)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (h2 : 0 < x2),
          ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, -e < t ∧ t < e → 0 < upsX x1 (x2 - t) x6 ∧ 0 < x2 - t
    ) ∧
    -- 18. V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1_TWO_CASES_p34 (LA34:3164; HOL `V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          (Classical.epsilon fun a' : V3 =>
            (a', w (l + 1)) ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) =
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)
    ) ∧
    -- 19. V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1_p34 (LA34:1953; HOL `V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          (Classical.epsilon fun w' : V3 =>
            (w', v1) ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) =
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)
    ) ∧
    -- 20. V3_DEFOR_EQ_IN_FF_AT_V1_SYM_p34 (LA34:1923; HOL `V3_DEFOR_EQ_IN_FF_AT_V1_SYM`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          (Classical.epsilon fun w' : V3 =>
            (w', v1) ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) =
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)
    ) ∧
    -- 21. V3_DEFOR_EQ_IN_FF_AT_V1_V1_TWO_CASES_p34 (LA34:3107; HOL `V3_DEFOR_EQ_IN_FF_AT_V1_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ a' : V3, (w (l + 1), a') ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w (l + 1), a') ∈ FF
    ) ∧
    -- 22. V3_DEFOR_EQ_IN_FF_AT_V1_V1_p34 (LA34:1845; HOL `V3_DEFOR_EQ_IN_FF_AT_V1_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (v1, w') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v1, w') ∈ FF
    ) ∧
    -- 23. V3_DEFOR_EQ_IN_FF_AT_V1_p34 (LA34:1819; HOL `V3_DEFOR_EQ_IN_FF_AT_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (v1, w') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v1, w') ∈ FF
    ) ∧
    -- 24. V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_V1_TWO_CASES_p34 (LA34:3393; HOL `V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 v : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF)
          (hvv1 : v ≠ v1) (hvv2 : v ≠ v2) (hvw : v ≠ w (l + 1))
          (hvV : v ∈ Set.range w),
          ∀ w' : V3, (w', v) ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w', v) ∈ FF
    ) ∧
    -- 25. V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_V1_p34 (LA34:2379; HOL `V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 v : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF)
          (hvv1 : v ≠ v1) (hvv2 : v ≠ v2) (hvw : v ≠ w (l + k - 1))
          (hvV : v ∈ Set.range w),
          ∀ w' : V3, (w', v) ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w', v) ∈ FF
    ) ∧
    -- 26. V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_p34 (LA34:2351; HOL `V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 v : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF)
          (hvv1 : v ≠ v1) (hvv2 : v ≠ v2) (hvw : v ≠ w (l + k - 1))
          (hvV : v ∈ Set.range w),
          ∀ w' : V3, (w', v) ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w', v) ∈ FF
    ) ∧
    -- 27. V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1_TWO_CASES_p34 (LA34:3354; HOL `V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 v : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF)
          (hvv1 : v ≠ v1) (hvv2 : v ≠ v2) (hvw : v ≠ w (l + 1))
          (hvV : v ∈ Set.range w),
          ∀ w' : V3, (v, w') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v, w') ∈ FF
    ) ∧
    -- 28. V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1_p34 (LA34:2313; HOL `V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 v : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF)
          (hvv1 : v ≠ v1) (hvv2 : v ≠ v2) (hvw : v ≠ w (l + k - 1))
          (hvV : v ∈ Set.range w),
          ∀ w' : V3, (v, w') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v, w') ∈ FF
    ) ∧
    -- 29. V3_DEFOR_EQ_IN_FF_AT_V_ANY_p34 (LA34:2285; HOL `V3_DEFOR_EQ_IN_FF_AT_V_ANY`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 v : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF)
          (hvv1 : v ≠ v1) (hvv2 : v ≠ v2) (hvw : v ≠ w (l + k - 1))
          (hvV : v ∈ Set.range w),
          ∀ w' : V3, (v, w') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v, w') ∈ FF
    ) ∧
    -- 30. V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1_TWO_CASES_p34 (LA34:3275; HOL `V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          (Classical.epsilon fun v' : V3 =>
            (w (l + k - 1), v') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) =
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)
    ) ∧
    -- 31. V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1_p34 (LA34:2185; HOL `V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          (Classical.epsilon fun v' : V3 =>
            (w (l + k - 1), v') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) =
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)
    ) ∧
    -- 32. V3_DEFOR_EQ_IN_FF_AT_W_SYM_p34 (LA34:2158; HOL `V3_DEFOR_EQ_IN_FF_AT_W_SYM`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          (Classical.epsilon fun v' : V3 =>
            (w (l + k - 1), v') ∈ relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) =
          v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)
    ) ∧
    -- 33. V3_DEFOR_EQ_IN_FF_AT_W_V1_TWO_CASES_p34 (LA34:3239; HOL `V3_DEFOR_EQ_IN_FF_AT_W_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ v' : V3, (v', w (l + (s.k - 1))) ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v', w (l + (s.k - 1))) ∈ FF
    ) ∧
    -- 34. V3_DEFOR_EQ_IN_FF_AT_W_V1_p34 (LA34:2122; HOL `V3_DEFOR_EQ_IN_FF_AT_W_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ v' : V3, (v', w (l + (s.k - 1))) ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v', w (l + (s.k - 1))) ∈ FF
    ) ∧
    -- 35. V3_DEFOR_EQ_IN_FF_AT_W_p34 (LA34:2096; HOL `V3_DEFOR_EQ_IN_FF_AT_W`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ v' : V3, (v', w (l + (s.k - 1))) ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v', w (l + (s.k - 1))) ∈ FF
    ) ∧
    -- 36. V3_DEFOR_EQ_IN_FF_SYM_V1_TWO_CASES_p34 (LA34:3054; HOL `V3_DEFOR_EQ_IN_FF_SYM_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (w', v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w', v2) ∈ FF
    ) ∧
    -- 37. V3_DEFOR_EQ_IN_FF_SYM_V1_p34 (LA34:1787; HOL `V3_DEFOR_EQ_IN_FF_SYM_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (w', v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w', v2) ∈ FF
    ) ∧
    -- 38. V3_DEFOR_EQ_IN_FF_SYM_p34 (LA34:1765; HOL `V3_DEFOR_EQ_IN_FF_SYM`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (w', v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (w', v2) ∈ FF
    ) ∧
    -- 39. V3_DEFOR_EQ_IN_FF_V1_TWO_CASES_p34 (LA34:3002; HOL `V3_DEFOR_EQ_IN_FF_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t), w') ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v2, w') ∈ FF
    ) ∧
    -- 40. V3_DEFOR_EQ_IN_FF_V1_p34 (LA34:1692; HOL `V3_DEFOR_EQ_IN_FF_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t), w') ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v2, w') ∈ FF
    ) ∧
    -- 41. V3_DEFOR_EQ_IN_FF_p34 (LA34:1670; HOL `V3_DEFOR_EQ_IN_FF`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          ∀ w' : V3, (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t), w') ∈
            relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF ↔
          (v2, w') ∈ FF
    ) ∧
    -- 42. V3_DEFOR_ID_p34 (LA34:556; HOL `V3_DEFOR_ID`)
    (∀ (v1 w : V3) (x1 x2 x6 a : ℝ)
          (h1 : 0 < x1) (hnc : ¬Collinear ℝ ({0, v1, w} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖w‖ ^ 2 = x2) (hx6 : ‖v1 - w‖ ^ 2 = x6)
          (ha : a = -1),
          v3DeforV1_p17 a v1 w x1 x2 x6 x6 (x2 - 0) = w
    ) ∧
    -- 43. V3_DEFOR_RHO_NODE_AT_V1_V1_TWO_CASES_p34 (LA34:3143; HOL `V3_DEFOR_RHO_NODE_AT_V1_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3)
          (v1 v2 : V3) (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          rhoNode1 (relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF)
          (w (l + 1)) = rhoNode1 FF (w (l + 1))
    ) ∧
    -- 44. V3_DEFOR_RHO_NODE_AT_V1_V1_p34 (LA34:1902; HOL `V3_DEFOR_RHO_NODE_AT_V1_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          rhoNode1 (relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) v1 =
          rhoNode1 FF v1
    ) ∧
    -- 45. V3_DEFOR_RHO_NODE_AT_V1_p34 (LA34:1881; HOL `V3_DEFOR_RHO_NODE_AT_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hncW : ¬Collinear ℝ ({0, w (l + 1), w (l + (s.k - 1))} : Set V3))
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          rhoNode1 (relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF) v1 =
          rhoNode1 FF v1
    ) ∧
    -- 46. V3_DEFOR_RHO_NODE_V1_TWO_CASES_p34 (LA34:3034; HOL `V3_DEFOR_RHO_NODE_V1_TWO_CASES`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hlk : w (l + k - 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          rhoNode1 (relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF)
          (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) = rhoNode1 FF v2
    ) ∧
    -- 47. V3_DEFOR_RHO_NODE_V1_p34 (LA34:1745; HOL `V3_DEFOR_RHO_NODE_V1`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : -e < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, -e < τ ∧ τ < e → ¬(i % k = l % k) →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          rhoNode1 (relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF)
          (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) = rhoNode1 FF v2
    ) ∧
    -- 48. V3_DEFOR_RHO_NODE_p34 (LA34:1725; HOL `V3_DEFOR_RHO_NODE`)
    (∀ (s : ScsV39) (k l : ℕ) (w : ℕ → V3) (v1 v2 : V3)
          (x1 x2 x6 a e t : ℝ) (FF : Set (V3 × V3))
          (hk : 3 < k) (hkk : s.k = k) (hs : isScsV39 s) (hmw : w ∈ MMsV39 s)
          (hl : w l = v2) (hl1 : w (l + 1) = v1)
          (hx1p : 0 < x1) (hx2p : 0 < x2) (hx6p : 0 < x6)
          (hnc : ¬Collinear ℝ ({0, v1, v2} : Set V3))
          (hx1 : ‖v1‖ ^ 2 = x1) (hx2 : ‖v2‖ ^ 2 = x2) (hx6 : ‖v1 - v2‖ ^ 2 = x6)
          (ha : a = -1) (he : 0 < e) (ht : 0 < t)
          (hne : ∀ τ : ℝ, ∀ i : ℕ, 0 < τ ∧ τ < e →
            v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - τ) ≠ w i)
          (hte : t < e)
          (hFF : Set.range (fun i : ℕ => (w i, w (i + 1))) = FF),
          rhoNode1 (relabelFF_p34 (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) v2 FF)
          (v3DeforV1_p17 a v1 v2 x1 x2 x6 x6 (x2 - t)) = rhoNode1 FF v2
    ) ∧
    -- 49. V3_DEFOR_V1_O_DEF_p34 (LA34:551; HOL `V3_DEFOR_V1_O_DEF`)
    (∀ (a : ℝ) (v1 w : V3) (x1 x2 x6 : ℝ)
    ,
          (fun t => v3DeforV1_p17 a v1 w x1 x2 x6 x6 (x2 - t)) =
          (fun x3 => v3DeforV1_p17 a v1 w x1 x2 x6 x6 x3) ∘ (fun t => x2 - t)
    ) ∧
    -- 50. V_DEFORMATION_V3_DEFOR_p34 (LA34:2541; HOL `V_DEFORMATION_V3_DEFOR`)
    (∀ (w : ℕ → V3) (x1 x2 x6 t : ℝ) (v1 v2 : V3)
    ,
          Set.range (fun i => v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 (w i) t) =
          (fun v => v3DeforV4_p34 (-1) x1 x2 x6 v1 v2 v t) '' Set.range w
    ) ∧
    -- 51. minWitness_p34 (LA34:727; no HOL anchor line in file docstring)
    (∀ {R : ℕ → ℝ → Prop} {T : Finset ℕ}
          (hmono : ∀ (i : ℕ) (e : ℝ), R i e → ∀ e' : ℝ, 0 < e' → e' ≤ e → R i e')
          (hne : T.Nonempty)
          (h : ∀ i ∈ T, ∃ e : ℝ, 0 < e ∧ R i e),
          ∃ e0 : ℝ, 0 < e0 ∧ ∀ i ∈ T, R i e0
    ) ∧
    -- 52. scsA_periodic_p34 (LA34:771; no HOL anchor line in file docstring)
    (∀ (s : ScsV39) (k : ℕ) (hs : isScsV39 s) (hkk : s.k = k)
          (l : ℕ),
          ∀ i, s.a l (i + k) = s.a l i
    ) :=
    ⟨BBS_IMP_CONVEX_LOCAL_FAN_p34, CROSS_LAGRANGE1_p34, DEFORMATION_SMALL_INTERVAL_p34,
      EQ_W_L_IN_BBS_p34, EXISTS_SMALL_LE_CONST_V1_p34, EXISTS_SMALL_LE_CONST_p34,
      EXISTS_SMALL_LT_CONST_V1_p34, EXISTS_SMALL_LT_CONST_p34,
      EYYPQDW_CONTINUOUS_LIFT_DIST_p34, @E_DEFORMATION_V3_DEFOR_p34, FUN_V3_DEFOR_p34,
      @F_DEFORMATION_V3_DEFOR_p34, MMs_periodic_p34, MOD_ADD_SUB_1_p34,
      NORM_POS_COLLINEAR_p34, UPS_X_POS_SEG_C_p34, UPS_X_POS_SEG_p34,
      V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1_TWO_CASES_p34, V3_DEFOR_EQ_IN_FF_AT_V1_SYM_V1_p34,
      V3_DEFOR_EQ_IN_FF_AT_V1_SYM_p34, V3_DEFOR_EQ_IN_FF_AT_V1_V1_TWO_CASES_p34,
      V3_DEFOR_EQ_IN_FF_AT_V1_V1_p34, V3_DEFOR_EQ_IN_FF_AT_V1_p34,
      V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_V1_TWO_CASES_p34, V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_V1_p34,
      V3_DEFOR_EQ_IN_FF_AT_V_ANY_SYM_p34, V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1_TWO_CASES_p34,
      V3_DEFOR_EQ_IN_FF_AT_V_ANY_V1_p34, V3_DEFOR_EQ_IN_FF_AT_V_ANY_p34,
      V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1_TWO_CASES_p34, V3_DEFOR_EQ_IN_FF_AT_W_SYM_V1_p34,
      V3_DEFOR_EQ_IN_FF_AT_W_SYM_p34, V3_DEFOR_EQ_IN_FF_AT_W_V1_TWO_CASES_p34,
      V3_DEFOR_EQ_IN_FF_AT_W_V1_p34, V3_DEFOR_EQ_IN_FF_AT_W_p34,
      V3_DEFOR_EQ_IN_FF_SYM_V1_TWO_CASES_p34, V3_DEFOR_EQ_IN_FF_SYM_V1_p34,
      V3_DEFOR_EQ_IN_FF_SYM_p34, V3_DEFOR_EQ_IN_FF_V1_TWO_CASES_p34,
      V3_DEFOR_EQ_IN_FF_V1_p34, V3_DEFOR_EQ_IN_FF_p34, V3_DEFOR_ID_p34,
      V3_DEFOR_RHO_NODE_AT_V1_V1_TWO_CASES_p34, V3_DEFOR_RHO_NODE_AT_V1_V1_p34,
      V3_DEFOR_RHO_NODE_AT_V1_p34, V3_DEFOR_RHO_NODE_V1_TWO_CASES_p34,
      V3_DEFOR_RHO_NODE_V1_p34, V3_DEFOR_RHO_NODE_p34, V3_DEFOR_V1_O_DEF_p34,
      @V_DEFORMATION_V3_DEFOR_p34, minWitness_p34, scsA_periodic_p34⟩

#print axioms la34_capstone_w1

end Kepler.Text
