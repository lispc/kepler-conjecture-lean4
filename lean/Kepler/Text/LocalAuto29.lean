/-
LocalAuto29 — the ninth micro-file bundle of the appendix-to-Local-Fan
wave (skeleton-first pass). Source: `scripts/local/HIJQAHA.hl`
(4145 ln, 6 `new_definition`s + 112 `prove` items), the terminal
5M2-exhaustion chain of the Local Fan appendix.

Sections (HOL order):
  A. `scs_5M2` edge/diag transfer kit: `SCS_5I1_STAB_DIAG_2h0` (to the
     `scs_5I2` diag-stab), `MM_5M2_IMP_MM_STAB_5I2`, the `2h0_sqrt8`
     window to `scs_5I3`, the edge-pin pair
     `SCS_5M2_EDGE_LE_2H0{,_IMP_0}` (a `> 2*h0` edge forces `l = 0`),
     `MM_5M2_IMP_MM_STAB_5I3`, `SCS_5I1_STAB_DIAG_sqrt8` (to the
     `scs_5M2` diag-stab).
  B. New concrete systems: `scs_5M3` (also carried by
     `Kepler.Text.LocalAuto20` as `scs5M3`; NEEDS merge — this file
     reuses that definition and does NOT restate it), `scs_3T4_prime`,
     `scs_4M6_prime`, `scs_4M7_prime`, `scs_3T1_prime` (via
     `scs_3T1_PRELIM_prime` + the `mk_unadorned_v39` equation), and
     `scs_4M8_prime`. Then `PSORT_5_EXPLICIT` (the 48-row psort table)
     and the `H_SCS_TAC` rewrite kit it feeds.
  C. Per-system `IS_SCS` / `BASIC` / `K` / `J` registries for
     5T1, 5M3, 3T4, 3T6', 3T1, 3T1', 3T4', 4M6', 4M5', 4M6', 4M4',
     4M3', 4M7, 4M7', 4M8, 4M8' (16 IS_SCS giants, 13 BASIC,
     13 K, 12 J).
  D. The `scs_5M3` diag-stab slice kit: `STAB_*_SCS`, the three
     `SCS_DIAG_SCS_5M3_*` computations, `SCS_5M3_SLICE_{02,03,24}`
     arrows, the `*_prime → plain` `BBs`/`MMs`/arrow bridges for
     3T4/4M6/3T1/4M7/4M8, `PROP_OPP_DIAG_5M3_{03,02}`,
     the `{stab_diag i j | diag 5 i j}` set expansions
     (`SET_STAB_5M3`, `EXPAND_STAB_DIAG_5M3`, `SET_EQ_DIAG_STAB_5M3`,
     `SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4`), and the finale
     `SCS_5M2_IMP_SCS_5T1`, `HIJ_STEP_1`, `HIJQAHA`.
  E. The 5M2 auxiliary bounds (`h0_LT_B_SCS_5M2`, `B_LE_CSTAB_5M2`,
     `B_LE_CSTAB_5M2_A_LT_B`, `CARD_SCS_M_5M2`, `SCS_M_5M2`),
     `JCYFMRP_V2/V3`, `ARC_222`, `xrr_le_1553{,_BB}`, `J_SCS_5M2_0`.

Encoding (inherits `Kepler.Text.Polytope` / `Kepler.Text.LocalAuto1`):
- HOL `real^3` <-> `V3`; `dist(v i, v j)` <-> `dist (v i) (v j)`;
  `vec 0` <-> `(0 : V3)`; `collinear` <-> `Collinear ℝ`.
- All toolkit defs live in `Kepler.Text.LocalAuto1` (`isScsV39`,
  `scsBasicV39`, `MMsV39`, `BBsV39`, `scsDiag`, `scsStabDiagV39`,
  `scsPropEquV39`, `scsOppV39`, `scsArrowV39`, `scsM`, `funlistV39`,
  `psort`, `xrr`, `main_nonlinear_terminal_v11`); `arcLength` is
  `Kepler.Text.PackingAuto18.arcLength`.
- `scs_k_v39 s` <-> `s.k`, `scs_J_v39 s i j` <-> `s.J i j`,
  `scs_a_v39`/`scs_b_v39` <-> `s.a`/`s.b`; `SUC n` <-> `n + 1`;
  `~(X = {})` <-> `X ≠ ∅`; `sqrt8` <-> `Real.sqrt 8`;
  `#15.53` <-> `15.53`.
- HOL defines `STAB_5M3_SCS` twice with identical statements
  (HL5 lines 2219 and 2354, the second shadowing the first); both
  bindings are ported (`STAB_5M3_SCS_p29`, `STAB_5M3_SCS_v2_p29`).
- HOL `check_completeness_claimA_concl` is an `Ineq.mk_tplate`
  registry template (not a portable statement); it is skipped here,
  consistent with the registry-twin convention of `LocalAuto27`
  (the `*_concl` axioms in `Kepler.Text.LocalAuto1` carry it).
- Same-wave note: `LocalAuto28`/`LocalAuto30-33` are NOT imported;
  nothing from this file depends on them (no `_p29` copies of
  other-wave material were needed beyond the `scs5M3` reuse above).
- No `native_decide`. Proved items: the mechanical registries
  (BASIC/K/J definitional folding, the `scsDiag` numeral checks,
  the `PSORT_5_EXPLICIT` table, the `scs_3T1_prime` equation, and
  `J_SCS_5M2_0`), plus 40 discharged sorries (see FILE MAP): the
  Section E `scs_5M2` table/`scs_M` registries, `ARC_222` (via
  PackingAuto18 `arclength2`), the Section A `BBs` edge/stab
  transfers (proved `STAB_BB`-pattern shim `stabBB_p29` + residue
  case work), the pure-table prime-to-plain `BBs` bridges, the
  `stab`-record set identities, the two `PROP_OPP_DIAG_5M3`
  definitional twins, and — 2026-09-19 pass — all 16 `SCS_*_IS_SCS`
  giants (LocalAuto22's proved `is_scs_adj_p22` csAdj machine plus a
  factored funlist skeleton `isScs_mkFunlist_p29` with 9/16-cell
  residue sweeps; the LA22 `is_scs_*_p22` twins of these are still
  `sorry`) and the three `STAB_*_SCS` diag-stab verifications (the
  proved LocalAuto20 `STAB_6I1_SCS` method at `k = 5`). Remaining 28
  sorries: the `MMs`-witness steps (blocked by the still-`sorry`
  `XWNHLMD_MM` kit — LocalAuto26:688), the arrow/slice compositions
  (`LKGRQUI_concl`/`YXIONXL3_concl` still pending in LocalAuto1;
  `FZIOTEF` still `sorry` in LocalAuto20), the `JCYFMRP`/`xrr` kit
  and the `main_nonlinear_terminal_v11` consumers — each carries a
  NEEDS note naming its blocker.

FILE MAP
  Definitions (`scs5M3` reused from `Kepler.Text.LocalAuto20`):
    `scs3T4Prime_p29` (HOL `scs_3T4_prime`), `scs4M6Prime_p29`,
    `scs4M7Prime_p29`, `scs3T1Prime_p29` (HOL `scs_3T1_prime`,
    defined through the `scs_3T1_PRELIM_prime` tuple so that the
    `mk_unadorned_v39` equation `scs3T1Prime_eq_p29` is `rfl`),
    `scs4M8Prime_p29`.
  Section A (5M2 transfer kit): `SCS_5I1_STAB_DIAG_2h0_p29`
    (DISCHARGED), `MM_5M2_IMP_MM_STAB_5I2_p29` (sorry; NEEDS
    `XWNHLMD_MM`-class `MMs` transfer, still `sorry` in
    LocalAuto26), `SCS_5I1_STAB_DIAG_2h0_sqrt8_p29` (DISCHARGED),
    `SCS_5M2_EDGE_LE_2H0_p29` (DISCHARGED),
    `SCS_5M2_EDGE_LE_2H0_IMP_0_p29` (DISCHARGED),
    `MM_5M2_IMP_MM_STAB_5I3_p29` (sorry; NEEDS `XWNHLMD_MM`),
    `SCS_5I1_STAB_DIAG_sqrt8_p29` (DISCHARGED).
  Section B: `PSORT_5_EXPLICIT_p29` (proved).
  Section C: `SCS_*_IS_SCS_p29` x16 (ALL DISCHARGED 2026-09-19:
    `SCS_5T1` via LocalAuto22's proved `is_scs_adj_p22` csAdj machine
    (its LA22 twin `is_scs_5T1_p22` left only the trivial `h5` side
    condition open); the other 15 funlist-table systems via the
    factored skeleton `isScs_mkFunlist_p29` + `funlist3/4_symm_p29`
    + 9/16-cell residue sweeps — 5M3, 3T1, 3T4, 3T6', 3T1', 3T4',
    4M3', 4M4', 4M5', 4M6', 4M7, 4M8 and the 4M6/4M7/4M8 primes; the
    LA22 `is_scs_*_p22` twins of these are still `sorry` so nothing
    was importable except the csAdj machine),
    `SCS_*_BASIC_p29` x13 (proved), `K_SCS_*_p29` x13 (proved),
    `J_SCS_*_p29` x12 (proved).
  Section D: `STAB_5I1_SCS_p29` (DISCHARGED 2026-09-19: the proved
    LocalAuto20 `STAB_6I1_SCS` 21-conjunct method at `k = 5` —
    `diag_not_edge_psort_p20` keeps the override off the edge pairs,
    `csAdj_adj_p22`/`periodic2_cs_adj_p22`/`csAdj_swap_p22` carry the
    csAdj residue work), `STAB_5I2_SCS_p29` (DISCHARGED; same
    method), `STAB_5M3_SCS_p29` (DISCHARGED; same method over the
    funlist tables — override invisible on edges via
    `stab5M3_edge_p29`, card set `{0}` as for `SCS_5M2_IS_SCS`),
    `STAB_5M3_SCS_v2_p29` (derived from `STAB_5M3_SCS_p29`; the
    HOL duplicate binding),
    `SCS_5M3_STAB_DIAG_sqrt8_p29` (DISCHARGED),
    `SCS_DIAG_SCS_5M3_{02,03,24}_p29` (proved),
    `MM_5M2_IMP_MM_STAB_5M3_p29` (sorry; NEEDS `XWNHLMD_MM`), the
    BB bridges `BB_{3T4,4M6,3T1,4M7,4M8}_prime_IMP_*_p29`
    (DISCHARGED), the MM/arrow bridges
    `MM_*_IMP_MM_*_p29` x5, `SCS_*_ARROW_MM_*_p29` x5 (sorry;
    NEEDS `SCS_*_IS_SCS` + `MMs` witnesses),
    `SCS_5M3_SLICE_{02,03,24}_p29` (sorry; NEEDS the slice kit),
    `SCS_5M3_{02,03,24}_ARROW_*_p29` (sorry; NEEDS FTRANS over
    the slices),
    `PROP_OPP_DIAG_5M3_{03,02}_p29` (DISCHARGED),
    `SET_STAB_5M3_p29`, `EXPAND_STAB_DIAG_5M3_p29` (DISCHARGED),
    `SET_EQ_DIAG_STAB_5M3_p29`,
    `SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29` (sorry; NEEDS
    `STAB_5M3_SCS` + `MMs` witnesses).
  Section E: `h0_LT_B_SCS_5M2_p29`, `B_LE_CSTAB_5M2_p29`,
    `B_LE_CSTAB_5M2_A_LT_B_p29`, `CARD_SCS_M_5M2_p29`,
    `SCS_M_5M2_p29` (DISCHARGED; the LocalAuto20 twin was itself
    still `sorry` at fill time, so discharged here directly),
    `JCYFMRP_V2_p29` (DISCHARGED 2026-11-12, lane jv23-w1),
    `JCYFMRP_V3_p29` (DISCHARGED 2026-11-13, lane tfitskc-w1:
    `JCYFMRP_p27` tight edge + `JCYFMRP_V2_p29`),
    `ARC_222_p29` (DISCHARGED via PackingAuto18 `arclength2`),
    `xrr_le_1553_p29`, `xrr_le_1553_BB_p29` (DISCHARGED
    2026-11-13, lane xrr1553-w1), `J_SCS_5M2_0_p29` (proved),
    `SCS_5M2_IMP_SCS_5T1_p29` (DISCHARGED 2026-11-14, lane
    scs5m2asm-w1; see the fill-wave note below), `HIJ_STEP_1_p29`,
    `HIJQAHA_p29` (DISCHARGED 2026-10-28, lane la29-hijqaha-w1).

  Fill-wave 2026-10-28 (lane la29-hijqaha-w1): +imports LocalAuto24,
  LocalAuto26, LocalAuto28 (BFS-checked acyclic w.r.t. this file).
  Discharged the three `MM_5M2_IMP_MM_STAB_*` transfers
  (`XWNHLMD_MM_p26` route; the 5I2 transfer moved to just below
  `STAB_5I2_SCS_p29` for declaration order), the five prime
  `MM_*_IMP_MM_*` bridges and the five `SCS_*_prime_ARROW_MM_*`
  arrows (`XWNHLMD_MM_p26` over the proved `BB_*_prime_IMP_scs_*`
  table bridges), `HIJ_STEP_1_p29` (true four-branch assembly) and
  `HIJQAHA_p29` (true `FZIOTEF_TRANS` assembly over `HIJ_STEP_1_p29`
  and the private `p29arrow_B_T`). Remaining 13 sorries, each with
  its blocker: `SCS_5M2_IMP_SCS_5T1_p29` (needs `scsGeneric` via
  `RRCWNSJ_p26`, still sorry in LocalAuto26, plus the
  `JCYFMRP_V2/V3` inputs and the terminal geometric assembly), the
  `scs_5M3` slice kit (`SCS_5M3_SLICE_{02,03,24}`,
  `SCS_5M3_{02,03,24}_ARROW_*`, `SET_EQ_DIAG_STAB_5M3{,_IMP_SCS_3_4}`;
  needs `LKGRQUI_concl`/`QKNVMLB*_concl`, still sorry in LocalAuto1)
  and the `xrr` monotone-envelope kit.

  Fill-wave 2026-10-28 (lane la29-slice-w2): the slice kit is closed
  natively. The three `SCS_5M3_SLICE_*_p29` arrows are `LKGRQUI_p27`
  (LocalAuto27:943, real engine body over the LA35 QKNVMLB donors) in
  the la18-slice-w1 assembly shape: `STAB_5M3_SCS_p29` supplies
  `isScsV39` of the stabilised source, the in-file diag lemmas supply
  `scsDiag`, and the `isScsSliceV39` slot is the six half-table
  identities `la29w2_half_*` (`ScsV39.mk.injEq` 10-field bashes over
  the `scsHalfSliceV39` override/residue mechanics vs the
  `scsPropEquV39`-rotated primes; same recipe as LocalAuto18's
  `la18slice_half_*`). The three `SCS_5M3_*_ARROW_*_p29` composites
  chain each slice through the proved `YXIONXL3` (LocalAuto12) +
  `la29w2_pe_pe` rotation identities + the five proved prime arrows.
  `SET_EQ_DIAG_STAB_5M3_p29` expands the diag set to the five
  representatives; the odd keys `(1,3)`/`(1,4)` route through a
  `scsOppV39` arrow - the LA1 blanket `YXIONXL2_concl` is NOT used;
  instead the LocalAuto33 twin (`OPP_IS_SCS_p33` + `YXIONXL2_p33`)
  is ported privately (`la29w2_opp_*`: LA33 imports this file, so the
  port is copies; the `MMs` slot is the proved FanBaseKit
  `MM_SCS_OPP_fb`, and `la29w2_oppArrow` is standard-three) and
  closes at the proved `PROP_OPP_DIAG_5M3_{02,03}_p29` targets.
  `SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29` is the `FZIOTEF_TRANS`
  over `SET_EQ_DIAG_STAB_5M3_p29` and the three composite arrows
  (HL HIJQAHA.hl:3299 route verbatim). `SCS_5M3_SLICE_03_p29` moved
  above `SCS_5M3_03_ARROW_3T1_4M7_p29` for declaration order (its
  old position held no forward references). No import changes
  (LA27/LA35 already in the cone via LocalAuto26).

  Fill-wave 2026-11-14 (lane scs5m2asm-w1): the LAST sorry of the
  file, `SCS_5M2_IMP_SCS_5T1_p29`, is discharged — the file is now
  in-file-sorry-free. Adds `import Kepler.Text.LocalAuto18`
  (acyclic both directions, BFS-checked: LA18's 110-file closure
  excludes LA29, LA29's 111-file closure excluded LA18). The
  assembly is the HOL HIJQAHA.hl:3579-3945 route restructured:
  genericity by `RRCWNSJ_p26`, one tight edge by `JCYFMRP_V3_p29`
  plus the `JLXFDMJ_ge4_p27` transfer (`scsM scs5M2 = {0}`), a
  three-way azimuth split proving `dist (v 0) (v 1) = 2` (the two
  `azim = pi` branches by `NUXCOEAv2_p28` at `(l, j) = (0, 4)` and
  `(1, 2)` with `coplanar_aff_gt_simple_p18`,
  `AZIM_COND_FOR_COPLANAR`, `convex_local_fan_azim_le_pi` and the
  `PROPERTIES_GENERIC_p29` pair instantiations; the `azim < pi`
  branch by `IUNBUIG_p18` with its `hdist` from JLXFDMJ and its
  `hxrr` bounds from `xrr_le_1553_BB_p29` at `3` and `1`), mod-5
  extension to all edges, the `BBsV39 scs5T1 v` case split over
  `csAdj` (annulus diameter bound for the diag upper side), and
  the `XWNHLMD_MM_p26` transport. Theorem axioms face = standard
  three; `HIJ_STEP_1_p29`/`HIJQAHA_p29` (its consumers) turn
  standard three as well.
-/

import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto18
import Kepler.Text.LocalAuto20
import Kepler.Text.LocalAuto24
import Kepler.Text.LocalAuto26
import Kepler.Text.LocalAuto28
import Kepler.Text.PackingAuto18
import Mathlib

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Section B0: the new concrete systems (HIJQAHA.hl:505-548) -/

/-- HOL `scs_3T4_prime` (HIJQAHA.hl:510). -/
noncomputable def scs3T4Prime_p29 : ScsV39 :=
  mkUnadornedV39 3 0.2759
    (funlistV39 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3)
    (funlistV39 [((0, 1), 2 * h0)] cstab 3)

/-- HOL `scs_4M6_prime` (HIJQAHA.hl:516). -/
noncomputable def scs4M6Prime_p29 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M7_prime` (HIJQAHA.hl:522). -/
noncomputable def scs4M7Prime_p29 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_3T1_PRELIM_prime` (HIJQAHA.hl:528): the raw `scs_v39` tuple
defining `scs_3T1_prime`. -/
noncomputable def scs3T1Prime_p29 : ScsV39 :=
  ScsV39.mk 3 0.11 (funlistV39 [((0, 1), cstab)] 2 3)
    (funlistV39 [((0, 1), cstab)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (fun _ _ => False) (fun _ => False) (fun _ => False) (fun _ => False)

/-- HOL `scs_3T1_prime` (HIJQAHA.hl:536): the `mk_unadorned_v39` equation. -/
theorem scs3T1Prime_eq_p29 : scs3T1Prime_p29 = mkUnadornedV39 3 0.11
    (funlistV39 [((0, 1), cstab)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3) := rfl

/-- HOL `scs_4M8_prime` (HIJQAHA.hl:545). -/
noncomputable def scs4M8Prime_p29 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)

/-- HOL `PSORT_5_EXPLICIT` (HIJQAHA.hl:552). -/
theorem PSORT_5_EXPLICIT_p29 :
    psort 5 (0, 0) = (0, 0) ∧ psort 5 (1, 1) = (1, 1) ∧
    psort 5 (2, 2) = (2, 2) ∧ psort 5 (3, 3) = (3, 3) ∧
    psort 5 (4, 4) = (4, 4) ∧ psort 5 (0, 1) = (0, 1) ∧
    psort 5 (0, 2) = (0, 2) ∧ psort 5 (0, 3) = (0, 3) ∧
    psort 5 (0, 4) = (0, 4) ∧ psort 5 (1, 0) = (0, 1) ∧
    psort 5 (1, 2) = (1, 2) ∧ psort 5 (1, 3) = (1, 3) ∧
    psort 5 (1, 4) = (1, 4) ∧ psort 5 (2, 0) = (0, 2) ∧
    psort 5 (2, 1) = (1, 2) ∧ psort 5 (2, 3) = (2, 3) ∧
    psort 5 (2, 4) = (2, 4) ∧ psort 5 (3, 0) = (0, 3) ∧
    psort 5 (3, 1) = (1, 3) ∧ psort 5 (3, 2) = (2, 3) ∧
    psort 5 (3, 4) = (3, 4) ∧ psort 5 (4, 0) = (0, 4) ∧
    psort 5 (4, 1) = (1, 4) ∧ psort 5 (4, 2) = (2, 4) ∧
    psort 5 (4, 3) = (3, 4) ∧ psort 5 (4, 5) = (0, 4) ∧
    psort 5 (3, 5) = (0, 3) ∧ psort 5 (2, 5) = (0, 2) ∧
    psort 5 (1, 5) = (0, 1) ∧ psort 5 (5, 1) = (0, 1) ∧
    psort 5 (5, 2) = (0, 2) ∧ psort 5 (5, 3) = (0, 3) ∧
    psort 5 (5, 4) = (0, 4) ∧ psort 5 (5, 5) = (0, 0) ∧
    psort 5 (5, 6) = (0, 1) ∧ psort 5 (5, 7) = (0, 2) ∧
    psort 5 (4, 6) = (1, 4) ∧ psort 5 (6, 4) = (1, 4) ∧
    psort 5 (6, 5) = (0, 1) ∧ psort 5 (6, 7) = (1, 2) ∧
    psort 5 (7, 5) = (0, 2) ∧ psort 5 (7, 6) = (1, 2) ∧
    psort 5 (7, 7) = (2, 2) ∧ psort 5 (6, 6) = (1, 1) ∧
    psort 4 (3, 4) = (0, 3) ∧ psort 3 (2, 0) = (0, 2) ∧
    psort 3 (2, 1) = (1, 2) ∧ psort 3 (1, 0) = (0, 1) := by
  simp only [psort]
  repeat' constructor

/-! ## Section A0: proved table-arithmetic helpers (HIJQAHA `FUNLIST_EXPLICIT`
lane): the residue case work the HOL `SCS_TAC` bag performed -/

private theorem penta_p29 (n : ℕ) :
    n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
  omega

private theorem funlist_mod5_p29 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (i j : ℕ) :
    funlistV39 data d 5 i j = funlistV39 data d 5 (i % 5) (j % 5) := by
  unfold funlistV39
  rw [PSORT_MOD 5 i j (by norm_num), Nat.mod_mod i 5, Nat.mod_mod j 5]

private theorem psort_mod5_p29 (a b : ℕ) :
    psort 5 (a, b % 5) = psort 5 (a, b) := by
  simp only [psort, Nat.mod_mod]

private theorem funlist_edge5_p29 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (i : ℕ) :
    funlistV39 data d 5 i (i + 1) = funlistV39 data d 5 (i % 5) (i % 5 + 1) := by
  unfold funlistV39
  rw [(PSORT_MOD 5 i (i + 1) (by norm_num)).symm,
    show (i + 1) % 5 = (i % 5 + 1) % 5 from (Nat.mod_add_mod i 5 1).symm,
    Nat.mod_mod i 5, psort_mod5_p29]

/-- Edge value of the `scs_5M2` b-table: `cstab` at the `(0,1)` edge,
`2*h0` on the other four edges. -/
private theorem b_edge_5M2_p29 (i : ℕ) :
    scs5M2.b i (i + 1) = if i % 5 = 0 then cstab else 2 * h0 := by
  simp only [scs5M2, mkUnadornedV39]
  show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
    ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i (i + 1) = _
  rw [funlist_edge5_p29]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
    simp only [hi] <;>
    simp [funlistV39, psort, assocdV39]

/-- Edge value of the `scs_5M2` a-table: constantly `2`. -/
private theorem a_edge_5M2_p29 (i : ℕ) : scs5M2.a i (i + 1) = 2 := by
  simp only [scs5M2, mkUnadornedV39]
  show funlistV39 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
    ((1, 4), cstab), ((2, 4), cstab)] 2 5 i (i + 1) = 2
  rw [funlist_edge5_p29]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
    simp only [hi] <;>
    simp [funlistV39, psort, assocdV39]

/-- DISCHARGE SHIM for the Section A stab transfers: LocalAuto20 `STAB_BB`
with `isScsV39 s` weakened to `s.k ≠ 0` (its only use in that proof);
proof identical to the LocalAuto20 original. -/
private theorem stabBB_p29 (s : ScsV39) (v : ℕ → V3) (i j : ℕ) (hk : s.k ≠ 0)
    (hd : dist (v i) (v j) ≤ cstab) (hbb : BBsV39 s v) :
    BBsV39 (scsStabDiagV39 s i j) v := by
  obtain ⟨h1, h2, h3, h4⟩ := hbb
  refine ⟨h1, h2, fun i' j' => ?_, h4⟩
  have hle := h3 i' j'
  simp only [scsStabDiagV39, mkUnadornedV39]
  constructor
  · exact hle.1
  · split
    · next hpeq =>
        rw [DIST_PSORT v s.k i j i' j' h2 hk hpeq]
        exact hd
    · exact hle.2

/-! ## Section A1: `BBs` transfer through the system comparisons
(HL SCS_TAC table-comparison lane, discharged by residue case work) -/

private theorem v_eq_of_mod5_p29 {v : ℕ → V3} (hper : Periodic v 5) {i j : ℕ}
    (h : i % 5 = j % 5) : v i = v j := by
  rw [periodic_mod_p20 hper i, periodic_mod_p20 hper j, h]

private theorem dist_eq_zero_mod5_p29 {v : ℕ → V3} (hper : Periodic v 5) {i j : ℕ}
    (h : i % 5 = j % 5) : dist (v i) (v j) = 0 := by
  rw [v_eq_of_mod5_p29 hper h, dist_self]

private theorem dist_edge_fwd_p29 {v : ℕ → V3} (hper : Periodic v 5) {i j : ℕ}
    (h : j % 5 = (i + 1) % 5) : dist (v i) (v j) = dist (v i) (v (i + 1)) := by
  rw [periodic_mod_p20 hper j, periodic_mod_p20 hper (i + 1), h]

private theorem dist_edge_bwd_p29 {v : ℕ → V3} (hper : Periodic v 5) {i j : ℕ}
    (h : (j + 1) % 5 = i % 5) : dist (v i) (v j) = dist (v j) (v (j + 1)) := by
  rw [dist_comm, periodic_mod_p20 hper i, periodic_mod_p20 hper (j + 1), h]

private theorem dist_key01_p29 {v : ℕ → V3} (hper : Periodic v 5) {i j : ℕ}
    (h : psort 5 (i, j) = (0, 1)) : dist (v i) (v j) = dist (v 0) (v 1) := by
  have hk01 : psort 5 (0, 1) = psort 5 (i, j) := by rw [h]; simp [psort]
  exact DIST_PSORT v 5 0 1 i j hper (by norm_num) hk01

/-- The `scs_5M2` b-table is `6` on every diagonal pair. -/
private theorem b5M2_diag6_p29 (i j : ℕ) (h1 : i % 5 ≠ j % 5)
    (h2 : j % 5 ≠ (i + 1) % 5) (h3 : (j + 1) % 5 ≠ i % 5) :
    scs5M2.b i j = 6 := by
  simp only [scs5M2, mkUnadornedV39]
  show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
    ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i j = 6
  have e1 : (i + 1) % 5 = (i % 5 + 1) % 5 := (Nat.mod_add_mod i 5 1).symm
  have e2 : (j + 1) % 5 = (j % 5 + 1) % 5 := (Nat.mod_add_mod j 5 1).symm
  simp only [e1, e2] at h2 h3 ⊢
  rw [funlist_mod5_p29 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
    ((1, 4), 6), ((2, 4), 6)] (2 * h0) i j]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;> omega

/-- `scs_5I2.a ≤ scs_5M2.a` pointwise. -/
private theorem a5I2_le_a5M2_p29 (i j : ℕ) : scs5I2.a i j ≤ scs5M2.a i j := by
  simp only [scs5I2, mkUnadornedV39, scs5M2, mkUnadornedV39]
  show csAdj 5 2 (Real.sqrt 8) i j ≤ funlistV39 [((0, 1), 2), ((0, 2), cstab),
    ((0, 3), cstab), ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5 i j
  unfold csAdj
  have e1 : (i + 1) % 5 = (i % 5 + 1) % 5 := (Nat.mod_add_mod i 5 1).symm
  have e2 : (j + 1) % 5 = (j % 5 + 1) % 5 := (Nat.mod_add_mod j 5 1).symm
  rw [e1, e2]
  rw [funlist_mod5_p29 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab),
    ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 i j]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [csAdj, funlistV39, psort, assocdV39] <;>
  first | omega | exact sqrt8_LE_CSTAB | norm_num [h0, cstab]

/-- `scs_5M3.a ≤ scs_5M2.a` off the `(0,1)` edge class (there the 5M3
lower bound `2*h0` beats `5M2`'s `2` and needs the edge hypothesis). -/
private theorem psort5_val_p29 (i j : ℕ) :
    psort 5 (i, j) =
      (if i % 5 ≤ j % 5 then (i % 5, j % 5) else (j % 5, i % 5)) := rfl

private theorem key01_ne_pair_p29 (i j : ℕ) (h : psort 5 (i, j) ≠ (0, 1)) :
    (i % 5 ≠ 0 ∨ j % 5 ≠ 1) ∧ (i % 5 ≠ 1 ∨ j % 5 ≠ 0) := by
  by_cases hle : i % 5 ≤ j % 5
  · have h1 : ¬(i % 5 = 0 ∧ j % 5 = 1) := by
      rintro ⟨hc1, hc2⟩
      exact h (by rw [psort5_val_p29, if_pos hle, hc1, hc2])
    have h2 : ¬(i % 5 = 1 ∧ j % 5 = 0) := by
      rintro ⟨hc1, hc2⟩
      exact absurd (show i % 5 ≤ j % 5 by omega) (by omega)
    refine ⟨?_, ?_⟩
    · by_cases hc1 : i % 5 = 0
      · right
        rintro hc2
        exact h1 ⟨hc1, hc2⟩
      · left
        exact hc1
    · by_cases hc2 : j % 5 = 0
      · left
        rintro hc1
        exact h2 ⟨hc1, hc2⟩
      · right
        exact hc2
  · have h1 : ¬(i % 5 = 0 ∧ j % 5 = 1) := by
      rintro ⟨hc1, hc2⟩
      exact absurd (show i % 5 ≤ j % 5 by omega) (by omega)
    have h2 : ¬(i % 5 = 1 ∧ j % 5 = 0) := by
      rintro ⟨hc1, hc2⟩
      exact h (by rw [psort5_val_p29, if_neg hle, hc2, hc1])
    refine ⟨?_, ?_⟩
    · by_cases hc1 : i % 5 = 0
      · right
        rintro hc2
        exact h1 ⟨hc1, hc2⟩
      · left
        exact hc1
    · by_cases hc2 : j % 5 = 0
      · left
        rintro hc1
        exact h2 ⟨hc1, hc2⟩
      · right
        exact hc2

private theorem psort_key01_ne_p29 (i j : ℕ) (hkey : psort 5 (i, j) = (0, 1)) :
    i % 5 ≠ j % 5 := by
  rintro cc
  have hval : psort 5 (i, j) = (i % 5, i % 5) := by
    rw [psort5_val_p29, ← cc]
    exact if_pos (le_refl _)
  rw [hval, Prod.mk.injEq] at hkey
  omega

private theorem a5M3_le_a5M2_off01_p29 (i j : ℕ)
    (hz1 : i % 5 ≠ 0 ∨ j % 5 ≠ 1) (hz2 : i % 5 ≠ 1 ∨ j % 5 ≠ 0) :
    scs5M3.a i j ≤ scs5M2.a i j := by
  simp only [scs5M3, mkUnadornedV39, scs5M2, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
    ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5 i j ≤
    funlistV39 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
      ((1, 4), cstab), ((2, 4), cstab)] 2 5 i j
  rw [funlist_mod5_p29 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
      ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 i j,
    funlist_mod5_p29 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
      ((1, 4), cstab), ((2, 4), cstab)] 2 i j]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

/-- The `scs_5I3.a` table is `2*h0 ≤ scs_5M2.a` off the `(0,1)` class. -/
private theorem a5I3_le_a5M2_off01_p29 (i j : ℕ)
    (hz1 : i % 5 ≠ 0 ∨ j % 5 ≠ 1) (hz2 : i % 5 ≠ 1 ∨ j % 5 ≠ 0) :
    scs5I3.a i j ≤ scs5M2.a i j := by
  simp only [scs5I3, mkUnadornedV39, scs5M2, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
    ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 i j ≤
    funlistV39 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
      ((1, 4), cstab), ((2, 4), cstab)] 2 5 i j
  rw [funlist_mod5_p29 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
      ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 i j,
    funlist_mod5_p29 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
      ((1, 4), cstab), ((2, 4), cstab)] 2 i j]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

/-- The `scs_5M2.b` bound transfers to `scs_5I3.b` off the `(0,1)` class
(there `5I3` demands `≤ sqrt8` directly). -/
private theorem b5M2_le_b5I3_off01_p29 (i j : ℕ)
    (hz1 : i % 5 ≠ 0 ∨ j % 5 ≠ 1) (hz2 : i % 5 ≠ 1 ∨ j % 5 ≠ 0) :
    scs5M2.b i j ≤ scs5I3.b i j := by
  simp only [scs5M2, mkUnadornedV39, scs5I3, mkUnadornedV39]
  show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
    ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i j ≤
    funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i j
  rw [funlist_mod5_p29 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) i j,
    funlist_mod5_p29 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) i j]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

/-- `scs_5I2.b` values by pair class. -/
private theorem b5I2_val_p29 (i j : ℕ) :
    scs5I2.b i j =
      if i % 5 = j % 5 then 0
      else if j % 5 = (i + 1) % 5 ∨ (j + 1) % 5 = i % 5 then 2 * h0 else 6 := by
  simp only [scs5I2, mkUnadornedV39, csAdj]

/-- `BBs scs_5M2 vv → BBs scs_5I2 vv` given the `2*h0` edge bounds. -/
private theorem bbs_5I2_of_bbs_5M2_p29 (v : ℕ → V3) (hbb : BBsV39 scs5M2 v)
    (he : ∀ i, dist (v i) (v (i + 1)) ≤ 2 * h0) : BBsV39 scs5I2 v := by
  obtain ⟨h1, h2, h3, h4⟩ := hbb
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  constructor
  · exact le_trans (a5I2_le_a5M2_p29 i j) hle1
  · rw [b5I2_val_p29]
    by_cases heq : i % 5 = j % 5
    · rw [if_pos heq, dist_eq_zero_mod5_p29 h2 heq]
    · by_cases hadj : j % 5 = (i + 1) % 5 ∨ (j + 1) % 5 = i % 5
      · rw [if_neg heq, if_pos hadj]
        rcases hadj with hadj | hadj
        · rw [dist_edge_fwd_p29 h2 hadj]; exact he i
        · rw [dist_edge_bwd_p29 h2 hadj]; exact he j
      · rw [b5M2_diag6_p29 i j heq
          (fun cc => hadj (Or.inl cc)) (fun cc => hadj (Or.inr cc))] at hle2
        rw [if_neg heq, if_neg hadj]
        exact hle2

/-- `scs_5I3.a` at the `(0,1)` class. -/
private theorem a5I3_key01_p29 (i j : ℕ) (hkey : psort 5 (i, j) = (0, 1)) :
    scs5I3.a i j = 2 * h0 := by
  simp only [scs5I3, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
    ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5 i j = 2 * h0
  unfold funlistV39
  have hne := psort_key01_ne_p29 i j hkey
  rw [if_neg hne, hkey]
  simp [assocdV39, List.map, psort]

/-- `scs_5I3.b` at the `(0,1)` class. -/
private theorem b5I3_key01_p29 (i j : ℕ) (hkey : psort 5 (i, j) = (0, 1)) :
    scs5I3.b i j = Real.sqrt 8 := by
  simp only [scs5I3, mkUnadornedV39]
  show funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
    ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i j = Real.sqrt 8
  unfold funlistV39
  have hne := psort_key01_ne_p29 i j hkey
  rw [if_neg hne, hkey]
  simp [assocdV39, List.map, psort]

/-- `scs_5M3.a` at the `(0,1)` class. -/
private theorem a5M3_key01_p29 (i j : ℕ) (hkey : psort 5 (i, j) = (0, 1)) :
    scs5M3.a i j = 2 * h0 := by
  simp only [scs5M3, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
    ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5 i j = 2 * h0
  unfold funlistV39
  have hne := psort_key01_ne_p29 i j hkey
  rw [if_neg hne, hkey]
  simp [assocdV39, List.map, psort]

/-- `BBs scs_5M2 vv → BBs scs_5I3 vv` given the edge window. -/
private theorem bbs_5I3_of_bbs_5M2_p29 (v : ℕ → V3) (hbb : BBsV39 scs5M2 v)
    (hlo : 2 * h0 ≤ dist (v 0) (v 1)) (hhi : dist (v 0) (v 1) ≤ Real.sqrt 8) :
    BBsV39 scs5I3 v := by
  obtain ⟨h1, h2, h3, h4⟩ := hbb
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  by_cases hkey : psort 5 (i, j) = (0, 1)
  · have hde := dist_key01_p29 h2 hkey
    rw [a5I3_key01_p29 i j hkey, b5I3_key01_p29 i j hkey]
    exact ⟨by rw [hde]; exact hlo, by rw [hde]; exact hhi⟩
  · obtain ⟨hz1, hz2⟩ := key01_ne_pair_p29 i j hkey
    exact ⟨le_trans (a5I3_le_a5M2_off01_p29 i j hz1 hz2) hle1,
      le_trans hle2 (b5M2_le_b5I3_off01_p29 i j hz1 hz2)⟩

/-- The `scs_5M3` and `scs_5M2` b-tables coincide. -/
private theorem b5M3_eq_b5M2_p29 (i j : ℕ) : scs5M3.b i j = scs5M2.b i j := rfl

/-- `BBs scs_5M2 vv → BBs scs_5M3 vv` given the `(0,1)`-edge lower bound. -/
private theorem bbs_5M3_of_bbs_5M2_p29 (v : ℕ → V3) (hbb : BBsV39 scs5M2 v)
    (hlo : 2 * h0 ≤ dist (v 0) (v 1)) : BBsV39 scs5M3 v := by
  obtain ⟨h1, h2, h3, h4⟩ := hbb
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  by_cases hkey : psort 5 (i, j) = (0, 1)
  · have hde := dist_key01_p29 h2 hkey
    rw [a5M3_key01_p29 i j hkey, b5M3_eq_b5M2_p29]
    exact ⟨by rw [hde]; exact hlo, hle2⟩
  · obtain ⟨hz1, hz2⟩ := key01_ne_pair_p29 i j hkey
    rw [b5M3_eq_b5M2_p29]
    exact ⟨le_trans (a5M3_le_a5M2_off01_p29 i j hz1 hz2) hle1, hle2⟩

/-! ## Section A: the `scs_5M2` transfer kit (HIJQAHA.hl:97-495) -/

/-- HOL `SCS_5I1_STAB_DIAG_2h0` (HIJQAHA.hl:97). DISCHARGED: the SCS_TAC
table expansion `5M2 → 5I2` (`bbs_5I2_of_bbs_5M2_p29`: `5I2.a ≤ 5M2.a`
pointwise, `5I2.b` edges from the `2*h0` hypothesis, diagonals from
`5M2.b = 6`) followed by the stab transfer (`stabBB_p29`, the proved
LocalAuto20 `STAB_BB` step). -/
theorem SCS_5I1_STAB_DIAG_2h0_p29 : ∀ (v : ℕ → V3) (i j : ℕ),
    BBsV39 scs5M2 v → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    (∀ i, dist (v i) (v (i + 1)) ≤ 2 * h0) →
    BBsV39 (scsStabDiagV39 scs5I2 i j) v := by
  intro v i j hbb _hdij hdist hed
  have hk5 : scs5I2.k = 5 := rfl
  exact stabBB_p29 scs5I2 v i j (by rw [hk5]; norm_num) hdist
    (bbs_5I2_of_bbs_5M2_p29 v hbb hed)

/-- HOL `SCS_5I1_STAB_DIAG_2h0_sqrt8` (HIJQAHA.hl:229). DISCHARGED: the
SCS_TAC table expansion `5M2 → 5I3` (`bbs_5I3_of_bbs_5M2_p29`: the
`(0,1)`-edge class pinned by the `2*h0 ≤ d ≤ sqrt8` window, other edges
by the `2*h0` hypothesis, diagonals by `5M2`) plus the stab transfer. -/
theorem SCS_5I1_STAB_DIAG_2h0_sqrt8_p29 : ∀ (v : ℕ → V3) (i j : ℕ),
    BBsV39 scs5M2 v → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    2 * h0 ≤ dist (v 0) (v 1) → dist (v 0) (v 1) ≤ Real.sqrt 8 →
    BBsV39 (scsStabDiagV39 scs5I3 i j) v := by
  intro v i j hbb _hdij hdist hlo hhi
  have hk5 : scs5I3.k = 5 := rfl
  exact stabBB_p29 scs5I3 v i j (by rw [hk5]; norm_num) hdist
    (bbs_5I3_of_bbs_5M2_p29 v hbb hlo hhi)

/-- HOL `SCS_5M2_EDGE_LE_2H0` (HIJQAHA.hl:379). DISCHARGED: residue case
work on the `scs_5M2` edge b-values (`b_edge_5M2_p29`): off vertex 0 the
edge bound is `2*h0`, contradicting `2*h0 <`. -/
theorem SCS_5M2_EDGE_LE_2H0_p29 : ∀ (v : ℕ → V3) (i j l : ℕ),
    BBsV39 scs5M2 v → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    2 * h0 < dist (v l) (v (l + 1)) → l % 5 ≠ 0 → False := by
  intro v i j l hbb _hd _hp hlt hne
  obtain ⟨-, -, hbnd, -⟩ := hbb
  have hle := hbnd l (l + 1)
  rw [b_edge_5M2_p29] at hle
  split_ifs at hle with hz
  · exact hne hz
  · exact absurd hlt (not_lt.2 hle.2)

/-- HOL `SCS_5M2_EDGE_LE_2H0_IMP_0` (HIJQAHA.hl:408). DISCHARGED: classical
contrapose of `SCS_5M2_EDGE_LE_2H0_p29` (the HL MESON step). -/
theorem SCS_5M2_EDGE_LE_2H0_IMP_0_p29 : ∀ (v : ℕ → V3) (i j l : ℕ),
    BBsV39 scs5M2 v → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    2 * h0 < dist (v l) (v (l + 1)) → l % 5 = 0 := by
  intro v i j l hbb hd hp hlt
  by_cases h : l % 5 = 0
  · exact h
  · exact (SCS_5M2_EDGE_LE_2H0_p29 v i j l hbb hd hp hlt h).elim

/-- `Periodic f n` lets one drop `m * n` summands off the index. -/
private theorem periodic_add_mul_p29 {α : Sort u} {f : ℕ → α} {n : ℕ}
    (hp : Periodic f n) (m i : ℕ) : f (i + m * n) = f i := by
  induction m with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hp (i + k * n), ih]

/-- A periodic family only depends on the index modulo the period. -/
private theorem periodic_mod_p29 {α : Sort u} {f : ℕ → α} {n : ℕ}
    (hp : Periodic f n) (i : ℕ) : f i = f (i % n) := by
  have h2 := periodic_add_mul_p29 hp (i / n) (i % n)
  rw [Nat.mul_comm (i / n) n] at h2
  have h4 : i % n + n * (i / n) = i := by
    have h3 := Nat.div_add_mod i n
    rw [Nat.add_comm (i % n) (n * (i / n))]
    exact h3
  rw [h4] at h2
  exact h2

/-- HOL `MM_5M2_IMP_MM_STAB_5I3` (HIJQAHA.hl:419). DISCHARGED: the
XWNHLMD_MM transfer (`LocalAuto26`) over the proved `BBs` stab transfer
`SCS_5I1_STAB_DIAG_2h0_sqrt8_p29`; the `l`-edge window moves to the `(0,1)`
edge by `SCS_5M2_EDGE_LE_2H0_IMP_0_p29` + `periodic_mod_p29`. -/
theorem MM_5M2_IMP_MM_STAB_5I3_p29 : ∀ (v : ℕ → V3) (i j l : ℕ),
    v ∈ MMsV39 scs5M2 → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    2 * h0 < dist (v l) (v (l + 1)) →
    dist (v l) (v (l + 1)) ≤ Real.sqrt 8 →
    MMsV39 (scsStabDiagV39 scs5I3 i j) ≠ ∅ := by
  intro v i j l hv hdij hdist hlt hhi
  refine XWNHLMD_MM_p26 scs5M2 (scsStabDiagV39 scs5I3 i j) v
    SCS_5M2_IS_SCS ((STAB_5I3_SCS i j hdij).1)
    SCS_5M2_BASIC ((STAB_5I3_SCS i j hdij).2) rfl hv ?_ (le_refl _)
  have hbb : BBsV39 scs5M2 v := MMS_IMP_BBS_p28 scs5M2 v hv
  have hp : Periodic v 5 := hbb.2.1
  have h05 : l % 5 = 0 := SCS_5M2_EDGE_LE_2H0_IMP_0_p29 v i j l hbb hdij hdist hlt
  have hshift : dist (v l) (v (l + 1)) = dist (v 0) (v 1) := by
    rw [periodic_mod_p29 hp l, periodic_mod_p29 hp (l + 1), h05]
    have h11 : (l + 1) % 5 = 1 := by rw [Nat.add_mod, h05]
    rw [h11]
  exact SCS_5I1_STAB_DIAG_2h0_sqrt8_p29 v i j hbb hdij hdist
    (by rw [← hshift]; exact hlt.le) (by rw [← hshift]; exact hhi)

/-- HOL `SCS_5I1_STAB_DIAG_sqrt8` (HIJQAHA.hl:452). DISCHARGED: the
stab-diag `BBs` transfer for a same-system stab — LocalAuto20's proved
`STAB_BB` step (importable, shape-matching modulo its `isScsV39 s`
hypothesis, whose only use is `s.k ≠ 0`; supplied here explicitly by the
`stabBB_p29` shim below). -/
theorem SCS_5I1_STAB_DIAG_sqrt8_p29 : ∀ (v : ℕ → V3) (i j : ℕ),
    BBsV39 scs5M2 v → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    Real.sqrt 8 ≤ dist (v 0) (v 1) →
    BBsV39 (scsStabDiagV39 scs5M2 i j) v := by
  intro v i j hbb _hdij hdist _hsqrt
  have hk5 : scs5M2.k = 5 := rfl
  exact stabBB_p29 scs5M2 v i j (by rw [hk5]; norm_num) hdist hbb

/-! ## Section C1: `is_scs_v39` verifications (HIJQAHA.hl:616-2067) -/

/-- Symmetry of the `funlist_v39` tables (`psort` is symmetric). -/
private theorem funlist_symm_p29 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (k i j : ℕ) :
    funlistV39 data d k i j = funlistV39 data d k j i := by
  unfold funlistV39
  rw [psort_swap_p20 k i j]
  by_cases h : i % k = j % k
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- Shared 21-conjunct skeleton for the funlist-table `is_scs_v39`
registries: everything except the numeric residue sweeps is generic
(the LocalAuto20 `SCS_5M2_IS_SCS` boilerplate, factored out). -/
private theorem isScs_mkFunlist_p29 {k : ℕ} {d : ℝ} {a b : ℕ → ℕ → ℝ}
    (hk3 : 3 ≤ k) (hk6 : k ≤ 6) (hd : d < 0.9)
    (hpa : Periodic2 a k) (hpb : Periodic2 b k)
    (hsymm : ∀ i j, a i j = a j i ∧ b i j = b j i)
    (hdom : ∀ i j, a i j ≤ b i j)
    (hdiag0 : ∀ i, a i i = 0)
    (h2a : ∀ i j, i < k ∧ j < k ∧ i ≠ j → 2 ≤ a i j)
    (hb3 : ∀ i, k = 3 → b i (i + 1) < 4)
    (hble : ∀ i, 3 < k → b i (i + 1) ≤ cstab)
    (hcard : {i | i < k ∧ (2 * h0 < b i (i + 1) ∨ 2 < a i (i + 1))}.ncard + k ≤ 6) :
    isScsV39 (mkUnadornedV39 k d a b) := by
  unfold isScsV39
  simp only [mkUnadornedV39]
  refine ⟨hd, hk3, hk6, periodic_empty k, periodic_empty k, periodic_empty k,
    periodic_empty k, hpa, hpa, hpb, hpb, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, hdiag0,
    h2a, hb3, hble, fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, hcard⟩
  · intro i j
    obtain ⟨h1, h2⟩ := hsymm i j
    exact ⟨h1, h1, h2, h2, trivial⟩
  · intro i j
    exact ⟨le_refl _, hdom i j, le_refl _⟩

/-- Paired table symmetry for the two funlist tables of a 3-row registry. -/
private theorem funlist3_symm_p29 (la lb : List ((ℕ × ℕ) × ℝ)) (da db : ℝ) :
    ∀ i j, funlistV39 la da 3 i j = funlistV39 la da 3 j i ∧
      funlistV39 lb db 3 i j = funlistV39 lb db 3 j i :=
  fun i j => ⟨funlist_symm_p29 _ _ _ _ _, funlist_symm_p29 _ _ _ _ _⟩

/-- Paired table symmetry for the two funlist tables of a 4-row registry. -/
private theorem funlist4_symm_p29 (la lb : List ((ℕ × ℕ) × ℝ)) (da db : ℝ) :
    ∀ i j, funlistV39 la da 4 i j = funlistV39 la da 4 j i ∧
      funlistV39 lb db 4 i j = funlistV39 lb db 4 j i :=
  fun i j => ⟨funlist_symm_p29 _ _ _ _ _, funlist_symm_p29 _ _ _ _ _⟩

/-- HOL `SCS_5T1_IS_SCS` (HIJQAHA.hl:616). DISCHARGED: `scs_5T1` is the
`cs_adj` system `mkUnadornedV39 5 0.616 (csAdj 5 2 cstab) (csAdj 5 2 6)`, so
the proved LocalAuto22 registry machine `is_scs_adj_p22` (transitively
visible via LocalAuto20) applies directly. The LocalAuto22 twin
`is_scs_5T1_p22` is itself this invocation with only its last side condition
`h5 : 3 < 5 → 2 ≤ 2*h0 ∧ 2 = 2` left open; it is closed here. -/
theorem SCS_5T1_IS_SCS_p29 : isScsV39 scs5T1 :=
  is_scs_adj_p22 5 0.616 2 cstab 2 6
    (by norm_num) (by norm_num) (by norm_num)
    (fun h => absurd h (by norm_num))
    (fun _ => le_cstab_two_p20)
    (by norm_num) le_cstab_two_p20 (by norm_num) (by norm_num [cstab])
    (fun _ => ⟨by norm_num [h0], rfl⟩)

/-- HOL `SCS_5M3_IS_SCS` (HIJQAHA.hl:688). DISCHARGED: direct 21-conjunct
`is_scs_v39` verification of the funlist tables, cloning the proved
LocalAuto20 `SCS_5M2_IS_SCS` method verbatim (identical b-table and `d`;
the a-table differs only at the `(0,1)` slot, `2 → 2*h0`). -/
theorem SCS_5M3_IS_SCS_p29 : isScsV39 scs5M3 := by
  unfold isScsV39 scs5M3 mkUnadornedV39
  dsimp only
  have pa : Periodic2 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
        ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5) 5 :=
    periodic2_funlist_p20 _ _ _
  have pb : Periodic2 (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
        ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5) 5 :=
    periodic2_funlist_p20 _ _ _
  refine ⟨by norm_num, by norm_num, by norm_num, periodic_empty 5, periodic_empty 5,
    periodic_empty 5, periodic_empty 5, pa, pa, pb, pb,
    fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ hj => False.elim hj,
    fun _ _ hj => False.elim hj, ?_⟩
  · intro i j
    simp only [funlistV39, psort]
    have hz1 : i % 5 < 5 := Nat.mod_lt i (by omega)
    have hz2 : j % 5 < 5 := Nat.mod_lt j (by omega)
    interval_cases i % 5 <;> interval_cases j % 5 <;> simp [assocdV39]
  · intro i j
    simp only [funlistV39, psort]
    refine ⟨le_refl _, ?_, le_refl _⟩
    have hz1 : i % 5 < 5 := Nat.mod_lt i (by omega)
    have hz2 : j % 5 < 5 := Nat.mod_lt j (by omega)
    interval_cases i % 5 <;> interval_cases j % 5 <;> simp [assocdV39] <;>
      norm_num [h0, cstab]
  · intro i; simp [funlistV39]
  · intro i j ⟨hik, hjk, hne⟩
    interval_cases i <;> interval_cases j <;>
      simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
  · intro i hk3
    omega
  · intro i hk5
    rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
        ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i (i + 1) (by omega),
      ← Nat.mod_add_mod i 5 1]
    have hz : i % 5 < 5 := Nat.mod_lt i (by omega)
    interval_cases i % 5 <;> simp [funlistV39, psort, assocdV39] <;>
      norm_num [h0, cstab]
  · have key : ∀ r : ℕ, r < 5 →
        ((2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
              ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 r ((r + 1) % 5) ∨
            2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
              ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5
              r ((r + 1) % 5)) ↔ r = 0) := by
      intro r hr
      interval_cases r <;>
        simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
        norm_num [h0, cstab]
    have hS : {i | i < 5 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6),
              ((0, 3), 6), ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5
              i (i + 1) ∨
            2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
              ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5
              i (i + 1))} = {0} := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
          ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i (i + 1) (by omega),
        ← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
          ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 5 1]
      rw [key (i % 5) (Nat.mod_lt i (by omega))]
      omega
    rw [hS]
    simp
    all_goals norm_num

/-- HOL `SCS_3T4_IS_SCS` (HIJQAHA.hl:780). DISCHARGED: direct 21-conjunct
verification via the `isScs_mkFunlist_p29` skeleton; the numeric residue
sweeps are the 9-cell `k = 3` case work. -/
theorem SCS_3T4_IS_SCS_p29 : isScsV39 scs3T4 := by
  refine isScs_mkFunlist_p29 (k := 3) (d := 0.2759)
    (a := funlistV39 [((0, 1), 2)] (2 * h0) 3)
    (b := funlistV39 [((0, 1), 2 * h0)] cstab 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist3_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      have hS : {i | i < 3 ∧ (2 * h0 < funlistV39 [((0, 1), 2 * h0)] cstab 3 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2)] (2 * h0) 3 i (i + 1))} = {1, 2} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2)] (2 * h0) 3 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 3 1]
        have key : ∀ r : ℕ, r < 3 →
            ((2 * h0 < funlistV39 [((0, 1), 2 * h0)] cstab 3 r ((r + 1) % 3) ∨
              2 < funlistV39 [((0, 1), 2)] (2 * h0) 3 r ((r + 1) % 3)) ↔ r = 1 ∨ r = 2) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 3) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)

/-- HOL `SCS_3T6_IS_SCS` (HIJQAHA.hl:853). DISCHARGED: `isScs_mkFunlist_p29`
skeleton + 9-cell residue sweeps. -/
theorem SCS_3T6_IS_SCS_p29 : isScsV39 scs3T6' := by
  refine isScs_mkFunlist_p29 (k := 3) (d := 0.4348)
    (a := funlistV39 [((0, 1), Real.sqrt 8), ((1, 2), Real.sqrt 8)] 2 3)
    (b := funlistV39 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist3_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        first | exact sqrt8_LE_CSTAB | norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        first | exact LE_sqrt8_2 | norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3 i (i + 1)
        (by omega), ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      have hS : {i | i < 3 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab)]
              (2 * h0) 3 i (i + 1) ∨
            2 < funlistV39 [((0, 1), Real.sqrt 8), ((1, 2), Real.sqrt 8)] 2 3
              i (i + 1))} = {0, 1} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3 i (i + 1)
          (by omega),
          ← funlist_mod_p20 [((0, 1), Real.sqrt 8), ((1, 2), Real.sqrt 8)] 2 3 i (i + 1)
          (by omega), ← Nat.mod_add_mod i 3 1]
        have key : ∀ r : ℕ, r < 3 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3
                r ((r + 1) % 3) ∨
              2 < funlistV39 [((0, 1), Real.sqrt 8), ((1, 2), Real.sqrt 8)] 2 3
                r ((r + 1) % 3)) ↔ r = 0 ∨ r = 1) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 3) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)

/-- HOL `SCS_3T1_prime_IS_SCS` (HIJQAHA.hl:912). DISCHARGED: via the
`scs_3T1_prime` equation (`scs3T1Prime_eq_p29`, `rfl`) and the
`isScs_mkFunlist_p29` skeleton + 9-cell residue sweeps. -/
theorem SCS_3T1_prime_IS_SCS_p29 : isScsV39 scs3T1Prime_p29 := by
  rw [scs3T1Prime_eq_p29]
  refine isScs_mkFunlist_p29 (k := 3) (d := 0.11)
    (a := funlistV39 [((0, 1), cstab)] 2 3)
    (b := funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist3_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      have hS : {i | i < 3 ∧ (2 * h0 < funlistV39 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) ∨
          2 < funlistV39 [((0, 1), cstab)] 2 3 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), cstab)] 2 3 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 3 1]
        have key : ∀ r : ℕ, r < 3 →
            ((2 * h0 < funlistV39 [((0, 1), cstab)] (2 * h0) 3 r ((r + 1) % 3) ∨
              2 < funlistV39 [((0, 1), cstab)] 2 3 r ((r + 1) % 3)) ↔ r = 0) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 3) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_singleton])

/-- HOL `SCS_3T1_IS_SCS` (HIJQAHA.hl:988). DISCHARGED: `isScs_mkFunlist_p29`
skeleton + 9-cell residue sweeps (the LA22 twin `is_scs_3T1_p22` is still
`sorry`; this is a direct verification, no import needed). -/
theorem SCS_3T1_IS_SCS_p29 : isScsV39 scs3T1 := by
  refine isScs_mkFunlist_p29 (k := 3) (d := 0.11)
    (a := funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (b := funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist3_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        first | exact sqrt8_LE_CSTAB | norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        first | exact LE_sqrt8_2 | norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      have hS : {i | i < 3 ∧ (2 * h0 < funlistV39 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) ∨
          2 < funlistV39 [((0, 1), Real.sqrt 8)] 2 3 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab)] (2 * h0) 3 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), Real.sqrt 8)] 2 3 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 3 1]
        have key : ∀ r : ℕ, r < 3 →
            ((2 * h0 < funlistV39 [((0, 1), cstab)] (2 * h0) 3 r ((r + 1) % 3) ∨
              2 < funlistV39 [((0, 1), Real.sqrt 8)] 2 3 r ((r + 1) % 3)) ↔ r = 0) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 3) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_singleton])

/-- HOL `SCS_3T4_prime_IS_SCS` (HIJQAHA.hl:1068). DISCHARGED:
`isScs_mkFunlist_p29` skeleton + 9-cell residue sweeps. -/
theorem SCS_3T4_prime_IS_SCS_p29 : isScsV39 scs3T4Prime_p29 := by
  refine isScs_mkFunlist_p29 (k := 3) (d := 0.2759)
    (a := funlistV39 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3)
    (b := funlistV39 [((0, 1), 2 * h0)] cstab 3)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist3_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 3 < 3 := Nat.mod_lt i (by omega)
      have h2 : j % 3 < 3 := Nat.mod_lt j (by omega)
      interval_cases i % 3 <;> interval_cases j % 3 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab])
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 3 1]
      have hz : i % 3 < 3 := Nat.mod_lt i (by omega)
      interval_cases i % 3 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by norm_num))
    (by
      have hS : {i | i < 3 ∧ (2 * h0 < funlistV39 [((0, 1), 2 * h0)] cstab 3 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3 i (i + 1))} = {1, 2} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), 2 * h0)] cstab 3 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 3 1]
        have key : ∀ r : ℕ, r < 3 →
            ((2 * h0 < funlistV39 [((0, 1), 2 * h0)] cstab 3 r ((r + 1) % 3) ∨
              2 < funlistV39 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3
                r ((r + 1) % 3)) ↔ r = 1 ∨ r = 2) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 3) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)

/-- HOL `SCS_4M6_IS_SCS` (HIJQAHA.hl:1140). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps. -/
theorem SCS_4M6_IS_SCS_p29 : isScsV39 scs4M6' := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M5_IS_SCS` (HIJQAHA.hl:1234). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps. -/
theorem SCS_4M5_IS_SCS_p29 : isScsV39 scs4M5' := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4 i (i + 1))} = {0, 2} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4 r ((r + 1) % 4)) ↔ r = 0 ∨ r = 2) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M6_prime_IS_SCS` (HIJQAHA.hl:1355). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps. -/
theorem SCS_4M6_prime_IS_SCS_p29 : isScsV39 scs4M6Prime_p29 := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M4_IS_SCS` (HIJQAHA.hl:1447). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps. -/
theorem SCS_4M4_IS_SCS_p29 : isScsV39 scs4M4' := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4 i (i + 1))} = {0, 1} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4 r ((r + 1) % 4)) ↔ r = 0 ∨ r = 1) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M3_IS_SCS` (HIJQAHA.hl:1548). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps. -/
theorem SCS_4M3_IS_SCS_p29 : isScsV39 scs4M3' := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8),
      ((1, 3), Real.sqrt 8)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        first | exact sqrt8_LE_CSTAB | exact sqrt8_LE_6 | norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        first | exact LE_sqrt8_2 | norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8),
      ((1, 3), Real.sqrt 8)] 2 4 i (i + 1))} = {0} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8),
      ((1, 3), Real.sqrt 8)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8),
      ((1, 3), Real.sqrt 8)] 2 4 r ((r + 1) % 4)) ↔ r = 0) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M7_IS_SCS` (HIJQAHA.hl:1649). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps (note the doubled `(1,3)` b-row, verbatim from the source). -/
theorem SCS_4M7_IS_SCS_p29 : isScsV39 scs4M7 := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1))} = {0, 1} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0 ∨ r = 1) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M7_prime_IS_SCS` (HIJQAHA.hl:1753). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps (doubled `(1,3)` b-row verbatim). -/
theorem SCS_4M7_prime_IS_SCS_p29 : isScsV39 scs4M7Prime_p29 := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1))} = {0, 1} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0 ∨ r = 1) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M8_IS_SCS` (HIJQAHA.hl:1855). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps (note the doubled `(1,3)` b-row, verbatim from the source). -/
theorem SCS_4M8_IS_SCS_p29 : isScsV39 scs4M8 := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1))} = {0, 2} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0 ∨ r = 2) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-- HOL `SCS_4M8_prime_IS_SCS` (HIJQAHA.hl:1959). DISCHARGED: direct 21-conjunct verification via the `isScs_mkFunlist_p29` skeleton + 16-cell residue sweeps (doubled `(1,3)` b-row verbatim). -/
theorem SCS_4M8_prime_IS_SCS_p29 : isScsV39 scs4M8Prime_p29 := by
  refine isScs_mkFunlist_p29 (k := 4) (d := 0.513)
    (a := funlistV39 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (b := funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)
    (by norm_num) (by norm_num) (by norm_num)
    (periodic2_funlist_p20 _ _ _) (periodic2_funlist_p20 _ _ _)
    (funlist4_symm_p29 _ _ _ _)
    (by
      intro i j
      simp only [funlistV39, psort]
      have h1 : i % 4 < 4 := Nat.mod_lt i (by omega)
      have h2 : j % 4 < 4 := Nat.mod_lt j (by omega)
      interval_cases i % 4 <;> interval_cases j % 4 <;> simp [assocdV39] <;>
        norm_num [h0, cstab])
    (by intro i; simp [funlistV39])
    (by
      rintro i j ⟨hik, hjk, hne⟩
      interval_cases i <;> interval_cases j <;>
        simp_all [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (fun i h => absurd h (by omega))
    (fun i _ => by
      rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
        ← Nat.mod_add_mod i 4 1]
      have hz : i % 4 < 4 := Nat.mod_lt i (by omega)
      interval_cases i % 4 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab])
    (by
      have hS : {i | i < 4 ∧ (2 * h0 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) ∨
          2 < funlistV39 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1))} = {0, 2} := by
        ext i
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 i (i + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i (i + 1) (by omega),
          ← Nat.mod_add_mod i 4 1]
        have key : ∀ r : ℕ, r < 4 →
            ((2 * h0 < funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4 r ((r + 1) % 4) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 r ((r + 1) % 4)) ↔ r = 0 ∨ r = 2) := by
          intro r hr
          interval_cases r <;>
            simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
            norm_num [h0, cstab]
        rw [key (i % 4) (Nat.mod_lt i (by omega))]
        omega
      rw [hS]
      simp [Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> omega)
/-! ## Section C2: `scs_basic_v39` (HIJQAHA.hl:2068-2112) -/

/-- HOL `SCS_5M3_BASIC` (HIJQAHA.hl:2068). -/
theorem SCS_5M3_BASIC_p29 : scsBasicV39 scs5M3 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_5T1_BASIC` (HIJQAHA.hl:2071). -/
theorem SCS_5T1_BASIC_p29 : scsBasicV39 scs5T1 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M6_prime_BASIC` (HIJQAHA.hl:2076). -/
theorem SCS_4M6_prime_BASIC_p29 : scsBasicV39 scs4M6Prime_p29 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M7_prime_BASIC` (HIJQAHA.hl:2079). -/
theorem SCS_4M7_prime_BASIC_p29 : scsBasicV39 scs4M7Prime_p29 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M4_BASIC` (HIJQAHA.hl:2082). -/
theorem SCS_4M4_BASIC_p29 : scsBasicV39 scs4M4' :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M7_BASIC` (HIJQAHA.hl:2086). -/
theorem SCS_4M7_BASIC_p29 : scsBasicV39 scs4M7 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M3_BASIC` (HIJQAHA.hl:2089). -/
theorem SCS_4M3_BASIC_p29 : scsBasicV39 scs4M3' :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M5_BASIC` (HIJQAHA.hl:2092). -/
theorem SCS_4M5_BASIC_p29 : scsBasicV39 scs4M5' :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_3T4_prime_BASIC` (HIJQAHA.hl:2095). -/
theorem SCS_3T4_prime_BASIC_p29 : scsBasicV39 scs3T4Prime_p29 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_3T6_BASIC` (HIJQAHA.hl:2098). -/
theorem SCS_3T6_BASIC_p29 : scsBasicV39 scs3T6' :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_3T1_prime_BASIC` (HIJQAHA.hl:2102). -/
theorem SCS_3T1_prime_BASIC_p29 : scsBasicV39 scs3T1Prime_p29 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M8_prime_BASIC` (HIJQAHA.hl:2105). -/
theorem SCS_4M8_prime_BASIC_p29 : scsBasicV39 scs4M8Prime_p29 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `SCS_4M8_BASIC` (HIJQAHA.hl:2109). -/
theorem SCS_4M8_BASIC_p29 : scsBasicV39 scs4M8 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-! ## Section C3: the `scs_k_v39` projections (HIJQAHA.hl:2113-2153) -/

/-- HOL `K_SCS_5M3` (HIJQAHA.hl:2113). -/
theorem K_SCS_5M3_p29 : scs5M3.k = 5 := rfl

/-- HOL `K_SCS_5T1` (HIJQAHA.hl:2116). -/
theorem K_SCS_5T1_p29 : scs5T1.k = 5 := rfl

/-- HOL `K_SCS_3T4_prime` (HIJQAHA.hl:2119). -/
theorem K_SCS_3T4_prime_p29 : scs3T4Prime_p29.k = 3 := rfl

/-- HOL `K_SCS_3T6` (HIJQAHA.hl:2122). -/
theorem K_SCS_3T6_p29 : scs3T6'.k = 3 := rfl

/-- HOL `K_SCS_4M4` (HIJQAHA.hl:2125). -/
theorem K_SCS_4M4_p29 : scs4M4'.k = 4 := rfl

/-- HOL `K_SCS_4M5` (HIJQAHA.hl:2128). -/
theorem K_SCS_4M5_p29 : scs4M5'.k = 4 := rfl

/-- HOL `K_SCS_4M3` (HIJQAHA.hl:2131). -/
theorem K_SCS_4M3_p29 : scs4M3'.k = 4 := rfl

/-- HOL `K_SCS_4M6_prime` (HIJQAHA.hl:2134). -/
theorem K_SCS_4M6_prime_p29 : scs4M6Prime_p29.k = 4 := rfl

/-- HOL `K_SCS_3T1_prime` (HIJQAHA.hl:2137). -/
theorem K_SCS_3T1_prime_p29 : scs3T1Prime_p29.k = 3 := rfl

/-- HOL `K_SCS_4M7_prime` (HIJQAHA.hl:2141). -/
theorem K_SCS_4M7_prime_p29 : scs4M7Prime_p29.k = 4 := rfl

/-- HOL `K_SCS_4M7` (HIJQAHA.hl:2144). -/
theorem K_SCS_4M7_p29 : scs4M7.k = 4 := rfl

/-- HOL `K_SCS_4M8_prime` (HIJQAHA.hl:2148). -/
theorem K_SCS_4M8_prime_p29 : scs4M8Prime_p29.k = 4 := rfl

/-- HOL `K_SCS_4M8` (HIJQAHA.hl:2151). -/
theorem K_SCS_4M8_p29 : scs4M8.k = 4 := rfl

/-! ## Section C4: the `scs_J_v39` emptiness registries (HIJQAHA.hl:2155-2193) -/

/-- HOL `J_SCS_3T4_prime` (HIJQAHA.hl:2155). -/
theorem J_SCS_3T4_prime_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T4Prime_p29 i).J i1 j = False := rfl

/-- HOL `J_SCS_4M4` (HIJQAHA.hl:2159). -/
theorem J_SCS_4M4_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M4' i).J i1 j = False := rfl

/-- HOL `J_SCS_4M3` (HIJQAHA.hl:2163). -/
theorem J_SCS_4M3_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M3' i).J i1 j = False := rfl

/-- HOL `J_SCS_4M5` (HIJQAHA.hl:2166). -/
theorem J_SCS_4M5_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M5' i).J i1 j = False := rfl

/-- HOL `J_SCS_4M6_prime` (HIJQAHA.hl:2169). -/
theorem J_SCS_4M6_prime_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M6Prime_p29 i).J i1 j = False := rfl

/-- HOL `J_SCS_3T1_prime` (HIJQAHA.hl:2172). -/
theorem J_SCS_3T1_prime_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T1Prime_p29 i).J i1 j = False := rfl

/-- HOL `J_SCS_3T1` (HIJQAHA.hl:2175). -/
theorem J_SCS_3T1_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T1 i).J i1 j = False := rfl

/-- HOL `J_SCS_3T6` (HIJQAHA.hl:2178). -/
theorem J_SCS_3T6_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs3T6' i).J i1 j = False := rfl

/-- HOL `J_SCS_4M7_prime` (HIJQAHA.hl:2181). -/
theorem J_SCS_4M7_prime_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M7Prime_p29 i).J i1 j = False := rfl

/-- HOL `J_SCS_4M7` (HIJQAHA.hl:2184). -/
theorem J_SCS_4M7_J_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M7 i).J i1 j = False := rfl

/-- HOL `J_SCS_4M8` (HIJQAHA.hl:2187). -/
theorem J_SCS_4M8_p29 (i i1 j : ℕ) :
    (scsPropEquV39 scs4M8 i).J i1 j = False := rfl

/-- HOL `J_SCS_4M8_prime1` (HIJQAHA.hl:2190): directly on `scs_4M8_prime`,
without the `scs_prop_equ_v39` wrapper. -/
theorem J_SCS_4M8_prime1_p29 (i1 j : ℕ) :
    scs4M8Prime_p29.J i1 j = False := rfl

/-! ## Section D1: diag-stab verifications and `scs_5M3` basics
(HIJQAHA.hl:2196-2363) -/

/-- HOL `STAB_5I1_SCS` (HIJQAHA.hl:2196). DISCHARGED: the LocalAuto20
`STAB_6I1_SCS` 21-conjunct verification method at `k = 5`: the `csAdj`
a-table is untouched and the b-table is overridden by `cstab` exactly on the
`psort`-slot of the diagonal pair `(i, j)`, which no edge pair hits
(`diag_not_edge_psort_p20`); the `csAdj 5 (2*h0) 6` edge value is `2*h0`
(`csAdj_adj_p22`), so the edge/card conjuncts survive the override. -/
theorem STAB_5I1_SCS_p29 (i j : ℕ) : scsDiag scs5I1.k i j →
    isScsV39 (scsStabDiagV39 scs5I1 i j) ∧ scsBasicV39 (scsStabDiagV39 scs5I1 i j) := by
  intro hd
  have hdd : scsDiag 5 i j := hd
  have hk1 : (1 : ℕ) < 5 := by norm_num
  have hE : ∀ p : ℕ, ¬(2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
        else csAdj 5 (2 * h0) 6 p (p + 1)) ∨ 2 < csAdj 5 2 (2 * h0) p (p + 1)) := by
    intro p h
    rcases h with hc | hc
    · rw [csAdj_adj_p22 (by norm_num : (1:ℕ) < 5)] at hc
      rw [if_neg (diag_not_edge_psort_p20 p hk1 hdd)] at hc
      exact lt_irrefl (2 * h0) hc
    · rw [csAdj_adj_p22 (by norm_num : (1:ℕ) < 5)] at hc
      exact lt_irrefl 2 hc
  constructor
  · unfold isScsV39
    simp only [scsStabDiagV39, mkUnadornedV39, scs5I1]
    refine ⟨by norm_num [dTame], by norm_num, by norm_num, periodic_empty 5,
      periodic_empty 5, periodic_empty 5, periodic_empty 5, periodic2_cs_adj_p22,
      periodic2_cs_adj_p22, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, ?_⟩
    · intro p q
      dsimp only
      have h6 : Periodic2 (csAdj 5 (2 * h0) 6) 5 := periodic2_cs_adj_p22
      simp only [show psort 5 (p + 5, q) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.1,
        show psort 5 (p, q + 5) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.2]
      exact ⟨rfl, rfl⟩
    · intro p q
      dsimp only
      have h6 : Periodic2 (csAdj 5 (2 * h0) 6) 5 := periodic2_cs_adj_p22
      simp only [show psort 5 (p + 5, q) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.1,
        show psort 5 (p, q + 5) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.2]
      exact ⟨rfl, rfl⟩
    · intro p q
      refine ⟨csAdj_swap_p22, csAdj_swap_p22, ?_, ?_⟩
      · have hps : psort 5 (q, p) = psort 5 (p, q) := psort_swap_p20 5 q p
        simp only [hps, csAdj_swap_p22] <;> rfl
      · have hps : psort 5 (q, p) = psort 5 (p, q) := psort_swap_p20 5 q p
        simp only [hps, csAdj_swap_p22]
        exact ⟨rfl, trivial⟩
    · intro p q
      refine ⟨le_refl _, ?_, le_refl _⟩
      show csAdj 5 2 (2 * h0) p q ≤ (if psort 5 (i, j) = psort 5 (p, q) then cstab
        else csAdj 5 (2 * h0) 6 p q)
      unfold csAdj
      split_ifs <;> norm_num [h0, cstab]
    · intro p
      simp [csAdj]
    · intro p q hpq
      obtain ⟨hp, hq, hne⟩ := hpq
      have e1 : p % 5 = p := Nat.mod_eq_of_lt hp
      have e2 : q % 5 = q := Nat.mod_eq_of_lt hq
      simp only [csAdj, e1, e2]
      split_ifs with hc
      · exact absurd (by rw [hc]) hne
      · norm_num
      · norm_num [h0]
    · intro p h3
      omega
    · intro p _
      show (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
          else csAdj 5 (2 * h0) 6 p (p + 1)) ≤ cstab
      rw [if_neg (diag_not_edge_psort_p20 p hk1 hdd)]
      rw [csAdj_adj_p22 (by norm_num : (1:ℕ) < 5)]
      exact two_h0_le_cstab_p20
    · show {p | p < 5 ∧ (2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
            else csAdj 5 (2 * h0) 6 p (p + 1)) ∨
          2 < csAdj 5 2 (2 * h0) p (p + 1))}.ncard + 5 ≤ 6
      have hEmp : {p | p < 5 ∧ (2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then
            cstab else csAdj 5 (2 * h0) 6 p (p + 1)) ∨
          2 < csAdj 5 2 (2 * h0) p (p + 1))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 (fun p hp => hE p hp.2)
      rw [hEmp, Set.ncard_empty]
      omega
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `STAB_5I2_SCS` (HIJQAHA.hl:2207). DISCHARGED: the `STAB_6I1_SCS`
method at `k = 5` (see `STAB_5I1_SCS_p29`), with `d = 0.616` and the
`csAdj 5 2 (Real.sqrt 8)` a-table. -/
theorem STAB_5I2_SCS_p29 (i j : ℕ) : scsDiag scs5I2.k i j →
    isScsV39 (scsStabDiagV39 scs5I2 i j) ∧ scsBasicV39 (scsStabDiagV39 scs5I2 i j) := by
  intro hd
  have hdd : scsDiag 5 i j := hd
  have hk1 : (1 : ℕ) < 5 := by norm_num
  have hE : ∀ p : ℕ, ¬(2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
        else csAdj 5 (2 * h0) 6 p (p + 1)) ∨ 2 < csAdj 5 2 (Real.sqrt 8) p (p + 1)) := by
    intro p h
    rcases h with hc | hc
    · rw [csAdj_adj_p22 (by norm_num : (1:ℕ) < 5)] at hc
      rw [if_neg (diag_not_edge_psort_p20 p hk1 hdd)] at hc
      exact lt_irrefl (2 * h0) hc
    · rw [csAdj_adj_p22 (by norm_num : (1:ℕ) < 5)] at hc
      exact lt_irrefl 2 hc
  constructor
  · unfold isScsV39
    simp only [scsStabDiagV39, mkUnadornedV39, scs5I2]
    refine ⟨by norm_num, by norm_num, by norm_num, periodic_empty 5,
      periodic_empty 5, periodic_empty 5, periodic_empty 5, periodic2_cs_adj_p22,
      periodic2_cs_adj_p22, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, ?_⟩
    · intro p q
      dsimp only
      have h6 : Periodic2 (csAdj 5 (2 * h0) 6) 5 := periodic2_cs_adj_p22
      simp only [show psort 5 (p + 5, q) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.1,
        show psort 5 (p, q + 5) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.2]
      exact ⟨rfl, rfl⟩
    · intro p q
      dsimp only
      have h6 : Periodic2 (csAdj 5 (2 * h0) 6) 5 := periodic2_cs_adj_p22
      simp only [show psort 5 (p + 5, q) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.1,
        show psort 5 (p, q + 5) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        h6 p q |>.2]
      exact ⟨rfl, rfl⟩
    · intro p q
      refine ⟨csAdj_swap_p22, csAdj_swap_p22, ?_, ?_⟩
      · have hps : psort 5 (q, p) = psort 5 (p, q) := psort_swap_p20 5 q p
        simp only [hps, csAdj_swap_p22] <;> rfl
      · have hps : psort 5 (q, p) = psort 5 (p, q) := psort_swap_p20 5 q p
        simp only [hps, csAdj_swap_p22]
        exact ⟨rfl, trivial⟩
    · intro p q
      refine ⟨le_refl _, ?_, le_refl _⟩
      show csAdj 5 2 (Real.sqrt 8) p q ≤ (if psort 5 (i, j) = psort 5 (p, q) then cstab
        else csAdj 5 (2 * h0) 6 p q)
      unfold csAdj
      split_ifs <;>
        first | exact sqrt8_LE_CSTAB | exact sqrt8_LE_6 | norm_num [h0, cstab]
    · intro p
      simp [csAdj]
    · intro p q hpq
      obtain ⟨hp, hq, hne⟩ := hpq
      have e1 : p % 5 = p := Nat.mod_eq_of_lt hp
      have e2 : q % 5 = q := Nat.mod_eq_of_lt hq
      simp only [csAdj, e1, e2]
      split_ifs with hc
      · exact absurd (by rw [hc]) hne
      · norm_num
      · exact LE_sqrt8_2
    · intro p h3
      omega
    · intro p _
      show (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
          else csAdj 5 (2 * h0) 6 p (p + 1)) ≤ cstab
      rw [if_neg (diag_not_edge_psort_p20 p hk1 hdd)]
      rw [csAdj_adj_p22 (by norm_num : (1:ℕ) < 5)]
      exact two_h0_le_cstab_p20
    · show {p | p < 5 ∧ (2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
            else csAdj 5 (2 * h0) 6 p (p + 1)) ∨
          2 < csAdj 5 2 (Real.sqrt 8) p (p + 1))}.ncard + 5 ≤ 6
      have hEmp : {p | p < 5 ∧ (2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then
            cstab else csAdj 5 (2 * h0) 6 p (p + 1)) ∨
          2 < csAdj 5 2 (Real.sqrt 8) p (p + 1))} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 (fun p hp => hE p hp.2)
      rw [hEmp, Set.ncard_empty]
      omega
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `MM_5M2_IMP_MM_STAB_5I2` (HIJQAHA.hl:209). DISCHARGED: the
XWNHLMD_MM transfer (`LocalAuto26`) over the proved `BBs` stab transfer
`SCS_5I1_STAB_DIAG_2h0_p29` (the `XWNHLMD_MM_p26`/`SGTRNAF_p27` route;
`MMS_IMP_BBS_p28` for the `BBs` drop from the `MMs` member). Positioned
after `STAB_5I2_SCS_p29`, on which its proof now depends. -/
theorem MM_5M2_IMP_MM_STAB_5I2_p29 : ∀ (v : ℕ → V3) (i j : ℕ),
    v ∈ MMsV39 scs5M2 → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    (∀ i, dist (v i) (v (i + 1)) ≤ 2 * h0) →
    MMsV39 (scsStabDiagV39 scs5I2 i j) ≠ ∅ := by
  intro v i j hv hdij hdist hed
  exact XWNHLMD_MM_p26 scs5M2 (scsStabDiagV39 scs5I2 i j) v
    SCS_5M2_IS_SCS ((STAB_5I2_SCS_p29 i j hdij).1)
    SCS_5M2_BASIC ((STAB_5I2_SCS_p29 i j hdij).2) rfl hv
    (SCS_5I1_STAB_DIAG_2h0_p29 v i j (MMS_IMP_BBS_p28 scs5M2 v hv) hdij hdist hed)
    (le_refl _)

/-- The stabbed `scs_5M3` b-table at an edge pair: the diagonal `psort`-key
never hits an edge key, so the override is invisible (`diag_not_edge_psort_p20`). -/
private theorem stab5M3_edge_p29 (i j p : ℕ) (hdd : scsDiag 5 i j) :
    (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
      else funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
        ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p (p + 1))
      = funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
        ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p (p + 1) :=
  if_neg (diag_not_edge_psort_p20 p (by norm_num) hdd)

/-- HOL `STAB_5M3_SCS` (HIJQAHA.hl:2219). DISCHARGED: direct 21-conjunct
`is_scs_v39` verification of the stabbed funlist tables — the a-table is the
`scs_5M3` a-table untouched, the b-table is overridden by `cstab` on the
`psort`-slot of `(i, j)` only (invisible on edge pairs,
`stab5M3_edge_p29`), so the residue sweeps are those of the proved
LocalAuto20 `SCS_5M2_IS_SCS` (identical b-table; a-table `(0,1)` slot
`2 → 2*h0`). -/
theorem STAB_5M3_SCS_p29 (i j : ℕ) : scsDiag scs5M3.k i j →
    isScsV39 (scsStabDiagV39 scs5M3 i j) ∧ scsBasicV39 (scsStabDiagV39 scs5M3 i j) := by
  intro hd
  have hdd : scsDiag 5 i j := hd
  have hk1 : (1 : ℕ) < 5 := by norm_num
  have pa : Periodic2 (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
        ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5) 5 :=
    periodic2_funlist_p20 _ _ _
  have pb : Periodic2 (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
        ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5) 5 :=
    periodic2_funlist_p20 _ _ _
  constructor
  · unfold isScsV39
    simp only [scsStabDiagV39, mkUnadornedV39, scs5M3]
    refine ⟨by norm_num, by norm_num, by norm_num, periodic_empty 5, periodic_empty 5,
      periodic_empty 5, periodic_empty 5, pa, pa, ?_, ?_,
      fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      fun _ _ hj => False.elim hj, fun _ _ hj => False.elim hj, ?_⟩
    · intro p q
      dsimp only
      simp only [show psort 5 (p + 5, q) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        pb p q |>.1,
        show psort 5 (p, q + 5) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        pb p q |>.2]
      exact ⟨rfl, rfl⟩
    · intro p q
      dsimp only
      simp only [show psort 5 (p + 5, q) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        pb p q |>.1,
        show psort 5 (p, q + 5) = psort 5 (p, q) by simp only [psort, Nat.add_mod_right],
        pb p q |>.2]
      exact ⟨rfl, rfl⟩
    · intro p q
      refine ⟨funlist_symm_p29 _ _ _ _ _, funlist_symm_p29 _ _ _ _ _, ?_, ?_, trivial⟩
      · have hps : psort 5 (q, p) = psort 5 (p, q) := psort_swap_p20 5 q p
        simp only [hps, funlist_symm_p29] <;> rfl
      · have hps : psort 5 (q, p) = psort 5 (p, q) := psort_swap_p20 5 q p
        simp only [hps, funlist_symm_p29] <;> rfl
    · intro p q
      refine ⟨le_refl _, ?_, le_refl _⟩
      show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
        ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5 p q ≤
        (if psort 5 (i, j) = psort 5 (p, q) then cstab
          else funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
            ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p q)
      split_ifs
      all_goals
        rw [funlist_mod5_p29 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
          ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 p q]
        try rw [funlist_mod5_p29 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
          ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) p q]
        rcases penta_p29 p with hp | hp | hp | hp | hp <;>
        rcases penta_p29 q with hq | hq | hq | hq | hq <;>
        simp only [hp, hq] <;>
        simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab]
    · intro p
      simp [funlistV39]
    · intro p q ⟨hp, hq, hne⟩
      interval_cases p <;> interval_cases q <;>
        simp_all [funlistV39, psort, assocdV39] <;> norm_num [h0, cstab]
    · intro p h3
      omega
    · intro p hk5
      show (if psort 5 (i, j) = psort 5 (p, p + 1) then cstab
        else funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
          ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p (p + 1)) ≤ cstab
      rw [stab5M3_edge_p29 i j p hdd,
        funlist_mod5_p29 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
          ((1, 4), 6), ((2, 4), 6)] (2 * h0) p (p + 1),
        ← Nat.mod_add_mod p 5 1]
      have hz : p % 5 < 5 := Nat.mod_lt p (by omega)
      interval_cases p % 5 <;> simp [funlistV39, psort, assocdV39] <;>
        norm_num [h0, cstab]
    · have key : ∀ r : ℕ, r < 5 →
          ((2 * h0 < funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
                ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 r ((r + 1) % 5) ∨
              2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
                ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5
                r ((r + 1) % 5)) ↔ r = 0) := by
        intro r hr
        interval_cases r <;>
          simp [funlistV39, psort, assocdV39, two_h0_lt_cstab_p20] <;>
          norm_num [h0, cstab]
      have hS : {p | p < 5 ∧ (2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then
              cstab else funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
                ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p (p + 1)) ∨
            2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
              ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5
              p (p + 1))} = {0} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        simp only [stab5M3_edge_p29 i j p hdd]
        rw [← funlist_mod_p20 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
            ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p (p + 1) (by omega),
          ← funlist_mod_p20 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
            ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5 p (p + 1) (by omega),
          ← Nat.mod_add_mod p 5 1]
        rw [key (p % 5) (Nat.mod_lt p (by omega))]
        omega
      show ({p | p < 5 ∧ (2 * h0 < (if psort 5 (i, j) = psort 5 (p, p + 1) then
              cstab else funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6),
                ((1, 3), 6), ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 p (p + 1)) ∨
            2 < funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
              ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 5
              p (p + 1))}.ncard + 5 ≤ 6)
      rw [hS]
      simp
      all_goals norm_num
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

/-- HOL `STAB_5M3_SCS` — the SHADOWING DUPLICATE binding (HIJQAHA.hl:2354):
identical statement re-proved in the source (the second `let` shadows the
first); ported as its own binding for faithfulness. -/
theorem STAB_5M3_SCS_v2_p29 : ∀ (i j : ℕ), scsDiag scs5M3.k i j →
    isScsV39 (scsStabDiagV39 scs5M3 i j) ∧ scsBasicV39 (scsStabDiagV39 scs5M3 i j) :=
  STAB_5M3_SCS_p29

/-- HOL `SCS_5M3_STAB_DIAG_sqrt8` (HIJQAHA.hl:2231). DISCHARGED: the
SCS_TAC table expansion `5M2 → 5M3` (`bbs_5M3_of_bbs_5M2_p29`: identical
b-tables, `5M3.a` dominating `5M2.a` off the `(0,1)` class with the
`sqrt8 ≤ d(0,1)` hypothesis pinning that class) plus the stab transfer. -/
theorem SCS_5M3_STAB_DIAG_sqrt8_p29 : ∀ (v : ℕ → V3) (i j : ℕ),
    BBsV39 scs5M2 v → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    Real.sqrt 8 ≤ dist (v 0) (v 1) →
    BBsV39 (scsStabDiagV39 scs5M3 i j) v := by
  intro v i j hbb _hdij hdist hlo
  have hk5 : scs5M3.k = 5 := rfl
  exact stabBB_p29 scs5M3 v i j (by rw [hk5]; norm_num) hdist
    (bbs_5M3_of_bbs_5M2_p29 v hbb (le_trans LE_sqrt8_2h0 hlo))

/-- HOL `SCS_DIAG_SCS_5M3_02` (HIJQAHA.hl:2305). -/
theorem SCS_DIAG_SCS_5M3_02_p29 : scsDiag scs5M3.k 0 2 := by
  rw [K_SCS_5M3_p29]
  unfold scsDiag
  decide

/-- HOL `SCS_DIAG_SCS_5M3_03` (HIJQAHA.hl:2309). -/
theorem SCS_DIAG_SCS_5M3_03_p29 : scsDiag scs5M3.k 0 3 := by
  rw [K_SCS_5M3_p29]
  unfold scsDiag
  decide

/-- HOL `SCS_DIAG_SCS_5M3_24` (HIJQAHA.hl:2313). -/
theorem SCS_DIAG_SCS_5M3_24_p29 : scsDiag scs5M3.k 2 4 := by
  rw [K_SCS_5M3_p29]
  unfold scsDiag
  decide

/-- HOL `MM_5M2_IMP_MM_STAB_5M3` (HIJQAHA.hl:2318). -/
theorem MM_5M2_IMP_MM_STAB_5M3_p29 : ∀ (v : ℕ → V3) (i j l : ℕ),
    v ∈ MMsV39 scs5M2 → scsDiag 5 i j → dist (v i) (v j) ≤ cstab →
    Real.sqrt 8 ≤ dist (v l) (v (l + 1)) →
    MMsV39 (scsStabDiagV39 scs5M3 i j) ≠ ∅ := by
  intro v i j l hv hdij hdist hlo
  refine XWNHLMD_MM_p26 scs5M2 (scsStabDiagV39 scs5M3 i j) v
    SCS_5M2_IS_SCS ((STAB_5M3_SCS_p29 i j hdij).1)
    SCS_5M2_BASIC ((STAB_5M3_SCS_p29 i j hdij).2) rfl hv ?_ (le_refl _)
  have hbb : BBsV39 scs5M2 v := MMS_IMP_BBS_p28 scs5M2 v hv
  have hp : Periodic v 5 := hbb.2.1
  have hlt : 2 * h0 < dist (v l) (v (l + 1)) :=
    lt_of_lt_of_le LT_sqrt8_2h0 hlo
  have hshift : dist (v l) (v (l + 1)) = dist (v 0) (v 1) := by
    rw [periodic_mod_p29 hp l, periodic_mod_p29 hp (l + 1)]
    have h05 : l % 5 = 0 := SCS_5M2_EDGE_LE_2H0_IMP_0_p29 v i j l hbb hdij hdist hlt
    rw [h05]
    have h11 : (l + 1) % 5 = 1 := by rw [Nat.add_mod, h05]
    rw [h11]
  exact SCS_5M3_STAB_DIAG_sqrt8_p29 v i j hbb hdij hdist
    (by rw [← hshift]; exact hlo)

/-! ## Section D2: prime-to-plain bridges and the `scs_5M3` slices
(HIJQAHA.hl:2365-3101) -/

/-! ### Proved prime-to-plain `BBs` table comparisons (HL SCS_TAC lane) -/

private theorem penta3_p29 (n : ℕ) :
    n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
  omega

private theorem penta4_p29 (n : ℕ) :
    n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
  omega

private theorem funlist_mod3_p29 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (i j : ℕ) :
    funlistV39 data d 3 i j = funlistV39 data d 3 (i % 3) (j % 3) := by
  unfold funlistV39
  rw [PSORT_MOD 3 i j (by norm_num), Nat.mod_mod i 3, Nat.mod_mod j 3]

private theorem funlist_mod4_p29 (data : List ((ℕ × ℕ) × ℝ)) (d : ℝ) (i j : ℕ) :
    funlistV39 data d 4 i j = funlistV39 data d 4 (i % 4) (j % 4) := by
  unfold funlistV39
  rw [PSORT_MOD 4 i j (by norm_num), Nat.mod_mod i 4, Nat.mod_mod j 4]

/-- `scs_3T1.a ≤ scs_3T1_prime.a` pointwise. -/
private theorem a3T1_le_p29 (i j : ℕ) : scs3T1.a i j ≤ scs3T1Prime_p29.a i j := by
  simp only [scs_3T1, mkUnadornedV39, scs3T1Prime_p29, mkUnadornedV39]
  show funlistV39 [((0, 1), Real.sqrt 8)] 2 3 i j ≤
    funlistV39 [((0, 1), cstab)] 2 3 i j
  rw [funlist_mod3_p29 [((0, 1), Real.sqrt 8)] 2 i j,
    funlist_mod3_p29 [((0, 1), cstab)] 2 i j]
  rcases penta3_p29 i with hi | hi | hi <;>
  rcases penta3_p29 j with hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | exact sqrt8_LE_CSTAB

private theorem b3T1_eq_p29 (i j : ℕ) : scs3T1Prime_p29.b i j = scs3T1.b i j := rfl

/-- `scs_3T4.a ≤ scs_3T4_prime.a` pointwise. -/
private theorem a3T4_le_p29 (i j : ℕ) : scs3T4.a i j ≤ scs3T4Prime_p29.a i j := by
  simp only [scs3T4, mkUnadornedV39, scs3T4Prime_p29, mkUnadornedV39]
  show funlistV39 [((0, 1), 2)] (2 * h0) 3 i j ≤
    funlistV39 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) 3 i j
  rw [funlist_mod3_p29 [((0, 1), 2)] (2 * h0) i j,
    funlist_mod3_p29 [((0, 1), 2), ((1, 2), cstab)] (2 * h0) i j]
  rcases penta3_p29 i with hi | hi | hi <;>
  rcases penta3_p29 j with hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

private theorem b3T4_eq_p29 (i j : ℕ) : scs3T4Prime_p29.b i j = scs3T4.b i j := rfl

/-- `scs_4M6'.a ≤ scs_4M6_prime.a` pointwise. -/
private theorem a4M6_le_p29 (i j : ℕ) : scs4M6'.a i j ≤ scs4M6Prime_p29.a i j := by
  simp only [scs4M6', mkUnadornedV39, scs4M6Prime_p29, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j ≤
    funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4 i j
  rw [funlist_mod4_p29 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 i j,
    funlist_mod4_p29 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 i j]
  rcases penta4_p29 i with hi | hi | hi | hi <;>
  rcases penta4_p29 j with hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

private theorem b4M6_eq_p29 (i j : ℕ) : scs4M6Prime_p29.b i j = scs4M6'.b i j := rfl

/-- `scs_4M7.a ≤ scs_4M7_prime.a` pointwise. -/
private theorem a4M7_le_p29 (i j : ℕ) : scs4M7.a i j ≤ scs4M7Prime_p29.a i j := by
  simp only [scs4M7, mkUnadornedV39, scs4M7Prime_p29, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i j ≤
    funlistV39 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i j
  rw [funlist_mod4_p29 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 i j,
    funlist_mod4_p29 [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 i j]
  rcases penta4_p29 i with hi | hi | hi | hi <;>
  rcases penta4_p29 j with hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

private theorem b4M7_eq_p29 (i j : ℕ) : scs4M7Prime_p29.b i j = scs4M7.b i j := rfl

/-- `scs_4M8.a ≤ scs_4M8_prime.a` pointwise. -/
private theorem a4M8_le_p29 (i j : ℕ) : scs4M8.a i j ≤ scs4M8Prime_p29.a i j := by
  simp only [scs4M8, mkUnadornedV39, scs4M8Prime_p29, mkUnadornedV39]
  show funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i j ≤
    funlistV39 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4 i j
  rw [funlist_mod4_p29 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 i j,
    funlist_mod4_p29 [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab),
      ((1, 3), cstab)] 2 i j]
  rcases penta4_p29 i with hi | hi | hi | hi <;>
  rcases penta4_p29 j with hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first | omega | norm_num [h0, cstab]

private theorem b4M8_eq_p29 (i j : ℕ) : scs4M8Prime_p29.b i j = scs4M8.b i j := rfl

/-- HOL `BB_3T4_prime_IMP_scs_3T4` (HIJQAHA.hl:2365). -/

theorem BB_3T4_prime_IMP_scs_3T4_p29 (v : ℕ → V3) (h : BBsV39 scs3T4Prime_p29 v) :
    BBsV39 scs3T4 v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  exact ⟨le_trans (a3T4_le_p29 i j) hle1, hle2.trans (le_of_eq (b3T4_eq_p29 i j))⟩
  -- DISCHARGED: table comparison (`a3T4_le_p29`; identical b-tables).

/-- HOL `MM_3T4_prime_IMP_MM_3T4` (HIJQAHA.hl:2378). -/
theorem MM_3T4_prime_IMP_MM_3T4_p29 (v : ℕ → V3) :
    v ∈ MMsV39 scs3T4Prime_p29 → MMsV39 scs3T4 ≠ ∅ := by
  intro hv
  exact XWNHLMD_MM_p26 scs3T4Prime_p29 scs3T4 v
    SCS_3T4_prime_IS_SCS_p29 SCS_3T4_IS_SCS_p29
    SCS_3T4_prime_BASIC_p29 SCS_3T4_BASIC rfl hv
    (BB_3T4_prime_IMP_scs_3T4_p29 v (MMS_IMP_BBS_p28 scs3T4Prime_p29 v hv))
    (le_refl _)
  -- DISCHARGED: HL MESON over `SCS_3T4_IS_SCS`, `K_SCS_3T4{,_prime}`,
  -- membership, and `BB_3T4_prime_IMP_scs_3T4` — the `XWNHLMD_MM_p26`
  -- transfer over the proved table-comparison `BBs` bridge.

/-- HOL `SCS_3T4_prime_ARROW_MM_3T4` (HIJQAHA.hl:2390). -/
theorem SCS_3T4_prime_ARROW_MM_3T4_p29 :
    scsArrowV39 {scs3T4Prime_p29} {scs3T4} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact SCS_3T4_IS_SCS_p29
  · by_cases hE : MMsV39 scs3T4Prime_p29 = ∅
    · exact Or.inl (fun s hs => by
        rw [Set.mem_singleton_iff] at hs
        subst hs
        exact hE)
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact Or.inr ⟨scs3T4, Set.mem_singleton _, MM_3T4_prime_IMP_MM_3T4_p29 v hv⟩
  -- DISCHARGED: HL `SCS_TAC` + the two preceding bridges.

/-- HOL `BB_4M6_prime_IMP_scs_4M6` (HIJQAHA.hl:2415). -/
theorem BB_4M6_prime_IMP_scs_4M6_p29 (v : ℕ → V3) (h : BBsV39 scs4M6Prime_p29 v) :
    BBsV39 scs4M6' v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  exact ⟨le_trans (a4M6_le_p29 i j) hle1, hle2.trans (le_of_eq (b4M6_eq_p29 i j))⟩
  -- DISCHARGED: table comparison (`a4M6_le_p29`; identical b-tables).

/-- HOL `MM_4M6_prime_IMP_MM_4M6` (HIJQAHA.hl:2436). -/
theorem MM_4M6_prime_IMP_MM_4M6_p29 (v : ℕ → V3) :
    v ∈ MMsV39 scs4M6Prime_p29 → MMsV39 scs4M6' ≠ ∅ := by
  intro hv
  exact XWNHLMD_MM_p26 scs4M6Prime_p29 scs4M6' v
    SCS_4M6_prime_IS_SCS_p29 SCS_4M6_IS_SCS_p29
    SCS_4M6_prime_BASIC_p29 SCS_4M6_BASIC rfl hv
    (BB_4M6_prime_IMP_scs_4M6_p29 v (MMS_IMP_BBS_p28 scs4M6Prime_p29 v hv))
    (le_refl _)
  -- DISCHARGED: HL MESON over `SCS_4M6_IS_SCS`, `K_SCS_4M6{,_prime}`,
  -- membership, and `BB_4M6_prime_IMP_scs_4M6` — the `XWNHLMD_MM_p26`
  -- transfer over the proved table-comparison `BBs` bridge.

/-- HOL `SCS_4M6_prime_ARROW_MM_4M6` (HIJQAHA.hl:2449). -/
theorem SCS_4M6_prime_ARROW_MM_4M6_p29 :
    scsArrowV39 {scs4M6Prime_p29} {scs4M6'} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact SCS_4M6_IS_SCS_p29
  · by_cases hE : MMsV39 scs4M6Prime_p29 = ∅
    · exact Or.inl (fun s hs => by
        rw [Set.mem_singleton_iff] at hs
        subst hs
        exact hE)
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact Or.inr ⟨scs4M6', Set.mem_singleton _, MM_4M6_prime_IMP_MM_4M6_p29 v hv⟩
  -- DISCHARGED: HL `SCS_TAC` + the two preceding bridges.

/-! ## Set-membership helpers for the half-slice overrides -/

private theorem la29w2_pair_eq02 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 2} ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h2 : (2 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h2
    rcases h0 with ha | ha <;> rcases h2 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem la29w2_pair_eq03 {a b : ℕ} :
    ({a, b} : Set ℕ) = {0, 3} ↔ (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) := by
  constructor
  · intro h
    have h0 : (0 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    have h3 : (3 : ℕ) ∈ ({a, b} : Set ℕ) := by rw [h]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h3
    rcases h0 with ha | ha <;> rcases h3 with hb | hb <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ext t <;> simp <;> omega

private theorem la29w2_sing_ne02 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 2}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h2 : (2 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h2
  omega

private theorem la29w2_sing_ne03 (a : ℕ) : ¬(({a} : Set ℕ) = {0, 3}) := by
  intro h
  have h0 : (0 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  have h3 : (3 : ℕ) ∈ ({a} : Set ℕ) := by rw [h]; simp
  simp only [Set.mem_singleton_iff] at h0 h3
  omega

/-! ## propEqu composition over mkUnadorned records -/

private theorem la29w2_pe_pe (k : ℕ) (hk0 : k ≠ 0) (d : ℝ) (da db : List ((ℕ × ℕ) × ℝ))
    (va vb : ℝ) (i r : ℕ) (hir : i + r = k) :
    scsPropEquV39 (scsPropEquV39 (mkUnadornedV39 k d (funlistV39 da va k)
        (funlistV39 db vb k)) i) r
      = mkUnadornedV39 k d (funlistV39 da va k) (funlistV39 db vb k) := by
  have hfl : ∀ (g : List ((ℕ × ℕ) × ℝ)) (w : ℝ) (x y : ℕ),
      funlistV39 g w k (k + x) (k + y) = funlistV39 g w k x y := by
    intro g w x y
    have e1 : (k + x) % k = x % k := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    have e2 : (k + y) % k = y % k := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    rw [← funlist_mod_p20 g w k (k + x) (k + y) hk0, e1, e2,
      funlist_mod_p20 g w k x y hk0]
  rw [scsPropEquV39, scsPropEquV39, mkUnadornedV39]
  rw [ScsV39.mk.injEq]
  have hshift : ∀ x : ℕ, i + (r + x) = k + x := by
    intro x
    rw [← Nat.add_assoc, hir]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x y
    show funlistV39 da va k (i + (r + x)) (i + (r + y)) = funlistV39 da va k x y
    rw [hshift x, hshift y, hfl]
  · funext x y
    show funlistV39 da va k (i + (r + x)) (i + (r + y)) = funlistV39 da va k x y
    rw [hshift x, hshift y, hfl]
  · funext x y
    show funlistV39 db vb k (i + (r + x)) (i + (r + y)) = funlistV39 db vb k x y
    rw [hshift x, hshift y, hfl]
  · funext x y
    show funlistV39 db vb k (i + (r + x)) (i + (r + y)) = funlistV39 db vb k x y
    rw [hshift x, hshift y, hfl]
  · funext x y
    rfl
  · rfl
  · rfl
  · rfl

private theorem la29w2_arrow_lift {a b b' : ScsV39} (h : scsArrowV39 {a} {b'})
    (heq : b' = b) : scsArrowV39 {a} {b} := by rw [← heq]; exact h

private theorem la29w2_pair_union (x y : ScsV39) : ({x, y} : Set ScsV39) = {x} ∪ {y} := by
  ext t
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]

private theorem la29w2_pair_union_arrow {a b c d : ScsV39}
    (h1 : scsArrowV39 {a} {b}) (h2 : scsArrowV39 {c} {d}) :
    scsArrowV39 {a, c} {b, d} := by
  rw [la29w2_pair_union b d, la29w2_pair_union a c]
  exact FZIOTEF_UNION _ _ _ _ h1 h2

private theorem la29w2_arrow_tgt (S T T' : Set ScsV39) (h : scsArrowV39 S T)
    (heq : T = T') : scsArrowV39 S T' := by rw [← heq]; exact h


/-! ## The six half-slice table identities -/

private theorem la29w2_half_02_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5M3 0 2) 0 2 0.2759 False =
      scsPropEquV39 scs3T4Prime_p29 2 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs3T4Prime_p29, scs5M3]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (2 + i) % 3 = (i % 3 + 2) % 3 := by omega
    have e2 : (2 + j) % 3 = (j % 3 + 2) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (2 + i) (2 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la29w2_half_02_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5M3 0 2) 2 0 0.513 False =
      scsPropEquV39 scs4M6Prime_p29 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M6Prime_p29, scs5M3]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la29w2_half_03_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5M3 0 3) 0 3 0.513 False =
      scsPropEquV39 scs4M7Prime_p29 1 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M7Prime_p29, scs5M3]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 4 = (i % 4 + 1) % 4 := by omega
    have e2 : (1 + j) % 4 = (j % 4 + 1) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la29w2_half_03_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5M3 0 3) 3 0 0.11 False =
      scsPropEquV39 scs3T1Prime_p29 1 := by
  rw [scs3T1Prime_eq_p29]
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs5M3]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la29w2_half_24_lo :
    scsHalfSliceV39 (scsStabDiagV39 scs5M3 2 4) 2 4 0.11 False =
      scsPropEquV39 scs3T1Prime_p29 1 := by
  rw [scs3T1Prime_eq_p29]
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs5M3]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi3 : i % 3 < 3 := Nat.mod_lt i (by omega)
    have hj3 : j % 3 < 3 := Nat.mod_lt j (by omega)
    have e1 : (1 + i) % 3 = (i % 3 + 1) % 3 := by omega
    have e2 : (1 + j) % 3 = (j % 3 + 1) % 3 := by omega
    rw [← funlist_mod_p20 _ _ _ (1 + i) (1 + j) (by omega), e1, e2]
    have hc : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hd : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h <;> rcases hd with h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq02, la29w2_sing_ne02,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 3, j % 3} : Set ℕ) = {0, 2} <;> simp [h]
  · rfl
  · rfl
  · rfl

private theorem la29w2_half_24_hi :
    scsHalfSliceV39 (scsStabDiagV39 scs5M3 2 4) 4 2 0.513 False =
      scsPropEquV39 scs4M8Prime_p29 3 := by
  simp only [scsHalfSliceV39, scsStabDiagV39, mkUnadornedV39, scsPropEquV39,
    Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd, scs4M8Prime_p29, scs5M3]
  rw [ScsV39.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (3 + i) % 4 = (i % 4 + 3) % 4 := by omega
    have e2 : (3 + j) % 4 = (j % 4 + 3) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (3 + i) (3 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (3 + i) % 4 = (i % 4 + 3) % 4 := by omega
    have e2 : (3 + j) % 4 = (j % 4 + 3) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (3 + i) (3 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (3 + i) % 4 = (i % 4 + 3) % 4 := by omega
    have e2 : (3 + j) % 4 = (j % 4 + 3) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (3 + i) (3 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    have hi4 : i % 4 < 4 := Nat.mod_lt i (by omega)
    have hj4 : j % 4 < 4 := Nat.mod_lt j (by omega)
    have e1 : (3 + i) % 4 = (i % 4 + 3) % 4 := by omega
    have e2 : (3 + j) % 4 = (j % 4 + 3) % 4 := by omega
    rw [← funlist_mod_p20 _ _ _ (3 + i) (3 + j) (by omega), e1, e2]
    have hc : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hd : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hc with h | h | h | h <;> rcases hd with h' | h' | h' | h' <;>
      simp only [h, h'] <;>
      simp [funlistV39, psort, assocdV39, la29w2_pair_eq03, la29w2_sing_ne03,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  · funext i j
    by_cases h : ({i % 4, j % 4} : Set ℕ) = {0, 3} <;> simp [h]
  · rfl
  · rfl
  · rfl

/-- HOL `SCS_5M3_SLICE_02` (HIJQAHA.hl:2475): the 0-2 diag-stab of
`scs_5M3` arrows to the pair of prop-equa slices. -/
theorem SCS_5M3_SLICE_02_p29 :
    scsArrowV39 {scsStabDiagV39 scs5M3 0 2}
      {scsPropEquV39 scs3T4Prime_p29 2, scsPropEquV39 scs4M6Prime_p29 1} := by
  have mkjF : (scsPropEquV39 scs3T4Prime_p29 2).J 0
      ((scsPropEquV39 scs3T4Prime_p29 2).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5M3 0 2)
      (scsPropEquV39 scs3T4Prime_p29 2) (scsPropEquV39 scs4M6Prime_p29 1) 0 2 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la29w2_half_02_lo.symm, la29w2_half_02_hi.symm⟩
    · show (0.2759 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.2759 + 0.513
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5M3 0 2) (scsPropEquV39 scs3T4Prime_p29 2)
    (scsPropEquV39 scs4M6Prime_p29 1) 0 2 0 0 True
    (STAB_5M3_SCS_p29 0 2 SCS_DIAG_SCS_5M3_02_p29).1 SCS_DIAG_SCS_5M3_02_p29 hsl
  -- DISCHARGES: HL `is_scs_slice_v39` verification plus the slice
  -- arrow machinery (`SLICE_IS_UNADORNED`, `LKGRQUI` kit).

/-- HOL `SCS_5M3_02_ARROW_3T4_4M6` (HIJQAHA.hl:2594). -/
theorem SCS_5M3_02_ARROW_3T4_4M6_p29 :
    scsArrowV39 {scsStabDiagV39 scs5M3 0 2} {scs3T4, scs4M6'} := by
  have hisX : isScsV39 (scsPropEquV39 scs3T4Prime_p29 2) :=
    SCS_5M3_SLICE_02_p29.1 _ (by simp)
  have hisY : isScsV39 (scsPropEquV39 scs4M6Prime_p29 1) :=
    SCS_5M3_SLICE_02_p29.1 _ (by simp)
  have heqX : scsPropEquV39 (scsPropEquV39 scs3T4Prime_p29 2) 1 = scs3T4Prime_p29 :=
    la29w2_pe_pe 3 (by norm_num) 0.2759 [((0, 1), 2), ((1, 2), cstab)]
      [((0, 1), 2 * h0)] (2 * h0) cstab 2 1 (by norm_num)
  have heqY : scsPropEquV39 (scsPropEquV39 scs4M6Prime_p29 1) 3 = scs4M6Prime_p29 :=
    la29w2_pe_pe 4 (by norm_num) 0.513
      [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)]
      [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 (2 * h0) 1 3 (by norm_num)
  exact FZIOTEF_TRANS _ _ _ SCS_5M3_SLICE_02_p29
    (la29w2_pair_union_arrow
      (FZIOTEF_TRANS _ _ _ (la29w2_arrow_lift (YXIONXL3 _ 1 hisX) heqX)
        SCS_3T4_prime_ARROW_MM_3T4_p29)
      (FZIOTEF_TRANS _ _ _ (la29w2_arrow_lift (YXIONXL3 _ 3 hisY) heqY)
        SCS_4M6_prime_ARROW_MM_4M6_p29))
  -- DISCHARGES: HL FTRANS over `SCS_5M3_SLICE_02`, the prop-equa arrow
  -- `YXIONXL3`, and the two prime bridges.

/-- HOL `BB_3T1_prime_IMP_scs_3T1` (HIJQAHA.hl:2756). -/
theorem BB_3T1_prime_IMP_scs_3T1_p29 (v : ℕ → V3) (h : BBsV39 scs3T1Prime_p29 v) :
    BBsV39 scs3T1 v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  exact ⟨le_trans (a3T1_le_p29 i j) hle1, hle2.trans (le_of_eq (b3T1_eq_p29 i j))⟩
  -- DISCHARGED: table comparison (`a3T1_le_p29`, `b3T1_le_p29`).

/-- HOL `MM_3T1_prime_IMP_MM_3T1` (HIJQAHA.hl:2771). -/
theorem MM_3T1_prime_IMP_MM_3T1_p29 (v : ℕ → V3) :
    v ∈ MMsV39 scs3T1Prime_p29 → MMsV39 scs3T1 ≠ ∅ := by
  intro hv
  exact XWNHLMD_MM_p26 scs3T1Prime_p29 scs3T1 v
    SCS_3T1_prime_IS_SCS_p29 SCS_3T1_IS_SCS_p29
    SCS_3T1_prime_BASIC_p29 SCS_3T1_BASIC rfl hv
    (BB_3T1_prime_IMP_scs_3T1_p29 v (MMS_IMP_BBS_p28 scs3T1Prime_p29 v hv))
    (le_refl _)
  -- DISCHARGED: HL MESON over `SCS_3T1_IS_SCS`, `K_SCS_3T1{,_prime}`,
  -- membership, and `BB_3T1_prime_IMP_scs_3T1` — the `XWNHLMD_MM_p26`
  -- transfer over the proved table-comparison `BBs` bridge.

/-- HOL `SCS_3T1_prime_ARROW_MM_3T1` (HIJQAHA.hl:2786). -/
theorem SCS_3T1_prime_ARROW_MM_3T1_p29 :
    scsArrowV39 {scs3T1Prime_p29} {scs3T1} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact SCS_3T1_IS_SCS_p29
  · by_cases hE : MMsV39 scs3T1Prime_p29 = ∅
    · exact Or.inl (fun s hs => by
        rw [Set.mem_singleton_iff] at hs
        subst hs
        exact hE)
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact Or.inr ⟨scs3T1, Set.mem_singleton _, MM_3T1_prime_IMP_MM_3T1_p29 v hv⟩
  -- DISCHARGED: HL `SCS_TAC` + the two preceding bridges.

/-- HOL `BB_4M7_prime_IMP_scs_4M7` (HIJQAHA.hl:2813). -/
theorem BB_4M7_prime_IMP_scs_4M7_p29 (v : ℕ → V3) (h : BBsV39 scs4M7Prime_p29 v) :
    BBsV39 scs4M7 v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  exact ⟨le_trans (a4M7_le_p29 i j) hle1, hle2.trans (le_of_eq (b4M7_eq_p29 i j))⟩
  -- DISCHARGED: table comparison (`a4M7_le_p29`; identical b-tables).

/-- HOL `MM_4M7_prime_IMP_MM_4M7` (HIJQAHA.hl:2827). -/
theorem MM_4M7_prime_IMP_MM_4M7_p29 (v : ℕ → V3) :
    v ∈ MMsV39 scs4M7Prime_p29 → MMsV39 scs4M7 ≠ ∅ := by
  intro hv
  exact XWNHLMD_MM_p26 scs4M7Prime_p29 scs4M7 v
    SCS_4M7_prime_IS_SCS_p29 SCS_4M7_IS_SCS_p29
    SCS_4M7_prime_BASIC_p29 SCS_4M7_BASIC_p29 rfl hv
    (BB_4M7_prime_IMP_scs_4M7_p29 v (MMS_IMP_BBS_p28 scs4M7Prime_p29 v hv))
    (le_refl _)
  -- DISCHARGED: HL MESON over `SCS_4M7_IS_SCS`, `K_SCS_4M7{,_prime}`,
  -- membership, and `BB_4M7_prime_IMP_scs_4M7` — the `XWNHLMD_MM_p26`
  -- transfer over the proved table-comparison `BBs` bridge.

/-- HOL `SCS_4M7_prime_ARROW_MM_4M7` (HIJQAHA.hl:2842). -/
theorem SCS_4M7_prime_ARROW_MM_4M7_p29 :
    scsArrowV39 {scs4M7Prime_p29} {scs4M7} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact SCS_4M7_IS_SCS_p29
  · by_cases hE : MMsV39 scs4M7Prime_p29 = ∅
    · exact Or.inl (fun s hs => by
        rw [Set.mem_singleton_iff] at hs
        subst hs
        exact hE)
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact Or.inr ⟨scs4M7, Set.mem_singleton _, MM_4M7_prime_IMP_MM_4M7_p29 v hv⟩
  -- DISCHARGED: HL `SCS_TAC` + the two preceding bridges.

/-- HOL `SCS_5M3_SLICE_03` (HIJQAHA.hl:2623). -/
theorem SCS_5M3_SLICE_03_p29 :
    scsArrowV39 {scsStabDiagV39 scs5M3 0 3}
      {scsPropEquV39 scs4M7Prime_p29 1, scsPropEquV39 scs3T1Prime_p29 1} := by
  have mkjF : (scsPropEquV39 scs4M7Prime_p29 1).J 0
      ((scsPropEquV39 scs4M7Prime_p29 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5M3 0 3)
      (scsPropEquV39 scs4M7Prime_p29 1) (scsPropEquV39 scs3T1Prime_p29 1) 0 3 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la29w2_half_03_lo.symm, la29w2_half_03_hi.symm⟩
    · show (0.513 : ℝ) < 0.9
      norm_num
    · show (0.11 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.513 + 0.11
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5M3 0 3) (scsPropEquV39 scs4M7Prime_p29 1)
    (scsPropEquV39 scs3T1Prime_p29 1) 0 3 0 0 True
    (STAB_5M3_SCS_p29 0 3 SCS_DIAG_SCS_5M3_03_p29).1 SCS_DIAG_SCS_5M3_03_p29 hsl
  -- DISCHARGES: HL `is_scs_slice_v39` verification plus the slice
  -- arrow machinery.

/-- HOL `SCS_5M3_03_ARROW_3T1_4M7` (HIJQAHA.hl:2867). -/
theorem SCS_5M3_03_ARROW_3T1_4M7_p29 :
    scsArrowV39 {scsStabDiagV39 scs5M3 0 3} {scs4M7, scs3T1} := by
  have hisX : isScsV39 (scsPropEquV39 scs4M7Prime_p29 1) :=
    SCS_5M3_SLICE_03_p29.1 _ (by simp)
  have hisY : isScsV39 (scsPropEquV39 scs3T1Prime_p29 1) :=
    SCS_5M3_SLICE_03_p29.1 _ (by simp)
  have heqX : scsPropEquV39 (scsPropEquV39 scs4M7Prime_p29 1) 3 = scs4M7Prime_p29 :=
    la29w2_pe_pe 4 (by norm_num) 0.513
      [((0, 1), cstab), ((1, 2), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)]
      [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)]
      2 (2 * h0) 1 3 (by norm_num)
  have heqY : scsPropEquV39 (scsPropEquV39 scs3T1Prime_p29 1) 2 = scs3T1Prime_p29 :=
    la29w2_pe_pe 3 (by norm_num) 0.11 [((0, 1), cstab)] [((0, 1), cstab)] 2 (2 * h0) 1 2 (by norm_num)
  exact FZIOTEF_TRANS _ _ _ SCS_5M3_SLICE_03_p29
    (la29w2_pair_union_arrow
      (FZIOTEF_TRANS _ _ _ (la29w2_arrow_lift (YXIONXL3 _ 3 hisX) heqX)
        SCS_4M7_prime_ARROW_MM_4M7_p29)
      (FZIOTEF_TRANS _ _ _ (la29w2_arrow_lift (YXIONXL3 _ 2 hisY) heqY)
        SCS_3T1_prime_ARROW_MM_3T1_p29))
  -- DISCHARGES: HL FTRANS over the 0-3 slice pair and the prime
  -- bridges for 3T1 and 4M7.

/-- HOL `BB_4M8_prime_IMP_scs_4M8` (HIJQAHA.hl:3018). -/
theorem BB_4M8_prime_IMP_scs_4M8_p29 (v : ℕ → V3) (h : BBsV39 scs4M8Prime_p29 v) :
    BBsV39 scs4M8 v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun i j => ?_, h4⟩
  obtain ⟨hle1, hle2⟩ := h3 i j
  exact ⟨le_trans (a4M8_le_p29 i j) hle1, hle2.trans (le_of_eq (b4M8_eq_p29 i j))⟩
  -- DISCHARGED: table comparison (`a4M8_le_p29`; identical b-tables).

/-- HOL `MM_4M8_prime_IMP_MM_4M8` (HIJQAHA.hl:3032). -/
theorem MM_4M8_prime_IMP_MM_4M8_p29 (v : ℕ → V3) :
    v ∈ MMsV39 scs4M8Prime_p29 → MMsV39 scs4M8 ≠ ∅ := by
  intro hv
  exact XWNHLMD_MM_p26 scs4M8Prime_p29 scs4M8 v
    SCS_4M8_prime_IS_SCS_p29 SCS_4M8_IS_SCS_p29
    SCS_4M8_prime_BASIC_p29 SCS_4M8_BASIC_p29 rfl hv
    (BB_4M8_prime_IMP_scs_4M8_p29 v (MMS_IMP_BBS_p28 scs4M8Prime_p29 v hv))
    (le_refl _)
  -- DISCHARGED: HL MESON over `SCS_4M8_IS_SCS`, `K_SCS_4M8{,_prime}`,
  -- membership, and `BB_4M8_prime_IMP_scs_4M8` — the `XWNHLMD_MM_p26`
  -- transfer over the proved table-comparison `BBs` bridge.

/-- HOL `SCS_4M8_prime_ARROW_MM_4M8` (HIJQAHA.hl:3047). -/
theorem SCS_4M8_prime_ARROW_MM_4M8_p29 :
    scsArrowV39 {scs4M8Prime_p29} {scs4M8} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hs
    subst hs
    exact SCS_4M8_IS_SCS_p29
  · by_cases hE : MMsV39 scs4M8Prime_p29 = ∅
    · exact Or.inl (fun s hs => by
        rw [Set.mem_singleton_iff] at hs
        subst hs
        exact hE)
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      exact Or.inr ⟨scs4M8, Set.mem_singleton _, MM_4M8_prime_IMP_MM_4M8_p29 v hv⟩
  -- DISCHARGED: HL `SCS_TAC` + the two preceding bridges.

/-- HOL `SCS_5M3_SLICE_24` (HIJQAHA.hl:2896). -/
theorem SCS_5M3_SLICE_24_p29 :
    scsArrowV39 {scsStabDiagV39 scs5M3 2 4}
      {scsPropEquV39 scs3T1Prime_p29 1, scsPropEquV39 scs4M8Prime_p29 3} := by
  have mkjF : (scsPropEquV39 scs3T1Prime_p29 1).J 0
      ((scsPropEquV39 scs3T1Prime_p29 1).k - 1) = False := rfl
  have hsl : isScsSliceV39 (scsStabDiagV39 scs5M3 2 4)
      (scsPropEquV39 scs3T1Prime_p29 1) (scsPropEquV39 scs4M8Prime_p29 3) 2 4 := by
    simp only [isScsSliceV39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [scsSliceV39, Prod.mk.injEq, mkjF]
      exact ⟨la29w2_half_24_lo.symm, la29w2_half_24_hi.symm⟩
    · show (0.11 : ℝ) < 0.9
      norm_num
    · show (0.513 : ℝ) < 0.9
      norm_num
    · show (0.616 : ℝ) ≤ 0.11 + 0.513
      norm_num
    · show cstab < 4
      norm_num [cstab]
    · right
      show cstab ≤ cstab
      exact le_refl cstab
    · rw [mkjF]
      exact fun hc => False.elim hc
  exact LKGRQUI_p27 (scsStabDiagV39 scs5M3 2 4) (scsPropEquV39 scs3T1Prime_p29 1)
    (scsPropEquV39 scs4M8Prime_p29 3) 2 4 0 0 True
    (STAB_5M3_SCS_p29 2 4 SCS_DIAG_SCS_5M3_24_p29).1 SCS_DIAG_SCS_5M3_24_p29 hsl

/-! ## The three composite arrows -/
  -- DISCHARGES: HL `is_scs_slice_v39` verification plus the slice
  -- arrow machinery.

/-- HOL `SCS_5M3_24_ARROW_3T1_4M8` (HIJQAHA.hl:3073). -/
theorem SCS_5M3_24_ARROW_3T1_4M8_p29 :
    scsArrowV39 {scsStabDiagV39 scs5M3 2 4} {scs3T1, scs4M8} := by
  have hisX : isScsV39 (scsPropEquV39 scs3T1Prime_p29 1) :=
    SCS_5M3_SLICE_24_p29.1 _ (by simp)
  have hisY : isScsV39 (scsPropEquV39 scs4M8Prime_p29 3) :=
    SCS_5M3_SLICE_24_p29.1 _ (by simp)
  have heqX : scsPropEquV39 (scsPropEquV39 scs3T1Prime_p29 1) 2 = scs3T1Prime_p29 :=
    la29w2_pe_pe 3 (by norm_num) 0.11 [((0, 1), cstab)] [((0, 1), cstab)] 2 (2 * h0) 1 2 (by norm_num)
  have heqY : scsPropEquV39 (scsPropEquV39 scs4M8Prime_p29 3) 1 = scs4M8Prime_p29 :=
    la29w2_pe_pe 4 (by norm_num) 0.513
      [((0, 1), 2 * h0), ((2, 3), cstab), ((0, 2), cstab), ((1, 3), cstab)]
      [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6), ((1, 3), 6)]
      2 (2 * h0) 3 1 (by norm_num)
  exact FZIOTEF_TRANS _ _ _ SCS_5M3_SLICE_24_p29
    (la29w2_pair_union_arrow
      (FZIOTEF_TRANS _ _ _ (la29w2_arrow_lift (YXIONXL3 _ 2 hisX) heqX)
        SCS_3T1_prime_ARROW_MM_3T1_p29)
      (FZIOTEF_TRANS _ _ _ (la29w2_arrow_lift (YXIONXL3 _ 1 hisY) heqY)
        SCS_4M8_prime_ARROW_MM_4M8_p29))
  -- DISCHARGES: HL FTRANS over `SCS_5M3_SLICE_24`, the prop-equa
  -- arrow, and the prime bridges for 3T1 and 4M8.

/-- HOL `PROP_OPP_DIAG_5M3_03` (HIJQAHA.hl:3103). -/
theorem PROP_OPP_DIAG_5M3_03_p29 :
    scsStabDiagV39 scs5M3 0 3 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs5M3 1 3)) 3 := by
  simp only [scsStabDiagV39, scsPropEquV39, scsOppV39, mkUnadornedV39,
    ScsV39.mk.injEq]
  repeat' constructor
  all_goals
    funext i j
    simp only [scs5M3, mkUnadornedV39, peropp2, peropp]
    have e1 := Nat.add_mod 3 i 5
    have e2 := Nat.add_mod 3 j 5
    simp only [e1, e2]
    try rw [psort5_val_p29]
    try rw [psort5_val_p29]
    try rw [funlist_mod5_p29 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
      ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 i j]
    try rw [funlist_mod5_p29 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) i j]
    rcases penta_p29 i with hi | hi | hi | hi | hi <;>
    rcases penta_p29 j with hj | hj | hj | hj | hj <;>
    simp only [hi, hj] <;>
    simp [funlistV39, psort, assocdV39, hi, hj] <;>
    omega
  -- DISCHARGED: HL definitional expansion of `scs_stab_diag_v39` /
  -- `scs_opp_v39` / `scs_prop_equ_v39` with the `psort` tables
  -- (`PSORT_5_EXPLICIT`, `PSORT_PERIODIC`), done as a 25-residue sweep.

/-- HOL `PROP_OPP_DIAG_5M3_02` (HIJQAHA.hl:3142). -/
theorem PROP_OPP_DIAG_5M3_02_p29 :
    scsStabDiagV39 scs5M3 0 2 =
      scsPropEquV39 (scsOppV39 (scsStabDiagV39 scs5M3 1 4)) 3 := by
  simp only [scsStabDiagV39, scsPropEquV39, scsOppV39, mkUnadornedV39,
    ScsV39.mk.injEq]
  repeat' constructor
  all_goals
    funext i j
    simp only [scs5M3, mkUnadornedV39, peropp2, peropp]
    have e1 := Nat.add_mod 3 i 5
    have e2 := Nat.add_mod 3 j 5
    simp only [e1, e2]
    try rw [psort5_val_p29]
    try rw [psort5_val_p29]
    try rw [funlist_mod5_p29 [((0, 1), 2 * h0), ((0, 2), cstab), ((0, 3), cstab),
      ((1, 3), cstab), ((1, 4), cstab), ((2, 4), cstab)] 2 i j]
    try rw [funlist_mod5_p29 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) i j]
    rcases penta_p29 i with hi | hi | hi | hi | hi <;>
    rcases penta_p29 j with hj | hj | hj | hj | hj <;>
    simp only [hi, hj] <;>
    simp [funlistV39, psort, assocdV39, hi, hj] <;>
    omega
  -- DISCHARGED: HL definitional expansion as for the 0-3 twin.

/-! ## la29w2 diag-relation + opp kit (see fill-wave note in the header) -/

private theorem la29w2_diag_rel {i j : ℕ} (hd : scsDiag 5 i j) :
    i % 5 = (j % 5 + 2) % 5 ∨ j % 5 = (i % 5 + 2) % 5 := by
  obtain ⟨h1, h2, h3⟩ := hd
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp at h1 h2 h3 ⊢ <;>
  omega

/-! ## Opp kit (port of LocalAuto33 `OppKit` + OPP_IS_SCS_p33; LA33 itself
imports LA29, so the port is private copies) -/

private theorem la29w2_opp_phi_lt {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    k - (x % k + 1) < k := by
  have h : x % k < k := Nat.mod_lt x (by omega)
  omega

private theorem la29w2_opp_mod_eq {k p q : ℕ} (h : p % k = q % k) (hp : p < k)
    (hq : q < k) : p = q := by
  have h1 : p % k = p := Nat.mod_eq_of_lt hp
  have h2 : q % k = q := Nat.mod_eq_of_lt hq
  omega

private theorem la29w2_opp_phi_inv {k : ℕ} (hk : k ≠ 0) (x : ℕ) :
    k - ((k - (x % k + 1)) % k + 1) = x % k := by
  have hlt : x % k < k := Nat.mod_lt x (by omega)
  have h1 : (k - (x % k + 1)) % k = k - (x % k + 1) :=
    Nat.mod_eq_of_lt (by have := hlt; omega)
  rw [h1]
  omega

private theorem la29w2_opp_pair_adj {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    k - (i % k + 1) = (k - ((i + 1) % k + 1) + 1) % k := by
  have hi : i % k < k := Nat.mod_lt i (by omega)
  by_cases hlt : i % k + 1 < k
  · have hw1 : (i + 1) % k = i % k + 1 := by
      rw [← Nat.mod_add_mod i k 1]
      exact Nat.mod_eq_of_lt hlt
    rw [hw1]
    have hR : k - (i % k + 1 + 1) + 1 < k := by have := hi; omega
    rw [Nat.mod_eq_of_lt hR]
    omega
  · have heq : i % k + 1 = k := by omega
    have hw1 : (i + 1) % k = 0 := by
      rw [← Nat.mod_add_mod i k 1, heq, Nat.mod_self]
    rw [hw1, heq, Nat.sub_self]
    have hR : k - (0 + 1 : ℕ) + 1 = k := by omega
    rw [hR, Nat.mod_self]

private theorem la29w2_opp_adj_swap {k : ℕ} (hk : 1 ≤ k) {x y : ℕ}
    (h : (k - (y % k + 1)) % k = (k - (x % k + 1) + 1) % k) :
    x % k = (y + 1) % k := by
  have hx : x % k < k := Nat.mod_lt x (by omega)
  have hy : y % k < k := Nat.mod_lt y (by omega)
  have hmod : (k - (y % k + 1)) % k = k - (y % k + 1) :=
    Nat.mod_eq_of_lt (by have := hy; omega)
  rw [hmod] at h
  have hrhs : (k - (x % k + 1) + 1) % k = (k - x % k) % k := by
    have hsh : k - (x % k + 1) + 1 = k - x % k := by have := hx; omega
    rw [hsh]
  rw [hrhs] at h
  rw [(Nat.mod_add_mod y k 1).symm]
  by_cases hx0 : x % k = 0
  · have h2 : (k - x % k) % k = 0 := by rw [hx0, Nat.sub_zero, Nat.mod_self]
    rw [h2] at h
    have hyk : y % k + 1 = k := by have := h; have := hy; omega
    rw [hx0, hyk, Nat.mod_self]
  · have h2 : (k - x % k) % k = k - x % k :=
      Nat.mod_eq_of_lt (by have := hx; omega)
    rw [h2] at h
    have hxy : y % k + 1 = x % k := by
      have h3 := h; have := hy; have := hx; omega
    rw [hxy]
    exact (Nat.mod_modEq x k).symm

private theorem la29w2_opp_b_adj {k : ℕ} {b : ℕ → ℕ → ℝ}
    (hk : 1 ≤ k) (hper : Periodic2 b k) (hsymg : ∀ i j, b i j = b j i)
    {x y : ℕ} (h : x % k = (y + 1) % k) :
    b x y = b (y % k) (y % k + 1) := by
  have hk0 : k ≠ 0 := by omega
  have hylt : y % k < k := Nat.mod_lt y (by omega)
  have hyk : (y + 1) % k = (y % k + 1) % k := (Nat.mod_add_mod y k 1).symm
  rw [hyk] at h
  have hred : b (x % k) (y % k) = b x y :=
    (periodic2Mod1 hk0 hper x (y % k)).trans (periodic2Mod2 hk0 hper x y)
  rw [← hred]
  by_cases hlt : y % k + 1 < k
  · have hxk : x % k = y % k + 1 := by rw [h, Nat.mod_eq_of_lt hlt]
    rw [hxk, hsymg (y % k + 1) (y % k)]
  · have heq : y % k + 1 = k := by omega
    have hxk : x % k = 0 := by rw [h, heq, Nat.mod_self]
    rw [hxk, hsymg 0 (y % k)]
    exact (hper (y % k) 0).2.symm.trans
      (congrArg (b (y % k)) (show (0 : ℕ) + k = y % k + 1 from by rw [Nat.zero_add, heq]))

private theorem la29w2_opp_key {k : ℕ} {g : ℕ → ℕ → ℝ}
    (hk : 1 ≤ k) (hper : Periodic2 g k) (hsymg : ∀ i j, g i j = g j i) (i : ℕ) :
    g (k - (i % k + 1)) (k - ((i + 1) % k + 1))
      = g (k - 1 - ((i + 1) % k)) (k - 1 - ((i + 1) % k) + 1) := by
  have htr := la29w2_opp_b_adj (b := g) hk hper hsymg
    (x := k - (i % k + 1)) (y := k - ((i + 1) % k + 1))
    (by rw [Nat.mod_eq_of_lt (la29w2_opp_phi_lt hk i)]; exact la29w2_opp_pair_adj hk i)
  rw [htr, Nat.mod_eq_of_lt (la29w2_opp_phi_lt hk (i + 1))]
  rw [show k - ((i + 1) % k + 1) = k - 1 - ((i + 1) % k) from by
    have hw : (i + 1) % k < k := Nat.mod_lt (i + 1) (by omega)
    omega]

private theorem la29w2_opp_isScs (s : ScsV39) (hs : isScsV39 s) :
    isScsV39 (scsOppV39 s) := by
  obtain ⟨hd, h3, hk6, hplo, hphi, hpstr, -, hpa, hpam, hpbm, hpb, hpJ, hsym,
    hch, hdiag0, hdiag, hb3, hbc, hJstruct, hJab, hcard⟩ := hs
  have hk0 : s.k ≠ 0 := by omega
  have hk1 : 1 ≤ s.k := by omega
  have hsymb : ∀ x y, s.b x y = s.b y x := fun x y => (hsym x y).2.2.2.1
  have hsymbA : ∀ x y, s.a x y = s.a y x := fun x y => (hsym x y).1
  refine ⟨hd, h3, hk6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact peropp_periodic s.lo s.k
  · exact peropp_periodic s.hi s.k
  · exact peropp_periodic s.str s.k
  · exact peropp_periodic s.str s.k
  · intro p q
    show s.a (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.a (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.am (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.am (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.am (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.am (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.bm (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.bm (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.bm (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.bm (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.b (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.b (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.b (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.b (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    show s.J (s.k - ((p + s.k) % s.k + 1)) (s.k - (q % s.k + 1))
        = s.J (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) ∧
      s.J (s.k - (p % s.k + 1)) (s.k - ((q + s.k) % s.k + 1))
        = s.J (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    rw [Nat.add_mod_right, Nat.add_mod_right]
    exact ⟨rfl, rfl⟩
  · intro p q
    exact ⟨(hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.2.1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.2.2.1,
      (hsym (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))).2.2.2.2⟩
  · intro p q
    exact hch (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
  · intro p
    exact hdiag0 (s.k - (p % s.k + 1))
  · intro p q hpq
    have hne : s.k - (p % s.k + 1) ≠ s.k - (q % s.k + 1) := by
      intro hcon
      have e1 : s.k - ((s.k - (p % s.k + 1)) % s.k + 1) = p % s.k := la29w2_opp_phi_inv hk0 p
      have e2 : s.k - ((s.k - (q % s.k + 1)) % s.k + 1) = q % s.k := la29w2_opp_phi_inv hk0 q
      rw [Nat.mod_eq_of_lt (la29w2_opp_phi_lt hk1 p)] at e1
      rw [Nat.mod_eq_of_lt (la29w2_opp_phi_lt hk1 q)] at e2
      exact hpq.2.2 (la29w2_opp_mod_eq (k := s.k) (by rw [← e1, ← e2, hcon]) hpq.1 hpq.2.1)
    show 2 ≤ s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1))
    exact hdiag _ _ ⟨la29w2_opp_phi_lt hk1 p, la29w2_opp_phi_lt hk1 q, hne⟩
  · intro p hp3
    show s.b (s.k - (p % s.k + 1)) (s.k - ((p + 1) % s.k + 1)) < 4
    rw [la29w2_opp_key hk1 hpb hsymb p]
    exact hb3 _ hp3
  · intro p hp6
    show s.b (s.k - (p % s.k + 1)) (s.k - ((p + 1) % s.k + 1)) ≤ cstab
    rw [la29w2_opp_key hk1 hpb hsymb p]
    exact hbc _ hp6
  · intro p q hpq
    show q % s.k = (p + 1) % s.k ∨ p % s.k = (q + 1) % s.k
    have hJs : s.J (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) := hpq
    rcases hJstruct _ _ hJs with h | h
    · exact Or.inr (la29w2_opp_adj_swap hk1 h)
    · exact Or.inl (la29w2_opp_adj_swap hk1 h)
  · intro p q hpq
    show s.a (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) = Real.sqrt 8 ∧
      s.b (s.k - (p % s.k + 1)) (s.k - (q % s.k + 1)) = cstab
    exact hJab _ _ hpq
  · show {i | i < s.k ∧ (2 * h0 < s.b (s.k - (i % s.k + 1))
        (s.k - ((i + 1) % s.k + 1)) ∨
        2 < s.a (s.k - (i % s.k + 1)) (s.k - ((i + 1) % s.k + 1)))}.ncard + s.k ≤ 6
    have hcardT : {i | i < s.k ∧ (2 * h0 < s.b (s.k - (i % s.k + 1))
          (s.k - ((i + 1) % s.k + 1)) ∨
        2 < s.a (s.k - (i % s.k + 1)) (s.k - ((i + 1) % s.k + 1)))}.ncard
        = {j | j < s.k ∧ (2 * h0 < s.b j (j + 1) ∨ 2 < s.a j (j + 1))}.ncard := by
      refine Set.ncard_congr
        (f := fun i (_ : i ∈ (_ : Set ℕ)) => s.k - 1 - ((i + 1) % s.k)) ?_ ?_ ?_
      · rintro i ⟨hi, hbad | hbad⟩
        · have hlt : (i + 1) % s.k < s.k := Nat.mod_lt (i + 1) (by omega)
          refine ⟨by omega, ?_⟩
          rw [la29w2_opp_key hk1 hpb hsymb i] at hbad
          exact Or.inl hbad
        · have hlt : (i + 1) % s.k < s.k := Nat.mod_lt (i + 1) (by omega)
          refine ⟨by omega, ?_⟩
          rw [la29w2_opp_key hk1 hpa hsymbA i] at hbad
          exact Or.inr hbad
      · rintro i j hi hb hcon
        obtain ⟨hi, -⟩ := hi
        obtain ⟨hj, -⟩ := hb
        have hcon' : s.k - 1 - ((i + 1) % s.k) = s.k - 1 - ((j + 1) % s.k) := hcon
        by_cases hik : i + 1 < s.k
        · by_cases hjk : j + 1 < s.k
          · have e1 : (i + 1) % s.k = i + 1 := Nat.mod_eq_of_lt hik
            have e2 : (j + 1) % s.k = j + 1 := Nat.mod_eq_of_lt hjk
            rw [e1, e2] at hcon'
            omega
          · have e1 : (i + 1) % s.k = i + 1 := Nat.mod_eq_of_lt hik
            have hjk1 : j + 1 = s.k := by omega
            have e2 : (j + 1) % s.k = 0 := by rw [hjk1, Nat.mod_self]
            rw [e1, e2] at hcon'
            omega
        · by_cases hjk : j + 1 < s.k
          · have hjk1 : i + 1 = s.k := by omega
            have e1 : (i + 1) % s.k = 0 := by rw [hjk1, Nat.mod_self]
            have e2 : (j + 1) % s.k = j + 1 := Nat.mod_eq_of_lt hjk
            rw [e1, e2] at hcon'
            omega
          · have hik1 : i + 1 = s.k := by omega
            have hjk1 : j + 1 = s.k := by omega
            have e1 : (i + 1) % s.k = 0 := by rw [hik1, Nat.mod_self]
            have e2 : (j + 1) % s.k = 0 := by rw [hjk1, Nat.mod_self]
            rw [e1, e2] at hcon'
            omega
      · rintro j ⟨hj, hbad⟩
        set i := (2 * s.k - 2 - j) % s.k with hiv
        have hi : i < s.k := by rw [hiv]; exact Nat.mod_lt _ (by omega)
        have hi1 : (i + 1) % s.k = (2 * s.k - 1 - j) % s.k := by
          rw [hiv, Nat.mod_add_mod (2 * s.k - 2 - j) s.k 1,
            show 2 * s.k - 2 - j + 1 = 2 * s.k - 1 - j from by omega]
        have hfi : s.k - 1 - ((i + 1) % s.k) = j := by
          rw [hi1]
          by_cases hjk1 : j = s.k - 1
          · rw [hjk1, show 2 * s.k - 1 - (s.k - 1) = s.k from by omega, Nat.mod_self]
            omega
          · have hmod : (2 * s.k - 1 - j) % s.k = s.k - 1 - j := by
              have hj2 : j ≤ s.k - 2 := by omega
              rw [show 2 * s.k - 1 - j = s.k + (s.k - 1 - j) from by omega,
                Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_modEq _ _,
                Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            omega
        refine ⟨i, ⟨hi, ?_⟩, hfi⟩
        rw [la29w2_opp_key hk1 hpb hsymb i, la29w2_opp_key hk1 hpa hsymbA i, hfi]
        exact hbad
    rw [hcardT]
    exact hcard

private theorem la29w2_opp_mm_ne (s : ScsV39) (hs : isScsV39 s) (hk : 3 < s.k)
    {v : ℕ → V3} (hmm : MMsV39 s v) : MMsV39 (scsOppV39 s) ≠ ∅ := by
  have hw' : MMsV39 (scsOppV39 s) (fun i => -(peropp v s.k i)) :=
    MM_SCS_OPP_fb s v s.k rfl hs (by omega) hmm
  intro hcon
  rw [hcon] at hw'
  exact hw'

private theorem la29w2_oppArrow (s : ScsV39) (hs : isScsV39 s) (hk : 3 < s.k) :
    scsArrowV39 {s} {scsOppV39 s} := by
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    exact la29w2_opp_isScs s hs
  · by_cases hex : (MMsV39 s).Nonempty
    · obtain ⟨v, hv⟩ := hex
      exact Or.inr ⟨scsOppV39 s, rfl, la29w2_opp_mm_ne s hs hk hv⟩
    · refine Or.inl fun t ht => ?_
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact Set.not_nonempty_iff_eq_empty.mp hex

/-! ## Section D3: the `{stab_diag i j | diag 5 i j}` set expansions
(HIJQAHA.hl:3179-3313) -/

/-- DISCHARGE SHIM: the `stab_diag` record only sees its indices through
`psort 5`, hence is `i % 5, j % 5`-invariant (the `PSORT_PERIODIC`/`MOD`
sweep of the HOL `SET_STAB` lane). -/
private theorem stab_mod_p29 (i j : ℕ) :
    scsStabDiagV39 scs5M3 (i % 5) (j % 5) = scsStabDiagV39 scs5M3 i j := by
  refine scs_inj _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ rfl rfl rfl ?_
  funext a b
  simp only [scsStabDiagV39, mkUnadornedV39]
  show (if psort 5 (i % 5, j % 5) = psort 5 (a, b) then cstab else scs5M3.b a b) =
    (if psort 5 (i, j) = psort 5 (a, b) then cstab else scs5M3.b a b)
  rw [PSORT_MOD 5 i j (by norm_num)]

private theorem stab_eq_of_key_p29 (i j i' j' : ℕ)
    (h : psort 5 (i, j) = psort 5 (i', j')) :
    scsStabDiagV39 scs5M3 i j = scsStabDiagV39 scs5M3 i' j' := by
  refine scs_inj _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ rfl rfl rfl ?_
  funext a b
  simp only [scsStabDiagV39, mkUnadornedV39]
  show (if psort 5 (i, j) = psort 5 (a, b) then cstab else scs5M3.b a b) =
    (if psort 5 (i', j') = psort 5 (a, b) then cstab else scs5M3.b a b)
  rw [h]

/-- The distance-2 diag keys of `Z/5`. -/
private theorem diag2_keys_p29 (i j : ℕ)
    (hrel : i % 5 = (j % 5 + 2) % 5 ∨ j % 5 = (i % 5 + 2) % 5) :
    psort 5 (i % 5, j % 5) = (0, 2) ∨ psort 5 (i % 5, j % 5) = (1, 3) ∨
    psort 5 (i % 5, j % 5) = (2, 4) ∨ psort 5 (i % 5, j % 5) = (0, 3) ∨
    psort 5 (i % 5, j % 5) = (1, 4) := by
  rw [psort5_val_p29]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp at hrel ⊢ <;>
  omega

/-- HOL `SET_STAB_5M3` (HIJQAHA.hl:3179). DISCHARGED: `DIAG_MOD` plus the
`psort`-invariance of the stab record (`stab_mod_p29`). -/
theorem SET_STAB_5M3_p29 :
    {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t} =
    {t | ∃ i j, scsDiag 5 (i % 5) (j % 5) ∧
      scsStabDiagV39 scs5M3 (i % 5) (j % 5) = t} := by
  ext t
  constructor
  · rintro ⟨i, j, hd, rfl⟩
    exact ⟨i, j, (DIAG_MOD 5 i j (by norm_num)).mpr hd, stab_mod_p29 i j⟩
  · rintro ⟨i, j, hd, heq⟩
    exact ⟨i, j, (DIAG_MOD 5 i j (by norm_num)).mp hd,
      (stab_mod_p29 i j).symm.trans heq⟩

/-- HOL `EXPAND_STAB_DIAG_5M3` (HIJQAHA.hl:3184). DISCHARGED: residue case
work listing the ten distance-2 pairs, collapsing to the five `(i + 2, i)`
representatives (`stab_eq_of_key_p29`). -/
theorem EXPAND_STAB_DIAG_5M3_p29 :
    {t | ∃ i j, (i % 5 = (j % 5 + 2) % 5 ∨ j % 5 = (i % 5 + 2) % 5) ∧
      scsStabDiagV39 scs5M3 (i % 5) (j % 5) = t} =
    {t | ∃ i, i < 5 ∧ scsStabDiagV39 scs5M3 (i + 2) i = t} := by
  ext t
  constructor
  · rintro ⟨i, j, hrel, heq⟩
    rcases diag2_keys_p29 i j hrel with hk | hk | hk | hk | hk
    · exact ⟨0, by norm_num, (stab_eq_of_key_p29 2 0 (i % 5) (j % 5)
        (by rw [hk]; simp [psort])).trans heq⟩
    · exact ⟨1, by norm_num, (stab_eq_of_key_p29 3 1 (i % 5) (j % 5)
        (by rw [hk]; simp [psort])).trans heq⟩
    · exact ⟨2, by norm_num, (stab_eq_of_key_p29 4 2 (i % 5) (j % 5)
        (by rw [hk]; simp [psort])).trans heq⟩
    · exact ⟨3, by norm_num, (stab_eq_of_key_p29 5 3 (i % 5) (j % 5)
        (by rw [hk]; simp [psort])).trans heq⟩
    · exact ⟨4, by norm_num, (stab_eq_of_key_p29 6 4 (i % 5) (j % 5)
        (by rw [hk]; simp [psort])).trans heq⟩
  · rintro ⟨i, hi5, heq⟩
    refine ⟨i + 2, i, Or.inl (Nat.mod_add_mod i 5 2).symm, ?_⟩
    rw [stab_mod_p29 (i + 2) i]
    exact heq

/-- HOL `SET_EQ_DIAG_STAB_5M3` (HIJQAHA.hl:3192). -/
theorem SET_EQ_DIAG_STAB_5M3_p29 :
    scsArrowV39 {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t}
      {scsStabDiagV39 scs5M3 0 2, scsStabDiagV39 scs5M3 0 3,
        scsStabDiagV39 scs5M3 2 4} := by
  have hsrc : {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t} =
      {scsStabDiagV39 scs5M3 2 0} ∪ {scsStabDiagV39 scs5M3 3 1} ∪
        {scsStabDiagV39 scs5M3 4 2} ∪ {scsStabDiagV39 scs5M3 5 3} ∪
        {scsStabDiagV39 scs5M3 6 4} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hd, rfl⟩
      rcases diag2_keys_p29 i j (la29w2_diag_rel hd) with hk | hk | hk | hk | hk
      · exact Or.inl (Or.inl (Or.inl (Or.inl ((stab_mod_p29 i j).symm.trans
          ((stab_eq_of_key_p29 (i % 5) (j % 5) 0 2 hk).trans
            (stab_eq_of_key_p29 0 2 2 0 (by simp [psort])))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ((stab_mod_p29 i j).symm.trans
          ((stab_eq_of_key_p29 (i % 5) (j % 5) 1 3 hk).trans
            (stab_eq_of_key_p29 1 3 3 1 (by simp [psort])))))))
      · exact Or.inl (Or.inl (Or.inr ((stab_mod_p29 i j).symm.trans
          ((stab_eq_of_key_p29 (i % 5) (j % 5) 2 4 hk).trans
            (stab_eq_of_key_p29 2 4 4 2 (by simp [psort]))))))
      · exact Or.inl (Or.inr ((stab_mod_p29 i j).symm.trans
          ((stab_eq_of_key_p29 (i % 5) (j % 5) 0 3 hk).trans
            (stab_eq_of_key_p29 0 3 5 3 (by simp [psort])))))
      · exact Or.inr ((stab_mod_p29 i j).symm.trans
          ((stab_eq_of_key_p29 (i % 5) (j % 5) 1 4 hk).trans
            (stab_eq_of_key_p29 1 4 6 4 (by simp [psort]))))
    · rintro (h | h)
      · rcases h with (h | h)
        · rcases h with (h | h)
          · rcases h with (h | h)
            · exact ⟨2, 0, ⟨by decide, by decide, by decide⟩, h.symm⟩
            · exact ⟨3, 1, ⟨by decide, by decide, by decide⟩, h.symm⟩
          · exact ⟨4, 2, ⟨by decide, by decide, by decide⟩, h.symm⟩
        · exact ⟨5, 3, ⟨by decide, by decide, by decide⟩, h.symm⟩
      · exact ⟨6, 4, ⟨by decide, by decide, by decide⟩, h.symm⟩
  rw [hsrc]
  have htgt : {scsStabDiagV39 scs5M3 0 2, scsStabDiagV39 scs5M3 0 3,
      scsStabDiagV39 scs5M3 2 4} =
      ({scsStabDiagV39 scs5M3 0 2} ∪ {scsStabDiagV39 scs5M3 0 3} ∪
        {scsStabDiagV39 scs5M3 2 4} ∪ {scsStabDiagV39 scs5M3 0 3} ∪
        {scsStabDiagV39 scs5M3 0 2} : Set ScsV39) := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    tauto
  rw [htgt]
  have hd02 : scsDiag scs5M3.k 0 2 := SCS_DIAG_SCS_5M3_02_p29
  have hd03 : scsDiag scs5M3.k 0 3 := SCS_DIAG_SCS_5M3_03_p29
  have hd24 : scsDiag scs5M3.k 2 4 := SCS_DIAG_SCS_5M3_24_p29
  have hd13 : scsDiag scs5M3.k 1 3 := ⟨by decide, by decide, by decide⟩
  have hd14 : scsDiag scs5M3.k 1 4 := ⟨by decide, by decide, by decide⟩
  have hscs13 : isScsV39 (scsStabDiagV39 scs5M3 1 3) :=
    (STAB_5M3_SCS_p29 1 3 hd13).1
  have hscs14 : isScsV39 (scsStabDiagV39 scs5M3 1 4) :=
    (STAB_5M3_SCS_p29 1 4 hd14).1
  refine FZIOTEF_UNION _ _ _ _
    (FZIOTEF_UNION _ _ _ _ (FZIOTEF_UNION _ _ _ _ (FZIOTEF_UNION _ _ _ _ ?_ ?_) ?_) ?_) ?_
  · rw [show scsStabDiagV39 scs5M3 2 0 = scsStabDiagV39 scs5M3 0 2 from
      stab_eq_of_key_p29 2 0 0 2 (by simp [psort])]
    exact FZIOTEF_REFL _ fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact (STAB_5M3_SCS_p29 0 2 hd02).1
  · rw [show scsStabDiagV39 scs5M3 3 1 = scsStabDiagV39 scs5M3 1 3 from
      stab_eq_of_key_p29 3 1 1 3 (by simp [psort])]
    exact FZIOTEF_TRANS _ _ _ (la29w2_oppArrow _ hscs13 (by decide))
      (la29w2_arrow_lift (YXIONXL3 (scsOppV39 (scsStabDiagV39 scs5M3 1 3)) 3
        (la29w2_opp_isScs _ hscs13)) (PROP_OPP_DIAG_5M3_03_p29.symm))
  · rw [show scsStabDiagV39 scs5M3 4 2 = scsStabDiagV39 scs5M3 2 4 from
      stab_eq_of_key_p29 4 2 2 4 (by simp [psort])]
    exact FZIOTEF_REFL _ fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact (STAB_5M3_SCS_p29 2 4 hd24).1
  · rw [show scsStabDiagV39 scs5M3 5 3 = scsStabDiagV39 scs5M3 0 3 from
      stab_eq_of_key_p29 5 3 0 3 (by simp [psort])]
    exact FZIOTEF_REFL _ fun s hs => by
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact (STAB_5M3_SCS_p29 0 3 hd03).1
  · rw [show scsStabDiagV39 scs5M3 6 4 = scsStabDiagV39 scs5M3 1 4 from
      stab_eq_of_key_p29 6 4 1 4 (by simp [psort])]
    exact FZIOTEF_TRANS _ _ _ (la29w2_oppArrow _ hscs14 (by decide))
      (la29w2_arrow_lift (YXIONXL3 (scsOppV39 (scsStabDiagV39 scs5M3 1 4)) 3
        (la29w2_opp_isScs _ hscs14)) (PROP_OPP_DIAG_5M3_02_p29.symm))
  -- DISCHARGES: HL `SET_EQ` reorientation (`psort` symmetry) plus
  -- FZIOTEF over the three representative diag-stabs.

/-- HOL `SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4` (HIJQAHA.hl:3299). -/
theorem SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29 :
    scsArrowV39 {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t}
      {scs4M6', scs4M7, scs4M8, scs3T1, scs3T4} := by
  have h3 : {scsStabDiagV39 scs5M3 0 2, scsStabDiagV39 scs5M3 0 3,
      scsStabDiagV39 scs5M3 2 4} =
      ({scsStabDiagV39 scs5M3 0 2} ∪ {scsStabDiagV39 scs5M3 0 3} ∪
        {scsStabDiagV39 scs5M3 2 4} : Set ScsV39) := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have h5 : ({scs3T4, scs4M6'} ∪ {scs4M7, scs3T1} ∪ {scs3T1, scs4M8} :
      Set ScsV39) =
      {scs4M6', scs4M7, scs4M8, scs3T1, scs3T4} := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have u12 : scsArrowV39
      ({scsStabDiagV39 scs5M3 0 2} ∪ {scsStabDiagV39 scs5M3 0 3})
      ({scs3T4, scs4M6'} ∪ {scs4M7, scs3T1}) :=
    FZIOTEF_UNION _ _ _ _ SCS_5M3_02_ARROW_3T4_4M6_p29 SCS_5M3_03_ARROW_3T1_4M7_p29
  have u : scsArrowV39
      ({scsStabDiagV39 scs5M3 0 2} ∪ {scsStabDiagV39 scs5M3 0 3} ∪
        {scsStabDiagV39 scs5M3 2 4})
      ({scs3T4, scs4M6'} ∪ {scs4M7, scs3T1} ∪ {scs3T1, scs4M8}) :=
    FZIOTEF_UNION _ _ _ _ u12 SCS_5M3_24_ARROW_3T1_4M8_p29
  have s3 : scsArrowV39 {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t}
      ({scsStabDiagV39 scs5M3 0 2} ∪ {scsStabDiagV39 scs5M3 0 3} ∪
        {scsStabDiagV39 scs5M3 2 4}) :=
    la29w2_arrow_tgt _ _ _ SET_EQ_DIAG_STAB_5M3_p29 h3
  exact FZIOTEF_TRANS _ _ _ s3
    (la29w2_arrow_tgt _ _ {scs4M6', scs4M7, scs4M8, scs3T1, scs3T4} u h5)
  -- DISCHARGES: HL FTRANS over `SET_EQ_DIAG_STAB_5M3`, the three
  -- composite slice arrows, and the prime bridges.

/-! ## Section E: the `scs_5M2` auxiliary bounds and the finale
(HIJQAHA.hl:3315-4145) -/

/-- HOL `h0_LT_B_SCS_5M2` (HIJQAHA.hl:3315). DISCHARGED: the a-bound is the
proved LocalAuto20 twin `h0_LT_B_SCS_5M2` (shape-matching, importable);
the b-bound is the funlist table evaluation on the five diagonal residue
pairs (`4*h0 < 6`), done by residue case work. -/
theorem h0_LT_B_SCS_5M2_p29 :
    (∀ i j, scsDiag 5 i j → 4 * h0 < scs5M2.b i j) ∧
      (∀ i j, scsDiag 5 i j → scs5M2.a i j ≤ cstab) := by
  refine ⟨fun i j hd => ?_, fun i j hd => h0_LT_B_SCS_5M2 i j hd⟩
  obtain ⟨h1, h2, h3⟩ := hd
  simp only [scs5M2, mkUnadornedV39]
  show funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
    ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5 i j > 4 * h0
  rw [funlist_mod5_p29]
  rcases penta_p29 i with hi | hi | hi | hi | hi <;>
  rcases penta_p29 j with hj | hj | hj | hj | hj <;>
  simp only [hi, hj] <;>
  simp [funlistV39, psort, assocdV39] <;>
  first
    | exact four_h0_lt_six_p20
    | omega

/-- HOL `B_LE_CSTAB_5M2` (HIJQAHA.hl:3328). DISCHARGED: edge residue case
work via `b_edge_5M2_p29` / `a_edge_5M2_p29` (`2*h0 ≤ cstab` is
LocalAuto20 `two_h0_le_cstab_p20`). -/
theorem B_LE_CSTAB_5M2_p29 :
    (∀ i, scs5M2.b i (i + 1) ≤ cstab) ∧ (∀ i, scs5M2.a i (i + 1) = 2) := by
  constructor
  · intro i
    rw [b_edge_5M2_p29]
    split_ifs with h5
    · exact le_rfl
    · exact two_h0_le_cstab_p20
  · intro i
    rw [a_edge_5M2_p29]

/-- HOL `B_LE_CSTAB_5M2_A_LT_B` (HIJQAHA.hl:3347). DISCHARGED: edge residue
case work (`2 < cstab`, `2 < 2*h0`). -/
theorem B_LE_CSTAB_5M2_A_LT_B_p29 : ∀ i : ℕ, 2 < scs5M2.b i (i + 1) := by
  intro i
  rw [b_edge_5M2_p29]
  split_ifs with h5
  · norm_num [cstab]
  · exact two_lt_two_h0_p20

/-- HOL `SCS_M_5M2` (HIJQAHA.hl:3395). DISCHARGED: funlist evaluation over
the five edge residues: `2*h0 < cstab` only at `i % 5 = 0` (and `2 < 2`
fails everywhere since `a(i,i+1) = 2`). The LocalAuto20 twin of this item
is itself `sorry`, so it is discharged here directly. -/
theorem SCS_M_5M2_p29 : scsM scs5M2 = {0} := by
  ext i
  simp only [scsM, Set.mem_setOf_eq, Set.mem_singleton_iff]
  have hk : scs5M2.k = 5 := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hi5, hval⟩ := h
    rw [hk] at hi5
    rw [b_edge_5M2_p29, a_edge_5M2_p29] at hval
    rcases hval with hval | hval
    · split_ifs at hval with h5
      · rw [Nat.mod_eq_of_lt hi5] at h5
        exact h5
      · exact absurd hval (lt_irrefl (2 * h0))
    · exact absurd hval (by norm_num)
  · subst h
    refine ⟨by rw [hk]; norm_num, ?_⟩
    rw [b_edge_5M2_p29]
    refine Or.inl ?_
    norm_num [h0, cstab]

/-- HOL `CARD_SCS_M_5M2` (HIJQAHA.hl:3369). DISCHARGED: from the singleton
computation `SCS_M_5M2_p29`. -/
theorem CARD_SCS_M_5M2_p29 : (scsM scs5M2).ncard ≤ 1 := by
  rw [SCS_M_5M2_p29]
  simp

/-- HOL `JCYFMRP_V2` (HIJQAHA.hl:3420), the `~(i MOD k IN scs_M s)` case-split
branch (proved 2026-11-12, lane jv23-w1): the residue `i % s.k` lies outside
`scsM s`, so unfolding the `scsM` predicate gives the two tight-edge bounds
`b (i%k) (i%k+1) ≤ 2*h0` and `a (i%k) (i%k+1) ≤ 2` at that residue;
`SCS_A_2_p27` supplies `2 ≤ a`, turning the `a` bound into equality, and the
`CHANGE_A/B_SCS_MOD_p28` mod folds transport both facts to the edge `(i, i+1)`
itself (witness `i`, with its `dist = 2` hypothesis). -/
private theorem jcyfmrp_v2_not_mem_p29 (s : ScsV39) (v : ℕ → V3) (i : ℕ)
    (hk3 : 3 < s.k) (hs : isScsV39 s) (hdist : dist (v i) (v (i + 1)) = 2)
    (hi : i % s.k ∉ scsM s) :
    ∃ i1, s.b i1 (i1 + 1) ≤ 2 * h0 ∧ s.a i1 (i1 + 1) = 2 ∧
      dist (v i1) (v (i1 + 1)) = 2 := by
  classical
  have hik : i % s.k < s.k := Nat.mod_lt i (by omega)
  rw [scsM, Set.mem_setOf_eq] at hi
  have hb_le : s.b (i % s.k) (i % s.k + 1) ≤ 2 * h0 := by
    by_contra h'
    push_neg at h'
    exact hi ⟨hik, Or.inl h'⟩
  have ha_le2 : s.a (i % s.k) (i % s.k + 1) ≤ 2 := by
    by_contra h'
    push_neg at h'
    exact hi ⟨hik, Or.inr h'⟩
  have ha_eq : s.a (i % s.k) (i % s.k + 1) = 2 :=
    le_antisymm ha_le2 (SCS_A_2_p27 s hs (i % s.k))
  have h1k : 1 < s.k := by omega
  have hmod : (i + 1) % s.k = (i % s.k + 1) % s.k :=
    (mod_add_c_p27 (i := i) (c := 1) h1k).symm
  have hmodi : i % s.k = i % s.k % s.k := (Nat.mod_mod i s.k).symm
  have hb_i : s.b i (i + 1) ≤ 2 * h0 := by
    rw [CHANGE_B_SCS_MOD_p28 s hs (j := i + 1) (j1 := i % s.k + 1) (l := i)
      (l1 := i % s.k) hmod hmodi]
    exact hb_le
  have ha_i : s.a i (i + 1) = 2 := by
    rw [CHANGE_A_SCS_MOD_p28 s hs (j := i + 1) (j1 := i % s.k + 1) (l := i)
      (l1 := i % s.k) hmod hmodi]
    exact ha_eq
  exact ⟨i, hb_i, ha_i, hdist⟩

/-- HOL `JCYFMRP_V2` (HIJQAHA.hl:3420).  Case split on `i % s.k ∈ scsM s`
(faithful to the HOL `SET_RULE` dichotomy).  The `∉` branch is discharged by
`jcyfmrp_v2_not_mem_p29` above.  The `∈` branch is the HOL singleton route
(HIJQAHA.hl:3427-3461): `scsM s = {i % s.k}` off `(scsM s).ncard ≤ 1`,
`SCS_M_EQ_1_p27` at `i + 1` gives the two tight-edge bounds there, and
`TFITSKC_p27` on the fixed edge `i` closes the matching distance. -/
theorem JCYFMRP_V2_p29 : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (v : ℕ → V3) (i : ℕ), 3 < s.k → isScsV39 s →
      v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
      dist (v i) (v (i + 1)) = 2 → (scsM s).ncard ≤ 1 →
      (∀ i j, scsDiag s.k i j →
        s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧ 4 * h0 < s.b i j) →
      (∀ i, s.a i (i + 1) < s.b i (i + 1)) →
      ∃ i1, s.b i1 (i1 + 1) ≤ 2 * h0 ∧ s.a i1 (i1 + 1) = 2 ∧
        dist (v i1) (v (i1 + 1)) = 2 := by
  intro hmnl s v i hk3 hs hMMs hgen hbasic hdist hM hdiag hadge
  classical
  by_cases hi : i % s.k ∈ scsM s
  · have hfin : (scsM s).Finite := FINITE_SCS_M_p27 s
    have huniq : ∀ y ∈ scsM s, ∀ z ∈ scsM s, y = z :=
      (Set.ncard_le_one hfin).mp hM
    have hMs : scsM s = {i % s.k} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun y hy => huniq y hy (i % s.k) hi⟩
    have hne : ¬ ((i + 1) % s.k = i % s.k) :=
      (succ_mod_ne_p27 (k := s.k) (i := i) (by omega)).symm
    obtain ⟨hb12, ha12⟩ := SCS_M_EQ_1_p27 s (i % s.k) hMs hs (i + 1) hne
    have ha23 : s.a (i + 2) (i + 3) < s.b (i + 2) (i + 3) := hadge (i + 2)
    have h2a : (2 : ℝ) ≤ s.a i (i + 1) := SCS_A_2_p27 s hs i
    have hb0gt : (2 : ℝ) < s.b i (i + 1) := lt_of_le_of_lt h2a (hadge i)
    have hdist2 := TFITSKC_p27 hmnl s v i ha23 hk3 hs hMMs hgen hbasic
      ha12 hb12 hdist hb0gt hdiag
    exact ⟨i + 1, hb12, ha12, hdist2⟩
  · exact jcyfmrp_v2_not_mem_p29 s v i hk3 hs hdist hi
  -- DISCHARGES (2026-11-13, lane tfitskc-w1): the `∈` fork of
  -- HIJQAHA.hl:3427-3461 — singleton from `FINITE_SCS_M_p27` +
  -- `Set.ncard_le_one` + `Set.eq_singleton_iff_unique_mem`; bounds at `i + 1`
  -- off `SCS_M_EQ_1_p27` (LA27); `TFITSKC_p27` (LA27, lane tfitskc-w1
  -- patch-1) closes `dist (v (i+1)) (v (i+2)) = 2`; witness `i + 1`.
  -- No new sorry; theorem axioms face = standard three.

/-- HOL `JCYFMRP_V3` (HIJQAHA.hl:3487). -/
theorem JCYFMRP_V3_p29 : main_nonlinear_terminal_v11 →
    ∀ (s : ScsV39) (v : ℕ → V3), 3 < s.k → isScsV39 s →
      v ∈ MMsV39 s → scsGeneric v → scsBasicV39 s →
      (scsM s).ncard ≤ 1 →
      (∀ i j, scsDiag s.k i j →
        s.a i j ≤ cstab ∧ cstab < dist (v i) (v j) ∧ 4 * h0 < s.b i j) →
      (∀ i, s.a i (i + 1) < s.b i (i + 1)) →
      (∀ i, s.a i (i + 1) = 2) →
      ∃ i1, s.b i1 (i1 + 1) ≤ 2 * h0 ∧ s.a i1 (i1 + 1) = 2 ∧
        dist (v i1) (v (i1 + 1)) = 2 := by
  intro hmnl s v hk3 hs hMMs hgen hbasic hM hdiag hadge ha2
  obtain ⟨i, hi⟩ := JCYFMRP_p27 hmnl s v hk3 hs hMMs hgen hbasic
    (fun i2 j2 hd2 => (hdiag i2 j2 hd2).2.2) hM ha2
    (fun i2 j2 hd2 => ⟨(hdiag i2 j2 hd2).1, (hdiag i2 j2 hd2).2.1⟩)
  exact JCYFMRP_V2_p29 hmnl s v i hk3 hs hMMs hgen hbasic hi hM hdiag hadge
  -- DISCHARGES (2026-11-13, lane tfitskc-w1): HOL HIJQAHA.hl:3498-3507 — the
  -- HOL `MP` on the `JCYFMRP` conclusion with the uniform `a (i,i+1) = 2`
  -- row: `JCYFMRP_p27` (LA27, proved) supplies the tight edge `i`, then
  -- `JCYFMRP_V2_p29` at that same `i` discharges the goal directly.  No new
  -- sorry; theorem axioms face = standard three.

/-- HOL `ARC_222` (HIJQAHA.hl:3512). DISCHARGED: the `arclength2` route —
PackingAuto18's proved `arclength2` (importable, shape-matching) at `h = 1`
plus the `arccos (1/2) = pi/3` evaluation, exactly the `e4` step of the
PROVED `PackingAuto18.yssk_reduction` (small documented shim). -/
theorem ARC_222_p29 : arcLength 2 2 2 = Real.pi / 3 := by
  have h1 : arcLength 2 (2 * 1) 2 = Real.arccos (1 / 2) :=
    arclength2 (by norm_num) (by have hv : h0 = 1.26 := rfl; linarith)
  rw [show 2 * 1 = (2:ℝ) from by ring] at h1
  rw [h1, Real.arccos_eq_pi_div_two_sub_arcsin, ← Real.sin_pi_div_six,
    Real.arcsin_sin] <;> linarith [Real.pi_pos]

/-- HOL `KEITDWB` = `ARCV_INEQUALTY` (trig2.hl:1050-1090): the angle
triangle inequality, `arcV p u v ≤ arcV p u x + arcV p x v`.  Private
in-place copy of `Kepler.Text.KEITDWB_kit` (YebwjngKit.lean:134): that
kit transitively imports LocalAuto29 (import cycle), so its public
theorem cannot be consumed here.  The Cauchy–Schwarz core of the HOL
proof is `InnerProductGeometry.angle_le_angle_add_angle` in Mathlib;
this is the bridge through `arcV p a b = angle (a - p) (b - p)`. -/
private theorem p29keitdwb (p u v x : V3) (_hxp : x ≠ p) (_hup : u ≠ p)
    (_hvp : v ≠ p) : arcV p u v ≤ arcV p u x + arcV p x v := by
  have hdot : ∀ a b : V3, a ⬝ᵥ b = inner ℝ a b := by
    intro a b
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by
      simp [RCLike.inner_apply, mul_comm]
  have e : ∀ a b : V3, arcV p a b = InnerProductGeometry.angle (a - p) (b - p) := by
    intro a b
    have hnum : (a - p) ⬝ᵥ (b - p) = inner ℝ (a - p) (b - p) := hdot _ _
    have hd1 : dist a p = ‖a - p‖ := dist_eq_norm a p
    have hd2 : dist b p = ‖b - p‖ := dist_eq_norm b p
    show Real.arccos (((a - p) ⬝ᵥ (b - p)) / (dist a p * dist b p)) =
      Real.arccos (inner ℝ (a - p) (b - p) / (‖a - p‖ * ‖b - p‖))
    rw [hnum, hd1, hd2]
  rw [e u v, e u x, e x v]
  exact InnerProductGeometry.angle_le_angle_add_angle (u - p) (x - p) (v - p)

/-- Cosine-law form of `arcV 0 a b`: `arcV 0 a b = arccos (1 - xrr ‖a‖ ‖b‖
(dist a b) / 8)` (HOL `arcVarc` + `arclength_xrr` collapsed into one
identity).  Private in-place copy of `Kepler.Text.vasArcKit_arcV_eq_acs`
(VasArcKit.lean:58): that kit transitively imports LocalAuto29 (import
cycle), so its public theorem cannot be consumed here. -/
private theorem p29arcV_eq_acs (a b : V3) (ha : a ≠ 0) (hb : b ≠ 0) :
    arcV 0 a b = Real.arccos (1 - xrr ‖a‖ ‖b‖ (dist a b) / 8) := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hdot : a ⬝ᵥ b = inner ℝ a b := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by
      simp [RCLike.inner_apply, mul_comm]
  have hcos : 2 * (a ⬝ᵥ b) = ‖a‖ * ‖a‖ + ‖b‖ * ‖b‖ - dist a b * dist a b := by
    have h := norm_sub_sq_real a b
    rw [dist_eq_norm, hdot]
    nlinarith [h]
  simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right]
  have harg : (a ⬝ᵥ b) / (‖a‖ * ‖b‖) = 1 - xrr ‖a‖ ‖b‖ (dist a b) / 8 := by
    unfold xrr
    field_simp
    nlinarith [hcos]
  rw [harg]

/-- The `xrr` envelope at the `(2,2)` dipole (HOL `OIQKKEP`'s core,
HIJQAHA.hl:3524-3533): on radii `a b ≥ 2` the value `xrr a b 2` is at
most `4` (cosine at least `1/2`, i.e. angle at most `pi/3`).  One-shot
`nlinarith` in place of HOL's `xrr_increasing`/`xrr_decreasing` chain. -/
private theorem p29xrr_two_le_four (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    xrr a b 2 ≤ 4 := by
  have hp : (0:ℝ) < 2 * a * b := by nlinarith [ha, hb]
  have hab : a * b ≤ a * a + b * b - 2 * 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb), sq_nonneg (a - b)]
  have hx : (1:ℝ) / 2 ≤ (a * a + b * b - 2 * 2) / (2 * a * b) := by
    rw [le_div_iff₀ hp]
    nlinarith [hab]
  have h1 : (1:ℝ) - (a * a + b * b - 2 * 2) / (2 * a * b) ≤ 1 / 2 := by linarith
  unfold xrr
  linarith

/-- HOL `xrr_le_1553` (HIJQAHA.hl:3517). -/
theorem xrr_le_1553_p29 : ∀ v u w : V3, v ∈ ballAnnulus → u ∈ ballAnnulus →
    w ∈ ballAnnulus → ¬Collinear ℝ ({0, v, u} : Set V3) →
    dist v w = 2 → dist w u = 2 →
    xrr (norm v) (norm u) (norm (v - u)) ≤ 15.53 := by
  intro v u w hv hu hw _hcol hvw hwu
  -- annulus lower radii (HOL `ckq_in_ball_annulus`; the `2.52` upper
  -- bound is not needed on this route)
  have hv2 : (2:ℝ) ≤ ‖v‖ := by
    have h := hv
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      not_lt, dist_zero_right] at h
    exact h.2
  have hu2 : (2:ℝ) ≤ ‖u‖ := by
    have h := hu
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      not_lt, dist_zero_right] at h
    exact h.2
  have hw2 : (2:ℝ) ≤ ‖w‖ := by
    have h := hw
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      not_lt, dist_zero_right] at h
    exact h.2
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv2; norm_num at hv2
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu2; norm_num at hu2
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw2; norm_num at hw2
  -- `arccos (1/2) = pi/3` (HOL `ARC_222` off `arclength2`; here direct)
  have hpi3 : Real.arccos ((1:ℝ) / 2) = Real.pi / 3 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin, ← Real.sin_pi_div_six, Real.arcsin_sin]
    <;> linarith [Real.pi_pos]
  -- each 2-edge subtends at most pi/3 at the origin (HOL `OIQKKEP`)
  have hvw3 : arcV 0 v w ≤ Real.pi / 3 := by
    have hx4 : xrr ‖v‖ ‖w‖ 2 ≤ 4 := p29xrr_two_le_four ‖v‖ ‖w‖ hv2 hw2
    have e : arcV 0 v w = Real.arccos (1 - xrr ‖v‖ ‖w‖ 2 / 8) := by
      rw [p29arcV_eq_acs v w hv0 hw0, hvw]
    rw [e, ← hpi3]
    exact Real.arccos_le_arccos (by linarith)
  have hwu3 : arcV 0 w u ≤ Real.pi / 3 := by
    have hx4 : xrr ‖w‖ ‖u‖ 2 ≤ 4 := p29xrr_two_le_four ‖w‖ ‖u‖ hw2 hu2
    have e : arcV 0 w u = Real.arccos (1 - xrr ‖w‖ ‖u‖ 2 / 8) := by
      rw [p29arcV_eq_acs w u hw0 hu0, hwu]
    rw [e, ← hpi3]
    exact Real.arccos_le_arccos (by linarith)
  -- spherical triangle inequality: the v-u angle is at most 2pi/3
  have htri : arcV 0 v u ≤ arcV 0 v w + arcV 0 w u :=
    p29keitdwb 0 v u w hw0 hv0 hu0
  have hsum : arcV 0 v u ≤ 2 * Real.pi / 3 := by linarith
  -- cosine-law form of `arcV 0 v u`
  have hacs : arcV 0 v u
      = Real.arccos (1 - xrr ‖v‖ ‖u‖ ‖v - u‖ / 8) := by
    rw [p29arcV_eq_acs v u hv0 hu0, dist_eq_norm]
  -- two-sided `0 <= xrr <= 16` from the plain (non-strict) triangle
  -- inequalities; HOL's strict `ups_x > 0` from non-collinearity is not
  -- needed at this step, so the `_hcol` hypothesis goes unused
  have hpv : (0:ℝ) < 2 * ‖v‖ * ‖u‖ := by nlinarith [hv2, hu2]
  have hrev : |‖v‖ - ‖u‖| ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
  have hsqle := sq_le_sq' (abs_le.mp hrev).1 (abs_le.mp hrev).2
  have hxlo : (0:ℝ) ≤ xrr ‖v‖ ‖u‖ ‖v - u‖ := by
    have hx : (‖v‖ * ‖v‖ + ‖u‖ * ‖u‖ - ‖v - u‖ * ‖v - u‖) / (2 * ‖v‖ * ‖u‖) ≤ 1 := by
      rw [div_le_iff₀ hpv]
      nlinarith [hsqle]
    unfold xrr
    linarith
  have htri2 : ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
  have hsqhi : ‖v - u‖ * ‖v - u‖ ≤ (‖v‖ + ‖u‖) * (‖v‖ + ‖u‖) :=
    mul_self_le_mul_self (norm_nonneg _) htri2
  have hxhi : xrr ‖v‖ ‖u‖ ‖v - u‖ ≤ 16 := by
    have hx : -(1:ℝ)
        ≤ (‖v‖ * ‖v‖ + ‖u‖ * ‖u‖ - ‖v - u‖ * ‖v - u‖) / (2 * ‖v‖ * ‖u‖) := by
      rw [le_div_iff₀ hpv, neg_mul, one_mul]
      nlinarith [hsqhi]
    unfold xrr
    linarith
  -- close: `arccos` antitone on `[0, pi]` via `cos`
  rw [hacs] at hsum
  have hcos23 : Real.cos (2 * Real.pi / 3) = -((1:ℝ) / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hanti := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
    (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi) hsum
  have hcosvu : Real.cos (Real.arccos (1 - xrr ‖v‖ ‖u‖ ‖v - u‖ / 8))
      = 1 - xrr ‖v‖ ‖u‖ ‖v - u‖ / 8 :=
    Real.cos_arccos (by linarith) (by linarith)
  rw [hcos23, hcosvu] at hanti
  have h12 : xrr ‖v‖ ‖u‖ ‖v - u‖ ≤ 12 := by linarith
  exact h12.trans (by norm_num : (12:ℝ) ≤ 15.53)
  -- DISCHARGED (2026-11-13, lane xrr1553-w1): HOL HIJQAHA.hl:3517-3557 —
  -- `ARCV_INEQUALTY` (private copy `p29keitdwb` of YebwjngKit's
  -- `KEITDWB_kit`, cycle-safe) + two `OIQKKEP` cores (`p29xrr_two_le_four`:
  -- radii >= 2, 2-edge => arcV <= pi/3) + cosine-law bridge
  -- (`p29arcV_eq_acs`, private copy of VasArcKit's `vasArcKit_arcV_eq_acs`)
  -- + `Real.arccos_le_arccos`/`Real.cos_le_cos_of_nonneg_of_le_pi`; the
  -- xrr <= 12 bound is closed by the cos round-trip needing only the
  -- non-strict `0 <= xrr <= 16` (plain triangle inequalities), so HOL's
  -- `NOT_COL_EQ_UPS_X_POS` strict step is bypassed and the non-collinearity
  -- hypothesis is genuinely unused.  No new sorry; theorem axioms face =
  -- standard three (probe: logs/probe_xrr1553.log).

/-- HOL `xrr_le_1553_BB` (HIJQAHA.hl:3559). -/
theorem xrr_le_1553_BB_p29 (s : ScsV39) (v : ℕ → V3) (i : ℕ)
    (hbb : BBsV39 s v) : dist (v i) (v (i + 1)) = 2 →
    dist (v (i + 1)) (v (i + 2)) = 2 →
    ¬Collinear ℝ ({0, v i, v (i + 2)} : Set V3) →
    xrr (norm (v i)) (norm (v (i + 2))) (norm (v i - v (i + 2))) ≤ 15.53 := by
  intro h1 h2 hcol
  exact xrr_le_1553_p29 (v i) (v (i + 2)) (v (i + 1))
    (hbb.1 (Set.mem_range.mpr ⟨i, rfl⟩))
    (hbb.1 (Set.mem_range.mpr ⟨i + 2, rfl⟩))
    (hbb.1 (Set.mem_range.mpr ⟨i + 1, rfl⟩)) hcol h1 h2
  -- DISCHARGED (2026-11-13, lane xrr1553-w1): HOL HIJQAHA.hl:3559-3567 —
  -- direct application of `xrr_le_1553_p29` at `v i, v (i+2), v (i+1)`;
  -- annulus membership of the three vertices from `BBsV39`'s first
  -- conjunct (`Set.range v ⊆ ballAnnulus`, HOL `WL_IN_BALL_ANNULUS`).
  -- No new sorry; theorem axioms face = standard three.

/-- HOL `J_SCS_5M2_0` (HIJQAHA.hl:3574). -/
theorem J_SCS_5M2_0_p29 : ∀ (i j : ℕ), ¬scs5M2.J j i := by
  intro i j
  simp [scs5M2, mkUnadornedV39]

/-- HOL `PROPERTIES_GENERIC` (NKEZBFC.hl:460): the two-line corollary of
`PROPERTIES_GENERIC_LOCAL_FAN` (LA9) at the members of the pair `{v, w}` —
`u ∈ {v, w}` splits into two direct applications.  Supplies the missing
`PROPERTIES_GENERIC` premise of `SCS_5M2_IMP_SCS_5T1_p29`
(closure-matrix row 11).  The `LocalFan`→`localFan_p2` bridge reuses the
`localFanEquiv_p35`↔`of_localFan_p3` route of `JCYFMRP_p27` (LA27). -/
theorem PROPERTIES_GENERIC_p29 (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3))
    (v w : V3) (h1 : LocalFan V E FF) (h2 : v ∈ V) (h3 : w ∈ V) (h5 : Generic V E) :
    ∀ u u1 : V3, u ∈ ({v, w} : Set V3) → u1 ∈ V → u ≠ u1 →
      ¬ Collinear ℝ ({0, u, u1} : Set V3) := by
  have hlf2 : localFan_p2 V E FF :=
    localFan_p2.of_localFan_p3 (localFanEquiv_p35.mp h1)
  have hg2 : generic_p2 V E := fun v w u h1 h2 => h5 v w u h1 h2
  intro u u1 hu hu1 huu1
  rcases hu with huv | huw
  · rw [huv] at huu1 ⊢
    exact PROPERTIES_GENERIC_LOCAL_FAN_p9 hlf2 (fun _ _ => True.intro) hg2 v h2 u1 hu1
      (Ne.symm huu1)
  · rw [huw] at huu1 ⊢
    exact PROPERTIES_GENERIC_LOCAL_FAN_p9 hlf2 (fun _ _ => True.intro) hg2 w h3 u1 hu1
      (Ne.symm huu1)

/-- HOL `SCS_5M2_IMP_SCS_5T1` (HIJQAHA.hl:3579). DISCHARGED
(2026-11-14, lane scs5m2asm-w1): the HOL terminal-nonlinear assembly. The
`scs_5M2` realisation with all diag distances `> cstab` realises `scs_5T1`:
genericity via `RRCWNSJ_p26`, one tight edge by `JCYFMRP_V3_p29` and the
`JLXFDMJ_ge4_p27` transfer (`scsM scs5M2 = {0}`); a three-way azimuth split
at vertices 0 and 1 proves `dist (v 0) (v 1) = 2` — the `azim = pi` branches
close by `NUXCOEAv2_p28` at `(l, j) = (0, 4)` and `(1, 2)` (the
`coplanar_aff_gt_simple_p18` aff-membership, the `PROPERTIES_GENERIC_p29`
non-collinearities, and the not-lunar facts from genericity), the
`azim < pi` branch by `IUNBUIG_p18` (its `hdist` slot is the JLXFDMJ
transfer, its `hxrr` slots the two `xrr_le_1553_BB_p29` bounds at `3` and
`1` with non-collinearity from `PROPERTIES_GENERIC_p29`); mod-5 periodicity
extends the edge equation to all `j`; the edge equation plus the annulus
bound give `BBsV39 scs5T1 v` (`csAdj` case split), and `XWNHLMD_MM_p26`
transports the witness to `MMsV39 scs5T1 ≠ ∅` (its `taustar < 0` subgoal is
`TAUSTAR_LE_0_XWNHLMD` over the same BBs data). -/
theorem SCS_5M2_IMP_SCS_5T1_p29 : main_nonlinear_terminal_v11 →
    ∀ v : ℕ → V3, v ∈ MMsV39 scs5M2 →
      (∀ i j, scsDiag 5 i j → cstab < dist (v i) (v j)) →
      MMsV39 scs5T1 ≠ ∅ := by
  intro hmnt v hvM hall
  -- the shared datum (HOL ABBREV_TAC V/E/FF) and the system facts
  set V := Set.range v with hVdef
  set E := Set.range (fun i : ℕ => ({v i, v (i + 1)} : Set V3)) with hEdef
  set FF := Set.range (fun i : ℕ => (v i, v (i + 1))) with hFFdef
  have hscs2 : isScsV39 scs5M2 := SCS_5M2_IS_SCS
  have hbasic2 : scsBasicV39 scs5M2 := SCS_5M2_BASIC
  have hscs1 : isScsV39 scs5T1 := SCS_5T1_IS_SCS_p29
  have hbasic1 : scsBasicV39 scs5T1 := SCS_5T1_BASIC_p29
  have hBB : BBsV39 scs5M2 v := MMS_IMP_BBS_p28 scs5M2 v hvM
  have hper : Periodic v 5 := hBB.2.1
  have hann : ∀ i : ℕ, v i ∈ ballAnnulus := fun i => hBB.1 (Set.mem_range.mpr ⟨i, rfl⟩)
  have hvin : ∀ i : ℕ, v i ∈ V := fun i => Set.mem_range.mpr ⟨i, rfl⟩
  have hvv := BB_VV_FUN_EQ_p26 scs5M2 v hscs2 hBB
  have hvv5 : ∀ a b : ℕ, v a = v b ↔ a % 5 = b % 5 := hvv
  have hv5 : v 5 = v 0 := hper 0
  have hv6 : v 6 = v 1 := hper 1
  have hclf : ConvexLocalFan V E FF := by
    rcases hBB.2.2.2 with h3 | hcf
    · exact absurd h3 (by rw [K_SCS_5M2]; norm_num)
    · exact hcf
  have hlf : LocalFan V E FF := hclf.1
  obtain ⟨h0b4, h0a2⟩ := h0_LT_B_SCS_5M2_p29
  obtain ⟨hbc, ha2⟩ := B_LE_CSTAB_5M2_p29
  have hbgt : ∀ i : ℕ, 2 < scs5M2.b i (i + 1) := B_LE_CSTAB_5M2_A_LT_B_p29
  -- genericity (HOL RRCWNSJ instantiation at scs_5M2)
  have hgenV : Generic V E := RRCWNSJ_p26 hmnt scs5M2 v hscs2 hbasic2 hvM
    (by rw [K_SCS_5M2]; norm_num) h0b4 (fun i j hd => ⟨h0a2 i j hd, hall i j hd⟩) hbc
  -- the four `PROPERTIES_GENERIC` pair instantiations (HOL Nkezbfc_local)
  have pg14 := PROPERTIES_GENERIC_p29 V E FF (v 1) (v 4) hlf (hvin 1) (hvin 4) hgenV
  have pg20 := PROPERTIES_GENERIC_p29 V E FF (v 2) (v 0) hlf (hvin 2) (hvin 0) hgenV
  have pg03 := PROPERTIES_GENERIC_p29 V E FF (v 0) (v 3) hlf (hvin 0) (hvin 3) hgenV
  have pg13 := PROPERTIES_GENERIC_p29 V E FF (v 1) (v 3) hlf (hvin 1) (hvin 3) hgenV
  have hne03 : v 0 ≠ v 3 := fun h => by have hm := (hvv5 0 3).mp h; norm_num at hm
  have hne13 : v 1 ≠ v 3 := fun h => by have hm := (hvv5 1 3).mp h; norm_num at hm
  have hne20 : v 2 ≠ v 0 := fun h => by have hm := (hvv5 2 0).mp h; norm_num at hm
  have hne10 : v 1 ≠ v 4 := fun h => by have hm := (hvv5 1 4).mp h; norm_num at hm
  -- non-collinearity of the neighbours (HOL collinear SUBGOAL_THENs)
  have hcol4 : ∀ j : ℕ, v j ≠ v 4 → ¬Collinear3 0 (v 4) (v j) :=
    fun j hj => pg14 (v 4) (v j) (Or.inr rfl) (hvin j) (Ne.symm hj)
  have hcol1 : ∀ j : ℕ, v j ≠ v 1 → ¬Collinear3 0 (v 1) (v j) :=
    fun j hj => pg14 (v 1) (v j) (Or.inl rfl) (hvin j) (Ne.symm hj)
  have hcol0 : ∀ j : ℕ, v j ≠ v 0 → ¬Collinear3 0 (v 0) (v j) :=
    fun j hj => pg20 (v 0) (v j) (Or.inr rfl) (hvin j) (Ne.symm hj)
  -- funlist table cells used by the NUXCOEAv2 edge pins
  have ha20 : scs5M2.a 2 1 = 2 := by
    simp [scs5M2, mkUnadornedV39, funlistV39, psort, assocdV39]
  have ha40 : scs5M2.a 4 0 = 2 := by
    simp [scs5M2, mkUnadornedV39, funlistV39, psort, assocdV39]
  have ha15 : scs5M2.a 1 5 = 2 := by
    simp [scs5M2, mkUnadornedV39, funlistV39, psort, assocdV39]
  have hb21 : scs5M2.b 2 1 = 2 * h0 := by
    simp [scs5M2, mkUnadornedV39, funlistV39, psort, assocdV39]
  have hb40 : scs5M2.b 4 0 = 2 * h0 := by
    simp [scs5M2, mkUnadornedV39, funlistV39, psort, assocdV39]
  -- one tight edge, then the JLXFDMJ transfer: all edges with j % 5 ≠ 0
  have hdiagJ : ∀ i j, scsDiag 5 i j → scs5M2.a i j ≤ cstab ∧
      cstab < dist (v i) (v j) ∧ 4 * h0 < scs5M2.b i j :=
    fun i j hd => ⟨h0a2 i j hd, hall i j hd, h0b4 i j hd⟩
  have hdiagJ2 : ∀ i j, scsDiag 5 i j → scs5M2.a i j ≤ cstab ∧
      cstab < dist (v i) (v j) :=
    fun i j hd => ⟨h0a2 i j hd, hall i j hd⟩
  have hadge : ∀ i, scs5M2.a i (i + 1) < scs5M2.b i (i + 1) :=
    fun i => by rw [ha2 i]; exact hbgt i
  obtain ⟨i1, hbi1, -, hdi1⟩ := JCYFMRP_V3_p29 hmnt scs5M2 v (by rw [K_SCS_5M2]; norm_num)
    hscs2 hvM hgenV hbasic2 CARD_SCS_M_5M2_p29 hdiagJ hadge ha2
  have hdistJ5 : ∀ j : ℕ, j % 5 ≠ 0 → dist (v j) (v (j + 1)) = 2 :=
    fun j hj => JLXFDMJ_ge4_p27 hmnt scs5M2 v i1 (by rw [K_SCS_5M2]; norm_num)
      hscs2 hvM hgenV hbasic2 hdi1 h0b4 CARD_SCS_M_5M2_p29 hdiagJ2 hadge (ha2 i1) hbi1 j
      (by rw [K_SCS_5M2, SCS_M_5M2_p29, Set.mem_singleton_iff]; exact hj)
  -- the rho/ivs identifications (HOL BB_RHO_NODE_IVS)
  have hBB0 := BB_RHO_NODE_IVS_p26 scs5M2 5 v (v 0) V E FF 0 rfl rfl hVdef.symm hEdef.symm
    hFFdef.symm hscs2 (by norm_num) hBB
  have hBB1 := BB_RHO_NODE_IVS_p26 scs5M2 5 v (v 1) V E FF 1 rfl rfl hVdef.symm hEdef.symm
    hFFdef.symm hscs2 (by norm_num) hBB
  have hinjV : ∀ i j : ℕ, i < 5 ∧ j < 5 ∧ v i = v j → i = j := by
    intro i j ⟨hi, hj, heq⟩
    have hmod := (hvv5 i j).mp heq
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    exact hmod
  -- az ≤ pi at the two pinned vertices (model-level az ≤ pi route)
  have haz0le : azim 0 (v 0) (v 1) (v 4) ≤ Real.pi :=
    convex_local_fan_azim_le_pi v 5 0 hper (by norm_num) hinjV hclf hBB.1
  have haz1le : azim 0 (v 1) (v 2) (v 5) ≤ Real.pi :=
    convex_local_fan_azim_le_pi v 5 1 hper (by norm_num) hinjV hclf hBB.1
  -- the xrr bounds for IUNBUIG (HOL xrr_le_1553_BB at 3 and 1)
  have hcolx1 : ¬ Collinear ℝ ({0, v 3, v 5} : Set V3) := by
    rw [hv5, show ({0, v 3, v 0} : Set V3) = {0, v 0, v 3} from by
      rw [Set.pair_comm (v 3) (v 0)]]
    exact pg03 (v 0) (v 3) (Or.inl rfl) (hvin 3) hne03
  have hcolx2 : ¬ Collinear ℝ ({0, v 1, v 3} : Set V3) :=
    pg13 (v 1) (v 3) (Or.inl rfl) (hvin 3) hne13
  have hxrr1 : xrr ‖v 0‖ ‖v 3‖ (dist (v 0) (v 3)) ≤ 15.53 := by
    have h0 := xrr_le_1553_BB_p29 scs5M2 v 3 hBB (hdistJ5 3 (by norm_num))
      (hdistJ5 4 (by norm_num)) hcolx1
    rw [hv5] at h0
    rw [dist_eq_norm (v 0) (v 3)]
    have hd : ‖v 3 - v 0‖ = ‖v 0 - v 3‖ := by
      rw [← neg_sub]; exact norm_neg _
    have hs : xrr ‖v 3‖ ‖v 0‖ ‖v 3 - v 0‖ = xrr ‖v 0‖ ‖v 3‖ ‖v 0 - v 3‖ := by
      rw [hd]; simp only [xrr]; ring
    exact hs ▸ h0
  have hxrr2 : xrr ‖v 1‖ ‖v 3‖ (dist (v 1) (v 3)) ≤ 15.53 :=
    xrr_le_1553_BB_p29 scs5M2 v 1 hBB (hdistJ5 1 (by norm_num)) (hdistJ5 2 (by norm_num)) hcolx2
  -- not-lunar facts for NUXCOEAv2 (HOL CIZMRRH + genericity route)
  have hlunar0 : ∀ (V' : Set V3) (E' : Set (Set V3)) (v1 : V3),
      V' = Set.range v →
        E' = Set.range (fun i : ℕ => ({v i, v (i + 1)} : Set V3)) →
          ¬ Lunar v1 (v 0) V' E' := by
    intro V' E' v1 hV' hE' hL
    obtain ⟨-, hsub, hne, hcol⟩ := hL
    have hv1 : v1 ∈ V := by
      have hv1' : v1 ∈ V' := hsub (Set.mem_insert v1 {v 0})
      rw [hV'] at hv1'
      exact hv1'
    obtain ⟨j, hj⟩ := hv1
    subst hj
    by_cases hcase : j % 5 = 0
    · exact absurd ((hvv5 j 0).mpr hcase) hne
    · have hc : ¬ Collinear ℝ ({0, v 0, v j} : Set V3) :=
        hcol0 j (fun h => hcase ((hvv5 j 0).mp h))
      have e : ({0, v j, v 0} : Set V3) = {0, v 0, v j} := by
        rw [Set.pair_comm (v j) (v 0)]
      exact hc (e ▸ hcol)
  have hlunar1 : ∀ (V' : Set V3) (E' : Set (Set V3)) (v1 : V3),
      V' = Set.range v →
        E' = Set.range (fun i : ℕ => ({v i, v (i + 1)} : Set V3)) →
          ¬ Lunar v1 (v 1) V' E' := by
    intro V' E' v1 hV' hE' hL
    obtain ⟨-, hsub, hne, hcol⟩ := hL
    have hv1 : v1 ∈ V := by
      have hv1' : v1 ∈ V' := hsub (Set.mem_insert v1 {v 1})
      rw [hV'] at hv1'
      exact hv1'
    obtain ⟨j, hj⟩ := hv1
    subst hj
    by_cases hcase : j % 5 = 1
    · exact absurd ((hvv5 j 1).mpr hcase) hne
    · have hc : ¬ Collinear ℝ ({0, v 1, v j} : Set V3) :=
        hcol1 j (fun h => hcase ((hvv5 j 1).mp h))
      have e : ({0, v j, v 1} : Set V3) = {0, v 1, v j} := by
        rw [Set.pair_comm (v j) (v 1)]
      exact hc (e ▸ hcol)
  -- the three-way azimuth split (HOL elements 2-16) pinning dist (v 0, v 1)
  have hdist01 : dist (v 0) (v 1) = 2 := by
    rcases eq_or_lt_of_le haz0le with haz0eq | haz0lt
    · -- azim 0 (v 0) (v 1) (v 4) = pi: NUXCOEAv2 at (l, j) = (0, 4)
      have hcp4 : Coplanar ({0, v 4, v 5, v 6} : Set V3) := by
        rw [hv5, hv6]
        have e : ({0, v 4, v 0, v 1} : Set V3) = {0, v 0, v 1, v 4} := by
          ext z
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [e]
        exact (AZIM_COND_FOR_COPLANAR 0 (v 0) (v 1) (v 4)).mp (Or.inr haz0eq)
      have haff0 : v 0 ∈ affGt ({0} : Set V3) {v 1, v 4} := by
        have h := coplanar_aff_gt_simple_p18 scs5M2 5 v 4 hscs2 rfl (by norm_num) hvM
          hbasic2 hcol4 hcp4
        rw [hv5, hv6, Set.pair_comm (v 4) (v 1)] at h
        exact h
      have hnc0 : ¬ Collinear ℝ ({0, v 1, v 4} : Set V3) := by
        rw [show ({0, v 1, v 4} : Set V3) = {0, v 4, v 1} from by
          rw [Set.pair_comm (v 1) (v 4)]]
        exact hcol4 1 hne10
      have hd40 : dist (v 4) (v 0) = 2 := by
        rw [← hv5]
        exact hdistJ5 4 (by norm_num)
      have hn0 := NUXCOEAv2_p28 scs5M2 5 v 0 4 rfl (by norm_num) hscs2 hvM haz0eq hnc0 haff0
        (Or.inr rfl) (by rw [ha40]; exact hd40.symm)
        (by rw [hb40, hd40]; exact two_lt_two_h0_p20)
        (fun i hd => h0b4 0 i hd) (fun i hd => (h0a2 0 i hd).trans_lt (hall 0 i hd))
        (fun i => J_SCS_5M2_0_p29 i 0) hlunar0
      exact ((ha2 0).symm.trans hn0.1).symm
    · rcases eq_or_lt_of_le haz1le with haz1eq | haz1lt
      · -- azim 0 (v 1) (v 2) (v 5) = pi: NUXCOEAv2 at (l, j) = (1, 2)
        have haz1eq0 : azim 0 (v 1) (v 2) (v 0) = Real.pi := by
          rw [← hv5]
          exact haz1eq
        have hcp0 : Coplanar ({0, v 0, v 1, v 2} : Set V3) := by
          have e : ({0, v 0, v 1, v 2} : Set V3) = {0, v 1, v 2, v 0} := by
            ext z
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          rw [e]
          exact (AZIM_COND_FOR_COPLANAR 0 (v 1) (v 2) (v 0)).mp (Or.inr haz1eq0)
        have haff1 : v 1 ∈ affGt ({0} : Set V3) {v 2, v 5} := by
          have h := coplanar_aff_gt_simple_p18 scs5M2 5 v 0 hscs2 rfl (by norm_num) hvM
            hbasic2 hcol0 hcp0
          rw [Set.pair_comm (v 0) (v 2), ← hv5] at h
          exact h
        have hnc1 : ¬ Collinear ℝ ({0, v 2, v 0} : Set V3) :=
          pg20 (v 2) (v 0) (Or.inl rfl) (hvin 0) hne20
        rw [← hv5] at hnc1
        have hd21 : dist (v 2) (v 1) = 2 := by
          rw [dist_comm]
          exact hdistJ5 1 (by norm_num)
        have hn1 := NUXCOEAv2_p28 scs5M2 5 v 1 2 rfl (by norm_num) hscs2 hvM haz1eq hnc1 haff1
          (Or.inl rfl) (by rw [ha20]; exact hd21.symm)
          (by rw [hb21, hd21]; exact two_lt_two_h0_p20)
          (fun i hd => h0b4 1 i hd) (fun i hd => (h0a2 1 i hd).trans_lt (hall 1 i hd))
          (fun i => J_SCS_5M2_0_p29 i 1) hlunar1
        have hd15 : dist (v 1) (v 5) = 2 := (ha15.symm.trans hn1.2).symm
        rw [hv5, dist_comm (v 1) (v 0)] at hd15
        exact hd15
      · -- both azim < pi: IUNBUIG_p18 fills the last edge
        have hia0 : interiorAngle1 0 FF (v 0) < Real.pi := by
          show azim 0 (v 0) (rhoNode1 FF (v 0)) (ivsRhoNode1 FF (v 0)) < Real.pi
          rw [hBB0.1, hBB0.2]
          exact haz0lt
        have hia1 : interiorAngle1 0 FF (v 1) < Real.pi := by
          show azim 0 (v 1) (rhoNode1 FF (v 1)) (ivsRhoNode1 FF (v 1)) < Real.pi
          rw [hBB1.1, hBB1.2]
          exact haz1lt
        exact IUNBUIG_p18 hmnt scs5M2 FF v hFFdef.symm hscs2 rfl hvM hbasic2 hgenV hdiagJ
          (ha2 0) (hbc 0) hia0 hia1 hdistJ5 hxrr1 hxrr2
  -- mod-5 extension: every edge is 2 (HOL SUBGOAL_THEN !j. dist = 2)
  have halledges : ∀ j : ℕ, dist (v j) (v (j + 1)) = 2 := by
    intro j
    by_cases hcase : j % 5 = 0
    · have e1 : v j = v 0 := (hvv5 j 0).mpr hcase
      have e2 : v (j + 1) = v 1 := (hvv5 (j + 1) 1).mpr (by rw [Nat.add_mod, hcase])
      rw [e1, e2]
      exact hdist01
    · exact hdistJ5 j hcase
  -- the BBs bounds of scs5T1 (HOL elements 20-23: edges 2, diags ≤ 6
  -- from the annulus diameter bound)
  have hvBB1 : BBsV39 scs5T1 v := by
    refine ⟨hBB.1, hBB.2.1, ?_, ?_⟩
    · intro i j
      show csAdj 5 2 cstab i j ≤ dist (v i) (v j) ∧
        dist (v i) (v j) ≤ csAdj 5 2 6 i j
      unfold csAdj
      split_ifs with h1 h2
      · refine ⟨dist_nonneg, ?_⟩
        have e : v i = v j := (hvv5 i j).mpr h1
        rw [e, dist_self]
      · rcases h2 with h2l | h2r
        · have e : v j = v (i + 1) := (hvv5 j (i + 1)).mpr h2l
          rw [e, halledges i]
          exact ⟨le_rfl, le_rfl⟩
        · have e : v i = v (j + 1) := (hvv5 i (j + 1)).mpr h2r.symm
          rw [e, dist_comm (v (j + 1)) (v j), halledges j]
          exact ⟨le_rfl, le_rfl⟩
      · refine ⟨le_of_lt (hall i j ⟨h1, fun h => h2 (Or.inl h.symm), fun h => h2 (Or.inr h.symm)⟩), ?_⟩
        have hub : ∀ m : ℕ, ‖v m‖ ≤ 2 * h0 := by
          intro m
          have hin : v m ∈ Metric.closedBall 0 (2 * h0) := (hann m).1
          simpa [dist_zero_right] using Metric.mem_closedBall.mp hin
        have h1d : dist (v i) (v j) ≤ ‖v i‖ + ‖v j‖ := by
          rw [dist_eq_norm]
          exact norm_sub_le _ _
        have h2d : ‖v i‖ + ‖v j‖ ≤ 4 * h0 := by
          have h := add_le_add (hub i) (hub j)
          have e : (2 * h0 + 2 * h0 : ℝ) = 4 * h0 := by ring
          rwa [e] at h
        have h3d : (4 * h0 : ℝ) ≤ 6 := by norm_num [h0]
        exact h1d.trans (h2d.trans h3d)
    · exact Or.inr hclf
  -- the transport: the same v realises scs5T1 with negative taustar
  exact XWNHLMD_MM_p26 scs5M2 scs5T1 v hscs2 hscs1 hbasic2 hbasic1 rfl hvM hvBB1 le_rfl

/-- A witness in the source of an arrow projects to a witness in the target
(the content half of `scs_arrow_v39`). -/
private theorem p29arrow_witness {S1 S2 : Set ScsV39} (h : scsArrowV39 S1 S2)
    (hex : ∃ s ∈ S1, MMsV39 s ≠ ∅) : ∃ t ∈ S2, MMsV39 t ≠ ∅ := by
  rcases h.2 with hE | hx
  · obtain ⟨s, hs, hne⟩ := hex
    exact absurd (hE s hs) hne
  · exact hx

/-- Membership in `HIJ_STEP_1`'s four-fold fanout union, split. -/
private theorem p29memUnion3 {a : ScsV39} {A B C D : Set ScsV39}
    (h : a ∈ ((A ∪ B) ∪ C) ∪ D) : a ∈ A ∨ a ∈ B ∨ a ∈ C ∨ a ∈ D := by
  rcases (Set.mem_union a ((A ∪ B) ∪ C) D).mp h with h1 | h1
  · rcases (Set.mem_union a (A ∪ B) C).mp h1 with h2 | h2
    · rcases (Set.mem_union a A B).mp h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h1))

/-- The `∃`-builder membership of a diag-stab family is symmetric under
swapping the equation. -/
private theorem p29memSwap (f : ScsV39) (u : ScsV39) :
    (∃ i' j' : ℕ, scsDiag 5 i' j' ∧ scsStabDiagV39 f i' j' = u) ↔
    (∃ i' j' : ℕ, scsDiag 5 i' j' ∧ u = scsStabDiagV39 f i' j') := by
  constructor <;> rintro ⟨i', j', hd', he'⟩
  · exact ⟨i', j', hd', he'.symm⟩
  · exact ⟨i', j', hd', he'.symm⟩

/-- An arrow out of a `{u | P u}`-builder transports along a pointwise
reorientation of the builder predicate. -/
private theorem p29arrow_setOf_congr (X : Set ScsV39) (P Q : ScsV39 → Prop)
    (hPQ : ∀ u, P u ↔ Q u) (h : scsArrowV39 {u | P u} X) :
    scsArrowV39 {u | Q u} X := by
  refine ⟨fun s hs => h.1 s hs, ?_⟩
  rcases h.2 with hE | hx
  · refine Or.inl (fun s hs => hE s ?_)
    exact (hPQ s).mpr hs
  · exact Or.inr hx

/-- HOL FTRANS second edge of `HIJQAHA` (HIJQAHA.hl:4096): the diag-stab
fanout set `B` of `HIJ_STEP_1` arrows into the ten-element registry `{5T1,
stab 5I2 0 2, stab 5M1 0 2, stab 5M1 0 3, stab 5M1 2 4, 4M6', 4M7, 4M8,
3T1, 3T4}` — the `5T1`/`5I2`/`5I3` branches through the proved
`SET_EQ_DIAG_STAB_5I2`, `STAB_5I3_ARROW_STAB_5M1_DIAG` and
`SET_EQ_DIAG_STAB_5M1` (LocalAuto24), the `5M3` branch through the
still-`sorry` `SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29` (slice kit blocked at
the `LKGRQUI`/`QKNVMLB` masters in LocalAuto1). -/
private theorem p29arrow_B_T :
    scsArrowV39
      ({scs5T1} ∪
        {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5I2 i j = t} ∪
        {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5I3 i j = t} ∪
        {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t})
      {scs5T1, scsStabDiagV39 scs5I2 0 2, scsStabDiagV39 scs5M1 0 2,
        scsStabDiagV39 scs5M1 0 3, scsStabDiagV39 scs5M1 2 4, scs4M6',
        scs4M7, scs4M8, scs3T1, scs3T4} := by
  refine ⟨fun s hs => ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SCS_5T1_IS_SCS_p29
    · exact (STAB_5I2_SCS_p29 0 2 SCS_DIAG_SCS_5M3_02_p29).1
    · exact (STAB_5M1_SCS 0 2 SCS_DIAG_SCS_5M3_02_p29).1
    · exact (STAB_5M1_SCS 0 3 SCS_DIAG_SCS_5M3_03_p29).1
    · exact (STAB_5M1_SCS 2 4 SCS_DIAG_SCS_5M3_24_p29).1
    · exact SCS_4M6_IS_SCS_p29
    · exact SCS_4M7_IS_SCS_p29
    · exact SCS_4M8_IS_SCS_p29
    · exact SCS_3T1_IS_SCS_p29
    · exact SCS_3T4_IS_SCS_p29
  · by_cases hex : ∃ s ∈ ({scs5T1} ∪
          {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5I2 i j = t} ∪
          {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5I3 i j = t} ∪
          {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t}),
        MMsV39 s ≠ ∅
    · obtain ⟨s, hsB, hne⟩ := hex
      rcases p29memUnion3 hsB with hsB | ⟨i, j, hdij, hsBeq⟩ | ⟨i, j, hdij, hsBeq⟩ |
          ⟨i, j, hdij, hsBeq⟩
      · rw [Set.mem_singleton_iff] at hsB
        subst hsB
        exact Or.inr ⟨scs5T1, Or.inl rfl, hne⟩
      · subst hsBeq
        obtain ⟨t, ht, hne2⟩ := p29arrow_witness (p29arrow_setOf_congr
            {scsStabDiagV39 scs5I2 0 2}
            (fun u => ∃ i' j', scsDiag 5 i' j' ∧ u = scsStabDiagV39 scs5I2 i' j')
            (fun u => ∃ i' j', scsDiag 5 i' j' ∧ scsStabDiagV39 scs5I2 i' j' = u)
            (fun u => (p29memSwap scs5I2 u).symm)
            SET_EQ_DIAG_STAB_5I2)
          ⟨scsStabDiagV39 scs5I2 i j, ⟨i, j, hdij, rfl⟩, hne⟩
        rcases Set.mem_singleton_iff.mp ht with ht
        subst ht
        exact Or.inr ⟨scsStabDiagV39 scs5I2 0 2, Or.inr (Or.inl rfl), hne2⟩
      · subst hsBeq
        have h1 : scsArrowV39 {u | ∃ i' j', scsDiag 5 i' j' ∧
              scsStabDiagV39 scs5I3 i' j' = u}
            {x | ∃ i' j', scsDiag 5 i' j' ∧ x = scsStabDiagV39 scs5M1 i' j'} :=
          p29arrow_setOf_congr
            {x | ∃ i' j', scsDiag 5 i' j' ∧ x = scsStabDiagV39 scs5M1 i' j'}
            (fun u => ∃ i' j', scsDiag 5 i' j' ∧ u = scsStabDiagV39 scs5I3 i' j')
            (fun u => ∃ i' j', scsDiag 5 i' j' ∧ scsStabDiagV39 scs5I3 i' j' = u)
            (fun u => (p29memSwap scs5I3 u).symm)
            STAB_5I3_ARROW_STAB_5M1_DIAG
        obtain ⟨t, ht, hne2⟩ := p29arrow_witness
          (FZIOTEF_TRANS _ _ _ h1 SET_EQ_DIAG_STAB_5M1)
          ⟨scsStabDiagV39 scs5I3 i j, ⟨i, j, hdij, rfl⟩, hne⟩
        rcases Set.mem_insert_iff.mp ht with ht | ht
        · subst ht
          exact Or.inr ⟨scsStabDiagV39 scs5M1 0 2,
            Or.inr (Or.inr (Or.inl rfl)), hne2⟩
        · rcases Set.mem_insert_iff.mp ht with ht | ht
          · subst ht
            exact Or.inr ⟨scsStabDiagV39 scs5M1 0 3,
              Or.inr (Or.inr (Or.inr (Or.inl rfl))), hne2⟩
          · have ht' := Set.mem_singleton_iff.mp ht
            subst ht'
            exact Or.inr ⟨scsStabDiagV39 scs5M1 2 4,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hne2⟩
      · subst hsBeq
        obtain ⟨t, ht, hne2⟩ := p29arrow_witness
          SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29
          ⟨scsStabDiagV39 scs5M3 i j, ⟨i, j, hdij, rfl⟩, hne⟩
        rcases Set.mem_insert_iff.mp ht with ht | ht
        · subst ht
          exact Or.inr ⟨scs4M6',
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hne2⟩
        · rcases Set.mem_insert_iff.mp ht with ht | ht
          · subst ht
            exact Or.inr ⟨scs4M7,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl rfl)))))), hne2⟩
          · rcases Set.mem_insert_iff.mp ht with ht | ht
            · subst ht
              exact Or.inr ⟨scs4M8,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inl rfl))))))), hne2⟩
            · rcases Set.mem_insert_iff.mp ht with ht | ht
              · subst ht
                exact Or.inr ⟨scs3T1,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inl rfl)))))))), hne2⟩
              · have ht' := Set.mem_singleton_iff.mp ht
                subst ht'
                exact Or.inr ⟨scs3T4,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inr (Or.inr (Or.inr
                      (Set.mem_singleton_iff.mpr rfl))))))))), hne2⟩
    · refine Or.inl (fun s hs => ?_)
      by_contra hne
      exact hex ⟨s, hs, hne⟩

/-- HOL `HIJ_STEP_1` (HIJQAHA.hl:3949). DISCHARGED: the HOL four-way
edge-case split. The `isScs` half is `SCS_5T1_IS_SCS` plus the three
`STAB_*_SCS` diag-stab verifications; the witness half case-splits on
`MMsV39 scs5M2`, the diagonal bound and the `(2*h0, sqrt8]` edge window,
landing on `SCS_5M2_IMP_SCS_5T1` (all-diag case) and the three discharged
`MM_5M2_IMP_MM_STAB_*` transfers. -/
theorem HIJ_STEP_1_p29 : main_nonlinear_terminal_v11 →
    scsArrowV39 {scs5M2}
      ({scs5T1} ∪
        {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5I2 i j = t} ∪
        {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5I3 i j = t} ∪
        {t | ∃ i j, scsDiag 5 i j ∧ scsStabDiagV39 scs5M3 i j = t}) := by
  intro hmnt
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases p29memUnion3 hs with hs | hs | hs | hs
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact SCS_5T1_IS_SCS_p29
    · obtain ⟨i, j, hd, rfl⟩ := hs; exact (STAB_5I2_SCS_p29 i j hd).1
    · obtain ⟨i, j, hd, rfl⟩ := hs; exact (STAB_5I3_SCS i j hd).1
    · obtain ⟨i, j, hd, rfl⟩ := hs; exact (STAB_5M3_SCS_p29 i j hd).1
  · by_cases hE : MMsV39 scs5M2 = ∅
    · refine Or.inl (fun s hs => ?_)
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hE
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hE
      by_cases hall : ∀ i j, scsDiag 5 i j → cstab < dist (v i) (v j)
      · refine Or.inr ⟨scs5T1, ?_, SCS_5M2_IMP_SCS_5T1_p29 hmnt v hv hall⟩
        exact Or.inl (Or.inl (Or.inl rfl))
      · push_neg at hall
        obtain ⟨i, j, hdij, hle⟩ := hall
        by_cases hed : ∀ i, dist (v i) (v (i + 1)) ≤ 2 * h0
        · refine Or.inr ⟨scsStabDiagV39 scs5I2 i j, ?_,
              MM_5M2_IMP_MM_STAB_5I2_p29 v i j hv hdij hle hed⟩
          exact Or.inl (Or.inl (Or.inr ⟨i, j, hdij, rfl⟩))
        · push_neg at hed
          obtain ⟨l, hl2⟩ := hed
          by_cases h8 : dist (v l) (v (l + 1)) ≤ Real.sqrt 8
          · refine Or.inr ⟨scsStabDiagV39 scs5I3 i j, ?_,
                MM_5M2_IMP_MM_STAB_5I3_p29 v i j l hv hdij hle hl2 h8⟩
            exact Or.inl (Or.inr ⟨i, j, hdij, rfl⟩)
          · refine Or.inr ⟨scsStabDiagV39 scs5M3 i j, ?_,
                MM_5M2_IMP_MM_STAB_5M3_p29 v i j l hv hdij hle (not_le.mp h8).le⟩
            exact Or.inr ⟨i, j, hdij, rfl⟩

/-- HOL `HIJQAHA` (HIJQAHA.hl:4096): the file's title conclusion.
DISCHARGED as a debt-moving assembly: `FZIOTEF_TRANS` over `HIJ_STEP_1_p29`
(first edge) and `p29arrow_B_T` (second edge). The proof is a true term;
the residual `sorryAx` debt concentrates in the `SCS_5M2_IMP_SCS_5T1_p29`
branch of `HIJ_STEP_1` (blocked by the still-`sorry` `RRCWNSJ_p26` →
`scsGeneric` route and the `JCYFMRP`/terminal cluster) and in
`SET_EQ_DIAG_STAB_5M3_IMP_SCS_3_4_p29` (blocked by the still-`sorry`
`LKGRQUI_concl`/`QKNVMLB` slice masters in LocalAuto1). -/
theorem HIJQAHA_p29 : main_nonlinear_terminal_v11 →
    scsArrowV39 {scs5M2}
      {scs5T1, scsStabDiagV39 scs5I2 0 2, scsStabDiagV39 scs5M1 0 2,
        scsStabDiagV39 scs5M1 0 3, scsStabDiagV39 scs5M1 2 4, scs4M6',
        scs4M7, scs4M8, scs3T1, scs3T4} := by
  intro hmnt
  exact FZIOTEF_TRANS _ _ _ (HIJ_STEP_1_p29 hmnt) p29arrow_B_T

end Kepler.Text
