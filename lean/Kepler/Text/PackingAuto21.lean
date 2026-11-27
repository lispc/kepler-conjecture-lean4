/-
PackingAuto21: port of `scripts/packing/TSKAJXY2.hl` (731 lines, Vu Khac Ky
2013: the 0/3/4-cell special cases of TSKAJXY) and `scripts/packing/TSKAJXY3.hl`
(2288 lines, Thomas C. Hales 2012: the remaining 1/2-cell cases + capstone).
Together with the hub PackingAuto20 (TSKAJXY1.hl) this COMPLETES the TSKAJXY
chain: `TSKAJXY` below is the capstone consuming `TSKAJXY_034` (0/3/4 cells)
and `TSKAJXY_1`/`TSKAJXY_2` (1/2 cells).

FILE MAP (TSKAJXY2.hl: 1 def + 1 thm)
  `cell3_from_ineq`, `GRKIBMP_concl` (statement `let`s), `tsk_hyp_new`
  (the hypothesis bundle `GRKIBMP_concl /\ cell3_from_ineq /\ tsk_hyp`),
  `TSKAJXY_statement_special_case` (`new_definition`), `TSKAJXY_034` (giant).

FILE MAP (TSKAJXY3.hl: 1 def + 66 thms; HJKDESR1a_1cell dedup)
  Measure/split kit for `mcell1` (GAMMAX_NULLSET ... TSKAJXY_1), the
  `cell_params_d` kit for `mcell2` (MCELL_CELL_PARAMETERS_D_EXIST ...),
  bisector algebra (BIS_*), symmetric-difference algebra (SDIFF_*),
  `frustt`/wedge negligibility (FRUSTT_*), the `mcell2` volume/solid-angle
  reduction (MCELL2_VOL_SPLIT ... MCELL2_SOL), the analytic def
  `gamma2_x_div_azim_v2` and `GAMMAX_GAMMA2_X`, capstones `TSKAJXY_2`,
  `TSKAJXY`.  `HJKDESR1a_1cell` (TSKAJXY3.hl:766) is byte-identical to the
  hub's copy (TSKAJXY1.hl:5652, PackingAuto20.lean:241); it was deduped at
  the atn2-merge (plan §5.3): PA21 now imports PackingAuto20 and uses the
  hub's declaration.  `MCELL2_SUBSET_AFF_GE` below is suffixed `_p21`
  because PackingAuto18 hosts a same-named theorem with a DIFFERENT
  statement (plan §6).
  `tsk_required_ineq` (TSKAJXY3.hl:2240) is a list of Merge_ineq string
  keys with no mathematical content; ported as a `List String` def.
  - MERGE NOTE (atn2-merge, executed 2026-09: docs/atn2-merge-plan.md §5.3):
    the verbatim hub-lane kit copy below (`atn2`/`deltaXf`/`deltaX4f`/
    `dihXf`/`dihY`/`solY`/`volXf`/`volY`/`vol3r`/`vol3f`/`gamma3f` and the
    numeric seed `HJKDESR1a_1cell`) is DELETED; the file imports
    PackingAuto20     (the vol/gamma family + `HJKDESR1a_1cell` + the
    `deltaXf`/`deltaX4f` compatibility aliases) and Kepler.Text.SphereKit
    (the canonical `atn2`/`deltaX`/`deltaX4`/`dihXf`/`dihY`/`solY`,
    declared in the shared `Kepler.Text` namespace).
    `gamma2_x_div_azim_v2` stays: it is TSKAJXY3's own
    single definition, not a PA20 twin.

ENCODING NOTES
  - HOL `real^3` <-> `V3`; `dist(u,v)` <-> `dist u v`; `EL i ul` <->
    `elV ul i`; `HD ul` <-> `hdV ul`; `NULLSET X` <-> `nullSet X`; `vol` <->
    `volume.real`; `atn` <-> `Real.arctan`; `pi` <-> `Real.pi`; `sqrt2`/
    `sqrt8` <-> `Real.sqrt 2`/`Real.sqrt 8` (inlined, per PackingAuto2);
    `conv`/`coplanar`/`collinear` <-> `Convex ℝ`/`Coplanar`/`Collinear3`;
    `aff_ge` <-> `affGe`; `bis`/`bis_le` <-> `bis`/`bisLe`; `omega_list_n` <->
    `omegaListN`; `cell_params_d` <-> `cellParamsD`; `left_action_list` <->
    `leftActionList`; `mcell_set` <-> `mcellSet`; `SDIFF` (symmetric
    difference) <-> `SymmDiff` (Mathlib `s ∆ t`); `radial`/`radial_norm` <->
    `radialNorm` (Kepler.Geom); `eventually_radial` <-> `EventuallyRadial`.
  - UPSTREAM DEFS ABSENT LOCALLY: `h0cut`, `eta_y`, `tsk_hyp`,
    `pack_nonlinear_non_ox3q1h` (Merge_ineq.hl / sphere.hl), `frustum`/
    `frustt` (vol1.hl).  `h0cut` is reconstructed as
    `x <= 2 * h0 -> 1 else 0`, the unique body making the upstream
    `lmfun x = h0cut (2*x) * lfun x` hold (used by GAMMAX_GAMMA2_X's
    `lmfun_h0cut` step); `frustum`/`frustt` are reconstructed from use
    sites (slab `0 <= (x-u).dot(v-u) <= h*norm(v-u)`, resp. its
    intersection with `rcone_gt u v a`).  MERGE-INEQ wave 0
    (docs/merge-ineq-channel.md §2.1/§2.2): `eta_y` is re-pointed to the
    faithful `IneqClosureDefs.etaY` (sphere.hl:131-135), and `tsk_hyp`/
    `pack_nonlinear_non_ox3q1h` are structured as the 19 TSKAJXY
    consumption slices (`bank_*` entries + `cell3_bank`/`tsk_bank`/
    `grk_bank`) plus the 62-entry rest leaf `pack_nonlinear_rest`
    (G4 placeholder).
  - `l ~/ y` in ATN2_Y_NEG etc. uses `Real.arctan`; `atn2` is
    Kepler.Text.SphereKit.atn2 (verbatim sphere.hl:48).

DISCHARGES
  - NONE of the concl interfaces match verbatim: the capstone `TSKAJXY`
    carries the extra antecedent `pack_nonlinear_non_ox3q1h` (the
    Merge_ineq certified-inequality bank; structured in wave 0 as
    19 slices + rest leaf, still assumption-fed at the capstones), so it
    implies but
    does not discharge `Kepler.Text.TSKAJXY_statement`
    (PackingAuto2.lean:845); `TSKAJXY_034` additionally needs
    `tsk_hyp_new`.  No `pack_concl` lemma is re-proved here.

NEEDS (wave-B3 state, 2026-09-30): closed in-file — GAMMAX_MCELL1,
  MCELL2_VX_PROPS, MCELL1_SOL_RESTRICT, MCELL1_RADIAL, MCELL1_VOL,
  MCELL_CELL_PARAMETERS_D_EXIST, MCELL2_CELL_PARAMETERS_EXIST,
  MCELL_PARAM_D_UL, MCELL2_PARAM_D_UL, MCELL2_DIHX,
  MCELL2_INTER_BIS_LE_MEASURABLE, MCELL2_VOL_SPLIT, RCONE_PAIR,
  MCELL2_SPLIT, FRUSTT_RCONE_GE, FRUSTT_WEDGE_RCONE_GE,
  NOT_COPLANAR_EXTREME_MCELL2, MCELL2_DIHV_LT_PI, MCELL2_DIHV_AZIM,
  TSKAJXY_1, TSKAJXY (capstone, assumption-fed), NOT_COPLANAR_OMEGA_LIST_N,
  NOT_COPLANAR_R3, BARV_DISTINCT, OMEGA_LIST_BISECTOR,
  CONVEX_HULL_4_AFF_GE, CONVEX_HULL_SCALE; B3-wave assemblies: GAMMAX_MCELL2,
  MCELL2_VOL, TSKAJXY_2.
CLOSED (2026-09-30 wedge GIANT lane; 措辞降级 2026-10-14 #print axioms
  核查): `MCELL2_VOL_SPLIT_EXPLICIT` PROVED（axiom 面标准三，真零债）;
  `MCELL2_SOL` 证法落地但 **axiom 面含 sorryAx**（消费上游债, 非零债 PROVED）——
  二者同以 wedge closed forms 件装配（slicing closed form `VOLUME_FRUSTT_WEDGE`
  port + `WEDGE_GE_EQ_AFF_GE` port + radial kit）。
REMAINING sorry (2 sites; A11 lane 2026-10-08: `pack_nonlinear_rest` def
  body honestly narrowed from unknown-Prop stub to the explicit 62-entry
  `bank_*` conjunction — see "bank rest" section, `#print axioms` = standard
  three): `mi_gamma3f_gamma3f_x_div_sqrtdelta` (merge_ineq WEAK/WEAK2),
  `TSKAJXY_034` (0/3/4-cell giant).
DEDUP/CLOSED (2026-09-30, LA38 wrapper lane): `GAMMAX_GAMMA2_X` PROVED —
  the sole structural gap (the dihV<->dih_y bridge) is consumed via the new
  `Kepler.Text.LocalAuto38Bridge` public wrappers (`DIHV_EQ_DIH_Y_4PT_B`/
  `DIHV_NN_4PT_B`, clash-free re-hosts of the LocalAuto38 `DIHV_EQ_DIH_Y_4PT`
  wave; direct `import Kepler.Text.LocalAuto38` is impossible because
  LocalAuto1's `rho` collides with IneqClosureDefs' `rho`).  The local
  sorry'd copies of `LEFT_ACTION_LIST_1_PROPERTIES_ALT` and
  `MCELL2_PERMUTE_01` are DELETED: PackingAuto14 (:785/:822) now hosts
  proved identical statements on this file's transitive import closure, and
  `MCELL2_VOL`/`GAMMAX_GAMMA2_X` consume them unchanged.
-/

import Kepler.Text.PackingAuto2
import Kepler.Text.PackingAuto4
import Kepler.Text.PackingAuto5
import Kepler.Text.PackingAuto6
import Kepler.Text.PackingAuto7
import Kepler.Text.PackingAuto8
import Kepler.Text.PackingAuto10
import Kepler.Text.PackingAuto11
import Kepler.Text.PackingAuto12
import Kepler.Text.PackingAuto13
import Kepler.Text.PackingAuto15
import Kepler.Text.PackingAuto17
import Kepler.Text.PackingAuto18
import Kepler.Text.PackingAuto20
import Kepler.Text.LocalAuto38Bridge  -- GAMMAX_GAMMA2_X (2026-09-30): consumes
  -- the public 4-point dihV<->dih_y bridge `DIHV_EQ_DIH_Y_4PT_B` hosted there.
  -- (Direct `import Kepler.Text.LocalAuto38` is impossible: LA38's closure
  -- brings LocalAuto1's `rho`, which collides with IneqClosureDefs' `rho`.)
import Kepler.Text.SphereKit
import Kepler.Text.IneqClosureDefs
import Kepler.Text.Polytope
import Kepler.Text.ConicCapVolume
import Kepler.Text.EulerAssembly
import Kepler.Geom.WedgeVolume
import Kepler.Geom.LuneVolume
import Mathlib
import Kepler.Text.PackingAuto21.Part01
import Kepler.Text.PackingAuto21.Part02

set_option maxHeartbeats 5000000

